module

public import KrakenASL.Proofs.Eval

/-! # Evaluating the spec's branches

Closed forms of the helpers branch instructions meet: `SignExtend` of an offset field, `BranchTo` and
`BranchNotTaken` under `Inv` (no SPE or BRBE) for a `Low` target, reads of a register-or-zero
field, `step` around a class's function, and the arithmetic relating an encoded offset to Kraken's
branch target. -/

@[expose] public section

open Kraken.AArch64

namespace KrakenASL.Proofs

open KrakenASL KrakenASL.Spec KrakenASL.Asl

theorem msb_bit {k : Nat} (x : BitVec k) (hk : 0 < k) :
    (BitVec.setWidth 1 (BitVec.setWidth 1 (x >>> (k - 1)))).toNat = (x.msb).toNat := by
  rw [BitVec.msb_eq_getLsbD_last]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.pow_one]
  rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
  simp [Nat.mod_mod_of_dvd]
  rcases Nat.mod_two_eq_zero_or_one (x.toNat / 2 ^ (k - 1)) with h | h <;> simp [h]

theorem msb_shift {k : Nat} (x : BitVec k) (hk : 0 < k) :
    (x.toNat >>> (k - 1) % 2 = 1) = (x.msb = true) := by
  rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD, Nat.testBit, Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (x.toNat >>> (k - 1)) with h | h <;> simp [h]

theorem SE_run (s : St) (k : Nat) (hk : k = 16 ∨ k = 21 ∨ k = 28) (x : BitVec k) :
    («SignExtend-1» 64 k ⟨k, x⟩).run s = .ok (⟨64, x.signExtend 64⟩, s) := by
  have h1 : ((64 : Int) ≥ k) := by omega
  have hk1 : (1 : Int) ≤ k := by omega
  simp [«SignExtend-1», «Replicate-1», «Ones-1», «Zeros-1», Asl.assert, h1, hk1, Asl.Int.slice,
    Bits.concat, Bits.eq, Bits.lit, Bits.not, msb_bit x (by omega)]
  rcases hk with rfl | rfl | rfl <;>
  · cases hm : x.msb <;> simp [Functor.map]
    all_goals
      simp only [msb_shift x (by omega), hm, ite_true, ite_false, Bool.false_eq_true, Outcome.bind, Function.comp,
        Outcome.ok.injEq, Prod.mk.injEq, and_true, Bits.mk.injEq, true_and]
      apply heq_of_eq
      ext i hi
      simp only [BitVec.getElem_append, BitVec.getElem_signExtend]
      split <;> try simp_all [BitVec.msb_eq_getLsbD_last]
      all_goals simp only [show (281474976710655#48) = BitVec.allOnes 48 by decide,
        show (8796093022207#43) = BitVec.allOnes 43 by decide,
        show (68719476735#36) = BitVec.allOnes 36 by decide, BitVec.getElem_allOnes]

theorem usingAArch32_run (σ : St) (h : Inv σ) : UsingAArch32.run σ = .ok (false, σ) := by
  obtain ⟨-, b, -⟩ := h.aa64
  have hn : σ.PSTATE.nRW.v.toNat = 0 := by rw [h.aarch64]; rfl
  simp [UsingAArch32, HaveAArch64, HaveAArch32, IsFeatureImplemented, b, hn, Bits.eq, Bits.lit,
    Asl.assert]

/-- The spec's next PC for a branch to a `Low` target is the target, with top-byte-ignore on
(`AddrTop` 55: the target's bit 55 is clear, so its bits 55 to 0, zero-extended, are the target) or
off (63). -/
theorem branchAddr_run (σ : St) (h : Inv σ) (t : BitVec 64) (ht : Low t) :
    (AArch64_BranchAddr ⟨64, t⟩ σ.PSTATE.EL).run σ = .ok (⟨64, t⟩, σ) := by
  rw [h.el0]
  obtain ⟨n, hn, hu⟩ := h.addrTop σ rfl ⟨64, t⟩ true rfl
  simp only [AArch64_BranchAddr, bind_run, usingAArch32_run σ h, Outcome.ok_bind']
  simp only [Asl.assert, Bool.not_false, if_true, pure_run, Outcome.ok_bind']
  erw [hu]
  rcases hn with rfl | rfl
  · have h55 : t.toNat >>> 55 = 0 := by
      rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt ht
    simp [Bits.slice, Bits.eq, Bits.lit, h55, ZE_run']
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    unfold Low at ht
    omega
  · rfl

/-- `SPEBranch` with statistical profiling not enabled (`Inv.noSpe`): a taken branch only clears
the record that the previous branch's address is valid. -/
theorem speBranch_run (σ : St) (h : Inv σ) (N : Int) (t : Bits) (bt : BranchType) (c taken : Bool) :
    (SPEBranch N t bt c taken).run σ =
      .ok ((), if taken then { σ with SPESamplePreviousBranchAddressValid := false } else σ) := by
  have hs := h.noSpe σ rfl
  cases taken <;> cases hp : σ.oracle_IsFeatureImplemented .FEAT_SPE_PBT <;>
    simp [SPEBranch, «SPEBranch-1», ImpDefBool, IsFeatureImplemented, hs, hp]

/-- `BRBEBranch` with branch records not enabled (`Inv.noBrbe`) does nothing. -/
theorem brbeBranch_run (σ : St) (h : Inv σ) (bt : BranchType) (c : Bool) (t : Bits) :
    (BRBEBranch bt c t).run σ = .ok ((), σ) := by
  have hb : (BranchRecordAllowed ⟨2, 0#2⟩).run σ = .ok (false, σ) := h.noBrbe σ rfl
  simp [BRBEBranch, h.el0, hb]

theorem branchTo_run (σ : St) (h : Inv σ) (t : Bits) (ht : t.w = 64) (hl : Low (t.v.setWidth 64))
    (bt : BranchType) (c : Bool) :
    (BranchTo 64 t bt c).run σ =
      .ok ((), { σ with
        Branchtypetaken := bt, «_PC» := t, krakenBranched := true,
        SPESamplePreviousBranchAddressValid :=
          σ.SPESamplePreviousBranchAddressValid && !σ.oracle_IsFeatureImplemented .FEAT_SPE }) := by
  obtain ⟨tw, tv⟩ := t
  simp only at ht; subst ht
  simp only [BitVec.setWidth_eq] at hl
  generalize hσ' : { σ with Branchtypetaken := bt } = σ'
  have h' : Inv σ' := hσ' ▸ h.of_fixed rfl
  have hgoal : { σ with
        Branchtypetaken := bt, «_PC» := ⟨64, tv⟩, krakenBranched := true,
        SPESamplePreviousBranchAddressValid :=
          σ.SPESamplePreviousBranchAddressValid && !σ.oracle_IsFeatureImplemented .FEAT_SPE } =
      { σ' with
        «_PC» := ⟨64, tv⟩, krakenBranched := true,
        SPESamplePreviousBranchAddressValid :=
          σ'.SPESamplePreviousBranchAddressValid && !σ'.oracle_IsFeatureImplemented .FEAT_SPE } := by
    rw [← hσ']
  rw [hgoal]
  have hs : ((⟨64, tv⟩ : Bits).slice 0 64 : M Bits) = pure ⟨64, tv⟩ := by
    simp [Bits.slice_eq]
  have hm : (modifyThe St (fun s => { s with Branchtypetaken := bt }) : M Unit).run σ = .ok ((), σ') := by
    rw [← hσ']; rfl
  simp only [BranchTo, Hint_Branch, bind_run, hm, pure_run, Outcome.ok_bind', ite_run,
    getThe_run, hs, usingAArch32_run _ h']
  simp only [Asl.assert, beq_self_eq_true, Bool.not_false, Bool.and_self, if_true, pure_run,
    Outcome.ok_bind', bind_run, getThe_run]
  rw [branchAddr_run _ h' tv hl]
  cases hf : σ'.oracle_IsFeatureImplemented .FEAT_SPE <;>
    simp [IsFeatureImplemented, hf, brbeBranch_run _ h', speBranch_run _ h']

/-- `o`, or, when `c`, `o` after an `ARBITRARY` 64-bit value it does not depend on: a branch not
taken on a processor with FEAT_SPE passes an arbitrary target to `SPEBranch`, which ignores it. -/
def arbIf {ε α} (c : Bool) (o : Outcome ε α) : Outcome ε α :=
  if c then .chooseBits 64 (fun _ => o) else o

@[simp] theorem arbIf_false {ε α} (o : Outcome ε α) : arbIf false o = o := rfl

theorem arbIf_bind {ε α β} (c : Bool) (o : Outcome ε α) (f : α → Outcome ε β) :
    (arbIf c o).bind f = arbIf c (o.bind f) := by
  cases c <;> rfl

theorem arbIf_All {ε α} (c : Bool) (o : Outcome ε α) (P : α → Prop) (Q : ε → Prop) :
    (arbIf c o).All P Q ↔ o.All P Q := by
  cases c <;> simp [arbIf, Outcome.All]

/-- `step` in terms of the class's function: run from the state with `krakenBranched` cleared. -/
theorem arm_run_of' (e : Enc) (σ σ1 : St) (c : Bool) (hm : e.cls.encodings.any (·.matches e.word) = true)
    (h : (e.cls.run ⟨32, e.word⟩).run { σ with krakenBranched := false } = arbIf c (.ok ((), σ1))) :
    Arm.run e σ = arbIf c (.ok ((), if σ1.krakenBranched then σ1
      else { σ1 with «_PC» := σ1._PC.add (Bits.lit 64 4) })) := by
  rw [arm_run_noEoi e σ (by erw [h]; cases c <;> first | trivial | exact fun _ => trivial)]
  simp only [stepNoEoi, hm, bind_run, ite_run, getThe_run, pure_run, Outcome.ok_bind', modifyThe_run,
    Bool.not_true, Bool.false_eq_true, if_false]
  erw [h]
  rw [arbIf_bind]
  simp only [Outcome.ok_bind', if_true]
  by_cases hb : σ1.krakenBranched <;> simp [hb]

theorem arm_run_of (e : Enc) (σ σ1 : St) (hm : e.cls.encodings.any (·.matches e.word) = true)
    (h : (e.cls.run ⟨32, e.word⟩).run { σ with krakenBranched := false } = .ok ((), σ1)) :
    Arm.run e σ = .ok ((), if σ1.krakenBranched then σ1
      else { σ1 with «_PC» := σ1._PC.add (Bits.lit 64 4) }) :=
  arm_run_of' e σ σ1 false hm h

/-- The state after a taken branch to `t` (with FEAT_SPE, `SPEBranch` clears the record that the
previous branch's address is valid). -/
def takenPost (σ : St) (bt : BranchType) (t : BitVec 64) : St :=
  { σ with
    Branchtypetaken := bt, «_PC» := ⟨64, t⟩, krakenBranched := true,
    SPESamplePreviousBranchAddressValid :=
      σ.SPESamplePreviousBranchAddressValid && !σ.oracle_IsFeatureImplemented .FEAT_SPE }

theorem SE28 (s : St) (x : BitVec 28) : («SignExtend-1» 64 28 ⟨28, x⟩).run s = .ok (⟨64, x.signExtend 64⟩, s) :=
  SE_run s 28 (by decide) x
theorem SE21 (s : St) (x : BitVec 21) : («SignExtend-1» 64 21 ⟨21, x⟩).run s = .ok (⟨64, x.signExtend 64⟩, s) :=
  SE_run s 21 (by decide) x
theorem SE16 (s : St) (x : BitVec 16) : («SignExtend-1» 64 16 ⟨16, x⟩).run s = .ok (⟨64, x.signExtend 64⟩, s) :=
  SE_run s 16 (by decide) x

theorem pc64_run (σ : St) : PC64.run σ = .ok (σ._PC, σ) := rfl

/-- Taken branches: `Inv` holds, `fixed` is unchanged, and `Rel` holds with the new PC. -/
theorem taken_ok (s : MachineData) (pc : Int64) (σ : St) (h : Inv σ) (hrel : Rel ⟨s, pc⟩ σ) (bt : BranchType)
    (t : Int64) :
    Inv (takenPost σ bt t.toBitVec) ∧ (takenPost σ bt t.toBitVec).fixed = σ.fixed ∧
      Rel ⟨s, t⟩ (takenPost σ bt t.toBitVec) :=
  ⟨h.of_fixed rfl, rfl, ⟨hrel.gpr, hrel.sp, hrel.n, hrel.z, hrel.c, hrel.v, rfl, hrel.mem, hrel.memLow⟩⟩

theorem pc_v (s : MachineData) (pc : Int64) (σ : St) (hrel : Rel ⟨s, pc⟩ σ) :
    σ._PC.v.setWidth 64 = pc.toBitVec ∧ σ._PC.w = 64 := by
  rw [hrel.pc]; simp [bits64]

theorem off_field (k : Nat) (hk : 2 ≤ k) (hk2 : k + 2 ≤ 64) (off : Int64)
    (hf : offsetFits k off = true) :
    (offsetField k off ++ 0#2).signExtend 64 = off.toBitVec := by
  simp only [offsetFits, decide_eq_true_eq] at hf
  obtain ⟨h4, h1, h2⟩ := hf
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_append_zero]
  have e : (2 : Int) ^ (k + 1) = 2 ^ (k - 1) * 4 := by
    rw [show k + 1 = (k - 1) + 2 by omega, Int.pow_add]; rfl
  have ek : (2 : Int) ^ k = 2 ^ (k - 1) * 2 := by
    rw [← Int.pow_succ]; congr 1; omega
  have hx : (BitVec.ofInt k (off.toInt / 4)).toInt = off.toInt / 4 := by
    rw [BitVec.toInt_ofInt]
    apply Int.bmod_eq_of_le
    · push_cast; rw [ek]; omega
    · push_cast; rw [ek]; omega
  simp only [offsetField]
  rw [hx, Int64.toInt_toBitVec]
  push_cast; omega

/-- The target Kraken jumps to is the branch's address plus the encoded offset. -/
theorem int64_rel (a l : Int64) : a = l + (a - (l + 4 - 4)) := by
  apply Int64.toBitVec_inj.mp
  simp only [Int64.toBitVec_add, Int64.toBitVec_sub]
  bv_omega

theorem target_eq [Kraken.Labels] (t : ConstExpr) (p : Std.Rco Int64) (hlen : p.upper = p.lower + 4) :
    t.evalBranchTarget p = p.lower + branchOffset (·.interp! p) t := by
  cases t <;> simp only [ConstExpr.evalBranchTarget, branchOffset, ConstExpr.interp!, hlen] <;>
    exact int64_rel _ _

theorem branchNotTaken_run (σ : St) (h : Inv σ) (bt : BranchType) (c : Bool) :
    (BranchNotTaken bt c).run σ = arbIf (σ.oracle_IsFeatureImplemented .FEAT_SPE) (.ok ((), σ)) := by
  cases hf : σ.oracle_IsFeatureImplemented .FEAT_SPE
  · simp [BranchNotTaken, IsFeatureImplemented, hf]
  · simp [BranchNotTaken, IsFeatureImplemented, hf, arbIf, Asl.arbBits]
    change Outcome.bind (Outcome.chooseBits 64 _) _ = _
    simp [Outcome.bind, speBranch_run σ h]

/-- The spec's value of register field `n` (31 reads zero), at width `w`. -/
def xval (σ : St) (n : Nat) (w : Nat) : BitVec w :=
  if n = 31 then 0 else (σ._R n).v.setWidth w

theorem X_zr_run (s : St) (n : BitVec 5) (w : Int) (hw : w = 32 ∨ w = 64)
    (hr : n.toNat < 31 → (s._R n.toNat).w = 64) :
    (X w (n.toNat : Int)).run s = .ok (⟨w.toNat, xval s n.toNat w.toNat⟩, s) := by
  by_cases h : n.toNat = 31
  · have h1 : ((n.toNat : Nat) : Int) = 31 := by omega
    rw [h1]
    rcases hw with rfl | rfl <;> simp [X, xval, h, Asl.assert, «Zeros-1», Asl.Int.slice]
  · have := n.isLt
    rw [X_run s n.toNat (by omega) w hw (hr (by omega))]
    simp [xval, h]

theorem fld_b (op : BitVec 1) (imm26 : BitVec 26) :
    ((bImmWord op imm26 : BitVec 32) >>> 31).setWidth 1 = op ∧
    ((bImmWord op imm26 : BitVec 32) >>> 0).setWidth 26 = imm26 := by
  refine ⟨?_, ?_⟩ <;> ext i hi <;>
    simp only [bImmWord, BitVec.getElem_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append] <;>
    rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> first | omega | simp

theorem fld_bc (imm19 : BitVec 19) (cond : BitVec 4) :
    ((bCondWord imm19 cond : BitVec 32) >>> 5).setWidth 19 = imm19 ∧
    ((bCondWord imm19 cond : BitVec 32) >>> 4).setWidth 1 = 0 ∧
    ((bCondWord imm19 cond : BitVec 32) >>> 0).setWidth 4 = cond := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i hi <;>
    simp only [bCondWord, BitVec.getElem_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append] <;>
    rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> first | omega | simp

theorem fld_cb (sf op : BitVec 1) (imm19 : BitVec 19) (rt : BitVec 5) :
    ((cbWord sf op imm19 rt : BitVec 32) >>> 31).setWidth 1 = sf ∧
    ((cbWord sf op imm19 rt : BitVec 32) >>> 24).setWidth 1 = op ∧
    ((cbWord sf op imm19 rt : BitVec 32) >>> 5).setWidth 19 = imm19 ∧
    ((cbWord sf op imm19 rt : BitVec 32) >>> 0).setWidth 5 = rt := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i hi <;>
    simp only [cbWord, BitVec.getElem_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append] <;>
    rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> first | omega | simp

theorem fld_tb (b5 op : BitVec 1) (b40 : BitVec 5) (imm14 : BitVec 14) (rt : BitVec 5) :
    ((tbWord b5 op b40 imm14 rt : BitVec 32) >>> 31).setWidth 1 = b5 ∧
    ((tbWord b5 op b40 imm14 rt : BitVec 32) >>> 24).setWidth 1 = op ∧
    ((tbWord b5 op b40 imm14 rt : BitVec 32) >>> 19).setWidth 5 = b40 ∧
    ((tbWord b5 op b40 imm14 rt : BitVec 32) >>> 5).setWidth 14 = imm14 ∧
    ((tbWord b5 op b40 imm14 rt : BitVec 32) >>> 0).setWidth 5 = rt := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ext i hi <;>
    simp only [tbWord, BitVec.getElem_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append] <;>
    rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> first | omega | simp

theorem fld_br (opc : BitVec 2) (rn : BitVec 5) :
    ((brRegWord opc rn : BitVec 32) >>> 24).setWidth 1 = 0 ∧
    ((brRegWord opc rn : BitVec 32) >>> 21).setWidth 2 = opc ∧
    ((brRegWord opc rn : BitVec 32) >>> 16).setWidth 5 = 31 ∧
    ((brRegWord opc rn : BitVec 32) >>> 11).setWidth 1 = 0 ∧
    ((brRegWord opc rn : BitVec 32) >>> 10).setWidth 1 = 0 ∧
    ((brRegWord opc rn : BitVec 32) >>> 5).setWidth 5 = rn ∧
    ((brRegWord opc rn : BitVec 32) >>> 0).setWidth 5 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext i hi <;>
    simp only [brRegWord, BitVec.getElem_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append] <;>
    rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> first | omega | simp

end KrakenASL.Proofs
