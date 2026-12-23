module

public import KrakenASL.Proofs.LdrRegN
public import KrakenASL.Proofs.Decode

/-! # PRFM: a hint, for Kraken and for the spec

Kraken's `PRFM` goes on to the next instruction and changes nothing; it reads no register and checks
no alignment. The spec's `PRFM` (unsigned offset and register offset) makes an access descriptor,
reads the base and the index and adds them, then calls `Prefetch`, whose only effect is
`Hint_Prefetch`, which does nothing; an unallocated prefetch operation returns at once. So every
behaviour returns normally with the state unchanged (`prfm_imm_all`, `prfm_reg_all`), whatever the
base, the index or SP's alignment, and the instruction agrees with Kraken's from every related state
(`prfm_matches`). -/

@[expose] public section

open Kraken.AArch64

namespace KrakenASL.Proofs.Prfm

open KrakenASL KrakenASL.Spec KrakenASL.Asl KrakenASL.Proofs KrakenASL.Proofs.LdrStr
open KrakenASL.Proofs.LdrStrReg (koff memExt amtE)

/-! ## The spec's side -/

/-- `Prefetch` returns normally and leaves the state alone. -/
theorem prefetch_all (σ : St) (a : Bits) (v : BitVec 5) (ir : Bool) :
    ((Prefetch a ⟨5, v⟩ ir).run σ).All (fun q => q.2 = σ) (fun _ => False) := by
  unfold Prefetch Hint_Prefetch
  simp only [Asl.Bits.slice, Asl.arbInt, Asl.arbBool]
  repeat' split
  all_goals first
    | (exfalso; omega)
    | simp [arbInteger_run, arbBitVec_run, Outcome.All]

theorem pshift_eq (a : MemExtendAmount) (sh : BitVec 1) (hsh : memShiftS .W64 a = some sh) :
    (if (⟨1, sh⟩ : Bits).eq (Bits.lit 1 1) = true then (3 : Int) else 0) =
      (AddSubExt.amt (amtE a) : Int) := by
  cases a <;> simp [memShiftS] at hsh <;> subst hsh <;> rfl

theorem prfm_imm_all (σ : St) (h : Inv σ) (hsp : σ._SP_EL0.w = 64)
    (hR : ∀ r : XReg, (σ._R r.num).w = 64) (imm12 : BitVec 12) (base : RegOrSp .W64) (rt : BitVec 5) :
    ((Cls.run .instr_prfm_imm ⟨32, ldStUoffWord MemWidth.W64.sizeField 2 imm12 (regField base) rt⟩).run σ).All
      (fun q => q.2 = σ) (fun _ => False) := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := LdrStr.fld MemWidth.W64.sizeField 2 imm12 (regField base) rt
  have hel := h.el0
  simp only [Cls.run]
  unfold instr_prfm_imm
  simp only [Int.reduceSub, Int.reduceAdd]
  simp (disch := decide) only [slice_word]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, pure_bind]
  have hu : ∀ x : BitVec 5, ({ w := 5, v := x } : Bits).UInt = (x.toNat : Int) := fun _ => rfl
  simp only [hu]
  simp only [bind_run, ZE_run' σ 64 12 ⟨12, imm12⟩ rfl (by decide) (by decide), Outcome.ok_bind',
    Int.reduceToNat, lsl_run σ imm12 3 (by decide), getThe_run, hel,
    show (!(Bits.eq ⟨2, 0⟩ (Bits.lit 2 0))) = false from rfl]
  rw [Outcome.All_bind]
  refine createAcc1_all σ h _ _ _ _ _ (fun a ha hp => ?_)
  obtain ⟨b, _⟩ := base
  cases b with
  | SP =>
    have h31 : (regField (RegOrSp.low .SP .W64)).toNat = 31 := rfl
    rw [h31]
    simp only [show (((31 : Nat) : Int) == 31) = true from rfl, ite_true, bind_run,
      SP_run σ 64 (by decide) hel hsp, Outcome.ok_bind', Int.reduceToNat,
      addressAdd_run σ h ⟨64, _⟩ _ a rfl ha.el, IsFeatureImplemented, getThe_run, pure_run,
      Asl.Int.slice]
    simp (config := { decide := true }) only [ite_true, pure_run, Outcome.ok_bind']
    exact prefetch_all _ _ _ _
  | reg x =>
    have hx : (regField (RegOrSp.low (.reg x) .W64)).toNat = x.num := regField_eq_num _ x rfl
    have hxl := XReg.num_lt x
    rw [hx]
    simp only [show (((x.num : Nat) : Int) == 31) = false by simp; omega, Bool.false_eq_true,
      ite_false, bind_run, X_run σ x.num hxl 64 (by decide) (hR x), Outcome.ok_bind',
      Int.reduceToNat, addressAdd_run σ h ⟨64, _⟩ _ a rfl ha.el, IsFeatureImplemented, getThe_run,
      pure_run, Asl.Int.slice]
    simp (config := { decide := true }) only [ite_true, pure_run, Outcome.ok_bind']
    exact prefetch_all _ _ _ _

theorem prfm_reg_all (σ : St) (h : Inv σ) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ)
    (hsp : σ._SP_EL0.w = 64) (hR : ∀ r : XReg, (σ._R r.num).w = 64) (er : MemExtRegExpr)
    (sh : BitVec 1) (hsh : memShiftS .W64 er.ext.amount = some sh) (base : RegOrSp .W64)
    (rt : BitVec 5) :
    ((Cls.run .instr_prfm_reg ⟨32, ldStRegWord MemWidth.W64.sizeField 2 (zrField er.reg.reg) er.ext.type.option sh
      (regField base) rt⟩).run σ).All (fun q => q.2 = σ) (fun _ => False) := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ :=
    LdrStrReg.fld MemWidth.W64.sizeField 2 (zrField er.reg.reg) er.ext.type.option sh (regField base) rt
  have hel := h.el0
  have hE := LdrRegN.extend_run σ s pc hrel er
  have hsft := pshift_eq er.ext.amount sh hsh
  simp only [Cls.run]
  unfold instr_prfm_reg
  simp only [Int.reduceSub, Int.reduceAdd]
  simp (disch := decide) only [slice_word]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, f7, f8, pure_bind]
  simp only [LdrStrReg.option_bit, pure_bind]
  rw [LdrStrReg.option_eq, AddSubExt.decodeExt]
  simp only [pure_bind]
  have hu : ∀ x : BitVec 5, ({ w := 5, v := x } : Bits).UInt = (x.toNat : Int) := fun _ => rfl
  simp only [show (Bits.eq ⟨1, 1⟩ (Bits.lit 1 0)) = false from rfl, Bool.false_eq_true, ite_false, hu]
  simp only [bind_run, hsft, hE, Outcome.ok_bind', getThe_run, hel,
    show (!(Bits.eq ⟨2, 0⟩ (Bits.lit 2 0))) = false from rfl]
  rw [Outcome.All_bind]
  refine createAcc1_all σ h _ _ _ _ _ (fun a ha hp => ?_)
  obtain ⟨b, _⟩ := base
  cases b with
  | SP =>
    have h31 : (regField (RegOrSp.low .SP .W64)).toNat = 31 := rfl
    rw [h31]
    simp only [show (((31 : Nat) : Int) == 31) = true from rfl, ite_true, bind_run,
      SP_run σ 64 (by decide) hel hsp, Outcome.ok_bind', Int.reduceToNat,
      addressAdd_run σ h ⟨64, _⟩ _ a rfl ha.el, pure_run, Asl.Int.slice]
    simp (config := { decide := true }) only [ite_true, pure_run, Outcome.ok_bind']
    exact prefetch_all _ _ _ _
  | reg x =>
    have hx : (regField (RegOrSp.low (.reg x) .W64)).toNat = x.num := regField_eq_num _ x rfl
    have hxl := XReg.num_lt x
    rw [hx]
    simp only [show (((x.num : Nat) : Int) == 31) = false by simp; omega, Bool.false_eq_true,
      ite_false, bind_run, X_run σ x.num hxl 64 (by decide) (hR x), Outcome.ok_bind',
      Int.reduceToNat, addressAdd_run σ h ⟨64, _⟩ _ a rfl ha.el, pure_run, Asl.Int.slice]
    simp (config := { decide := true }) only [ite_true, pure_run, Outcome.ok_bind']
    exact prefetch_all _ _ _ _


/-! ## Kraken's side -/

theorem kraken_prfm [Kraken.Labels] (op : PrefetchOp) (a : AddrExpr) (s : MachineData) (p : Std.Rco Int64)
    (post : MachineState → Prop) :
    (KrakenASL.Kraken.run ⟨.W64, .PRFM op a⟩ s p).All post ↔ post ⟨s, p.upper⟩ := by
  simp only [KrakenASL.Kraken.run, Instr.interp, Operation.interp, exec_all]
  exact Iff.rfl

/-! ## Agreement -/

/-- A class whose every behaviour leaves the state alone agrees with Kraken's `PRFM`. -/
theorem prfm_matches [Kraken.Labels] (op : PrefetchOp) (a : AddrExpr) (p : Std.Rco Int64) (e : Enc)
    (hm : e.cls.encodings.any (·.matches e.word) = true)
    (hcls : ∀ s σ, Inv σ → Rel ⟨s, p.lower⟩ σ →
      ((e.cls.run ⟨32, e.word⟩).run σ).All (fun q => q.2 = σ) (fun _ => False)) :
    SoundForAnyPC ⟨.W64, .PRFM op a⟩ e p ∧ CompleteForAnyPC ⟨.W64, .PRFM op a⟩ e p := by
  have hrun : ∀ s σ, Setting s p σ → (Arm.run e σ).All (fun q => q.2 = Branch.fallPost σ) (fun _ => False) :=
    fun s σ hs => arm_all e σ _ _ hm rfl rfl
      (hcls s _ (hs.inv.of_fixed rfl) (Branch.rel_kb s _ σ hs.rel))
  refine ⟨fun s σ post hs hk => ?_, fun s σ post hs harm => ?_⟩
  · rw [kraken_prfm] at hk
    obtain ⟨hi, hf, hr⟩ := Branch.fall_ok s p σ hs.inv hs.rel hs.len
    refine Outcome.All_mono _ (fun q hq => ?_) (fun _ h => h) (hrun s σ hs)
    obtain ⟨_, σ'⟩ := q
    simp only at hq
    subst hq
    exact ⟨hi, hf, _, hr, hk⟩
  · rw [kraken_prfm]
    obtain ⟨q, hq, hq'⟩ := Outcome.exists_of_All_All _ (hrun s σ hs.toSetting) harm
    obtain ⟨_, σ'⟩ := q
    simp only at hq'
    subst hq'
    exact hq _ (Branch.fall_ok s p σ hs.inv hs.rel hs.len).2.2

theorem prfm_imm_match (imm12 : BitVec 12) (rn rt : BitVec 5) :
    (Cls.encodings .instr_prfm_imm).any (·.matches (ldStUoffWord MemWidth.W64.sizeField 2 imm12 rn rt)) =
      true := by
  simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, Bool.or_false, beq_iff_eq]
  ext i hi
  simp only [ldStUoffWord, MemWidth.sizeField, BitVec.getElem_and, BitVec.getElem_append]
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> first | omega | simp

/-- The bits of `Rt` that `PRFM` (register offset)'s exclusion reads, in its word. -/
theorem prfmReg_rt (rm : BitVec 5) (t : MemExtendType) (sh : BitVec 1) (rn rt : BitVec 5) :
    ldStRegWord MemWidth.W64.sizeField 2 rm t.option sh rn rt &&& 0x00000018#32 =
      rt.setWidth 32 &&& 0x00000018#32 := by
  cases t <;>
  · ext i hi
    simp only [ldStRegWord, MemWidth.sizeField, MemExtendType.option, BitVec.getElem_and,
      BitVec.getElem_append, BitVec.getElem_setWidth]
    rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
      first | omega | simp

/-- A prefetch (register offset) word matches its class: the fixed bits, and the exclusion (`Rt` is
not `11xxx`, the space of `RPRFM`), which every prefetch operation meets. -/
theorem prfm_reg_match (rm : BitVec 5) (t : MemExtendType) (sh : BitVec 1) (rn : BitVec 5)
    (op : PrefetchOp) :
    (Cls.encodings .instr_prfm_reg).any
      (·.matches (ldStRegWord MemWidth.W64.sizeField 2 rm t.option sh rn (prfopField op))) = true := by
  simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_cons,
    List.all_nil, Bool.and_true, Bool.or_false, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
  refine ⟨?_, ?_⟩
  · cases t <;>
    · ext i hi
      simp only [ldStRegWord, MemWidth.sizeField, MemExtendType.option, BitVec.getElem_and,
        BitVec.getElem_append]
      rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> first | omega | simp
  · rw [prfmReg_rt]
    cases op <;> decide

theorem prfm_imm_matches [Kraken.Labels] (op : PrefetchOp) (base : RegOrSp .W64) (c : ConstExpr)
    (p : Std.Rco Int64) (e : Enc)
    (he : e ∈ encode ⟨.W64, .PRFM op ⟨base, .imm ⟨c, none⟩⟩⟩ (·.interp! p)) :
    SoundForAnyPC ⟨.W64, .PRFM op ⟨base, .imm ⟨c, none⟩⟩⟩ e p ∧
      CompleteForAnyPC ⟨.W64, .PRFM op ⟨base, .imm ⟨c, none⟩⟩⟩ e p := by
  simp only [encode, encodeRegN, encodePrfm] at he
  obtain ⟨imm12, rfl⟩ := ldStUoffEnc_mem he
  exact prfm_matches op _ p _ (prfm_imm_match _ _ _) (fun s σ h hrel =>
    prfm_imm_all σ h (by rw [hrel.sp]; rfl) (fun r => by rw [hrel.gpr r]; rfl) imm12 base _)

theorem prfm_reg_matches [Kraken.Labels] (op : PrefetchOp) (base : RegOrSp .W64) (er : MemExtRegExpr)
    (p : Std.Rco Int64) (e : Enc)
    (he : e ∈ encode ⟨.W64, .PRFM op ⟨base, .reg er⟩⟩ (·.interp! p)) :
    SoundForAnyPC ⟨.W64, .PRFM op ⟨base, .reg er⟩⟩ e p ∧ CompleteForAnyPC ⟨.W64, .PRFM op ⟨base, .reg er⟩⟩ e p := by
  simp only [encode, encodeRegN, encodePrfm] at he
  obtain ⟨sh, hsh, rfl⟩ := LdrStrReg.enc_mem (w := .W64) he
  exact prfm_matches op _ p _ (prfm_reg_match _ _ _ _ op) (fun s σ h hrel =>
    prfm_reg_all σ h s _ hrel (by rw [hrel.sp]; rfl) (fun r => by rw [hrel.gpr r]; rfl) er sh hsh base _)

/-! ## For the headline -/

theorem prfm_matchesASL (op : PrefetchOp) (a : AddrExpr) (hs : Instr.inScope ⟨.W64, .PRFM op a⟩ = true) :
    MatchesASLAnyPC ⟨.W64, .PRFM op a⟩ := by
  rcases a with ⟨base, ⟨c, _ | ix⟩ | er⟩
  · exact ⟨fun _ p e he => (prfm_imm_matches op base c p e he).1,
      fun _ _ p e he => (prfm_imm_matches op base c p e he).2⟩
  · exact absurd hs
      (by simp [Instr.inScope, Instr.inScopeRegN, Instr.inScopePrfm, Instr.inScopePair, Instr.inScopeBarrier])
  · exact ⟨fun _ p e he => (prfm_reg_matches op base er p e he).1,
      fun _ _ p e he => (prfm_reg_matches op base er p e he).2⟩

theorem prfm_encode_iff (op : PrefetchOp) (a : AddrExpr) (val : ConstExpr → Int64) :
    encode ⟨.W64, .PRFM op a⟩ val ≠ [] ↔
      (Instr.inScope ⟨.W64, .PRFM op a⟩ && Instr.isEncodable ⟨.W64, .PRFM op a⟩ val) = true := by
  rcases a with ⟨base, ⟨c, _ | ix⟩ | er⟩
  · simp only [encode, encodeRegN, encodePrfm, Instr.inScope, Instr.inScopeRegN, Instr.inScopePrfm,
      Instr.isEncodable, Instr.isEncodableRegN, Instr.isEncodablePrfm, ldStUoffEnc, Bool.true_and]
    split <;> simp_all
  · exact iff_of_false (fun h => h rfl)
      (by simp [Instr.inScope, Instr.inScopeRegN, Instr.inScopePrfm, Instr.inScopePair, Instr.inScopeBarrier])
  · simp only [encode, encodeRegN, encodePrfm, Instr.inScope, Instr.inScopeRegN, Instr.inScopePrfm,
      Instr.isEncodable, Instr.isEncodableRegN, Instr.isEncodablePrfm, ldStRegEnc, Bool.true_and]
    split <;> simp_all

end KrakenASL.Proofs.Prfm
