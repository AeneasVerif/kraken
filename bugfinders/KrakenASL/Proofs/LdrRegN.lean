module

public import KrakenASL.Proofs.LdrNarrow
public import KrakenASL.Proofs.LdrStrReg
import all Kraken.Mem

/-! # Byte, halfword and sign-extending loads and stores (register offset)

`LDRB`, `STRB`, `LDRH`, `STRH`, `LDRSB`, `LDRSH` (both widths) and `LDRSW` with an index register,
extended (`UXTW`, `SXTW`, `LSL`/`UXTX`, `SXTX`) and shifted by 0 or the access size's log2 (a byte
access: by 0 only; the spec ignores `S` there, and the encoder sets it, as assemblers do for the
`#0` Kraken prints). Every class has the same shape: make the access descriptor (tag-checked), read
the base (checking SP's alignment when it is SP), add the extended index, then a load tail
(`LdUr.ldTail`) or a store tail (`LdUr.stTail`): `LdrNarrow.nRun` without writeback. The generic
theorems `rld_matches` and `rst_matches` prove soundness and completeness from that shape; each
class supplies its run (`*_reg_eq`) and Kraken's step (`kraken_*_reg`). The index value is that of
`LdrStrReg` (`koff`, `LdrStrReg.kaddr`). -/

@[expose] public section

open Kraken.AArch64

namespace KrakenASL.Proofs.LdrRegN

open KrakenASL KrakenASL.Spec KrakenASL.Asl KrakenASL.Proofs KrakenASL.Proofs.LdrStr
open KrakenASL.Proofs.LdUr KrakenASL.Proofs.LdrNarrow KrakenASL.Proofs.LdrStrIdx
open KrakenASL.Proofs.LdrStrReg (koff memExt amtE addr_eq)

/-! ## The spec's side -/

/-- The spec's extended index, for Kraken's index expression. -/
theorem extend_run (σ : St) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ) (er : MemExtRegExpr) :
    (ExtendReg 64 ((zrField er.reg.reg).toNat : Int) (AddSubExt.extSpec (memExt er.ext.type))
      (AddSubExt.amt (amtE er.ext.amount) : Int)).run σ = .ok (⟨64, koff s.regs er⟩, σ) := by
  rw [koff, LdrStrReg.mem_extend_eq]
  exact AddSubExt.extendReg_run σ .W64 _ _ (AddSubExt.X_ext_run σ s pc hrel .W64 er.reg.reg) _ _

theorem byte_amt {a : MemExtendAmount} {sh : BitVec 1} (h : narrowShiftS .W8 a = some sh) :
    (AddSubExt.amt (amtE a) : Int) = 0 := by
  cases a <;> simp [narrowShiftS, amtE, AddSubExt.amt] at h ⊢

theorem extend_run0 (σ : St) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ) (er : MemExtRegExpr)
    (sh : BitVec 1) (hsh : narrowShiftS .W8 er.ext.amount = some sh) :
    (ExtendReg 64 ((zrField er.reg.reg).toNat : Int) (AddSubExt.extSpec (memExt er.ext.type)) 0).run σ =
      .ok (⟨64, koff s.regs er⟩, σ) := by
  have h0 := byte_amt hsh
  have := extend_run σ s pc hrel er
  rw [h0] at this
  exact this

theorem nshift_eq (mw : MemWidth) (k : Int) (hk : (mw = .W16 ∧ k = 1) ∨ (mw = .W32 ∧ k = 2))
    (a : MemExtendAmount) (sh : BitVec 1) (hsh : narrowShiftS mw a = some sh) :
    (if (⟨1, sh⟩ : Bits).eq (Bits.lit 1 1) = true then k else 0) = (AddSubExt.amt (amtE a) : Int) := by
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases a <;>
    simp [narrowShiftS, memShiftS] at hsh <;> subst hsh <;> rfl

theorem ldrb_reg_eq (σ : St) (h : Inv σ) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ)
    (er : MemExtRegExpr) (sh : BitVec 1) (hsh : narrowShiftS .W8 er.ext.amount = some sh) (rn rt : BitVec 5) :
    (Cls.run .instr_ldrb_reg ⟨32, ldStRegWord 0 1 (zrField er.reg.reg) er.ext.type.option sh rn rt⟩).run σ =
      nRun .MemOp_LOAD true rn.toNat rt.toNat none (koff s.regs er)
        (fun a => ldTail 8 32 «ZeroExtend-1» rt.toNat a) σ := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := LdrStrReg.fld 0 1 (zrField er.reg.reg) er.ext.type.option sh rn rt
  have hel := h.el0
  have hE := extend_run0 σ s pc hrel er sh hsh
  simp only [Cls.run]
  unfold instr_ldrb_reg
  simp only [Int.reduceSub, Int.reduceAdd]
  simp (disch := decide) only [slice_word]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, f7, f8, pure_bind]
  simp only [LdrStrReg.option_bit, pure_bind]
  rw [LdrStrReg.option_eq, AddSubExt.decodeExt]
  simp only [pure_bind]
  simp only [show (Bits.eq ⟨1, 1⟩ (Bits.lit 1 0)) = false from rfl, Bool.false_eq_true, ite_false, hu]
  simp only [bind_run, hE, Outcome.ok_bind', getThe_run, hel,
    show (!(Bits.eq ⟨2, 0⟩ (Bits.lit 2 0))) = false from rfl]
  unfold nRun
  congr 1; funext q
  simp only [hbeq, decide_eq_true_eq, withBase, nBody]
  split <;> rfl

theorem strb_reg_eq (σ : St) (h : Inv σ) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ)
    (er : MemExtRegExpr) (sh : BitVec 1) (hsh : narrowShiftS .W8 er.ext.amount = some sh) (rn rt : BitVec 5) :
    (Cls.run .instr_strb_reg ⟨32, ldStRegWord 0 0 (zrField er.reg.reg) er.ext.type.option sh rn rt⟩).run σ =
      nRun .MemOp_STORE true rn.toNat rt.toNat none (koff s.regs er)
        (fun a => stTail 8 rt.toNat a) σ := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := LdrStrReg.fld 0 0 (zrField er.reg.reg) er.ext.type.option sh rn rt
  have hel := h.el0
  have hE := extend_run0 σ s pc hrel er sh hsh
  simp only [Cls.run]
  unfold instr_strb_reg
  simp only [Int.reduceSub, Int.reduceAdd]
  simp (disch := decide) only [slice_word]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, f7, f8, pure_bind]
  simp only [LdrStrReg.option_bit, pure_bind]
  rw [LdrStrReg.option_eq, AddSubExt.decodeExt]
  simp only [pure_bind]
  simp only [show (Bits.eq ⟨1, 1⟩ (Bits.lit 1 0)) = false from rfl, Bool.false_eq_true, ite_false, hu]
  simp only [bind_run, hE, Outcome.ok_bind', getThe_run, hel,
    show (!(Bits.eq ⟨2, 0⟩ (Bits.lit 2 0))) = false from rfl]
  unfold nRun
  congr 1; funext q
  simp only [hbeq, decide_eq_true_eq, withBase, nBody]
  split <;> rfl

theorem ldrh_reg_eq (σ : St) (h : Inv σ) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ)
    (er : MemExtRegExpr) (sh : BitVec 1) (hsh : narrowShiftS .W16 er.ext.amount = some sh) (rn rt : BitVec 5) :
    (Cls.run .instr_ldrh_reg ⟨32, ldStRegWord 1 1 (zrField er.reg.reg) er.ext.type.option sh rn rt⟩).run σ =
      nRun .MemOp_LOAD true rn.toNat rt.toNat none (koff s.regs er)
        (fun a => ldTail 16 32 «ZeroExtend-1» rt.toNat a) σ := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := LdrStrReg.fld 1 1 (zrField er.reg.reg) er.ext.type.option sh rn rt
  have hel := h.el0
  have hE := extend_run σ s pc hrel er
  have hsft := nshift_eq .W16 1 (.inl ⟨rfl, rfl⟩) er.ext.amount sh hsh
  simp only [Cls.run]
  unfold instr_ldrh_reg
  simp only [Int.reduceSub, Int.reduceAdd]
  simp (disch := decide) only [slice_word]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, f7, f8, pure_bind]
  simp only [LdrStrReg.option_bit, pure_bind]
  rw [LdrStrReg.option_eq, AddSubExt.decodeExt]
  simp only [pure_bind]
  simp only [show (Bits.eq ⟨1, 1⟩ (Bits.lit 1 0)) = false from rfl, Bool.false_eq_true, ite_false, hu]
  simp only [bind_run, hsft, hE, Outcome.ok_bind', getThe_run, hel,
    show (!(Bits.eq ⟨2, 0⟩ (Bits.lit 2 0))) = false from rfl]
  unfold nRun
  congr 1; funext q
  simp only [hbeq, decide_eq_true_eq, withBase, nBody]
  split <;> rfl

theorem strh_reg_eq (σ : St) (h : Inv σ) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ)
    (er : MemExtRegExpr) (sh : BitVec 1) (hsh : narrowShiftS .W16 er.ext.amount = some sh) (rn rt : BitVec 5) :
    (Cls.run .instr_strh_reg ⟨32, ldStRegWord 1 0 (zrField er.reg.reg) er.ext.type.option sh rn rt⟩).run σ =
      nRun .MemOp_STORE true rn.toNat rt.toNat none (koff s.regs er)
        (fun a => stTail 16 rt.toNat a) σ := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := LdrStrReg.fld 1 0 (zrField er.reg.reg) er.ext.type.option sh rn rt
  have hel := h.el0
  have hE := extend_run σ s pc hrel er
  have hsft := nshift_eq .W16 1 (.inl ⟨rfl, rfl⟩) er.ext.amount sh hsh
  simp only [Cls.run]
  unfold instr_strh_reg
  simp only [Int.reduceSub, Int.reduceAdd]
  simp (disch := decide) only [slice_word]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, f7, f8, pure_bind]
  simp only [LdrStrReg.option_bit, pure_bind]
  rw [LdrStrReg.option_eq, AddSubExt.decodeExt]
  simp only [pure_bind]
  simp only [show (Bits.eq ⟨1, 1⟩ (Bits.lit 1 0)) = false from rfl, Bool.false_eq_true, ite_false, hu]
  simp only [bind_run, hsft, hE, Outcome.ok_bind', getThe_run, hel,
    show (!(Bits.eq ⟨2, 0⟩ (Bits.lit 2 0))) = false from rfl]
  unfold nRun
  congr 1; funext q
  simp only [hbeq, decide_eq_true_eq, withBase, nBody]
  split <;> rfl

theorem ldrsb_reg_eq (σ : St) (h : Inv σ) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ)
    (w : RegWidth) (er : MemExtRegExpr) (sh : BitVec 1) (hsh : narrowShiftS .W8 er.ext.amount = some sh)
    (rn rt : BitVec 5) :
    (Cls.run .instr_ldrsb_reg ⟨32, ldStRegWord 0 (sxOpc w) (zrField er.reg.reg) er.ext.type.option sh rn rt⟩).run σ =
      nRun .MemOp_LOAD true rn.toNat rt.toNat none (koff s.regs er)
        (fun a => ldTail 8 (w.bits : Int) «SignExtend-1» rt.toNat a) σ := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ :=
    LdrStrReg.fld 0 (sxOpc w) (zrField er.reg.reg) er.ext.type.option sh rn rt
  have hel := h.el0
  have hE := extend_run0 σ s pc hrel er sh hsh
  simp only [Cls.run]
  unfold instr_ldrsb_reg
  simp only [Int.reduceSub, Int.reduceAdd]
  simp (disch := decide) only [slice_word]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, f7, f8, pure_bind]
  simp only [LdrStrReg.option_bit, pure_bind]
  rw [LdrStrReg.option_eq, AddSubExt.decodeExt]
  simp only [pure_bind]
  simp only [show (Bits.eq ⟨1, 1⟩ (Bits.lit 1 0)) = false from rfl, Bool.false_eq_true, ite_false, hu,
    slice_opc]
  cases w <;>
  · simp only [sxOpc, show ((⟨1, (2 : BitVec 2).setWidth 1⟩ : Bits).UInt) = 0 from rfl,
      show ((⟨1, (3 : BitVec 2).setWidth 1⟩ : Bits).UInt) = 1 from rfl,
      show (shr 64 0 : M Int) = pure 64 by rfl, show (shr 64 1 : M Int) = pure 32 by rfl, pure_bind]
    simp only [bind_run, hE, Outcome.ok_bind', getThe_run, hel,
      show (!(Bits.eq ⟨2, 0⟩ (Bits.lit 2 0))) = false from rfl]
    unfold nRun
    congr 1; funext q
    simp only [hbeq, decide_eq_true_eq, withBase, nBody]
    split <;> rfl

theorem ldrsh_reg_eq (σ : St) (h : Inv σ) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ)
    (w : RegWidth) (er : MemExtRegExpr) (sh : BitVec 1) (hsh : narrowShiftS .W16 er.ext.amount = some sh)
    (rn rt : BitVec 5) :
    (Cls.run .instr_ldrsh_reg ⟨32, ldStRegWord 1 (sxOpc w) (zrField er.reg.reg) er.ext.type.option sh rn rt⟩).run σ =
      nRun .MemOp_LOAD true rn.toNat rt.toNat none (koff s.regs er)
        (fun a => ldTail 16 (w.bits : Int) «SignExtend-1» rt.toNat a) σ := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ :=
    LdrStrReg.fld 1 (sxOpc w) (zrField er.reg.reg) er.ext.type.option sh rn rt
  have hel := h.el0
  have hE := extend_run σ s pc hrel er
  have hsft := nshift_eq .W16 1 (.inl ⟨rfl, rfl⟩) er.ext.amount sh hsh
  simp only [Cls.run]
  unfold instr_ldrsh_reg
  simp only [Int.reduceSub, Int.reduceAdd]
  simp (disch := decide) only [slice_word]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, f7, f8, pure_bind]
  simp only [LdrStrReg.option_bit, pure_bind]
  rw [LdrStrReg.option_eq, AddSubExt.decodeExt]
  simp only [pure_bind]
  simp only [show (Bits.eq ⟨1, 1⟩ (Bits.lit 1 0)) = false from rfl, Bool.false_eq_true, ite_false, hu,
    slice_opc]
  cases w <;>
  · simp only [sxOpc, show ((⟨1, (2 : BitVec 2).setWidth 1⟩ : Bits).UInt) = 0 from rfl,
      show ((⟨1, (3 : BitVec 2).setWidth 1⟩ : Bits).UInt) = 1 from rfl,
      show (shr 64 0 : M Int) = pure 64 by rfl, show (shr 64 1 : M Int) = pure 32 by rfl, pure_bind]
    simp only [bind_run, hsft, hE, Outcome.ok_bind', getThe_run, hel,
      show (!(Bits.eq ⟨2, 0⟩ (Bits.lit 2 0))) = false from rfl]
    unfold nRun
    congr 1; funext q
    simp only [hbeq, decide_eq_true_eq, withBase, nBody]
    split <;> rfl

theorem ldrsw_reg_eq (σ : St) (h : Inv σ) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ)
    (er : MemExtRegExpr) (sh : BitVec 1) (hsh : narrowShiftS .W32 er.ext.amount = some sh) (rn rt : BitVec 5) :
    (Cls.run .instr_ldrsw_reg ⟨32, ldStRegWord 2 2 (zrField er.reg.reg) er.ext.type.option sh rn rt⟩).run σ =
      nRun .MemOp_LOAD true rn.toNat rt.toNat none (koff s.regs er)
        (fun a => ldTail 32 64 «SignExtend-1» rt.toNat a) σ := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := LdrStrReg.fld 2 2 (zrField er.reg.reg) er.ext.type.option sh rn rt
  have hel := h.el0
  have hE := extend_run σ s pc hrel er
  have hsft := nshift_eq .W32 2 (.inr ⟨rfl, rfl⟩) er.ext.amount sh hsh
  simp only [Cls.run]
  unfold instr_ldrsw_reg
  simp only [Int.reduceSub, Int.reduceAdd]
  simp (disch := decide) only [slice_word]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, f7, f8, pure_bind]
  simp only [LdrStrReg.option_bit, pure_bind]
  rw [LdrStrReg.option_eq, AddSubExt.decodeExt]
  simp only [pure_bind]
  simp only [show (Bits.eq ⟨1, 1⟩ (Bits.lit 1 0)) = false from rfl, Bool.false_eq_true, ite_false, hu]
  simp only [bind_run, hsft, hE, Outcome.ok_bind', getThe_run, hel,
    show (!(Bits.eq ⟨2, 0⟩ (Bits.lit 2 0))) = false from rfl]
  unfold nRun
  congr 1; funext q
  simp only [hbeq, decide_eq_true_eq, withBase, nBody]
  split <;> rfl

/-! ## Kraken's side -/

theorem kraken_rload [Kraken.Labels] (mw : MemWidth) (base : RegOrSp .W64) (er : MemExtRegExpr)
    (s : MachineData) (p : Std.Rco Int64) (ret : mw.type → MachineData → Effects)
    (post : MachineState → Prop) :
    (AddrExpr.interpLoad (w := mw) ⟨base, .reg er⟩ s p ret).All post ↔
      StackFine s base ∧ ∃ bs, Mem.loadBytes s.dmem (LdrStrReg.kaddr s base er) mw.bytes = some bs ∧
        (ret (BitVec.ofNat mw.bits (Nat.ofBytes bs)) s).All post := by
  have body : (s.load (LdrStrReg.kaddr s base er) mw ret).All post ↔
      ∃ bs, Mem.loadBytes s.dmem (LdrStrReg.kaddr s base er) mw.bytes = some bs ∧
        (ret (BitVec.ofNat mw.bits (Nat.ofBytes bs)) s).All post := by
    simp only [MachineData.load_eq]
    rw [Kraken.Effects.All_require_read_access]
    split
    · rename_i i heq
      simp only [_root_.Mem.loadInt] at heq
      obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.mp heq
      constructor
      · intro hp; exact ⟨bs, hbs, by simpa [Int.ofBytes_eq] using hp⟩
      · rintro ⟨bs', hbs', hp⟩
        rw [hbs] at hbs'; cases hbs'
        simpa [Int.ofBytes_eq] using hp
    · rename_i heq
      simp only [_root_.Mem.loadInt] at heq
      simp only [Kraken.Effects.All, false_iff, not_exists, not_and]
      intro bs hbs; simp [hbs] at heq
  obtain ⟨b, _⟩ := base
  cases b with
  | SP =>
    simp only [AddrExpr.interpLoad, AddrExpr.checkSPAlignment, AddrExpr.eval, StackFine, RegOrSp.base,
      MemExtRegExpr.interp]
    rw [show (RegOrSp.SP : RegOrSp .W64) = RegOrSp.low .SP .W64 from rfl, getSP, sp_bne]
    by_cases ha : s.regs.SP.toBitVec.toNat % 16 = 0
    · simp only [ha, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, true_implies, true_and]
      rw [← body]; simp only [LdrStrReg.kaddr, getSP]; try rfl
    · simp only [UInt64.toNat_toBitVec] at ha
      simp [ha, Kraken.Effects.All]
  | reg x =>
    simp only [AddrExpr.interpLoad, AddrExpr.checkSPAlignment, AddrExpr.eval, StackFine, RegOrSp.base,
      MemExtRegExpr.interp, reduceCtorEq, false_implies, true_and]
    rw [← body]; rfl

theorem kraken_rstore [Kraken.Labels] (mw : MemWidth) (base : RegOrSp .W64) (er : MemExtRegExpr)
    (s : MachineData) (p : Std.Rco Int64) (v : mw.type) (next : MachineData → Effects)
    (post : MachineState → Prop) :
    (AddrExpr.interpStore (w := mw) ⟨base, .reg er⟩ s p v next).All post ↔
      StackFine s base ∧ (∃ bs, Mem.loadBytes s.dmem (LdrStrReg.kaddr s base er) mw.bytes = some bs) ∧
        (next { s with dmem := Mem.storeInt s.dmem (LdrStrReg.kaddr s base er) mw.bytes v.toInt }).All post := by
  have body : (s.store (LdrStrReg.kaddr s base er) v next).All post ↔
      (∃ bs, Mem.loadBytes s.dmem (LdrStrReg.kaddr s base er) mw.bytes = some bs) ∧
        (next { s with dmem := Mem.storeInt s.dmem (LdrStrReg.kaddr s base er) mw.bytes v.toInt }).All post := by
    simp only [MachineData.store_eq]
    rw [Kraken.Effects.All_require_write_access]
    split
    · rename_i i heq
      simp only [_root_.Mem.loadInt, Option.map_eq_some_iff] at heq
      obtain ⟨bs, hbs, -⟩ := heq
      exact ⟨fun hp => ⟨⟨bs, hbs⟩, hp⟩, fun h => h.2⟩
    · rename_i heq
      simp only [_root_.Mem.loadInt, Option.map_eq_none_iff] at heq
      simp [heq, Kraken.Effects.All]
  obtain ⟨b, _⟩ := base
  cases b with
  | SP =>
    simp only [AddrExpr.interpStore, AddrExpr.checkSPAlignment, AddrExpr.eval, StackFine, RegOrSp.base,
      MemExtRegExpr.interp]
    rw [show (RegOrSp.SP : RegOrSp .W64) = RegOrSp.low .SP .W64 from rfl, getSP, sp_bne]
    by_cases ha : s.regs.SP.toBitVec.toNat % 16 = 0
    · simp only [ha, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, true_implies, true_and]
      rw [← body]; simp only [LdrStrReg.kaddr, getSP]; try rfl
    · simp only [UInt64.toNat_toBitVec] at ha
      simp [ha, Kraken.Effects.All]
  | reg x =>
    simp only [AddrExpr.interpStore, AddrExpr.checkSPAlignment, AddrExpr.eval, StackFine, RegOrSp.base,
      MemExtRegExpr.interp, reduceCtorEq, false_implies, true_and]
    rw [← body]; rfl

theorem kraken_ldrb_reg [Kraken.Labels] (dst : RegOrZr .W32) (base : RegOrSp .W64) (er : MemExtRegExpr)
    (p : Std.Rco Int64) (s : MachineData) (post : MachineState → Prop) :
    (KrakenASL.Kraken.run ⟨.W32, .LDRB dst ⟨base, .reg er⟩⟩ s p).All post ↔
      StackFine s base ∧ ∃ bs, Mem.loadBytes s.dmem (LdrStrReg.kaddr s base er) 1 = some bs ∧
        post ⟨{ s with
          regs := s.regs.setRegOrZr dst ((BitVec.ofNat 8 (Nat.ofBytes bs)).zeroExtend 32) }, p.upper⟩ := by
  simp only [KrakenASL.Kraken.run, Instr.interp, Operation.interp, exec_all]
  rw [kraken_rload]
  exact Iff.rfl

theorem kraken_ldrh_reg [Kraken.Labels] (dst : RegOrZr .W32) (base : RegOrSp .W64) (er : MemExtRegExpr)
    (p : Std.Rco Int64) (s : MachineData) (post : MachineState → Prop) :
    (KrakenASL.Kraken.run ⟨.W32, .LDRH dst ⟨base, .reg er⟩⟩ s p).All post ↔
      StackFine s base ∧ ∃ bs, Mem.loadBytes s.dmem (LdrStrReg.kaddr s base er) 2 = some bs ∧
        post ⟨{ s with
          regs := s.regs.setRegOrZr dst ((BitVec.ofNat 16 (Nat.ofBytes bs)).zeroExtend 32) }, p.upper⟩ := by
  simp only [KrakenASL.Kraken.run, Instr.interp, Operation.interp, exec_all]
  rw [kraken_rload]
  exact Iff.rfl

theorem kraken_ldrsb_reg [Kraken.Labels] {w : RegWidth} (dst : RegOrZr w) (base : RegOrSp .W64)
    (er : MemExtRegExpr) (p : Std.Rco Int64) (s : MachineData) (post : MachineState → Prop) :
    (KrakenASL.Kraken.run ⟨w, .LDRSB dst ⟨base, .reg er⟩⟩ s p).All post ↔
      StackFine s base ∧ ∃ bs, Mem.loadBytes s.dmem (LdrStrReg.kaddr s base er) 1 = some bs ∧
        post ⟨{ s with
          regs := s.regs.setRegOrZr dst ((BitVec.ofNat 8 (Nat.ofBytes bs)).signExtend w.bits) }, p.upper⟩ := by
  simp only [KrakenASL.Kraken.run, Instr.interp, Operation.interp, exec_all]
  rw [kraken_rload]
  exact Iff.rfl

theorem kraken_ldrsh_reg [Kraken.Labels] {w : RegWidth} (dst : RegOrZr w) (base : RegOrSp .W64)
    (er : MemExtRegExpr) (p : Std.Rco Int64) (s : MachineData) (post : MachineState → Prop) :
    (KrakenASL.Kraken.run ⟨w, .LDRSH dst ⟨base, .reg er⟩⟩ s p).All post ↔
      StackFine s base ∧ ∃ bs, Mem.loadBytes s.dmem (LdrStrReg.kaddr s base er) 2 = some bs ∧
        post ⟨{ s with
          regs := s.regs.setRegOrZr dst ((BitVec.ofNat 16 (Nat.ofBytes bs)).signExtend w.bits) }, p.upper⟩ := by
  simp only [KrakenASL.Kraken.run, Instr.interp, Operation.interp, exec_all]
  rw [kraken_rload]
  exact Iff.rfl

theorem kraken_ldrsw_reg [Kraken.Labels] (dst : RegOrZr .W64) (base : RegOrSp .W64) (er : MemExtRegExpr)
    (p : Std.Rco Int64) (s : MachineData) (post : MachineState → Prop) :
    (KrakenASL.Kraken.run ⟨.W64, .LDRSW dst (.addr ⟨base, .reg er⟩)⟩ s p).All post ↔
      StackFine s base ∧ ∃ bs, Mem.loadBytes s.dmem (LdrStrReg.kaddr s base er) 4 = some bs ∧
        post ⟨{ s with
          regs := s.regs.setRegOrZr dst ((BitVec.ofNat 32 (Nat.ofBytes bs)).signExtend 64) }, p.upper⟩ := by
  simp only [KrakenASL.Kraken.run, Instr.interp, Operation.interp, exec_all, AddrOrLit.interpLoad]
  rw [kraken_rload]
  exact Iff.rfl

theorem kraken_strb_reg [Kraken.Labels] (src : RegOrZr .W32) (base : RegOrSp .W64) (er : MemExtRegExpr)
    (p : Std.Rco Int64) (s : MachineData) (post : MachineState → Prop) :
    (KrakenASL.Kraken.run ⟨.W32, .STRB src ⟨base, .reg er⟩⟩ s p).All post ↔
      StackFine s base ∧ (∃ bs, Mem.loadBytes s.dmem (LdrStrReg.kaddr s base er) 1 = some bs) ∧
        post ⟨{ s with
          dmem := Mem.storeInt s.dmem (LdrStrReg.kaddr s base er) 1 ((s.regs.getRegOrZr src).take 8).toInt },
          p.upper⟩ := by
  simp only [KrakenASL.Kraken.run, Instr.interp, Operation.interp, exec_all]
  rw [kraken_rstore]
  exact Iff.rfl

theorem kraken_strh_reg [Kraken.Labels] (src : RegOrZr .W32) (base : RegOrSp .W64) (er : MemExtRegExpr)
    (p : Std.Rco Int64) (s : MachineData) (post : MachineState → Prop) :
    (KrakenASL.Kraken.run ⟨.W32, .STRH src ⟨base, .reg er⟩⟩ s p).All post ↔
      StackFine s base ∧ (∃ bs, Mem.loadBytes s.dmem (LdrStrReg.kaddr s base er) 2 = some bs) ∧
        post ⟨{ s with
          dmem := Mem.storeInt s.dmem (LdrStrReg.kaddr s base er) 2 ((s.regs.getRegOrZr src).take 16).toInt },
          p.upper⟩ := by
  simp only [KrakenASL.Kraken.run, Instr.interp, Operation.interp, exec_all]
  rw [kraken_rstore]
  exact Iff.rfl

/-! ## Agreement, for any class of the shape -/

theorem rld_matches [Kraken.Labels] {w : RegWidth} (i : Instr) (dst : RegOrZr w) (base : RegOrSp .W64)
    (er : MemExtRegExpr) (p : Std.Rco Int64) (cls : Cls) (word : BitVec 32) (kb : Nat)
    (hk : kb = 1 ∨ kb = 2 ∨ kb = 4 ∨ kb = 8) (ext : Int → Int → Bits → Spec.M Bits)
    (F : List UInt8 → BitVec w.bits)
    (hmatch : cls.encodings.any (·.matches word) = true)
    (hcls : ∀ s pc σ, Inv σ → Rel ⟨s, pc⟩ σ → (Cls.run cls ⟨32, word⟩).run σ =
      nRun .MemOp_LOAD true (regField base).toNat (zrField dst).toNat none (koff s.regs er)
        (fun a => ldTail ((8 * kb : Nat) : Int) (w.bits : Int) ext (zrField dst).toNat a) σ)
    (hext : ∀ σ bs, (ext (w.bits : Int) ((8 * kb : Nat) : Int)
      ⟨8 * kb, BitVec.ofNat (8 * kb) (Nat.ofBytes bs)⟩).run σ = .ok (⟨w.bits, F bs⟩, σ))
    (hK : ∀ s post, (KrakenASL.Kraken.run i s p).All post ↔
      StackFine s base ∧ ∃ bs, Mem.loadBytes s.dmem (LdrStrReg.kaddr s base er) kb = some bs ∧
        post ⟨{ s with regs := s.regs.setRegOrZr dst (F bs) }, p.upper⟩)
    (hsp : base.base = .SP → i.spBase = true) :
    SoundForAnyPC i ⟨cls, word⟩ p ∧ CompleteForAnyPC i ⟨cls, word⟩ p := by
  have setup : ∀ s σ, Setting s p σ →
      Inv { σ with krakenBranched := false } ∧ Rel ⟨s, p.lower⟩ { σ with krakenBranched := false } ∧
      ({ σ with krakenBranched := false } : St)._SP_EL0.w = 64 ∧
      (∀ r : XReg, (({ σ with krakenBranched := false } : St)._R r.num).w = 64) ∧
      nAcc none (baseVal { σ with krakenBranched := false } (regField base).toNat) (koff s.regs er) =
        LdrStrReg.kaddr s base er := by
    intro s σ hs
    have hrel0 := Branch.rel_kb s _ σ hs.rel
    exact ⟨hs.inv.of_fixed rfl, hrel0, by rw [hrel0.sp]; rfl, fun r => by rw [hrel0.gpr r]; rfl,
      addr_eq s _ _ hrel0 base er⟩
  have hfin : ∀ (σ : St) (v : BitVec 64),
      { MovWide.wr { σ with krakenBranched := false } (zrField dst).toNat v with
        «_PC» := (MovWide.wr { σ with krakenBranched := false } (zrField dst).toNat v)._PC.add
          (Bits.lit 64 4) } = MovWide.movPost σ (zrField dst).toNat v := by
    intro σ v
    unfold MovWide.movPost MovWide.wr
    split <;> rfl
  have hkb : ∀ (σ : St) (v : BitVec 64),
      (MovWide.wr { σ with krakenBranched := false } (zrField dst).toNat v).krakenBranched = false := by
    intro σ v
    unfold MovWide.wr
    split <;> rfl
  have hrun : ∀ s σ (bs : List UInt8), Setting s p σ → StackFine s base →
      Mem.loadBytes s.dmem (LdrStrReg.kaddr s base er) kb = some bs →
      (Arm.run ⟨cls, word⟩ σ).All
        (fun q => q.2 = MovWide.movPost σ (zrField dst).toNat ((F bs).setWidth 64)) (fun _ => False) := by
    intro s σ bs hs hst hbs
    obtain ⟨hi0, hrel0, hsp0, hR0, hadd⟩ := setup s σ hs
    have hl : ({ σ with krakenBranched := false } : St).mem.loadBytes
        (nAcc none (baseVal { σ with krakenBranched := false } (regField base).toNat) (koff s.regs er))
          kb = some bs := by
      rw [hadd, hrel0.mem]; exact hbs
    have h1 := nld_all _ hi0 base hsp0 hR0 (fun h => .inl (hal_of s _ _ hrel0 base hst h)) none true
      (koff s.regs er) kb hk
      dst ext bs (F bs) hl hrel0.memLowσ (fun σ' => hext σ' bs)
    rw [← hcls s _ _ hi0 hrel0] at h1
    exact arm_all ⟨cls, word⟩ σ _ _ hmatch (hkb σ _) (hfin σ _) h1
  refine ⟨fun s σ post hs hk => ?_, fun s σ post hs harm => ?_⟩
  · rw [hK] at hk
    obtain ⟨hst, bs, hbs, hpost⟩ := hk
    refine Outcome.All_mono _ (fun q hq => ?_) (fun _ h => h) (hrun s σ bs hs hst hbs)
    obtain ⟨_, σ'⟩ := q
    simp only at hq
    subst hq
    obtain ⟨hi, hf, hfr⟩ := MovWide.inv_post σ _ _ hs.inv
    exact ⟨hi, hf, hfr, _, MovWide.rel_post s p.lower p.upper σ hs.rel dst _ (by rw [hs.len]; simp), hpost⟩
  · rw [hK]
    obtain ⟨hi0, hrel0, hsp0, hR0, hadd⟩ := setup s σ hs.toSetting
    have hst : StackFine s base := by
      refine stackFine_of s σ base (fun hb => hs.pre (hsp hb))
        (fun hc hb ha => ?_)
      obtain ⟨r, _⟩ := base
      cases hb
      apply Outcome.not_All_of_Bad _ (arm_bad _ σ hmatch ?_) harm
      rw [hcls s _ _ hi0 hrel0]
      exact nsp_bad _ hi0 _ _ _ _ _ _ _ (by rw [hrel0.sp]; rfl)
        (StackAlignChecked.krakenBranched false hc) ha
    have hal := hal_of s _ _ hrel0 base hst
    obtain ⟨bs, hbs⟩ : ∃ bs, Mem.loadBytes s.dmem (LdrStrReg.kaddr s base er) kb = some bs := by
      cases hmap : Asl.Mem.mapped ({ σ with krakenBranched := false } : St).mem
          (nAcc none (baseVal { σ with krakenBranched := false } (regField base).toNat) (koff s.regs er)) kb
      · exfalso
        apply Outcome.not_All_of_Bad _ (arm_bad _ σ hmatch ?_) harm
        rw [hcls s _ _ hi0 hrel0]
        exact nld_bad _ hi0 base hsp0 hR0 hal none true (koff s.regs er) kb hk _ ext _ hmap
      · obtain ⟨bs, hb⟩ := loadBytes_of_mapped hmap
        rw [hadd, hrel0.mem] at hb
        exact ⟨bs, hb⟩
    refine ⟨hst, bs, hbs, ?_⟩
    obtain ⟨q, hq, hq'⟩ := Outcome.exists_of_All_All _ (hrun s σ bs hs.toSetting hst hbs) harm
    obtain ⟨_, σ'⟩ := q
    simp only at hq'
    subst hq'
    exact hq _ (MovWide.rel_post s p.lower p.upper σ hs.rel dst _ (by rw [hs.len]; simp))

theorem rst_matches [Kraken.Labels] {w : RegWidth} (i : Instr) (src : RegOrZr w) (base : RegOrSp .W64)
    (er : MemExtRegExpr) (p : Std.Rco Int64) (cls : Cls) (word : BitVec 32) (kb : Nat)
    (hk : kb = 1 ∨ kb = 2 ∨ kb = 4 ∨ kb = 8) (V : MachineData → BitVec (8 * kb))
    (hmatch : cls.encodings.any (·.matches word) = true)
    (hcls : ∀ s pc σ, Inv σ → Rel ⟨s, pc⟩ σ → (Cls.run cls ⟨32, word⟩).run σ =
      nRun .MemOp_STORE true (regField base).toNat (zrField src).toNat none (koff s.regs er)
        (fun a => stTail ((8 * kb : Nat) : Int) (zrField src).toNat a) σ)
    (hV : ∀ s pc σ, Rel ⟨s, pc⟩ σ → xval σ (zrField src).toNat (8 * kb) = V s)
    (hK : ∀ s post, (KrakenASL.Kraken.run i s p).All post ↔
      StackFine s base ∧ (∃ bs, Mem.loadBytes s.dmem (LdrStrReg.kaddr s base er) kb = some bs) ∧
        post ⟨{ s with dmem := Mem.storeInt s.dmem (LdrStrReg.kaddr s base er) kb (V s).toInt }, p.upper⟩)
    (hsp : base.base = .SP → i.spBase = true) :
    SoundForAnyPC i ⟨cls, word⟩ p ∧ CompleteForAnyPC i ⟨cls, word⟩ p := by
  have setup : ∀ s σ, Setting s p σ →
      Inv { σ with krakenBranched := false } ∧ Rel ⟨s, p.lower⟩ { σ with krakenBranched := false } ∧
      ({ σ with krakenBranched := false } : St)._SP_EL0.w = 64 ∧
      (∀ r : XReg, (({ σ with krakenBranched := false } : St)._R r.num).w = 64) ∧
      nAcc none (baseVal { σ with krakenBranched := false } (regField base).toNat) (koff s.regs er) =
        LdrStrReg.kaddr s base er := by
    intro s σ hs
    have hrel0 := Branch.rel_kb s _ σ hs.rel
    exact ⟨hs.inv.of_fixed rfl, hrel0, by rw [hrel0.sp]; rfl, fun r => by rw [hrel0.gpr r]; rfl,
      addr_eq s _ _ hrel0 base er⟩
  have hrun : ∀ s σ, Setting s p σ → StackFine s base →
      Asl.Mem.mapped s.dmem (LdrStrReg.kaddr s base er) kb = true →
      (Arm.run ⟨cls, word⟩ σ).All
        (fun q => q.2 = strPost σ (LdrStrReg.kaddr s base er)
          (Nat.toBytes kb (xval σ (zrField src).toNat (8 * kb)).toNat)) (fun _ => False) := by
    intro s σ hs hst hmap
    obtain ⟨hi0, hrel0, hsp0, hR0, hadd⟩ := setup s σ hs
    have hm : Asl.Mem.mapped ({ σ with krakenBranched := false } : St).mem
        (nAcc none (baseVal { σ with krakenBranched := false } (regField base).toNat) (koff s.regs er))
          kb = true := by
      rw [hadd, hrel0.mem]; exact hmap
    have h1 := nst_all _ hi0 base hsp0 hR0 (fun h => .inl (hal_of s _ _ hrel0 base hst h)) none true
      (koff s.regs er) kb hk
      src hm hrel0.memLowσ
    rw [← hcls s _ _ hi0 hrel0, hadd] at h1
    exact arm_all ⟨cls, word⟩ σ _ _ hmatch rfl rfl h1
  refine ⟨fun s σ post hs hk => ?_, fun s σ post hs harm => ?_⟩
  · rw [hK] at hk
    obtain ⟨hst, ⟨bs, hbs⟩, hpost⟩ := hk
    refine Outcome.All_mono _ (fun q hq => ?_) (fun _ h => h)
      (hrun s σ hs hst (mapped_of_loadBytes hbs))
    obtain ⟨_, σ'⟩ := q
    simp only at hq
    subst hq
    exact ⟨hs.inv.of_fixed rfl, rfl, LdrStr.strPost_frame .., _,
      rel_st s p.lower p.upper σ hs.rel _ kb _ _ (hV s _ σ hs.rel) (by rw [hs.len]; simp)
        (mapped_of_loadBytes hbs), hpost⟩
  · rw [hK]
    obtain ⟨hi0, hrel0, hsp0, hR0, hadd⟩ := setup s σ hs.toSetting
    have hst : StackFine s base := by
      refine stackFine_of s σ base (fun hb => hs.pre (hsp hb))
        (fun hc hb ha => ?_)
      obtain ⟨r, _⟩ := base
      cases hb
      apply Outcome.not_All_of_Bad _ (arm_bad _ σ hmatch ?_) harm
      rw [hcls s _ _ hi0 hrel0]
      exact nsp_bad _ hi0 _ _ _ _ _ _ _ (by rw [hrel0.sp]; rfl)
        (StackAlignChecked.krakenBranched false hc) ha
    have hal := hal_of s _ _ hrel0 base hst
    have hmap : Asl.Mem.mapped s.dmem (LdrStrReg.kaddr s base er) kb = true := by
      cases hmap : Asl.Mem.mapped ({ σ with krakenBranched := false } : St).mem
          (nAcc none (baseVal { σ with krakenBranched := false } (regField base).toNat) (koff s.regs er)) kb
      · exfalso
        apply Outcome.not_All_of_Bad _ (arm_bad _ σ hmatch ?_) harm
        rw [hcls s _ _ hi0 hrel0]
        exact nst_bad _ hi0 base hsp0 hR0 hal none true (koff s.regs er) kb hk src hmap
      · rw [hadd, hrel0.mem] at hmap
        exact hmap
    obtain ⟨bs, hbs⟩ := loadBytes_of_mapped hmap
    refine ⟨hst, ⟨bs, hbs⟩, ?_⟩
    obtain ⟨q, hq, hq'⟩ := Outcome.exists_of_All_All _ (hrun s σ hs.toSetting hst hmap) harm
    obtain ⟨_, σ'⟩ := q
    simp only at hq'
    subst hq'
    exact hq _ (rel_st s p.lower p.upper σ hs.rel _ kb _ _ (hV s _ σ hs.rel) (by rw [hs.len]; simp)
      hmap)

/-! ## Unchecked stack alignment (for `completePre_needed`) -/

theorem rld_needed [Kraken.Labels] {w : RegWidth} (i : Instr) (dst : RegOrZr w) (base : RegOrSp .W64)
    (er : MemExtRegExpr) (p : Std.Rco Int64) (cls : Cls) (word : BitVec 32) (kb : Nat)
    (hk : kb = 1 ∨ kb = 2 ∨ kb = 4 ∨ kb = 8) (ext : Int → Int → Bits → Spec.M Bits)
    (F : List UInt8 → BitVec w.bits)
    (hmatch : cls.encodings.any (·.matches word) = true)
    (hcls : ∀ s pc σ, Inv σ → Rel ⟨s, pc⟩ σ → (Cls.run cls ⟨32, word⟩).run σ =
      nRun .MemOp_LOAD true (regField base).toNat (zrField dst).toNat none (koff s.regs er)
        (fun a => ldTail ((8 * kb : Nat) : Int) (w.bits : Int) ext (zrField dst).toNat a) σ)
    (hext : ∀ σ bs, (ext (w.bits : Int) ((8 * kb : Nat) : Int)
      ⟨8 * kb, BitVec.ofNat (8 * kb) (Nat.ofBytes bs)⟩).run σ = .ok (⟨w.bits, F bs⟩, σ))
    (hK : ∀ s post, (KrakenASL.Kraken.run i s p).All post ↔
      StackFine s base ∧ ∃ bs, Mem.loadBytes s.dmem (LdrStrReg.kaddr s base er) kb = some bs ∧
        post ⟨{ s with regs := s.regs.setRegOrZr dst (F bs) }, p.upper⟩)
    (hb : base.base = .SP) :
    SpNeeded i ⟨cls, word⟩ p (fun s => LdrStrReg.kaddr s base er) kb := by
  refine ⟨fun s σ hs hn hmap => ?_, fun s ha hk => ha (((hK s _).mp hk).1 hb)⟩
  have hrel0 := Branch.rel_kb s _ σ hs.rel
  have hi0 : Inv { σ with krakenBranched := false } := hs.inv.of_fixed rfl
  obtain ⟨bs, hbs⟩ := loadBytes_of_mapped hmap
  have hl : ({ σ with krakenBranched := false } : St).mem.loadBytes
      (nAcc none (baseVal { σ with krakenBranched := false } (regField base).toNat) (koff s.regs er))
        kb = some bs := by
    rw [show nAcc none (baseVal { σ with krakenBranched := false } (regField base).toNat) (koff s.regs er) =
      LdrStrReg.kaddr s base er from addr_eq s _ _ hrel0 base er, hrel0.mem]; exact hbs
  have h1 := nld_all _ hi0 base (by rw [hrel0.sp]; rfl) (fun r => by rw [hrel0.gpr r]; rfl)
    (fun _ => .inr (not_checked_kb hn)) none true (koff s.regs er) kb hk dst ext bs (F bs) hl
    hrel0.memLowσ (fun σ' => hext σ' bs)
  rw [← hcls s _ _ hi0 hrel0] at h1
  exact Outcome.All_mono _ (fun _ _ => trivial) (fun _ h => h)
    (arm_all ⟨cls, word⟩ σ _ _ hmatch (by unfold MovWide.wr; split <;> rfl) rfl h1)

theorem rst_needed [Kraken.Labels] {w : RegWidth} (i : Instr) (src : RegOrZr w) (base : RegOrSp .W64)
    (er : MemExtRegExpr) (p : Std.Rco Int64) (cls : Cls) (word : BitVec 32) (kb : Nat)
    (hk : kb = 1 ∨ kb = 2 ∨ kb = 4 ∨ kb = 8) (V : MachineData → BitVec (8 * kb))
    (hmatch : cls.encodings.any (·.matches word) = true)
    (hcls : ∀ s pc σ, Inv σ → Rel ⟨s, pc⟩ σ → (Cls.run cls ⟨32, word⟩).run σ =
      nRun .MemOp_STORE true (regField base).toNat (zrField src).toNat none (koff s.regs er)
        (fun a => stTail ((8 * kb : Nat) : Int) (zrField src).toNat a) σ)
    (_hV : ∀ s pc σ, Rel ⟨s, pc⟩ σ → xval σ (zrField src).toNat (8 * kb) = V s)
    (hK : ∀ s post, (KrakenASL.Kraken.run i s p).All post ↔
      StackFine s base ∧ (∃ bs, Mem.loadBytes s.dmem (LdrStrReg.kaddr s base er) kb = some bs) ∧
        post ⟨{ s with dmem := Mem.storeInt s.dmem (LdrStrReg.kaddr s base er) kb (V s).toInt }, p.upper⟩)
    (hb : base.base = .SP) :
    SpNeeded i ⟨cls, word⟩ p (fun s => LdrStrReg.kaddr s base er) kb := by
  refine ⟨fun s σ hs hn hmap => ?_, fun s ha hk => ha (((hK s _).mp hk).1 hb)⟩
  have hrel0 := Branch.rel_kb s _ σ hs.rel
  have hi0 : Inv { σ with krakenBranched := false } := hs.inv.of_fixed rfl
  have hm : Asl.Mem.mapped ({ σ with krakenBranched := false } : St).mem
      (nAcc none (baseVal { σ with krakenBranched := false } (regField base).toNat) (koff s.regs er))
        kb = true := by
    rw [show nAcc none (baseVal { σ with krakenBranched := false } (regField base).toNat) (koff s.regs er) =
      LdrStrReg.kaddr s base er from addr_eq s _ _ hrel0 base er, hrel0.mem]; exact hmap
  have h1 := nst_all _ hi0 base (by rw [hrel0.sp]; rfl) (fun r => by rw [hrel0.gpr r]; rfl)
    (fun _ => .inr (not_checked_kb hn)) none true (koff s.regs er) kb hk src hm hrel0.memLowσ
  rw [← hcls s _ _ hi0 hrel0] at h1
  exact Outcome.All_mono _ (fun _ _ => trivial) (fun _ h => h)
    (arm_all ⟨cls, word⟩ σ _ _ hmatch rfl rfl h1)

/-! ## Each operation -/

theorem regN_mem {mw : MemWidth} {cls : Cls} {opc : BitVec 2} {rt : BitVec 5} {base : RegOrSp .W64}
    {er : MemExtRegExpr} {e : Enc} (he : e ∈ ldStRegNEnc mw cls opc rt base er) :
    ∃ sh, narrowShiftS mw er.ext.amount = some sh ∧
      e = ⟨cls, ldStRegWord mw.sizeField opc (zrField er.reg.reg) er.ext.type.option sh (regField base) rt⟩ := by
  cases hf : narrowRegFits mw er with
  | false => simp [ldStRegNEnc, hf] at he
  | true =>
    simp only [ldStRegNEnc, hf, ite_true, List.mem_singleton] at he
    cases hsh : narrowShiftS mw er.ext.amount with
    | none => simp [narrowRegFits, hsh] at hf
    | some sh => rw [hsh] at he; exact ⟨sh, rfl, he⟩

theorem regN_word (size opc : BitVec 2) (rm : BitVec 5) (t : MemExtendType) (sh : BitVec 1)
    (rn rt : BitVec 5) :
    ldStRegWord size opc rm t.option sh rn rt &&& 0xffe00c00#32 =
      0x38200800#32 ||| (size.setWidth 32 <<< 30) ||| (opc.setWidth 32 <<< 22) := by
  cases t <;>
  · ext i hi
    simp only [ldStRegWord, MemExtendType.option, BitVec.getElem_and, BitVec.getElem_append,
      BitVec.getElem_or, BitVec.getElem_shiftLeft, BitVec.getElem_setWidth]
    have : i < 32 := hi
    rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
      first | omega | simp

/-- A register-offset word matches its class when the class has an encoding whose mask leaves the
index fields free. -/
theorem regN_match (size opc : BitVec 2) (rm : BitVec 5) (t : MemExtendType) (sh : BitVec 1)
    (rn rt : BitVec 5) (cls : Cls) (enc : Encoding) (henc : enc ∈ cls.encodings)
    (hm : enc.mask = 0xffe00c00#32) (hx : enc.excl = [])
    (hv : enc.value = 0x38200800#32 ||| (size.setWidth 32 <<< 30) ||| (opc.setWidth 32 <<< 22)) :
    cls.encodings.any (·.matches (ldStRegWord size opc rm t.option sh rn rt)) = true :=
  List.any_eq_true.mpr ⟨enc, henc, by simp only [Encoding.matches, hx, List.all_nil, Bool.and_true, hm, hv, regN_word, beq_self_eq_true]⟩

theorem ldrb_reg_matches [Kraken.Labels] (dst : RegOrZr .W32) (base : RegOrSp .W64) (er : MemExtRegExpr)
    (p : Std.Rco Int64) (e : Enc) (he : e ∈ encode ⟨.W32, .LDRB dst ⟨base, .reg er⟩⟩ (·.interp! p)) :
    SoundForAnyPC ⟨.W32, .LDRB dst ⟨base, .reg er⟩⟩ e p ∧ CompleteForAnyPC ⟨.W32, .LDRB dst ⟨base, .reg er⟩⟩ e p := by
  simp only [encode, encodeRegN] at he
  obtain ⟨sh, hsh, rfl⟩ := regN_mem he
  exact rld_matches _ dst base er p _ _ 1 (by decide) _ _
    (regN_match _ _ _ _ _ _ _ _ ⟨"LDRB_32B_ldst_regoff", 0xffe00c00#32, 0x38600800#32, []⟩
      (by simp [Cls.encodings]) rfl rfl (by decide))
    (fun s pc σ h hrel => ldrb_reg_eq σ h s pc hrel er sh hsh _ _)
    (fun σ bs => ZE_ext σ 8 32 (by decide) _) (kraken_ldrb_reg dst base er p)
    (fun hb => by simp [Instr.spBase, Instr.spBase.isSP, hb])

theorem ldrb_reg_needed [Kraken.Labels] (dst : RegOrZr .W32) (base : RegOrSp .W64) (er : MemExtRegExpr)
    (p : Std.Rco Int64) (e : Enc) (hb : base.base = .SP) (he : e ∈ encode ⟨.W32, .LDRB dst ⟨base, .reg er⟩⟩ (·.interp! p)) :
    SpNeeded ⟨.W32, .LDRB dst ⟨base, .reg er⟩⟩ e p
      (fun s => LdrStrReg.kaddr s base er) 1 := by
  simp only [encode, encodeRegN] at he
  obtain ⟨sh, hsh, rfl⟩ := regN_mem he
  exact rld_needed _ dst base er p _ _ 1 (by decide) _ _
    (regN_match _ _ _ _ _ _ _ _ ⟨"LDRB_32B_ldst_regoff", 0xffe00c00#32, 0x38600800#32, []⟩
      (by simp [Cls.encodings]) rfl rfl (by decide))
    (fun s pc σ h hrel => ldrb_reg_eq σ h s pc hrel er sh hsh _ _)
    (fun σ bs => ZE_ext σ 8 32 (by decide) _) (kraken_ldrb_reg dst base er p)
    hb

theorem ldrh_reg_matches [Kraken.Labels] (dst : RegOrZr .W32) (base : RegOrSp .W64) (er : MemExtRegExpr)
    (p : Std.Rco Int64) (e : Enc) (he : e ∈ encode ⟨.W32, .LDRH dst ⟨base, .reg er⟩⟩ (·.interp! p)) :
    SoundForAnyPC ⟨.W32, .LDRH dst ⟨base, .reg er⟩⟩ e p ∧ CompleteForAnyPC ⟨.W32, .LDRH dst ⟨base, .reg er⟩⟩ e p := by
  simp only [encode, encodeRegN] at he
  obtain ⟨sh, hsh, rfl⟩ := regN_mem he
  exact rld_matches _ dst base er p _ _ 2 (by decide) _ _
    (regN_match _ _ _ _ _ _ _ _ ⟨"LDRH_32_ldst_regoff", 0xffe00c00#32, 0x78600800#32, []⟩
      (by simp [Cls.encodings]) rfl rfl (by decide))
    (fun s pc σ h hrel => ldrh_reg_eq σ h s pc hrel er sh hsh _ _)
    (fun σ bs => ZE_ext σ 16 32 (by decide) _) (kraken_ldrh_reg dst base er p)
    (fun hb => by simp [Instr.spBase, Instr.spBase.isSP, hb])

theorem ldrh_reg_needed [Kraken.Labels] (dst : RegOrZr .W32) (base : RegOrSp .W64) (er : MemExtRegExpr)
    (p : Std.Rco Int64) (e : Enc) (hb : base.base = .SP) (he : e ∈ encode ⟨.W32, .LDRH dst ⟨base, .reg er⟩⟩ (·.interp! p)) :
    SpNeeded ⟨.W32, .LDRH dst ⟨base, .reg er⟩⟩ e p
      (fun s => LdrStrReg.kaddr s base er) 2 := by
  simp only [encode, encodeRegN] at he
  obtain ⟨sh, hsh, rfl⟩ := regN_mem he
  exact rld_needed _ dst base er p _ _ 2 (by decide) _ _
    (regN_match _ _ _ _ _ _ _ _ ⟨"LDRH_32_ldst_regoff", 0xffe00c00#32, 0x78600800#32, []⟩
      (by simp [Cls.encodings]) rfl rfl (by decide))
    (fun s pc σ h hrel => ldrh_reg_eq σ h s pc hrel er sh hsh _ _)
    (fun σ bs => ZE_ext σ 16 32 (by decide) _) (kraken_ldrh_reg dst base er p)
    hb

theorem ldrsb_reg_matches [Kraken.Labels] {w : RegWidth} (dst : RegOrZr w) (base : RegOrSp .W64)
    (er : MemExtRegExpr) (p : Std.Rco Int64) (e : Enc)
    (he : e ∈ encode ⟨w, .LDRSB dst ⟨base, .reg er⟩⟩ (·.interp! p)) :
    SoundForAnyPC ⟨w, .LDRSB dst ⟨base, .reg er⟩⟩ e p ∧ CompleteForAnyPC ⟨w, .LDRSB dst ⟨base, .reg er⟩⟩ e p := by
  simp only [encode, encodeRegN] at he
  obtain ⟨sh, hsh, rfl⟩ := regN_mem he
  refine rld_matches _ dst base er p _ _ 1 (by decide) _ _ ?_
    (fun s pc σ h hrel => ldrsb_reg_eq σ h s pc hrel w er sh hsh _ _)
    (fun σ bs => ShiftBits.SE_gen σ w.bits 8 (by decide) (by cases w <;> decide) _)
    (kraken_ldrsb_reg dst base er p)
    (fun hb => by simp [Instr.spBase, Instr.spBase.isSP, hb])
  cases w
  · exact regN_match _ _ _ _ _ _ _ _ ⟨"LDRSB_32B_ldst_regoff", 0xffe00c00#32, 0x38e00800#32, []⟩
      (by simp [Cls.encodings]) rfl rfl (by decide)
  · exact regN_match _ _ _ _ _ _ _ _ ⟨"LDRSB_64B_ldst_regoff", 0xffe00c00#32, 0x38a00800#32, []⟩
      (by simp [Cls.encodings]) rfl rfl (by decide)

theorem ldrsb_reg_needed [Kraken.Labels] {w : RegWidth} (dst : RegOrZr w) (base : RegOrSp .W64)
    (er : MemExtRegExpr) (p : Std.Rco Int64) (e : Enc) (hb : base.base = .SP)
    (he : e ∈ encode ⟨w, .LDRSB dst ⟨base, .reg er⟩⟩ (·.interp! p)) :
    SpNeeded ⟨w, .LDRSB dst ⟨base, .reg er⟩⟩ e p
      (fun s => LdrStrReg.kaddr s base er) 1 := by
  simp only [encode, encodeRegN] at he
  obtain ⟨sh, hsh, rfl⟩ := regN_mem he
  refine rld_needed _ dst base er p _ _ 1 (by decide) _ _ ?_
    (fun s pc σ h hrel => ldrsb_reg_eq σ h s pc hrel w er sh hsh _ _)
    (fun σ bs => ShiftBits.SE_gen σ w.bits 8 (by decide) (by cases w <;> decide) _)
    (kraken_ldrsb_reg dst base er p)
    hb
  cases w
  · exact regN_match _ _ _ _ _ _ _ _ ⟨"LDRSB_32B_ldst_regoff", 0xffe00c00#32, 0x38e00800#32, []⟩
      (by simp [Cls.encodings]) rfl rfl (by decide)
  · exact regN_match _ _ _ _ _ _ _ _ ⟨"LDRSB_64B_ldst_regoff", 0xffe00c00#32, 0x38a00800#32, []⟩
      (by simp [Cls.encodings]) rfl rfl (by decide)

theorem ldrsh_reg_matches [Kraken.Labels] {w : RegWidth} (dst : RegOrZr w) (base : RegOrSp .W64)
    (er : MemExtRegExpr) (p : Std.Rco Int64) (e : Enc)
    (he : e ∈ encode ⟨w, .LDRSH dst ⟨base, .reg er⟩⟩ (·.interp! p)) :
    SoundForAnyPC ⟨w, .LDRSH dst ⟨base, .reg er⟩⟩ e p ∧ CompleteForAnyPC ⟨w, .LDRSH dst ⟨base, .reg er⟩⟩ e p := by
  simp only [encode, encodeRegN] at he
  obtain ⟨sh, hsh, rfl⟩ := regN_mem he
  refine rld_matches _ dst base er p _ _ 2 (by decide) _ _ ?_
    (fun s pc σ h hrel => ldrsh_reg_eq σ h s pc hrel w er sh hsh _ _)
    (fun σ bs => ShiftBits.SE_gen σ w.bits 16 (by decide) (by cases w <;> decide) _)
    (kraken_ldrsh_reg dst base er p)
    (fun hb => by simp [Instr.spBase, Instr.spBase.isSP, hb])
  cases w
  · exact regN_match _ _ _ _ _ _ _ _ ⟨"LDRSH_32_ldst_regoff", 0xffe00c00#32, 0x78e00800#32, []⟩
      (by simp [Cls.encodings]) rfl rfl (by decide)
  · exact regN_match _ _ _ _ _ _ _ _ ⟨"LDRSH_64_ldst_regoff", 0xffe00c00#32, 0x78a00800#32, []⟩
      (by simp [Cls.encodings]) rfl rfl (by decide)

theorem ldrsh_reg_needed [Kraken.Labels] {w : RegWidth} (dst : RegOrZr w) (base : RegOrSp .W64)
    (er : MemExtRegExpr) (p : Std.Rco Int64) (e : Enc) (hb : base.base = .SP)
    (he : e ∈ encode ⟨w, .LDRSH dst ⟨base, .reg er⟩⟩ (·.interp! p)) :
    SpNeeded ⟨w, .LDRSH dst ⟨base, .reg er⟩⟩ e p
      (fun s => LdrStrReg.kaddr s base er) 2 := by
  simp only [encode, encodeRegN] at he
  obtain ⟨sh, hsh, rfl⟩ := regN_mem he
  refine rld_needed _ dst base er p _ _ 2 (by decide) _ _ ?_
    (fun s pc σ h hrel => ldrsh_reg_eq σ h s pc hrel w er sh hsh _ _)
    (fun σ bs => ShiftBits.SE_gen σ w.bits 16 (by decide) (by cases w <;> decide) _)
    (kraken_ldrsh_reg dst base er p)
    hb
  cases w
  · exact regN_match _ _ _ _ _ _ _ _ ⟨"LDRSH_32_ldst_regoff", 0xffe00c00#32, 0x78e00800#32, []⟩
      (by simp [Cls.encodings]) rfl rfl (by decide)
  · exact regN_match _ _ _ _ _ _ _ _ ⟨"LDRSH_64_ldst_regoff", 0xffe00c00#32, 0x78a00800#32, []⟩
      (by simp [Cls.encodings]) rfl rfl (by decide)

theorem ldrsw_reg_matches [Kraken.Labels] (dst : RegOrZr .W64) (base : RegOrSp .W64) (er : MemExtRegExpr)
    (p : Std.Rco Int64) (e : Enc)
    (he : e ∈ encode ⟨.W64, .LDRSW dst (.addr ⟨base, .reg er⟩)⟩ (·.interp! p)) :
    SoundForAnyPC ⟨.W64, .LDRSW dst (.addr ⟨base, .reg er⟩)⟩ e p ∧
      CompleteForAnyPC ⟨.W64, .LDRSW dst (.addr ⟨base, .reg er⟩)⟩ e p := by
  simp only [encode, encodeRegN] at he
  obtain ⟨sh, hsh, rfl⟩ := regN_mem he
  exact rld_matches _ dst base er p _ _ 4 (by decide) _ _
    (regN_match _ _ _ _ _ _ _ _ ⟨"LDRSW_64_ldst_regoff", 0xffe00c00#32, 0xb8a00800#32, []⟩
      (by simp [Cls.encodings]) rfl rfl (by decide))
    (fun s pc σ h hrel => ldrsw_reg_eq σ h s pc hrel er sh hsh _ _)
    (fun σ bs => ShiftBits.SE_gen σ 64 32 (by decide) (by decide) _) (kraken_ldrsw_reg dst base er p)
    (fun hb => by simp [Instr.spBase, Instr.spBase.isSP, hb])

theorem ldrsw_reg_needed [Kraken.Labels] (dst : RegOrZr .W64) (base : RegOrSp .W64) (er : MemExtRegExpr)
    (p : Std.Rco Int64) (e : Enc) (hb : base.base = .SP)
    (he : e ∈ encode ⟨.W64, .LDRSW dst (.addr ⟨base, .reg er⟩)⟩ (·.interp! p)) :
    SpNeeded ⟨.W64, .LDRSW dst (.addr ⟨base, .reg er⟩)⟩ e p
      (fun s => LdrStrReg.kaddr s base er) 4 := by
  simp only [encode, encodeRegN] at he
  obtain ⟨sh, hsh, rfl⟩ := regN_mem he
  exact rld_needed _ dst base er p _ _ 4 (by decide) _ _
    (regN_match _ _ _ _ _ _ _ _ ⟨"LDRSW_64_ldst_regoff", 0xffe00c00#32, 0xb8a00800#32, []⟩
      (by simp [Cls.encodings]) rfl rfl (by decide))
    (fun s pc σ h hrel => ldrsw_reg_eq σ h s pc hrel er sh hsh _ _)
    (fun σ bs => ShiftBits.SE_gen σ 64 32 (by decide) (by decide) _) (kraken_ldrsw_reg dst base er p)
    hb

theorem strb_reg_matches [Kraken.Labels] (src : RegOrZr .W32) (base : RegOrSp .W64) (er : MemExtRegExpr)
    (p : Std.Rco Int64) (e : Enc) (he : e ∈ encode ⟨.W32, .STRB src ⟨base, .reg er⟩⟩ (·.interp! p)) :
    SoundForAnyPC ⟨.W32, .STRB src ⟨base, .reg er⟩⟩ e p ∧ CompleteForAnyPC ⟨.W32, .STRB src ⟨base, .reg er⟩⟩ e p := by
  simp only [encode, encodeRegN] at he
  obtain ⟨sh, hsh, rfl⟩ := regN_mem he
  exact rst_matches _ src base er p _ _ 1 (by decide) (fun s => (s.regs.getRegOrZr src).take 8)
    (regN_match _ _ _ _ _ _ _ _ ⟨"STRB_32B_ldst_regoff", 0xffe00c00#32, 0x38200800#32, []⟩
      (by simp [Cls.encodings]) rfl rfl (by decide))
    (fun s pc σ h hrel => strb_reg_eq σ h s pc hrel er sh hsh _ _)
    (fun s pc σ hrel => xval_take s pc σ hrel src 8 (by decide)) (kraken_strb_reg src base er p)
    (fun hb => by simp [Instr.spBase, Instr.spBase.isSP, hb])

theorem strb_reg_needed [Kraken.Labels] (src : RegOrZr .W32) (base : RegOrSp .W64) (er : MemExtRegExpr)
    (p : Std.Rco Int64) (e : Enc) (hb : base.base = .SP) (he : e ∈ encode ⟨.W32, .STRB src ⟨base, .reg er⟩⟩ (·.interp! p)) :
    SpNeeded ⟨.W32, .STRB src ⟨base, .reg er⟩⟩ e p
      (fun s => LdrStrReg.kaddr s base er) 1 := by
  simp only [encode, encodeRegN] at he
  obtain ⟨sh, hsh, rfl⟩ := regN_mem he
  exact rst_needed _ src base er p _ _ 1 (by decide) (fun s => (s.regs.getRegOrZr src).take 8)
    (regN_match _ _ _ _ _ _ _ _ ⟨"STRB_32B_ldst_regoff", 0xffe00c00#32, 0x38200800#32, []⟩
      (by simp [Cls.encodings]) rfl rfl (by decide))
    (fun s pc σ h hrel => strb_reg_eq σ h s pc hrel er sh hsh _ _)
    (fun s pc σ hrel => xval_take s pc σ hrel src 8 (by decide)) (kraken_strb_reg src base er p)
    hb

theorem strh_reg_matches [Kraken.Labels] (src : RegOrZr .W32) (base : RegOrSp .W64) (er : MemExtRegExpr)
    (p : Std.Rco Int64) (e : Enc) (he : e ∈ encode ⟨.W32, .STRH src ⟨base, .reg er⟩⟩ (·.interp! p)) :
    SoundForAnyPC ⟨.W32, .STRH src ⟨base, .reg er⟩⟩ e p ∧ CompleteForAnyPC ⟨.W32, .STRH src ⟨base, .reg er⟩⟩ e p := by
  simp only [encode, encodeRegN] at he
  obtain ⟨sh, hsh, rfl⟩ := regN_mem he
  exact rst_matches _ src base er p _ _ 2 (by decide) (fun s => (s.regs.getRegOrZr src).take 16)
    (regN_match _ _ _ _ _ _ _ _ ⟨"STRH_32_ldst_regoff", 0xffe00c00#32, 0x78200800#32, []⟩
      (by simp [Cls.encodings]) rfl rfl (by decide))
    (fun s pc σ h hrel => strh_reg_eq σ h s pc hrel er sh hsh _ _)
    (fun s pc σ hrel => xval_take s pc σ hrel src 16 (by decide)) (kraken_strh_reg src base er p)
    (fun hb => by simp [Instr.spBase, Instr.spBase.isSP, hb])

theorem strh_reg_needed [Kraken.Labels] (src : RegOrZr .W32) (base : RegOrSp .W64) (er : MemExtRegExpr)
    (p : Std.Rco Int64) (e : Enc) (hb : base.base = .SP) (he : e ∈ encode ⟨.W32, .STRH src ⟨base, .reg er⟩⟩ (·.interp! p)) :
    SpNeeded ⟨.W32, .STRH src ⟨base, .reg er⟩⟩ e p
      (fun s => LdrStrReg.kaddr s base er) 2 := by
  simp only [encode, encodeRegN] at he
  obtain ⟨sh, hsh, rfl⟩ := regN_mem he
  exact rst_needed _ src base er p _ _ 2 (by decide) (fun s => (s.regs.getRegOrZr src).take 16)
    (regN_match _ _ _ _ _ _ _ _ ⟨"STRH_32_ldst_regoff", 0xffe00c00#32, 0x78200800#32, []⟩
      (by simp [Cls.encodings]) rfl rfl (by decide))
    (fun s pc σ h hrel => strh_reg_eq σ h s pc hrel er sh hsh _ _)
    (fun s pc σ hrel => xval_take s pc σ hrel src 16 (by decide)) (kraken_strh_reg src base er p)
    hb

/-! ## For the headline -/

theorem ldrb_reg_matchesASL (dst : RegOrZr .W32) (base : RegOrSp .W64) (er : MemExtRegExpr) :
    MatchesASLAnyPC ⟨.W32, .LDRB dst ⟨base, .reg er⟩⟩ :=
  ⟨fun _ p e he => (ldrb_reg_matches dst base er p e he).1,
    fun _ _ p e he => (ldrb_reg_matches dst base er p e he).2⟩

theorem strb_reg_matchesASL (src : RegOrZr .W32) (base : RegOrSp .W64) (er : MemExtRegExpr) :
    MatchesASLAnyPC ⟨.W32, .STRB src ⟨base, .reg er⟩⟩ :=
  ⟨fun _ p e he => (strb_reg_matches src base er p e he).1,
    fun _ _ p e he => (strb_reg_matches src base er p e he).2⟩

theorem ldrh_reg_matchesASL (dst : RegOrZr .W32) (base : RegOrSp .W64) (er : MemExtRegExpr) :
    MatchesASLAnyPC ⟨.W32, .LDRH dst ⟨base, .reg er⟩⟩ :=
  ⟨fun _ p e he => (ldrh_reg_matches dst base er p e he).1,
    fun _ _ p e he => (ldrh_reg_matches dst base er p e he).2⟩

theorem strh_reg_matchesASL (src : RegOrZr .W32) (base : RegOrSp .W64) (er : MemExtRegExpr) :
    MatchesASLAnyPC ⟨.W32, .STRH src ⟨base, .reg er⟩⟩ :=
  ⟨fun _ p e he => (strh_reg_matches src base er p e he).1,
    fun _ _ p e he => (strh_reg_matches src base er p e he).2⟩

theorem ldrsb_reg_matchesASL {w : RegWidth} (dst : RegOrZr w) (base : RegOrSp .W64) (er : MemExtRegExpr) :
    MatchesASLAnyPC ⟨w, .LDRSB dst ⟨base, .reg er⟩⟩ :=
  ⟨fun _ p e he => (ldrsb_reg_matches dst base er p e he).1,
    fun _ _ p e he => (ldrsb_reg_matches dst base er p e he).2⟩

theorem ldrsh_reg_matchesASL {w : RegWidth} (dst : RegOrZr w) (base : RegOrSp .W64) (er : MemExtRegExpr) :
    MatchesASLAnyPC ⟨w, .LDRSH dst ⟨base, .reg er⟩⟩ :=
  ⟨fun _ p e he => (ldrsh_reg_matches dst base er p e he).1,
    fun _ _ p e he => (ldrsh_reg_matches dst base er p e he).2⟩

theorem ldrsw_reg_matchesASL (dst : RegOrZr .W64) (base : RegOrSp .W64) (er : MemExtRegExpr) :
    MatchesASLAnyPC ⟨.W64, .LDRSW dst (.addr ⟨base, .reg er⟩)⟩ :=
  ⟨fun _ p e he => (ldrsw_reg_matches dst base er p e he).1,
    fun _ _ p e he => (ldrsw_reg_matches dst base er p e he).2⟩

end KrakenASL.Proofs.LdrRegN
