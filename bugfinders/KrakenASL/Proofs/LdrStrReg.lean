module

public import KrakenASL.Proofs.LdrStrIdx
public import KrakenASL.Proofs.AddSubExt
import all Kraken.Mem

/-! # LDR and STR (register offset): the spec's step, and Kraken's agreement

The address is the base plus the index register, extended (`UXTW`, `SXTW`, `LSL`/`UXTX`, `SXTX`)
and shifted by 0 or the access size's log2. -/

@[expose] public section

open Kraken.AArch64

namespace KrakenASL.Proofs.LdrStrReg

open KrakenASL KrakenASL.Spec KrakenASL.Asl KrakenASL.Proofs KrakenASL.Proofs.LdrStr

theorem fld (size opc : BitVec 2) (rm : BitVec 5) (option : BitVec 3) (sh : BitVec 1) (rn rt : BitVec 5) :
    ((ldStRegWord size opc rm option sh rn rt : BitVec 32) >>> 30).setWidth 2 = size ∧
    ((ldStRegWord size opc rm option sh rn rt : BitVec 32) >>> 26).setWidth 1 = 0 ∧
    ((ldStRegWord size opc rm option sh rn rt : BitVec 32) >>> 22).setWidth 2 = opc ∧
    ((ldStRegWord size opc rm option sh rn rt : BitVec 32) >>> 16).setWidth 5 = rm ∧
    ((ldStRegWord size opc rm option sh rn rt : BitVec 32) >>> 13).setWidth 3 = option ∧
    ((ldStRegWord size opc rm option sh rn rt : BitVec 32) >>> 12).setWidth 1 = sh ∧
    ((ldStRegWord size opc rm option sh rn rt : BitVec 32) >>> 5).setWidth 5 = rn ∧
    ((ldStRegWord size opc rm option sh rn rt : BitVec 32) >>> 0).setWidth 5 = rt := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext i hi <;>
    simp only [ldStRegWord, BitVec.getElem_setWidth, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_append] <;>
    rcases i with _|_|_|_|_|_|i <;> first | omega | simp

/-- The arithmetic extension with an index extension's `option` field. -/
def memExt : MemExtendType → Kraken.AArch64.ExtendType
  | .UXTW => .UXTW | .SXTW => .SXTW | .UXTX => .UXTX | .SXTX => .SXTX

/-- An index shift as an arithmetic extension's shift. -/
def amtE : MemExtendAmount → ExtendAmount
  | .E0 => .E0 | .E1 => .E1 | .E2 => .E2 | .E3 => .E3

theorem option_eq (t : MemExtendType) : t.option = (memExt t).option := by cases t <;> rfl

theorem option_bit (t : MemExtendType) :
    ((⟨3, t.option⟩ : Bits).slice 1 1 : Spec.M Bits) = pure ⟨1, 1⟩ := by cases t <;> rfl

theorem mem_extend_eq (v : BitVec 64) (e : MemExtend) :
    v.apply_mem_extend e = v.apply_extend ⟨memExt e.type, amtE e.amount⟩ := by
  obtain ⟨t, a⟩ := e
  cases t <;> cases a <;> rfl

theorem shift_eq (w : RegWidth) (a : MemExtendAmount) (sh : BitVec 1)
    (hsh : memShiftS (w : MemWidth) a = some sh) :
    (if (⟨1, sh⟩ : Bits).eq (Bits.lit 1 1) = true then (⟨2, (w : MemWidth).sizeField⟩ : Bits).UInt
      else 0) = (AddSubExt.amt (amtE a) : Int) := by
  cases w <;> cases a <;> simp [memShiftS] at hsh <;> subst hsh <;> rfl

/-- The index value Kraken adds to the base. -/
def koff (regs : Reg64s) (er : MemExtRegExpr) : BitVec 64 :=
  BitVec.ofInt 64 ((regs.getRegOrZr64 er.reg.reg.base).apply_mem_extend er.ext)

/-- The rest of LDR (register offset) once the base is read. -/
def ldrRest (w : RegWidth) (o : BitVec 64) (t : Nat) (a : AccessDescriptor) (b : Bits) : Spec.M Unit :=
  «AddressAdd-1» b ⟨64, o⟩ a >>= fun addr =>
  Spec.Mem (w.bits : Int) addr a >>= fun d =>
  «ZeroExtend-1» (w.bits : Int) (w.bits : Int) d >>= fun v =>
  «X-3» (w.bits : Int) v (t : Int)

/-- The rest of STR (register offset) once the base is read. -/
def strRest (w : RegWidth) (o : BitVec 64) (t : Nat) (a : AccessDescriptor) (b : Bits) : Spec.M Unit :=
  «AddressAdd-1» b ⟨64, o⟩ a >>= fun addr =>
  X (w.bits : Int) (t : Int) >>= fun d =>
  «Mem-1» (w.bits : Int) d addr a

theorem ldr_eq (σ : St) (h : Inv σ) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ) (w : RegWidth)
    (er : MemExtRegExpr) (sh : BitVec 1) (hsh : memShiftS (w : MemWidth) er.ext.amount = some sh)
    (base : RegOrSp .W64) (r : RegOrZr w) :
    (Cls.run .instr_ldr_reg_gen ⟨32, ldStRegWord (w : MemWidth).sizeField 1 (zrField er.reg.reg) er.ext.type.option sh
      (regField base) (zrField r)⟩).run σ =
    ((«CreateAccDescGPR-1» MemOp.MemOp_LOAD false false true ((zrField r).toNat : Int)).run σ).bind
      fun q => (LdrStrIdx.withBase (regField base).toNat
        (ldrRest w (koff s.regs er) (zrField r).toNat q.1)).run q.2 := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ :=
    fld (w : MemWidth).sizeField 1 (zrField er.reg.reg) er.ext.type.option sh (regField base) (zrField r)
  have hel := h.el0
  have hE : (ExtendReg 64 ((zrField er.reg.reg).toNat : Int) (AddSubExt.extSpec (memExt er.ext.type))
      (AddSubExt.amt (amtE er.ext.amount) : Int)).run σ = .ok (⟨64, koff s.regs er⟩, σ) := by
    rw [koff, mem_extend_eq]
    exact AddSubExt.extendReg_run σ .W64 _ _ (AddSubExt.X_ext_run σ s pc hrel .W64 er.reg.reg) _ _
  have hsft := shift_eq w er.ext.amount sh hsh
  simp only [Cls.run]
  unfold instr_ldr_reg_gen
  simp only [Int.reduceSub, Int.reduceAdd]
  simp (disch := decide) only [slice_word]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, f7, f8, pure_bind]
  simp only [option_bit, pure_bind]
  rw [option_eq, AddSubExt.decodeExt]
  simp only [pure_bind]
  have hu : ∀ x : BitVec 5, ({ w := 5, v := x } : Bits).UInt = (x.toNat : Int) := fun _ => rfl
  simp only [show (Bits.eq ⟨1, 1⟩ (Bits.lit 1 0)) = false from rfl, Bool.false_eq_true, ite_false, hu]
  have hbeq : (((regField base).toNat : Int) == 31) = decide (((regField base).toNat : Int) = 31) := rfl
  cases w <;>
  · simp only [MemWidth.sizeField, show ((⟨2, 2⟩ : Bits).UInt) = 2 from rfl,
      show ((⟨2, 3⟩ : Bits).UInt) = 3 from rfl, show (shl 8 2 : M Int) = pure 32 by rfl,
      show (shl 8 3 : M Int) = pure 64 by rfl, pure_bind, beq_self_eq_true, ite_true,
      show ((32 : Int) == 64) = false by rfl, Bool.false_eq_true, ite_false] at *
    simp only [bind_run, hE, Outcome.ok_bind', getThe_run, hel,
      show (!(Bits.eq ⟨2, 0⟩ (Bits.lit 2 0))) = false from rfl, hsft]
    congr 1; funext q
    simp only [hbeq, decide_eq_true_eq, LdrStrIdx.withBase]
    delta ldrRest
    split <;> rfl

theorem str_eq (σ : St) (h : Inv σ) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ) (w : RegWidth)
    (er : MemExtRegExpr) (sh : BitVec 1) (hsh : memShiftS (w : MemWidth) er.ext.amount = some sh)
    (base : RegOrSp .W64) (r : RegOrZr w) :
    (Cls.run .instr_str_reg_gen ⟨32, ldStRegWord (w : MemWidth).sizeField 0 (zrField er.reg.reg) er.ext.type.option sh
      (regField base) (zrField r)⟩).run σ =
    ((«CreateAccDescGPR-1» MemOp.MemOp_STORE false false true ((zrField r).toNat : Int)).run σ).bind
      fun q => (LdrStrIdx.withBase (regField base).toNat
        (strRest w (koff s.regs er) (zrField r).toNat q.1)).run q.2 := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ :=
    fld (w : MemWidth).sizeField 0 (zrField er.reg.reg) er.ext.type.option sh (regField base) (zrField r)
  have hel := h.el0
  have hE : (ExtendReg 64 ((zrField er.reg.reg).toNat : Int) (AddSubExt.extSpec (memExt er.ext.type))
      (AddSubExt.amt (amtE er.ext.amount) : Int)).run σ = .ok (⟨64, koff s.regs er⟩, σ) := by
    rw [koff, mem_extend_eq]
    exact AddSubExt.extendReg_run σ .W64 _ _ (AddSubExt.X_ext_run σ s pc hrel .W64 er.reg.reg) _ _
  have hsft := shift_eq w er.ext.amount sh hsh
  simp only [Cls.run]
  unfold instr_str_reg_gen
  simp only [Int.reduceSub, Int.reduceAdd]
  simp (disch := decide) only [slice_word]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, f7, f8, pure_bind]
  simp only [option_bit, pure_bind]
  rw [option_eq, AddSubExt.decodeExt]
  simp only [pure_bind]
  have hu : ∀ x : BitVec 5, ({ w := 5, v := x } : Bits).UInt = (x.toNat : Int) := fun _ => rfl
  simp only [show (Bits.eq ⟨1, 1⟩ (Bits.lit 1 0)) = false from rfl, Bool.false_eq_true, ite_false, hu]
  have hbeq : (((regField base).toNat : Int) == 31) = decide (((regField base).toNat : Int) = 31) := rfl
  cases w <;>
  · simp only [MemWidth.sizeField, show ((⟨2, 2⟩ : Bits).UInt) = 2 from rfl,
      show ((⟨2, 3⟩ : Bits).UInt) = 3 from rfl, show (shl 8 2 : M Int) = pure 32 by rfl,
      show (shl 8 3 : M Int) = pure 64 by rfl, pure_bind] at *
    simp only [bind_run, hE, Outcome.ok_bind', getThe_run, hel,
      show (!(Bits.eq ⟨2, 0⟩ (Bits.lit 2 0))) = false from rfl, hsft]
    congr 1; funext q
    simp only [hbeq, decide_eq_true_eq, LdrStrIdx.withBase]
    delta strRest
    split <;> rfl

theorem ldrRest_run (σ : St) (h : Inv σ) (w : RegWidth) (o : BitVec 64) (dst : RegOrZr w)
    (a : AccessDescriptor) (ha : GprAcc a) (hp : a.ispair = false) (b : BitVec 64) (bs : List UInt8)
    (hl : σ.mem.loadBytes (b + o) w.bytes = some bs) (hlow : MemLow σ.mem) :
    (ldrRest w o (zrField dst).toNat a ⟨64, b⟩).run σ =
      .ok ((), MovWide.wr σ (zrField dst).toNat ((BitVec.ofNat w.bits (Nat.ofBytes bs)).setWidth 64)) := by
  unfold ldrRest
  rw [bind_run, addressAdd_run σ h ⟨64, b⟩ _ a rfl ha.el, Outcome.ok_bind']
  simp only [BitVec.setWidth_eq]
  rw [bind_run, mem_read' σ h w _ a ha hp bs hl hlow, Outcome.ok_bind']
  dsimp only
  rw [bind_run, ZE_same, Outcome.ok_bind']
  exact MovWide.Xw_zr_run σ dst _

theorem ldrRest_bad (σ : St) (h : Inv σ) (w : RegWidth) (o : BitVec 64) (t : Nat)
    (a : AccessDescriptor) (ha : GprAcc a) (hp : a.ispair = false) (b : BitVec 64)
    (hm : Asl.Mem.mapped σ.mem (b + o) w.bytes = false) :
    ((ldrRest w o t a ⟨64, b⟩).run σ).Bad := by
  unfold ldrRest
  rw [bind_run, addressAdd_run σ h ⟨64, b⟩ _ a rfl ha.el, Outcome.ok_bind', bind_run]
  apply Outcome.Bad_bind_left
  simp only [BitVec.setWidth_eq]
  cases w
  · exact mem_read_bad σ h 4 (by decide) _ a ha hp hm
  · exact mem_read_bad σ h 8 (by decide) _ a ha hp hm

theorem strRest_run (σ : St) (h : Inv σ) (w : RegWidth) (o : BitVec 64) (src : RegOrZr w)
    (a : AccessDescriptor) (ha : GprAcc a) (hp : a.ispair = false) (b : BitVec 64)
    (hR : ∀ r : XReg, (σ._R r.num).w = 64) (hm : Asl.Mem.mapped σ.mem (b + o) w.bytes = true)
    (hlow : MemLow σ.mem) :
    (strRest w o (zrField src).toNat a ⟨64, b⟩).run σ =
      .ok ((), stored σ (b + o) (Nat.toBytes w.bytes (xval σ (zrField src).toNat w.bits).toNat)) := by
  have hx := X_zr_run σ (zrField src) (w.bits : Int) (by cases w <;> decide) (Branch.zr_R σ hR src)
  simp only [Int.toNat_natCast] at hx
  unfold strRest
  rw [bind_run, addressAdd_run σ h ⟨64, b⟩ _ a rfl ha.el, Outcome.ok_bind']
  simp only [BitVec.setWidth_eq]
  rw [bind_run, hx, Outcome.ok_bind']
  exact mem_write' σ h w _ a ha hp _ hm hlow

theorem strRest_bad (σ : St) (h : Inv σ) (w : RegWidth) (o : BitVec 64) (src : RegOrZr w)
    (a : AccessDescriptor) (ha : GprAcc a) (hp : a.ispair = false) (b : BitVec 64)
    (hR : ∀ r : XReg, (σ._R r.num).w = 64) (hm : Asl.Mem.mapped σ.mem (b + o) w.bytes = false) :
    ((strRest w o (zrField src).toNat a ⟨64, b⟩).run σ).Bad := by
  have hx := X_zr_run σ (zrField src) (w.bits : Int) (by cases w <;> decide) (Branch.zr_R σ hR src)
  simp only [Int.toNat_natCast] at hx
  unfold strRest
  rw [bind_run, addressAdd_run σ h ⟨64, b⟩ _ a rfl ha.el, Outcome.ok_bind', bind_run, hx,
    Outcome.ok_bind']
  simp only [BitVec.setWidth_eq]
  cases w
  · exact mem_write_bad σ h 4 (by decide) _ a ha hp _ hm
  · exact mem_write_bad σ h 8 (by decide) _ a ha hp _ hm

/-! ## Kraken's side -/

/-- Kraken's address for a register offset. -/
def kaddr (s : MachineData) (base : RegOrSp .W64) (er : MemExtRegExpr) : BitVec 64 :=
  BitVec.ofInt 64 ((s.regs.getRegOrSp base).signed + (s.regs.getRegOrZr64 er.reg.reg.base).apply_mem_extend er.ext)

theorem kraken_ldr [Kraken.Labels] (w : RegWidth) (dst : RegOrZr w) (base : RegOrSp .W64) (er : MemExtRegExpr)
    (s : MachineData) (p : Std.Rco Int64) (post : MachineState → Prop) :
    (KrakenASL.Kraken.run ⟨w, .LDR dst (.addr ⟨base, .reg er⟩)⟩ s p).All post ↔
      StackFine s base ∧ ∃ bs, Mem.loadBytes s.dmem (kaddr s base er) w.bytes = some bs ∧
        post ⟨{ s with regs := s.regs.setRegOrZr dst (BitVec.ofNat w.bits (Nat.ofBytes bs)) }, p.upper⟩ := by
  have body : (Kraken.Effects.All post (Kraken.require_access require_read_access (kaddr s base er)
      (UInt64.ofNat (w : MemWidth).bytes) fun _ =>
        match Mem.loadInt s.dmem (kaddr s base er) (w : MemWidth).bytes with
        | some i => Kraken.Effects.done ⟨{ s with regs := s.regs.setRegOrZr dst (BitVec.ofInt _ i) }, p.upper⟩
        | none => nonmem_load s.dmem (kaddr s base er) (w : MemWidth).bytes fun bs dmem =>
            Kraken.Effects.done ⟨{ s with regs := s.regs.setRegOrZr dst (BitVec.ofBytes _ bs), dmem }, p.upper⟩)) ↔
      ∃ bs, Mem.loadBytes s.dmem (kaddr s base er) w.bytes = some bs ∧
        post ⟨{ s with regs := s.regs.setRegOrZr dst (BitVec.ofNat w.bits (Nat.ofBytes bs)) }, p.upper⟩ := by
    rw [Kraken.Effects.All_require_read_access]
    split
    · rename_i i heq
      simp only [_root_.Mem.loadInt] at heq
      obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.mp heq
      simp only [Kraken.Effects.All]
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
    simp only [KrakenASL.Kraken.run, Instr.interp, Operation.interp, AddrOrLit.interpLoad,
      AddrExpr.interpLoad, AddrExpr.checkSPAlignment, AddrExpr.eval, MachineData.load_eq,
      MachineData.setRegOrZr, StackFine, RegOrSp.base, exec_all, MemExtRegExpr.interp]
    rw [show (RegOrSp.SP : RegOrSp .W64) = RegOrSp.low .SP .W64 from rfl, getSP, sp_bne]
    by_cases ha : s.regs.SP.toBitVec.toNat % 16 = 0
    · simp only [ha, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, true_implies, true_and]
      rw [← body]; simp only [kaddr, getSP]; rfl
    · simp only [UInt64.toNat_toBitVec] at ha
      simp [ha, Kraken.Effects.All]
  | reg x =>
    simp only [KrakenASL.Kraken.run, Instr.interp, Operation.interp, AddrOrLit.interpLoad,
      AddrExpr.interpLoad, AddrExpr.checkSPAlignment, AddrExpr.eval, MachineData.load_eq,
      MachineData.setRegOrZr, StackFine, RegOrSp.base, exec_all, MemExtRegExpr.interp, reduceCtorEq,
      false_implies, true_and]
    rw [← body]; rfl

theorem kraken_str [Kraken.Labels] (w : RegWidth) (src : RegOrZr w) (base : RegOrSp .W64) (er : MemExtRegExpr)
    (s : MachineData) (p : Std.Rco Int64) (post : MachineState → Prop) :
    (KrakenASL.Kraken.run ⟨w, .STR src ⟨base, .reg er⟩⟩ s p).All post ↔
      StackFine s base ∧ (∃ bs, Mem.loadBytes s.dmem (kaddr s base er) w.bytes = some bs) ∧
        post ⟨{ s with
          dmem := (Mem.storeInt s.dmem (kaddr s base er) w.bytes (s.regs.getRegOrZr src).toInt) },
          p.upper⟩ := by
  have body : (Kraken.Effects.All post (Kraken.require_access require_write_access (kaddr s base er)
      (UInt64.ofNat (w : MemWidth).bytes) fun _ =>
        match Mem.loadInt s.dmem (kaddr s base er) (w : MemWidth).bytes with
        | some _ => Kraken.Effects.done ⟨{ s with
            dmem := Mem.storeInt s.dmem (kaddr s base er) (w : MemWidth).bytes (s.regs.getRegOrZr src).toInt },
            p.upper⟩
        | none => nonmem_store s.dmem (kaddr s base er) ((s.regs.getRegOrZr src).toBytes (w : MemWidth).bytes)
            fun dmem' => Kraken.Effects.done ⟨{ s with dmem := dmem' }, p.upper⟩)) ↔
      (∃ bs, Mem.loadBytes s.dmem (kaddr s base er) w.bytes = some bs) ∧
        post ⟨{ s with
          dmem := (Mem.storeInt s.dmem (kaddr s base er) w.bytes (s.regs.getRegOrZr src).toInt) },
          p.upper⟩ := by
    rw [Kraken.Effects.All_require_write_access]
    split
    · rename_i i heq
      simp only [_root_.Mem.loadInt, Option.map_eq_some_iff] at heq
      obtain ⟨bs, hbs, -⟩ := heq
      simp only [Kraken.Effects.All]
      exact ⟨fun hp => ⟨⟨bs, hbs⟩, hp⟩, fun h => h.2⟩
    · rename_i heq
      simp only [_root_.Mem.loadInt, Option.map_eq_none_iff] at heq
      simp [heq, Kraken.Effects.All]
  obtain ⟨b, _⟩ := base
  cases b with
  | SP =>
    simp only [KrakenASL.Kraken.run, Instr.interp, Operation.interp,
      AddrExpr.interpStore, AddrExpr.checkSPAlignment, AddrExpr.eval, MachineData.store_eq,
      StackFine, RegOrSp.base, exec_all, MemExtRegExpr.interp]
    rw [show (RegOrSp.SP : RegOrSp .W64) = RegOrSp.low .SP .W64 from rfl, getSP, sp_bne]
    by_cases ha : s.regs.SP.toBitVec.toNat % 16 = 0
    · simp only [ha, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, true_implies, true_and]
      rw [← body]; simp only [kaddr, getSP]; rfl
    · simp only [UInt64.toNat_toBitVec] at ha
      simp [ha, Kraken.Effects.All]
  | reg x =>
    simp only [KrakenASL.Kraken.run, Instr.interp, Operation.interp,
      AddrExpr.interpStore, AddrExpr.checkSPAlignment, AddrExpr.eval, MachineData.store_eq,
      StackFine, RegOrSp.base, exec_all, MemExtRegExpr.interp, reduceCtorEq, false_implies, true_and]
    rw [← body]; rfl

theorem addr_eq (s : MachineData) (pc : Int64) (σ : St) (hrel : Rel ⟨s, pc⟩ σ) (base : RegOrSp .W64)
    (er : MemExtRegExpr) :
    baseVal σ (regField base).toNat + koff s.regs er = kaddr s base er := by
  rw [baseVal_eq s pc σ hrel, koff, kaddr, BitVec.ofInt_add, BitVec.signed, BitVec.ofInt_toInt]

theorem ldr_cls (σ : St) (h : Inv σ) (w : RegWidth) (o : BitVec 64) (base : RegOrSp .W64)
    (dst : RegOrZr w) (cls : Cls) (word : Bits)
    (heq : (Cls.run cls word).run σ =
      ((«CreateAccDescGPR-1» MemOp.MemOp_LOAD false false true ((zrField dst).toNat : Int)).run σ).bind
        fun q => (LdrStrIdx.withBase (regField base).toNat (ldrRest w o (zrField dst).toNat q.1)).run q.2)
    (hsp : σ._SP_EL0.w = 64) (hR : ∀ r : XReg, (σ._R r.num).w = 64)
    (hal : (regField base).toNat = 31 → (baseVal σ 31).toNat % 16 = 0 ∨ ¬ StackAlignChecked σ)
    (bs : List UInt8)
    (hl : σ.mem.loadBytes (baseVal σ (regField base).toNat + o) w.bytes = some bs)
    (hlow : MemLow σ.mem) :
    ((Cls.run cls word).run σ).All
      (fun q => q.2 = MovWide.wr σ (zrField dst).toNat ((BitVec.ofNat w.bits (Nat.ofBytes bs)).setWidth 64))
      (fun _ => False) := by
  rw [heq]
  refine (Outcome.All_bind' _ _ _ _).mpr ?_
  refine createAcc1_all σ h _ _ _ _ _ (fun a ha hp => ?_)
  unfold LdrStrIdx.withBase
  rw [base_run' _ h base hsp hR hal, ldrRest_run σ h w o dst a ha hp _ bs hl hlow]
  exact rfl

theorem str_cls (σ : St) (h : Inv σ) (w : RegWidth) (o : BitVec 64) (base : RegOrSp .W64)
    (src : RegOrZr w) (cls : Cls) (word : Bits)
    (heq : (Cls.run cls word).run σ =
      ((«CreateAccDescGPR-1» MemOp.MemOp_STORE false false true ((zrField src).toNat : Int)).run σ).bind
        fun q => (LdrStrIdx.withBase (regField base).toNat (strRest w o (zrField src).toNat q.1)).run q.2)
    (hsp : σ._SP_EL0.w = 64) (hR : ∀ r : XReg, (σ._R r.num).w = 64)
    (hal : (regField base).toNat = 31 → (baseVal σ 31).toNat % 16 = 0 ∨ ¬ StackAlignChecked σ)
   
    (hm : Asl.Mem.mapped σ.mem (baseVal σ (regField base).toNat + o) w.bytes = true)
    (hlow : MemLow σ.mem) :
    ((Cls.run cls word).run σ).All
      (fun q => q.2 = stored σ (baseVal σ (regField base).toNat + o)
        (Nat.toBytes w.bytes (xval σ (zrField src).toNat w.bits).toNat)) (fun _ => False) := by
  rw [heq]
  refine (Outcome.All_bind' _ _ _ _).mpr ?_
  refine createAcc1_all σ h _ _ _ _ _ (fun a ha hp => ?_)
  unfold LdrStrIdx.withBase
  rw [base_run' _ h base hsp hR hal, strRest_run σ h w o src a ha hp _ hR hm hlow]
  exact rfl

theorem ldr_bad (σ : St) (h : Inv σ) (w : RegWidth) (o : BitVec 64) (base : RegOrSp .W64)
    (dst : RegOrZr w) (cls : Cls) (word : Bits)
    (heq : (Cls.run cls word).run σ =
      ((«CreateAccDescGPR-1» MemOp.MemOp_LOAD false false true ((zrField dst).toNat : Int)).run σ).bind
        fun q => (LdrStrIdx.withBase (regField base).toNat (ldrRest w o (zrField dst).toNat q.1)).run q.2)
    (hsp : σ._SP_EL0.w = 64) (hR : ∀ r : XReg, (σ._R r.num).w = 64)
    (hal : (regField base).toNat = 31 → (baseVal σ 31).toNat % 16 = 0)
    (hm : Asl.Mem.mapped σ.mem (baseVal σ (regField base).toNat + o) w.bytes = false) :
    ((Cls.run cls word).run σ).Bad := by
  rw [heq]
  apply Outcome.Bad_bind_right
  apply createAcc1_ex _ h
  intro a ha hp
  unfold LdrStrIdx.withBase
  rw [base_run _ h base hsp hR hal]
  exact ldrRest_bad _ h w _ _ a ha hp _ hm

theorem str_bad (σ : St) (h : Inv σ) (w : RegWidth) (o : BitVec 64) (base : RegOrSp .W64)
    (src : RegOrZr w) (cls : Cls) (word : Bits)
    (heq : (Cls.run cls word).run σ =
      ((«CreateAccDescGPR-1» MemOp.MemOp_STORE false false true ((zrField src).toNat : Int)).run σ).bind
        fun q => (LdrStrIdx.withBase (regField base).toNat (strRest w o (zrField src).toNat q.1)).run q.2)
    (hsp : σ._SP_EL0.w = 64) (hR : ∀ r : XReg, (σ._R r.num).w = 64)
    (hal : (regField base).toNat = 31 → (baseVal σ 31).toNat % 16 = 0)
    (hm : Asl.Mem.mapped σ.mem (baseVal σ (regField base).toNat + o) w.bytes = false) :
    ((Cls.run cls word).run σ).Bad := by
  rw [heq]
  apply Outcome.Bad_bind_right
  apply createAcc1_ex _ h
  intro a ha hp
  unfold LdrStrIdx.withBase
  rw [base_run _ h base hsp hR hal]
  exact strRest_bad _ h w _ src a ha hp _ hR hm

/-! ## Agreement -/

/-- The register-offset word with the fields Arm's encodings fix written out. -/
theorem word_fixed (w : RegWidth) (opc : BitVec 2) (rm : BitVec 5) (t : MemExtendType) (sh : BitVec 1)
    (rn rt : BitVec 5) :
    ldStRegWord (w : MemWidth).sizeField opc rm t.option sh rn rt &&& 0xffe00c00#32 =
      (if w = .W64 then 0xf8200800#32 else 0xb8200800#32) ||| (opc.setWidth 32 <<< 22) := by
  cases w <;> cases t <;>
  · ext i hi
    simp only [ldStRegWord, MemWidth.sizeField, MemExtendType.option, BitVec.getElem_and,
      BitVec.getElem_append, BitVec.getElem_or, BitVec.getElem_shiftLeft, BitVec.getElem_setWidth,
      reduceCtorEq, ite_true, ite_false]
    have : i < 32 := hi
    rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
      first | omega | simp

theorem matches_reg (w : RegWidth) (opc : BitVec 2) (rm : BitVec 5) (t : MemExtendType) (sh : BitVec 1)
    (rn rt : BitVec 5) (cls : Cls)
    (hc : cls = .instr_ldr_reg_gen ∧ opc = 1 ∨ cls = .instr_str_reg_gen ∧ opc = 0) :
    cls.encodings.any (·.matches (ldStRegWord (w : MemWidth).sizeField opc rm t.option sh rn rt)) = true := by
  have hf := word_fixed w opc rm t sh rn rt
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases w <;>
    simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, Bool.or_false,
      Bool.or_eq_true, beq_iff_eq, hf, reduceCtorEq, ite_true, ite_false] <;> decide

theorem enc_mem {w : RegWidth} {cls : Cls} {opc : BitVec 2} {rt : BitVec 5} {base : RegOrSp .W64}
    {er : MemExtRegExpr} {e : Enc} (he : e ∈ ldStRegEnc w cls opc rt base er) :
    ∃ sh, memShiftS (w : MemWidth) er.ext.amount = some sh ∧
      e = ⟨cls, ldStRegWord (w : MemWidth).sizeField opc (zrField er.reg.reg) er.ext.type.option sh
        (regField base) rt⟩ := by
  cases hf : memExtRegFits (w : MemWidth) er with
  | false => simp [ldStRegEnc, hf] at he
  | true =>
    simp only [ldStRegEnc, hf, ite_true, List.mem_singleton] at he
    cases hsh : memShiftS (w : MemWidth) er.ext.amount with
    | none => simp [memExtRegFits, hsh] at hf
    | some sh => rw [hsh] at he; exact ⟨sh, rfl, he⟩

theorem ldr_matches [Kraken.Labels] (w : RegWidth) (dst : RegOrZr w) (base : RegOrSp .W64) (er : MemExtRegExpr)
    (p : Std.Rco Int64) (e : Enc)
    (he : e ∈ encode ⟨w, .LDR dst (.addr ⟨base, .reg er⟩)⟩ (·.interp! p)) :
    SoundForAnyPC ⟨w, .LDR dst (.addr ⟨base, .reg er⟩)⟩ e p ∧
      CompleteForAnyPC ⟨w, .LDR dst (.addr ⟨base, .reg er⟩)⟩ e p := by
  simp only [encode] at he
  obtain ⟨sh, hsh, rfl⟩ := enc_mem he
  have hmatch := matches_reg w 1 (zrField er.reg.reg) er.ext.type sh (regField base) (zrField dst) _
    (.inl ⟨rfl, rfl⟩)
  have setup : ∀ s σ, Setting s p σ →
      Inv { σ with krakenBranched := false } ∧ Rel ⟨s, p.lower⟩ { σ with krakenBranched := false } ∧
      ({ σ with krakenBranched := false } : St)._SP_EL0.w = 64 ∧
      (∀ r : XReg, (({ σ with krakenBranched := false } : St)._R r.num).w = 64) ∧
      baseVal { σ with krakenBranched := false } (regField base).toNat + koff s.regs er = kaddr s base er := by
    intro s σ hs
    have hrel0 := Branch.rel_kb s _ σ hs.rel
    exact ⟨hs.inv.of_fixed rfl, hrel0, by rw [hrel0.sp]; rfl, fun r => by rw [hrel0.gpr r]; rfl,
      addr_eq s _ _ hrel0 base er⟩
  have hfin : ∀ (σ : St) (bs : List UInt8),
      { MovWide.wr { σ with krakenBranched := false } (zrField dst).toNat
          ((BitVec.ofNat w.bits (Nat.ofBytes bs)).setWidth 64) with
        «_PC» := (MovWide.wr { σ with krakenBranched := false } (zrField dst).toNat
          ((BitVec.ofNat w.bits (Nat.ofBytes bs)).setWidth 64))._PC.add (Bits.lit 64 4) } =
        MovWide.movPost σ (zrField dst).toNat ((BitVec.ofNat w.bits (Nat.ofBytes bs)).setWidth 64) := by
    intro σ bs
    unfold MovWide.movPost MovWide.wr
    split <;> rfl
  have hkb : ∀ (σ : St) (v : BitVec 64),
      (MovWide.wr { σ with krakenBranched := false } (zrField dst).toNat v).krakenBranched = false := by
    intro σ v
    unfold MovWide.wr
    split <;> rfl
  have hcls : ∀ s σ, Setting s p σ → StackFine s base → ∀ bs,
      Mem.loadBytes s.dmem (kaddr s base er) w.bytes = some bs →
      (Arm.run ⟨.instr_ldr_reg_gen, ldStRegWord (w : MemWidth).sizeField 1 (zrField er.reg.reg) er.ext.type.option sh
        (regField base) (zrField dst)⟩ σ).All
        (fun q => q.2 = MovWide.movPost σ (zrField dst).toNat ((BitVec.ofNat w.bits (Nat.ofBytes bs)).setWidth 64))
        (fun _ => False) := by
    intro s σ hs hst bs hbs
    obtain ⟨hi0, hrel0, hsp0, hR0, hadd⟩ := setup s σ hs
    exact arm_all ⟨.instr_ldr_reg_gen, _⟩ σ _ _ hmatch (hkb σ _) (hfin σ bs)
      (ldr_cls _ hi0 w _ base dst _ _ (ldr_eq _ hi0 s _ hrel0 w er sh hsh base dst) hsp0 hR0
        (fun h => .inl (hal_of s _ _ hrel0 base hst h)) bs (by rw [hadd, hrel0.mem]; exact hbs) hrel0.memLowσ)
  refine ⟨fun s σ post hs hk => ?_, fun s σ post hs harm => ?_⟩
  · rw [kraken_ldr] at hk
    obtain ⟨hst, bs, hbs, hpost⟩ := hk
    refine Outcome.All_mono _ (fun q hq => ?_) (fun _ h => h) (hcls s σ hs hst bs hbs)
    obtain ⟨_, σ'⟩ := q
    simp only at hq
    subst hq
    obtain ⟨hi, hf, hfr⟩ := MovWide.inv_post σ _ _ hs.inv
    exact ⟨hi, hf, hfr, _, MovWide.rel_post s p.lower p.upper σ hs.rel dst _ (by rw [hs.len]; simp), hpost⟩
  · rw [kraken_ldr]
    obtain ⟨hi0, hrel0, hsp0, hR0, hadd⟩ := setup s σ hs.toSetting
    have heq := ldr_eq _ hi0 s _ hrel0 w er sh hsh base dst
    have hst : StackFine s base := by
      refine stackFine_of s σ base (fun hb => hs.pre (by simp [Instr.spBase, Instr.spBase.isSP, hb]))
        (fun hc hb ha => ?_)
      obtain ⟨r, _⟩ := base
      cases hb
      exact Outcome.not_All_of_Bad _ (arm_bad ⟨_, _⟩ σ hmatch (LdrStrIdx.idx_sp_bad _ hi0 _ _ _ _ _ heq _
        (by rw [hrel0.sp]; rfl) (StackAlignChecked.krakenBranched false hc) ha)) harm
    have hal := hal_of s _ _ hrel0 base hst
    obtain ⟨bs, hbs⟩ : ∃ bs, Mem.loadBytes s.dmem (kaddr s base er) w.bytes = some bs := by
      cases hmap : Asl.Mem.mapped ({ σ with krakenBranched := false } : St).mem
          (baseVal { σ with krakenBranched := false } (regField base).toNat + koff s.regs er) w.bytes
      · exfalso
        exact Outcome.not_All_of_Bad _ (arm_bad ⟨_, _⟩ σ hmatch
          (ldr_bad _ hi0 w _ base dst _ _ heq hsp0 hR0 hal hmap)) harm
      · obtain ⟨bs, hb⟩ := loadBytes_of_mapped hmap
        rw [hadd, hrel0.mem] at hb
        exact ⟨bs, hb⟩
    refine ⟨hst, bs, hbs, ?_⟩
    obtain ⟨q, hq, hq'⟩ := Outcome.exists_of_All_All _ (hcls s σ hs.toSetting hst bs hbs) harm
    obtain ⟨_, σ'⟩ := q
    simp only at hq'
    subst hq'
    exact hq _ (MovWide.rel_post s p.lower p.upper σ hs.rel dst _ (by rw [hs.len]; simp))

theorem str_matches [Kraken.Labels] (w : RegWidth) (src : RegOrZr w) (base : RegOrSp .W64) (er : MemExtRegExpr)
    (p : Std.Rco Int64) (e : Enc)
    (he : e ∈ encode ⟨w, .STR src ⟨base, .reg er⟩⟩ (·.interp! p)) :
    SoundForAnyPC ⟨w, .STR src ⟨base, .reg er⟩⟩ e p ∧
      CompleteForAnyPC ⟨w, .STR src ⟨base, .reg er⟩⟩ e p := by
  simp only [encode] at he
  obtain ⟨sh, hsh, rfl⟩ := enc_mem he
  have hmatch := matches_reg w 0 (zrField er.reg.reg) er.ext.type sh (regField base) (zrField src) _
    (.inr ⟨rfl, rfl⟩)
  have setup : ∀ s σ, Setting s p σ →
      Inv { σ with krakenBranched := false } ∧ Rel ⟨s, p.lower⟩ { σ with krakenBranched := false } ∧
      ({ σ with krakenBranched := false } : St)._SP_EL0.w = 64 ∧
      (∀ r : XReg, (({ σ with krakenBranched := false } : St)._R r.num).w = 64) ∧
      baseVal { σ with krakenBranched := false } (regField base).toNat + koff s.regs er = kaddr s base er := by
    intro s σ hs
    have hrel0 := Branch.rel_kb s _ σ hs.rel
    exact ⟨hs.inv.of_fixed rfl, hrel0, by rw [hrel0.sp]; rfl, fun r => by rw [hrel0.gpr r]; rfl,
      addr_eq s _ _ hrel0 base er⟩
  have hcls : ∀ s σ, Setting s p σ → StackFine s base →
      Asl.Mem.mapped s.dmem (kaddr s base er) w.bytes = true →
      (Arm.run ⟨.instr_str_reg_gen, ldStRegWord (w : MemWidth).sizeField 0 (zrField er.reg.reg) er.ext.type.option sh
        (regField base) (zrField src)⟩ σ).All
        (fun q => q.2 = strPost σ (kaddr s base er)
          (Nat.toBytes w.bytes (xval σ (zrField src).toNat w.bits).toNat)) (fun _ => False) := by
    intro s σ hs hst hmap
    obtain ⟨hi0, hrel0, hsp0, hR0, hadd⟩ := setup s σ hs
    have h1 := str_cls _ hi0 w _ base src _ _ (str_eq _ hi0 s _ hrel0 w er sh hsh base src) hsp0 hR0
      (fun h => .inl (hal_of s _ _ hrel0 base hst h)) (by rw [hadd, hrel0.mem]; exact hmap) hrel0.memLowσ
    rw [hadd] at h1
    exact arm_all ⟨.instr_str_reg_gen, _⟩ σ _ _ hmatch rfl rfl h1
  refine ⟨fun s σ post hs hk => ?_, fun s σ post hs harm => ?_⟩
  · rw [kraken_str] at hk
    obtain ⟨hst, ⟨bs, hbs⟩, hpost⟩ := hk
    refine Outcome.All_mono _ (fun q hq => ?_) (fun _ h => h)
      (hcls s σ hs hst (mapped_of_loadBytes hbs))
    obtain ⟨_, σ'⟩ := q
    simp only at hq
    subst hq
    exact ⟨hs.inv.of_fixed rfl, rfl, strPost_frame .., _, rel_str s p.lower p.upper σ hs.rel src _ (by rw [hs.len]; simp)
      (mapped_of_loadBytes hbs), hpost⟩
  · rw [kraken_str]
    obtain ⟨hi0, hrel0, hsp0, hR0, hadd⟩ := setup s σ hs.toSetting
    have heq := str_eq _ hi0 s _ hrel0 w er sh hsh base src
    have hst : StackFine s base := by
      refine stackFine_of s σ base (fun hb => hs.pre (by simp [Instr.spBase, Instr.spBase.isSP, hb]))
        (fun hc hb ha => ?_)
      obtain ⟨r, _⟩ := base
      cases hb
      exact Outcome.not_All_of_Bad _ (arm_bad ⟨_, _⟩ σ hmatch (LdrStrIdx.idx_sp_bad _ hi0 _ _ _ _ _ heq _
        (by rw [hrel0.sp]; rfl) (StackAlignChecked.krakenBranched false hc) ha)) harm
    have hal := hal_of s _ _ hrel0 base hst
    have hmap : Asl.Mem.mapped s.dmem (kaddr s base er) w.bytes = true := by
      cases hmap : Asl.Mem.mapped ({ σ with krakenBranched := false } : St).mem
          (baseVal { σ with krakenBranched := false } (regField base).toNat + koff s.regs er) w.bytes
      · exfalso
        exact Outcome.not_All_of_Bad _ (arm_bad ⟨_, _⟩ σ hmatch
          (str_bad _ hi0 w _ base src _ _ heq hsp0 hR0 hal hmap)) harm
      · rw [hadd, hrel0.mem] at hmap
        exact hmap
    obtain ⟨bs, hbs⟩ := loadBytes_of_mapped hmap
    refine ⟨hst, ⟨bs, hbs⟩, ?_⟩
    obtain ⟨q, hq, hq'⟩ := Outcome.exists_of_All_All _ (hcls s σ hs.toSetting hst hmap) harm
    obtain ⟨_, σ'⟩ := q
    simp only at hq'
    subst hq'
    exact hq _ (rel_str s p.lower p.upper σ hs.rel src _ (by rw [hs.len]; simp) hmap)

/-! ## Unchecked stack alignment (for `completePre_needed`) -/

theorem ldr_reg_needed [Kraken.Labels] (w : RegWidth) (dst : RegOrZr w) (base : RegOrSp .W64)
    (er : MemExtRegExpr) (p : Std.Rco Int64) (e : Enc) (hb : base.base = .SP)
    (he : e ∈ encode ⟨w, .LDR dst (.addr ⟨base, .reg er⟩)⟩ (·.interp! p)) :
    SpNeeded ⟨w, .LDR dst (.addr ⟨base, .reg er⟩)⟩ e p (fun s => kaddr s base er) w.bytes := by
  simp only [encode] at he
  obtain ⟨sh, hsh, rfl⟩ := enc_mem he
  have hmatch := matches_reg w 1 (zrField er.reg.reg) er.ext.type sh (regField base) (zrField dst) _
    (.inl ⟨rfl, rfl⟩)
  refine ⟨fun s σ hs hn hmap => ?_, fun s ha hk => ha (((kraken_ldr w dst base er s p _).mp hk).1 hb)⟩
  have hrel0 := Branch.rel_kb s _ σ hs.rel
  have hi0 : Inv { σ with krakenBranched := false } := hs.inv.of_fixed rfl
  obtain ⟨bs, hbs⟩ := loadBytes_of_mapped hmap
  exact Outcome.All_mono _ (fun _ _ => trivial) (fun _ h => h)
    (arm_all ⟨.instr_ldr_reg_gen, _⟩ σ _ _ hmatch (by unfold MovWide.wr; split <;> rfl) rfl
      (ldr_cls _ hi0 w _ base dst _ _ (ldr_eq _ hi0 s _ hrel0 w er sh hsh base dst)
        (by rw [hrel0.sp]; rfl) (fun r => by rw [hrel0.gpr r]; rfl) (fun _ => .inr (not_checked_kb hn)) bs
        (by rw [addr_eq s _ _ hrel0 base er, hrel0.mem]; exact hbs) hrel0.memLowσ))

theorem str_reg_needed [Kraken.Labels] (w : RegWidth) (src : RegOrZr w) (base : RegOrSp .W64)
    (er : MemExtRegExpr) (p : Std.Rco Int64) (e : Enc) (hb : base.base = .SP)
    (he : e ∈ encode ⟨w, .STR src ⟨base, .reg er⟩⟩ (·.interp! p)) :
    SpNeeded ⟨w, .STR src ⟨base, .reg er⟩⟩ e p (fun s => kaddr s base er) w.bytes := by
  simp only [encode] at he
  obtain ⟨sh, hsh, rfl⟩ := enc_mem he
  have hmatch := matches_reg w 0 (zrField er.reg.reg) er.ext.type sh (regField base) (zrField src) _
    (.inr ⟨rfl, rfl⟩)
  refine ⟨fun s σ hs hn hmap => ?_, fun s ha hk => ha (((kraken_str w src base er s p _).mp hk).1 hb)⟩
  have hrel0 := Branch.rel_kb s _ σ hs.rel
  have hi0 : Inv { σ with krakenBranched := false } := hs.inv.of_fixed rfl
  exact Outcome.All_mono _ (fun _ _ => trivial) (fun _ h => h)
    (arm_all ⟨.instr_str_reg_gen, _⟩ σ _ _ hmatch rfl rfl
      (str_cls _ hi0 w _ base src _ _ (str_eq _ hi0 s _ hrel0 w er sh hsh base src)
        (by rw [hrel0.sp]; rfl) (fun r => by rw [hrel0.gpr r]; rfl) (fun _ => .inr (not_checked_kb hn))
        (by rw [addr_eq s _ _ hrel0 base er, hrel0.mem]; exact hmap) hrel0.memLowσ))

/-! ## For the headline -/

theorem ldr_reg_matchesASL (w : RegWidth) (dst : RegOrZr w) (base : RegOrSp .W64) (er : MemExtRegExpr) :
    MatchesASLAnyPC ⟨w, .LDR dst (.addr ⟨base, .reg er⟩)⟩ :=
  ⟨fun _ p e he => (ldr_matches w dst base er p e he).1,
    fun _ _ p e he => (ldr_matches w dst base er p e he).2⟩

theorem str_reg_matchesASL (w : RegWidth) (src : RegOrZr w) (base : RegOrSp .W64) (er : MemExtRegExpr) :
    MatchesASLAnyPC ⟨w, .STR src ⟨base, .reg er⟩⟩ :=
  ⟨fun _ p e he => (str_matches w src base er p e he).1,
    fun _ _ p e he => (str_matches w src base er p e he).2⟩

end KrakenASL.Proofs.LdrStrReg
