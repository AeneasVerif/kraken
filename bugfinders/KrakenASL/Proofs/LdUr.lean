module

public import KrakenASL.Proofs.LdrStr
public import KrakenASL.Proofs.ShiftBits
public import KrakenASL.Proofs.Decode
import all Kraken.Mem

/-! # Unscaled loads and stores: the spec's step, and Kraken's agreement

`LDUR`, `STUR` (both widths), `LDURB`, `STURB`, `LDURH`, `STURH`, `LDURSB`, `LDURSH` (both widths)
and `LDURSW`: a signed 9-bit byte offset, no writeback. Every class has the same shape: make the
access descriptor, read the base (checking SP's alignment when it is SP), add the offset, then a
load (`ldTail`) or a store (`stTail`). The generic theorems `ld_matches` and `st_matches` prove
soundness and completeness from that shape; each operation supplies its class's shape (`*_eq`) and
Kraken's step (`kraken_*`). The memory, base register and fault lemmas are those of `LdrStr`. -/

@[expose] public section

open Kraken.AArch64

namespace KrakenASL.Proofs.LdUr

open KrakenASL KrakenASL.Spec KrakenASL.Asl KrakenASL.Proofs KrakenASL.Proofs.LdrStr

theorem fld (size opc : BitVec 2) (imm9 : BitVec 9) (rn rt : BitVec 5) :
    ((ldStUrWord size opc imm9 rn rt : BitVec 32) >>> 30).setWidth 2 = size ∧
    ((ldStUrWord size opc imm9 rn rt : BitVec 32) >>> 26).setWidth 1 = 0 ∧
    ((ldStUrWord size opc imm9 rn rt : BitVec 32) >>> 22).setWidth 2 = opc ∧
    ((ldStUrWord size opc imm9 rn rt : BitVec 32) >>> 12).setWidth 9 = imm9 ∧
    ((ldStUrWord size opc imm9 rn rt : BitVec 32) >>> 5).setWidth 5 = rn ∧
    ((ldStUrWord size opc imm9 rn rt : BitVec 32) >>> 0).setWidth 5 = rt := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext i hi <;>
    simp only [ldStUrWord, BitVec.getElem_setWidth, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_append] <;>
    rcases i with _|_|_|_|_|_|_|_|_|i <;> first | omega | simp

/-! ## The spec's side -/

/-- An unscaled access after its access descriptor `a` is made: read base register `n` (checking
SP's alignment when it is SP), add the offset, and go on with `k`. -/
def urBody (n : Nat) (off : BitVec 64) (a : AccessDescriptor) (k : Bits → Spec.M Unit) : Spec.M Unit :=
  if (n : Int) = 31 then
    CheckSPAlignment >>= fun _ => SP 64 >>= fun b => «AddressAdd-1» b ⟨64, off⟩ a >>= k
  else X 64 (n : Int) >>= fun b => «AddressAdd-1» b ⟨64, off⟩ a >>= k

/-- A class's run: the access descriptor, then `urBody` with the class's `tail`. -/
def urRun (memop : MemOp) (n t : Nat) (off : BitVec 64) (tail : AccessDescriptor → Bits → Spec.M Unit)
    (σ : St) : Outcome (Exn × St) (Unit × St) :=
  ((«CreateAccDescGPR-1» memop false false ((n : Int) != 31) (t : Int)).run σ).bind fun q =>
    (urBody n off q.1 (tail q.1)).run q.2

/-- A load's tail: read `ds` bits, extend them to `rs` bits with `ext`, write `Rt`. -/
def ldTail (ds rs : Int) (ext : Int → Int → Bits → Spec.M Bits) (t : Nat) (a : AccessDescriptor)
    (addr : Bits) : Spec.M Unit :=
  Spec.Mem ds addr a >>= fun d => ext rs ds d >>= fun v => «X-3» rs v (t : Int)

/-- A store's tail: read the low `ds` bits of `Rt`, write them. -/
def stTail (ds : Int) (t : Nat) (a : AccessDescriptor) (addr : Bits) : Spec.M Unit :=
  X ds (t : Int) >>= fun d => «Mem-1» ds d addr a

theorem urBody_run (σ : St) (h : Inv σ) (base : RegOrSp .W64) (hsp : σ._SP_EL0.w = 64)
    (hR : ∀ r : XReg, (σ._R r.num).w = 64)
    (hal : (regField base).toNat = 31 → (baseVal σ 31).toNat % 16 = 0 ∨ ¬ StackAlignChecked σ)
    (off : BitVec 64)
    (a : AccessDescriptor) (ha : GprAcc a) (k : Bits → Spec.M Unit) :
    (urBody (regField base).toNat off a k).run σ =
      (k ⟨64, baseVal σ (regField base).toNat + off⟩).run σ := by
  unfold urBody
  rw [base_run' σ h base hsp hR hal (fun b => «AddressAdd-1» b ⟨64, off⟩ a >>= k), bind_run,
    addressAdd_run σ h _ _ a rfl ha.el, Outcome.ok_bind']
  simp only [BitVec.setWidth_eq]

theorem sp_bad (σ : St) (h : Inv σ) (memop : MemOp) (t : Nat) (off : BitVec 64)
    (tail : AccessDescriptor → Bits → Spec.M Unit) (sp : BitVec 64) (hsp : σ._SP_EL0 = ⟨64, sp⟩)
    (hc : StackAlignChecked σ) (ha : sp.toNat % 16 ≠ 0) :
    (urRun memop 31 t off tail σ).Bad := by
  unfold urRun
  apply Outcome.Bad_bind_right
  apply createAcc1_ex _ h
  intro a _ _
  exact base_sp_bad σ h sp hsp hc ha _

theorem ld_all (σ : St) (h : Inv σ) (base : RegOrSp .W64) (hsp : σ._SP_EL0.w = 64)
    (hR : ∀ r : XReg, (σ._R r.num).w = 64)
    (hal : (regField base).toNat = 31 → (baseVal σ 31).toNat % 16 = 0 ∨ ¬ StackAlignChecked σ)
    (off : BitVec 64)
    (kb : Nat) (hk : kb = 1 ∨ kb = 2 ∨ kb = 4 ∨ kb = 8) {w : RegWidth} (dst : RegOrZr w)
    (ext : Int → Int → Bits → Spec.M Bits) (bs : List UInt8) (v : BitVec w.bits)
    (hl : σ.mem.loadBytes (baseVal σ (regField base).toNat + off) kb = some bs)
    (hlow : MemLow σ.mem)
    (he : (ext (w.bits : Int) ((8 * kb : Nat) : Int)
      ⟨8 * kb, BitVec.ofNat (8 * kb) (Nat.ofBytes bs)⟩).run σ = .ok (⟨w.bits, v⟩, σ)) :
    (urRun .MemOp_LOAD (regField base).toNat (zrField dst).toNat off
      (fun a => ldTail ((8 * kb : Nat) : Int) (w.bits : Int) ext (zrField dst).toNat a) σ).All
      (fun p => p.2 = MovWide.wr σ (zrField dst).toNat (v.setWidth 64)) (fun _ => False) := by
  unfold urRun
  rw [Outcome.All_bind]
  refine createAcc1_all σ h _ _ _ _ _ (fun a ha hp => ?_)
  dsimp only
  rw [urBody_run σ h base hsp hR hal off a ha]
  unfold ldTail
  rw [bind_run, mem_read σ h kb hk _ a ha hp bs hl hlow, Outcome.ok_bind', bind_run, he, Outcome.ok_bind',
    MovWide.Xw_zr_run]
  exact rfl

theorem ld_bad (σ : St) (h : Inv σ) (base : RegOrSp .W64) (hsp : σ._SP_EL0.w = 64)
    (hR : ∀ r : XReg, (σ._R r.num).w = 64)
    (hal : (regField base).toNat = 31 → (baseVal σ 31).toNat % 16 = 0) (off : BitVec 64)
    (kb : Nat) (hk : kb = 1 ∨ kb = 2 ∨ kb = 4 ∨ kb = 8) (rs : Int)
    (ext : Int → Int → Bits → Spec.M Bits) (t : Nat)
    (hm : Asl.Mem.mapped σ.mem (baseVal σ (regField base).toNat + off) kb = false) :
    (urRun .MemOp_LOAD (regField base).toNat t off
      (fun a => ldTail ((8 * kb : Nat) : Int) rs ext t a) σ).Bad := by
  unfold urRun
  apply Outcome.Bad_bind_right
  apply createAcc1_ex _ h
  intro a ha hp
  dsimp only
  rw [urBody_run σ h base hsp hR (fun h => .inl (hal h)) off a ha]
  unfold ldTail
  rw [bind_run]
  exact Outcome.Bad_bind_left _ _ (mem_read_bad σ h kb hk _ a ha hp hm)

/-- `X` at any width the spec allows, of a register field that may be `XZR`. -/
theorem X_zr_run' (s : St) (n : BitVec 5) (w : Int) (hw : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64)
    (hr : n.toNat < 31 → (s._R n.toNat).w = 64) :
    (X w (n.toNat : Int)).run s = .ok (⟨w.toNat, xval s n.toNat w.toNat⟩, s) := by
  by_cases h : n.toNat = 31
  · have h1 : ((n.toNat : Nat) : Int) = 31 := by omega
    rw [h1]
    rcases hw with rfl | rfl | rfl | rfl <;> simp [X, xval, h, Asl.assert, «Zeros-1», Asl.Int.slice]
  · have := n.isLt
    have hr' := hr (by omega)
    have h1 : ((n.toNat : Nat) : Int) ≤ 31 := by omega
    have h2 : ((n.toNat : Nat) : Int) ≠ 31 := by omega
    have h3 : ((n.toNat : Nat) : Int) < 31 := by omega
    rcases hw with rfl | rfl | rfl | rfl <;>
      simp [X, xval, h, h1, h2, h3, hr', Arr.get, Asl.assert, Bits.slice]

theorem st_all (σ : St) (h : Inv σ) (base : RegOrSp .W64) (hsp : σ._SP_EL0.w = 64)
    (hR : ∀ r : XReg, (σ._R r.num).w = 64)
    (hal : (regField base).toNat = 31 → (baseVal σ 31).toNat % 16 = 0 ∨ ¬ StackAlignChecked σ)
    (off : BitVec 64)
    (kb : Nat) (hk : kb = 1 ∨ kb = 2 ∨ kb = 4 ∨ kb = 8) {w : RegWidth} (src : RegOrZr w)
    (hm : Asl.Mem.mapped σ.mem (baseVal σ (regField base).toNat + off) kb = true)
    (hlow : MemLow σ.mem) :
    (urRun .MemOp_STORE (regField base).toNat (zrField src).toNat off
      (fun a => stTail ((8 * kb : Nat) : Int) (zrField src).toNat a) σ).All
      (fun p => p.2 = stored σ (baseVal σ (regField base).toNat + off)
        (Nat.toBytes kb (xval σ (zrField src).toNat (8 * kb)).toNat)) (fun _ => False) := by
  unfold urRun
  rw [Outcome.All_bind]
  refine createAcc1_all σ h _ _ _ _ _ (fun a ha hp => ?_)
  dsimp only
  rw [urBody_run σ h base hsp hR hal off a ha]
  unfold stTail
  have hx := X_zr_run' σ (zrField src) ((8 * kb : Nat) : Int) (by omega) (Branch.zr_R σ hR src)
  simp only [Int.toNat_natCast] at hx
  rw [bind_run, hx, Outcome.ok_bind', mem_write σ h kb hk _ a ha hp _ hm hlow]
  exact rfl

theorem st_bad (σ : St) (h : Inv σ) (base : RegOrSp .W64) (hsp : σ._SP_EL0.w = 64)
    (hR : ∀ r : XReg, (σ._R r.num).w = 64)
    (hal : (regField base).toNat = 31 → (baseVal σ 31).toNat % 16 = 0) (off : BitVec 64)
    (kb : Nat) (hk : kb = 1 ∨ kb = 2 ∨ kb = 4 ∨ kb = 8) {w : RegWidth} (src : RegOrZr w)
    (hm : Asl.Mem.mapped σ.mem (baseVal σ (regField base).toNat + off) kb = false) :
    (urRun .MemOp_STORE (regField base).toNat (zrField src).toNat off
      (fun a => stTail ((8 * kb : Nat) : Int) (zrField src).toNat a) σ).Bad := by
  unfold urRun
  apply Outcome.Bad_bind_right
  apply createAcc1_ex _ h
  intro a ha hp
  dsimp only
  rw [urBody_run σ h base hsp hR (fun h => .inl (hal h)) off a ha]
  unfold stTail
  have hx := X_zr_run' σ (zrField src) ((8 * kb : Nat) : Int) (by omega) (Branch.zr_R σ hR src)
  simp only [Int.toNat_natCast] at hx
  rw [bind_run, hx, Outcome.ok_bind']
  exact mem_write_bad σ h kb hk _ a ha hp _ hm

/-! ## Kraken's side -/

theorem kraken_uload [Kraken.Labels] (mw : MemWidth) (base : RegOrSp .W64) (c : ConstExpr)
    (s : MachineData) (p : Std.Rco Int64) (ret : mw.type → MachineData → Effects)
    (post : MachineState → Prop) :
    (UnscaledAddrExpr.interpLoad (w := mw) ⟨base, c⟩ s p ret).All post ↔
      StackFine s base ∧ ∃ bs, Mem.loadBytes s.dmem (kaddr s base c p) mw.bytes = some bs ∧
        (ret (BitVec.ofNat mw.bits (Nat.ofBytes bs)) s).All post := by
  obtain ⟨b, _⟩ := base
  cases b with
  | SP =>
    simp only [UnscaledAddrExpr.interpLoad, UnscaledAddrExpr.checkSPAlignment, UnscaledAddrExpr.eval,
      MachineData.load_eq, StackFine, RegOrSp.base, kaddr]
    rw [show (RegOrSp.SP : RegOrSp .W64) = RegOrSp.low .SP .W64 from rfl, getSP, sp_bne]
    by_cases ha : s.regs.SP.toBitVec.toNat % 16 = 0
    · simp only [ha, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, true_implies, true_and]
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
    · simp only [UInt64.toNat_toBitVec] at ha
      simp [ha, Kraken.Effects.All]
  | reg x =>
    simp only [UnscaledAddrExpr.interpLoad, UnscaledAddrExpr.checkSPAlignment, UnscaledAddrExpr.eval,
      MachineData.load_eq, StackFine, RegOrSp.base, kaddr, reduceCtorEq, false_implies, true_and]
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

theorem kraken_ustore [Kraken.Labels] (mw : MemWidth) (base : RegOrSp .W64) (c : ConstExpr)
    (s : MachineData) (p : Std.Rco Int64) (v : mw.type) (next : MachineData → Effects)
    (post : MachineState → Prop) :
    (UnscaledAddrExpr.interpStore (w := mw) ⟨base, c⟩ s p v next).All post ↔
      StackFine s base ∧ (∃ bs, Mem.loadBytes s.dmem (kaddr s base c p) mw.bytes = some bs) ∧
        (next { s with dmem := Mem.storeInt s.dmem (kaddr s base c p) mw.bytes v.toInt }).All post := by
  obtain ⟨b, _⟩ := base
  cases b with
  | SP =>
    simp only [UnscaledAddrExpr.interpStore, UnscaledAddrExpr.checkSPAlignment, UnscaledAddrExpr.eval,
      MachineData.store_eq, StackFine, RegOrSp.base, kaddr]
    rw [show (RegOrSp.SP : RegOrSp .W64) = RegOrSp.low .SP .W64 from rfl, getSP, sp_bne]
    by_cases ha : s.regs.SP.toBitVec.toNat % 16 = 0
    · simp only [ha, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, true_implies, true_and]
      rw [Kraken.Effects.All_require_write_access]
      split
      · rename_i i heq
        simp only [_root_.Mem.loadInt, Option.map_eq_some_iff] at heq
        obtain ⟨bs, hbs, -⟩ := heq
        exact ⟨fun hp => ⟨⟨bs, hbs⟩, hp⟩, fun h => h.2⟩
      · rename_i heq
        simp only [_root_.Mem.loadInt, Option.map_eq_none_iff] at heq
        simp [heq, Kraken.Effects.All]
    · simp only [UInt64.toNat_toBitVec] at ha
      simp [ha, Kraken.Effects.All]
  | reg x =>
    simp only [UnscaledAddrExpr.interpStore, UnscaledAddrExpr.checkSPAlignment, UnscaledAddrExpr.eval,
      MachineData.store_eq, StackFine, RegOrSp.base, kaddr, reduceCtorEq, false_implies, true_and]
    rw [Kraken.Effects.All_require_write_access]
    split
    · rename_i i heq
      simp only [_root_.Mem.loadInt, Option.map_eq_some_iff] at heq
      obtain ⟨bs, hbs, -⟩ := heq
      exact ⟨fun hp => ⟨⟨bs, hbs⟩, hp⟩, fun h => h.2⟩
    · rename_i heq
      simp only [_root_.Mem.loadInt, Option.map_eq_none_iff] at heq
      simp [heq, Kraken.Effects.All]

/-! ## Agreement, for any class of the shape -/

/-- The 9-bit offset field, sign-extended, is the offset. -/
theorem off9_eq (off : Int64) (hf : simm9Fits off = true) :
    (BitVec.ofInt 9 off.toInt).signExtend 64 = BitVec.ofInt 64 off.toInt := by
  simp only [simm9Fits, decide_eq_true_eq] at hf
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_ofInt, BitVec.toInt_ofInt]
  simp only [Int.bmod, Nat.reducePow]
  split <;> split <;> omega

theorem matches_ur (cls : Cls) (size opc : BitVec 2) (imm9 : BitVec 9) (rn rt : BitVec 5)
    (hc : (cls, size, opc) ∈ [(.instr_ldur_gen, 2, 1), (.instr_ldur_gen, 3, 1), (.instr_stur_gen, 2, 0),
      (.instr_stur_gen, 3, 0), (.instr_ldurb, 0, 1), (.instr_sturb, 0, 0), (.instr_ldurh, 1, 1),
      (.instr_sturh, 1, 0), (.instr_ldursb, 0, 2), (.instr_ldursb, 0, 3), (.instr_ldursh, 1, 2),
      (.instr_ldursh, 1, 3), (.instr_ldursw, 2, 2)]) :
    cls.encodings.any (·.matches (ldStUrWord size opc imm9 rn rt)) = true := by
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hc
  rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  · simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStUr_fixed]
    decide

/-- The state after a store of `bs` at `addr` (as `LdrStr.strPost`). -/
theorem storeInt_eq' (kb : Nat) (m : Asl.Mem) (addr : BitVec 64) (v : BitVec (8 * kb)) :
    Mem.storeInt m addr kb v.toInt = m.storeBytes addr (Nat.toBytes kb v.toNat) :=
  congrArg (m.storeBytes addr) (toBytes_toInt kb v)

theorem rel_st (s : MachineData) (pc pc' : Int64) (σ : St) (hrel : Rel ⟨s, pc⟩ σ) (t : Nat) (kb : Nat)
    (addr : BitVec 64) (v : BitVec (8 * kb)) (hv : xval σ t (8 * kb) = v)
    (hpc : pc'.toBitVec = pc.toBitVec + 4) (hm : Asl.Mem.mapped s.dmem addr kb = true) :
    Rel ⟨{ s with dmem := Mem.storeInt s.dmem addr kb v.toInt }, pc'⟩
      (strPost σ addr (Nat.toBytes kb (xval σ t (8 * kb)).toNat)) := by
  refine ⟨hrel.gpr, hrel.sp, hrel.n, hrel.z, hrel.c, hrel.v, ?_, ?_,
    memLow_storeInt hrel.memLow _ _ _ hm⟩
  · simp only [strPost, stored, Asl.Bits.add, Asl.Bits.lit, Asl.Bits.like, hpc]; rw [hrel.pc]; rfl
  · simp only [strPost, stored]
    rw [storeInt_eq', hv, hrel.mem]

theorem addr_eq' [Kraken.Labels] (s : MachineData) (pc : Int64) (σ : St) (hrel : Rel ⟨s, pc⟩ σ)
    (base : RegOrSp .W64) (c : ConstExpr) (p : Std.Rco Int64) (off : BitVec 64)
    (hoff : off = BitVec.ofInt 64 (c.interp! p).toInt) :
    baseVal σ (regField base).toNat + off = kaddr s base c p := by
  rw [baseVal_eq s pc σ hrel, hoff, kaddr, BitVec.ofInt_add, BitVec.signed, BitVec.ofInt_toInt]

theorem ld_matches [Kraken.Labels] {w : RegWidth} (i : Instr) (dst : RegOrZr w) (base : RegOrSp .W64)
    (c : ConstExpr) (p : Std.Rco Int64) (cls : Cls) (word : BitVec 32) (off : BitVec 64) (kb : Nat)
    (hk : kb = 1 ∨ kb = 2 ∨ kb = 4 ∨ kb = 8) (ext : Int → Int → Bits → Spec.M Bits)
    (F : List UInt8 → BitVec w.bits)
    (hmatch : cls.encodings.any (·.matches word) = true)
    (hcls : ∀ σ, Inv σ → (Cls.run cls ⟨32, word⟩).run σ =
      urRun .MemOp_LOAD (regField base).toNat (zrField dst).toNat off
        (fun a => ldTail ((8 * kb : Nat) : Int) (w.bits : Int) ext (zrField dst).toNat a) σ)
    (hext : ∀ σ bs, (ext (w.bits : Int) ((8 * kb : Nat) : Int)
      ⟨8 * kb, BitVec.ofNat (8 * kb) (Nat.ofBytes bs)⟩).run σ = .ok (⟨w.bits, F bs⟩, σ))
    (hoff : off = BitVec.ofInt 64 (c.interp! p).toInt)
    (hK : ∀ s post, (KrakenASL.Kraken.run i s p).All post ↔
      StackFine s base ∧ ∃ bs, Mem.loadBytes s.dmem (kaddr s base c p) kb = some bs ∧
        post ⟨{ s with regs := s.regs.setRegOrZr dst (F bs) }, p.upper⟩)
    (hsp : base.base = .SP → i.spBase = true) :
    SoundForAnyPC i ⟨cls, word⟩ p ∧ CompleteForAnyPC i ⟨cls, word⟩ p := by
  have setup : ∀ s σ, Setting s p σ →
      Inv { σ with krakenBranched := false } ∧ Rel ⟨s, p.lower⟩ { σ with krakenBranched := false } ∧
      ({ σ with krakenBranched := false } : St)._SP_EL0.w = 64 ∧
      (∀ r : XReg, (({ σ with krakenBranched := false } : St)._R r.num).w = 64) ∧
      baseVal { σ with krakenBranched := false } (regField base).toNat + off = kaddr s base c p := by
    intro s σ hs
    have hrel0 := Branch.rel_kb s _ σ hs.rel
    exact ⟨hs.inv.of_fixed rfl, hrel0, by rw [hrel0.sp]; rfl, fun r => by rw [hrel0.gpr r]; rfl,
      addr_eq' s _ _ hrel0 base c p off hoff⟩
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
      Mem.loadBytes s.dmem (kaddr s base c p) kb = some bs →
      (Arm.run ⟨cls, word⟩ σ).All
        (fun q => q.2 = MovWide.movPost σ (zrField dst).toNat ((F bs).setWidth 64)) (fun _ => False) := by
    intro s σ bs hs hst hbs
    obtain ⟨hi0, hrel0, hsp0, hR0, hadd⟩ := setup s σ hs
    have hl : ({ σ with krakenBranched := false } : St).mem.loadBytes
        (baseVal { σ with krakenBranched := false } (regField base).toNat + off) kb = some bs := by
      rw [hadd, hrel0.mem]; exact hbs
    have h1 := ld_all _ hi0 base hsp0 hR0 (fun h => .inl (hal_of s _ _ hrel0 base hst h)) off kb hk dst ext
      bs (F bs) hl
      hrel0.memLowσ
      (hext _ bs)
    rw [← hcls _ hi0] at h1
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
      rw [hcls _ hi0]
      exact sp_bad _ hi0 _ _ _ _ _ (by rw [hrel0.sp]; rfl) (StackAlignChecked.krakenBranched false hc) ha
    have hal := hal_of s _ _ hrel0 base hst
    obtain ⟨bs, hbs⟩ : ∃ bs, Mem.loadBytes s.dmem (kaddr s base c p) kb = some bs := by
      cases hmap : Asl.Mem.mapped ({ σ with krakenBranched := false } : St).mem
          (baseVal { σ with krakenBranched := false } (regField base).toNat + off) kb
      · exfalso
        apply Outcome.not_All_of_Bad _ (arm_bad _ σ hmatch ?_) harm
        rw [hcls _ hi0]
        exact ld_bad _ hi0 base hsp0 hR0 hal off kb hk _ ext _ hmap
      · obtain ⟨bs, hb⟩ := loadBytes_of_mapped hmap
        rw [hadd, hrel0.mem] at hb
        exact ⟨bs, hb⟩
    refine ⟨hst, bs, hbs, ?_⟩
    obtain ⟨q, hq, hq'⟩ := Outcome.exists_of_All_All _ (hrun s σ bs hs.toSetting hst hbs) harm
    obtain ⟨_, σ'⟩ := q
    simp only at hq'
    subst hq'
    exact hq _ (MovWide.rel_post s p.lower p.upper σ hs.rel dst _ (by rw [hs.len]; simp))

theorem st_matches [Kraken.Labels] {w : RegWidth} (i : Instr) (src : RegOrZr w) (base : RegOrSp .W64)
    (c : ConstExpr) (p : Std.Rco Int64) (cls : Cls) (word : BitVec 32) (off : BitVec 64) (kb : Nat)
    (hk : kb = 1 ∨ kb = 2 ∨ kb = 4 ∨ kb = 8) (V : MachineData → BitVec (8 * kb))
    (hmatch : cls.encodings.any (·.matches word) = true)
    (hcls : ∀ σ, Inv σ → (Cls.run cls ⟨32, word⟩).run σ =
      urRun .MemOp_STORE (regField base).toNat (zrField src).toNat off
        (fun a => stTail ((8 * kb : Nat) : Int) (zrField src).toNat a) σ)
    (hV : ∀ s pc σ, Rel ⟨s, pc⟩ σ → xval σ (zrField src).toNat (8 * kb) = V s)
    (hoff : off = BitVec.ofInt 64 (c.interp! p).toInt)
    (hK : ∀ s post, (KrakenASL.Kraken.run i s p).All post ↔
      StackFine s base ∧ (∃ bs, Mem.loadBytes s.dmem (kaddr s base c p) kb = some bs) ∧
        post ⟨{ s with dmem := Mem.storeInt s.dmem (kaddr s base c p) kb (V s).toInt }, p.upper⟩)
    (hsp : base.base = .SP → i.spBase = true) :
    SoundForAnyPC i ⟨cls, word⟩ p ∧ CompleteForAnyPC i ⟨cls, word⟩ p := by
  have setup : ∀ s σ, Setting s p σ →
      Inv { σ with krakenBranched := false } ∧ Rel ⟨s, p.lower⟩ { σ with krakenBranched := false } ∧
      ({ σ with krakenBranched := false } : St)._SP_EL0.w = 64 ∧
      (∀ r : XReg, (({ σ with krakenBranched := false } : St)._R r.num).w = 64) ∧
      baseVal { σ with krakenBranched := false } (regField base).toNat + off = kaddr s base c p := by
    intro s σ hs
    have hrel0 := Branch.rel_kb s _ σ hs.rel
    exact ⟨hs.inv.of_fixed rfl, hrel0, by rw [hrel0.sp]; rfl, fun r => by rw [hrel0.gpr r]; rfl,
      addr_eq' s _ _ hrel0 base c p off hoff⟩
  have hrun : ∀ s σ, Setting s p σ → StackFine s base →
      Asl.Mem.mapped s.dmem (kaddr s base c p) kb = true →
      (Arm.run ⟨cls, word⟩ σ).All
        (fun q => q.2 = strPost σ (kaddr s base c p)
          (Nat.toBytes kb (xval σ (zrField src).toNat (8 * kb)).toNat)) (fun _ => False) := by
    intro s σ hs hst hmap
    obtain ⟨hi0, hrel0, hsp0, hR0, hadd⟩ := setup s σ hs
    have hm : Asl.Mem.mapped ({ σ with krakenBranched := false } : St).mem
        (baseVal { σ with krakenBranched := false } (regField base).toNat + off) kb = true := by
      rw [hadd, hrel0.mem]; exact hmap
    have h1 := st_all _ hi0 base hsp0 hR0 (fun h => .inl (hal_of s _ _ hrel0 base hst h)) off kb hk src hm
      hrel0.memLowσ
    rw [← hcls _ hi0, hadd] at h1
    exact arm_all ⟨cls, word⟩ σ _ _ hmatch rfl rfl h1
  refine ⟨fun s σ post hs hk => ?_, fun s σ post hs harm => ?_⟩
  · rw [hK] at hk
    obtain ⟨hst, ⟨bs, hbs⟩, hpost⟩ := hk
    refine Outcome.All_mono _ (fun q hq => ?_) (fun _ h => h)
      (hrun s σ hs hst (mapped_of_loadBytes hbs))
    obtain ⟨_, σ'⟩ := q
    simp only at hq
    subst hq
    exact ⟨hs.inv.of_fixed rfl, rfl, strPost_frame .., _,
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
      rw [hcls _ hi0]
      exact sp_bad _ hi0 _ _ _ _ _ (by rw [hrel0.sp]; rfl) (StackAlignChecked.krakenBranched false hc) ha
    have hal := hal_of s _ _ hrel0 base hst
    have hmap : Asl.Mem.mapped s.dmem (kaddr s base c p) kb = true := by
      cases hmap : Asl.Mem.mapped ({ σ with krakenBranched := false } : St).mem
          (baseVal { σ with krakenBranched := false } (regField base).toNat + off) kb
      · exfalso
        apply Outcome.not_All_of_Bad _ (arm_bad _ σ hmatch ?_) harm
        rw [hcls _ hi0]
        exact st_bad _ hi0 base hsp0 hR0 hal off kb hk src hmap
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

/-! ## Each class's shape -/

theorem hu (x : BitVec 5) : ({ w := 5, v := x } : Bits).UInt = (x.toNat : Int) := rfl

theorem hbeq (n : Nat) : ((n : Int) == 31) = decide ((n : Int) = 31) := rfl

theorem se9 (σ : St) (imm9 : BitVec 9) :
    («SignExtend-1» 64 9 ⟨9, imm9⟩).run σ = .ok (⟨64, imm9.signExtend 64⟩, σ) :=
  ShiftBits.SE_gen σ 64 9 (by decide) (by decide) imm9

theorem ldur_eq (σ : St) (h : Inv σ) (w : RegWidth) (imm9 : BitVec 9) (rn rt : BitVec 5) :
    (Cls.run .instr_ldur_gen ⟨32, ldStUrWord (w : MemWidth).sizeField 1 imm9 rn rt⟩).run σ =
      urRun .MemOp_LOAD rn.toNat rt.toNat (imm9.signExtend 64)
        (fun a => ldTail (w.bits : Int) (w.bits : Int) «ZeroExtend-1» rt.toNat a) σ := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := fld (w : MemWidth).sizeField 1 imm9 rn rt
  have hel := h.el0
  simp only [Cls.run]
  unfold instr_ldur_gen
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide),
    slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, pure_bind, hu]
  cases w <;>
  · simp only [MemWidth.sizeField, show ((⟨2, 2⟩ : Bits).UInt) = 2 from rfl,
      show ((⟨2, 3⟩ : Bits).UInt) = 3 from rfl, show (shl 8 2 : M Int) = pure 32 by rfl,
      show (shl 8 3 : M Int) = pure 64 by rfl, pure_bind, beq_self_eq_true, ite_true,
      show ((32 : Int) == 64) = false by rfl, Bool.false_eq_true, ite_false]
    simp only [bind_run, se9, Outcome.ok_bind', getThe_run, hel,
      show (!(Bits.eq ⟨2, 0⟩ (Bits.lit 2 0))) = false from rfl]
    unfold urRun
    congr 1; funext q
    simp only [hbeq, decide_eq_true_eq, urBody]
    split <;> rfl

theorem stur_eq (σ : St) (h : Inv σ) (w : RegWidth) (imm9 : BitVec 9) (rn rt : BitVec 5) :
    (Cls.run .instr_stur_gen ⟨32, ldStUrWord (w : MemWidth).sizeField 0 imm9 rn rt⟩).run σ =
      urRun .MemOp_STORE rn.toNat rt.toNat (imm9.signExtend 64)
        (fun a => stTail (w.bits : Int) rt.toNat a) σ := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := fld (w : MemWidth).sizeField 0 imm9 rn rt
  have hel := h.el0
  simp only [Cls.run]
  unfold instr_stur_gen
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide),
    slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, pure_bind, hu]
  cases w <;>
  · simp only [MemWidth.sizeField, show ((⟨2, 2⟩ : Bits).UInt) = 2 from rfl,
      show ((⟨2, 3⟩ : Bits).UInt) = 3 from rfl, show (shl 8 2 : M Int) = pure 32 by rfl,
      show (shl 8 3 : M Int) = pure 64 by rfl, pure_bind]
    simp only [bind_run, se9, Outcome.ok_bind', getThe_run, hel,
      show (!(Bits.eq ⟨2, 0⟩ (Bits.lit 2 0))) = false from rfl]
    unfold urRun
    congr 1; funext q
    simp only [hbeq, decide_eq_true_eq, urBody]
    split <;> rfl

theorem ldurb_eq (σ : St) (h : Inv σ) (imm9 : BitVec 9) (rn rt : BitVec 5) :
    (Cls.run .instr_ldurb ⟨32, ldStUrWord 0 1 imm9 rn rt⟩).run σ =
      urRun .MemOp_LOAD rn.toNat rt.toNat (imm9.signExtend 64)
        (fun a => ldTail 8 32 «ZeroExtend-1» rt.toNat a) σ := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := fld 0 1 imm9 rn rt
  have hel := h.el0
  simp only [Cls.run]
  unfold instr_ldurb
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide),
    slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, pure_bind, hu]
  simp only [bind_run, se9, Outcome.ok_bind', getThe_run, hel,
    show (!(Bits.eq ⟨2, 0⟩ (Bits.lit 2 0))) = false from rfl]
  unfold urRun
  congr 1; funext q
  simp only [hbeq, decide_eq_true_eq, urBody]
  split <;> rfl

theorem ldurh_eq (σ : St) (h : Inv σ) (imm9 : BitVec 9) (rn rt : BitVec 5) :
    (Cls.run .instr_ldurh ⟨32, ldStUrWord 1 1 imm9 rn rt⟩).run σ =
      urRun .MemOp_LOAD rn.toNat rt.toNat (imm9.signExtend 64)
        (fun a => ldTail 16 32 «ZeroExtend-1» rt.toNat a) σ := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := fld 1 1 imm9 rn rt
  have hel := h.el0
  simp only [Cls.run]
  unfold instr_ldurh
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide),
    slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, pure_bind, hu]
  simp only [bind_run, se9, Outcome.ok_bind', getThe_run, hel,
    show (!(Bits.eq ⟨2, 0⟩ (Bits.lit 2 0))) = false from rfl]
  unfold urRun
  congr 1; funext q
  simp only [hbeq, decide_eq_true_eq, urBody]
  split <;> rfl

theorem ldursw_eq (σ : St) (h : Inv σ) (imm9 : BitVec 9) (rn rt : BitVec 5) :
    (Cls.run .instr_ldursw ⟨32, ldStUrWord 2 2 imm9 rn rt⟩).run σ =
      urRun .MemOp_LOAD rn.toNat rt.toNat (imm9.signExtend 64)
        (fun a => ldTail 32 64 «SignExtend-1» rt.toNat a) σ := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := fld 2 2 imm9 rn rt
  have hel := h.el0
  simp only [Cls.run]
  unfold instr_ldursw
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide),
    slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, pure_bind, hu]
  simp only [bind_run, se9, Outcome.ok_bind', getThe_run, hel,
    show (!(Bits.eq ⟨2, 0⟩ (Bits.lit 2 0))) = false from rfl]
  unfold urRun
  congr 1; funext q
  simp only [hbeq, decide_eq_true_eq, urBody]
  split <;> rfl

theorem sturb_eq (σ : St) (h : Inv σ) (imm9 : BitVec 9) (rn rt : BitVec 5) :
    (Cls.run .instr_sturb ⟨32, ldStUrWord 0 0 imm9 rn rt⟩).run σ =
      urRun .MemOp_STORE rn.toNat rt.toNat (imm9.signExtend 64) (fun a => stTail 8 rt.toNat a) σ := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := fld 0 0 imm9 rn rt
  have hel := h.el0
  simp only [Cls.run]
  unfold instr_sturb
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide),
    slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, pure_bind, hu]
  simp only [bind_run, se9, Outcome.ok_bind', getThe_run, hel,
    show (!(Bits.eq ⟨2, 0⟩ (Bits.lit 2 0))) = false from rfl]
  unfold urRun
  congr 1; funext q
  simp only [hbeq, decide_eq_true_eq, urBody]
  split <;> rfl

theorem sturh_eq (σ : St) (h : Inv σ) (imm9 : BitVec 9) (rn rt : BitVec 5) :
    (Cls.run .instr_sturh ⟨32, ldStUrWord 1 0 imm9 rn rt⟩).run σ =
      urRun .MemOp_STORE rn.toNat rt.toNat (imm9.signExtend 64) (fun a => stTail 16 rt.toNat a) σ := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := fld 1 0 imm9 rn rt
  have hel := h.el0
  simp only [Cls.run]
  unfold instr_sturh
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide),
    slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, pure_bind, hu]
  simp only [bind_run, se9, Outcome.ok_bind', getThe_run, hel,
    show (!(Bits.eq ⟨2, 0⟩ (Bits.lit 2 0))) = false from rfl]
  unfold urRun
  congr 1; funext q
  simp only [hbeq, decide_eq_true_eq, urBody]
  split <;> rfl

theorem slice_opc (w : RegWidth) :
    (Bits.slice (⟨2, sxOpc w⟩ : Bits) 0 1 : M Bits) = pure ⟨1, (sxOpc w).setWidth 1⟩ := by
  simp only [Bits.slice]
  rw [ite_eq_left (by decide)]
  rfl

theorem ldursb_eq (σ : St) (h : Inv σ) (w : RegWidth) (imm9 : BitVec 9) (rn rt : BitVec 5) :
    (Cls.run .instr_ldursb ⟨32, ldStUrWord 0 (sxOpc w) imm9 rn rt⟩).run σ =
      urRun .MemOp_LOAD rn.toNat rt.toNat (imm9.signExtend 64)
        (fun a => ldTail 8 (w.bits : Int) «SignExtend-1» rt.toNat a) σ := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := fld 0 (sxOpc w) imm9 rn rt
  have hel := h.el0
  simp only [Cls.run]
  unfold instr_ldursb
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide),
    slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, pure_bind, hu, slice_opc]
  cases w <;>
  · simp only [sxOpc, show ((⟨1, (2 : BitVec 2).setWidth 1⟩ : Bits).UInt) = 0 from rfl,
      show ((⟨1, (3 : BitVec 2).setWidth 1⟩ : Bits).UInt) = 1 from rfl,
      show (shr 64 0 : M Int) = pure 64 by rfl, show (shr 64 1 : M Int) = pure 32 by rfl, pure_bind]
    simp only [bind_run, se9, Outcome.ok_bind', getThe_run, hel,
      show (!(Bits.eq ⟨2, 0⟩ (Bits.lit 2 0))) = false from rfl]
    unfold urRun
    congr 1; funext q
    simp only [hbeq, decide_eq_true_eq, urBody]
    split <;> rfl

theorem ldursh_eq (σ : St) (h : Inv σ) (w : RegWidth) (imm9 : BitVec 9) (rn rt : BitVec 5) :
    (Cls.run .instr_ldursh ⟨32, ldStUrWord 1 (sxOpc w) imm9 rn rt⟩).run σ =
      urRun .MemOp_LOAD rn.toNat rt.toNat (imm9.signExtend 64)
        (fun a => ldTail 16 (w.bits : Int) «SignExtend-1» rt.toNat a) σ := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := fld 1 (sxOpc w) imm9 rn rt
  have hel := h.el0
  simp only [Cls.run]
  unfold instr_ldursh
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide),
    slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, pure_bind, hu, slice_opc]
  cases w <;>
  · simp only [sxOpc, show ((⟨1, (2 : BitVec 2).setWidth 1⟩ : Bits).UInt) = 0 from rfl,
      show ((⟨1, (3 : BitVec 2).setWidth 1⟩ : Bits).UInt) = 1 from rfl,
      show (shr 64 0 : M Int) = pure 64 by rfl, show (shr 64 1 : M Int) = pure 32 by rfl, pure_bind]
    simp only [bind_run, se9, Outcome.ok_bind', getThe_run, hel,
      show (!(Bits.eq ⟨2, 0⟩ (Bits.lit 2 0))) = false from rfl]
    unfold urRun
    congr 1; funext q
    simp only [hbeq, decide_eq_true_eq, urBody]
    split <;> rfl

/-! ## Each operation -/

theorem zext_eq {n : Nat} (x : BitVec n) (m : Nat) : x.zeroExtend m = BitVec.ofNat m x.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp

theorem ZE_ext (σ : St) (n m : Nat) (hnm : n ≤ m) (x : BitVec n) :
    («ZeroExtend-1» (m : Int) (n : Int) ⟨n, x⟩).run σ = .ok (⟨m, x.zeroExtend m⟩, σ) := by
  rw [ZE_run' σ m n ⟨n, x⟩ rfl (by omega) (by omega)]
  simp only [Int.toNat_natCast, zext_eq]

theorem xval_take (s : MachineData) (pc : Int64) (σ : St) (hrel : Rel ⟨s, pc⟩ σ) (src : RegOrZr .W32)
    (m : Nat) (hm : m ≤ 32) :
    xval σ (zrField src).toNat m = (s.regs.getRegOrZr src).take m := by
  rw [← Branch.xval_w s pc σ hrel src]
  simp only [RegWidth.bits, MemWidth.bits]
  unfold xval
  split
  · ext i hi
    simp [BitVec.take]
  · ext i hi
    have : i < 32 := by omega
    simp [BitVec.take, BitVec.getElem_extractLsb', BitVec.getElem_setWidth, this]

theorem ur_mem {cls : Cls} {size opc : BitVec 2} {rt : BitVec 5} {base : RegOrSp .W64} {off : Int64}
    {e : Enc} (he : e ∈ ldStUrEnc cls size opc rt base off) :
    simm9Fits off = true ∧
      e = ⟨cls, ldStUrWord size opc (BitVec.ofInt 9 off.toInt) (regField base) rt⟩ := by
  unfold ldStUrEnc at he
  split at he
  · exact ⟨‹_›, List.mem_singleton.mp he⟩
  · simp at he

theorem ur_ne_nil (cls : Cls) (size opc : BitVec 2) (rt : BitVec 5) (base : RegOrSp .W64) (off : Int64) :
    ldStUrEnc cls size opc rt base off ≠ [] ↔ simm9Fits off = true := by
  unfold ldStUrEnc
  split <;> simp_all

theorem kraken_ldur [Kraken.Labels] {w : RegWidth} (dst : RegOrZr w) (base : RegOrSp .W64) (c : ConstExpr)
    (p : Std.Rco Int64) (s : MachineData) (post : MachineState → Prop) :
    (KrakenASL.Kraken.run ⟨w, .LDUR dst ⟨base, c⟩⟩ s p).All post ↔
      StackFine s base ∧ ∃ bs, Mem.loadBytes s.dmem (kaddr s base c p) w.bytes = some bs ∧
        post ⟨{ s with regs := s.regs.setRegOrZr dst (BitVec.ofNat w.bits (Nat.ofBytes bs)) }, p.upper⟩ := by
  cases w <;>
  · simp only [KrakenASL.Kraken.run, Instr.interp, Operation.interp, exec_all]
    rw [kraken_uload]
    exact Iff.rfl

theorem kraken_stur [Kraken.Labels] {w : RegWidth} (src : RegOrZr w) (base : RegOrSp .W64) (c : ConstExpr)
    (p : Std.Rco Int64) (s : MachineData) (post : MachineState → Prop) :
    (KrakenASL.Kraken.run ⟨w, .STUR src ⟨base, c⟩⟩ s p).All post ↔
      StackFine s base ∧ (∃ bs, Mem.loadBytes s.dmem (kaddr s base c p) w.bytes = some bs) ∧
        post ⟨{ s with
          dmem := Mem.storeInt s.dmem (kaddr s base c p) w.bytes (s.regs.getRegOrZr src).toInt }, p.upper⟩ := by
  cases w <;>
  · simp only [KrakenASL.Kraken.run, Instr.interp, Operation.interp, exec_all]
    rw [kraken_ustore]
    exact Iff.rfl

theorem kraken_ldurb [Kraken.Labels] (dst : RegOrZr .W32) (base : RegOrSp .W64) (c : ConstExpr)
    (p : Std.Rco Int64) (s : MachineData) (post : MachineState → Prop) :
    (KrakenASL.Kraken.run ⟨.W32, .LDURB dst ⟨base, c⟩⟩ s p).All post ↔
      StackFine s base ∧ ∃ bs, Mem.loadBytes s.dmem (kaddr s base c p) 1 = some bs ∧
        post ⟨{ s with
          regs := s.regs.setRegOrZr dst ((BitVec.ofNat 8 (Nat.ofBytes bs)).zeroExtend 32) }, p.upper⟩ := by
  simp only [KrakenASL.Kraken.run, Instr.interp, Operation.interp, exec_all]
  rw [kraken_uload]
  exact Iff.rfl

theorem kraken_ldurh [Kraken.Labels] (dst : RegOrZr .W32) (base : RegOrSp .W64) (c : ConstExpr)
    (p : Std.Rco Int64) (s : MachineData) (post : MachineState → Prop) :
    (KrakenASL.Kraken.run ⟨.W32, .LDURH dst ⟨base, c⟩⟩ s p).All post ↔
      StackFine s base ∧ ∃ bs, Mem.loadBytes s.dmem (kaddr s base c p) 2 = some bs ∧
        post ⟨{ s with
          regs := s.regs.setRegOrZr dst ((BitVec.ofNat 16 (Nat.ofBytes bs)).zeroExtend 32) }, p.upper⟩ := by
  simp only [KrakenASL.Kraken.run, Instr.interp, Operation.interp, exec_all]
  rw [kraken_uload]
  exact Iff.rfl

theorem kraken_ldursb [Kraken.Labels] {w : RegWidth} (dst : RegOrZr w) (base : RegOrSp .W64) (c : ConstExpr)
    (p : Std.Rco Int64) (s : MachineData) (post : MachineState → Prop) :
    (KrakenASL.Kraken.run ⟨w, .LDURSB dst ⟨base, c⟩⟩ s p).All post ↔
      StackFine s base ∧ ∃ bs, Mem.loadBytes s.dmem (kaddr s base c p) 1 = some bs ∧
        post ⟨{ s with
          regs := s.regs.setRegOrZr dst ((BitVec.ofNat 8 (Nat.ofBytes bs)).signExtend w.bits) }, p.upper⟩ := by
  simp only [KrakenASL.Kraken.run, Instr.interp, Operation.interp, exec_all]
  rw [kraken_uload]
  exact Iff.rfl

theorem kraken_ldursh [Kraken.Labels] {w : RegWidth} (dst : RegOrZr w) (base : RegOrSp .W64) (c : ConstExpr)
    (p : Std.Rco Int64) (s : MachineData) (post : MachineState → Prop) :
    (KrakenASL.Kraken.run ⟨w, .LDURSH dst ⟨base, c⟩⟩ s p).All post ↔
      StackFine s base ∧ ∃ bs, Mem.loadBytes s.dmem (kaddr s base c p) 2 = some bs ∧
        post ⟨{ s with
          regs := s.regs.setRegOrZr dst ((BitVec.ofNat 16 (Nat.ofBytes bs)).signExtend w.bits) }, p.upper⟩ := by
  simp only [KrakenASL.Kraken.run, Instr.interp, Operation.interp, exec_all]
  rw [kraken_uload]
  exact Iff.rfl

theorem kraken_ldursw [Kraken.Labels] (dst : RegOrZr .W64) (base : RegOrSp .W64) (c : ConstExpr)
    (p : Std.Rco Int64) (s : MachineData) (post : MachineState → Prop) :
    (KrakenASL.Kraken.run ⟨.W64, .LDURSW dst ⟨base, c⟩⟩ s p).All post ↔
      StackFine s base ∧ ∃ bs, Mem.loadBytes s.dmem (kaddr s base c p) 4 = some bs ∧
        post ⟨{ s with
          regs := s.regs.setRegOrZr dst ((BitVec.ofNat 32 (Nat.ofBytes bs)).signExtend 64) }, p.upper⟩ := by
  simp only [KrakenASL.Kraken.run, Instr.interp, Operation.interp, exec_all]
  rw [kraken_uload]
  exact Iff.rfl

theorem kraken_sturb [Kraken.Labels] (src : RegOrZr .W32) (base : RegOrSp .W64) (c : ConstExpr)
    (p : Std.Rco Int64) (s : MachineData) (post : MachineState → Prop) :
    (KrakenASL.Kraken.run ⟨.W32, .STURB src ⟨base, c⟩⟩ s p).All post ↔
      StackFine s base ∧ (∃ bs, Mem.loadBytes s.dmem (kaddr s base c p) 1 = some bs) ∧
        post ⟨{ s with
          dmem := Mem.storeInt s.dmem (kaddr s base c p) 1 ((s.regs.getRegOrZr src).take 8).toInt }, p.upper⟩ := by
  simp only [KrakenASL.Kraken.run, Instr.interp, Operation.interp, exec_all]
  rw [kraken_ustore]
  exact Iff.rfl

theorem kraken_sturh [Kraken.Labels] (src : RegOrZr .W32) (base : RegOrSp .W64) (c : ConstExpr)
    (p : Std.Rco Int64) (s : MachineData) (post : MachineState → Prop) :
    (KrakenASL.Kraken.run ⟨.W32, .STURH src ⟨base, c⟩⟩ s p).All post ↔
      StackFine s base ∧ (∃ bs, Mem.loadBytes s.dmem (kaddr s base c p) 2 = some bs) ∧
        post ⟨{ s with
          dmem := Mem.storeInt s.dmem (kaddr s base c p) 2 ((s.regs.getRegOrZr src).take 16).toInt }, p.upper⟩ := by
  simp only [KrakenASL.Kraken.run, Instr.interp, Operation.interp, exec_all]
  rw [kraken_ustore]
  exact Iff.rfl

theorem ldur_matches [Kraken.Labels] {w : RegWidth} (dst : RegOrZr w) (a : UnscaledAddrExpr)
    (p : Std.Rco Int64) (e : Enc) (he : e ∈ encode ⟨w, .LDUR dst a⟩ (·.interp! p)) :
    SoundForAnyPC ⟨w, .LDUR dst a⟩ e p ∧ CompleteForAnyPC ⟨w, .LDUR dst a⟩ e p := by
  obtain ⟨base, c⟩ := a
  simp only [encode] at he
  obtain ⟨hf, rfl⟩ := ur_mem he
  cases w
  · exact ld_matches _ dst base c p _ _ _ 4 (by decide) _ _
      (by simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStUr_fixed]; decide)
      (fun σ h => ldur_eq σ h .W32 _ _ _) (fun σ bs => ZE_same σ 32 _) (off9_eq _ hf)
      (kraken_ldur dst base c p)
      (fun hb => by simp [Instr.spBase, Instr.spBase.isSP, hb])
  · exact ld_matches _ dst base c p _ _ _ 8 (by decide) _ _
      (by simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStUr_fixed]; decide)
      (fun σ h => ldur_eq σ h .W64 _ _ _) (fun σ bs => ZE_same σ 64 _) (off9_eq _ hf)
      (kraken_ldur dst base c p)
      (fun hb => by simp [Instr.spBase, Instr.spBase.isSP, hb])

theorem stur_matches [Kraken.Labels] {w : RegWidth} (src : RegOrZr w) (a : UnscaledAddrExpr)
    (p : Std.Rco Int64) (e : Enc) (he : e ∈ encode ⟨w, .STUR src a⟩ (·.interp! p)) :
    SoundForAnyPC ⟨w, .STUR src a⟩ e p ∧ CompleteForAnyPC ⟨w, .STUR src a⟩ e p := by
  obtain ⟨base, c⟩ := a
  simp only [encode] at he
  obtain ⟨hf, rfl⟩ := ur_mem he
  cases w
  · exact st_matches _ src base c p _ _ _ 4 (by decide) (fun s => s.regs.getRegOrZr src)
      (by simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStUr_fixed]; decide)
      (fun σ h => stur_eq σ h .W32 _ _ _) (fun s pc σ hrel => Branch.xval_w s pc σ hrel src)
      (off9_eq _ hf) (kraken_stur src base c p)
      (fun hb => by simp [Instr.spBase, Instr.spBase.isSP, hb])
  · exact st_matches _ src base c p _ _ _ 8 (by decide) (fun s => s.regs.getRegOrZr src)
      (by simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStUr_fixed]; decide)
      (fun σ h => stur_eq σ h .W64 _ _ _) (fun s pc σ hrel => Branch.xval_w s pc σ hrel src)
      (off9_eq _ hf) (kraken_stur src base c p)
      (fun hb => by simp [Instr.spBase, Instr.spBase.isSP, hb])

theorem ldurb_matches [Kraken.Labels] (dst : RegOrZr .W32) (a : UnscaledAddrExpr)
    (p : Std.Rco Int64) (e : Enc) (he : e ∈ encode ⟨.W32, .LDURB dst a⟩ (·.interp! p)) :
    SoundForAnyPC ⟨.W32, .LDURB dst a⟩ e p ∧ CompleteForAnyPC ⟨.W32, .LDURB dst a⟩ e p := by
  obtain ⟨base, c⟩ := a
  simp only [encode] at he
  obtain ⟨hf, rfl⟩ := ur_mem he
  exact ld_matches _ dst base c p _ _ _ 1 (by decide) _ _
    (by simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStUr_fixed]; decide)
    (fun σ h => ldurb_eq σ h _ _ _) (fun σ bs => ZE_ext σ 8 32 (by decide) _) (off9_eq _ hf)
    (kraken_ldurb dst base c p)
      (fun hb => by simp [Instr.spBase, Instr.spBase.isSP, hb])

theorem ldurh_matches [Kraken.Labels] (dst : RegOrZr .W32) (a : UnscaledAddrExpr)
    (p : Std.Rco Int64) (e : Enc) (he : e ∈ encode ⟨.W32, .LDURH dst a⟩ (·.interp! p)) :
    SoundForAnyPC ⟨.W32, .LDURH dst a⟩ e p ∧ CompleteForAnyPC ⟨.W32, .LDURH dst a⟩ e p := by
  obtain ⟨base, c⟩ := a
  simp only [encode] at he
  obtain ⟨hf, rfl⟩ := ur_mem he
  exact ld_matches _ dst base c p _ _ _ 2 (by decide) _ _
    (by simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStUr_fixed]; decide)
    (fun σ h => ldurh_eq σ h _ _ _) (fun σ bs => ZE_ext σ 16 32 (by decide) _) (off9_eq _ hf)
    (kraken_ldurh dst base c p)
      (fun hb => by simp [Instr.spBase, Instr.spBase.isSP, hb])

theorem ldursb_matches [Kraken.Labels] {w : RegWidth} (dst : RegOrZr w) (a : UnscaledAddrExpr)
    (p : Std.Rco Int64) (e : Enc) (he : e ∈ encode ⟨w, .LDURSB dst a⟩ (·.interp! p)) :
    SoundForAnyPC ⟨w, .LDURSB dst a⟩ e p ∧ CompleteForAnyPC ⟨w, .LDURSB dst a⟩ e p := by
  obtain ⟨base, c⟩ := a
  simp only [encode] at he
  obtain ⟨hf, rfl⟩ := ur_mem he
  exact ld_matches _ dst base c p _ _ _ 1 (by decide) _ _
    (by cases w <;>
      (simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStUr_fixed, sxOpc]
       decide))
    (fun σ h => ldursb_eq σ h w _ _ _)
    (fun σ bs => ShiftBits.SE_gen σ w.bits 8 (by decide) (by cases w <;> decide) _) (off9_eq _ hf)
    (kraken_ldursb dst base c p)
      (fun hb => by simp [Instr.spBase, Instr.spBase.isSP, hb])

theorem ldursh_matches [Kraken.Labels] {w : RegWidth} (dst : RegOrZr w) (a : UnscaledAddrExpr)
    (p : Std.Rco Int64) (e : Enc) (he : e ∈ encode ⟨w, .LDURSH dst a⟩ (·.interp! p)) :
    SoundForAnyPC ⟨w, .LDURSH dst a⟩ e p ∧ CompleteForAnyPC ⟨w, .LDURSH dst a⟩ e p := by
  obtain ⟨base, c⟩ := a
  simp only [encode] at he
  obtain ⟨hf, rfl⟩ := ur_mem he
  exact ld_matches _ dst base c p _ _ _ 2 (by decide) _ _
    (by cases w <;>
      (simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStUr_fixed, sxOpc]
       decide))
    (fun σ h => ldursh_eq σ h w _ _ _)
    (fun σ bs => ShiftBits.SE_gen σ w.bits 16 (by decide) (by cases w <;> decide) _) (off9_eq _ hf)
    (kraken_ldursh dst base c p)
      (fun hb => by simp [Instr.spBase, Instr.spBase.isSP, hb])

theorem ldursw_matches [Kraken.Labels] (dst : RegOrZr .W64) (a : UnscaledAddrExpr)
    (p : Std.Rco Int64) (e : Enc) (he : e ∈ encode ⟨.W64, .LDURSW dst a⟩ (·.interp! p)) :
    SoundForAnyPC ⟨.W64, .LDURSW dst a⟩ e p ∧ CompleteForAnyPC ⟨.W64, .LDURSW dst a⟩ e p := by
  obtain ⟨base, c⟩ := a
  simp only [encode] at he
  obtain ⟨hf, rfl⟩ := ur_mem he
  exact ld_matches _ dst base c p _ _ _ 4 (by decide) _ _
    (by simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStUr_fixed]; decide)
    (fun σ h => ldursw_eq σ h _ _ _) (fun σ bs => ShiftBits.SE_gen σ 64 32 (by decide) (by decide) _)
    (off9_eq _ hf) (kraken_ldursw dst base c p)
      (fun hb => by simp [Instr.spBase, Instr.spBase.isSP, hb])

theorem sturb_matches [Kraken.Labels] (src : RegOrZr .W32) (a : UnscaledAddrExpr)
    (p : Std.Rco Int64) (e : Enc) (he : e ∈ encode ⟨.W32, .STURB src a⟩ (·.interp! p)) :
    SoundForAnyPC ⟨.W32, .STURB src a⟩ e p ∧ CompleteForAnyPC ⟨.W32, .STURB src a⟩ e p := by
  obtain ⟨base, c⟩ := a
  simp only [encode] at he
  obtain ⟨hf, rfl⟩ := ur_mem he
  exact st_matches _ src base c p _ _ _ 1 (by decide) (fun s => (s.regs.getRegOrZr src).take 8)
    (by simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStUr_fixed]; decide)
    (fun σ h => sturb_eq σ h _ _ _) (fun s pc σ hrel => xval_take s pc σ hrel src 8 (by decide))
    (off9_eq _ hf) (kraken_sturb src base c p)
      (fun hb => by simp [Instr.spBase, Instr.spBase.isSP, hb])

theorem sturh_matches [Kraken.Labels] (src : RegOrZr .W32) (a : UnscaledAddrExpr)
    (p : Std.Rco Int64) (e : Enc) (he : e ∈ encode ⟨.W32, .STURH src a⟩ (·.interp! p)) :
    SoundForAnyPC ⟨.W32, .STURH src a⟩ e p ∧ CompleteForAnyPC ⟨.W32, .STURH src a⟩ e p := by
  obtain ⟨base, c⟩ := a
  simp only [encode] at he
  obtain ⟨hf, rfl⟩ := ur_mem he
  exact st_matches _ src base c p _ _ _ 2 (by decide) (fun s => (s.regs.getRegOrZr src).take 16)
    (by simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStUr_fixed]; decide)
    (fun σ h => sturh_eq σ h _ _ _) (fun s pc σ hrel => xval_take s pc σ hrel src 16 (by decide))
    (off9_eq _ hf) (kraken_sturh src base c p)
      (fun hb => by simp [Instr.spBase, Instr.spBase.isSP, hb])

/-! ## Unchecked stack alignment (for `completePre_needed`) -/

theorem ld_unchecked [Kraken.Labels] {w : RegWidth} (dst : RegOrZr w) (base : RegOrSp .W64)
    (c : ConstExpr) (p : Std.Rco Int64) (cls : Cls) (word : BitVec 32) (off : BitVec 64) (kb : Nat)
    (hk : kb = 1 ∨ kb = 2 ∨ kb = 4 ∨ kb = 8) (ext : Int → Int → Bits → Spec.M Bits)
    (F : List UInt8 → BitVec w.bits)
    (hmatch : cls.encodings.any (·.matches word) = true)
    (hcls : ∀ σ, Inv σ → (Cls.run cls ⟨32, word⟩).run σ =
      urRun .MemOp_LOAD (regField base).toNat (zrField dst).toNat off
        (fun a => ldTail ((8 * kb : Nat) : Int) (w.bits : Int) ext (zrField dst).toNat a) σ)
    (hext : ∀ σ bs, (ext (w.bits : Int) ((8 * kb : Nat) : Int)
      ⟨8 * kb, BitVec.ofNat (8 * kb) (Nat.ofBytes bs)⟩).run σ = .ok (⟨w.bits, F bs⟩, σ))
    (hoff : off = BitVec.ofInt 64 (c.interp! p).toInt)
    (s : MachineData) (σ : St) (hs : Setting s p σ) (hn : ¬ StackAlignChecked σ)
    (hmap : Asl.Mem.mapped s.dmem (kaddr s base c p) kb = true) :
    (Arm.run ⟨cls, word⟩ σ).All (fun _ => True) (fun _ => False) := by
  have hrel0 := Branch.rel_kb s _ σ hs.rel
  have hi0 : Inv { σ with krakenBranched := false } := hs.inv.of_fixed rfl
  obtain ⟨bs, hbs⟩ := loadBytes_of_mapped hmap
  have hl : ({ σ with krakenBranched := false } : St).mem.loadBytes
      (baseVal { σ with krakenBranched := false } (regField base).toNat + off) kb = some bs := by
    rw [addr_eq' s _ _ hrel0 base c p off hoff, hrel0.mem]; exact hbs
  have h1 := ld_all _ hi0 base (by rw [hrel0.sp]; rfl) (fun r => by rw [hrel0.gpr r]; rfl)
    (fun _ => .inr (not_checked_kb hn)) off kb hk dst ext bs (F bs) hl hrel0.memLowσ (hext _ bs)
  rw [← hcls _ hi0] at h1
  exact Outcome.All_mono _ (fun _ _ => trivial) (fun _ h => h)
    (arm_all ⟨cls, word⟩ σ _ _ hmatch (by unfold MovWide.wr; split <;> rfl) rfl h1)

theorem st_unchecked [Kraken.Labels] {w : RegWidth} (src : RegOrZr w) (base : RegOrSp .W64)
    (c : ConstExpr) (p : Std.Rco Int64) (cls : Cls) (word : BitVec 32) (off : BitVec 64) (kb : Nat)
    (hk : kb = 1 ∨ kb = 2 ∨ kb = 4 ∨ kb = 8)
    (hmatch : cls.encodings.any (·.matches word) = true)
    (hcls : ∀ σ, Inv σ → (Cls.run cls ⟨32, word⟩).run σ =
      urRun .MemOp_STORE (regField base).toNat (zrField src).toNat off
        (fun a => stTail ((8 * kb : Nat) : Int) (zrField src).toNat a) σ)
    (hoff : off = BitVec.ofInt 64 (c.interp! p).toInt)
    (s : MachineData) (σ : St) (hs : Setting s p σ) (hn : ¬ StackAlignChecked σ)
    (hmap : Asl.Mem.mapped s.dmem (kaddr s base c p) kb = true) :
    (Arm.run ⟨cls, word⟩ σ).All (fun _ => True) (fun _ => False) := by
  have hrel0 := Branch.rel_kb s _ σ hs.rel
  have hi0 : Inv { σ with krakenBranched := false } := hs.inv.of_fixed rfl
  have hm : Asl.Mem.mapped ({ σ with krakenBranched := false } : St).mem
      (baseVal { σ with krakenBranched := false } (regField base).toNat + off) kb = true := by
    rw [addr_eq' s _ _ hrel0 base c p off hoff, hrel0.mem]; exact hmap
  have h1 := st_all _ hi0 base (by rw [hrel0.sp]; rfl) (fun r => by rw [hrel0.gpr r]; rfl)
    (fun _ => .inr (not_checked_kb hn)) off kb hk src hm hrel0.memLowσ
  rw [← hcls _ hi0] at h1
  exact Outcome.All_mono _ (fun _ _ => trivial) (fun _ h => h)
    (arm_all ⟨cls, word⟩ σ _ _ hmatch rfl rfl h1)

theorem ldur_needed [Kraken.Labels] {w : RegWidth} (dst : RegOrZr w) (base : RegOrSp .W64) (c : ConstExpr)
    (p : Std.Rco Int64) (e : Enc) (hb : base.base = .SP)
    (he : e ∈ encode ⟨w, .LDUR dst ⟨base, c⟩⟩ (·.interp! p)) :
    SpNeeded ⟨w, .LDUR dst ⟨base, c⟩⟩ e p (fun s => kaddr s base c p) w.bytes := by
  simp only [encode] at he
  obtain ⟨hf, rfl⟩ := ur_mem he
  refine ⟨fun s σ hs hn hmap => ?_, fun s ha => by rw [kraken_ldur]; exact fun ⟨hst, _⟩ => ha (hst hb)⟩
  cases w
  · exact ld_unchecked dst base c p _ _ _ 4 (by decide) _ _
      (by simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStUr_fixed]; decide)
      (fun σ h => ldur_eq σ h .W32 _ _ _) (fun σ bs => ZE_same σ 32 _) (off9_eq _ hf) s σ hs hn hmap
  · exact ld_unchecked dst base c p _ _ _ 8 (by decide) _ _
      (by simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStUr_fixed]; decide)
      (fun σ h => ldur_eq σ h .W64 _ _ _) (fun σ bs => ZE_same σ 64 _) (off9_eq _ hf) s σ hs hn hmap

theorem stur_needed [Kraken.Labels] {w : RegWidth} (src : RegOrZr w) (base : RegOrSp .W64) (c : ConstExpr)
    (p : Std.Rco Int64) (e : Enc) (hb : base.base = .SP)
    (he : e ∈ encode ⟨w, .STUR src ⟨base, c⟩⟩ (·.interp! p)) :
    SpNeeded ⟨w, .STUR src ⟨base, c⟩⟩ e p (fun s => kaddr s base c p) w.bytes := by
  simp only [encode] at he
  obtain ⟨hf, rfl⟩ := ur_mem he
  refine ⟨fun s σ hs hn hmap => ?_, fun s ha => by rw [kraken_stur]; exact fun ⟨hst, _⟩ => ha (hst hb)⟩
  cases w
  · exact st_unchecked src base c p _ _ _ 4 (by decide)
      (by simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStUr_fixed]; decide)
      (fun σ h => stur_eq σ h .W32 _ _ _) (off9_eq _ hf) s σ hs hn hmap
  · exact st_unchecked src base c p _ _ _ 8 (by decide)
      (by simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStUr_fixed]; decide)
      (fun σ h => stur_eq σ h .W64 _ _ _) (off9_eq _ hf) s σ hs hn hmap

theorem ldurb_needed [Kraken.Labels] (dst : RegOrZr .W32) (base : RegOrSp .W64) (c : ConstExpr)
    (p : Std.Rco Int64) (e : Enc) (hb : base.base = .SP)
    (he : e ∈ encode ⟨.W32, .LDURB dst ⟨base, c⟩⟩ (·.interp! p)) :
    SpNeeded ⟨.W32, .LDURB dst ⟨base, c⟩⟩ e p (fun s => kaddr s base c p) 1 := by
  simp only [encode] at he
  obtain ⟨hf, rfl⟩ := ur_mem he
  refine ⟨fun s σ hs hn hmap => ?_, fun s ha => by rw [kraken_ldurb]; exact fun ⟨hst, _⟩ => ha (hst hb)⟩
  exact ld_unchecked dst base c p _ _ _ 1 (by decide) _ _
    (by simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStUr_fixed]; decide)
    (fun σ h => ldurb_eq σ h _ _ _) (fun σ bs => ZE_ext σ 8 32 (by decide) _) (off9_eq _ hf) s σ hs hn hmap

theorem ldurh_needed [Kraken.Labels] (dst : RegOrZr .W32) (base : RegOrSp .W64) (c : ConstExpr)
    (p : Std.Rco Int64) (e : Enc) (hb : base.base = .SP)
    (he : e ∈ encode ⟨.W32, .LDURH dst ⟨base, c⟩⟩ (·.interp! p)) :
    SpNeeded ⟨.W32, .LDURH dst ⟨base, c⟩⟩ e p (fun s => kaddr s base c p) 2 := by
  simp only [encode] at he
  obtain ⟨hf, rfl⟩ := ur_mem he
  refine ⟨fun s σ hs hn hmap => ?_, fun s ha => by rw [kraken_ldurh]; exact fun ⟨hst, _⟩ => ha (hst hb)⟩
  exact ld_unchecked dst base c p _ _ _ 2 (by decide) _ _
    (by simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStUr_fixed]; decide)
    (fun σ h => ldurh_eq σ h _ _ _) (fun σ bs => ZE_ext σ 16 32 (by decide) _) (off9_eq _ hf) s σ hs hn hmap

theorem ldursb_needed [Kraken.Labels] {w : RegWidth} (dst : RegOrZr w) (base : RegOrSp .W64) (c : ConstExpr)
    (p : Std.Rco Int64) (e : Enc) (hb : base.base = .SP)
    (he : e ∈ encode ⟨w, .LDURSB dst ⟨base, c⟩⟩ (·.interp! p)) :
    SpNeeded ⟨w, .LDURSB dst ⟨base, c⟩⟩ e p (fun s => kaddr s base c p) 1 := by
  simp only [encode] at he
  obtain ⟨hf, rfl⟩ := ur_mem he
  refine ⟨fun s σ hs hn hmap => ?_, fun s ha => by rw [kraken_ldursb]; exact fun ⟨hst, _⟩ => ha (hst hb)⟩
  exact ld_unchecked dst base c p _ _ _ 1 (by decide) _ _
    (by cases w <;>
      (simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStUr_fixed, sxOpc]
       decide))
    (fun σ h => ldursb_eq σ h w _ _ _)
    (fun σ bs => ShiftBits.SE_gen σ w.bits 8 (by decide) (by cases w <;> decide) _) (off9_eq _ hf) s σ hs hn hmap

theorem ldursh_needed [Kraken.Labels] {w : RegWidth} (dst : RegOrZr w) (base : RegOrSp .W64) (c : ConstExpr)
    (p : Std.Rco Int64) (e : Enc) (hb : base.base = .SP)
    (he : e ∈ encode ⟨w, .LDURSH dst ⟨base, c⟩⟩ (·.interp! p)) :
    SpNeeded ⟨w, .LDURSH dst ⟨base, c⟩⟩ e p (fun s => kaddr s base c p) 2 := by
  simp only [encode] at he
  obtain ⟨hf, rfl⟩ := ur_mem he
  refine ⟨fun s σ hs hn hmap => ?_, fun s ha => by rw [kraken_ldursh]; exact fun ⟨hst, _⟩ => ha (hst hb)⟩
  exact ld_unchecked dst base c p _ _ _ 2 (by decide) _ _
    (by cases w <;>
      (simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStUr_fixed, sxOpc]
       decide))
    (fun σ h => ldursh_eq σ h w _ _ _)
    (fun σ bs => ShiftBits.SE_gen σ w.bits 16 (by decide) (by cases w <;> decide) _) (off9_eq _ hf) s σ hs hn hmap

theorem ldursw_needed [Kraken.Labels] (dst : RegOrZr .W64) (base : RegOrSp .W64) (c : ConstExpr)
    (p : Std.Rco Int64) (e : Enc) (hb : base.base = .SP)
    (he : e ∈ encode ⟨.W64, .LDURSW dst ⟨base, c⟩⟩ (·.interp! p)) :
    SpNeeded ⟨.W64, .LDURSW dst ⟨base, c⟩⟩ e p (fun s => kaddr s base c p) 4 := by
  simp only [encode] at he
  obtain ⟨hf, rfl⟩ := ur_mem he
  refine ⟨fun s σ hs hn hmap => ?_, fun s ha => by rw [kraken_ldursw]; exact fun ⟨hst, _⟩ => ha (hst hb)⟩
  exact ld_unchecked dst base c p _ _ _ 4 (by decide) _ _
    (by simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStUr_fixed]; decide)
    (fun σ h => ldursw_eq σ h _ _ _) (fun σ bs => ShiftBits.SE_gen σ 64 32 (by decide) (by decide) _)
    (off9_eq _ hf) s σ hs hn hmap

theorem sturb_needed [Kraken.Labels] (src : RegOrZr .W32) (base : RegOrSp .W64) (c : ConstExpr)
    (p : Std.Rco Int64) (e : Enc) (hb : base.base = .SP)
    (he : e ∈ encode ⟨.W32, .STURB src ⟨base, c⟩⟩ (·.interp! p)) :
    SpNeeded ⟨.W32, .STURB src ⟨base, c⟩⟩ e p (fun s => kaddr s base c p) 1 := by
  simp only [encode] at he
  obtain ⟨hf, rfl⟩ := ur_mem he
  refine ⟨fun s σ hs hn hmap => ?_, fun s ha => by rw [kraken_sturb]; exact fun ⟨hst, _⟩ => ha (hst hb)⟩
  exact st_unchecked src base c p _ _ _ 1 (by decide)
    (by simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStUr_fixed]; decide)
    (fun σ h => sturb_eq σ h _ _ _) (off9_eq _ hf) s σ hs hn hmap

theorem sturh_needed [Kraken.Labels] (src : RegOrZr .W32) (base : RegOrSp .W64) (c : ConstExpr)
    (p : Std.Rco Int64) (e : Enc) (hb : base.base = .SP)
    (he : e ∈ encode ⟨.W32, .STURH src ⟨base, c⟩⟩ (·.interp! p)) :
    SpNeeded ⟨.W32, .STURH src ⟨base, c⟩⟩ e p (fun s => kaddr s base c p) 2 := by
  simp only [encode] at he
  obtain ⟨hf, rfl⟩ := ur_mem he
  refine ⟨fun s σ hs hn hmap => ?_, fun s ha => by rw [kraken_sturh]; exact fun ⟨hst, _⟩ => ha (hst hb)⟩
  exact st_unchecked src base c p _ _ _ 2 (by decide)
    (by simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStUr_fixed]; decide)
    (fun σ h => sturh_eq σ h _ _ _) (off9_eq _ hf) s σ hs hn hmap

/-! ## For the headline -/

theorem ldur_encode_iff (w : RegWidth) (dst : RegOrZr w) (a : UnscaledAddrExpr) (val : ConstExpr → Int64) :
    encode ⟨w, .LDUR dst a⟩ val ≠ [] ↔
      (Instr.inScope ⟨w, .LDUR dst a⟩ && Instr.isEncodable ⟨w, .LDUR dst a⟩ val) = true := by
  obtain ⟨base, c⟩ := a
  simp only [encode, Instr.inScope, Instr.isEncodable, Bool.true_and]
  exact ur_ne_nil ..

theorem stur_encode_iff (w : RegWidth) (src : RegOrZr w) (a : UnscaledAddrExpr) (val : ConstExpr → Int64) :
    encode ⟨w, .STUR src a⟩ val ≠ [] ↔
      (Instr.inScope ⟨w, .STUR src a⟩ && Instr.isEncodable ⟨w, .STUR src a⟩ val) = true := by
  obtain ⟨base, c⟩ := a
  simp only [encode, Instr.inScope, Instr.isEncodable, Bool.true_and]
  exact ur_ne_nil ..

theorem ldurb_encode_iff (dst : RegOrZr .W32) (a : UnscaledAddrExpr) (val : ConstExpr → Int64) :
    encode ⟨.W32, .LDURB dst a⟩ val ≠ [] ↔
      (Instr.inScope ⟨.W32, .LDURB dst a⟩ && Instr.isEncodable ⟨.W32, .LDURB dst a⟩ val) = true := by
  obtain ⟨base, c⟩ := a
  simp only [encode, Instr.inScope, Instr.isEncodable, Bool.true_and]
  exact ur_ne_nil ..

theorem sturb_encode_iff (src : RegOrZr .W32) (a : UnscaledAddrExpr) (val : ConstExpr → Int64) :
    encode ⟨.W32, .STURB src a⟩ val ≠ [] ↔
      (Instr.inScope ⟨.W32, .STURB src a⟩ && Instr.isEncodable ⟨.W32, .STURB src a⟩ val) = true := by
  obtain ⟨base, c⟩ := a
  simp only [encode, Instr.inScope, Instr.isEncodable, Bool.true_and]
  exact ur_ne_nil ..

theorem ldurh_encode_iff (dst : RegOrZr .W32) (a : UnscaledAddrExpr) (val : ConstExpr → Int64) :
    encode ⟨.W32, .LDURH dst a⟩ val ≠ [] ↔
      (Instr.inScope ⟨.W32, .LDURH dst a⟩ && Instr.isEncodable ⟨.W32, .LDURH dst a⟩ val) = true := by
  obtain ⟨base, c⟩ := a
  simp only [encode, Instr.inScope, Instr.isEncodable, Bool.true_and]
  exact ur_ne_nil ..

theorem sturh_encode_iff (src : RegOrZr .W32) (a : UnscaledAddrExpr) (val : ConstExpr → Int64) :
    encode ⟨.W32, .STURH src a⟩ val ≠ [] ↔
      (Instr.inScope ⟨.W32, .STURH src a⟩ && Instr.isEncodable ⟨.W32, .STURH src a⟩ val) = true := by
  obtain ⟨base, c⟩ := a
  simp only [encode, Instr.inScope, Instr.isEncodable, Bool.true_and]
  exact ur_ne_nil ..

theorem ldursb_encode_iff (w : RegWidth) (dst : RegOrZr w) (a : UnscaledAddrExpr) (val : ConstExpr → Int64) :
    encode ⟨w, .LDURSB dst a⟩ val ≠ [] ↔
      (Instr.inScope ⟨w, .LDURSB dst a⟩ && Instr.isEncodable ⟨w, .LDURSB dst a⟩ val) = true := by
  obtain ⟨base, c⟩ := a
  simp only [encode, Instr.inScope, Instr.isEncodable, Bool.true_and]
  exact ur_ne_nil ..

theorem ldursh_encode_iff (w : RegWidth) (dst : RegOrZr w) (a : UnscaledAddrExpr) (val : ConstExpr → Int64) :
    encode ⟨w, .LDURSH dst a⟩ val ≠ [] ↔
      (Instr.inScope ⟨w, .LDURSH dst a⟩ && Instr.isEncodable ⟨w, .LDURSH dst a⟩ val) = true := by
  obtain ⟨base, c⟩ := a
  simp only [encode, Instr.inScope, Instr.isEncodable, Bool.true_and]
  exact ur_ne_nil ..

theorem ldursw_encode_iff (dst : RegOrZr .W64) (a : UnscaledAddrExpr) (val : ConstExpr → Int64) :
    encode ⟨.W64, .LDURSW dst a⟩ val ≠ [] ↔
      (Instr.inScope ⟨.W64, .LDURSW dst a⟩ && Instr.isEncodable ⟨.W64, .LDURSW dst a⟩ val) = true := by
  obtain ⟨base, c⟩ := a
  simp only [encode, Instr.inScope, Instr.isEncodable, Bool.true_and]
  exact ur_ne_nil ..

theorem ldur_matchesASL (w : RegWidth) (dst : RegOrZr w) (a : UnscaledAddrExpr) :
    MatchesASLAnyPC ⟨w, .LDUR dst a⟩ :=
  ⟨fun _ p e he => (ldur_matches dst a p e he).1, fun _ _ p e he => (ldur_matches dst a p e he).2⟩

theorem stur_matchesASL (w : RegWidth) (src : RegOrZr w) (a : UnscaledAddrExpr) :
    MatchesASLAnyPC ⟨w, .STUR src a⟩ :=
  ⟨fun _ p e he => (stur_matches src a p e he).1, fun _ _ p e he => (stur_matches src a p e he).2⟩

theorem ldurb_matchesASL (dst : RegOrZr .W32) (a : UnscaledAddrExpr) : MatchesASLAnyPC ⟨.W32, .LDURB dst a⟩ :=
  ⟨fun _ p e he => (ldurb_matches dst a p e he).1, fun _ _ p e he => (ldurb_matches dst a p e he).2⟩

theorem sturb_matchesASL (src : RegOrZr .W32) (a : UnscaledAddrExpr) : MatchesASLAnyPC ⟨.W32, .STURB src a⟩ :=
  ⟨fun _ p e he => (sturb_matches src a p e he).1, fun _ _ p e he => (sturb_matches src a p e he).2⟩

theorem ldurh_matchesASL (dst : RegOrZr .W32) (a : UnscaledAddrExpr) : MatchesASLAnyPC ⟨.W32, .LDURH dst a⟩ :=
  ⟨fun _ p e he => (ldurh_matches dst a p e he).1, fun _ _ p e he => (ldurh_matches dst a p e he).2⟩

theorem sturh_matchesASL (src : RegOrZr .W32) (a : UnscaledAddrExpr) : MatchesASLAnyPC ⟨.W32, .STURH src a⟩ :=
  ⟨fun _ p e he => (sturh_matches src a p e he).1, fun _ _ p e he => (sturh_matches src a p e he).2⟩

theorem ldursb_matchesASL (w : RegWidth) (dst : RegOrZr w) (a : UnscaledAddrExpr) :
    MatchesASLAnyPC ⟨w, .LDURSB dst a⟩ :=
  ⟨fun _ p e he => (ldursb_matches dst a p e he).1, fun _ _ p e he => (ldursb_matches dst a p e he).2⟩

theorem ldursh_matchesASL (w : RegWidth) (dst : RegOrZr w) (a : UnscaledAddrExpr) :
    MatchesASLAnyPC ⟨w, .LDURSH dst a⟩ :=
  ⟨fun _ p e he => (ldursh_matches dst a p e he).1, fun _ _ p e he => (ldursh_matches dst a p e he).2⟩

theorem ldursw_matchesASL (dst : RegOrZr .W64) (a : UnscaledAddrExpr) : MatchesASLAnyPC ⟨.W64, .LDURSW dst a⟩ :=
  ⟨fun _ p e he => (ldursw_matches dst a p e he).1, fun _ _ p e he => (ldursw_matches dst a p e he).2⟩

end KrakenASL.Proofs.LdUr
