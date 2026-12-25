module

public import KrakenASL.Proofs.Mem
public import KrakenASL.Proofs.MovWide
public import KrakenASL.Proofs.Frame
import all Kraken.Mem

/-! # LDR and STR (immediate, unsigned offset): the spec's step, and Kraken's agreement -/

@[expose] public section

open Kraken.AArch64

namespace KrakenASL.Proofs.LdrStr

open KrakenASL KrakenASL.Spec KrakenASL.Asl KrakenASL.Proofs

theorem fld (size opc : BitVec 2) (imm12 : BitVec 12) (rn rt : BitVec 5) :
    ((ldStUoffWord size opc imm12 rn rt : BitVec 32) >>> 30).setWidth 2 = size ∧
    ((ldStUoffWord size opc imm12 rn rt : BitVec 32) >>> 26).setWidth 1 = 0 ∧
    ((ldStUoffWord size opc imm12 rn rt : BitVec 32) >>> 22).setWidth 2 = opc ∧
    ((ldStUoffWord size opc imm12 rn rt : BitVec 32) >>> 10).setWidth 12 = imm12 ∧
    ((ldStUoffWord size opc imm12 rn rt : BitVec 32) >>> 5).setWidth 5 = rn ∧
    ((ldStUoffWord size opc imm12 rn rt : BitVec 32) >>> 0).setWidth 5 = rt := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext i hi <;>
    simp only [ldStUoffWord, BitVec.getElem_setWidth, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_append] <;>
    rcases i with _|_|_|_|_|_|_|_|_|_|_|_|i <;> first | omega | simp

theorem Outcome.Ex_mono {ε α} {P P' : α → Prop} (o : Outcome ε α) (h : ∀ a, P a → P' a) :
    o.Ex P → o.Ex P' := by
  induction o with
  | ok a => exact h a
  | exc e => exact id
  | fail m => exact id
  | chooseBits w k ih => exact fun ⟨x, hx⟩ => ⟨x, ih x hx⟩
  | chooseInt k ih => exact fun ⟨x, hx⟩ => ⟨x, ih x hx⟩

theorem createAcc1_all (σ : St) (h : Inv σ) (memop : MemOp) (tc : Bool) (rt : Int)
    (P : AccessDescriptor × St → Prop) (Q : Exn × St → Prop)
    (hP : ∀ a, GprAcc a → a.ispair = false → P (a, σ)) :
    ((«CreateAccDescGPR-1» memop false false tc rt).run σ).All P Q := by
  simp only [«CreateAccDescGPR-1»]
  exact createAcc_run σ h memop false tc false rt (-1) _ Q (fun a ha hp => hP a ha hp)

theorem createAcc1_ex (σ : St) (h : Inv σ) (memop : MemOp) (tc : Bool) (rt : Int)
    (P : AccessDescriptor × St → Prop)
    (hP : ∀ a, GprAcc a → a.ispair = false → P (a, σ)) :
    ((«CreateAccDescGPR-1» memop false false tc rt).run σ).Ex P :=
  Outcome.Ex_of_All _ (createAcc1_all σ h memop tc rt P _ hP)

theorem lsl_run (s : St) (imm12 : BitVec 12) (sc : Int) (hsc : sc = 0 ∨ sc = 1 ∨ sc = 2 ∨ sc = 3) :
    (LSL 64 ⟨64, BitVec.ofNat 64 imm12.toNat⟩ sc).run s =
      .ok (⟨64, BitVec.ofNat 64 (imm12.toNat * 2 ^ sc.toNat)⟩, s) := by
  have := imm12.isLt
  rcases hsc with rfl | rfl | rfl | rfl <;>
  · simp [LSL, Asl.assert, Asl.checkInt, «Zeros-1», Asl.Bits.slice, Asl.Bits.concat, Asl.Int.slice]
    all_goals (apply BitVec.eq_of_toNat_eq
               simp [BitVec.toNat_append, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
               try omega)

theorem Int.ofBytes_eq (bs : List UInt8) : Int.ofBytes bs = (Nat.ofBytes bs : Int) := by
  unfold Int.ofBytes Nat.ofBytes
  induction bs with
  | nil => rfl
  | cons b bs ih => rw [List.foldr_cons, List.foldr_cons, ih]; omega

theorem mem_read' (σ : St) (h : Inv σ) (w : RegWidth) (addr : BitVec 64) (a : AccessDescriptor)
    (ha : GprAcc a) (hp : a.ispair = false) (bs : List UInt8)
    (hl : σ.mem.loadBytes addr w.bytes = some bs) (hlow : MemLow σ.mem) :
    (Spec.Mem (w.bits : Int) ⟨64, addr⟩ a).run σ =
      .ok (⟨w.bits, BitVec.ofNat w.bits (Nat.ofBytes bs)⟩, σ) := by
  cases w
  · exact mem_read σ h 4 (by decide) addr a ha hp bs hl hlow
  · exact mem_read σ h 8 (by decide) addr a ha hp bs hl hlow

theorem bind_unit_ok {ε σ'} (o : Outcome ε (Unit × σ')) :
    (o.bind fun p => Outcome.ok ((), p.2)) = o := by
  conv => rhs; rw [← Outcome.bind_pure' o]

theorem ZE_same (s : St) (n : Nat) (v : BitVec n) :
    («ZeroExtend-1» (n : Int) (n : Int) ⟨n, v⟩).run s = .ok (⟨n, v⟩, s) := by
  rw [ZE_run' s n n ⟨n, v⟩ rfl (by omega) (Int.le_refl _)]
  simp

/-- The base register's value, as the spec reads it. -/
def baseVal (σ : St) (rn : Nat) : BitVec 64 :=
  if rn = 31 then σ._SP_EL0.v.setWidth 64 else (σ._R rn).v.setWidth 64

theorem ldr_cls (σ : St) (h : Inv σ) (w : RegWidth) (imm12 : BitVec 12) (base : RegOrSp .W64)
    (dst : RegOrZr w) (hsp : σ._SP_EL0.w = 64) (hR : ∀ r : XReg, (σ._R r.num).w = 64)
    (hal : (regField base).toNat = 31 → (baseVal σ 31).toNat % 16 = 0 ∨ ¬ StackAlignChecked σ)
    (bs : List UInt8)
    (hl : σ.mem.loadBytes (baseVal σ (regField base).toNat +
      BitVec.ofNat 64 (imm12.toNat * w.bytes)) w.bytes = some bs) (hlow : MemLow σ.mem) :
    ((Cls.run .instr_ldr_imm_gen_iclass_unsigned_offset
      ⟨32, ldStUoffWord (w : MemWidth).sizeField 1 imm12 (regField base) (zrField dst)⟩).run σ).All
        (fun p => p.2 = MovWide.wr σ (zrField dst).toNat
          ((BitVec.ofNat w.bits (Nat.ofBytes bs)).setWidth 64)) (fun _ => False) := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := fld (w : MemWidth).sizeField 1 imm12 (regField base) (zrField dst)
  have hel := h.el0
  simp only [Cls.run]
  unfold instr_ldr_imm_gen_iclass_unsigned_offset
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide),
    slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, pure_bind]
  have hu : ∀ x : BitVec 5, ({ w := 5, v := x } : Bits).UInt = (x.toNat : Int) := fun _ => rfl
  simp only [Bool.false_and, Bool.false_or, Bool.false_eq_true, ite_false, Bool.not_false, ite_true, hu]
  have hd := MovWide.Xw_zr_run (σ := σ) dst (BitVec.ofNat w.bits (Nat.ofBytes bs))
  have hm := fun a ha hp => mem_read' σ h w _ a ha hp bs hl hlow
  cases w <;>
  · simp only [MemWidth.sizeField, show ((⟨2, 2⟩ : Bits).UInt) = 2 from rfl,
      show ((⟨2, 3⟩ : Bits).UInt) = 3 from rfl, show (shl 8 2 : M Int) = pure 32 by rfl,
      show (shl 8 3 : M Int) = pure 64 by rfl, pure_bind, beq_self_eq_true, ite_true,
      show ((32 : Int) == 64) = false by rfl, Bool.false_eq_true, ite_false] at *
    simp only [bind_run, ZE_run' σ 64 12 ⟨12, imm12⟩ rfl (by decide) (by decide), Outcome.ok_bind',
      Int.reduceToNat, lsl_run σ imm12 2 (by decide), lsl_run σ imm12 3 (by decide), getThe_run, hel,
      show (!(Bits.eq ⟨2, 0⟩ (Bits.lit 2 0))) = false from rfl]
    rw [Outcome.All_bind]
    refine createAcc1_all σ h _ _ _ _ _ (fun a ha hp => ?_)
    simp only [RegWidth.bits, MemWidth.bits, RegWidth.bytes, MemWidth.bytes] at hm hd hl ⊢
    have hz32 : («ZeroExtend-1» 32 32 ⟨32, BitVec.ofNat 32 (Nat.ofBytes bs)⟩).run σ =
        .ok (⟨32, BitVec.ofNat 32 (Nat.ofBytes bs)⟩, σ) := ZE_same σ 32 _
    have hz64 : («ZeroExtend-1» 64 64 ⟨64, BitVec.ofNat 64 (Nat.ofBytes bs)⟩).run σ =
        .ok (⟨64, BitVec.ofNat 64 (Nat.ofBytes bs)⟩, σ) := ZE_same σ 64 _
    have hd32 : ∀ v : BitVec 32, («X-3» 32 ⟨32, v⟩ ((zrField dst).toNat : Int)) =
        («X-3» ((32 : Nat) : Int) ⟨32, v⟩ ((zrField dst).toNat : Int)) := fun _ => rfl
    have hd64 : ∀ v : BitVec 64, («X-3» 64 ⟨64, v⟩ ((zrField dst).toNat : Int)) =
        («X-3» ((64 : Nat) : Int) ⟨64, v⟩ ((zrField dst).toNat : Int)) := fun _ => rfl
    have hm32 : ∀ ad (x : BitVec 64), Spec.Mem 32 ⟨64, x⟩ ad = Spec.Mem ((32 : Nat) : Int) ⟨64, x⟩ ad :=
      fun _ _ => rfl
    have hm64 : ∀ ad (x : BitVec 64), Spec.Mem 64 ⟨64, x⟩ ad = Spec.Mem ((64 : Nat) : Int) ⟨64, x⟩ ad :=
      fun _ _ => rfl
    obtain ⟨b, _⟩ := base
    cases b with
    | SP =>
      have h31 : (regField (RegOrSp.low .SP .W64)).toNat = 31 := rfl
      have hspv : σ._SP_EL0 = ⟨64, σ._SP_EL0.v.setWidth 64⟩ := by
        revert hsp; generalize σ._SP_EL0 = sp; intro hsp; obtain ⟨sw, sv⟩ := sp
        simp only at hsp; subst hsp; simp
      simp only [h31, baseVal, ite_true] at hal hm
      have hal' := hal trivial
      rw [h31]
      simp only [show (((31 : Nat) : Int) == 31) = true from rfl, ite_true, bind_run,
        checkSP_aligned σ h _ hspv hal', Outcome.ok_bind', SP_run σ 64 (by decide) hel hsp,
        Int.reduceToNat, BitVec.setWidth_eq, addressAdd_run σ h ⟨64, _⟩ _ a rfl ha.el,
        Nat.reducePow]
      try rw [hm32]
      try rw [hm64]
      rw [hm a ha hp, Outcome.ok_bind']
      first | rw [hz32] | rw [hz64]
      rw [Outcome.ok_bind']
      first | rw [hd32, hd] | rw [hd64, hd]
      rfl
    | reg x =>
      have hx : (regField (RegOrSp.low (.reg x) .W64)).toNat = x.num := regField_eq_num _ x rfl
      have hxl := XReg.num_lt x
      simp only [baseVal] at hm
      rw [hx, ite_eq_right (by omega)] at hm
      rw [hx]
      simp only [show (((x.num : Nat) : Int) == 31) = false by simp; omega, Bool.false_eq_true,
        ite_false, bind_run, X_run σ x.num hxl 64 (by decide) (hR x), Outcome.ok_bind',
        Int.reduceToNat, BitVec.setWidth_eq, addressAdd_run σ h ⟨64, _⟩ _ a rfl ha.el,
        Nat.reducePow]
      try rw [hm32]
      try rw [hm64]
      rw [hm a ha hp, Outcome.ok_bind']
      first | rw [hz32] | rw [hz64]
      rw [Outcome.ok_bind']
      first | rw [hd32, hd] | rw [hd64, hd]
      rfl

theorem mem_write' (σ : St) (h : Inv σ) (w : RegWidth) (addr : BitVec 64) (a : AccessDescriptor)
    (ha : GprAcc a) (hp : a.ispair = false) (v : BitVec w.bits)
    (hm : Asl.Mem.mapped σ.mem addr w.bytes = true) (hlow : MemLow σ.mem) :
    («Mem-1» (w.bits : Int) ⟨w.bits, v⟩ ⟨64, addr⟩ a).run σ =
      .ok ((), stored σ addr (Nat.toBytes w.bytes v.toNat)) := by
  cases w
  · exact mem_write σ h 4 (by decide) addr a ha hp v hm hlow
  · exact mem_write σ h 8 (by decide) addr a ha hp v hm hlow

theorem str_cls (σ : St) (h : Inv σ) (w : RegWidth) (imm12 : BitVec 12) (base : RegOrSp .W64)
    (src : RegOrZr w) (hsp : σ._SP_EL0.w = 64) (hR : ∀ r : XReg, (σ._R r.num).w = 64)
    (hal : (regField base).toNat = 31 → (baseVal σ 31).toNat % 16 = 0 ∨ ¬ StackAlignChecked σ)
    (hm : Asl.Mem.mapped σ.mem (baseVal σ (regField base).toNat +
      BitVec.ofNat 64 (imm12.toNat * w.bytes)) w.bytes = true) (hlow : MemLow σ.mem) :
    ((Cls.run .instr_str_imm_gen_iclass_unsigned_offset
      ⟨32, ldStUoffWord (w : MemWidth).sizeField 0 imm12 (regField base) (zrField src)⟩).run σ).All
        (fun p => p.2 = stored σ (baseVal σ (regField base).toNat +
          BitVec.ofNat 64 (imm12.toNat * w.bytes))
          (Nat.toBytes w.bytes (xval σ (zrField src).toNat w.bits).toNat)) (fun _ => False) := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := fld (w : MemWidth).sizeField 0 imm12 (regField base) (zrField src)
  have hel := h.el0
  simp only [Cls.run]
  unfold instr_str_imm_gen_iclass_unsigned_offset
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide),
    slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, pure_bind]
  have hu : ∀ x : BitVec 5, ({ w := 5, v := x } : Bits).UInt = (x.toNat : Int) := fun _ => rfl
  simp only [Bool.false_and, Bool.false_or, Bool.false_eq_true, ite_false, Bool.not_false, ite_true, hu]
  have hx := X_zr_run σ (zrField src) (w.bits : Int) (by cases w <;> decide)
    (Branch.zr_R σ hR src)
  simp only [Int.toNat_natCast] at hx
  have hmw := fun a ha hp => mem_write' σ h w _ a ha hp (xval σ (zrField src).toNat w.bits) hm hlow
  have hz : ∀ n : Nat, (Asl.Int.slice 0 0 (n : Int) : Spec.M Bits).run σ = .ok (⟨n, 0⟩, σ) := by
    intro n; simp only [Asl.Int.slice]; rw [ite_eq_left (by omega)]
    show Outcome.ok _ = _; congr 3 <;> simp
  -- the class's code at width `w`, with its widths written as casts so the lemmas above apply
  have hcls : ∀ (k : AccessDescriptor → Spec.M Unit),
      (∀ a, GprAcc a → a.ispair = false → ((k a).run σ).All
        (fun p => p.2 = stored σ (baseVal σ (regField base).toNat +
          BitVec.ofNat 64 (imm12.toNat * w.bytes))
          (Nat.toBytes w.bytes (xval σ (zrField src).toNat w.bits).toNat)) (fun _ => False)) →
      (((«CreateAccDescGPR-1» MemOp.MemOp_STORE false false ((regField base).toNat != (31 : Int))
        ((zrField src).toNat : Int)) >>= k).run σ).All
        (fun p => p.2 = stored σ (baseVal σ (regField base).toNat +
          BitVec.ofNat 64 (imm12.toNat * w.bytes))
          (Nat.toBytes w.bytes (xval σ (zrField src).toNat w.bits).toNat)) (fun _ => False) := by
    intro k hk
    rw [bind_run, Outcome.All_bind]
    exact createAcc1_all σ h _ _ _ _ _ (fun a ha hp => hk a ha hp)
  have body : ∀ a, GprAcc a → a.ispair = false →
      (((if ((regField base).toNat : Int) = 31 then
            CheckSPAlignment >>= fun _ => SP 64 >>= fun sp =>
              «AddressAdd-1» sp ⟨64, BitVec.ofNat 64 (imm12.toNat * w.bytes)⟩ a
          else X 64 ((regField base).toNat : Int) >>= fun r =>
              «AddressAdd-1» r ⟨64, BitVec.ofNat 64 (imm12.toNat * w.bytes)⟩ a) >>= fun addr =>
        (Asl.Int.slice 0 0 (w.bits : Int) : Spec.M Bits) >>= fun _ =>
        X (w.bits : Int) ((zrField src).toNat : Int) >>= fun d =>
        «Mem-1» (w.bits : Int) d addr a : Spec.M Unit).run σ).All
        (fun p => p.2 = stored σ (baseVal σ (regField base).toNat +
          BitVec.ofNat 64 (imm12.toNat * w.bytes))
          (Nat.toBytes w.bytes (xval σ (zrField src).toNat w.bits).toNat)) (fun _ => False) := by
    intro a ha hp
    have hadd : ((if ((regField base).toNat : Int) = 31 then
            CheckSPAlignment >>= fun _ => SP 64 >>= fun sp =>
              «AddressAdd-1» sp ⟨64, BitVec.ofNat 64 (imm12.toNat * w.bytes)⟩ a
          else X 64 ((regField base).toNat : Int) >>= fun r =>
              «AddressAdd-1» r ⟨64, BitVec.ofNat 64 (imm12.toNat * w.bytes)⟩ a : Spec.M Bits).run σ) =
        .ok (⟨64, baseVal σ (regField base).toNat + BitVec.ofNat 64 (imm12.toNat * w.bytes)⟩, σ) := by
      obtain ⟨b, _⟩ := base
      cases b with
      | SP =>
        have h31 : (regField (RegOrSp.low .SP .W64)).toNat = 31 := rfl
        have hspv : σ._SP_EL0 = ⟨64, σ._SP_EL0.v.setWidth 64⟩ := by
          revert hsp; generalize σ._SP_EL0 = sp; intro hsp; obtain ⟨sw, sv⟩ := sp
          simp only at hsp; subst hsp; simp
        have hal' := hal h31
        rw [h31]
        simp only [baseVal, ite_true] at hal'
        rw [ite_eq_left (by rfl)]
        simp only [baseVal, ite_true, bind_run, checkSP_aligned σ h _ hspv hal', Outcome.ok_bind',
          SP_run σ 64 (by decide) hel hsp, Int.reduceToNat, BitVec.setWidth_eq,
          addressAdd_run σ h ⟨64, _⟩ _ a rfl ha.el]
      | reg x =>
        have hxn : (regField (RegOrSp.low (.reg x) .W64)).toNat = x.num := regField_eq_num _ x rfl
        have hxl := XReg.num_lt x
        rw [hxn, ite_eq_right (show ((x.num : Nat) : Int) ≠ 31 by omega)]
        simp only [baseVal, show x.num ≠ 31 by omega, ite_false, bind_run,
          X_run σ x.num hxl 64 (by decide) (hR x), Outcome.ok_bind', Int.reduceToNat,
          BitVec.setWidth_eq, addressAdd_run σ h ⟨64, _⟩ _ a rfl ha.el]
    rw [bind_run, hadd, Outcome.ok_bind']
    dsimp only
    rw [bind_run, hz, Outcome.ok_bind']
    dsimp only
    rw [bind_run, hx, Outcome.ok_bind']
    dsimp only
    rw [hmw a ha hp]
    rfl
  cases w <;>
  · simp only [MemWidth.sizeField, show ((⟨2, 2⟩ : Bits).UInt) = 2 from rfl,
      show ((⟨2, 3⟩ : Bits).UInt) = 3 from rfl, show (shl 8 2 : M Int) = pure 32 by rfl,
      show (shl 8 3 : M Int) = pure 64 by rfl, pure_bind]
    simp only [bind_run, ZE_run' σ 64 12 ⟨12, imm12⟩ rfl (by decide) (by decide), Outcome.ok_bind',
      Int.reduceToNat, lsl_run σ imm12 2 (by decide), lsl_run σ imm12 3 (by decide), getThe_run, hel,
      show (!(Bits.eq ⟨2, 0⟩ (Bits.lit 2 0))) = false from rfl, Nat.reducePow]
    rw [Outcome.All_bind]
    refine createAcc1_all σ h _ _ _ _ _ (fun a ha hp => ?_)
    have hb := body a ha hp
    have hbeq : (((regField base).toNat : Int) == 31) = decide (((regField base).toNat : Int) = 31) := rfl
    simp only [hbeq, decide_eq_true_eq, ite_run, bind_run] at hb ⊢
    simp only [RegWidth.bits, MemWidth.bits, RegWidth.bytes, MemWidth.bytes] at hb ⊢
    have c32 : ((32 : Nat) : Int) = 32 := rfl
    have c64 : ((64 : Nat) : Int) = 64 := rfl
    split <;> rename_i hc <;> simp only [hc, ite_true, ite_false] at hb <;>
      simp only [Outcome.bind_assoc', c32, c64] at hb <;>
      simpa only [bind_run, pure_run, Outcome.ok_bind', Outcome.bind_pure', bind_unit_ok] using hb

/-! ## Kraken's side -/

/-- Kraken's address for an immediate-offset access without writeback. -/
def kaddr [Kraken.Labels] (s : MachineData) (base : RegOrSp .W64) (c : ConstExpr) (p : Std.Rco Int64) :
    BitVec 64 :=
  BitVec.ofInt 64 ((s.regs.getRegOrSp base).signed + (c.interp! p).toInt)

/-- Kraken's stack check passes: the base is not SP, or SP is 16-byte aligned. -/
def StackFine (s : MachineData) (base : RegOrSp .W64) : Prop :=
  base.base = .SP → s.regs.SP.toBitVec.toNat % 16 = 0

theorem getSP (s : MachineData) : s.regs.getRegOrSp (RegOrSp.low .SP .W64) = s.regs.SP.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp [Reg64s.getRegOrSp, Reg64s.getRegOrSp64, RegOrSp.base, BitVec.take]

theorem sp_bne (x : BitVec 64) : (x % 16#64 != 0#64) = !decide (x.toNat % 16 = 0) := by
  by_cases h : x.toNat % 16 = 0
  · have : x % 16#64 = 0#64 := BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_umod, h])
    simp [this, h]
  · have : x % 16#64 ≠ 0#64 := fun e => h (by simpa [BitVec.toNat_umod] using congrArg BitVec.toNat e)
    simp [this, h]

theorem exec_all [Kraken.Labels] (p : Std.Rco Int64) (k : Unit → Effects) (post : MachineState → Prop) :
    Kraken.Effects.All post (require_exec_access p k) = (k ()).All post := rfl

theorem kraken_ldr [Kraken.Labels] (w : RegWidth) (dst : RegOrZr w) (base : RegOrSp .W64) (c : ConstExpr)
    (s : MachineData) (p : Std.Rco Int64) (post : MachineState → Prop) :
    (KrakenASL.Kraken.run ⟨w, .LDR dst (.addr ⟨base, .imm ⟨c, none⟩⟩)⟩ s p).All post ↔
      StackFine s base ∧ ∃ bs, Mem.loadBytes s.dmem (kaddr s base c p) w.bytes = some bs ∧
        post ⟨{ s with regs := s.regs.setRegOrZr dst (BitVec.ofNat w.bits (Nat.ofBytes bs)) }, p.upper⟩ := by
  obtain ⟨b, _⟩ := base
  cases b with
  | SP =>
    simp only [KrakenASL.Kraken.run, Instr.interp, Operation.interp, AddrOrLit.interpLoad,
      AddrExpr.interpLoad, AddrExpr.checkSPAlignment, AddrExpr.eval, MachineData.load_eq,
      MachineData.setRegOrZr, StackFine, RegOrSp.base, exec_all, kaddr]
    rw [show (RegOrSp.SP : RegOrSp .W64) = RegOrSp.low .SP .W64 from rfl, getSP, sp_bne]
    by_cases ha : s.regs.SP.toBitVec.toNat % 16 = 0
    · simp only [ha, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, true_implies, true_and]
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
    · simp only [UInt64.toNat_toBitVec] at ha
      simp [ha, Kraken.Effects.All]
  | reg x =>
    simp only [KrakenASL.Kraken.run, Instr.interp, Operation.interp, AddrOrLit.interpLoad,
      AddrExpr.interpLoad, AddrExpr.checkSPAlignment, AddrExpr.eval, MachineData.load_eq,
      MachineData.setRegOrZr, StackFine, RegOrSp.base, exec_all, kaddr, reduceCtorEq,
      false_implies, true_and]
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

theorem kraken_str [Kraken.Labels] (w : RegWidth) (src : RegOrZr w) (base : RegOrSp .W64) (c : ConstExpr)
    (s : MachineData) (p : Std.Rco Int64) (post : MachineState → Prop) :
    (KrakenASL.Kraken.run ⟨w, .STR src ⟨base, .imm ⟨c, none⟩⟩⟩ s p).All post ↔
      StackFine s base ∧ (∃ bs, Mem.loadBytes s.dmem (kaddr s base c p) w.bytes = some bs) ∧
        post ⟨{ s with
          dmem := (Mem.storeInt s.dmem (kaddr s base c p) w.bytes (s.regs.getRegOrZr src).toInt) },
          p.upper⟩ := by
  obtain ⟨b, _⟩ := base
  cases b with
  | SP =>
    simp only [KrakenASL.Kraken.run, Instr.interp, Operation.interp,
      AddrExpr.interpStore, AddrExpr.checkSPAlignment, AddrExpr.eval, MachineData.store_eq,
      StackFine, RegOrSp.base, exec_all, kaddr]
    rw [show (RegOrSp.SP : RegOrSp .W64) = RegOrSp.low .SP .W64 from rfl, getSP, sp_bne]
    by_cases ha : s.regs.SP.toBitVec.toNat % 16 = 0
    · simp only [ha, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, true_implies, true_and]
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
    · simp only [UInt64.toNat_toBitVec] at ha
      simp [ha, Kraken.Effects.All]
  | reg x =>
    simp only [KrakenASL.Kraken.run, Instr.interp, Operation.interp,
      AddrExpr.interpStore, AddrExpr.checkSPAlignment, AddrExpr.eval, MachineData.store_eq,
      StackFine, RegOrSp.base, exec_all, kaddr, reduceCtorEq, false_implies, true_and]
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

/-- The rest of LDR (unsigned offset) once the base is read: add the offset, load, write `Rt`. -/
def ldrRest (w : RegWidth) (imm12 : BitVec 12) (t : Nat) (a : AccessDescriptor) (b : Bits) : Spec.M Unit :=
  «AddressAdd-1» b ⟨64, BitVec.ofNat 64 (imm12.toNat * w.bytes)⟩ a >>= fun addr =>
  Spec.Mem (w.bits : Int) addr a >>= fun d =>
  «ZeroExtend-1» (w.bits : Int) (w.bits : Int) d >>= fun v =>
  «X-3» (w.bits : Int) v (t : Int)

/-- LDR (unsigned offset) after its access descriptor is made. -/
def ldrBody (w : RegWidth) (imm12 : BitVec 12) (n t : Nat) (a : AccessDescriptor) : Spec.M Unit :=
  if (n : Int) = 31 then CheckSPAlignment >>= fun _ => SP 64 >>= ldrRest w imm12 t a
  else X 64 (n : Int) >>= ldrRest w imm12 t a

theorem ldr_eq (σ : St) (h : Inv σ) (w : RegWidth) (imm12 : BitVec 12) (base : RegOrSp .W64)
    (dst : RegOrZr w) :
    (Cls.run .instr_ldr_imm_gen_iclass_unsigned_offset
      ⟨32, ldStUoffWord (w : MemWidth).sizeField 1 imm12 (regField base) (zrField dst)⟩).run σ =
    ((«CreateAccDescGPR-1» MemOp.MemOp_LOAD false false ((regField base).toNat != (31 : Int))
        ((zrField dst).toNat : Int)).run σ).bind fun q =>
      (ldrBody w imm12 (regField base).toNat (zrField dst).toNat q.1).run q.2 := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := fld (w : MemWidth).sizeField 1 imm12 (regField base) (zrField dst)
  have hel := h.el0
  simp only [Cls.run]
  unfold instr_ldr_imm_gen_iclass_unsigned_offset
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide),
    slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, pure_bind]
  have hu : ∀ x : BitVec 5, ({ w := 5, v := x } : Bits).UInt = (x.toNat : Int) := fun _ => rfl
  simp only [Bool.false_and, Bool.false_or, Bool.false_eq_true, ite_false, Bool.not_false, ite_true, hu]
  have hbeq : (((regField base).toNat : Int) == 31) = decide (((regField base).toNat : Int) = 31) := rfl
  cases w <;>
  · simp only [MemWidth.sizeField, show ((⟨2, 2⟩ : Bits).UInt) = 2 from rfl,
      show ((⟨2, 3⟩ : Bits).UInt) = 3 from rfl, show (shl 8 2 : M Int) = pure 32 by rfl,
      show (shl 8 3 : M Int) = pure 64 by rfl, pure_bind, beq_self_eq_true, ite_true,
      show ((32 : Int) == 64) = false by rfl, Bool.false_eq_true, ite_false]
    simp only [bind_run, ZE_run' σ 64 12 ⟨12, imm12⟩ rfl (by decide) (by decide), Outcome.ok_bind',
      Int.reduceToNat, lsl_run σ imm12 2 (by decide), lsl_run σ imm12 3 (by decide), getThe_run, hel,
      show (!(Bits.eq ⟨2, 0⟩ (Bits.lit 2 0))) = false from rfl, Nat.reducePow]
    congr 1; funext q
    have c32 : ((32 : Nat) : Int) = 32 := rfl
    have c64 : ((64 : Nat) : Int) = 64 := rfl
    simp only [hbeq, decide_eq_true_eq, ldrBody, bind_pure_unit]
    delta ldrRest
    split <;> rfl

/-- Reading the base register, when SP is aligned or stack alignment is unchecked if SP is the
base. -/
theorem base_run' {α} (σ : St) (h : Inv σ) (base : RegOrSp .W64) (hsp : σ._SP_EL0.w = 64)
    (hR : ∀ r : XReg, (σ._R r.num).w = 64)
    (hal : (regField base).toNat = 31 → (baseVal σ 31).toNat % 16 = 0 ∨ ¬ StackAlignChecked σ)
    (k : Bits → Spec.M α) :
    ((if ((regField base).toNat : Int) = 31 then CheckSPAlignment >>= fun _ => SP 64 >>= k
      else X 64 ((regField base).toNat : Int) >>= k).run σ) =
      (k ⟨64, baseVal σ (regField base).toNat⟩).run σ := by
  have hel := h.el0
  obtain ⟨b, _⟩ := base
  cases b with
  | SP =>
    have h31 : (regField (RegOrSp.low .SP .W64)).toNat = 31 := rfl
    have hspv : σ._SP_EL0 = ⟨64, σ._SP_EL0.v.setWidth 64⟩ := by
      revert hsp; generalize σ._SP_EL0 = sp; intro hsp; obtain ⟨sw, sv⟩ := sp
      simp only at hsp; subst hsp; simp
    have hal' := hal h31
    rw [h31]
    simp only [baseVal, ite_true] at hal'
    rw [ite_eq_left (by rfl)]
    simp only [baseVal, ite_true, bind_run, checkSP_aligned σ h _ hspv hal', Outcome.ok_bind',
      SP_run σ 64 (by decide) hel hsp, Int.reduceToNat]
  | reg x =>
    have hxn : (regField (RegOrSp.low (.reg x) .W64)).toNat = x.num := regField_eq_num _ x rfl
    have hxl := XReg.num_lt x
    rw [hxn, ite_eq_right (show ((x.num : Nat) : Int) ≠ 31 by omega)]
    simp only [baseVal, show x.num ≠ 31 by omega, ite_false, bind_run,
      X_run σ x.num hxl 64 (by decide) (hR x), Outcome.ok_bind', Int.reduceToNat]

/-- Reading the base register, when SP is aligned if it is the base. -/
theorem base_run {α} (σ : St) (h : Inv σ) (base : RegOrSp .W64) (hsp : σ._SP_EL0.w = 64)
    (hR : ∀ r : XReg, (σ._R r.num).w = 64)
    (hal : (regField base).toNat = 31 → (baseVal σ 31).toNat % 16 = 0) (k : Bits → Spec.M α) :
    ((if ((regField base).toNat : Int) = 31 then CheckSPAlignment >>= fun _ => SP 64 >>= k
      else X 64 ((regField base).toNat : Int) >>= k).run σ) =
      (k ⟨64, baseVal σ (regField base).toNat⟩).run σ :=
  base_run' σ h base hsp hR (fun h => .inl (hal h)) k

/-- A load or store through a misaligned SP faults when the OS checks stack alignment. -/
theorem base_sp_bad {α} (σ : St) (h : Inv σ) (sp : BitVec 64) (hsp : σ._SP_EL0 = ⟨64, sp⟩)
    (hc : StackAlignChecked σ) (ha : sp.toNat % 16 ≠ 0) (k : Bits → Spec.M α) :
    ((if ((31 : Nat) : Int) = 31 then CheckSPAlignment >>= fun _ => SP 64 >>= k
      else X 64 ((31 : Nat) : Int) >>= k).run σ).Bad := by
  rw [ite_eq_left (show ((31 : Nat) : Int) = 31 from rfl), bind_run]
  exact Outcome.Bad_bind_left _ _ (checkSP_bad σ h sp hsp hc ha)

theorem ldrRest_bad (σ : St) (h : Inv σ) (w : RegWidth) (imm12 : BitVec 12) (t : Nat)
    (a : AccessDescriptor) (ha : GprAcc a) (hp : a.ispair = false) (b : BitVec 64)
    (hm : Asl.Mem.mapped σ.mem (b + BitVec.ofNat 64 (imm12.toNat * w.bytes)) w.bytes = false) :
    ((ldrRest w imm12 t a ⟨64, b⟩).run σ).Bad := by
  unfold ldrRest
  rw [bind_run, addressAdd_run σ h ⟨64, b⟩ _ a rfl ha.el, Outcome.ok_bind', bind_run]
  apply Outcome.Bad_bind_left
  simp only [BitVec.setWidth_eq]
  cases w
  · exact mem_read_bad σ h 4 (by decide) _ a ha hp hm
  · exact mem_read_bad σ h 8 (by decide) _ a ha hp hm

/-- `step` keeps "every behaviour of the class ends in `σ1`", advancing the PC. -/
theorem arm_all (e : Enc) (σ σ1 σ2 : St) (hm : e.cls.encodings.any (·.matches e.word) = true)
    (hk : σ1.krakenBranched = false) (h2 : { σ1 with «_PC» := σ1._PC.add (Bits.lit 64 4) } = σ2)
    (h : ((e.cls.run ⟨32, e.word⟩).run { σ with krakenBranched := false }).All (fun p => p.2 = σ1)
      (fun _ => False)) :
    (Arm.run e σ).All (fun p => p.2 = σ2) (fun _ => False) := by
  subst h2
  rw [arm_run_noEoi e σ (Outcome.NoRetired_of_All _ _ _ h fun _ h => h.elim)]
  simp only [stepNoEoi, hm, bind_run, ite_run, getThe_run, pure_run, Outcome.ok_bind', modifyThe_run]
  refine (Outcome.All_bind' _ _ _ _).mpr (Outcome.All_mono _ (fun p hp => ?_) (fun _ h => h) h)
  obtain ⟨⟨⟩, s⟩ := p
  simp only at hp
  subst hp
  simp [hk]

/-- A class that faults or fails makes the step fault or fail. -/
theorem arm_bad (e : Enc) (σ : St) (hm : e.cls.encodings.any (·.matches e.word) = true)
    (h : ((e.cls.run ⟨32, e.word⟩).run { σ with krakenBranched := false }).Bad) :
    (Arm.run e σ).Bad :=
  arm_bad_of e σ hm h

/-- The rest of STR (unsigned offset) once the base is read: add the offset, read `Rt`, store. -/
def strRest (w : RegWidth) (imm12 : BitVec 12) (t : Nat) (a : AccessDescriptor) (b : Bits) : Spec.M Unit :=
  «AddressAdd-1» b ⟨64, BitVec.ofNat 64 (imm12.toNat * w.bytes)⟩ a >>= fun addr =>
  (Asl.Int.slice 0 0 (w.bits : Int) : Spec.M Bits) >>= fun _ =>
  X (w.bits : Int) (t : Int) >>= fun d =>
  «Mem-1» (w.bits : Int) d addr a

/-- STR (unsigned offset) after its access descriptor is made. -/
def strBody (w : RegWidth) (imm12 : BitVec 12) (n t : Nat) (a : AccessDescriptor) : Spec.M Unit :=
  if (n : Int) = 31 then CheckSPAlignment >>= fun _ => SP 64 >>= strRest w imm12 t a
  else X 64 (n : Int) >>= strRest w imm12 t a

theorem str_eq (σ : St) (h : Inv σ) (w : RegWidth) (imm12 : BitVec 12) (base : RegOrSp .W64)
    (src : RegOrZr w) :
    (Cls.run .instr_str_imm_gen_iclass_unsigned_offset
      ⟨32, ldStUoffWord (w : MemWidth).sizeField 0 imm12 (regField base) (zrField src)⟩).run σ =
    ((«CreateAccDescGPR-1» MemOp.MemOp_STORE false false ((regField base).toNat != (31 : Int))
        ((zrField src).toNat : Int)).run σ).bind fun q =>
      (strBody w imm12 (regField base).toNat (zrField src).toNat q.1).run q.2 := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := fld (w : MemWidth).sizeField 0 imm12 (regField base) (zrField src)
  have hel := h.el0
  simp only [Cls.run]
  unfold instr_str_imm_gen_iclass_unsigned_offset
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide),
    slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, pure_bind]
  have hu : ∀ x : BitVec 5, ({ w := 5, v := x } : Bits).UInt = (x.toNat : Int) := fun _ => rfl
  simp only [Bool.false_and, Bool.false_or, Bool.false_eq_true, ite_false, Bool.not_false, ite_true, hu]
  have hbeq : (((regField base).toNat : Int) == 31) = decide (((regField base).toNat : Int) = 31) := rfl
  cases w <;>
  · simp only [MemWidth.sizeField, show ((⟨2, 2⟩ : Bits).UInt) = 2 from rfl,
      show ((⟨2, 3⟩ : Bits).UInt) = 3 from rfl, show (shl 8 2 : M Int) = pure 32 by rfl,
      show (shl 8 3 : M Int) = pure 64 by rfl, pure_bind]
    simp only [bind_run, ZE_run' σ 64 12 ⟨12, imm12⟩ rfl (by decide) (by decide), Outcome.ok_bind',
      Int.reduceToNat, lsl_run σ imm12 2 (by decide), lsl_run σ imm12 3 (by decide), getThe_run, hel,
      show (!(Bits.eq ⟨2, 0⟩ (Bits.lit 2 0))) = false from rfl, Nat.reducePow]
    congr 1; funext q
    simp only [hbeq, decide_eq_true_eq, strBody, bind_pure_unit]
    delta strRest
    split <;> rfl

theorem strRest_bad (σ : St) (h : Inv σ) (w : RegWidth) (imm12 : BitVec 12) (src : RegOrZr w)
    (a : AccessDescriptor) (ha : GprAcc a) (hp : a.ispair = false) (b : BitVec 64)
    (hR : ∀ r : XReg, (σ._R r.num).w = 64)
    (hm : Asl.Mem.mapped σ.mem (b + BitVec.ofNat 64 (imm12.toNat * w.bytes)) w.bytes = false) :
    ((strRest w imm12 (zrField src).toNat a ⟨64, b⟩).run σ).Bad := by
  have hx := X_zr_run σ (zrField src) (w.bits : Int) (by cases w <;> decide) (Branch.zr_R σ hR src)
  simp only [Int.toNat_natCast] at hx
  have hz : ∀ n : Nat, (Asl.Int.slice 0 0 (n : Int) : Spec.M Bits).run σ = .ok (⟨n, 0⟩, σ) := by
    intro n; simp only [Asl.Int.slice]; rw [ite_eq_left (by omega)]
    show Outcome.ok _ = _; congr 3 <;> simp
  unfold strRest
  rw [bind_run, addressAdd_run σ h ⟨64, b⟩ _ a rfl ha.el, Outcome.ok_bind', bind_run, hz, Outcome.ok_bind',
    bind_run, hx, Outcome.ok_bind']
  simp only [BitVec.setWidth_eq]
  cases w
  · exact mem_write_bad σ h 4 (by decide) _ a ha hp _ hm
  · exact mem_write_bad σ h 8 (by decide) _ a ha hp _ hm

/-! ## Agreement -/

theorem matches_ldst (w : RegWidth) (opc : BitVec 2) (imm12 : BitVec 12) (rn rt : BitVec 5) (cls : Cls)
    (hc : cls = .instr_ldr_imm_gen_iclass_unsigned_offset ∧ opc = 1 ∨
      cls = .instr_str_imm_gen_iclass_unsigned_offset ∧ opc = 0) :
    cls.encodings.any (·.matches (ldStUoffWord (w : MemWidth).sizeField opc imm12 rn rt)) = true := by
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases w <;>
    simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq, MemWidth.sizeField] <;>
    first
    | (left; ext i hi; simp only [ldStUoffWord, BitVec.getElem_and, BitVec.getElem_append]
       rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> first | omega | simp
       done)
    | (right; ext i hi; simp only [ldStUoffWord, BitVec.getElem_and, BitVec.getElem_append]
       rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> first | omega | simp
       done)

/-- The spec's base register value is Kraken's. -/
theorem baseVal_eq (s : MachineData) (pc : Int64) (σ : St) (hrel : Rel ⟨s, pc⟩ σ) (base : RegOrSp .W64) :
    baseVal σ (regField base).toNat = s.regs.getRegOrSp base := by
  obtain ⟨r, _⟩ := base
  cases r with
  | reg x =>
    have hx := XReg.num_lt x
    rw [regField_eq_num _ x rfl]
    simp only [baseVal, show x.num ≠ 31 by omega, ite_false]
    rw [hrel.gpr x]
    simp [bits64, Reg64s.getRegOrSp, Reg64s.getRegOrSp64, RegOrSp.base, BitVec.take]
  | SP =>
    show baseVal σ 31 = _
    simp only [baseVal, ite_true]
    rw [hrel.sp]
    simp [bits64, Reg64s.getRegOrSp, Reg64s.getRegOrSp64, RegOrSp.base, BitVec.take]

/-- The scaled offset field, scaled back, is the offset. -/
theorem off_eq (w : RegWidth) (off : Int64) (hf : uoffFits (w : MemWidth).bytes off = true) :
    BitVec.ofNat 64 ((BitVec.ofInt 12 (off.toInt / ((w : MemWidth).bytes : Int))).toNat * w.bytes) =
      BitVec.ofInt 64 off.toInt := by
  simp only [uoffFits, decide_eq_true_eq] at hf
  obtain ⟨h0, hm, hl⟩ := hf
  have e1 : (BitVec.ofInt 12 (off.toInt / ((w : MemWidth).bytes : Int))).toNat =
      (off.toInt / ((w : MemWidth).bytes : Int)).toNat := by
    rw [BitVec.toNat_ofInt]
    cases w <;> simp only [MemWidth.bytes] at hm hl ⊢ <;> omega
  have e2 : off.toInt = (((off.toInt / ((w : MemWidth).bytes : Int)).toNat * w.bytes : Nat) : Int) := by
    cases w <;> simp only [MemWidth.bytes, RegWidth.bytes] at hm hl ⊢ <;> omega
  rw [e1, e2, BitVec.ofInt_natCast, ← e2]

theorem addr_eq [Kraken.Labels] (w : RegWidth) (s : MachineData) (pc : Int64) (σ : St)
    (hrel : Rel ⟨s, pc⟩ σ) (base : RegOrSp .W64) (c : ConstExpr) (p : Std.Rco Int64)
    (hf : uoffFits (w : MemWidth).bytes (c.interp! p) = true) :
    baseVal σ (regField base).toNat +
      BitVec.ofNat 64 ((BitVec.ofInt 12 ((c.interp! p).toInt / ((w : MemWidth).bytes : Int))).toNat * w.bytes) =
      kaddr s base c p := by
  rw [baseVal_eq s pc σ hrel, off_eq w _ hf, kaddr, BitVec.ofInt_add, BitVec.signed, BitVec.ofInt_toInt]

theorem hal_of (s : MachineData) (pc : Int64) (σ : St) (hrel : Rel ⟨s, pc⟩ σ) (base : RegOrSp .W64)
    (hst : StackFine s base) : (regField base).toNat = 31 → (baseVal σ 31).toNat % 16 = 0 := by
  obtain ⟨r, _⟩ := base
  cases r with
  | reg x =>
    intro h
    rw [regField_eq_num _ x rfl] at h
    have := XReg.num_lt x
    omega
  | SP =>
    intro h
    have e := baseVal_eq s pc σ hrel (RegOrSp.low .SP .W64)
    rw [show (regField (RegOrSp.low .SP .W64)).toNat = 31 from rfl, getSP] at e
    rw [e]
    exact hst rfl

/-- Kraken's stack check passes whenever the spec's run has no fault. -/
theorem stackFine_of (s : MachineData) (σ : St) (base : RegOrSp .W64)
    (hstack : base.base = .SP → StackOK s σ)
    (hbad : StackAlignChecked σ → base.base = .SP → s.regs.SP.toBitVec.toNat % 16 ≠ 0 → False) :
    StackFine s base := by
  intro hb
  refine Classical.byContradiction fun ha => ?_
  rcases hstack hb with h0 | hc
  · apply ha
    have := congrArg UInt64.toNat h0
    simpa [UInt64.toNat_mod] using this
  · exact hbad hc hb ha

theorem ldr_matches [Kraken.Labels] (w : RegWidth) (dst : RegOrZr w) (base : RegOrSp .W64) (c : ConstExpr)
    (p : Std.Rco Int64) (e : Enc)
    (he : e ∈ encode ⟨w, .LDR dst (.addr ⟨base, .imm ⟨c, none⟩⟩)⟩ (·.interp! p)) :
    SoundForAnyPC ⟨w, .LDR dst (.addr ⟨base, .imm ⟨c, none⟩⟩)⟩ e p ∧
      CompleteForAnyPC ⟨w, .LDR dst (.addr ⟨base, .imm ⟨c, none⟩⟩)⟩ e p := by
  simp only [encode] at he
  have hf : uoffFits (w : MemWidth).bytes (c.interp! p) = true := by
    cases hf : uoffFits (w : MemWidth).bytes (c.interp! p) with
    | false => simp [ldStUoffEnc, hf] at he
    | true => rfl
  simp only [ldStUoffEnc, hf, ite_true, List.mem_singleton] at he
  subst he
  generalize himm : BitVec.ofInt 12 ((c.interp! p).toInt / ((w : MemWidth).bytes : Int)) = imm12
  have hmatch := matches_ldst w 1 imm12 (regField base) (zrField dst) _ (.inl ⟨rfl, rfl⟩)
  -- the spec's run from the state with `krakenBranched` cleared
  have setup : ∀ s σ, Setting s p σ →
      Inv { σ with krakenBranched := false } ∧ Rel ⟨s, p.lower⟩ { σ with krakenBranched := false } ∧
      ({ σ with krakenBranched := false } : St)._SP_EL0.w = 64 ∧
      (∀ r : XReg, (({ σ with krakenBranched := false } : St)._R r.num).w = 64) ∧
      baseVal { σ with krakenBranched := false } (regField base).toNat +
        BitVec.ofNat 64 (imm12.toNat * w.bytes) = kaddr s base c p := by
    intro s σ hs
    have hrel0 := Branch.rel_kb s _ σ hs.rel
    refine ⟨hs.inv.of_fixed rfl, hrel0, by rw [hrel0.sp]; rfl, fun r => by rw [hrel0.gpr r]; rfl, ?_⟩
    rw [← himm]
    exact addr_eq w s _ _ hrel0 base c p hf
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
  refine ⟨fun s σ post hs hk => ?_, fun s σ post hs harm => ?_⟩
  · rw [kraken_ldr] at hk
    obtain ⟨hst, bs, hbs, hpost⟩ := hk
    obtain ⟨hi0, hrel0, hsp0, hR0, hadd⟩ := setup s σ hs
    have hl : ({ σ with krakenBranched := false } : St).mem.loadBytes
        (baseVal { σ with krakenBranched := false } (regField base).toNat +
          BitVec.ofNat 64 (imm12.toNat * w.bytes)) w.bytes = some bs := by
      rw [hadd, hrel0.mem]; exact hbs
    have harm := arm_all ⟨_, ldStUoffWord (w : MemWidth).sizeField 1 imm12 (regField base) (zrField dst)⟩ σ _ _ hmatch (hkb σ _) (hfin σ bs)
      (ldr_cls _ hi0 w imm12 base dst hsp0 hR0 (fun h => .inl (hal_of s _ _ hrel0 base hst h)) bs hl
        hrel0.memLowσ)
    refine Outcome.All_mono _ (fun q hq => ?_) (fun _ h => h) harm
    obtain ⟨_, σ'⟩ := q
    simp only at hq
    subst hq
    obtain ⟨hi, hf, hfr⟩ := MovWide.inv_post σ _ _ hs.inv
    exact ⟨hi, hf, hfr, _, MovWide.rel_post s p.lower p.upper σ hs.rel dst _ (by rw [hs.len]; simp), hpost⟩
  · rw [kraken_ldr]
    obtain ⟨hi0, hrel0, hsp0, hR0, hadd⟩ := setup s σ hs.toSetting
    have hst : StackFine s base := by
      refine stackFine_of s σ base (fun hb => hs.pre (by simp [Instr.spBase, Instr.spBase.isSP, hb]))
        (fun hc hb ha => ?_)
      obtain ⟨r, _⟩ := base
      cases hb
      apply Outcome.not_All_of_Bad _ (arm_bad _ σ hmatch ?_) harm
      rw [ldr_eq _ hi0]
      apply Outcome.Bad_bind_right
      apply createAcc1_ex _ hi0
      intro a _ _
      unfold ldrBody
      exact base_sp_bad _ hi0 _ (by rw [hrel0.sp]; rfl) (StackAlignChecked.krakenBranched false hc) ha _
    have hal := hal_of s _ _ hrel0 base hst
    obtain ⟨bs, hbs⟩ : ∃ bs, Mem.loadBytes s.dmem (kaddr s base c p) w.bytes = some bs := by
      cases hmap : Asl.Mem.mapped ({ σ with krakenBranched := false } : St).mem
          (baseVal { σ with krakenBranched := false } (regField base).toNat +
            BitVec.ofNat 64 (imm12.toNat * w.bytes)) w.bytes
      · exfalso
        apply Outcome.not_All_of_Bad _ (arm_bad _ σ hmatch ?_) harm
        rw [ldr_eq _ hi0]
        apply Outcome.Bad_bind_right
        apply createAcc1_ex _ hi0
        intro a ha hp
        unfold ldrBody
        rw [base_run _ hi0 base hsp0 hR0 hal]
        exact ldrRest_bad _ hi0 w imm12 _ a ha hp _ hmap
      · obtain ⟨bs, hb⟩ := loadBytes_of_mapped hmap
        rw [hadd, hrel0.mem] at hb
        exact ⟨bs, hb⟩
    refine ⟨hst, bs, hbs, ?_⟩
    have hl : ({ σ with krakenBranched := false } : St).mem.loadBytes
        (baseVal { σ with krakenBranched := false } (regField base).toNat +
          BitVec.ofNat 64 (imm12.toNat * w.bytes)) w.bytes = some bs := by
      rw [hadd, hrel0.mem]; exact hbs
    have hall := arm_all ⟨_, ldStUoffWord (w : MemWidth).sizeField 1 imm12 (regField base) (zrField dst)⟩ σ _ _ hmatch (hkb σ _) (hfin σ bs)
      (ldr_cls _ hi0 w imm12 base dst hsp0 hR0 (fun h => .inl (hal h)) bs hl hrel0.memLowσ)
    obtain ⟨q, hq, hq'⟩ := Outcome.exists_of_All_All _ hall harm
    obtain ⟨_, σ'⟩ := q
    simp only at hq'
    subst hq'
    exact hq _ (MovWide.rel_post s p.lower p.upper σ hs.rel dst _ (by rw [hs.len]; simp))

/-- What `completePre_needed` needs of a load or store `i` through SP, encoded as `e` at `p`, whose
access is the `kb` bytes at `A s`: where the OS does not check stack alignment, the spec has no
fault where the access is mapped, whatever SP is; and Kraken faults wherever SP is misaligned. -/
def SpNeeded [Kraken.Labels] (i : Instr) (e : Enc) (p : Std.Rco Int64) (A : MachineData → BitVec 64)
    (kb : Nat) : Prop :=
  (∀ s σ, Setting s p σ → ¬ StackAlignChecked σ → Asl.Mem.mapped s.dmem (A s) kb = true →
    (Arm.run e σ).All (fun _ => True) (fun _ => False)) ∧
  (∀ s : MachineData, s.regs.SP.toBitVec.toNat % 16 ≠ 0 →
    ¬ (KrakenASL.Kraken.run i s p).All (fun _ => True))

/-- Clearing `krakenBranched` keeps stack alignment unchecked. -/
theorem not_checked_kb {σ : St} (hn : ¬ StackAlignChecked σ) :
    ¬ StackAlignChecked { σ with krakenBranched := false } := fun hc => by
  have h := StackAlignChecked.krakenBranched σ.krakenBranched hc
  cases σ; exact hn h

/-- Where the OS does not check stack alignment, LDR (unsigned offset) has no fault where its access
is mapped, whatever SP is (for `completePre_needed`). -/
theorem ldr_unchecked [Kraken.Labels] (w : RegWidth) (dst : RegOrZr w) (base : RegOrSp .W64)
    (c : ConstExpr) (p : Std.Rco Int64) (e : Enc)
    (he : e ∈ encode ⟨w, .LDR dst (.addr ⟨base, .imm ⟨c, none⟩⟩)⟩ (·.interp! p))
    (s : MachineData) (σ : St) (hs : Setting s p σ) (hn : ¬ StackAlignChecked σ)
    (bs : List UInt8) (hbs : Mem.loadBytes s.dmem (kaddr s base c p) w.bytes = some bs) :
    (Arm.run e σ).All (fun _ => True) (fun _ => False) := by
  simp only [encode] at he
  have hf : uoffFits (w : MemWidth).bytes (c.interp! p) = true := by
    cases hf : uoffFits (w : MemWidth).bytes (c.interp! p) with
    | false => simp [ldStUoffEnc, hf] at he
    | true => rfl
  simp only [ldStUoffEnc, hf, ite_true, List.mem_singleton] at he
  subst he
  generalize himm : BitVec.ofInt 12 ((c.interp! p).toInt / ((w : MemWidth).bytes : Int)) = imm12
  have hmatch := matches_ldst w 1 imm12 (regField base) (zrField dst) _ (.inl ⟨rfl, rfl⟩)
  have hrel0 := Branch.rel_kb s _ σ hs.rel
  have hi0 : Inv { σ with krakenBranched := false } := hs.inv.of_fixed rfl
  have hl : ({ σ with krakenBranched := false } : St).mem.loadBytes
      (baseVal { σ with krakenBranched := false } (regField base).toNat +
        BitVec.ofNat 64 (imm12.toNat * w.bytes)) w.bytes = some bs := by
    rw [← himm, addr_eq w s _ _ hrel0 base c p hf, hrel0.mem]; exact hbs
  have hn0 := not_checked_kb hn
  have hall := arm_all ⟨_, ldStUoffWord (w : MemWidth).sizeField 1 imm12 (regField base) (zrField dst)⟩
    σ _ _ hmatch (by unfold MovWide.wr; split <;> rfl) rfl
    (ldr_cls _ hi0 w imm12 base dst (by rw [hrel0.sp]; rfl) (fun r => by rw [hrel0.gpr r]; rfl)
      (fun _ => .inr hn0) bs hl hrel0.memLowσ)
  exact Outcome.All_mono _ (fun _ _ => trivial) (fun _ h => h) hall

/-- Kraken faults on LDR (unsigned offset) through a misaligned SP. -/
theorem kraken_ldr_sp_bad [Kraken.Labels] (w : RegWidth) (dst : RegOrZr w) (base : RegOrSp .W64)
    (c : ConstExpr) (s : MachineData) (p : Std.Rco Int64) (hb : base.base = .SP)
    (ha : s.regs.SP.toBitVec.toNat % 16 ≠ 0) :
    ¬ (KrakenASL.Kraken.run ⟨w, .LDR dst (.addr ⟨base, .imm ⟨c, none⟩⟩)⟩ s p).All (fun _ => True) := by
  rw [kraken_ldr]
  exact fun ⟨hst, _⟩ => ha (hst hb)

/-- The state after a store of `bs` at `addr` and the PC advances. -/
def strPost (σ : St) (addr : BitVec 64) (bs : List UInt8) : St :=
  { stored { σ with krakenBranched := false } addr bs with
    «_PC» := σ.«_PC».add (Bits.lit 64 4) }

theorem strPost_frame (σ : St) (addr : BitVec 64) (bs : List UInt8) :
    (strPost σ addr bs).frame = σ.frame := by
  simp only [strPost, stored, St.frame]

theorem storeInt_eq (w : RegWidth) (m : Asl.Mem) (addr : BitVec 64) (v : BitVec w.bits) :
    Mem.storeInt m addr w.bytes v.toInt = m.storeBytes addr (Nat.toBytes w.bytes v.toNat) := by
  cases w
  · exact congrArg (m.storeBytes addr) (toBytes_toInt 4 v)
  · exact congrArg (m.storeBytes addr) (toBytes_toInt 8 v)

theorem rel_str {w} (s : MachineData) (pc pc' : Int64) (σ : St) (hrel : Rel ⟨s, pc⟩ σ) (src : RegOrZr w)
    (addr : BitVec 64) (hpc : pc'.toBitVec = pc.toBitVec + 4)
    (hm : Asl.Mem.mapped s.dmem addr w.bytes = true) :
    Rel ⟨{ s with dmem := Mem.storeInt s.dmem addr w.bytes (s.regs.getRegOrZr src).toInt }, pc'⟩
      (strPost σ addr (Nat.toBytes w.bytes (xval σ (zrField src).toNat w.bits).toNat)) := by
  refine ⟨hrel.gpr, hrel.sp, hrel.n, hrel.z, hrel.c, hrel.v, ?_, ?_,
    memLow_storeInt hrel.memLow _ _ _ hm⟩
  · simp only [strPost, stored, Asl.Bits.add, Asl.Bits.lit, Asl.Bits.like, hpc]; rw [hrel.pc]; rfl
  · simp only [strPost, stored]
    rw [storeInt_eq, Branch.xval_w s pc σ hrel src, hrel.mem]

theorem str_matches [Kraken.Labels] (w : RegWidth) (src : RegOrZr w) (base : RegOrSp .W64) (c : ConstExpr)
    (p : Std.Rco Int64) (e : Enc)
    (he : e ∈ encode ⟨w, .STR src ⟨base, .imm ⟨c, none⟩⟩⟩ (·.interp! p)) :
    SoundForAnyPC ⟨w, .STR src ⟨base, .imm ⟨c, none⟩⟩⟩ e p ∧
      CompleteForAnyPC ⟨w, .STR src ⟨base, .imm ⟨c, none⟩⟩⟩ e p := by
  simp only [encode] at he
  have hf : uoffFits (w : MemWidth).bytes (c.interp! p) = true := by
    cases hf : uoffFits (w : MemWidth).bytes (c.interp! p) with
    | false => simp [ldStUoffEnc, hf] at he
    | true => rfl
  simp only [ldStUoffEnc, hf, ite_true, List.mem_singleton] at he
  subst he
  generalize himm : BitVec.ofInt 12 ((c.interp! p).toInt / ((w : MemWidth).bytes : Int)) = imm12
  have hmatch := matches_ldst w 0 imm12 (regField base) (zrField src) _ (.inr ⟨rfl, rfl⟩)
  have setup : ∀ s σ, Setting s p σ →
      Inv { σ with krakenBranched := false } ∧ Rel ⟨s, p.lower⟩ { σ with krakenBranched := false } ∧
      ({ σ with krakenBranched := false } : St)._SP_EL0.w = 64 ∧
      (∀ r : XReg, (({ σ with krakenBranched := false } : St)._R r.num).w = 64) ∧
      baseVal { σ with krakenBranched := false } (regField base).toNat +
        BitVec.ofNat 64 (imm12.toNat * w.bytes) = kaddr s base c p := by
    intro s σ hs
    have hrel0 := Branch.rel_kb s _ σ hs.rel
    refine ⟨hs.inv.of_fixed rfl, hrel0, by rw [hrel0.sp]; rfl, fun r => by rw [hrel0.gpr r]; rfl, ?_⟩
    rw [← himm]
    exact addr_eq w s _ _ hrel0 base c p hf
  have hcls : ∀ s σ, Setting s p σ → StackFine s base →
      Asl.Mem.mapped s.dmem (kaddr s base c p) w.bytes = true →
      (Arm.run ⟨.instr_str_imm_gen_iclass_unsigned_offset, ldStUoffWord (w : MemWidth).sizeField 0 imm12 (regField base) (zrField src)⟩ σ).All
        (fun q => q.2 = strPost σ (kaddr s base c p)
          (Nat.toBytes w.bytes (xval σ (zrField src).toNat w.bits).toNat)) (fun _ => False) := by
    intro s σ hs hst hmap
    obtain ⟨hi0, hrel0, hsp0, hR0, hadd⟩ := setup s σ hs
    have hm : Asl.Mem.mapped ({ σ with krakenBranched := false } : St).mem
        (baseVal { σ with krakenBranched := false } (regField base).toNat +
          BitVec.ofNat 64 (imm12.toNat * w.bytes)) w.bytes = true := by
      rw [hadd, hrel0.mem]; exact hmap
    have h1 := str_cls _ hi0 w imm12 base src hsp0 hR0 (fun h => .inl (hal_of s _ _ hrel0 base hst h)) hm
      hrel0.memLowσ
    rw [hadd] at h1
    exact arm_all ⟨.instr_str_imm_gen_iclass_unsigned_offset, ldStUoffWord (w : MemWidth).sizeField 0 imm12 (regField base) (zrField src)⟩ σ _ _
      hmatch rfl rfl h1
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
    have hst : StackFine s base := by
      refine stackFine_of s σ base (fun hb => hs.pre (by simp [Instr.spBase, Instr.spBase.isSP, hb]))
        (fun hc hb ha => ?_)
      obtain ⟨r, _⟩ := base
      cases hb
      apply Outcome.not_All_of_Bad _ (arm_bad _ σ hmatch ?_) harm
      rw [str_eq _ hi0]
      apply Outcome.Bad_bind_right
      apply createAcc1_ex _ hi0
      intro a _ _
      unfold strBody
      exact base_sp_bad _ hi0 _ (by rw [hrel0.sp]; rfl) (StackAlignChecked.krakenBranched false hc) ha _
    have hal := hal_of s _ _ hrel0 base hst
    have hmap : Asl.Mem.mapped s.dmem (kaddr s base c p) w.bytes = true := by
      cases hmap : Asl.Mem.mapped ({ σ with krakenBranched := false } : St).mem
          (baseVal { σ with krakenBranched := false } (regField base).toNat +
            BitVec.ofNat 64 (imm12.toNat * w.bytes)) w.bytes
      · exfalso
        apply Outcome.not_All_of_Bad _ (arm_bad _ σ hmatch ?_) harm
        rw [str_eq _ hi0]
        apply Outcome.Bad_bind_right
        apply createAcc1_ex _ hi0
        intro a ha hp
        unfold strBody
        rw [base_run _ hi0 base hsp0 hR0 hal]
        exact strRest_bad _ hi0 w imm12 src a ha hp _ hR0 hmap
      · rw [hadd, hrel0.mem] at hmap
        exact hmap
    obtain ⟨bs, hbs⟩ := loadBytes_of_mapped hmap
    refine ⟨hst, ⟨bs, hbs⟩, ?_⟩
    obtain ⟨q, hq, hq'⟩ := Outcome.exists_of_All_All _ (hcls s σ hs.toSetting hst hmap) harm
    obtain ⟨_, σ'⟩ := q
    simp only at hq'
    subst hq'
    exact hq _ (rel_str s p.lower p.upper σ hs.rel src _ (by rw [hs.len]; simp) hmap)

/-- Where the OS does not check stack alignment, STR (unsigned offset) has no fault where its access
is mapped, whatever SP is (for `completePre_needed`). -/
theorem str_unchecked [Kraken.Labels] (w : RegWidth) (src : RegOrZr w) (base : RegOrSp .W64)
    (c : ConstExpr) (p : Std.Rco Int64) (e : Enc)
    (he : e ∈ encode ⟨w, .STR src ⟨base, .imm ⟨c, none⟩⟩⟩ (·.interp! p))
    (s : MachineData) (σ : St) (hs : Setting s p σ) (hn : ¬ StackAlignChecked σ)
    (hmap : Asl.Mem.mapped s.dmem (kaddr s base c p) w.bytes = true) :
    (Arm.run e σ).All (fun _ => True) (fun _ => False) := by
  simp only [encode] at he
  have hf : uoffFits (w : MemWidth).bytes (c.interp! p) = true := by
    cases hf : uoffFits (w : MemWidth).bytes (c.interp! p) with
    | false => simp [ldStUoffEnc, hf] at he
    | true => rfl
  simp only [ldStUoffEnc, hf, ite_true, List.mem_singleton] at he
  subst he
  generalize himm : BitVec.ofInt 12 ((c.interp! p).toInt / ((w : MemWidth).bytes : Int)) = imm12
  have hmatch := matches_ldst w 0 imm12 (regField base) (zrField src) _ (.inr ⟨rfl, rfl⟩)
  have hrel0 := Branch.rel_kb s _ σ hs.rel
  have hi0 : Inv { σ with krakenBranched := false } := hs.inv.of_fixed rfl
  have hm : Asl.Mem.mapped ({ σ with krakenBranched := false } : St).mem
      (baseVal { σ with krakenBranched := false } (regField base).toNat +
        BitVec.ofNat 64 (imm12.toNat * w.bytes)) w.bytes = true := by
    rw [← himm, addr_eq w s _ _ hrel0 base c p hf, hrel0.mem]; exact hmap
  have h1 := str_cls _ hi0 w imm12 base src (by rw [hrel0.sp]; rfl) (fun r => by rw [hrel0.gpr r]; rfl)
    (fun _ => .inr (not_checked_kb hn)) hm hrel0.memLowσ
  exact Outcome.All_mono _ (fun _ _ => trivial) (fun _ h => h)
    (arm_all ⟨.instr_str_imm_gen_iclass_unsigned_offset,
      ldStUoffWord (w : MemWidth).sizeField 0 imm12 (regField base) (zrField src)⟩ σ _ _ hmatch rfl rfl h1)

/-- Kraken faults on STR (unsigned offset) through a misaligned SP. -/
theorem kraken_str_sp_bad [Kraken.Labels] (w : RegWidth) (src : RegOrZr w) (base : RegOrSp .W64)
    (c : ConstExpr) (s : MachineData) (p : Std.Rco Int64) (hb : base.base = .SP)
    (ha : s.regs.SP.toBitVec.toNat % 16 ≠ 0) :
    ¬ (KrakenASL.Kraken.run ⟨w, .STR src ⟨base, .imm ⟨c, none⟩⟩⟩ s p).All (fun _ => True) := by
  rw [kraken_str]
  exact fun ⟨hst, _⟩ => ha (hst hb)

theorem ldr_needed [Kraken.Labels] (w : RegWidth) (dst : RegOrZr w) (base : RegOrSp .W64)
    (c : ConstExpr) (p : Std.Rco Int64) (e : Enc) (hb : base.base = .SP)
    (he : e ∈ encode ⟨w, .LDR dst (.addr ⟨base, .imm ⟨c, none⟩⟩)⟩ (·.interp! p)) :
    SpNeeded ⟨w, .LDR dst (.addr ⟨base, .imm ⟨c, none⟩⟩)⟩ e p (fun s => kaddr s base c p) w.bytes := by
  refine ⟨fun s σ hs hn hmap => ?_, fun s ha => kraken_ldr_sp_bad w dst base c s p hb ha⟩
  obtain ⟨bs, hbs⟩ := loadBytes_of_mapped hmap
  exact ldr_unchecked w dst base c p e he s σ hs hn bs hbs

theorem str_needed [Kraken.Labels] (w : RegWidth) (src : RegOrZr w) (base : RegOrSp .W64)
    (c : ConstExpr) (p : Std.Rco Int64) (e : Enc) (hb : base.base = .SP)
    (he : e ∈ encode ⟨w, .STR src ⟨base, .imm ⟨c, none⟩⟩⟩ (·.interp! p)) :
    SpNeeded ⟨w, .STR src ⟨base, .imm ⟨c, none⟩⟩⟩ e p (fun s => kaddr s base c p) w.bytes :=
  ⟨fun s σ hs hn hmap => str_unchecked w src base c p e he s σ hs hn hmap,
    fun s ha => kraken_str_sp_bad w src base c s p hb ha⟩

/-! ## For the headline -/

theorem ldr_encode_iff (w : RegWidth) (dst : RegOrZr w) (a : AddrOrLit) (val : ConstExpr → Int64) :
    encode ⟨w, .LDR dst a⟩ val ≠ [] ↔ (Instr.inScope ⟨w, .LDR dst a⟩ && Instr.isEncodable ⟨w, .LDR dst a⟩ val) = true := by
  rcases a with ⟨base, ⟨c, _ | idx⟩ | r⟩ | (⟨l⟩ | e)
  · simp only [encode, Instr.inScope, Instr.isEncodable, ldStUoffEnc, Bool.true_and]
    split <;> simp_all
  · cases idx <;> simp only [encode, Instr.inScope, Instr.isEncodable, ldStIdxEnc, Bool.true_and] <;>
      split <;> simp_all
  · simp only [encode, Instr.inScope, Instr.isEncodable, ldStRegEnc, Bool.true_and]
    split <;> simp_all
  all_goals first
    | exact iff_of_false (fun h => h rfl) (fun h => Bool.false_ne_true h)
    | (simp only [encode, Instr.inScope, Instr.isEncodable, litEnc, Bool.true_and]
       split <;> simp_all)

theorem str_encode_iff (w : RegWidth) (src : RegOrZr w) (a : AddrExpr) (val : ConstExpr → Int64) :
    encode ⟨w, .STR src a⟩ val ≠ [] ↔ (Instr.inScope ⟨w, .STR src a⟩ && Instr.isEncodable ⟨w, .STR src a⟩ val) = true := by
  rcases a with ⟨base, ⟨c, _ | idx⟩ | r⟩
  · simp only [encode, Instr.inScope, Instr.isEncodable, ldStUoffEnc, Bool.true_and]
    split <;> simp_all
  · cases idx <;> simp only [encode, Instr.inScope, Instr.isEncodable, ldStIdxEnc, Bool.true_and] <;>
      split <;> simp_all
  · simp only [encode, Instr.inScope, Instr.isEncodable, ldStRegEnc, Bool.true_and]
    split <;> simp_all
  all_goals exact iff_of_false (fun h => h rfl) (fun h => Bool.false_ne_true h)

end KrakenASL.Proofs.LdrStr
