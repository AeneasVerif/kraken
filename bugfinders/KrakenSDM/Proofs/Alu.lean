module

public import KrakenSDM.Proofs.Glue
public import KrakenSDM.Proofs.Bridge
public import KrakenSDM.Proofs.Encodable
public import KrakenSDM.Proofs.InstrEqns
public import Lean
public meta import Lean

open Kraken.X64

/-!
# Two-operand ALU operations

`add`, `sub`, and the other two-operand operations have spec forms that differ only in the
operation they call (`Instr_ADD`, `Instr_SUB`, ...). `alu_form` defines each form's code with that
call abstracted, from the generated `ADD` form, so proofs about a form hold for every operation;
each operation's forms are then that code at its own call, by `rfl`.
-/

open Lean Elab Command Meta

/-- `alu_form n from F over c` defines `n core` as the definition `F` with the constant `c`
replaced by `core`. -/
elab "alu_form " n:ident " from " f:ident " over " c:ident : command => do
  let fN ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo f
  let cN ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo c
  let some (.defnInfo fi) := (← getEnv).find? fN | throwError "{fN} is not a definition"
  let some ci := (← getEnv).find? cN | throwError "unknown constant {cN}"
  liftTermElabM do
    withLocalDeclD `core ci.type fun x => do
      let val ← mkLambdaFVars #[x] (fi.value.replace fun e => if e.isConstOf cN then some x else none)
      let ty ← inferType val
      let name := (← getCurrNamespace) ++ n.getId
      let decl : DefinitionVal :=
        { name, levelParams := fi.levelParams, type := ty, value := val, hints := .abbrev, safety := .safe }
      withExporting (addDecl (.defnDecl decl))

@[expose] public section

namespace KrakenSDM.Spec

alu_form aluRR8_00 from Form.ADD_GPR8_GPR8_00 over Instr_ADD
alu_form aluRR8_02 from Form.ADD_GPR8_GPR8_02 over Instr_ADD
alu_form aluRR_01 from Form.ADD_GPRv_GPRv_01 over Instr_ADD
alu_form aluRR_03 from Form.ADD_GPRv_GPRv_03 over Instr_ADD
alu_form aluMR8 from Form.ADD_MEMb_GPR8 over Instr_ADD
alu_form aluMR from Form.ADD_MEMv_GPRv over Instr_ADD
alu_form aluRM8 from Form.ADD_GPR8_MEMb over Instr_ADD
alu_form aluRM from Form.ADD_GPRv_MEMv over Instr_ADD
alu_form aluRI8 from Form.ADD_GPR8_IMMb_80r0 over Instr_ADD
alu_form aluMI8 from Form.ADD_MEMb_IMMb_80r0 over Instr_ADD
alu_form aluRIb from Form.ADD_GPRv_IMMb over Instr_ADD
alu_form aluMIb from Form.ADD_MEMv_IMMb over Instr_ADD
alu_form aluRIz from Form.ADD_GPRv_IMMz over Instr_ADD
alu_form aluMIz from Form.ADD_MEMv_IMMz over Instr_ADD
alu_form aluAL from Form.ADD_AL_IMMb over Instr_ADD
alu_form aluAX from Form.ADD_OrAX_IMMz over Instr_ADD

/-- `RFLAGS` `r` with the status flags a two-operand operation sets for result `v`, carry `cf`,
auxiliary carry `af` and overflow `of`. -/
def aluFlags {n} (r : BitVec 64) (v : BitVec n) (cf af of : Bool) : BitVec 64 :=
  setStatus r cf (Isa.Is_Parity_Even ⟨8, v.setWidth 8⟩) af (v == 0) v.msb of

/-- The flags `aluFlags` sets, read back through the relation, are Kraken's. -/
theorem flagsOf_aluFlags {n} (r : BitVec 64) (v : BitVec n) (cf af of : Bool) :
    flagsOf (aluFlags r v cf af of) = StatusFlags.from_result v ⟨cf, af, of⟩ := by
  rw [aluFlags, flagsOf_setStatus]
  simp only [StatusFlags.from_result, BitVec.take, parity8, extractLsb'_zero]
  rfl

/-- The carry flag in `RFLAGS` is Kraken's, through the relation. -/
theorem _root_.KrakenSDM.Rel.cf {st : MachineState} {σ : St} (h : Rel st σ) : σ.rflags.getLsbD 0 = st.data.status.cf := by
  rw [← h.flags]; rfl

/-- The encoding string of a legacy-map ALU form: opcode byte `opcode`, ModRM `modrm`, memory or
register `ModRM.r/m`, and operand size 8 for a `byte` form. -/
def aluEnc (opcode : Nat) (modrm : Option (Option Nat)) (memory byte : Bool) : FormEncoding :=
  { mandatoryPrefix := none, map := .Map_Legacy_0, opcode, plusR := false, modrm, memory,
    operandSize := if byte then some 8 else none, default64 := false }

/-- The encoding strings of an ALU operation's forms, from its opcode base (`/r` forms are
`base + 0..3`, accumulator forms `base + 4..5`) and its `/digit` in the `80`/`81`/`83` forms.
The encoder reads only the forms; this is what the proofs about every operation at once know of
them, and each operation's instance is checked by `rfl`. -/
structure AluOp.Encodings (op : AluOp) (base digit : Nat) : Prop where
  rr8_00 : op.rr8_00.encoding = aluEnc base (some none) false true
  rr8_02 : op.rr8_02.encoding = aluEnc (base + 2) (some none) false true
  rrv_01 : op.rrv_01.encoding = aluEnc (base + 1) (some none) false false
  rrv_03 : op.rrv_03.encoding = aluEnc (base + 3) (some none) false false
  mr8 : op.mr8.encoding = aluEnc base (some none) true true
  mrv : op.mrv.encoding = aluEnc (base + 1) (some none) true false
  rm8 : op.rm8.encoding = aluEnc (base + 2) (some none) true true
  rmv : op.rmv.encoding = aluEnc (base + 3) (some none) true false
  ri8 : op.ri8.encoding = aluEnc 0x80 (some (some digit)) false true
  mi8 : op.mi8.encoding = aluEnc 0x80 (some (some digit)) true true
  rivb : op.rivb.encoding = aluEnc 0x83 (some (some digit)) false false
  mivb : op.mivb.encoding = aluEnc 0x83 (some (some digit)) true false
  rivz : op.rivz.encoding = aluEnc 0x81 (some (some digit)) false false
  mivz : op.mivz.encoding = aluEnc 0x81 (some (some digit)) true false
  al : op.al.encoding = aluEnc (base + 4) none false true
  ax : op.ax.encoding = aluEnc (base + 5) none false false

/-- Kraken's reads of an operation's two operands, in either order: `dstFirst` reads the
destination first. Only one operand can be in memory, so the order changes no outcome, but it
is how Kraken states each operation. -/
def readPair [Labels] [AddressSize] {w} (dstFirst : Bool) (dst : Dst w) (src : Operand w) (s : MachineData)
    (p : Std.Rco Int64) (k : BitVec w.bits → BitVec w.bits → MachineData → Effects) : Effects :=
  if dstFirst then RegOrMem.interp dst s p (fun x s => src.interp s p (fun y s => k x y s))
  else src.interp s p (fun y s => RegOrMem.interp dst s p (fun x s => k x y s))

theorem readPair_reg_reg [Labels] [AddressSize] {w} (b : Bool) (d r : Reg w) (s : MachineData) (p : Std.Rco Int64)
    (k : BitVec w.bits → BitVec w.bits → MachineData → Effects) :
    readPair b (.reg d) (.regOrMem (.reg r)) s p k = k (s.regs.get d) (s.regs.get r) s := by
  cases b <;> rfl

theorem readPair_reg_imm [Labels] [AddressSize] {w} (b : Bool) (d : Reg w) (c : ConstExpr) (s : MachineData)
    (p : Std.Rco Int64) (k : BitVec w.bits → BitVec w.bits → MachineData → Effects) :
    readPair b (.reg d) (.imm c) s p k = k (s.regs.get d) ((c.interp! p).toBitVec.truncate _) s := by
  cases b <;> rfl

/-- A two-operand ALU operation, as Kraken's `kop dst src` and as the spec's `instr`, which agree:
on the carry flag `c` before the operation and values `x` (the destination's) and `y` (the
source's) both compute `res c x y` and set the flags from `cf`, `af` and `of`. If `afU`, both
leave AF undefined, and `af` is given the chosen bit. `dstFirst` is the order of Kraken's reads.
`op` gives the encoder's rows and forms, whose encoding strings are as `base` and `digit` say,
and each form is the abstracted `alu*` code at `instr`. -/
structure Alu where
  op : AluOp
  base : Nat
  digit : Nat
  enc : op.Encodings base digit
  kop : ∀ {w}, Dst w → Operand w → Operation w
  instr : Int → Bits → Bits → M Bits
  dstFirst : Bool
  afU : Bool
  res : ∀ {n}, Bool → BitVec n → BitVec n → BitVec n
  cf : ∀ {n}, Bool → BitVec n → BitVec n → Bool
  af : ∀ {n}, Bool → BitVec n → BitVec n → Bool → Bool
  of : ∀ {n}, Bool → BitVec n → BitVec n → Bool
  run : ∀ (n : Nat), 8 ≤ n → ∀ (x y : BitVec n) (σ : St),
    (instr n ⟨n, x⟩ ⟨n, y⟩).run σ = pick afU fun a =>
      .ok (⟨n, res (σ.rflags.getLsbD 0) x y⟩, { σ with
        rflags := aluFlags σ.rflags (res (σ.rflags.getLsbD 0) x y) (cf (σ.rflags.getLsbD 0) x y)
          (af (σ.rflags.getLsbD 0) x y a) (of (σ.rflags.getLsbD 0) x y) })
  interp : ∀ [Labels] [AddressSize] {w} (dst : Dst w) (src : Operand w) (p : Std.Rco Int64) (s : MachineData)
      (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects),
    Operation.interp (kop dst src) p s next jmp =
      readPair dstFirst dst src s p (fun x y s =>
        let c := s.status.cf
        kpick afU fun a =>
          { s with status := StatusFlags.from_result (res c x y) ⟨cf c x y, af c x y a, of c x y⟩ }.set dst
            (res c x y) p next)
  encoder : ∀ w, AluInstr w kop op
  /-- At a 32-bit address size, the rows at 64 bits with a `67` (`rows32`). -/
  encoder32 : ∀ w, AluInstr32 w kop
  f_rr8_00 : op.rr8_00.run = aluRR8_00 instr
  f_rr8_02 : op.rr8_02.run = aluRR8_02 instr
  f_rrv_01 : op.rrv_01.run = aluRR_01 instr
  f_rrv_03 : op.rrv_03.run = aluRR_03 instr
  f_mr8 : op.mr8.run = aluMR8 instr
  f_mrv : op.mrv.run = aluMR instr
  f_rm8 : op.rm8.run = aluRM8 instr
  f_rmv : op.rmv.run = aluRM instr
  f_ri8 : op.ri8.run = aluRI8 instr
  f_mi8 : op.mi8.run = aluMI8 instr
  f_rivb : op.rivb.run = aluRIb instr
  f_mivb : op.mivb.run = aluMIb instr
  f_rivz : op.rivz.run = aluRIz instr
  f_mivz : op.mivz.run = aluMIz instr
  f_al : op.al.run = aluAL instr
  f_ax : op.ax.run = aluAX instr
  /-- `kop` is legacy-encoded (for `addr64_tac`). -/
  kop_vex : ∀ {w} (d : Dst w) (s : Operand w), (kop d s).vex = false := by intros; rfl

attribute [op_legacy] Alu.kop_vex

/-- `==` on widths is equality, so `simp` can decide it on literals. -/
theorem Width.beq_eq (a b : Width) : (a == b) = decide (a = b) := by
  cases a <;> cases b <;> rfl

/-- The encoding strings of `A`'s forms, as rewrite rules (`simp [Alu.encoding]` computes the
encoder's rows for `A`). -/
theorem Alu.encoding (A : Alu) :
    A.op.rr8_00.encoding = aluEnc A.base (some none) false true ∧
    A.op.rr8_02.encoding = aluEnc (A.base + 2) (some none) false true ∧
    A.op.rrv_01.encoding = aluEnc (A.base + 1) (some none) false false ∧
    A.op.rrv_03.encoding = aluEnc (A.base + 3) (some none) false false ∧
    A.op.mr8.encoding = aluEnc A.base (some none) true true ∧
    A.op.mrv.encoding = aluEnc (A.base + 1) (some none) true false ∧
    A.op.rm8.encoding = aluEnc (A.base + 2) (some none) true true ∧
    A.op.rmv.encoding = aluEnc (A.base + 3) (some none) true false ∧
    A.op.ri8.encoding = aluEnc 0x80 (some (some A.digit)) false true ∧
    A.op.mi8.encoding = aluEnc 0x80 (some (some A.digit)) true true ∧
    A.op.rivb.encoding = aluEnc 0x83 (some (some A.digit)) false false ∧
    A.op.mivb.encoding = aluEnc 0x83 (some (some A.digit)) true false ∧
    A.op.rivz.encoding = aluEnc 0x81 (some (some A.digit)) false false ∧
    A.op.mivz.encoding = aluEnc 0x81 (some (some A.digit)) true false ∧
    A.op.al.encoding = aluEnc (A.base + 4) none false true ∧
    A.op.ax.encoding = aluEnc (A.base + 5) none false false :=
  let h := A.enc
  ⟨h.rr8_00, h.rr8_02, h.rrv_01, h.rrv_03, h.mr8, h.mrv, h.rm8, h.rmv, h.ri8, h.mi8, h.rivb, h.mivb, h.rivz,
    h.mivz, h.al, h.ax⟩

/-- The spec's `Add` helper: the sum, carry, overflow and the carry out of bit 3. -/
theorem Add_eq (n : Nat) (hn : 4 ≤ n) (a b : BitVec n) :
    Spec.Add ⟨n, a⟩ ⟨n, b⟩ =
      (⟨n, a + b⟩,
       Isa.Bit ((a + b).toNat != a.toNat + b.toNat),
       Isa.Bit ((a + b).toInt != a.toInt + b.toInt),
       Isa.Bit (((a + b).setWidth 4).toNat != (a.setWidth 4).toNat + (b.setWidth 4).toNat)) := by
  simp only [Spec.Add, Sliceable.slice, Isa.Unsigned, Isa.Signed, Isa.bv, Id.run, pure]
  simp [BitVec.ofInt_natAdd, Isa.Bit, Isa.bv]
  have h2 : ((2 : Int) ^ n) = ((2 ^ n : Nat) : Int) := by simp
  have h16 : 16 ∣ 2 ^ n := ⟨2 ^ (n - 4), by rw [show n = 4 + (n - 4) by omega, Nat.pow_add]; simp⟩
  simp only [h2, ← Int.natCast_add, ← Int.natCast_emod, Int.ofNat_inj, Nat.mod_mod_of_dvd _ h16]
  refine ⟨?_, ?_, ?_⟩
  · split <;> simp_all
  · split <;> simp_all
  · have ha := a.isLt; have hb := b.isLt
    split <;> rename_i h <;> split <;> simp_all <;> omega

/-- A difference of `toNat`s, as a bitvector of any width. -/
theorem ofInt_sub_toNat (m n : Nat) (x y : BitVec n) :
    BitVec.ofInt m ((x.toNat : Int) - y.toNat) = x.setWidth m - y.setWidth m := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.ofInt_natCast, BitVec.ofInt_natCast,
    BitVec.ofNat_toNat, BitVec.ofNat_toNat, BitVec.sub_eq_add_neg]

/-- The spec's `Subtract` helper: the difference, borrow, overflow and the borrow into bit 4, in
Kraken's terms. -/
theorem Subtract_eq (n : Nat) (hn : 4 ≤ n) (x y : BitVec n) :
    Spec.Subtract ⟨n, x⟩ ⟨n, y⟩ =
      (⟨n, x - y⟩,
       Isa.Bit ((x - y).unsigned != x.unsigned - y.unsigned),
       Isa.Bit ((x - y).signed != x.signed - y.signed),
       Isa.Bit (((x - y).take 4).unsigned != (x.take 4).unsigned - (y.take 4).unsigned)) := by
  simp only [Spec.Subtract, Sliceable.slice, Isa.Unsigned, Isa.Signed, Isa.bv, Id.run, pure, checked]
  simp [ofInt_sub_toNat, BitVec.unsigned, BitVec.signed, BitVec.take, extractLsb'_zero, Isa.Bit, Isa.bv, IsaEq.eq]
  have hm : (((2 ^ n - y.toNat : Nat) : Int) + x.toNat) % 2 ^ n % 16 =
      (((16 - y.toNat % 16 : Nat) : Int) + x.toNat) % 16 := by
    have hy := y.isLt
    obtain ⟨k, hk⟩ : (16 : Nat) ∣ 2 ^ n := ⟨2 ^ (n - 4), by rw [show n = 4 + (n - 4) by omega, Nat.pow_add]; simp⟩
    have h16 : (16 : Int) ∣ 2 ^ n := ⟨k, by rw [show (2 : Int) ^ n = ((2 ^ n : Nat) : Int) by simp, hk]; simp⟩
    rw [Int.emod_emod_of_dvd _ h16]
    generalize x.toNat = X at *
    generalize y.toNat = Y at *
    rw [hk] at hy ⊢
    omega
  rw [hm]
  refine ⟨?_, ?_, ?_⟩ <;> split <;> simp_all

/-- The spec's `Add` helper with carry-in `c`, in Kraken's terms. -/
theorem Add_eq_c (n : Nat) (hn : 4 ≤ n) (a b : BitVec n) (c : Bool) :
    Spec.Add ⟨n, a⟩ ⟨n, b⟩ ⟨1, BitVec.ofBool c⟩ =
      (⟨n, a + b + BitVec.ofNat n c.toNat⟩,
       Isa.Bit ((a + b + BitVec.ofNat n c.toNat).toNat != a.toNat + b.toNat + c.toNat),
       Isa.Bit ((a + b + BitVec.ofNat n c.toNat).toInt != a.toInt + b.toInt + c.toNat),
       Isa.Bit (((a + b + BitVec.ofNat n c.toNat).setWidth 4).toNat !=
         (a.setWidth 4).toNat + (b.setWidth 4).toNat + c.toNat)) := by
  simp only [Spec.Add, Sliceable.slice, Isa.Unsigned, Isa.Signed, Isa.bv, Id.run, pure]
  simp [Isa.Bit, Isa.bv]
  have hc : (BitVec.ofNat n c.toNat).toInt = c.toNat := by
    cases c <;> simp [BitVec.toInt_one (show 1 < n by omega)]
  have h16 : 16 ∣ 2 ^ n := ⟨2 ^ (n - 4), by rw [show n = 4 + (n - 4) by omega, Nat.pow_add]; simp⟩
  have h2 : ((2 : Int) ^ n) = ((2 ^ n : Nat) : Int) := by simp
  have ha := a.isLt; have hbl := b.isLt; have hp := Nat.two_pow_pos n
  simp only [hc, h2, ← Int.natCast_add, ← Int.natCast_emod, Nat.mod_mod_of_dvd _ h16]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [BitVec.ofInt_natCast]; apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]
  · split <;> rename_i h <;> rw [Int.max_eq_left (by omega), Int.ofNat_inj] at h <;>
      split <;> first | rfl | omega
  · have hb : ((a.toNat + b.toNat + c.toNat : Nat) : Int).bmod (2 ^ n) =
        (a.toInt + b.toInt + c.toNat).bmod (2 ^ n) := by
      rw [BitVec.toInt_eq_toNat_bmod a, BitVec.toInt_eq_toNat_bmod b]
      push_cast
      simp [Int.add_bmod, Int.bmod_bmod]
    simp only [hb]; split <;> rfl
  · split <;> rename_i h <;> rw [Int.max_eq_left (by omega)] at h <;>
      split <;> first | rfl | omega

/-- The spec's `Subtract` helper with borrow-in `c`, in Kraken's terms. -/
theorem Subtract_eq_c (n : Nat) (hn : 4 ≤ n) (x y : BitVec n) (c : Bool) :
    Spec.Subtract ⟨n, x⟩ ⟨n, y⟩ ⟨1, BitVec.ofBool c⟩ =
      (⟨n, x - y - BitVec.ofNat n c.toNat⟩,
       Isa.Bit ((x - y - BitVec.ofNat n c.toNat).unsigned != x.unsigned - y.unsigned - (c.toNat : Int)),
       Isa.Bit ((x - y - BitVec.ofNat n c.toNat).signed != x.signed - y.signed - (c.toNat : Int)),
       Isa.Bit (((x - y - BitVec.ofNat n c.toNat).take 4).unsigned !=
         (x.take 4).unsigned - (y.take 4).unsigned - (c.toNat : Int))) := by
  have hr : x - y - BitVec.ofNat n c.toNat = BitVec.ofInt n ((x.toNat : Int) - (y.toNat + c.toNat)) := by
    rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.ofInt_natCast, ← Int.natCast_add,
      BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.sub_sub,
      BitVec.sub_eq_add_neg]
    simp
  have h16 : (16 : Int) ∣ 2 ^ n := ⟨2 ^ (n - 4), by rw [show n = 4 + (n - 4) by omega, Int.pow_add]; simp⟩
  rw [hr]
  simp only [Spec.Subtract, Sliceable.slice, Isa.Unsigned, Isa.Signed, Isa.bv, Id.run, pure, checked,
    BitVec.unsigned, BitVec.signed, BitVec.take, extractLsb'_zero, Isa.Bit, Isa.bv, IsaEq.eq]
  have hp : (0 : Int) < 2 ^ n := by exact_mod_cast Nat.two_pow_pos n
  have hm : max ((↑x.toNat - (↑y.toNat + ↑c.toNat) : Int) % 2 ^ n) 0 = (↑x.toNat - (↑y.toNat + ↑c.toNat)) % 2 ^ n :=
    Int.max_eq_left (Int.emod_nonneg _ (by omega))
  simp [BitVec.toNat_ofInt, BitVec.toInt_ofInt, Int.sub_sub, hm, Int.emod_emod_of_dvd _ h16]
  rw [Int.max_eq_left (Int.emod_nonneg _ (by decide))]
  refine ⟨?_, ?_, ?_⟩ <;> split <;> simp_all

/-- `add`: Kraken adds the source to the destination. -/
def Alu.add : Alu where
  op := .add
  base := 0x00
  digit := 0
  enc := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  kop := .add
  instr := Instr_ADD
  dstFirst := false
  afU := false
  res _ x y := y + x
  cf _ x y := (y + x).unsigned != y.unsigned + x.unsigned
  af _ x y _ := ((y + x).take 4).unsigned != (y.take 4).unsigned + (x.take 4).unsigned
  of _ x y := (y + x).signed != y.signed + x.signed
  run n hn x y σ := by
    simp only [BitVec.unsigned, BitVec.signed, BitVec.take, extractLsb'_zero, ← Int.natCast_add, bne_natCast,
      BitVec.add_comm y x, Nat.add_comm y.toNat, Int.add_comm y.toInt, Nat.add_comm (y.setWidth 4).toNat]
    simp [Instr_ADD, Add_eq n (by omega), RFLAGS_Type.set_OF, RFLAGS_Type.set_SF, RFLAGS_Type.set_ZF,
      RFLAGS_Type.set_AF, RFLAGS_Type.set_PF, RFLAGS_Type.set_CF]
    simp [aluFlags, setStatus, setFlag, pick]
  interp _ _ _ _ _ _ := rfl
  encoder := AluInstr.add
  encoder32 := AluInstr32.add
  f_rr8_00 := rfl
  f_rr8_02 := rfl
  f_rrv_01 := rfl
  f_rrv_03 := rfl
  f_mr8 := rfl
  f_mrv := rfl
  f_rm8 := rfl
  f_rmv := rfl
  f_ri8 := rfl
  f_mi8 := rfl
  f_rivb := rfl
  f_mivb := rfl
  f_rivz := rfl
  f_mivz := rfl
  f_al := rfl
  f_ax := rfl

/-- `sub`: Kraken subtracts the source from the destination. -/
def Alu.sub : Alu where
  op := .sub
  base := 0x28
  digit := 5
  enc := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  kop := .sub
  instr := Instr_SUB
  dstFirst := false
  afU := false
  res _ x y := x - y
  cf _ x y := (x - y).unsigned != x.unsigned - y.unsigned
  af _ x y _ := ((x - y).take 4).unsigned != (x.take 4).unsigned - (y.take 4).unsigned
  of _ x y := (x - y).signed != x.signed - y.signed
  run n hn x y σ := by
    simp [Instr_SUB, Subtract_eq n (by omega), RFLAGS_Type.set_OF, RFLAGS_Type.set_SF, RFLAGS_Type.set_ZF,
      RFLAGS_Type.set_AF, RFLAGS_Type.set_PF, RFLAGS_Type.set_CF]
    simp [aluFlags, setStatus, setFlag, pick]
  interp _ _ _ _ _ _ := rfl
  encoder := AluInstr.sub
  encoder32 := AluInstr32.sub
  f_rr8_00 := rfl
  f_rr8_02 := rfl
  f_rrv_01 := rfl
  f_rrv_03 := rfl
  f_mr8 := rfl
  f_mrv := rfl
  f_rm8 := rfl
  f_rmv := rfl
  f_ri8 := rfl
  f_mi8 := rfl
  f_rivb := rfl
  f_mivb := rfl
  f_rivz := rfl
  f_mivz := rfl
  f_al := rfl
  f_ax := rfl

/-- The carry flag as the spec reads it (`RFLAGS.CF`), the carry-in of `adc` and `sbb`. -/
theorem RFLAGS_CF_mk (r : BitVec 64) : RFLAGS_Type.CF ⟨64, r⟩ = ⟨1, BitVec.ofBool (r.getLsbD 0)⟩ := by
  simp [RFLAGS_Type.CF, Sliceable.slice_mk]; simpa using BitVec.setWidth_one_ushiftRight r 0

/-- The `interp` field of an operation with a carry-in (`adc`, `sbb`), whose Kraken semantics reads
`s.status.cf` after both operands: unfolding the operation and `readPair` first, rather than
checking the field by `rfl`, keeps the definitional unfolding small. -/
macro "carry_interp" : term =>
  `(by simp only [Operation.interp, readPair, Bool.false_eq_true, ite_false]; rfl)

/-- `adc`: Kraken adds the source and the carry flag to the destination. -/
def Alu.adc : Alu where
  op := .adc
  base := 0x10
  digit := 2
  enc := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  kop := .adc
  instr := Instr_ADC
  dstFirst := false
  afU := false
  res c x y := y + x + BitVec.ofNat _ c.toNat
  cf c x y := (y + x + BitVec.ofNat _ c.toNat).unsigned != y.unsigned + x.unsigned + (c.toNat : Int)
  af c x y _ := ((y + x + BitVec.ofNat _ c.toNat).take 4).unsigned !=
    (y.take 4).unsigned + (x.take 4).unsigned + (c.toNat : Int)
  of c x y := (y + x + BitVec.ofNat _ c.toNat).signed != y.signed + x.signed + (c.toNat : Int)
  run n hn x y σ := by
    simp only [BitVec.unsigned, BitVec.signed, BitVec.take, extractLsb'_zero, ← Int.natCast_add, bne_natCast,
      BitVec.add_comm y x, Nat.add_comm y.toNat, Int.add_comm y.toInt, Nat.add_comm (y.setWidth 4).toNat]
    simp only [Instr_ADC, run_bind, run_RFLAGS, Outcome.bind, RFLAGS_CF_mk, Add_eq_c n (by omega)]
    simp [RFLAGS_Type.set_OF, RFLAGS_Type.set_SF, RFLAGS_Type.set_ZF, RFLAGS_Type.set_AF, RFLAGS_Type.set_PF,
      RFLAGS_Type.set_CF]
    simp [aluFlags, setStatus, setFlag, pick]
  interp _ _ _ _ _ _ := carry_interp
  encoder := AluInstr.adc
  encoder32 := AluInstr32.adc
  f_rr8_00 := rfl
  f_rr8_02 := rfl
  f_rrv_01 := rfl
  f_rrv_03 := rfl
  f_mr8 := rfl
  f_mrv := rfl
  f_rm8 := rfl
  f_rmv := rfl
  f_ri8 := rfl
  f_mi8 := rfl
  f_rivb := rfl
  f_mivb := rfl
  f_rivz := rfl
  f_mivz := rfl
  f_al := rfl
  f_ax := rfl

/-- `sbb`: Kraken subtracts the source and the carry flag from the destination. -/
def Alu.sbb : Alu where
  op := .sbb
  base := 0x18
  digit := 3
  enc := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  kop := .sbb
  instr := Instr_SBB
  dstFirst := false
  afU := false
  res c x y := x - y - BitVec.ofNat _ c.toNat
  cf c x y := (x - y - BitVec.ofNat _ c.toNat).unsigned != x.unsigned - y.unsigned - (c.toNat : Int)
  af c x y _ := ((x - y - BitVec.ofNat _ c.toNat).take 4).unsigned !=
    (x.take 4).unsigned - (y.take 4).unsigned - (c.toNat : Int)
  of c x y := (x - y - BitVec.ofNat _ c.toNat).signed != x.signed - y.signed - (c.toNat : Int)
  run n hn x y σ := by
    simp only [Instr_SBB, run_bind, run_RFLAGS, Outcome.bind, RFLAGS_CF_mk, Subtract_eq_c n (by omega)]
    simp [RFLAGS_Type.set_OF, RFLAGS_Type.set_SF, RFLAGS_Type.set_ZF, RFLAGS_Type.set_AF, RFLAGS_Type.set_PF,
      RFLAGS_Type.set_CF]
    simp [aluFlags, setStatus, setFlag, pick]
  interp _ _ _ _ _ _ := carry_interp
  encoder := AluInstr.sbb
  encoder32 := AluInstr32.sbb
  f_rr8_00 := rfl
  f_rr8_02 := rfl
  f_rrv_01 := rfl
  f_rrv_03 := rfl
  f_mr8 := rfl
  f_mrv := rfl
  f_rm8 := rfl
  f_rmv := rfl
  f_ri8 := rfl
  f_mi8 := rfl
  f_rivb := rfl
  f_mivb := rfl
  f_rivz := rfl
  f_mivz := rfl
  f_al := rfl
  f_ax := rfl

/-- `and`: Kraken ands the source into the destination; CF and OF are cleared and AF is undefined in both models. -/
def Alu.and : Alu where
  op := .and
  base := 0x20
  digit := 4
  enc := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  kop := .and
  instr := Instr_AND
  dstFirst := true
  afU := true
  res _ x y := x &&& y
  cf _ _ _ := false
  af _ _ _ a := a
  of _ _ _ := false
  run n hn x y σ := by
    have hw : ((n : Int) - 1) = ((n - 1 : Nat) : Int) := by omega
    simp [-Isa.setSlice_mk, Instr_AND, Logic.and, Bits.and, Bits.same, checked, Isa.unspec, Isa.bv, pick,
      RFLAGS_Type.set_OF, RFLAGS_Type.set_SF, RFLAGS_Type.set_ZF, RFLAGS_Type.set_AF, RFLAGS_Type.set_PF,
      RFLAGS_Type.set_CF, hw]
    simp only [show ((11 : Int)) = ((11 : Nat) : Int) from rfl, show ((7 : Int)) = ((7 : Nat) : Int) from rfl,
      show ((6 : Int)) = ((6 : Nat) : Int) from rfl, show ((4 : Int)) = ((4 : Nat) : Int) from rfl,
      show ((2 : Int)) = ((2 : Nat) : Int) from rfl, show ((0 : Int)) = ((0 : Nat) : Int) from rfl,
      setSlice_bit, run_RFLAGS_write, Outcome.bind]
    simp [aluFlags, setStatus, BitVec.setWidth_and, BitVec.msb_and]
  interp _ _ _ _ _ _ := rfl
  encoder := AluInstr.and
  encoder32 := AluInstr32.and
  f_rr8_00 := rfl
  f_rr8_02 := rfl
  f_rrv_01 := rfl
  f_rrv_03 := rfl
  f_mr8 := rfl
  f_mrv := rfl
  f_rm8 := rfl
  f_rmv := rfl
  f_ri8 := rfl
  f_mi8 := rfl
  f_rivb := rfl
  f_mivb := rfl
  f_rivz := rfl
  f_mivz := rfl
  f_al := rfl
  f_ax := rfl

/-- `or`: Kraken ors the source into the destination; CF and OF are cleared and AF is undefined in both models. -/
def Alu.or : Alu where
  op := .or
  base := 0x08
  digit := 1
  enc := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  kop := .or
  instr := Instr_OR
  dstFirst := true
  afU := true
  res _ x y := x ||| y
  cf _ _ _ := false
  af _ _ _ a := a
  of _ _ _ := false
  run n hn x y σ := by
    have hw : ((n : Int) - 1) = ((n - 1 : Nat) : Int) := by omega
    simp [-Isa.setSlice_mk, Instr_OR, Logic.or, Bits.or, Bits.same, checked, Isa.unspec, Isa.bv, pick,
      RFLAGS_Type.set_OF, RFLAGS_Type.set_SF, RFLAGS_Type.set_ZF, RFLAGS_Type.set_AF, RFLAGS_Type.set_PF,
      RFLAGS_Type.set_CF, hw]
    simp only [show ((11 : Int)) = ((11 : Nat) : Int) from rfl, show ((7 : Int)) = ((7 : Nat) : Int) from rfl,
      show ((6 : Int)) = ((6 : Nat) : Int) from rfl, show ((4 : Int)) = ((4 : Nat) : Int) from rfl,
      show ((2 : Int)) = ((2 : Nat) : Int) from rfl, show ((0 : Int)) = ((0 : Nat) : Int) from rfl,
      setSlice_bit, run_RFLAGS_write, Outcome.bind]
    simp [aluFlags, setStatus, BitVec.setWidth_or, BitVec.msb_or]
  interp _ _ _ _ _ _ := rfl
  encoder := AluInstr.or
  encoder32 := AluInstr32.or
  f_rr8_00 := rfl
  f_rr8_02 := rfl
  f_rrv_01 := rfl
  f_rrv_03 := rfl
  f_mr8 := rfl
  f_mrv := rfl
  f_rm8 := rfl
  f_rmv := rfl
  f_ri8 := rfl
  f_mi8 := rfl
  f_rivb := rfl
  f_mivb := rfl
  f_rivz := rfl
  f_mivz := rfl
  f_al := rfl
  f_ax := rfl

/-- `xor`: Kraken xors the source into the destination; CF and OF are cleared and AF is undefined in both models. -/
def Alu.xor : Alu where
  op := .xor
  base := 0x30
  digit := 6
  enc := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  kop := .xor
  instr := Instr_XOR
  dstFirst := true
  afU := true
  res _ x y := x ^^^ y
  cf _ _ _ := false
  af _ _ _ a := a
  of _ _ _ := false
  run n hn x y σ := by
    have hw : ((n : Int) - 1) = ((n - 1 : Nat) : Int) := by omega
    simp [-Isa.setSlice_mk, Instr_XOR, Logic.xor, Bits.xor, Bits.same, checked, Isa.unspec, Isa.bv, pick,
      RFLAGS_Type.set_OF, RFLAGS_Type.set_SF, RFLAGS_Type.set_ZF, RFLAGS_Type.set_AF, RFLAGS_Type.set_PF,
      RFLAGS_Type.set_CF, hw]
    simp only [show ((11 : Int)) = ((11 : Nat) : Int) from rfl, show ((7 : Int)) = ((7 : Nat) : Int) from rfl,
      show ((6 : Int)) = ((6 : Nat) : Int) from rfl, show ((4 : Int)) = ((4 : Nat) : Int) from rfl,
      show ((2 : Int)) = ((2 : Nat) : Int) from rfl, show ((0 : Int)) = ((0 : Nat) : Int) from rfl,
      setSlice_bit, run_RFLAGS_write, Outcome.bind]
    simp [aluFlags, setStatus, BitVec.setWidth_xor, BitVec.msb_xor]
  interp _ _ _ _ _ _ := rfl
  encoder := AluInstr.xor
  encoder32 := AluInstr32.xor
  f_rr8_00 := rfl
  f_rr8_02 := rfl
  f_rrv_01 := rfl
  f_rrv_03 := rfl
  f_mr8 := rfl
  f_mrv := rfl
  f_rm8 := rfl
  f_rmv := rfl
  f_ri8 := rfl
  f_mi8 := rfl
  f_rivb := rfl
  f_mivb := rfl
  f_rivz := rfl
  f_mivz := rfl
  f_al := rfl
  f_ax := rfl

end KrakenSDM.Spec
