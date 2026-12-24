module

public import KrakenSDM.Proofs.Pop
import all Kraken.Mem

open Kraken.X64

/-!
# `movs` and `stos`

Soundness and completeness of Kraken's string moves and stores, at every width. One iteration
(`StrIter`), at a 64-bit address size or a 32-bit one (`67`, `a32`): the spec reads at `RSI` through
the null `DS` (`movs`) and writes at `RDI` through `Null_Segment(ES)` (`ZeroData`, since `Inv` says
nothing of `ES`), then steps the pointers by the operand size, down when `DF` is set, as Kraken does.
At a 32-bit address size both sides use the low 32 bits of the pointers, zero-extended (`sptr`), and
write them back wrapping at 32 bits, zero-extended (`sstep`).
-/

@[expose] public section

namespace KrakenSDM.Spec

/-- The address size of every string instruction in scope. -/
abbrev as64 : AddressSize := ⟨.W64⟩

/-- The address size of a string instruction: 32 bits with a `67` (`a32`), else 64. -/
def aW (a32 : Bool) : Width := if a32 then .W32 else .W64

/-- Kraken's address size for `aW a32`. -/
abbrev asz (a32 : Bool) : AddressSize := ⟨aW a32⟩

theorem aW_wide (a32 : Bool) : Wide (aW a32) := by cases a32 <;> trivial

/-- A pointer register's value `x` as an address at address size `aW a32`: its low bits, zero-extended. -/
def sptr (a32 : Bool) (x : BitVec 64) : BitVec 64 := (x.setWidth (aW a32).bits).setWidth 64

/-- A pointer register's value `x` moved by `δ` at address size `aW a32`: wrapping at that size, and
zero-extended at 32 bits (`wr`). -/
def sstep (a32 : Bool) (x : BitVec 64) (δ : Int) : BitVec 64 :=
  wr (aW a32) x (x.setWidth (aW a32).bits + BitVec.ofInt (aW a32).bits δ)

@[simp] theorem sptr_false (x : BitVec 64) : sptr false x = x := by
  show (x.setWidth 64).setWidth 64 = x; simp

@[simp] theorem sstep_false (x : BitVec 64) (δ : Int) : sstep false x δ = x + BitVec.ofInt 64 δ := by
  show x.setWidth 64 + BitVec.ofInt 64 δ = _; simp

theorem address_size_asz (a32 : Bool) : @address_size (asz a32) = aW a32 := rfl

/-- One iteration of Kraken's `movs` of width `w`, the pointers moving by `δ` (`Operation.interp`). -/
def movsK (a32 : Bool) (w : Width) (δ : Int) (s : MachineData) (next : MachineData → Effects) : Effects :=
  s.load (@MachineData.stringPtr (asz a32) s .rsi) w (fun v s =>
  s.store (@MachineData.stringPtr (asz a32) s .rdi) v (fun s =>
  next ((@MachineData.stepString (asz a32) (@MachineData.stepString (asz a32) s .rsi δ) .rdi δ))))

/-- One iteration of Kraken's `stos` of width `w`. -/
def stosK (a32 : Bool) (w : Width) (δ : Int) (s : MachineData) (next : MachineData → Effects) : Effects :=
  s.store (@MachineData.stringPtr (asz a32) s .rdi) (s.regs.get (.low .rax w)) (fun s =>
  next (@MachineData.stepString (asz a32) s .rdi δ))

def movsOk (a32 : Bool) (w : Width) (s : MachineData) : Prop :=
  (∃ i, Mem.loadInt s.dmem (sptr a32 (s.regs.get64 .rsi)) w.bytes = some i) ∧
  (∃ j, Mem.loadInt s.dmem (sptr a32 (s.regs.get64 .rdi)) w.bytes = some j)

def movsNext (a32 : Bool) (w : Width) (δ : Int) (s : MachineData) : MachineData :=
  { s with
    dmem := Mem.storeInt s.dmem (sptr a32 (s.regs.get64 .rdi)) w.bytes
      (BitVec.ofInt w.bits ((Mem.loadInt s.dmem (sptr a32 (s.regs.get64 .rsi)) w.bytes).getD 0)).toInt
    regs := (s.regs.set64 .rsi (sstep a32 (s.regs.get64 .rsi) δ)).set64 .rdi (sstep a32 (s.regs.get64 .rdi) δ) }

def stosOk (a32 : Bool) (w : Width) (s : MachineData) : Prop :=
  ∃ j, Mem.loadInt s.dmem (sptr a32 (s.regs.get64 .rdi)) w.bytes = some j

def stosNext (a32 : Bool) (w : Width) (δ : Int) (s : MachineData) : MachineData :=
  { s with
    dmem := Mem.storeInt s.dmem (sptr a32 (s.regs.get64 .rdi)) w.bytes ((s.regs.get64 .rax).setWidth w.bits).toInt
    regs := s.regs.set64 .rdi (sstep a32 (s.regs.get64 .rdi) δ) }

theorem stringPtrA (a32 : Bool) (s : MachineData) (r : Reg64) :
    @MachineData.stringPtr (asz a32) s r = sptr a32 (s.regs.get64 r) := by
  unfold MachineData.stringPtr
  simp only [address_size_asz, Reg64s.get_low, sptr, BitVec.zeroExtend_eq_setWidth]

theorem stepStringA (a32 : Bool) (s : MachineData) (r : Reg64) (n : Int) :
    @MachineData.stepString (asz a32) s r n = { s with regs := s.regs.set64 r (sstep a32 (s.regs.get64 r) n) } := by
  unfold MachineData.stepString
  simp only [address_size_asz, Reg64s.set_low _ _ _ (aW_wide a32), Reg64s.get_low, sstep]

theorem stringPtr64 (s : MachineData) (r : Reg64) : @MachineData.stringPtr as64 s r = s.regs.get64 r := by
  unfold MachineData.stringPtr
  rw [show @address_size as64 = .W64 from rfl]
  simp [Reg64s.get_low]
theorem stepString64 (s : MachineData) (r : Reg64) (n : Int) :
    @MachineData.stepString as64 s r n = { s with regs := s.regs.set64 r (s.regs.get64 r + BitVec.ofInt 64 n) } := by
  unfold MachineData.stepString
  rw [show @address_size as64 = .W64 from rfl]
  simp only [Reg64s.set_low64, Reg64s.get_low, BitVec.setWidth_eq]

theorem movsK_all [Labels] (a32 : Bool) (w : Width) (δ : Int) (s : MachineData) (next : MachineData → Effects)
    (post : MachineState → Prop) :
    (movsK a32 w δ s next).All post ↔ movsOk a32 w s ∧ (next (movsNext a32 w δ s)).All post := by
  simp only [movsK, MachineData.load_eq, MachineData.store_eq, stringPtrA, Kraken.Effects.All_require_read_access, movsOk]
  cases hi : Mem.loadInt s.dmem (sptr a32 (s.regs.get64 .rsi)) w.bytes with
  | none => simp [Kraken.Effects.All]
  | some i =>
    cases hj : Mem.loadInt s.dmem (sptr a32 (s.regs.get64 .rdi)) w.bytes with
    | none => simp [Kraken.Effects.All, Kraken.Effects.All_require_write_access]
    | some j =>
      rw [Kraken.Effects.All_require_write_access]
      simp only [stepStringA, Reg64s.get64_set64, movsNext, hi, Option.getD_some, reduceCtorEq, ite_false,
        Option.some.injEq, exists_eq', and_self, true_and]

theorem stosK_all [Labels] (a32 : Bool) (w : Width) (δ : Int) (s : MachineData) (next : MachineData → Effects)
    (post : MachineState → Prop) :
    (stosK a32 w δ s next).All post ↔ stosOk a32 w s ∧ (next (stosNext a32 w δ s)).All post := by
  simp only [stosK, MachineData.store_eq, stringPtrA, Kraken.Effects.All_require_write_access, stosOk]
  cases hj : Mem.loadInt s.dmem (sptr a32 (s.regs.get64 .rdi)) w.bytes with
  | none => simp [Kraken.Effects.All]
  | some j =>
    simp only [stepStringA, stosNext, Reg64s.get_low, Option.some.injEq, exists_eq', true_and]

/-- The pointer step of a string instruction of width `w` under direction flag `df`. -/
def strDelta (w : Width) (df : Bool) : Int := if df then -(w.bytes : Int) else w.bytes

/-- The spec state after one `movs` iteration of width `w` from `τ`: the element at `RSI` stored at
`RDI`, and both pointers stepped. -/
def movsS (a32 : Bool) (w : Width) (τ : St) : St :=
  let δ := strDelta w (τ.rflags.getLsbD 10)
  let i := (Mem.loadInt τ.mem (sptr a32 (τ.gpr Reg64.rsi.fin)) w.bytes).getD 0
  { τ with
    mem := τ.mem.storeBytes (sptr a32 (τ.gpr Reg64.rdi.fin)) (wbytes w.bytes (BitVec.ofInt w.bits i))
    gpr := update (update τ.gpr Reg64.rsi.fin (sstep a32 (τ.gpr Reg64.rsi.fin) δ)) Reg64.rdi.fin
      (sstep a32 (τ.gpr Reg64.rdi.fin) δ) }

theorem Write_RSI_run (σ : St) (v : BitVec 64) :
    (Write_RSI ⟨64, v⟩).run σ = .ok ((), { σ with gpr := update σ.gpr Reg64.rsi.fin v }) := by
  simp [Write_RSI, RSI_write, RSI, gprRead, gprWrite, Merge_GPR]; rfl

theorem Write_RDI_run (σ : St) (v : BitVec 64) :
    (Write_RDI ⟨64, v⟩).run σ = .ok ((), { σ with gpr := update σ.gpr Reg64.rdi.fin v }) := by
  simp [Write_RDI, RDI_write, RDI, gprRead, gprWrite, Merge_GPR]; rfl

theorem Write_RCX_run (σ : St) (v : BitVec 64) :
    (Write_RCX ⟨64, v⟩).run σ = .ok ((), { σ with gpr := update σ.gpr Reg64.rcx.fin v }) := by
  simp [Write_RCX, RCX_write, RCX, gprRead, gprWrite, Merge_GPR]; rfl

@[simp] theorem zext64 (x : BitVec 64) : Isa.Zero_Extend (⟨64, x⟩ : Bits) 64 = ⟨64, x⟩ := by
  simp [Isa.Zero_Extend]

/-- The spec's string address from a pointer register's value `x`, at address size `aW a32`. -/
theorem zext_sptr (a32 : Bool) (x : BitVec 64) :
    Isa.Zero_Extend (Sliceable.slice (⟨64, x⟩ : Bits) (0 : Int) ((aW a32).bits : Int)) 64 = ⟨64, sptr a32 x⟩ := by
  rw [slice_low]; rfl

theorem slice_add_int (a32 : Bool) (x : BitVec 64) (d : Int) :
    Sliceable.slice (⟨64, x⟩ : Bits) (0 : Int) ((aW a32).bits : Int) + d =
      ⟨(aW a32).bits, x.setWidth (aW a32).bits + BitVec.ofInt (aW a32).bits d⟩ := by
  rw [slice_low]; rfl

theorem Write_RSI_runA (a32 : Bool) (σ : St) (v : BitVec (aW a32).bits) :
    (Write_RSI ⟨(aW a32).bits, v⟩).run σ = .ok ((), { σ with gpr := update σ.gpr Reg64.rsi.fin (wr (aW a32) (σ.gpr Reg64.rsi.fin) v) }) := by
  cases a32
  · exact Write_RSI_run σ v
  · simp [Write_RSI, RSI_write, RSI, gprRead, gprWrite, Merge_GPR, wr, aW]; rfl

theorem Write_RDI_runA (a32 : Bool) (σ : St) (v : BitVec (aW a32).bits) :
    (Write_RDI ⟨(aW a32).bits, v⟩).run σ = .ok ((), { σ with gpr := update σ.gpr Reg64.rdi.fin (wr (aW a32) (σ.gpr Reg64.rdi.fin) v) }) := by
  cases a32
  · exact Write_RDI_run σ v
  · simp [Write_RDI, RDI_write, RDI, gprRead, gprWrite, Merge_GPR, wr, aW]; rfl

/-- The spec's direction test. -/
theorem df_zero (r : BitVec 64) : IsaEq.eq (RFLAGS_Type.DF ⟨64, r⟩) (Isa.bv 1 0) = !r.getLsbD 10 := by
  simp only [IsaEq.eq_bits, RFLAGS_Type.DF]
  rw [show ((10 : Int)) = ((10 : Nat) : Int) from rfl, Bool.eq_iff_iff, decide_eq_true_iff, bit_eq_zero r 10]
  simp

@[simp] theorem bits_add_int (x : BitVec 64) (d : Int) : (⟨64, x⟩ : Bits) + d = ⟨64, x + BitVec.ofInt 64 d⟩ := rfl

theorem div_bytes (w : Width) (τ : St) :
    ((liftM (Isa.div (w.bits : Int) 8) : M Int).run τ) = .ok ((w.bytes : Int), τ) := by
  cases w <;> rfl

theorem movs_iter_det (a32 : Bool) (w : Width) (s : MachineData) (pc : Int64) (τ : St) (h : Inv τ)
    (hr : Rel ⟨s, pc⟩ τ)
    (ctx : Instruction_Context) (hseg : ctx.seg_prefix_present = false) (hm : ctx.is_mode64 = true)
    (i j : Int) (hi : Mem.loadInt s.dmem (sptr a32 (s.regs.get64 .rsi)) w.bytes = some i)
    (hj : Mem.loadInt s.dmem (sptr a32 (s.regs.get64 .rdi)) w.bytes = some j) :
    ((Instr_MOV_STRING ((aW a32).bits : Int) (w.bits : Int) ctx).run τ).Det ((), movsS a32 w τ) := by
  have hsi : τ.gpr Reg64.rsi.fin = s.regs.get64 .rsi := hr.gpr .rsi
  have hdi : τ.gpr Reg64.rdi.fin = s.regs.get64 .rdi := hr.gpr .rdi
  simp only [Instr_MOV_STRING, run_bind, In64 τ h.longMode.2 h.cs64, Outcome.bind, ite_true, DS, ES, RSI, RDI,
    gprRead, run_get, run_pure, zext_sptr]
  have hrd := Logical_Mem_Read_det_w w ⟨s, pc⟩ τ h hr _ (nullData_eff ctx hseg hm τ.ds h.dataSegs.1) _
    .Memory_Read rfl i (by rw [← hsi] at hi; exact hi)
  rw [show τ.gpr 6 = τ.gpr Reg64.rsi.fin from rfl]
  refine hrd.bind_det ?_
  have hwr := Logical_Mem_Write_det_w_zero w τ h s.dmem hr.mem hr.memLow _ (zeroData_null τ.es) _ j
    (by rw [← hdi] at hj; exact hj) (BitVec.ofInt w.bits i)
  rw [show τ.gpr 7 = τ.gpr Reg64.rdi.fin from rfl]
  refine hwr.bind_det ?_
  have hδ : (if (!τ.rflags.getLsbD 10) = true then (w.bytes : Int) else -(w.bytes : Int)) =
      strDelta w (τ.rflags.getLsbD 10) := by cases τ.rflags.getLsbD 10 <;> rfl
  simp only [div_bytes, Outcome.bind_ok, run_RFLAGS, df_zero, hδ, slice_add_int, Write_RSI_runA, Write_RDI_runA]
  have hl : (Mem.loadInt τ.mem (sptr a32 (τ.gpr Reg64.rsi.fin)) w.bytes).getD 0 = i := by rw [hr.mem, hsi, hi]; rfl
  exact Outcome.det_of_eq (by simp only [movsS, hl, sstep]; rfl)


/-- The spec state after one `stos` iteration of width `w` from `τ`. -/
def stosS (a32 : Bool) (w : Width) (τ : St) : St :=
  let δ := strDelta w (τ.rflags.getLsbD 10)
  { τ with
    mem := τ.mem.storeBytes (sptr a32 (τ.gpr Reg64.rdi.fin)) (wbytes w.bytes ((τ.gpr Reg64.rax.fin).setWidth w.bits))
    gpr := update τ.gpr Reg64.rdi.fin (sstep a32 (τ.gpr Reg64.rdi.fin) δ) }

theorem slice_rax (w : Width) (x : BitVec 64) :
    Sliceable.slice (⟨64, x⟩ : Bits) (0 : Int) (w.bits : Int) = ⟨w.bits, x.setWidth w.bits⟩ := by
  cases w <;> simp [Sliceable.slice_mk, Width.bits]

theorem stos_iter_det (a32 : Bool) (w : Width) (s : MachineData) (pc : Int64) (τ : St) (h : Inv τ)
    (hr : Rel ⟨s, pc⟩ τ)
    (ctx : Instruction_Context) (j : Int) (hj : Mem.loadInt s.dmem (sptr a32 (s.regs.get64 .rdi)) w.bytes = some j) :
    ((Instr_STORE_STRING ((aW a32).bits : Int) (w.bits : Int) ctx).run τ).Det ((), stosS a32 w τ) := by
  have hdi : τ.gpr Reg64.rdi.fin = s.regs.get64 .rdi := hr.gpr .rdi
  simp only [Instr_STORE_STRING, run_bind, In64 τ h.longMode.2 h.cs64, Outcome.bind, ite_true, ES, RAX, RDI,
    gprRead, run_get, run_pure, zext_sptr, slice_rax w]
  have hwr := Logical_Mem_Write_det_w_zero w τ h s.dmem hr.mem hr.memLow _ (zeroData_null τ.es) _ j
    (by rw [← hdi] at hj; exact hj) ((τ.gpr Reg64.rax.fin).setWidth w.bits)
  rw [show τ.gpr 7 = τ.gpr Reg64.rdi.fin from rfl, show τ.gpr 0 = τ.gpr Reg64.rax.fin from rfl]
  refine hwr.bind_det ?_
  have hδ : (if (!τ.rflags.getLsbD 10) = true then (w.bytes : Int) else -(w.bytes : Int)) =
      strDelta w (τ.rflags.getLsbD 10) := by cases τ.rflags.getLsbD 10 <;> rfl
  simp only [div_bytes, Outcome.bind_ok, run_RFLAGS, df_zero, hδ, slice_add_int, Write_RDI_runA]
  exact Outcome.det_of_eq rfl

theorem movs_iter_fault (a32 : Bool) (w : Width) (s : MachineData) (pc : Int64) (τ : St) (h : Inv τ) (hr : Rel ⟨s, pc⟩ τ)
    (ctx : Instruction_Context) (hseg : ctx.seg_prefix_present = false) (hm : ctx.is_mode64 = true)
    (hk : ¬ movsOk a32 w s) (P : Unit × St → Prop) : ¬ ((Instr_MOV_STRING ((aW a32).bits : Int) (w.bits : Int) ctx).run τ).All P := by
  have hsi : τ.gpr Reg64.rsi.fin = s.regs.get64 .rsi := hr.gpr .rsi
  have hdi : τ.gpr Reg64.rdi.fin = s.regs.get64 .rdi := hr.gpr .rdi
  simp only [Instr_MOV_STRING, run_bind, In64 τ h.longMode.2 h.cs64, Outcome.bind, ite_true, DS, ES, RSI, RDI,
    gprRead, run_get, run_pure, zext_sptr]
  rw [show τ.gpr 6 = τ.gpr Reg64.rsi.fin from rfl, show τ.gpr 7 = τ.gpr Reg64.rdi.fin from rfl, hsi, hdi,
    Outcome.All_bind]
  have hseg' := nullData_eff ctx hseg hm τ.ds h.dataSegs.1
  cases hi : Mem.loadInt s.dmem (sptr a32 (s.regs.get64 .rsi)) w.bytes with
  | none => exact Logical_Mem_Read_fault_w w ⟨s, pc⟩ τ h hr _ hseg' _ .Memory_Read hi _
  | some i =>
    rw [(Logical_Mem_Read_det_w w ⟨s, pc⟩ τ h hr _ hseg' _ .Memory_Read rfl i hi).all, Outcome.All_bind]
    cases hj : Mem.loadInt s.dmem (sptr a32 (s.regs.get64 .rdi)) w.bytes with
    | none => exact Logical_Mem_Write_fault_w_zero w τ h s.dmem hr.mem _ (zeroData_null τ.es) _ hj _ _
    | some j => exact absurd ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ hk

theorem stos_iter_fault (a32 : Bool) (w : Width) (s : MachineData) (pc : Int64) (τ : St) (h : Inv τ) (hr : Rel ⟨s, pc⟩ τ)
    (ctx : Instruction_Context) (hk : ¬ stosOk a32 w s) (P : Unit × St → Prop) :
    ¬ ((Instr_STORE_STRING ((aW a32).bits : Int) (w.bits : Int) ctx).run τ).All P := by
  have hdi : τ.gpr Reg64.rdi.fin = s.regs.get64 .rdi := hr.gpr .rdi
  simp only [Instr_STORE_STRING, run_bind, In64 τ h.longMode.2 h.cs64, Outcome.bind, ite_true, ES, RAX, RDI,
    gprRead, run_get, run_pure, zext_sptr, slice_rax w]
  rw [show τ.gpr 7 = τ.gpr Reg64.rdi.fin from rfl, hdi, Outcome.All_bind]
  cases hj : Mem.loadInt s.dmem (sptr a32 (s.regs.get64 .rdi)) w.bytes with
  | none => exact Logical_Mem_Write_fault_w_zero w τ h s.dmem hr.mem _ (zeroData_null τ.es) _ hj _ _
  | some j => exact absurd ⟨j, hj⟩ hk

theorem movs_iter_noret (a32 : Bool) (w : Width) (s : MachineData) (pc : Int64) (τ : St) (h : Inv τ) (hr : Rel ⟨s, pc⟩ τ)
    (ctx : Instruction_Context) (hseg : ctx.seg_prefix_present = false) (hm : ctx.is_mode64 = true)
    (hk : ¬ movsOk a32 w s) : ((Instr_MOV_STRING ((aW a32).bits : Int) (w.bits : Int) ctx).run τ).Ok (fun _ => False) := by
  have hsi : τ.gpr Reg64.rsi.fin = s.regs.get64 .rsi := hr.gpr .rsi
  have hdi : τ.gpr Reg64.rdi.fin = s.regs.get64 .rdi := hr.gpr .rdi
  simp only [Instr_MOV_STRING, run_bind, In64 τ h.longMode.2 h.cs64, Outcome.bind, ite_true, DS, ES, RSI, RDI,
    gprRead, run_get, run_pure, zext_sptr]
  rw [show τ.gpr 6 = τ.gpr Reg64.rsi.fin from rfl, show τ.gpr 7 = τ.gpr Reg64.rdi.fin from rfl, hsi, hdi]
  have hseg' := nullData_eff ctx hseg hm τ.ds h.dataSegs.1
  cases hi : Mem.loadInt s.dmem (sptr a32 (s.regs.get64 .rsi)) w.bytes with
  | none => exact (Logical_Mem_Read_noret_w w ⟨s, pc⟩ τ h hr _ hseg' _ .Memory_Read hi).bind fun _ h => h.elim
  | some i =>
    refine (Outcome.All.ok (Logical_Mem_Read_det_w w ⟨s, pc⟩ τ h hr _ hseg' _ .Memory_Read rfl i hi)).bind
      fun r hr' => ?_
    rw [hr']
    cases hj : Mem.loadInt s.dmem (sptr a32 (s.regs.get64 .rdi)) w.bytes with
    | none =>
      exact (Logical_Mem_Write_noret_w w τ h s.dmem hr.mem _ (zeroData_null τ.es) _ hj _).bind fun _ h => h.elim
    | some j => exact absurd ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ hk

theorem stos_iter_noret (a32 : Bool) (w : Width) (s : MachineData) (pc : Int64) (τ : St) (h : Inv τ) (hr : Rel ⟨s, pc⟩ τ)
    (ctx : Instruction_Context) (hk : ¬ stosOk a32 w s) :
    ((Instr_STORE_STRING ((aW a32).bits : Int) (w.bits : Int) ctx).run τ).Ok (fun _ => False) := by
  have hdi : τ.gpr Reg64.rdi.fin = s.regs.get64 .rdi := hr.gpr .rdi
  simp only [Instr_STORE_STRING, run_bind, In64 τ h.longMode.2 h.cs64, Outcome.bind, ite_true, ES, RAX, RDI,
    gprRead, run_get, run_pure, zext_sptr, slice_rax w]
  rw [show τ.gpr 7 = τ.gpr Reg64.rdi.fin from rfl, hdi]
  cases hj : Mem.loadInt s.dmem (sptr a32 (s.regs.get64 .rdi)) w.bytes with
  | none => exact (Logical_Mem_Write_noret_w w τ h s.dmem hr.mem _ (zeroData_null τ.es) _ hj _).bind fun _ h => h.elim
  | some j => exact absurd ⟨j, hj⟩ hk

theorem movs_rel (a32 : Bool) (w : Width) (s : MachineData) (pc : Int64) (τ : St) (h : Inv τ) (hr : Rel ⟨s, pc⟩ τ)
    (hk : movsOk a32 w s) :
    Inv (movsS a32 w τ) ∧ Rel ⟨movsNext a32 w (strDelta w s.df) s, pc⟩ (movsS a32 w τ) := by
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hk
  refine ⟨h.congr rfl rfl, ?_⟩
  obtain ⟨hg, hz, hfl, hdf, hpc, hm, hlow⟩ := id hr
  have hsi : τ.gpr Reg64.rsi.fin = s.regs.get64 .rsi := hg .rsi
  have hdi : τ.gpr Reg64.rdi.fin = s.regs.get64 .rdi := hg .rdi
  refine { hr with gpr := fun r => ?_, df := hdf, mem := ?_, memLow := ?_ }
  · simp only [movsS, movsNext, update_fin, Reg64s.get64_set64, hg, hdf]
  · simp only [movsS, movsNext, Mem.storeInt, hm, hsi, hdi, wbytes_eq_w]
  · simp only [movsNext, Mem.storeInt]
    exact low_storeBytes s.dmem hlow _ w.bytes j hj _ (Int.toBytes_length _ _)

theorem stos_rel (a32 : Bool) (w : Width) (s : MachineData) (pc : Int64) (τ : St) (h : Inv τ) (hr : Rel ⟨s, pc⟩ τ)
    (hk : stosOk a32 w s) :
    Inv (stosS a32 w τ) ∧ Rel ⟨stosNext a32 w (strDelta w s.df) s, pc⟩ (stosS a32 w τ) := by
  obtain ⟨j, hj⟩ := hk
  refine ⟨h.congr rfl rfl, ?_⟩
  obtain ⟨hg, hz, hfl, hdf, hpc, hm, hlow⟩ := id hr
  have hdi : τ.gpr Reg64.rdi.fin = s.regs.get64 .rdi := hg .rdi
  refine { hr with gpr := fun r => ?_, df := hdf, mem := ?_, memLow := ?_ }
  · simp only [stosS, stosNext, update_fin, Reg64s.get64_set64, hg, hdf]
  · simp only [stosS, stosNext, Mem.storeInt, hm, hdi, hg, wbytes_eq_w]
  · simp only [stosNext, Mem.storeInt]
    exact low_storeBytes s.dmem hlow _ w.bytes j hj _ (Int.toBytes_length _ _)

/-- `movs` (`stos` if not `movs`), with `rep` if `rep`. -/
def strOp {w : Width} (movs rep : Bool) : Operation w := if movs then .movs rep else .stos rep

@[op_legacy] theorem strOp_vex {w : Width} (movs rep : Bool) : (strOp (w := w) movs rep).vex = false := by
  cases movs <;> rfl

/-- The decoder context of the string forms in scope: no segment prefix, 64-bit mode. -/
def CtxOk (c : Instruction_Context) : Prop := c.seg_prefix_present = false ∧ c.is_mode64 = true

/-- One iteration of a string instruction of width `w` on both sides: Kraken's (`kstep`, given the
pointer step) proves `post` exactly when `ok` holds and `post` holds after `knext`; the spec's
(`core`) ends in `snext` when `ok` holds and otherwise faults, with no normal return; and the two results are related.
`snext` changes only memory and the general-purpose registers other than `RCX`, and `knext` leaves
`rcx` alone. -/
structure StrIter (w : Width) where
  kstep : Int → MachineData → (MachineData → Effects) → Effects
  core : Instruction_Context → M Unit
  ok : MachineData → Prop
  knext : Int → MachineData → MachineData
  snext : St → St
  k_all : ∀ [Labels] δ s next (post : MachineState → Prop),
    (kstep δ s next).All post ↔ ok s ∧ (next (knext δ s)).All post
  det : ∀ s pc τ ctx, Inv τ → Rel ⟨s, pc⟩ τ → CtxOk ctx → ok s → ((core ctx).run τ).Det ((), snext τ)
  fault : ∀ s pc τ ctx, Inv τ → Rel ⟨s, pc⟩ τ → CtxOk ctx → ¬ ok s → ∀ P, ¬ ((core ctx).run τ).All P
  noret : ∀ s pc τ ctx, Inv τ → Rel ⟨s, pc⟩ τ → CtxOk ctx → ¬ ok s → ((core ctx).run τ).Ok (fun _ => False)
  rel : ∀ s pc τ, Inv τ → Rel ⟨s, pc⟩ τ → ok s →
    Inv (snext τ) ∧ Rel ⟨knext (strDelta w s.df) s, pc⟩ (snext τ)
  kdf : ∀ δ s, (knext δ s).df = s.df
  frame : ∀ τ, snext τ = { τ with mem := (snext τ).mem, gpr := (snext τ).gpr }
  rcx : ∀ τ, (snext τ).gpr Reg64.rcx.fin = τ.gpr Reg64.rcx.fin
  krcx : ∀ δ s, (knext δ s).regs.get64 .rcx = s.regs.get64 .rcx

def movsIter (a32 : Bool) (w : Width) : StrIter w where
  kstep := movsK a32 w
  core ctx := Instr_MOV_STRING ((aW a32).bits : Int) (w.bits : Int) ctx
  ok := movsOk a32 w
  knext := movsNext a32 w
  snext := movsS a32 w
  k_all := movsK_all a32 w
  det s pc τ ctx h hr hc hk := movs_iter_det a32 w s pc τ h hr ctx hc.1 hc.2 _ _ hk.1.choose_spec hk.2.choose_spec
  fault s pc τ ctx h hr hc hk := movs_iter_fault a32 w s pc τ h hr ctx hc.1 hc.2 hk
  noret s pc τ ctx h hr hc hk := movs_iter_noret a32 w s pc τ h hr ctx hc.1 hc.2 hk
  rel s pc τ h hr hk := movs_rel a32 w s pc τ h hr hk
  kdf _ _ := rfl
  frame _ := rfl
  rcx _ := by simp only [movsS, update_fin]; rfl
  krcx _ _ := by simp only [movsNext, Reg64s.get64_set64]; rfl

def stosIter (a32 : Bool) (w : Width) : StrIter w where
  kstep := stosK a32 w
  core ctx := Instr_STORE_STRING ((aW a32).bits : Int) (w.bits : Int) ctx
  ok := stosOk a32 w
  knext := stosNext a32 w
  snext := stosS a32 w
  k_all := stosK_all a32 w
  det s pc τ ctx h hr _ hk := stos_iter_det a32 w s pc τ h hr ctx _ hk.choose_spec
  fault s pc τ ctx h hr _ hk := stos_iter_fault a32 w s pc τ h hr ctx hk
  noret s pc τ ctx h hr _ hk := stos_iter_noret a32 w s pc τ h hr ctx hk
  rel s pc τ h hr hk := stos_rel a32 w s pc τ h hr hk
  kdf _ _ := rfl
  frame _ := rfl
  rcx _ := by simp only [stosS, update_fin]; rfl
  krcx _ _ := by simp only [stosNext, Reg64s.get64_set64]; rfl

def strIter (a32 movs : Bool) (w : Width) : StrIter w := if movs then movsIter a32 w else stosIter a32 w

/-- Kraken's string instruction without `rep`: one iteration. -/
theorem interp_str [Labels] (a32 movs : Bool) (w : Width) (s : MachineData) (p : Std.Rco Int64)
    (post : MachineState → Prop) :
    (Kraken.run (.regular (aW a32) w (strOp movs false)) s p).All post ↔
      ((strIter a32 movs w).kstep (strDelta w s.df) s (fun s' => .done ⟨s', p.upper⟩)).All post := by
  cases movs <;> simp only [Kraken.run, Instr.interp, Operation.interp, Kraken.Effects.All, strOp, strIter] <;> rfl

theorem encode_str (movs rep : Bool) (w : Width) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular .W64 w (strOp movs rep)) choice val = some e) :
    e.form = stringForm movs rep w ∧ e.bytes.length = e.ipOffset ∧ e.fields.rexW = (w == .W64) ∧
      e.fields.osz = (w == .W16) ∧ e.fields.rep = (if rep then some .f3 else none) ∧
      e.fields.rex? = some (if w == .W64 then some 0x48 else none) := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  cases movs <;> simp only [strOp, instr_eqns, stringRows, List.mem_singleton, ite_true, Bool.false_eq_true, ite_false] at hr <;>
  subst hr <;> cases rep <;> cases w <;>
  simp [Row.encode, Row.withRep, row, formRow, stringForm, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor,
      form_encoding, escOf, Fields.finish, Fields.rex?] at hm <;>
  subst hm <;> simp (config := {decide := true})

/-- What the spec's `step` does after a form: commit `RIP := Next_IP` unless the form branched. -/
def strTail : M Unit := do unless (← Branch_Taken) do RIP_write (← Next_IP)

theorem str_step (movs : Bool) (w : Width) (σ : St) (pc : BitVec 64) (e : Enc)
    (hf : e.form = stringForm movs false w) (hW : e.fields.rexW = (w == .W64)) (hO : e.fields.osz = (w == .W16))
    (hR : e.fields.rep = none) :
    Sdm.runAt e pc σ = (((strIter false movs w).core (e.context σ.ds)).run (popStart σ (pc + BitVec.ofNat 64 e.ipOffset))).bind
      fun r => strTail.run r.2 := by
  have hip : (e.decode pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  have hctx : (e.decode pc σ.ds).context = e.context σ.ds := rfl
  have has : (e.decode pc σ.ds).address_size = 64 := rfl
  have hrb : (e.context σ.ds).rep_prefix = 0 := by simp [Enc.context, Fields.repByte, hR]
  have hl : (e.context σ.ds).lock_prefix_present = false := rfl
  have hr2 : (e.context σ.ds).rex2_prefix_present = false := rfl
  have hos : (e.context σ.ds).osz_prefix_present = (w == .W16) := by simp [Enc.context, hO]
  have hrw : (e.context σ.ds).rex_w.v.toNat = (w == .W64).toNat := by
    rw [show (e.context σ.ds).rex_w = Isa.bv 1 e.fields.rexW.toNat from rfl, hW]
    cases w <;> rfl
  simp only [Sdm.runAt, hf, step, strTail, run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  generalize e.context σ.ds = c at hctx hrb hl hr2 hos hrw
  cases movs <;> cases w <;>
  simp only [stringForm, FormName.run_MOVSB, FormName.run_MOVSW_2, FormName.run_MOVSD_2, FormName.run_MOVSQ,
    FormName.run_STOSB, FormName.run_STOSW_2, FormName.run_STOSD_2, FormName.run_STOSQ, Form.MOVSB, Form.MOVSW_2,
    Form.MOVSD_2, Form.MOVSQ, Form.STOSB, Form.STOSW_2,
    Form.STOSD_2, Form.STOSQ, hip, hctx, has] <;>
  simp (config := {decide := true}) [cond_LockPrefix, cond_REP_Not0, cond_VEX_W_0, cond_VEX_W_1, cond_OSZ_Prefix, hrb, hl, hr2, hos, hrw,
    strIter, movsIter, stosIter] <;>
  rfl


theorem strTail_run (τ : St) (h : τ.branchTaken = false) :
    strTail.run τ = .ok ((), { τ with rip := τ.nextIp }) := by
  simp [strTail, h, run_Next_IP, run_RIP_write]

/-- Kraken's `movs` and `stos` without `rep` match Intel's spec, at every width. -/
theorem str_matches (movs : Bool) (w : Width) : MatchesSDM (.regular .W64 w (strOp movs false)) := by
  refine matches_of_fault _ fun p choice e he s σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨hf, hlen, hW, hO, hR, -⟩ := encode_str movs false w choice _ e he
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  have hrun := str_step movs w σ p.lower.toBitVec e hf hW hO (by simpa using hR)
  rw [hu] at hrun
  let I := strIter false movs w
  let τ := popStart σ p.upper.toBitVec
  have hτ : Inv τ := popStart_inv σ _ hinv
  have hτr : Rel ⟨s, p.lower⟩ τ := popStart_rel _ σ _ hrel
  have hc : CtxOk (e.context σ.ds) := ⟨rfl, rfl⟩
  refine ⟨I.ok s, false, fun _ => { I.snext τ with rip := (I.snext τ).nextIp },
    fun _ => ⟨I.knext (strDelta w s.df) s, p.upper⟩, fun post => ?_, fun hk P => ?_, fun hk => ?_⟩
  · exact (interp_str false movs w s p post).trans (I.k_all _ s _ post)
  · rw [hrun, Outcome.All_bind]; exact I.fault s p.lower τ _ hτ hτr hc hk _
  · have hd := I.det s p.lower τ _ hτ hτr hc hk
    have hbt : (I.snext τ).branchTaken = false := by rw [I.frame τ]; rfl
    have hnip : (I.snext τ).nextIp = p.upper.toBitVec := by rw [I.frame τ]; rfl
    have hfix : (I.snext τ).fixed = σ.fixed := by rw [I.frame τ]; rfl
    refine ⟨fun P => ?_, fun _ => ?_⟩
    · rw [hrun, hd.bind, strTail_run _ hbt]
      exact Outcome.picks_ok false (fun _ => ((), { I.snext τ with rip := (I.snext τ).nextIp })) P
    · obtain ⟨hi, hr⟩ := I.rel s p.lower τ hτ hτr hk
      refine ⟨hi.congr rfl rfl, hfix, { hr with pc := hnip }⟩

theorem str_placeable (movs rep : Bool) (w : Width) : Placeable (.regular .W64 w (strOp movs rep)) := by
  cases movs <;> cases rep <;> exact placeable_of_one_row _ _ fun _ => rfl

/-! ## A 32-bit address size

With a `67` (Kraken's `.regular .W32`), the same forms at address size 32 (`Enc.decodeA`): one
iteration of `strIter true`, through `matches_of_faultA`. -/

theorem encode_str32 (movs rep : Bool) (w : Width) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular .W32 w (strOp movs rep)) choice val = some e) :
    e.form = stringForm movs rep w ∧ e.bytes.length = e.ipOffset ∧ e.fields.rexW = (w == .W64) ∧
      e.fields.osz = (w == .W16) ∧ e.fields.rep = (if rep then some .f3 else none) ∧ e.fields.asz = true := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  cases movs <;> simp only [strOp, instr_eqns, stringRows, List.map_cons, List.map_nil, List.mem_singleton, ite_true,
    Bool.false_eq_true, ite_false] at hr <;>
  subst hr <;> cases rep <;> cases w <;>
  simp [Row.encode, Row.withRep, Row.withAsz, row, formRow, stringForm, FormName.opcodeBytes, FormName.digits,
      FormEncoding.sizeFor, form_encoding, escOf, Fields.finish, Fields.rex?] at hm <;>
  subst hm <;> simp (config := {decide := true})

theorem str_step32 (movs : Bool) (w : Width) (σ : St) (pc : BitVec 64) (e : Enc)
    (hf : e.form = stringForm movs false w) (hW : e.fields.rexW = (w == .W64)) (hO : e.fields.osz = (w == .W16))
    (hR : e.fields.rep = none) (hA : e.fields.asz = true) :
    Sdm.runAtA e pc σ =
      (((strIter true movs w).core (e.contextA σ.ds)).run (popStart σ (pc + BitVec.ofNat 64 e.ipOffset))).bind
        fun r => strTail.run r.2 := by
  have hip : (e.decodeA pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  have hctx : (e.decodeA pc σ.ds).context = e.contextA σ.ds := rfl
  have has : (e.decodeA pc σ.ds).address_size = 32 := by simp [Enc.decodeA, Enc.addressSize, hA]
  have hrb : (e.contextA σ.ds).rep_prefix = 0 := by simp [Enc.contextA, Enc.context, Fields.repByte, hR]
  have hl : (e.contextA σ.ds).lock_prefix_present = false := rfl
  have hr2 : (e.contextA σ.ds).rex2_prefix_present = false := rfl
  have hos : (e.contextA σ.ds).osz_prefix_present = (w == .W16) := by simp [Enc.contextA, Enc.context, hO]
  have hrw : (e.contextA σ.ds).rex_w.v.toNat = (w == .W64).toNat := by
    rw [show (e.contextA σ.ds).rex_w = Isa.bv 1 e.fields.rexW.toNat from rfl, hW]
    cases w <;> rfl
  simp only [Sdm.runAtA, hf, step, strTail, run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  generalize e.contextA σ.ds = c at hctx hrb hl hr2 hos hrw
  cases movs <;> cases w <;>
  simp only [stringForm, FormName.run_MOVSB, FormName.run_MOVSW_2, FormName.run_MOVSD_2, FormName.run_MOVSQ,
    FormName.run_STOSB, FormName.run_STOSW_2, FormName.run_STOSD_2, FormName.run_STOSQ, Form.MOVSB, Form.MOVSW_2,
    Form.MOVSD_2, Form.MOVSQ, Form.STOSB, Form.STOSW_2,
    Form.STOSD_2, Form.STOSQ, hip, hctx, has] <;>
  simp (config := {decide := true}) [cond_LockPrefix, cond_REP_Not0, cond_VEX_W_0, cond_VEX_W_1, cond_OSZ_Prefix, hrb,
    hl, hr2, hos, hrw, strIter, movsIter, stosIter, aW] <;>
  rfl

/-- Kraken's `movs` and `stos` without `rep` match Intel's spec at a 32-bit address size (`67`), at
every width: the pointers are the low 32 bits of `RSI` and `RDI`, zero-extended, and are written back
wrapping at 32 bits and zero-extended. -/
theorem str32_matches (movs : Bool) (w : Width) : MatchesSDM (.regular .W32 w (strOp movs false)) := by
  refine matches_of_faultA _ fun p choice e he s σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨hf, hlen, hW, hO, hR, hA⟩ := encode_str32 movs false w choice _ e he
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  have hrun := str_step32 movs w σ p.lower.toBitVec e hf hW hO (by simpa using hR) hA
  rw [hu] at hrun
  let I := strIter true movs w
  let τ := popStart σ p.upper.toBitVec
  have hτ : Inv τ := popStart_inv σ _ hinv
  have hτr : Rel ⟨s, p.lower⟩ τ := popStart_rel _ σ _ hrel
  have hc : CtxOk (e.contextA σ.ds) := ⟨rfl, rfl⟩
  refine ⟨I.ok s, false, fun _ => { I.snext τ with rip := (I.snext τ).nextIp },
    fun _ => ⟨I.knext (strDelta w s.df) s, p.upper⟩, fun post => ?_, fun hk P => ?_, fun hk => ?_⟩
  · exact (interp_str true movs w s p post).trans (I.k_all _ s _ post)
  · rw [hrun, Outcome.All_bind]; exact I.fault s p.lower τ _ hτ hτr hc hk _
  · have hd := I.det s p.lower τ _ hτ hτr hc hk
    have hbt : (I.snext τ).branchTaken = false := by rw [I.frame τ]; rfl
    have hnip : (I.snext τ).nextIp = p.upper.toBitVec := by rw [I.frame τ]; rfl
    have hfix : (I.snext τ).fixed = σ.fixed := by rw [I.frame τ]; rfl
    refine ⟨fun P => ?_, fun _ => ?_⟩
    · rw [hrun, hd.bind, strTail_run _ hbt]
      exact Outcome.picks_ok false (fun _ => ((), { I.snext τ with rip := (I.snext τ).nextIp })) P
    · obtain ⟨hi, hr⟩ := I.rel s p.lower τ hτ hτr hk
      refine ⟨hi.congr rfl rfl, hfix, { hr with pc := hnip }⟩

theorem str32_placeable (movs rep : Bool) (w : Width) : Placeable (.regular .W32 w (strOp movs rep)) := by
  cases movs <;> cases rep <;> exact placeable_of_one_row _ _ fun _ => rfl

/-! ## `rep`

The spec's `rep` forms are wrapped in `repeatForm` (`Env.lean`): run a pass, and again while it
leaves `Repeat_String_Operation` set. Each pass runs a number of iterations the spec leaves open
(`Get_Repeat_String_Stride`, from 1 to the count). Kraken runs the count's iterations in one step
(`MachineData.repeatString`). `Tracks` relates the spec's behaviours to Kraken's single outcome,
pass by pass, by induction on the count; `repeatLoop_fuel` shows the fuel bound never matters. -/

/-- The count of a `rep` string instruction at address size `aW a32`: the low bits of `RCX`. -/
def cnt (a32 : Bool) (x : BitVec 64) : BitVec (aW a32).bits := x.setWidth (aW a32).bits

/-- One iteration of a `rep` string instruction on Kraken's side: the step, then the count down. -/
def kIter (a32 : Bool) {w : Width} (I : StrIter w) (δ : Int) (s : MachineData) : MachineData :=
  @MachineData.stepString (asz a32) (I.knext δ s) .rcx (-1)

/-- `f` applied `n` times. -/
def iterN {α} (f : α → α) : Nat → α → α
  | 0, a => a
  | n + 1, a => iterN f n (f a)

theorem iterN_add {α} (f : α → α) (m n : Nat) (a : α) : iterN f (m + n) a = iterN f n (iterN f m a) := by
  induction m generalizing a with
  | zero => simp [iterN]
  | succ m ih => rw [show m + 1 + n = (m + n) + 1 by omega]; simp only [iterN]; exact ih _

/-- Every one of the first `n` iterations from `s` succeeds. -/
def RepOk (a32 : Bool) {w : Width} (I : StrIter w) (δ : Int) (n : Nat) (s : MachineData) : Prop :=
  ∀ i < n, I.ok (iterN (kIter a32 I δ) i s)

theorem repOk_succ (a32 : Bool) {w : Width} (I : StrIter w) (δ : Int) (n : Nat) (s : MachineData) :
    RepOk a32 I δ (n + 1) s ↔ I.ok s ∧ RepOk a32 I δ n (kIter a32 I δ s) := by
  constructor
  · intro h; exact ⟨h 0 (by omega), fun i hi => h (i + 1) (by omega)⟩
  · rintro ⟨h0, h⟩ i hi
    cases i with
    | zero => exact h0
    | succ i => exact h i (by omega)

theorem repeatString_all [Labels] (a32 : Bool) {w : Width} (I : StrIter w) (δ : Int) (n : Nat) (s : MachineData)
    (next : MachineData → Effects) (post : MachineState → Prop) :
    (@MachineData.repeatString (asz a32) (I.kstep δ) n s next).All post ↔
      RepOk a32 I δ n s ∧ (next (iterN (kIter a32 I δ) n s)).All post := by
  induction n generalizing s with
  | zero => simp [MachineData.repeatString, RepOk, iterN]
  | succ n ih =>
    simp only [MachineData.repeatString]
    rw [I.k_all, repOk_succ]
    simp only [iterN]
    exact ⟨fun ⟨h0, h⟩ => ⟨⟨h0, ((ih _).mp h).1⟩, ((ih _).mp h).2⟩,
      fun ⟨⟨h0, h1⟩, h2⟩ => ⟨h0, (ih _).mpr ⟨h1, h2⟩⟩⟩

/-- Kraken's `rep` string instruction at address size `aW a32`, with a nonzero count at a 32-bit one
(the zero-count case is GAP-14): the count's iterations. -/
theorem interp_rep [Labels] (a32 movs : Bool) (w : Width) (s : MachineData) (p : Std.Rco Int64)
    (h0 : a32 = true → cnt a32 (s.regs.get64 .rcx) ≠ 0) (post : MachineState → Prop) :
    (Kraken.run (.regular (aW a32) w (strOp movs true)) s p).All post ↔
      RepOk a32 (strIter a32 movs w) (strDelta w s.df) (cnt a32 (s.regs.get64 .rcx)).toNat s ∧
        post ⟨iterN (kIter a32 (strIter a32 movs w) (strDelta w s.df)) (cnt a32 (s.regs.get64 .rcx)).toNat s,
          p.upper⟩ := by
  have := repeatString_all a32 (strIter a32 movs w) (strDelta w s.df) (cnt a32 (s.regs.get64 .rcx)).toNat s
    (fun s' => .done ⟨s', p.upper⟩) post
  have hrcx : s.regs.get (.low .rcx (aW a32)) = cnt a32 (s.regs.get64 .rcx) := by simp [Reg64s.get_low, cnt]
  have hz : ((cnt a32 (s.regs.get64 .rcx)).toNat == 0 && aW a32 == .W32) = false := by
    cases a32
    · simp (config := {decide := true}) [aW]
    · have := h0 rfl
      simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
      exact .inl fun h => this (BitVec.eq_of_toNat_eq (by simpa using h))
  cases movs <;> simp only [Kraken.run, Instr.interp, Operation.interp, Kraken.Effects.All, strOp, strIter, ite_true,
    MachineData.repString, Bool.false_eq_true, ↓reduceIte, address_size_asz, hrcx, hz] at this ⊢ <;>
  exact this


/-- One iteration of a `rep` string form: `core`, then the count down. -/
def iterStep (a32 : Bool) (core : M Unit) : M (ForInStep PUnit) := do
  core
  Write_RCX ((Sliceable.slice (← RCX) (0 : Int) ((aW a32).bits : Int)) - (1 : Int))
  pure (ForInStep.yield PUnit.unit)

/-- One pass of a `rep` string form after its checks, as the generated forms run it (`REP_MOVSB_0`
and the like): `Next_IP`, then up to `stride` iterations of `core` each followed by the count down,
then `Repeat_String_Operation` set while the count is not zero. -/
def repBody (a32 : Bool) (ip : Bits) (os : Int) (core : M Unit) : M Unit := do
  Next_IP_write ip
  let count := Isa.Unsigned (Sliceable.slice (← RCX) (0 : Int) ((aW a32).bits : Int))
  if IsaEq.eq count (0 : Int) then
    Repeat_String_Operation_write false
  else
    let stride ← Get_Repeat_String_Stride os count
    forIn (Isa.intRange (0 : Int) (stride - (1 : Int))) PUnit.unit fun _ _ => iterStep a32 core
  Repeat_String_Operation_write (Logic.not (Isa.Is_Zero (Sliceable.slice (← RCX) (0 : Int) ((aW a32).bits : Int))))

/-- At a 64-bit address size the zero-count errata override does nothing. -/
theorem repeatFormErrata_64 (ptrs : List (Fin 32)) (body : M Unit) :
    repeatFormErrata 64 ptrs body = repeatForm (2 ^ 64) body := rfl

theorem rep_step (movs : Bool) (w : Width) (σ : St) (pc : BitVec 64) (e : Enc)
    (hf : e.form = stringForm movs true w) (hW : e.fields.rexW = (w == .W64)) (hO : e.fields.osz = (w == .W16)) :
    Sdm.runAt e pc σ = ((repeatForm (2 ^ 64) (repBody false ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ (w.bits : Int)
      ((strIter false movs w).core (e.context σ.ds)))).run (resetStep σ)).bind fun r => strTail.run r.2 := by
  have hip : (e.decode pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  have hctx : (e.decode pc σ.ds).context = e.context σ.ds := rfl
  have has : (e.decode pc σ.ds).address_size = 64 := rfl
  have hl : (e.context σ.ds).lock_prefix_present = false := rfl
  have hr2 : (e.context σ.ds).rex2_prefix_present = false := rfl
  have hos : (e.context σ.ds).osz_prefix_present = (w == .W16) := by simp [Enc.context, hO]
  have hrw : (e.context σ.ds).rex_w.v.toNat = (w == .W64).toNat := by
    rw [show (e.context σ.ds).rex_w = Isa.bv 1 e.fields.rexW.toNat from rfl, hW]
    cases w <;> rfl
  simp only [Sdm.runAt, hf, step, strTail, run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  generalize e.context σ.ds = c at hctx hl hr2 hos hrw
  cases movs <;> cases w <;>
  simp only [stringForm, FormName.run_REP_MOVSB_0, FormName.run_REP_MOVSW_2, FormName.run_REP_MOVSD_2,
    FormName.run_REP_MOVSQ_0, FormName.run_REP_STOSB_0, FormName.run_REP_STOSW_2, FormName.run_REP_STOSD_2,
    FormName.run_REP_STOSQ_0, Form.REP_MOVSB_0, Form.REP_MOVSW_2, Form.REP_MOVSD_2, Form.REP_MOVSQ_0,
    Form.REP_STOSB_0, Form.REP_STOSW_2, Form.REP_STOSD_2, Form.REP_STOSQ_0, hip, hctx, has, repeatFormErrata_64] <;>
  simp (config := {decide := true}) [cond_LockPrefix, cond_VEX_W_0, cond_VEX_W_1, cond_OSZ_Prefix, hl, hr2, hos, hrw,
    strIter, movsIter, stosIter, repBody] <;>
  rfl

/-- The behaviours of `x`, for a Kraken run that succeeds exactly when `ok`: with `ok`, every
behaviour satisfies `G`; and whatever every behaviour satisfies, `ok` holds and some behaviour
satisfying `G` has it. -/
def Tracks {α} (x : Outcome α) (ok : Prop) (G : α → Prop) : Prop :=
  (ok → x.All G) ∧ ∀ P, x.All P → ok ∧ ∃ a, G a ∧ P a

theorem Tracks.bind {α β} {x : Outcome α} {f : α → Outcome β} {ok ok' : Prop} {G : α → Prop} {G' : β → Prop}
    (hx : Tracks x ok G) (hf : ∀ a, G a → Tracks (f a) ok' G') : Tracks (x.bind f) (ok ∧ ok') G' := by
  refine ⟨fun ⟨h, h'⟩ => (hx.1 h).bind_of fun a ha => (hf a ha).1 h', fun P hP => ?_⟩
  obtain ⟨h, a, ha, hPa⟩ := hx.2 _ ((Outcome.All_bind _ _ _).mp hP)
  obtain ⟨h', b, hb, hPb⟩ := (hf a ha).2 P hPa
  exact ⟨⟨h, h'⟩, b, hb, hPb⟩

theorem Tracks.ret {α} {a : α} {G : α → Prop} (h : G a) : Tracks (.ok a) True G :=
  ⟨fun _ => h, fun _ hP => ⟨trivial, a, h, hP⟩⟩

theorem Tracks.det {α} {x : Outcome α} {a : α} {G : α → Prop} (hx : x.Det a) (h : G a) : Tracks x True G :=
  ⟨fun _ => (hx.all G).mpr h, fun P hP => ⟨trivial, a, h, (hx.all P).mp hP⟩⟩

theorem Tracks.choose {α} {w : Nat} {k : BitVec w → Outcome α} {ok : Prop} {G : α → Prop}
    (h : ∀ v, Tracks (k v) ok G) : Tracks (.choose w k) ok G :=
  ⟨fun hok v => (h v).1 hok, fun P hP => (h 0).2 P (hP 0)⟩

theorem Tracks.congr {α} {x : Outcome α} {ok ok' : Prop} {G : α → Prop} (h : Tracks x ok G) (he : ok ↔ ok') :
    Tracks x ok' G := ⟨fun h' => h.1 (he.mpr h'), fun P hP => let ⟨a, b⟩ := h.2 P hP; ⟨he.mp a, b⟩⟩

theorem Tracks.fault {α} {x : Outcome α} {ok : Prop} {G : α → Prop} (h : ¬ ok) (hx : ∀ P, ¬ x.All P) :
    Tracks x ok G := ⟨fun h' => absurd h' h, fun P hP => absurd hP (hx P)⟩

theorem Tracks.mono {α} {x : Outcome α} {ok : Prop} {G G' : α → Prop} (h : Tracks x ok G) (hg : ∀ a, G a → G' a) :
    Tracks x ok G' :=
  ⟨fun h' => (h.1 h').imp hg, fun P hP => let ⟨a, b, hb, hp⟩ := h.2 P hP; ⟨a, b, hg b hb, hp⟩⟩

/-- `MatchesSDM` from a step whose spec behaviours `Tracks` Kraken's single outcome `k`. -/
theorem matches_of_tracks (i : Instr)
    (h : ∀ [Labels] (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.interp! p) = some e →
      ∀ s σ, Setting e s p σ → ∃ (ok : Prop) (k : MachineState),
        (∀ post, (Kraken.run i s p).All post ↔ ok ∧ post k) ∧
        Tracks (Sdm.runAt e p.lower.toBitVec σ) ok (fun r => Inv r.2 ∧ r.2.fixed = σ.fixed ∧ Rel k r.2))
    (hi : i.addr64 = true := by addr64_tac) : MatchesSDM i := by
  refine MatchesSDM.ofBase (fun _ p choice e he s σ post hs hk' => have hk := Kraken.Effects.All.imp _ hk' fun _ h => h.2; ?_)
    (fun _ _ p choice e he s σ post hs hspec => ?_)
  · obtain ⟨ok, k, hK, ht⟩ := h p choice e he s σ hs
    rw [Sdm.run_eq _ _ _ e he p σ hs.inv hs.placed hs.rel.pc]
    obtain ⟨hok, hk⟩ := (hK post).mp hk
    exact (ht.1 hok).imp fun _ ⟨hi, hf, hr⟩ => ⟨hi, hf, k, hr, hk⟩
  · obtain ⟨ok, k, hK, ht⟩ := h p choice e he s σ hs
    rw [Sdm.run_eq _ _ _ e he p σ hs.inv hs.placed hs.rel.pc] at hspec
    obtain ⟨hok, _, ⟨_, _, hr⟩, hp⟩ := ht.2 _ hspec
    exact (hK post).mpr ⟨hok, hp k hr⟩

/-- The spec state during a `rep` string instruction started from `σ0` at `pc`, related to Kraken's
`s`. -/
def RGood (σ0 : St) (pc : Int64) (s : MachineData) (τ : St) : Prop :=
  Inv τ ∧ τ.fixed = σ0.fixed ∧ Rel ⟨s, pc⟩ τ ∧ τ.branchTaken = false ∧ τ.ds = σ0.ds

@[simp] theorem bits_sub_int (x : BitVec 64) (d : Int) : (⟨64, x⟩ : Bits) - d = ⟨64, x - BitVec.ofInt 64 d⟩ := rfl

theorem kIter_df (a32 : Bool) {w : Width} (I : StrIter w) (δ : Int) (s : MachineData) : (kIter a32 I δ s).df = s.df := by
  simp only [kIter, stepStringA]; exact I.kdf δ s

theorem iterN_df (a32 : Bool) {w : Width} (I : StrIter w) (δ : Int) (k : Nat) (s : MachineData) :
    (iterN (kIter a32 I δ) k s).df = s.df := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => simp only [iterN]; rw [ih, kIter_df]

theorem add_neg_one {n : Nat} (x : BitVec n) : x + BitVec.ofInt n (-1) = x - BitVec.ofInt n 1 := by
  rw [BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg]

theorem sub_one_sub {n : Nat} (x y : BitVec n) : x + BitVec.ofInt n (-1) - y = x - (y + 1) := by
  rw [add_neg_one, show BitVec.ofInt n 1 = 1 from by simp, BitVec.sub_sub, BitVec.add_comm 1 y]

/-- The count after a pointer register's write-back: the low bits are the new value (`wr`). -/
theorem cnt_sstep (a32 : Bool) (x : BitVec 64) (d : Int) :
    cnt a32 (sstep a32 x d) = cnt a32 x + BitVec.ofInt (aW a32).bits d := by
  cases a32
  · show (x.setWidth 64 + BitVec.ofInt 64 d).setWidth 64 = x.setWidth 64 + BitVec.ofInt 64 d
    simp
  · show ((x.setWidth 32 + BitVec.ofInt 32 d).setWidth 64).setWidth 32 = x.setWidth 32 + BitVec.ofInt 32 d
    simp

theorem iterN_rcx (a32 : Bool) {w : Width} (I : StrIter w) (δ : Int) (k : Nat) (s : MachineData) :
    cnt a32 ((iterN (kIter a32 I δ) k s).regs.get64 .rcx) = cnt a32 (s.regs.get64 .rcx) - BitVec.ofNat _ k := by
  induction k generalizing s with
  | zero => simp [iterN]
  | succ k ih =>
    simp only [iterN]; rw [ih]
    simp only [kIter, stepStringA, Reg64s.get64_set64, I.krcx, ↓reduceIte, cnt_sstep]
    rw [show (BitVec.ofNat (aW a32).bits (k + 1)) = BitVec.ofNat _ k + 1 by simp [BitVec.ofNat_add]]
    exact sub_one_sub _ _

/-- `τ` with `RCX` one less, at address size `aW a32`. -/
def decRcx (a32 : Bool) (τ : St) : St := { τ with gpr := update τ.gpr Reg64.rcx.fin (sstep a32 (τ.gpr Reg64.rcx.fin) (-1)) }

theorem Write_RCX_runA (a32 : Bool) (σ : St) (v : BitVec (aW a32).bits) :
    (Write_RCX ⟨(aW a32).bits, v⟩).run σ = .ok ((), { σ with gpr := update σ.gpr Reg64.rcx.fin (wr (aW a32) (σ.gpr Reg64.rcx.fin) v) }) := by
  cases a32
  · exact Write_RCX_run σ v
  · simp [Write_RCX, RCX_write, RCX, gprRead, gprWrite, Merge_GPR, wr, aW]; rfl

theorem rel_set64 (s : MachineData) (pc : Int64) (τ : St) (hr : Rel ⟨s, pc⟩ τ) (r : Reg64) (v : BitVec 64) :
    Rel ⟨{ s with regs := s.regs.set64 r v }, pc⟩ { τ with gpr := update τ.gpr r.fin v } := by
  refine { hr with gpr := fun r' => ?_ }
  simp only [update_fin, Reg64s.get64_set64, hr.gpr]

theorem iterStep_det (a32 : Bool) {w : Width} (I : StrIter w) (c : Instruction_Context) (τ : St)
    (hd : ((I.core c).run τ).Det ((), I.snext τ)) :
    ((iterStep a32 (I.core c)).run τ).Det (.yield ⟨⟩, decRcx a32 (I.snext τ)) := by
  simp only [iterStep, run_bind]
  refine hd.bind_det (Outcome.det_of_eq ?_)
  simp only [RCX, gprRead, run_bind, run_get, run_pure, Outcome.bind, slice_low]
  rw [show (⟨(aW a32).bits, ((I.snext τ).gpr 1).setWidth (aW a32).bits⟩ : Bits) - (1 : Int) =
    ⟨(aW a32).bits, ((I.snext τ).gpr 1).setWidth (aW a32).bits - BitVec.ofInt _ 1⟩ from rfl, Write_RCX_runA]
  simp only [decRcx, sstep, add_neg_one]
  rfl

theorem iter_tracks (a32 : Bool) {w : Width} (I : StrIter w) (c : Instruction_Context) (hc : CtxOk c) (σ0 : St) (pc : Int64)
    (s : MachineData) (τ : St) (h : RGood σ0 pc s τ) (δ : Int) (hδ : δ = strDelta w s.df) :
    Tracks ((iterStep a32 (I.core c)).run τ) (I.ok s) fun r =>
      r.1 = .yield ⟨⟩ ∧ RGood σ0 pc (kIter a32 I δ s) r.2 ∧ r.2.nextIp = τ.nextIp ∧ r.2.repeatString = τ.repeatString := by
  subst hδ
  obtain ⟨hi, hf, hr, hb, hds⟩ := h
  by_cases hk : I.ok s
  · obtain ⟨hi', hr'⟩ := I.rel s pc τ hi hr hk
    have hfr := I.frame τ
    refine (Tracks.det (iterStep_det a32 I c τ (I.det s pc τ c hi hr hc hk)) ?_).congr (iff_true_intro hk).symm
    have e1 : (I.snext τ).fixed = τ.fixed := by rw [hfr]; rfl
    have e2 : (I.snext τ).branchTaken = τ.branchTaken := by rw [hfr]
    have e3 : (I.snext τ).nextIp = τ.nextIp := by rw [hfr]
    have e4 : (I.snext τ).repeatString = τ.repeatString := by rw [hfr]
    have e5 : (I.snext τ).ds = τ.ds := by rw [hfr]
    refine ⟨rfl, ⟨hi'.congr rfl rfl, e1.trans hf, ?_, e2.trans hb, e5.trans hds⟩, e3, e4⟩
    have := rel_set64 _ pc _ hr' .rcx (sstep a32 ((I.snext τ).gpr Reg64.rcx.fin) (-1))
    show Rel _ (decRcx a32 (I.snext τ))
    rw [kIter, stepStringA, ← hr'.gpr .rcx]
    exact this
  · refine Tracks.fault hk fun P hP => ?_
    simp only [iterStep, run_bind] at hP
    exact I.fault s pc τ c hi hr hc hk _ ((Outcome.All_bind _ _ _).mp hP)

theorem repOk_add (a32 : Bool) {w : Width} (I : StrIter w) (δ : Int) (m n : Nat) (s : MachineData) :
    RepOk a32 I δ (m + n) s ↔ RepOk a32 I δ m s ∧ RepOk a32 I δ n (iterN (kIter a32 I δ) m s) := by
  induction m generalizing s with
  | zero => simp [RepOk, iterN]
  | succ m ih =>
    rw [show m + 1 + n = (m + n) + 1 by omega, repOk_succ, repOk_succ, ih]
    simp only [iterN, and_assoc]

theorem loop_tracks (a32 : Bool) {w : Width} (I : StrIter w) (c : Instruction_Context) (hc : CtxOk c) (σ0 : St) (pc : Int64)
    (δ : Int) (l : List Int) (s : MachineData) (τ : St) (h : RGood σ0 pc s τ) (hδ : δ = strDelta w s.df) :
    Tracks ((forIn l PUnit.unit fun _ _ => iterStep a32 (I.core c)).run τ) (RepOk a32 I δ l.length s) fun r =>
      RGood σ0 pc (iterN (kIter a32 I δ) l.length s) r.2 ∧ r.2.nextIp = τ.nextIp ∧ r.2.repeatString = τ.repeatString := by
  induction l generalizing s τ with
  | nil => exact (Tracks.ret ⟨h, rfl, rfl⟩).congr (by simp [RepOk])
  | cons a l ih =>
    simp only [List.forIn_cons, run_bind, List.length_cons]
    refine ((iter_tracks a32 I c hc σ0 pc s τ h δ hδ).bind fun r ⟨hy, hg, hn, hrs⟩ => ?_).congr (repOk_succ a32 I δ _ s).symm
    obtain ⟨_, τ'⟩ := r
    simp only at hy hg hn hrs; subst hy
    exact ((ih _ _ hg (by rw [kIter_df]; exact hδ)).mono fun r ⟨a, b, c⟩ => ⟨a, b.trans hn, c.trans hrs⟩)

theorem stride_run (os : Int) (n : Nat) (hn : 0 < n) (τ : St) :
    (Get_Repeat_String_Stride os (n : Int)).run τ = .choose 64 fun x => .ok (((1 + x.toNat % n : Nat) : Int), τ) := by
  have : (0 : Int) < n := by omega
  simp only [Get_Repeat_String_Stride, this, ite_true, run_bind]
  show Outcome.bind (Outcome.choose 64 fun x => .ok ((⟨64, x⟩ : Bits), τ)) _ = _
  simp only [Outcome.bind_choose, Outcome.bind_ok, run_pure]
  congr 1

theorem intRange_length (k : Nat) : (Isa.intRange (0 : Int) ((k : Int) - 1)).length = k := by
  simp [Isa.intRange]

theorem repeatLoop_succ_run (body : M Unit) (fuel : Nat) (τ : St) :
    (repeatLoop body (fuel + 1)).run τ =
      ((body).run τ).bind fun r => if r.2.repeatString then (repeatLoop body fuel).run r.2 else .ok ((), r.2) := by
  simp only [repeatLoop, run_bind, Repeat_String_Operation]
  congr 1; funext p
  simp only [run_get, run_pure, Outcome.bind_ok]
  cases p.2.repeatString <;> rfl

theorem repBody_zero (a32 : Bool) (ip : BitVec 64) (os : Int) (core : M Unit) (τ : St)
    (h : cnt a32 (τ.gpr Reg64.rcx.fin) = 0) :
    (repBody a32 ⟨64, ip⟩ os core).run τ = .ok ((), { τ with nextIp := ip, repeatString := false }) := by
  simp only [repBody, run_bind, run_Next_IP_write, RCX, gprRead, run_get, run_pure, Outcome.bind,
      slice_low, Isa.Unsigned_mk]
  have h1 : (τ.gpr 1).setWidth (aW a32).bits = 0 := h
  simp [h1, Repeat_String_Operation_write]

theorem repBody_pos (a32 : Bool) (ip : BitVec 64) (os : Int) (core : M Unit) (τ : St)
    (h : cnt a32 (τ.gpr Reg64.rcx.fin) ≠ 0) :
    (repBody a32 ⟨64, ip⟩ os core).run τ = .choose 64 fun x =>
      ((forIn (Isa.intRange (0 : Int) (((1 + x.toNat % (cnt a32 (τ.gpr Reg64.rcx.fin)).toNat : Nat) : Int) - 1))
        PUnit.unit fun _ _ => iterStep a32 core).run { τ with nextIp := ip }).bind
      fun r => .ok ((), { r.2 with repeatString := cnt a32 (r.2.gpr Reg64.rcx.fin) != 0 }) := by
  simp only [repBody, run_bind, run_Next_IP_write, RCX, gprRead, run_get, run_pure, Outcome.bind,
      slice_low, Isa.Unsigned_mk]
  have h1 : (τ.gpr 1).setWidth (aW a32).bits ≠ 0 := h
  have hpos : 0 < ((τ.gpr 1).setWidth (aW a32).bits).toNat := by
    rcases Nat.eq_zero_or_pos ((τ.gpr 1).setWidth (aW a32).bits).toNat with h0 | h0
    · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h0)) h1
    · exact h0
  have hne : IsaEq.eq (((τ.gpr 1).setWidth (aW a32).bits).toNat : Int) 0 = false := by
    generalize ((τ.gpr 1).setWidth (aW a32).bits).toNat = m at hpos ⊢
    simp; omega
  simp only [hne, Bool.false_eq_true, ↓reduceIte, run_bind, stride_run os _ hpos, Outcome.bind]
  congr 1

theorem rgood_set (σ0 : St) (pc : Int64) (s : MachineData) (τ : St) (h : RGood σ0 pc s τ) (ip : BitVec 64) (b : Bool) :
    RGood σ0 pc s { τ with nextIp := ip, repeatString := b } :=
  ⟨h.1.congr rfl rfl, h.2.1, { h.2.2.1 with }, h.2.2.2.1, h.2.2.2.2⟩

theorem rgood_flag (σ0 : St) (pc : Int64) (s : MachineData) (τ : St) (h : RGood σ0 pc s τ) (b : Bool) :
    RGood σ0 pc s { τ with repeatString := b } :=
  ⟨h.1.congr rfl rfl, h.2.1, { h.2.2.1 with }, h.2.2.2.1, h.2.2.2.2⟩

theorem toNat_sub_le {n : Nat} (x : BitVec n) (k : Nat) (hk : k ≤ x.toNat) :
    (x - BitVec.ofNat n k).toNat = x.toNat - k := by
  have := x.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ n), show 2 ^ n - k + x.toNat = (x.toNat - k) + 2 ^ n by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem repeatLoop_tracks (a32 : Bool) {w : Width} (I : StrIter w) (c : Instruction_Context) (hc : CtxOk c) (σ0 : St) (pc : Int64)
    (ip : BitVec 64) (os : Int) (fuel : Nat) (s : MachineData) (τ : St) (h : RGood σ0 pc s τ)
    (hn : (cnt a32 (s.regs.get64 .rcx)).toNat < fuel) :
    Tracks ((repeatLoop (repBody a32 ⟨64, ip⟩ os (I.core c)) fuel).run τ)
      (RepOk a32 I (strDelta w s.df) (cnt a32 (s.regs.get64 .rcx)).toNat s) fun r =>
        RGood σ0 pc (iterN (kIter a32 I (strDelta w s.df)) (cnt a32 (s.regs.get64 .rcx)).toNat s) r.2 ∧ r.2.nextIp = ip := by
  induction fuel generalizing s τ with
  | zero => omega
  | succ fuel ih =>
    have hrcx : τ.gpr Reg64.rcx.fin = s.regs.get64 .rcx := h.2.2.1.gpr .rcx
    rw [repeatLoop_succ_run]
    by_cases h0 : cnt a32 (s.regs.get64 .rcx) = 0
    · rw [repBody_zero _ _ _ _ _ (by rw [hrcx, h0])]
      simp only [Outcome.bind_ok, Bool.false_eq_true, ↓reduceIte]
      rw [h0]
      exact (Tracks.ret ⟨rgood_set σ0 pc s τ h ip false, rfl⟩).congr (by simp [RepOk])
    · rw [repBody_pos _ _ _ _ _ (by rw [hrcx]; exact h0), Outcome.bind_choose]
      refine Tracks.choose fun x => ?_
      generalize hn' : (cnt a32 (s.regs.get64 .rcx)).toNat = n at hn ⊢
      have hpos : 0 < n := by
        rcases Nat.eq_zero_or_pos n with h' | h'
        · exact absurd (BitVec.eq_of_toNat_eq (by rw [hn', h']; rfl)) h0
        · exact h'
      rw [hrcx, hn']
      generalize hk : 1 + x.toNat % n = k
      have hk1 : 1 ≤ k := by omega
      have hkn : k ≤ n := by have := Nat.mod_lt x.toNat hpos; omega
      have hl := intRange_length k
      rw [Outcome.bind_assoc]
      have hL := loop_tracks a32 I c hc σ0 pc (strDelta w s.df) (Isa.intRange (0 : Int) ((k : Int) - 1)) s
        { τ with nextIp := ip } (rgood_set σ0 pc s τ h ip τ.repeatString) rfl
      rw [hl] at hL
      refine (hL.bind (ok' := RepOk a32 I (strDelta w s.df) (n - k) (iterN (kIter a32 I (strDelta w s.df)) k s))
        fun r ⟨hg, hni, _⟩ => ?_).congr ?_
      · simp only [Outcome.bind_ok]
        have hr2 : cnt a32 (r.2.gpr Reg64.rcx.fin) = cnt a32 (s.regs.get64 .rcx) - BitVec.ofNat _ k := by
          rw [hg.2.2.1.gpr .rcx, iterN_rcx]
        have hdf : (iterN (kIter a32 I (strDelta w s.df)) k s).df = s.df := iterN_df a32 I _ k s
        have hrk : (cnt a32 ((iterN (kIter a32 I (strDelta w s.df)) k s).regs.get64 .rcx)).toNat = n - k := by
          rw [iterN_rcx, toNat_sub_le _ _ (by omega), hn']
        by_cases hkn' : k = n
        · subst hkn'
          have hz : cnt a32 (r.2.gpr Reg64.rcx.fin) = 0 := by
            rw [hr2]; apply BitVec.eq_of_toNat_eq; rw [toNat_sub_le _ _ (by omega), hn']; simp
          simp only [hz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          exact (Tracks.ret ⟨rgood_flag σ0 pc _ r.2 hg false, hni⟩).congr (by simp [RepOk])
        · have hnz : (cnt a32 (r.2.gpr Reg64.rcx.fin) != 0) = true := by
            rw [hr2]; simp only [bne_iff_ne, ne_eq]; intro he
            have := congrArg BitVec.toNat he
            rw [toNat_sub_le _ _ (by omega), hn'] at this; simp at this; omega
          simp only [hnz, ↓reduceIte]
          have := ih (iterN (kIter a32 I (strDelta w s.df)) k s) _ (rgood_flag σ0 pc _ r.2 hg true) (by omega)
          rw [hdf, hrk, ← iterN_add, show k + (n - k) = n by omega] at this
          exact this
      · rw [← repOk_add, show k + (n - k) = n by omega]

theorem _root_.KrakenSDM.Outcome.Ok.mono' {α} {x : Outcome α} {P Q : α → Prop} (h : x.Ok P) (hpq : ∀ a, P a → Q a) : x.Ok Q := by
  induction x with
  | ok a => exact hpq a h
  | exc v => trivial
  | fail m => trivial
  | choose w k ih => exact fun v => ih v (h v)

theorem _root_.KrakenSDM.Outcome.bind_congr_ok {α β} {x : Outcome α} {Q : α → Prop} {f g : α → Outcome β} (h : x.Ok Q)
    (hfg : ∀ a, Q a → f a = g a) : x.bind f = x.bind g := by
  induction x with
  | ok a => exact hfg a h
  | exc v => rfl
  | fail m => rfl
  | choose w k ih => simp only [Outcome.bind]; congr 1; funext v; exact ih v (h v)

theorem iter_ok (a32 : Bool) {w : Width} (I : StrIter w) (c : Instruction_Context) (hc : CtxOk c) (σ0 : St) (pc : Int64)
    (s : MachineData) (τ : St) (h : RGood σ0 pc s τ) (δ : Int) (hδ : δ = strDelta w s.df) :
    ((iterStep a32 (I.core c)).run τ).Ok fun r => r.1 = .yield ⟨⟩ ∧ RGood σ0 pc (kIter a32 I δ s) r.2 := by
  by_cases hk : I.ok s
  · exact ((iter_tracks a32 I c hc σ0 pc s τ h δ hδ).1 hk).ok.mono' fun _ ⟨a, b, _⟩ => ⟨a, b⟩
  · simp only [iterStep, run_bind]
    exact (I.noret s pc τ c h.1 h.2.2.1 hc hk).bind fun _ h => h.elim

theorem loop_ok (a32 : Bool) {w : Width} (I : StrIter w) (c : Instruction_Context) (hc : CtxOk c) (σ0 : St) (pc : Int64)
    (δ : Int) (l : List Int) (s : MachineData) (τ : St) (h : RGood σ0 pc s τ) (hδ : δ = strDelta w s.df) :
    ((forIn l PUnit.unit fun _ _ => iterStep a32 (I.core c)).run τ).Ok fun r =>
      RGood σ0 pc (iterN (kIter a32 I δ) l.length s) r.2 := by
  induction l generalizing s τ with
  | nil => exact h
  | cons a l ih =>
    simp only [List.forIn_cons, run_bind, List.length_cons]
    refine (iter_ok a32 I c hc σ0 pc s τ h δ hδ).bind fun r ⟨hy, hg⟩ => ?_
    obtain ⟨_, τ'⟩ := r
    simp only at hy hg; subst hy
    exact ih _ _ hg (by rw [kIter_df]; exact hδ)

/-- Every normal return of a pass that leaves `Repeat_String_Operation` set has a smaller count. -/
theorem pass_ok (a32 : Bool) {w : Width} (I : StrIter w) (c : Instruction_Context) (hc : CtxOk c) (σ0 : St) (pc : Int64)
    (ip : BitVec 64) (os : Int) (s : MachineData) (τ : St) (h : RGood σ0 pc s τ) :
    ((repBody a32 ⟨64, ip⟩ os (I.core c)).run τ).Ok fun r => r.2.repeatString = true →
      ∃ s', RGood σ0 pc s' r.2 ∧ (cnt a32 (s'.regs.get64 .rcx)).toNat < (cnt a32 (s.regs.get64 .rcx)).toNat := by
  have hrcx : τ.gpr Reg64.rcx.fin = s.regs.get64 .rcx := h.2.2.1.gpr .rcx
  by_cases h0 : cnt a32 (s.regs.get64 .rcx) = 0
  · rw [repBody_zero _ _ _ _ _ (by rw [hrcx, h0])]
    intro hf; exact absurd hf (by simp)
  · rw [repBody_pos _ _ _ _ _ (by rw [hrcx]; exact h0)]
    intro x
    generalize hn' : (cnt a32 (s.regs.get64 .rcx)).toNat = n
    have hpos : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h' | h'
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [hn', h']; rfl)) h0
      · exact h'
    rw [hrcx, hn']
    generalize hk : 1 + x.toNat % n = k
    have hkn : k ≤ n := by have := Nat.mod_lt x.toNat hpos; omega
    have hL := loop_ok a32 I c hc σ0 pc (strDelta w s.df) (Isa.intRange (0 : Int) ((k : Int) - 1)) s
      { τ with nextIp := ip } (rgood_set σ0 pc s τ h ip τ.repeatString) rfl
    rw [intRange_length] at hL
    show Outcome.Ok _ (Outcome.bind _ _)
    rw [hk]
    refine hL.bind fun r hg => ?_
    intro _
    refine ⟨_, rgood_flag σ0 pc _ r.2 hg _, ?_⟩
    rw [iterN_rcx, toNat_sub_le _ _ (by omega), hn']
    omega

/-- The fuel of `repeatLoop` never runs out from a state related to Kraken's: with more fuel than
the count, the outcome is the same with any more. -/
theorem repeatLoop_fuel (a32 : Bool) {w : Width} (I : StrIter w) (c : Instruction_Context) (hc : CtxOk c) (σ0 : St) (pc : Int64)
    (ip : BitVec 64) (os : Int) (fuel m : Nat) (s : MachineData) (τ : St) (h : RGood σ0 pc s τ)
    (hn : (cnt a32 (s.regs.get64 .rcx)).toNat < fuel) :
    (repeatLoop (repBody a32 ⟨64, ip⟩ os (I.core c)) fuel).run τ =
      (repeatLoop (repBody a32 ⟨64, ip⟩ os (I.core c)) (fuel + m)).run τ := by
  induction fuel generalizing s τ with
  | zero => omega
  | succ fuel ih =>
    rw [show fuel + 1 + m = (fuel + m) + 1 by omega, repeatLoop_succ_run, repeatLoop_succ_run]
    refine Outcome.bind_congr_ok (pass_ok a32 I c hc σ0 pc ip os s τ h) fun r hr => ?_
    by_cases hf : r.2.repeatString = true
    · obtain ⟨s', hg, hlt⟩ := hr hf
      simp only [hf, ↓reduceIte]
      exact ih s' r.2 hg (by omega)
    · simp only [hf, Bool.false_eq_true, ↓reduceIte]

/-- A `rep` string form's loop from the start of the spec's step, then the step's end: its
behaviours track Kraken's count of iterations (`cnt`), given fuel above the count. -/
theorem repeatForm_tracks (a32 : Bool) {w : Width} (I : StrIter w) (c : Instruction_Context) (hc : CtxOk c) (σ : St)
    (pc pc' : Int64) (os : Int) (F : Nat) (s : MachineData) (hinv : Inv σ) (hrel : Rel ⟨s, pc⟩ σ)
    (hF : (cnt a32 (s.regs.get64 .rcx)).toNat < F) :
    Tracks (((repeatForm F (repBody a32 ⟨64, pc'.toBitVec⟩ os (I.core c))).run (resetStep σ)).bind
        fun r => strTail.run r.2)
      (RepOk a32 I (strDelta w s.df) (cnt a32 (s.regs.get64 .rcx)).toNat s)
      (fun r => Inv r.2 ∧ r.2.fixed = σ.fixed ∧
        Rel ⟨iterN (kIter a32 I (strDelta w s.df)) (cnt a32 (s.regs.get64 .rcx)).toNat s, pc'⟩ r.2) := by
  have h0 : RGood σ pc s { resetStep σ with repeatString := false } :=
    ⟨hinv.congr rfl rfl, rfl, { hrel with }, rfl, rfl⟩
  have hL := repeatLoop_tracks a32 I c hc σ pc pc'.toBitVec os F s _ h0 hF
  simp only [repeatForm, run_bind, Repeat_String_Operation_write, run_modify, Outcome.bind_ok]
  refine Tracks.congr (ok := RepOk a32 I (strDelta w s.df) (cnt a32 (s.regs.get64 .rcx)).toNat s ∧ True) ?_
    ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩
  refine Tracks.bind (G := fun r =>
      RGood σ pc (iterN (kIter a32 I (strDelta w s.df)) (cnt a32 (s.regs.get64 .rcx)).toNat s) r.snd ∧
      r.snd.nextIp = pc'.toBitVec) ?_ ?_
  · exact hL
  intro r ⟨hg, hni⟩
  refine Tracks.det (Outcome.det_of_eq (strTail_run _ hg.2.2.2.1)) ?_
  obtain ⟨hi, hfx, hr, _⟩ := hg
  exact ⟨hi.congr rfl rfl, hfx, { hr with pc := hni }⟩

/-- Kraken's `movs` and `stos` with `rep` match Intel's spec, at every width, at a 64-bit address
size: by induction on the count, each pass of the spec's `rep` loop runs a number of iterations it
chooses (`Get_Repeat_String_Stride`), each of them one Kraken iteration. -/
theorem rep_matches (movs : Bool) (w : Width) : MatchesSDM (.regular .W64 w (strOp movs true)) := by
  refine matches_of_tracks _ fun p choice e he s σ ⟨hinv, hrel, hplaced⟩ => ?_
  obtain ⟨hf, hlen, hW, hO, -, -⟩ := encode_str movs true w choice _ e he
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  have hrun := rep_step movs w σ p.lower.toBitVec e hf hW hO
  rw [hu] at hrun
  let I := strIter false movs w
  let n := (cnt false (s.regs.get64 .rcx)).toNat
  refine ⟨RepOk false I (strDelta w s.df) n s, ⟨iterN (kIter false I (strDelta w s.df)) n s, p.upper⟩,
    fun post => interp_rep false movs w s p nofun post, ?_⟩
  rw [hrun]
  exact repeatForm_tracks false I (e.context σ.ds) ⟨rfl, rfl⟩ σ p.lower p.upper (w.bits : Int) (2 ^ 64) s hinv hrel
    (BitVec.isLt _)

/-! ### `rep` at a 32-bit address size, with a nonzero count

With `ECX` zero, Kraken lacks one of the outcomes the errata override allows (GAP-14, kraken#252), so
`rep` at a 32-bit address size is not in `Instr.proved`. With `ECX` nonzero the override does
nothing, and Kraken and the spec agree: `rep32_matches_ecx`, outside `MatchesSDM`. -/

/-- With a nonzero count the zero-count errata override does nothing. -/
theorem repeatFormErrata_32 (ptrs : List (Fin 32)) (body : M Unit) (τ : St) (h : cnt true (τ.gpr Reg64.rcx.fin) ≠ 0) :
    (repeatFormErrata 32 ptrs body).run τ = (repeatForm (2 ^ 32) body).run τ := by
  have h1 : Isa.Is_Zero (⟨32, (τ.gpr 1).setWidth 32⟩ : Bits) = false := by
    simp only [Isa.Is_Zero, beq_eq_false_iff_ne]; exact h
  simp only [repeatFormErrata, repZeroCount32, run_bind, RCX, gprRead, run_get, run_pure, Outcome.bind,
    show ((32 : Int)) = ((32 : Nat) : Int) from rfl, slice_low, h1, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
  rfl

theorem rep_step32 (movs : Bool) (w : Width) (σ : St) (pc : BitVec 64) (e : Enc)
    (hf : e.form = stringForm movs true w) (hW : e.fields.rexW = (w == .W64)) (hO : e.fields.osz = (w == .W16))
    (hA : e.fields.asz = true) :
    Sdm.runAtA e pc σ = ((repeatFormErrata 32 (if movs then [6, 7] else [7])
      (repBody true ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ (w.bits : Int)
        ((strIter true movs w).core (e.contextA σ.ds)))).run (resetStep σ)).bind fun r => strTail.run r.2 := by
  have hip : (e.decodeA pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  have hctx : (e.decodeA pc σ.ds).context = e.contextA σ.ds := rfl
  have has : (e.decodeA pc σ.ds).address_size = 32 := by simp [Enc.decodeA, Enc.addressSize, hA]
  have hl : (e.contextA σ.ds).lock_prefix_present = false := rfl
  have hr2 : (e.contextA σ.ds).rex2_prefix_present = false := rfl
  have hos : (e.contextA σ.ds).osz_prefix_present = (w == .W16) := by simp [Enc.contextA, Enc.context, hO]
  have hrw : (e.contextA σ.ds).rex_w.v.toNat = (w == .W64).toNat := by
    rw [show (e.contextA σ.ds).rex_w = Isa.bv 1 e.fields.rexW.toNat from rfl, hW]
    cases w <;> rfl
  simp only [Sdm.runAtA, hf, step, strTail, run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  generalize e.contextA σ.ds = c at hctx hl hr2 hos hrw
  cases movs <;> cases w <;>
  simp only [stringForm, FormName.run_REP_MOVSB_0, FormName.run_REP_MOVSW_2, FormName.run_REP_MOVSD_2,
    FormName.run_REP_MOVSQ_0, FormName.run_REP_STOSB_0, FormName.run_REP_STOSW_2, FormName.run_REP_STOSD_2,
    FormName.run_REP_STOSQ_0, Form.REP_MOVSB_0, Form.REP_MOVSW_2, Form.REP_MOVSD_2, Form.REP_MOVSQ_0,
    Form.REP_STOSB_0, Form.REP_STOSW_2, Form.REP_STOSD_2, Form.REP_STOSQ_0, hip, hctx, has] <;>
  simp (config := {decide := true}) [cond_LockPrefix, cond_VEX_W_0, cond_VEX_W_1, cond_OSZ_Prefix, hl, hr2, hos, hrw,
    strIter, movsIter, stosIter, repBody, aW] <;>
  rfl

/-- At a 32-bit address size with `ECX` nonzero, the spec's behaviours for `rep movs`/`rep stos` track
Kraken's single outcome: the count's iterations, each one spec iteration. -/
theorem rep32_tracks [Labels] (movs : Bool) (w : Width) (p : Std.Rco Int64) (choice : Nat) (e : Enc)
    (he : encode (.regular .W32 w (strOp movs true)) choice (·.interp! p) = some e) (s : MachineData) (σ : St)
    (hs : Setting e s p σ) (hc : (s.regs.get64 .rcx).setWidth 32 ≠ 0) :
    ∃ (ok : Prop) (k : MachineState), (∀ post, (Kraken.run (.regular .W32 w (strOp movs true)) s p).All post ↔
        ok ∧ post k) ∧
      Tracks (Sdm.run e σ) ok (fun r => Inv r.2 ∧ r.2.fixed = σ.fixed ∧ Rel k r.2) := by
  obtain ⟨hinv, hrel, hplaced⟩ := hs
  obtain ⟨hf, hlen, hW, hO, -, hA⟩ := encode_str32 movs true w choice _ e he
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  have hrun := rep_step32 movs w σ p.lower.toBitVec e hf hW hO hA
  rw [hu] at hrun
  let I := strIter true movs w
  let n := (cnt true (s.regs.get64 .rcx)).toNat
  have hc' : cnt true ((resetStep σ).gpr Reg64.rcx.fin) ≠ 0 := by
    show cnt true (σ.gpr Reg64.rcx.fin) ≠ 0; rw [hrel.gpr .rcx]; exact hc
  refine ⟨RepOk true I (strDelta w s.df) n s, ⟨iterN (kIter true I (strDelta w s.df)) n s, p.upper⟩,
    fun post => interp_rep true movs w s p (fun _ => hc) post, ?_⟩
  rw [Sdm.run_eqA _ _ _ e he p σ hinv hplaced hrel.pc, hrun, repeatFormErrata_32 _ _ _ hc']
  exact repeatForm_tracks true I (e.contextA σ.ds) ⟨rfl, rfl⟩ σ p.lower p.upper (w.bits : Int) (2 ^ 32) s hinv hrel
    (BitVec.isLt _)

/-- Kraken's `rep movs` and `rep stos` at a 32-bit address size match Intel's spec (with the errata
override, `repZeroCount32`) wherever `ECX` is nonzero: `SoundFor` and `CompleteFor` restricted to
those settings. The zero-count case is GAP-14 (kraken#252), so this is not `MatchesSDM`, and `rep` at a
32-bit address size is not in `Instr.proved`. -/
theorem rep32_matches_ecx [Labels] (movs : Bool) (w : Width) (p : Std.Rco Int64) (choice : Nat) (e : Enc)
    (he : encode (.regular .W32 w (strOp movs true)) choice (·.interp! p) = some e) :
    (∀ s σ (post : MachineState → Prop), Setting e s p σ → (s.regs.get64 .rcx).setWidth 32 ≠ 0 →
      (Kraken.run (.regular .W32 w (strOp movs true)) s p).All (fun st => Low st.pc.toBitVec ∧ post st) →
      (Sdm.run e σ).All fun (_, σ') => Inv σ' ∧ σ'.fixed = σ.fixed ∧ ∃ st', Rel st' σ' ∧ post st') ∧
    (∀ s σ post, Setting e s p σ → (s.regs.get64 .rcx).setWidth 32 ≠ 0 →
      (Sdm.run e σ).All (fun (_, σ') => ∀ st', Rel st' σ' → post st') →
      (Kraken.run (.regular .W32 w (strOp movs true)) s p).All post) := by
  refine ⟨fun s σ post hs hc hk' => ?_, fun s σ post hs hc hspec => ?_⟩
  · have hk := Kraken.Effects.All.imp _ hk' fun _ h => h.2
    obtain ⟨ok, k, hK, ht⟩ := rep32_tracks movs w p choice e he s σ hs hc
    obtain ⟨hok, hk⟩ := (hK post).mp hk
    exact (ht.1 hok).imp fun _ ⟨hi, hf, hr⟩ => ⟨hi, hf, k, hr, hk⟩
  · obtain ⟨ok, k, hK, ht⟩ := rep32_tracks movs w p choice e he s σ hs hc
    obtain ⟨hok, _, ⟨_, _, hr⟩, hp⟩ := ht.2 _ hspec
    exact (hK post).mpr ⟨hok, hp k hr⟩

/-- Each time the spec's `Step` runs a `rep` string instruction again, it decodes the same way: from
any state a pass of the loop reaches (`RGood`: the same code, `RIP` and `DS`), `decodeForm` returns
the first decode's outputs. This is what `repeatForm` relies on to run the form again with them. -/
theorem rep_redecode [Labels] (movs : Bool) (w : Width) (p : Std.Rco Int64) (choice : Nat) (e : Enc)
    (he : encode (.regular .W64 w (strOp movs true)) choice (·.interp! p) = some e) (σ : St) (hp : Placed e p σ)
    (s : MachineData) (τ : St) (h : RGood σ p.lower s τ) :
    (decodeForm e.form).run τ = .ok (e.decode p.lower.toBitVec σ.ds, τ) := by
  obtain ⟨hi, hfx, hr, _, hds⟩ := h
  obtain ⟨rex, rest, hrex, hbytes, hip, hfits, -⟩ := encode_fits _ choice _ e he (by addr64_tac)
  have hcode : τ.code = σ.code := congrArg Prod.fst hfx
  have hτp : Placed e p τ := ⟨hp.len, fun k hk => hcode ▸ hp.bytes k hk, hp.low⟩
  rw [← hds, ← Enc.decodeA_of_asz _ _ _ (encode_asz he (by addr64_tac))]
  exact decodeForm_run e p τ hi hτp hr.pc rex hrex rest hbytes hip hfits

end KrakenSDM.Spec
