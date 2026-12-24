module

public import KrakenSDM.Proofs.Mov
import all Kraken.Mem

open Kraken.X64

/-!
# `movsx` and `movzx`

Soundness and completeness of Kraken's `movsx` and `movzx` (`movxOp sx`, `sx` for `movsx`) into a
register, at every width and source the encoder emits:

- from a 16- or 32-bit register (`0F BF`, `0F B7`, `63 /r`), including the same-width copies;
- from an 8-bit register (`0F BE`, `0F B6`), every 8-bit register an assembler accepts included;
- from memory, every operand in scope (`0F BE`/`0F B6` from 8 bits, `0F BF`/`0F B7` from 16 bits,
  `63 /r` from 32 bits).

The generated forms differ only in the extension and the source width, so each shape is stated once
over a shared body (`movxRW`, `movxR8`, `movxM0`, `movxM1`, `movxM2`), each `Form` equal to an instance
by `rfl`. Kraken writes `xt sx w` of the source; the spec's `Instr_MOVSX`/`Instr_MOVZX` agree with it
(`movxExt_eq`, `movxExt8_eq`, `movxE_eq`).
-/

@[expose] public section

namespace KrakenSDM.Spec

/-- The body the generated `MOVSX`/`MOVZX` forms with a 16- or 32-bit register source share: the
source read at `N` bits of the operand size, extended by `ext`. -/
def movxRW (ext : Int → Bits → Bits) (N : Int → Int) (d : Decode) : M Unit := do
  let src := (← Read_GPR ((d.context.rex_b4 ++ d.context.rex_b3) ++ d.rm) (N d.operand_size))
  if (← cond_LockPrefix d.context) then Isa.raise 6
  Next_IP_write d.ip
  let result := ext d.operand_size src
  Write_GPR ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) result

/-- The body of the generated `MOVSX`/`MOVZX` forms with an 8-bit register source. -/
def movxR8 (ext : Int → Bits → Bits) (d : Decode) : M Unit := do
  let src := (← Read_GPR8 ((d.context.rex_b4 ++ d.context.rex_b3) ++ d.rm) (Logic.or (Logic.or (Logic.or
    d.context.rex_prefix_present d.context.rex2_prefix_present) d.context.vex_prefix_present)
    d.context.evex_prefix_present))
  if (← cond_LockPrefix d.context) then Isa.raise 6
  Next_IP_write d.ip
  let result := ext d.operand_size src
  Write_GPR ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) result

/-- The body of the generated `MOVSX`/`MOVZX` memory forms with no condition but `LOCK`: the
source read at `N` bits. -/
def movxM0 (N : Int) (ext : Int → Bits → Bits) (d : Decode) : M Unit := do
  let (ea_offset, segment, next_ip0, is_rip_relative, _) :=
    (← Effective_Address d.address_size d.context d.mod d.rm (1 : Int) d.ip)
  let effective_address := (Handle_RIP_Relative_Address d.address_size is_rip_relative ea_offset next_ip0)
  if (← cond_LockPrefix d.context) then Isa.raise 6
  let src := (← Logical_Mem_Read segment effective_address N)
  Next_IP_write next_ip0
  let result := ext d.operand_size src
  Write_GPR ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) result

/-- The same with one more condition `c` and a fixed operand size `os`. -/
def movxM1 (c : Instruction_Context → M Bool) (os N : Int) (ext : Int → Bits → Bits) (d : Decode) : M Unit := do
  let (ea_offset, segment, next_ip0, is_rip_relative, _) :=
    (← Effective_Address d.address_size d.context d.mod d.rm (1 : Int) d.ip)
  let effective_address := (Handle_RIP_Relative_Address d.address_size is_rip_relative ea_offset next_ip0)
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← c d.context) then Isa.raise 6
  let src := (← Logical_Mem_Read segment effective_address N)
  Next_IP_write next_ip0
  let result := ext os src
  Write_GPR ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) result

/-- The same with two more conditions. -/
def movxM2 (c c' : Instruction_Context → M Bool) (os N : Int) (ext : Int → Bits → Bits) (d : Decode) : M Unit := do
  let (ea_offset, segment, next_ip0, is_rip_relative, _) :=
    (← Effective_Address d.address_size d.context d.mod d.rm (1 : Int) d.ip)
  let effective_address := (Handle_RIP_Relative_Address d.address_size is_rip_relative ea_offset next_ip0)
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← c d.context) then Isa.raise 6
  if (← c' d.context) then Isa.raise 6
  let src := (← Logical_Mem_Read segment effective_address N)
  Next_IP_write next_ip0
  let result := ext os src
  Write_GPR ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) result

theorem MOVX_RW_run (ext : Int → Bits → Bits) (N : Int → Int) (w w' : Width) (hw : Wide w) (d s : Reg64)
    (σ : St) (h : Inv σ) (pc : BitVec 64) (e : Enc) (hrm : e.fields.modrm = some (3, d.num % 8, s.num % 8))
    (hR : e.fields.rexR = d.num / 8) (hB : e.fields.rexB = s.num / 8) (ho : e.operandSize = w.bits)
    (hN : N w.bits = w'.bits) (v : BitVec w.bits)
    (hext : ext w.bits ⟨w'.bits, (σ.gpr s.fin).setWidth w'.bits⟩ = ⟨w.bits, v⟩) :
    (step (movxRW ext N (e.decode pc σ.ds))).run σ =
      .ok ((), regPost w d v σ (pc + BitVec.ofNat 64 e.ipOffset)) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  have hdr : (e.decode pc σ.ds).context.rex_r4 ++ (e.decode pc σ.ds).context.rex_r3 ++ (e.decode pc σ.ds).reg = idx d := by
    simp only [Enc.decode, Enc.context, hrm, hR, Option.getD_some, idx_bits]
  have hsr : (e.decode pc σ.ds).context.rex_b4 ++ (e.decode pc σ.ds).context.rex_b3 ++ (e.decode pc σ.ds).rm = idx s := by
    simp only [Enc.decode, Enc.context, hrm, hB, Option.getD_some, idx_bits]
  have hos : (e.decode pc σ.ds).operand_size = w.bits := by simp [Enc.decode, ho]
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hip : (e.decode pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  simp only [step, movxRW, hdr, hsr, hos, hip, hN]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind, Read_GPR_run, hlma, hcs, slice_low,
    cond_LockPrefix_run, hlock, Bool.false_eq_true, ite_false, run_Next_IP_write, hext]
  rw [Write_GPR_run_w { σ with nextIp := _, branchTaken := false, defaultErrorCode := 0 } hlma hcs d w hw]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

theorem MOVX_R8_run (ext : Int → Bits → Bits) (w : Width) (hw : Wide w) (d : Reg64) (s : Reg .W8)
    (σ : St) (h : Inv σ) (regs : Reg64s) (hg : ∀ q : Reg64, σ.gpr q.fin = regs.get64 q) (pc : BitVec 64) (e : Enc)
    (hrm : e.fields.modrm = some (3, d.num % 8, (regNum s).1 % 8))
    (hR : e.fields.rexR = d.num / 8) (hB : e.fields.rexB = (regNum s).1 / 8)
    (hs1 : (regNum s).2.1 → e.rex = true) (hs2 : (regNum s).2.2 → e.rex = false) (ho : e.operandSize = w.bits)
    (v : BitVec w.bits) (hext : ext w.bits ⟨8, regs.get s⟩ = ⟨w.bits, v⟩) :
    (step (movxR8 ext (e.decode pc σ.ds))).run σ =
      .ok ((), regPost w d v σ (pc + BitVec.ofNat 64 e.ipOffset)) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  have hdr : (e.decode pc σ.ds).context.rex_r4 ++ (e.decode pc σ.ds).context.rex_r3 ++ (e.decode pc σ.ds).reg = idx d := by
    simp only [Enc.decode, Enc.context, hrm, hR, Option.getD_some, idx_bits]
  have hsr : (e.decode pc σ.ds).context.rex_b4 ++ (e.decode pc σ.ds).context.rex_b3 ++ (e.decode pc σ.ds).rm =
      (Isa.bv 1 0 ++ Isa.bv 1 ((regNum s).1 / 8)) ++ Isa.bv 3 ((regNum s).1 % 8) := by
    simp only [Enc.decode, Enc.context, hrm, hB, Option.getD_some]
  have hos : (e.decode pc σ.ds).operand_size = w.bits := by simp [Enc.decode, ho]
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hip : (e.decode pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  simp only [step, movxR8, hdr, hsr, hos, hip, rexflag]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  rw [Read_GPR8_run (resetStep σ) hlma hcs s _ hs1 hs2 regs hg]
  simp only [Outcome.bind, cond_LockPrefix_run, hlock, Bool.false_eq_true, ite_false, run_bind, run_Next_IP_write,
    hext]
  rw [Write_GPR_run_w { resetStep σ with nextIp := _ } hlma hcs d w hw]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- What a `movsx`/`movzx` memory form does once the operand has been read. -/
def movxTail (ext : Int → Bits → Bits) (os : Int) (d : Reg64) (nip : BitVec 64) (v : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  Write_GPR (idx d) (ext os v)
  unless (← Branch_Taken) do RIP_write (← Next_IP)

theorem movxTail_run (ext : Int → Bits → Bits) (w w' : Width) (hw : Wide w) (d : Reg64) (σ : St) (h : Inv σ)
    (nip : BitVec 64) (x : BitVec w'.bits) (v : BitVec w.bits) (hext : ext w.bits ⟨w'.bits, x⟩ = ⟨w.bits, v⟩) :
    (movxTail ext w.bits d nip ⟨w'.bits, x⟩).run (resetStep σ) = .ok ((), regPost w d v σ nip) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  simp only [movxTail, run_bind, Outcome.bind, run_Next_IP_write, hext]
  rw [Write_GPR_run_w { resetStep σ with nextIp := _ } hlma hcs d w hw]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

theorem MOVX_M0_step (N : Int) (ext : Int → Bits → Bits) (w : Width) (d : Reg64) (σ : St) (pc : BitVec 64) (e : Enc)
    (md rm : Nat) (hmodrm : e.fields.modrm = some (md, d.num % 8, rm)) (hrexR : e.fields.rexR = d.num / 8)
    (ho : e.operandSize = w.bits) {aw : Width} (haw : AddrW aw) (hasz : e.fields.asz = (aw == .W32))
    (addr nip : BitVec 64) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip nip
      addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (movxM0 N ext (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ N).run (resetStep σ)).bind fun r =>
          (movxTail ext w.bits d nip r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hd_as : (e.decodeA pc σ.ds).address_size = aw.bits := e.addressSize_eq haw hasz
  have hd_os : (e.decodeA pc σ.ds).operand_size = w.bits := by simp [Enc.decodeA, Enc.decode, ho]
  have hd_mod : (e.decodeA pc σ.ds).mod = Isa.bv 2 md := by simp only [Enc.decodeA, Enc.decode, hmodrm, Option.getD_some]
  have hd_rm : (e.decodeA pc σ.ds).rm = Isa.bv 3 rm := by simp only [Enc.decodeA, Enc.decode, hmodrm, Option.getD_some]
  have hd_ip : (e.decodeA pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  have hd_reg : (e.decodeA pc σ.ds).context.rex_r4 ++ (e.decodeA pc σ.ds).context.rex_r3 ++ (e.decodeA pc σ.ds).reg = idx d := by
    simp only [Enc.decodeA, Enc.contextA, Enc.decode, Enc.context, hmodrm, hrexR, Option.getD_some, idx_bits]
  have hd_lock : (e.decodeA pc σ.ds).context.lock_prefix_present = false := rfl
  simp only [step, movxM0, hd_as, hd_os, hd_mod, hd_rm, hd_ip, hd_reg]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hH, cond_LockPrefix_run, hd_lock, Bool.false_eq_true, ite_false, Outcome.bind_assoc,
    movxTail, run_bind]

theorem MOVX_M1_step (c : Instruction_Context → M Bool) (os N : Int) (ext : Int → Bits → Bits) (d : Reg64) (σ : St)
    (pc : BitVec 64) (e : Enc)
    (hc : ∀ τ, (c (e.decodeA pc σ.ds).context).run τ = .ok (false, τ))
    (md rm : Nat) (hmodrm : e.fields.modrm = some (md, d.num % 8, rm)) (hrexR : e.fields.rexR = d.num / 8)
    {aw : Width} (haw : AddrW aw) (hasz : e.fields.asz = (aw == .W32)) (addr nip : BitVec 64) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip nip
      addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (movxM1 c os N ext (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ N).run (resetStep σ)).bind fun r =>
          (movxTail ext os d nip r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hd_as : (e.decodeA pc σ.ds).address_size = aw.bits := e.addressSize_eq haw hasz
  have hd_mod : (e.decodeA pc σ.ds).mod = Isa.bv 2 md := by simp only [Enc.decodeA, Enc.decode, hmodrm, Option.getD_some]
  have hd_rm : (e.decodeA pc σ.ds).rm = Isa.bv 3 rm := by simp only [Enc.decodeA, Enc.decode, hmodrm, Option.getD_some]
  have hd_ip : (e.decodeA pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  have hd_reg : (e.decodeA pc σ.ds).context.rex_r4 ++ (e.decodeA pc σ.ds).context.rex_r3 ++ (e.decodeA pc σ.ds).reg = idx d := by
    simp only [Enc.decodeA, Enc.contextA, Enc.decode, Enc.context, hmodrm, hrexR, Option.getD_some, idx_bits]
  have hd_lock : (e.decodeA pc σ.ds).context.lock_prefix_present = false := rfl
  simp only [step, movxM1, hd_as, hd_mod, hd_rm, hd_ip, hd_reg]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hH, cond_LockPrefix_run, hd_lock, Bool.false_eq_true, ite_false, hc, run_bind,
    Outcome.bind_assoc, movxTail]

theorem MOVX_M2_step (c c' : Instruction_Context → M Bool) (os N : Int) (ext : Int → Bits → Bits) (d : Reg64)
    (σ : St) (pc : BitVec 64) (e : Enc)
    (hc : ∀ τ, (c (e.decodeA pc σ.ds).context).run τ = .ok (false, τ))
    (hc' : ∀ τ, (c' (e.decodeA pc σ.ds).context).run τ = .ok (false, τ))
    (md rm : Nat) (hmodrm : e.fields.modrm = some (md, d.num % 8, rm)) (hrexR : e.fields.rexR = d.num / 8)
    {aw : Width} (haw : AddrW aw) (hasz : e.fields.asz = (aw == .W32)) (addr nip : BitVec 64) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip nip
      addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (movxM2 c c' os N ext (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ N).run (resetStep σ)).bind fun r =>
          (movxTail ext os d nip r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hd_as : (e.decodeA pc σ.ds).address_size = aw.bits := e.addressSize_eq haw hasz
  have hd_mod : (e.decodeA pc σ.ds).mod = Isa.bv 2 md := by simp only [Enc.decodeA, Enc.decode, hmodrm, Option.getD_some]
  have hd_rm : (e.decodeA pc σ.ds).rm = Isa.bv 3 rm := by simp only [Enc.decodeA, Enc.decode, hmodrm, Option.getD_some]
  have hd_ip : (e.decodeA pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  have hd_reg : (e.decodeA pc σ.ds).context.rex_r4 ++ (e.decodeA pc σ.ds).context.rex_r3 ++ (e.decodeA pc σ.ds).reg = idx d := by
    simp only [Enc.decodeA, Enc.contextA, Enc.decode, Enc.context, hmodrm, hrexR, Option.getD_some, idx_bits]
  have hd_lock : (e.decodeA pc σ.ds).context.lock_prefix_present = false := rfl
  simp only [step, movxM2, hd_as, hd_mod, hd_rm, hd_ip, hd_reg]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hH, cond_LockPrefix_run, hd_lock, Bool.false_eq_true, ite_false, hc, hc', run_bind,
    Outcome.bind_assoc, movxTail]

/-- The extension a 16- or 32-bit register-source `movsx` (`sx`) or `movzx` form applies. -/
def movxExt : Bool → Width → Int → Bits → Bits
  | true, .W32 => fun os s => Instr_MOVSX os (Isa.Min os 32) s
  | true, _ => fun os s => Instr_MOVSX os 16 s
  | false, _ => fun os s => Instr_MOVZX 16 os s

/-- The source width that form reads, from the operand size. -/
def movxN : Bool → Width → Int → Int
  | true, .W32 => fun os => Isa.Min os 32
  | _, _ => fun _ => 16

/-- `movsx` (`sx`) or `movzx`. -/
def movxOp (sx : Bool) {w w' : Width} (d : Dst w) (s : RegOrMem w') : Operation w :=
  match sx with
  | true => .movsx d s
  | false => .movzx d s

@[op_legacy] theorem movxOp_vex (sx : Bool) {w w' : Width} (d : Dst w) (s : RegOrMem w') :
    (movxOp sx d s).vex = false := by
  cases sx <;> rfl

/-- The value `movsx` (`sx`) or `movzx` writes. -/
def xt (sx : Bool) (w : Width) {w' : Width} (x : BitVec w'.bits) : BitVec w.bits :=
  if sx then x.signExtend w.bits else x.setWidth w.bits

theorem interp_movx_r [Labels] (sx : Bool) {w w' : Width} (d : Reg w) (s : Reg w') (st : MachineData)
    (p : Std.Rco Int64) (post : MachineState → Prop) :
    (Kraken.run (.regular .W64 w (movxOp sx (.reg d) (.reg s))) st p).All post ↔
      post ⟨st.setReg d (xt sx w (st.regs.get s)), p.upper⟩ := by
  cases sx <;>
  simp only [movxOp, xt, Kraken.run, Instr.interp, Operation.interp, RegOrMem.interp, MachineData.set,
    Kraken.Effects.All, Bool.false_eq_true, ite_false, ite_true, BitVec.zeroExtend_eq_setWidth]

theorem movxExt_eq (sx : Bool) (w w' : Width) (hw' : Wide w')
    (hN : movxN sx w' w.bits = w'.bits) (x : BitVec w'.bits) :
    movxExt sx w' w.bits ⟨w'.bits, x⟩ = ⟨w.bits, xt sx w x⟩ := by
  cases sx <;> cases w' <;> try exact absurd hw' id
  all_goals simp only [movxExt, Instr_MOVSX, Instr_MOVZX, Isa.Sign_Extend, Isa.Zero_Extend, xt, ite_true,
      Bool.false_eq_true, ite_false, Id.run]
  all_goals cases w <;> rfl

theorem encode_movx_rr (sx : Bool) (w w' : Width) (hw : Wide w) (hw' : Wide w') (d s : Reg64) (choice : Nat)
    (val : Val) (e : Enc)
    (he : encode (.regular .W64 w (movxOp sx (.reg (.low d w)) (.reg (.low s w')))) choice val = some e) :
    e.operandSize = w.bits ∧ e.bytes.length = e.ipOffset ∧ e.fields.modrm = some (3, d.num % 8, s.num % 8) ∧
      e.fields.rexR = d.num / 8 ∧ e.fields.rexB = s.num / 8 ∧ e.form.run = movxRW (movxExt sx w') (movxN sx w') ∧
      movxN sx w' w.bits = w'.bits := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  cases w <;> try exact absurd hw id
  all_goals cases w' <;> try exact absurd hw' id
  all_goals cases sx
  all_goals
    simp only [movxOp, instr_eqns, movxRows, isMem, Option.toList, List.map, List.mem_singleton,
      List.not_mem_nil] at hr
  all_goals
    subst hr
    simp [Row.encode, row, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor,
      form_encoding, escOf, Place.ofReg, Place.ofRm, Place.apply, regNum, Fields.finish, Fields.rex?,
      List.foldlM] at hm
    subst hm
    exact ⟨by simp (config := {decide := true}), by simp, by simp, by simp, by simp, rfl, by decide⟩

/-- Kraken's `movsx`/`movzx` from a 16- or 32-bit register matches Intel's spec at every width the
encoder emits. -/
theorem movx_rr_matches (sx : Bool) (w w' : Width) (hw : Wide w) (hw' : Wide w') (d s : Reg64) :
    MatchesSDM (.regular .W64 w (movxOp sx (.reg (.low d w)) (.reg (.low s w')))) := by
  refine matches_of_step _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨ho, hlen, hrm, hR, hB, hf, hN⟩ := encode_movx_rr sx w w' hw hw' d s choice _ e he
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  have hv : (σ.gpr s.fin).setWidth w'.bits = s₀.regs.get (.low s w') := by rw [Reg64s.get_low, hrel.gpr]
  have hr := regPost_rel w hw d (xt sx w (s₀.regs.get (.low s w'))) s₀ σ p.upper _ hinv hrel
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩, fun post => interp_movx_r sx _ _ s₀ p post⟩
  simp only [Sdm.runAt, hf]
  rw [MOVX_RW_run _ _ w w' hw d s σ hinv _ e hrm hR hB ho hN _ (by rw [hv]; exact movxExt_eq sx w w' hw' hN _), hu]
  exact Outcome.picks_ok false fun _ => ((), regPost w d (xt sx w (s₀.regs.get (.low s w'))) σ p.upper.toBitVec)

/-- The extension an 8-bit-source `movsx` (`sx`) or `movzx` form applies. -/
def movxExt8 : Bool → Int → Bits → Bits
  | true => fun os s => Instr_MOVSX os 8 s
  | false => fun os s => Instr_MOVZX 8 os s

theorem movxExt8_eq (sx : Bool) (w : Width) (x : BitVec 8) :
    movxExt8 sx w.bits ⟨8, x⟩ = ⟨w.bits, xt (w' := .W8) sx w x⟩ := by
  cases sx <;> cases w <;> rfl

theorem encode_movx_r8 (sx : Bool) (w : Width) (hw : Wide w) (d : Reg64) (s : Reg .W8) (choice : Nat)
    (val : Val) (e : Enc)
    (he : encode (.regular .W64 w (movxOp sx (.reg (.low d w)) (.reg s))) choice val = some e) :
    e.operandSize = w.bits ∧ e.bytes.length = e.ipOffset ∧
      e.fields.modrm = some (3, d.num % 8, (regNum s).1 % 8) ∧
      e.fields.rexR = d.num / 8 ∧ e.fields.rexB = (regNum s).1 / 8 ∧
      ((regNum s).2.1 → e.rex = true) ∧ ((regNum s).2.2 → e.rex = false) ∧
      e.form.run = movxR8 (movxExt8 sx) := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  cases w <;> try exact absurd hw id
  all_goals cases sx
  all_goals
    simp only [movxOp, instr_eqns, movxRows, isMem, Option.toList, List.map, List.mem_singleton] at hr
  all_goals
    subst hr
    simp only [Row.encode, row, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor,
      form_encoding, escOf, Width.beq_eq, Place.ofReg, Place.ofRm, Place.apply, List.foldlM, bind, Option.bind,
      Fields.finish, pure, decide_false, ite_false, Bool.false_or,
      Bool.false_and, reduceCtorEq, List.nil_append, Option.getD_some] at hm
    split at hm
    · simp at hm
    · rename_i x hx
      simp only [Option.some.injEq] at hm
      subst hm
      obtain ⟨h1, h2, h3, h4⟩ := rex_facts _ x hx
      simp only [Enc.rex]
      rw [hx]; simp only [Option.getD_some]
      refine ⟨by simp (config := {decide := true}), by simp, by simp, by simp, by simp, ?_, ?_, rfl⟩
      · intro hh; exact h1 (by simp [hh])
      · intro hh; exact h4 (by simp [hh])

/-- Kraken's `movsx`/`movzx` from an 8-bit register matches Intel's spec at 16, 32 and 64 bits, every
8-bit register an assembler accepts included. -/
theorem movx_r8_matches (sx : Bool) (w : Width) (hw : Wide w) (d : Reg64) (s : Reg .W8) :
    MatchesSDM (.regular .W64 w (movxOp sx (.reg (.low d w)) (.reg s))) := by
  refine matches_of_step _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨ho, hlen, hrm, hR, hB, hs1, hs2, hf⟩ := encode_movx_r8 sx w hw d s choice _ e he
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  have hr := regPost_rel w hw d (xt sx w (s₀.regs.get s)) s₀ σ p.upper _ hinv hrel
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩, fun post => interp_movx_r sx _ _ s₀ p post⟩
  simp only [Sdm.runAt, hf]
  rw [MOVX_R8_run _ w hw d s σ hinv s₀.regs hrel.gpr _ e hrm hR hB hs1 hs2 ho _ (movxExt8_eq sx w _), hu]
  exact Outcome.picks_ok false fun _ => ((), regPost w d (xt sx w (s₀.regs.get s)) σ p.upper.toBitVec)

theorem movx_r_placeable (sx : Bool) (w w' : Width) (d : Reg w) (s : Reg w') :
    Placeable (.regular .W64 w (movxOp sx (.reg d) (.reg s))) :=
  placeable_of_noMem _ (movxRows sx w w' (.reg d) (.reg s)) (fun _ => by cases sx <;> rfl) (by
    intro r hr
    simp only [movxRows, List.mem_map] at hr
    obtain ⟨f, -, rfl⟩ := hr
    simp only [row, formRow_places_noMem, List.all_cons, List.all_nil, Place.noMem_ofReg, Place.noMem_ofRm_reg,
      Bool.and_true])

/-- The extension every `movsx` (`sx`) or `movzx` form applies, up to the source width argument the
spec's `Instr_MOVSX`/`Instr_MOVZX` ignore. -/
def movxE : Bool → Int → Bits → Bits
  | true => fun os s => Isa.Sign_Extend s os
  | false => fun os s => Isa.Zero_Extend s os

theorem movxE_eq (sx : Bool) (w w' : Width) (x : BitVec w'.bits) :
    movxE sx w.bits ⟨w'.bits, x⟩ = ⟨w.bits, xt sx w x⟩ := by
  cases sx <;> cases w <;> rfl

theorem interp_movx_m [Labels] (sx : Bool) (aw : Width) {w w' : Width} (dr : Reg w) (m : AddrExpr) (st : MachineData)
    (p : Std.Rco Int64) (dp : Int64) (hd : m.disp.interp! p = dp) (post : MachineState → Prop) :
    (Kraken.run (.regular aw w (movxOp sx (.reg dr) (.mem (w := w') m))) st p).All post ↔
    ∃ i, Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) w'.bytes = some i ∧
      Pick.all false fun _ => post ⟨st.setReg dr (xt sx w (BitVec.ofInt w'.bits i)), p.upper⟩ := by
  cases sx <;>
  · simp only [movxOp, xt, Kraken.run, Instr.interp, Operation.interp, RegOrMem.interp, MachineData.load_eq,
      MachineData.set, Kraken.Effects.All, Bool.false_eq_true, ite_false, ite_true, BitVec.zeroExtend_eq_setWidth]
    simp only [interp_addrA hd, zeroExtend_memAddr]
    rw [Kraken.Effects.All_require_read_access]
    cases Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) w'.bytes with
    | none => simp [Kraken.Effects.All]
    | some i => simp only [Kraken.Effects.All, Pick.all, Option.some.injEq, exists_eq_left', Bool.false_eq_true, ite_false]

/-- The form of a `movsx` (`sx`) or `movzx` from 8-bit memory. -/
def movxF0 : Bool → FormName
  | true => .MOVSX_GPRv_MEMb_1
  | false => .MOVZX_GPRv_MEMb_1

/-- The form of a 64-bit `movsx` (`sx`) or `movzx` from 16- or 32-bit memory. -/
def movxF1 : Bool → Width → FormName
  | true, .W32 => .MOVSXD_GPR64_MEMd_0
  | true, _ => .MOVSX_GPR64_MEMw_0
  | false, _ => .MOVZX_GPR64_MEMw_0

/-- The form of a 32-bit `movsx` (`sx`) or `movzx` from 16-bit memory. -/
def movxF2 : Bool → FormName
  | true => .MOVSX_GPR32_MEMw_0
  | false => .MOVZX_GPR32_MEMw_0

theorem movxF0_run (sx : Bool) : (movxF0 sx).run = movxM0 8 (movxE sx) := by cases sx <;> rfl

theorem movxF1_run (sx : Bool) (w' : Width) (h : w' = .W16 ∨ sx = true ∧ w' = .W32) :
    (movxF1 sx w').run = movxM1 cond_VEX_W_0 64 w'.bits (movxE sx) := by
  rcases h with rfl | ⟨rfl, rfl⟩
  · cases sx <;> rfl
  · rfl

theorem movxF2_run (sx : Bool) : (movxF2 sx).run = movxM2 cond_VEX_W_1 cond_OSZ_Prefix 32 16 (movxE sx) := by
  cases sx <;> rfl

/-- `movxRows` without a `67` is `movxRows`. -/
theorem movxRows_withAsz_false (sx : Bool) (w w' : Width) (dst : Dst w) (src : RegOrMem w') :
    (movxRows sx w w' dst src).map (·.withAsz false) = movxRows sx w w' dst src := by
  cases dst <;> cases src <;> cases sx <;> cases w <;> cases w' <;> rfl

/-- The rows of `movsx`/`movzx r, m` at address size `aw`: those at 64 bits, with a `67` at 32. -/
theorem movx_m_rows (sx : Bool) {aw : Width} (haw : AddrW aw) (w w' : Width) (d : Reg w) (m : AddrExpr) (val : Val)
    (r : Row) (hr : r ∈ rows (.regular aw w (movxOp sx (.reg d) (.mem (w := w') m))) val) :
    r ∈ (movxRows sx w w' (.reg d) (.mem m)).map (·.withAsz (aw == .W32)) := by
  rcases haw with rfl | rfl
  · cases sx <;>
    · simp only [movxOp, instr_eqns] at hr; unfold rows32 at hr
      split at hr
      · exact hr
      · cases hr
  · rw [show (Width.W64 == Width.W32) = false from rfl, movxRows_withAsz_false]
    cases sx <;> simpa only [movxOp, instr_eqns] using hr

theorem encode_movx_m (sx : Bool) {aw : Width} (haw : AddrW aw) (w w' : Width) (hw : Wide w) (d : Reg64)
    (m : AddrExpr) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular aw w (movxOp sx (.reg (.low d w)) (.mem (w := w') m))) choice val = some e) :
    e.operandSize = w.bits ∧ e.fields.rexW = (w == .W64) ∧ e.fields.osz = (w == .W16) ∧
    e.fields.asz = (aw == .W32) ∧
    ((w' = .W8 ∧ e.form = movxF0 sx) ∨
      (w = .W64 ∧ (w' = .W16 ∨ sx = true ∧ w' = .W32) ∧ e.form = movxF1 sx w') ∨
      (w = .W32 ∧ w' = .W16 ∧ e.form = movxF2 sx)) ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, d.num % 8, rm) ∧ e.fields.rexR = d.num / 8 ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ [] ∧
      e.bytes.length ≤ 15 := by
  obtain ⟨r, hr, wide, he⟩ := mem_encodings (mem_of_encode he)
  have hr := movx_m_rows sx haw w w' _ m val r hr
  generalize (aw == .W32) = a at hr ⊢
  cases w <;> try exact absurd hw id
  all_goals cases w'
  all_goals cases sx
  all_goals
    simp only [movxRows, isMem, Option.toList, List.map, List.mem_singleton, List.not_mem_nil] at hr
  all_goals
    subst hr
    obtain ⟨hf, ho, -, md, rm, b, x, tail, hm, hfl, pre, hpre, hb, h15⟩ :=
      encode_mem_rowA val wide _ _ _ _ a rfl (FormName.opcodeBytes_length _) _ (Place.ofReg_inReg (Reg.low d _)) m []
        (pre_len_le _ _) (Or.inl ⟨rfl, rfl⟩) e he
    simp only [Place.regBits_ofReg, regNum_low_fst] at hfl
    refine ⟨?_, by rw [hfl] <;> rfl, by rw [hfl] <;> rfl, by simp [hfl], ?_, wide, md, rm, b, x, tail, hm,
      by simp [hfl], by simp [hfl], by simp [hfl], by simp [hfl], pre, hpre, hb, h15⟩
    · rw [ho]; simp (config := {decide := true}) [Row.withAsz, row, formRow, form_encoding, FormEncoding.sizeFor]
    · rw [hf]; simp [Row.withAsz, row, formRow, movxF0, movxF1, movxF2]

theorem cond_run (e : Enc) (pc : BitVec 64) (ds : Segment) :
    (∀ τ, (cond_VEX_W_0 (e.decode pc ds).context).run τ = .ok (!e.fields.rexW, τ)) ∧
    (∀ τ, (cond_VEX_W_1 (e.decode pc ds).context).run τ = .ok (e.fields.rexW, τ)) ∧
    (∀ τ, (cond_OSZ_Prefix (e.decode pc ds).context).run τ = .ok (e.fields.osz, τ)) := by
  have h : (e.decode pc ds).context.rex_w = Isa.bv 1 e.fields.rexW.toNat := rfl
  refine ⟨fun τ => ?_, fun τ => ?_, fun τ => rfl⟩ <;>
  · simp only [cond_VEX_W_0, cond_VEX_W_1]; rw [h]; cases e.fields.rexW <;> rfl

/-- `cond_run` for the context of an encoding of either address size (`Enc.decodeA`). -/
theorem cond_runA (e : Enc) (pc : BitVec 64) (ds : Segment) :
    (∀ τ, (cond_VEX_W_0 (e.decodeA pc ds).context).run τ = .ok (!e.fields.rexW, τ)) ∧
    (∀ τ, (cond_VEX_W_1 (e.decodeA pc ds).context).run τ = .ok (e.fields.rexW, τ)) ∧
    (∀ τ, (cond_OSZ_Prefix (e.decodeA pc ds).context).run τ = .ok (e.fields.osz, τ)) := by
  have h : (e.decodeA pc ds).context.rex_w = Isa.bv 1 e.fields.rexW.toNat := rfl
  refine ⟨fun τ => ?_, fun τ => ?_, fun τ => rfl⟩ <;>
  · simp only [cond_VEX_W_0, cond_VEX_W_1]; rw [h]; cases e.fields.rexW <;> rfl

/-- Kraken's `movsx`/`movzx` from memory matches Intel's spec at every width the encoder emits, for
every memory operand in scope, at either address size. -/
theorem movx_m_matches (sx : Bool) {aw : Width} (haw : AddrW aw) (w w' : Width) (hw : Wide w) (d : Reg64)
    (m : AddrExpr) : MatchesSDM (.regular aw w (movxOp sx (.reg (.low d w)) (.mem (w := w') m))) := by
  refine matches_of_memA _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => MemStepG.ofPicks ?_
  obtain ⟨ho, hW, hO, hasz, hform, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_movx_m sx haw w w' hw d m choice _ e he
  obtain ⟨dp, hd, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) hB hX aw haw pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  obtain ⟨hc0, hc1, hcO⟩ := cond_runA e p.lower.toBitVec σ.ds
  have hstep : ∃ seg : Segment, NullData seg ∧ Sdm.runAtA e p.lower.toBitVec σ =
      ((Logical_Mem_Read seg ⟨64, memAddrA aw s₀.regs.get64 p.upper.toBitVec m dp⟩ (w'.bits : Int)).run
        (resetStep σ)).bind fun r => (movxTail (movxE sx) w.bits d p.upper.toBitVec r.1).run r.2 := by
    rcases hform with ⟨rfl, hf⟩ | ⟨rfl, hw', hf⟩ | ⟨rfl, rfl, hf⟩
    · simp only [Sdm.runAtA, hf, movxF0_run]
      exact MOVX_M0_step 8 (movxE sx) w d σ _ e md rm hrm hR ho haw hasz _ _ hEA
    · simp only [Sdm.runAtA, hf, movxF1_run sx w' hw']
      exact MOVX_M1_step _ _ _ _ d σ _ e (fun τ => by rw [(hc0 τ), hW]; rfl) md rm hrm hR haw hasz _ _ hEA
    · simp only [Sdm.runAtA, hf, movxF2_run]
      exact MOVX_M2_step _ _ _ _ _ d σ _ e (fun τ => by rw [(hc1 τ), hW]; rfl)
        (fun τ => by rw [(hcO τ), hO]; rfl) md rm hrm hR haw hasz _ _ hEA
  obtain ⟨seg, hseg, hstep⟩ := hstep
  refine ⟨_, w', seg, _, .Memory_Read, _, false,
    fun i _ => regPost w d (xt sx w (BitVec.ofInt w'.bits i)) σ p.upper.toBitVec,
    fun i _ => ⟨s₀.setReg (.low d w) (xt sx w (BitVec.ofInt w'.bits i)), p.upper⟩,
    Inv_resetStep σ hinv, Rel_resetStep _ σ hrel, hseg, by decide, hstep, interp_movx_m sx aw _ m s₀ p dp hd,
    fun i _ => ?_⟩
  have hr := regPost_rel w hw d (xt sx w (BitVec.ofInt w'.bits i)) s₀ σ p.upper _ hinv hrel
  refine ⟨?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩
  rw [movxTail_run _ w w' hw d σ hinv _ _ _ (movxE_eq sx w w' _)]
  exact Outcome.picks_ok false fun _ => ((), regPost w d (xt sx w (BitVec.ofInt w'.bits i)) σ p.upper.toBitVec)

theorem movx_m_placeable (sx : Bool) (w w' : Width) (d : Reg w) (m : AddrExpr) :
    Placeable (.regular .W64 w (movxOp sx (.reg d) (.mem (w := w') m))) := by
  cases sx <;> cases w <;> cases w' <;>
    first
      | exact placeable_of_one_row _ _ fun _ => rfl
      | exact placeable_of_no_rows _ fun _ => rfl

end KrakenSDM.Spec
