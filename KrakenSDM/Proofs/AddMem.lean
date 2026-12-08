module

public import KrakenSDM.Proofs.Add8
public import KrakenSDM.Proofs.Glue
public import KrakenSDM.Proofs.AddrExpr
import all Kraken.Mem

/-!
# Two-operand ALU operations with a memory operand

Soundness and completeness of Kraken's two-operand ALU operations (`Alu`: `add`, `adc`, `sub`, `sbb`, `and`, `or`, `xor`) with a
memory operand; opcodes below are `add`'s, and `sub`'s are at `28` instead of `00` and `/5` instead
of `/0`. `op r, m` at every width (`03 /r` and `02 /r`), `op m, r` at 16, 32 and 64 bits (`01 /r`,
with `66` or `REX.W` as the width needs) and at 8 bits (`00 /r`, every 8-bit register an assembler
accepts), and `op m, imm` at every width in each encoding (`83 /0 ib`, `81 /0 iz`, `80 /0 ib`), for
any constant: Intel's read-modify-write of memory against Kraken's load and `Mem.storeInt`. The
memory operand `m` is any in scope (`AddrExpr.inScope`: base register or none, with or without
index, or `rip`) with any displacement, labels included; `ea_mem_at` and `interp_addr` (`AddrExpr.lean`) give
both sides' address as `memAddr`.
-/

@[expose] public section

namespace KrakenSDM.Spec

/-- Kraken's state after `A` into memory at `addr` at width `w`, where memory held `x` and the
source is `y`. -/
def aluMemK (A : Alu) (w : Width) (addr : BitVec 64) (y x : BitVec w.bits) (s : MachineData) (pc : Int64)
    (a : Bool) : MachineState :=
  let c := s.status.cf
  ⟨{ s with
      dmem := Mem.storeInt s.dmem addr w.bytes (A.res c x y).toInt
      status := StatusFlags.from_result (A.res c x y) ⟨A.cf c x y, A.af c x y a, A.of c x y⟩ }, pc⟩

/-- Kraken's `op m, r`: the load at `memAddr` must succeed, and then memory gets the result. -/
theorem interp_alu_mr [Labels] (A : Alu) (aw : Width) {w : Width} (m : AddrExpr) (r : Reg w) (st : MachineData)
    (p : Std.Rco Int64) (d : Int64) (hd : m.disp.value p = some d) (post : MachineState → Prop) :
    (Kraken.run (.regular aw w (A.kop (.mem m) (.regOrMem (.reg r)))) st p).All post ↔
    ∃ i, Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m d) w.bytes = some i ∧
      Pick.all A.afU (fun a => post (aluMemK A w (memAddrA aw st.regs.get64 p.upper.toBitVec m d) (st.regs.get r)
        (BitVec.ofInt w.bits i) st p.upper a)) := by
  simp only [Kraken.run, Instr.interp, Alu.interp, readPair, Operand.interp, RegOrMem.interp, MachineData.load,
    MachineData.set, MachineData.store, Effects.All]
  cases A.dstFirst <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;>
  · simp only [interp_addrA hd, zeroExtend_memAddr]
    rw [Effects.All_require_read_access]
    cases h : Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m d) w.bytes with
    | none => simp [Effects.All]
    | some i =>
      simp only [kpick_all, Option.some.injEq, exists_eq_left']
      refine Pick.all_congr fun a => ?_
      simp only [Effects.All_require_write_access,
        Effects.All]
      rfl

/-- The state after Intel's `A` at width `w` of `y` into memory at `addr`, which held `x`. -/
def aluMemPost (A : Alu) (w : Width) (addr : BitVec 64) (y x : BitVec w.bits) (σ : St) (nip : BitVec 64) (a : Bool) :
    St :=
  let c := σ.rflags.getLsbD 0
  { σ with
    mem := σ.mem.storeBytes addr (wbytes w.bytes (A.res c x y))
    rflags := aluFlags σ.rflags (A.res c x y) (A.cf c x y) (A.af c x y a) (A.of c x y)
    rip := nip, nextIp := nip, branchTaken := false, defaultErrorCode := 0 }

/-- What `op m, r` does once memory has been read, at width `w`. -/
def aluMemTailW (A : Alu) (w : Width) (seg : Segment) (addr nip : BitVec 64) (src2 src1 : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  let r ← A.instr (w.bits : Int) src1 src2
  Logical_Mem_Write seg ⟨64, addr⟩ r
  unless (← Branch_Taken) do RIP_write (← Next_IP)

theorem aluMemTailW_run (A : Alu) (w : Width) (σ : St) (h : Inv σ) (dmem : Mem 64) (hm : σ.mem = dmem)
    (hlow : ∀ a, a ∈ dmem → Low a) (seg : Segment) (hseg : NullData seg)
    (addr nip : BitVec 64) (y : BitVec w.bits) (i : Int) (hload : Mem.loadInt dmem addr w.bytes = some i) :
    ((aluMemTailW A w seg addr nip ⟨w.bits, y⟩ ⟨w.bits, BitVec.ofInt w.bits i⟩).run (resetStep σ)).Picks A.afU
      fun a => ((), aluMemPost A w addr y (BitVec.ofInt w.bits i) σ nip a) := by
  have hσ := Inv_resetStep σ h
  have h8 : 8 ≤ w.bits := by cases w <;> decide
  simp only [aluMemTailW, run_bind, run_Next_IP_write, Outcome.bind, A.run _ h8, pick_bind]
  refine Outcome.picks_pick _ fun a => ?_
  generalize hτ : ({ resetStep σ with rflags := _, nextIp := nip } : St) = τ
  have hτi : Inv τ := by
    subst hτ; exact hσ.congr rfl (by simp only [aluFlags, setStatus_ac])
  have hτm : τ.mem = dmem := by subst hτ; exact hm
  refine (Logical_Mem_Write_det_w w τ hτi dmem hτm hlow seg hseg addr i hload _).bind_det ?_
  subst hτ
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

theorem aluMem_rel (A : Alu) (w : Width) (addr : BitVec 64) (y x : BitVec w.bits) (s : MachineData) (σ : St)
    (pc pc' : Int64) (hinv : Inv σ) (hrel : Rel ⟨s, pc'⟩ σ) (i : Int)
    (hload : Mem.loadInt s.dmem addr w.bytes = some i) (a : Bool) :
    Inv (aluMemPost A w addr y x σ pc.toBitVec a) ∧
      Rel (aluMemK A w addr y x s pc a) (aluMemPost A w addr y x σ pc.toBitVec a) := by
  have hc : _ = s.status.cf := hrel.cf
  constructor
  · exact hinv.congr rfl (by simp only [aluMemPost, aluFlags]; rw [setStatus_ac])
  · obtain ⟨hg, hz, hfl, hdf, _, hm, hlow⟩ := id hrel
    have hmem : (aluMemPost A w addr y x σ pc.toBitVec a).mem = (aluMemK A w addr y x s pc a).data.dmem := by
      simp only [aluMemPost, aluMemK, Mem.storeInt, hm, wbytes_eq_w, hc]
    refine { hrel with flags := ?_, df := ?_, pc := rfl, mem := hmem, memLow := ?_ }
    · simp only [aluMemK, aluMemPost, hc]
      exact flagsOf_aluFlags _ _ _ _ _
    · simp only [aluMemPost, aluFlags]; rw [setStatus_df]; exact hdf
    · rw [← hmem]
      simp only [aluMemPost]
      rw [hm]
      exact low_storeBytes s.dmem hlow addr w.bytes i hload _ (by simp [wbytes])

/-- `rexflag` for an encoding of either address size (`Enc.decodeA`). -/
theorem rexflagA (e : Enc) (pc : BitVec 64) (ds : Segment) :
    Logic.or (Logic.or (Logic.or (e.decodeA pc ds).context.rex_prefix_present (e.decodeA pc ds).context.rex2_prefix_present)
      (e.decodeA pc ds).context.vex_prefix_present) (e.decodeA pc ds).context.evex_prefix_present =
    e.rex :=
  rexflag e pc ds

/-- An encoding with a `67` exactly at address size `aw` (`AddrW`) has address size `aw`. -/
theorem Enc.addressSize_eq (e : Enc) {aw : Width} (haw : AddrW aw) (hasz : e.fields.asz = (aw == .W32)) :
    e.addressSize = aw.bits := by
  rcases haw with rfl | rfl <;> simp only [Enc.addressSize, hasz] <;> rfl

/-- The spec's `op r/m, r` (`base+1 /r`) memory form at a wide width `w`, up to the memory read. -/
theorem ALU_MEMv_GPRv_step_w (A : Alu) (w : Width) (s : Reg64) (σ : St) (h : Inv σ) (pc : BitVec 64) (e : Enc)
    (md rm : Nat) (hmodrm : e.fields.modrm = some (md, s.num % 8, rm)) (hrexR : e.fields.rexR = s.num / 8)
    (ho : e.operandSize = w.bits) (addr nip : BitVec 64)
    {aw : Width} (haw : AddrW aw) (hasz : e.fields.asz = (aw == .W32))
    {u : Bool} (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (A.op.mrv.run (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ (w.bits : Int) .Memory_Read_Modify_Write).run (resetStep σ)).bind fun r =>
          (aluMemTailW A w seg addr nip ⟨w.bits, (σ.gpr s.fin).setWidth w.bits⟩ r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hlma := h.longMode.2; have hcs := h.cs64
  have hd_as : (e.decodeA pc σ.ds).address_size = aw.bits := e.addressSize_eq haw hasz
  have hd_os : (e.decodeA pc σ.ds).operand_size = w.bits := by simp [Enc.decodeA, Enc.decode, ho]
  have hd_mod : (e.decodeA pc σ.ds).mod = Isa.bv 2 md := by simp only [Enc.decodeA, Enc.decode, hmodrm, Option.getD_some]
  have hd_rm : (e.decodeA pc σ.ds).rm = Isa.bv 3 rm := by simp only [Enc.decodeA, Enc.decode, hmodrm, Option.getD_some]
  have hd_ip : (e.decodeA pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  have hd_reg : (e.decodeA pc σ.ds).context.rex_r4 ++ (e.decodeA pc σ.ds).context.rex_r3 ++ (e.decodeA pc σ.ds).reg = idx s := by
    simp only [Enc.decodeA, Enc.contextA, Enc.decode, Enc.context, hmodrm, hrexR, Option.getD_some, idx_bits]
  rw [A.f_mrv]
  simp only [step, aluMR, hd_as, hd_os, hd_mod, hd_rm, hd_ip, hd_reg]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hH]
  rw [Read_GPR_run (resetStep σ) hlma hcs]
  simp only [Outcome.bind, slice_low, Outcome.bind_assoc, aluMemTailW, run_bind]
  rfl

/-- A memory operand's SIB and displacement bytes are at most five, and its displacement has a value. -/
theorem memFields_tail (val : Val) (wide : Bool) (m : AddrExpr) (mod rm b x : Nat) (tail : List UInt8)
    (h : memFields val wide m = some (mod, rm, b, x, tail)) : tail.length ≤ 5 ∧ ∃ d, val m.disp = some d := by
  obtain ⟨base, idx, disp⟩ := m
  simp only [memFields] at h
  cases hv : val disp
  · simp [hv] at h
  rename_i d
  refine ⟨?_, d, rfl⟩
  have hd : ∀ nb, (dispFields nb wide d.toInt).2.length ≤ 4 := by
    intro nb; unfold dispFields; (repeat' split) <;> simp [leBytes]
  simp only [hv] at h
  by_cases hf : fitsSigned 32 d.toInt = true <;> simp [hf, guard, failure] at h
  rcases base with _ | bb | _
  · have := (noBaseFields_spec _ _ mod rm b x tail h).2.2.2.2; omega
  · rcases idx with _ | ⟨i, sc⟩
    · have := hd bb.num
      by_cases h4 : bb.num % 8 = 4 <;> simp [h4] at h <;> obtain ⟨-, -, -, -, rfl⟩ := h <;> simp <;> omega
    · have := hd bb.num
      by_cases hi' : (i != Reg64.rsp) = true
      · simp only [hi', ite_true] at h
        simp at h
        obtain ⟨-, -, -, -, rfl⟩ := h; simp; omega
      · simp [hi'] at h
  · rcases idx with _ | _ <;> simp at h
    obtain ⟨-, -, -, -, rfl⟩ := h; simp [leBytes]

/-- A place in `ModRM.reg`: a register or a `/digit`. -/
def Place.InReg : Place → Prop
  | .reg .. | .digit _ => True
  | _ => False

/-- What a `ModRM.reg` place sets: the `reg` field, `REX.R`, and whether it needs or forbids a REX
prefix. -/
def Place.regBits : Place → Nat × Nat × Bool × Bool
  | .reg n need no => (n % 8, n / 8, need, no)
  | .digit n => (n, 0, false, false)
  | _ => (0, 0, false, false)

theorem Place.ofReg_inReg {w} (r : Reg w) : (Place.ofReg r).InReg := by
  simp only [Place.ofReg]; trivial

@[simp] theorem Place.regBits_ofReg {w} (r : Reg w) :
    (Place.ofReg r).regBits = ((regNum r).1 % 8, (regNum r).1 / 8, (regNum r).2.1, (regNum r).2.2) := rfl

@[simp] theorem regNum_low_fst {w} (r : Reg64) : (regNum (Reg.low r w)).1 = r.num := by
  cases w <;> rfl

theorem FormName.opcodeBytes_length (f : FormName) : f.opcodeBytes.length ≤ 3 := by
  simp only [FormName.opcodeBytes, List.length_append, List.length_singleton]
  cases f.encoding.map <;> simp [escOf]

/-- What the encoder gives for a row with a memory operand: a `ModRM.reg` place `q` (a register or
a `/digit`), the memory operand `m` in `ModRM.r/m`, and immediate bytes `ib` (possibly none), with
an address-size prefix `67` if `a`. Every memory form's encoder inversion is this lemma at its row
(`encode_mem_row` without the `67`). -/
theorem encode_mem_rowA (val : Val) (wide : Bool) (r : Row) (op : List UInt8) (o W a : Bool)
    (hbase : r.base = { opcode := op, osz := o, rexW := W, asz := a })
    (hop : op.length ≤ 3) (q : Place) (hq : q.InReg) (m : AddrExpr) (ib : List UInt8)
    (hlen : a.toNat + o.toNat + ib.length ≤ 5)
    (hp : r.places = [q, .rmMem m] ∧ ib = [] ∨ r.places = [q, .rmMem m, .imm ib])
    (e : Enc) (he : r.encode val wide = some e) :
    e.form = r.form ∧ e.operandSize = r.operandSize ∧ (∃ y, e.fields.rex? = some y) ∧
    ∃ md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields = { opcode := op, osz := o, rexW := W, modrm := some (md, q.regBits.1, rm),
                   rexR := q.regBits.2.1, rexB := b, rexX := x, needRex := q.regBits.2.2.1,
                   noRex := q.regBits.2.2.2, tail, imm := ib, asz := a } ∧
      ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ ib ∧ e.bytes.length ≤ 15 := by
  simp only [Row.encode, hbase] at he
  cases hm : memFields val wide m with
  | none =>
    cases q <;> simp only [Place.InReg] at hq <;>
      rcases hp with ⟨hp, rfl⟩ | hp <;> simp [hp, List.foldlM, Place.apply, hm] at he
  | some f =>
    obtain ⟨md, rm, b, x, tail⟩ := f
    have ht := (memFields_tail val wide m md rm b x tail hm).1
    generalize hg : q.regBits = g
    obtain ⟨reg, R, need, no⟩ := g
    cases q <;> simp only [Place.InReg] at hq <;>
      rcases hp with ⟨hp, rfl⟩ | hp <;>
      simp only [hp, List.foldlM, Place.apply, hm, bind, Option.bind, pure, Option.getD_some, Option.getD_none,
        Fields.finish] at he <;>
      split at he <;> rename_i rex hrex <;> (try simp at he) <;> subst he <;>
      refine ⟨rfl, rfl, ⟨rex, by simpa using hrex⟩, md, rm, b, x, tail, rfl, by simp_all [Place.regBits],
        (if a then [0x67] else []) ++ (if o then [0x66] else []) ++
          (rex.toList ++ (op ++ [UInt8.ofNat (64 * md + 8 * reg + rm)])), by simp [Fields.pre]; omega,
        by simp_all [Place.regBits, Fields.pre], ?_⟩ <;>
      rcases rex with _ | _ <;> cases a <;> cases o <;> simp [Fields.pre] at hlen ⊢ <;> omega

/-- What the encoder gives for a row with a memory operand and no `67`: `encode_mem_rowA`. -/
theorem encode_mem_row (val : Val) (wide : Bool) (r : Row) (op : List UInt8) (o W : Bool)
    (hbase : r.base = { opcode := op, osz := o, rexW := W }) (hop : op.length ≤ 3)
    (q : Place) (hq : q.InReg) (m : AddrExpr) (ib : List UInt8) (hib : ib.length ≤ 4)
    (hp : r.places = [q, .rmMem m] ∧ ib = [] ∨ r.places = [q, .rmMem m, .imm ib])
    (e : Enc) (he : r.encode val wide = some e) :
    e.form = r.form ∧ e.operandSize = r.operandSize ∧ (∃ y, e.fields.rex? = some y) ∧
    ∃ md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields = { opcode := op, osz := o, rexW := W, modrm := some (md, q.regBits.1, rm),
                   rexR := q.regBits.2.1, rexB := b, rexX := x, needRex := q.regBits.2.2.1,
                   noRex := q.regBits.2.2.2, tail, imm := ib } ∧
      ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ ib ∧ e.bytes.length ≤ 15 :=
  encode_mem_rowA val wide r op o W false hbase hop q hq m ib (by cases o <;> simp <;> omega) hp e he

/-- `encode_mem_rowA`'s bound on the prefixes, for a row without an immediate. -/
theorem pre_len_le (a o : Bool) : a.toNat + o.toNat + ([] : List UInt8).length ≤ 5 := by
  cases a <;> cases o <;> decide

/-- The REX facts the byte-register reads need, from the fields. -/
theorem Enc.rex_of_fields (e : Enc) (y : Option UInt8) (h : e.fields.rex? = some y) :
    (e.fields.needRex → e.rex = true) ∧ (e.fields.noRex → e.rex = false) := by
  obtain ⟨h1, -, -, h4⟩ := rex_facts _ y h
  simp only [Enc.rex, h, Option.getD_some]
  exact ⟨fun hh => h1 hh, fun hh => by simpa using h4 hh⟩

/-- A row without a `67` (`Row.Ok`) is unchanged by `Row.withAsz false`. -/
theorem Row.withAsz_false_of_ok {r : Row} (h : r.Ok) : r.withAsz false = r := by
  have ha := h.asz
  cases r with
  | mk base places form os =>
    cases base
    simp only at ha
    subst ha
    rfl

/-- The rows of `A dst, src` at address size `aw`: those at 64 bits, with a `67` at 32. -/
theorem alu_rows_aw (A : Alu) {aw : Width} (haw : AddrW aw) (w : Width) (dst : Dst w) (src : Operand w) (val : Val)
    (r : Row) (hr : r ∈ rows (.regular aw w (A.kop dst src)) val) :
    r ∈ (aluRows A.op val w dst src).map (·.withAsz (aw == .W32)) := by
  rcases haw with rfl | rfl
  · rw [((A.encoder32 w) dst src val).1, ((A.encoder w) dst src val).1] at hr
    unfold rows32 at hr
    split at hr
    · exact hr
    · cases hr
  · have hok := rows_ok64_regular w (A.kop dst src) val (A.kop_vex dst src) r hr
    rw [((A.encoder w) dst src val).1] at hr
    exact List.mem_map.mpr ⟨r, hr, Row.withAsz_false_of_ok hok⟩

theorem encode_alu_mr (A : Alu) {aw : Width} (haw : AddrW aw) (w : Width) (hw : Wide w) (m : AddrExpr) (s : Reg64) (choice : Nat) (val : Val)
    (e : Enc) (he : encode (.regular aw w (A.kop (.mem m) (.regOrMem (.reg (.low s w))))) choice val = some e) :
    e.form = A.op.mrv ∧ e.operandSize = w.bits ∧ e.fields.asz = (aw == .W32) ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, s.num % 8, rm) ∧ e.fields.rexR = s.num / 8 ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ [] ∧
      e.bytes.length ≤ 15 := by
  obtain ⟨r, hr, wide, he⟩ := mem_encodings (mem_of_encode he)
  have hr := alu_rows_aw A haw w _ _ val r hr
  generalize (aw == .W32) = a at hr ⊢
  simp only [aluRows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
  subst hr
  have h8 : (w == .W8) = false := by cases w <;> first | exact absurd hw id | rfl
  obtain ⟨hf, ho, -, md, rm, b, x, tail, hm, hfl, pre, hpre, hb, h15⟩ :=
    encode_mem_rowA val wide _ _ _ _ a rfl (FormName.opcodeBytes_length _) _ (Place.ofReg_inReg (Reg.low s w)) m [] (pre_len_le _ _)
      (Or.inl ⟨by simp [Row.withAsz, row, formRow, h8, FormName.digits, Alu.encoding, aluEnc], rfl⟩) e he
  simp only [Place.regBits_ofReg, regNum_low_fst] at hfl
  refine ⟨by simp [hf, Row.withAsz, row, formRow, h8], ?_, by simp [hfl], wide, md, rm, b, x, tail, hm, by simp [hfl], by simp [hfl], by simp [hfl],
    by simp [hfl], pre, hpre, hb, h15⟩
  rw [ho]; cases w <;> first | exact absurd hw id | simp [Row.withAsz, row, formRow, Alu.encoding, aluEnc, FormEncoding.sizeFor, Width.beq_eq]

/-- The spec's step for an encoding of `op m, r` at a wide width, up to the memory read: the
displacement has a value `d`, and the spec reads Kraken's address. -/
theorem alu_mr_step (A : Alu) {aw : Width} (haw : AddrW aw) (w : Width) (hw : Wide w) (m : AddrExpr) (s : Reg64) (choice : Nat) (val : Val)
    (e : Enc) (he : encode (.regular aw w (A.kop (.mem m) (.regOrMem (.reg (.low s w))))) choice val = some e)
    (s₀ : MachineData) (p : Std.Rco Int64) (σ : St) (hinv : Inv σ) (hrel : Rel ⟨s₀, p.lower⟩ σ)
    (hplaced : Placed e p σ) :
    ∃ d, val m.disp = some d ∧ ∃ seg : Segment, NullData seg ∧
      Sdm.runAtA e p.lower.toBitVec σ =
        ((Logical_Mem_Read seg ⟨64, memAddrA aw s₀.regs.get64 p.upper.toBitVec m d⟩ (w.bits : Int)
          .Memory_Read_Modify_Write).run (resetStep σ)).bind fun r =>
          (aluMemTailW A w seg (memAddrA aw s₀.regs.get64 p.upper.toBitVec m d) p.upper.toBitVec
            ⟨w.bits, (σ.gpr s.fin).setWidth w.bits⟩ r.1).run r.2 := by
  obtain ⟨hform, ho, hasz, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_alu_mr A haw w hw m s choice val e he
  obtain ⟨d, hd, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel val wide 1 m md rm b x tail (by rw [memFieldsN_one]; exact hm) hB hX aw haw
    pre [] hbytes h15
  refine ⟨d, hd, ?_⟩
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  simp only [Sdm.runAtA, hform]
  exact ALU_MEMv_GPRv_step_w A w s σ hinv p.lower.toBitVec e _ _ hrm hR ho _ _ haw hasz hEA

/-- Kraken's `op m, r` at 16, 32 or 64 bits matches Intel's spec, for every memory operand an
assembler accepts. -/
theorem alu_mr_matches (A : Alu) {aw : Width} (haw : AddrW aw) (w : Width) (hw : Wide w) (m : AddrExpr) (s : Reg64) :
    MatchesSDM (.regular aw w (A.kop (.mem m) (.regOrMem (.reg (.low s w))))) := by
  refine matches_of_memA _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => MemStepG.ofPicks ?_
  obtain ⟨d, hd, seg, hseg, hstep⟩ := alu_mr_step A haw w hw m s choice _ e he s₀ p σ hinv hrel hplaced
  have ha : (σ.gpr s.fin).setWidth w.bits = s₀.regs.get (.low s w) := by rw [Reg64s.get_low, hrel.gpr]
  rw [ha] at hstep
  exact ⟨_, w, seg, _, _, _, _, _, _, Inv_resetStep σ hinv, Rel_resetStep _ σ hrel, hseg, by decide, hstep, interp_alu_mr A aw m (.low s w) s₀ p d hd, fun i hload =>
    have hr := aluMem_rel A w _ _ (BitVec.ofInt w.bits i) s₀ σ p.upper _ hinv hrel i hload
    ⟨aluMemTailW_run A w σ hinv s₀.dmem hrel.mem hrel.memLow seg hseg _ _ _ i hload,
      fun a => ⟨(hr a).1, rfl, (hr a).2⟩⟩⟩

theorem encode_alu_mr8 (A : Alu) {aw : Width} (haw : AddrW aw) (m : AddrExpr) (s : Reg .W8) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular aw .W8 (A.kop (.mem m) (.regOrMem (.reg s)))) choice val = some e) :
    e.form = A.op.mr8 ∧ ((regNum s).2.1 → e.rex = true) ∧ ((regNum s).2.2 → e.rex = false) ∧
      e.fields.asz = (aw == .W32) ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, (regNum s).1 % 8, rm) ∧ e.fields.rexR = (regNum s).1 / 8 ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ [] ∧
      e.bytes.length ≤ 15 := by
  obtain ⟨r, hr, wide, he⟩ := mem_encodings (mem_of_encode he)
  have hr := alu_rows_aw A haw .W8 _ _ val r hr
  generalize (aw == .W32) = a at hr ⊢
  simp only [aluRows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
  subst hr
  have h8 : (Width.W8 == .W8) = true := rfl
  obtain ⟨hf, -, ⟨y, hy⟩, md, rm, b, x, tail, hm, hfl, pre, hpre, hb, h15⟩ :=
    encode_mem_rowA val wide _ _ _ _ a rfl (FormName.opcodeBytes_length _) _ (Place.ofReg_inReg s) m [] (pre_len_le _ _)
      (Or.inl ⟨by simp [Row.withAsz, row, formRow, h8, FormName.digits, Alu.encoding, aluEnc], rfl⟩) e he
  obtain ⟨h1, h2⟩ := Enc.rex_of_fields e y hy
  simp only [hfl, Place.regBits_ofReg] at h1 h2
  refine ⟨by simp [hf, Row.withAsz, row, formRow, h8], h1, h2, by simp [hfl], wide, md, rm, b, x, tail, hm, by simp [hfl], by simp [hfl], by simp [hfl],
    by simp [hfl], pre, hpre, hb, h15⟩

/-- The spec's `op r/m8, r8` (`base /r`) memory form, up to the memory read. -/
theorem ALU_MEMb_GPR8_step (A : Alu) (s : Reg .W8) (σ : St) (h : Inv σ) (regs : Reg64s)
    (hg : ∀ q : Reg64, σ.gpr q.fin = regs.get64 q) (pc : BitVec 64) (e : Enc)
    (md rm : Nat) (hmodrm : e.fields.modrm = some (md, (regNum s).1 % 8, rm)) (hrexR : e.fields.rexR = (regNum s).1 / 8)
    (hs1 : (regNum s).2.1 → e.rex = true)
    (hs2 : (regNum s).2.2 → e.rex = false) (addr nip : BitVec 64)
    {aw : Width} (haw : AddrW aw) (hasz : e.fields.asz = (aw == .W32))
    {u : Bool} (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (A.op.mr8.run (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ ((Width.W8.bits : Nat) : Int) .Memory_Read_Modify_Write).run
          (resetStep σ)).bind fun r => (aluMemTailW A .W8 seg addr nip ⟨8, regs.get s⟩ r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hlma := h.longMode.2; have hcs := h.cs64
  have hd_as : (e.decodeA pc σ.ds).address_size = aw.bits := e.addressSize_eq haw hasz
  have hd_mod : (e.decodeA pc σ.ds).mod = Isa.bv 2 md := by simp only [Enc.decodeA, Enc.decode, hmodrm, Option.getD_some]
  have hd_rm : (e.decodeA pc σ.ds).rm = Isa.bv 3 rm := by simp only [Enc.decodeA, Enc.decode, hmodrm, Option.getD_some]
  have hd_ip : (e.decodeA pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  have hd_reg : (e.decodeA pc σ.ds).context.rex_r4 ++ (e.decodeA pc σ.ds).context.rex_r3 ++ (e.decodeA pc σ.ds).reg =
      (Isa.bv 1 0 ++ Isa.bv 1 ((regNum s).1 / 8)) ++ Isa.bv 3 ((regNum s).1 % 8) := by
    simp only [Enc.decodeA, Enc.contextA, Enc.decode, Enc.context, hmodrm, hrexR, Option.getD_some]
  have hg' : ∀ q : Reg64, (resetStep σ).gpr q.fin = regs.get64 q := hg
  rw [A.f_mr8]
  simp only [step, aluMR8, hd_as, hd_mod, hd_rm, hd_ip, hd_reg, rexflagA]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hH]
  rw [Read_GPR8_run (resetStep σ) hlma hcs s _ hs1 hs2 regs hg']
  simp only [Outcome.bind, Outcome.bind_assoc, aluMemTailW, run_bind]
  rfl

/-- The spec's step for an encoding of `op m, r8`, up to the memory read. -/
theorem alu_mr8_step (A : Alu) {aw : Width} (haw : AddrW aw) (m : AddrExpr) (s : Reg .W8) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular aw .W8 (A.kop (.mem m) (.regOrMem (.reg s)))) choice val = some e)
    (s₀ : MachineData) (p : Std.Rco Int64) (σ : St) (hinv : Inv σ) (hrel : Rel ⟨s₀, p.lower⟩ σ)
    (hplaced : Placed e p σ) :
    ∃ d, val m.disp = some d ∧ ∃ seg : Segment, NullData seg ∧
      Sdm.runAtA e p.lower.toBitVec σ =
        ((Logical_Mem_Read seg ⟨64, memAddrA aw s₀.regs.get64 p.upper.toBitVec m d⟩ ((Width.W8.bits : Nat) : Int)
          .Memory_Read_Modify_Write).run (resetStep σ)).bind fun r =>
          (aluMemTailW A .W8 seg (memAddrA aw s₀.regs.get64 p.upper.toBitVec m d) p.upper.toBitVec
            ⟨8, s₀.regs.get s⟩ r.1).run r.2 := by
  obtain ⟨hform, hs1, hs2, hasz, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_alu_mr8 A haw m s choice val e he
  obtain ⟨d, hd, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel val wide 1 m md rm b x tail (by rw [memFieldsN_one]; exact hm) hB hX aw haw
    pre [] hbytes h15
  refine ⟨d, hd, ?_⟩
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  simp only [Sdm.runAtA, hform]
  exact ALU_MEMb_GPR8_step A s σ hinv s₀.regs hrel.gpr p.lower.toBitVec e _ _ hrm hR hs1 hs2 _ _ haw hasz hEA

/-- Kraken's 8-bit `op m, r8` matches Intel's spec, for every 8-bit register and memory operand an
assembler accepts. -/
theorem alu_mr8_matches (A : Alu) {aw : Width} (haw : AddrW aw) (m : AddrExpr) (s : Reg .W8) :
    MatchesSDM (.regular aw .W8 (A.kop (.mem m) (.regOrMem (.reg s)))) := by
  refine matches_of_memA _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => MemStepG.ofPicks ?_
  obtain ⟨d, hd, seg, hseg, hstep⟩ := alu_mr8_step A haw m s choice _ e he s₀ p σ hinv hrel hplaced
  exact ⟨_, .W8, seg, _, _, _, _, _, _, Inv_resetStep σ hinv, Rel_resetStep _ σ hrel, hseg, by decide, hstep, interp_alu_mr A aw m s s₀ p d hd, fun i hload =>
    have hr := aluMem_rel A .W8 _ _ (BitVec.ofInt 8 i) s₀ σ p.upper _ hinv hrel i hload
    ⟨aluMemTailW_run A .W8 σ hinv s₀.dmem hrel.mem hrel.memLow seg hseg _ _ _ i hload,
      fun a => ⟨(hr a).1, rfl, (hr a).2⟩⟩⟩

theorem immFields_w8 (v : Int64) (short : Option (List UInt8)) (full : List UInt8)
    (h : immFields .W8 v = some (short, full)) :
    immOk .W8 (some v) = true ∧ full = leBytes 1 (v.toBitVec.setWidth 8).toNat := by
  unfold immFields at h; simp only [immOk]
  rw [show (Width.W8 == Width.W64) = false from rfl] at h ⊢
  simp only [Bool.false_eq_true, ite_false, guard, bind, Option.bind] at h ⊢
  split at h <;> simp_all [BitVec.truncate, Width.bytes, Width.bits]

theorem encode_alu_mi (A : Alu) {aw : Width} (haw : AddrW aw) (w : Width) (m : AddrExpr) (c : ConstExpr) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular aw w (A.kop (.mem m) (.imm c))) choice val = some e) :
    ∃ v, val c = some v ∧ immOk w (some v) = true ∧ e.operandSize = w.bits ∧ e.fields.asz = (aw == .W32) ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, A.digit, rm) ∧ e.fields.rexB = b ∧ e.fields.rexX = x ∧
      ∃ pre ib : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ ib ∧ e.bytes.length ≤ 15 ∧
        ((e.form = A.op.mivb ∧ Wide w ∧ ib = leBytes 1 (v.toBitVec.setWidth w.bits).toNat ∧
            ((v.toBitVec.setWidth w.bits).setWidth 8).signExtend w.bits = v.toBitVec.setWidth w.bits) ∨
         (e.form = A.op.mivz ∧ Wide w ∧ ib = leBytes (min w.bytes 4) (v.toBitVec.setWidth w.bits).toNat) ∨
         (e.form = A.op.mi8 ∧ w = .W8 ∧ ib = leBytes 1 (v.toBitVec.setWidth w.bits).toNat)) := by
  obtain ⟨r, hr, wide, he⟩ := mem_encodings (mem_of_encode he)
  have hr' := alu_rows_aw A haw w _ _ val r hr
  clear hr
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
  generalize (aw == .W32) = a at he ⊢
  unfold aluRows at hr
  cases hvc : val c with
  | none => simp [hvc] at hr
  | some v =>
  cases hi : immFields w v with
  | none => simp [hvc, hi] at hr
  | some sf =>
  obtain ⟨short, full⟩ := sf
  simp only [hvc, hi, Option.bind_some] at hr
  refine ⟨v, rfl, ?_⟩
  have key : ∀ (f : FormName) (ib : List UInt8), f.encoding.modrm = some (some A.digit) →
      a.toNat + ((w == .W16) || f.encoding.mandatoryPrefix == some 0x66).toNat + ib.length ≤ 5 →
      ((row w f [.ofRm (RegOrMem.mem (w := w) m), .imm ib]).withAsz a).encode val wide = some e →
      e.form = f ∧ e.operandSize = (row w f [.ofRm (RegOrMem.mem (w := w) m), .imm ib]).operandSize ∧
      e.fields.asz = a ∧ ∃ md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
        e.fields.modrm = some (md, A.digit, rm) ∧ e.fields.rexB = b ∧ e.fields.rexX = x ∧
        ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ ib ∧ e.bytes.length ≤ 15 := by
    intro f ib hf hib he
    obtain ⟨hf', ho, -, md, rm, b, x, tail, hm, hfl, pre, hpre, hb, h15⟩ :=
      encode_mem_rowA val wide _ _ ((w == .W16) || f.encoding.mandatoryPrefix == some 0x66) _ a rfl
        (FormName.opcodeBytes_length _) (.digit A.digit) trivial m ib hib
        (Or.inr (by simp [Row.withAsz, row, formRow, FormName.digits, hf, Place.ofRm])) e he
    exact ⟨hf', ho, by simp [hfl], md, rm, b, x, tail, hm, by simp [hfl, Place.regBits], by simp [hfl], by simp [hfl], pre,
      hpre, hb, h15⟩
  cases w
  case W8 =>
    obtain ⟨hok, hfull⟩ := immFields_w8 v short full hi
    simp (config := {decide := true}) only [ite_true, isMem, List.mem_append, List.mem_singleton,
      List.not_mem_nil, or_false] at hr
    subst hr
    obtain ⟨hf, ho, hasz, md, rm, b, x, tail, hm, hrm, hB, hX, pre, hpre, hb, h15⟩ :=
      key _ full (by simp [Alu.encoding, aluEnc]) (by cases a <;> simp [hfull, leBytes, Width.beq_eq, Alu.encoding, aluEnc]) he
    refine ⟨hok, by rw [ho]; simp [row, formRow, Alu.encoding, aluEnc, FormEncoding.sizeFor, Width.beq_eq],
      hasz, wide, md, rm, b, x, tail, hm, hrm, hB, hX, pre, full, hpre, hb, h15, Or.inr (Or.inr ⟨hf, rfl, hfull⟩)⟩
  all_goals
    obtain ⟨hok, hfull, hshort⟩ := immFields_spec _ (by trivial) v short full hi
    simp (config := {decide := true}) only [ite_false, isMem, List.mem_append, List.mem_map,
      Option.mem_toList, List.mem_singleton, List.not_mem_nil, or_false] at hr
    rcases hr with ⟨s, hs, rfl⟩ | rfl
    · obtain ⟨rfl, hse⟩ := hshort s hs
      obtain ⟨hf, ho, hasz, md, rm, b, x, tail, hm, hrm, hB, hX, pre, hpre, hb, h15⟩ :=
        key _ _ (by simp [Alu.encoding, aluEnc]) (by cases a <;> simp [leBytes, Width.beq_eq, Alu.encoding, aluEnc]) he
      refine ⟨hok, by rw [ho]; simp [row, formRow, Alu.encoding, aluEnc, FormEncoding.sizeFor, Width.beq_eq],
        hasz, wide, md, rm, b, x, tail, hm, hrm, hB, hX, pre, _, hpre, hb, h15, Or.inl ⟨hf, trivial, rfl, hse⟩⟩
    · obtain ⟨hf, ho, hasz, md, rm, b, x, tail, hm, hrm, hB, hX, pre, hpre, hb, h15⟩ :=
        key _ full (by simp [Alu.encoding, aluEnc]) (by cases a <;> simp [hfull, leBytes, Width.beq_eq, Alu.encoding, aluEnc]) he
      refine ⟨hok, by rw [ho]; simp [row, formRow, Alu.encoding, aluEnc, FormEncoding.sizeFor, Width.beq_eq],
        hasz, wide, md, rm, b, x, tail, hm, hrm, hB, hX, pre, full, hpre, hb, h15, Or.inr (Or.inl ⟨hf, trivial, hfull⟩)⟩

/-- Kraken's `op m, imm` at width `w`, where the constant has value `v`: the load at `memAddr` must
succeed, and then memory gets the result. -/
theorem interp_alu_mi [Labels] (A : Alu) (aw : Width) (w : Width) (m : AddrExpr) (c : ConstExpr) (st : MachineData)
    (p : Std.Rco Int64) (d : Int64) (hd : m.disp.value p = some d) {v : Int64} (hv : c.value p = some v) (post : MachineState → Prop) :
    (Kraken.run (.regular aw w (A.kop (.mem m) (.imm c))) st p).All post ↔
    ∃ i, Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m d) w.bytes = some i ∧
      Pick.all A.afU (fun a => post (aluMemK A w (memAddrA aw st.regs.get64 p.upper.toBitVec m d)
        (v.toBitVec.truncate w.bits) (BitVec.ofInt w.bits i) st p.upper a)) := by
  rw [← interp!_of_value hv]
  simp only [Kraken.run, Instr.interp, Alu.interp, readPair, Operand.interp, Effects.All]
  cases A.dstFirst <;> simp only [ite_true, Bool.false_eq_true, ite_false]
  · simp only [RegOrMem.interp, MachineData.load, MachineData.set, MachineData.store]
    simp only [interp_addrA hd, zeroExtend_memAddr]
    rw [Effects.All_require_read_access]
    cases h : Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m d) w.bytes with
    | none => simp [Effects.All]
    | some i =>
      simp only [kpick_all, Option.some.injEq, exists_eq_left']
      refine Pick.all_congr fun a => ?_
      simp only [Effects.All_require_write_access,
        Effects.All]
      rfl
  · simp only [RegOrMem.interp, MachineData.load, MachineData.set, MachineData.store]
    simp only [interp_addrA hd, zeroExtend_memAddr]
    rw [Effects.All_require_read_access]
    cases h : Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m d) w.bytes with
    | none => simp [Effects.All]
    | some i =>
      simp only [Option.some.injEq, exists_eq_left', kpick_all]
      refine Pick.all_congr fun a => ?_
      simp only [Effects.All_require_write_access,
        Effects.All]
      rfl

/-- The decoder outputs every memory form with an immediate uses. -/
theorem mi_decode (e : Enc) (pc : BitVec 64) (ds : Segment) (md g rm : Nat) (hmodrm : e.fields.modrm = some (md, g, rm))
    (w : Width) (ho : e.operandSize = w.bits) :
    (e.decode pc ds).address_size = 64 ∧ (e.decode pc ds).operand_size = w.bits ∧ (e.decode pc ds).mod = Isa.bv 2 md ∧
    (e.decode pc ds).rm = Isa.bv 3 rm ∧ (e.decode pc ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := by
  refine ⟨rfl, by simp [Enc.decode, ho], ?_, ?_, rfl⟩ <;> simp only [Enc.decode, hmodrm, Option.getD_some]

/-- `mi_decode` for an encoding of either address size (`Enc.decodeA`): `aw` bits, with a `67`
exactly at 32. -/
theorem mi_decodeA (e : Enc) (pc : BitVec 64) (ds : Segment) (md g rm : Nat)
    (hmodrm : e.fields.modrm = some (md, g, rm)) (w : Width) (ho : e.operandSize = w.bits) {aw : Width}
    (haw : AddrW aw) (hasz : e.fields.asz = (aw == .W32)) :
    (e.decodeA pc ds).address_size = aw.bits ∧ (e.decodeA pc ds).operand_size = w.bits ∧
    (e.decodeA pc ds).mod = Isa.bv 2 md ∧ (e.decodeA pc ds).rm = Isa.bv 3 rm ∧
    (e.decodeA pc ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ :=
  have h := mi_decode e pc ds md g rm hmodrm w ho
  ⟨e.addressSize_eq haw hasz, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- The spec's `op r/m, imm8` (`83 /digit ib`) memory form, up to the memory read. -/
theorem ALU_MEMv_IMMb_step (A : Alu) (w : Width) (σ : St) (pc : BitVec 64) (e : Enc) (md rm : Nat)
    (hmodrm : e.fields.modrm = some (md, A.digit, rm)) (ho : e.operandSize = w.bits) (addr nip upper : BitVec 64)
    {aw : Width} (haw : AddrW aw) (hasz : e.fields.asz = (aw == .W32))
    {u : Bool} (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip upper addr u)
    (hup : nip + 1#64 = upper) (x : BitVec 8)
    (hfetch : (Mem_Fetch ⟨64, nip⟩ 8).run (resetStep σ) = .ok (⟨8, x⟩, resetStep σ)) :
    ∃ seg : Segment, NullData seg ∧
      (step (A.op.mivb.run (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ (w.bits : Int) .Memory_Read_Modify_Write).run (resetStep σ)).bind fun r =>
          (aluMemTailW A w seg addr upper ⟨w.bits, x.signExtend w.bits⟩ r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  obtain ⟨hd_as, hd_os, hd_mod, hd_rm, hd_ip⟩ := mi_decodeA e pc σ.ds md _ rm hmodrm w ho haw hasz
  have hx : Isa.Sign_Extend ⟨8, x⟩ (w.bits : Int) = ⟨w.bits, x.signExtend w.bits⟩ := by simp [Isa.Sign_Extend]
  have hip : (⟨64, nip⟩ : Bits) + (1 : Int) = ⟨64, upper⟩ := by rw [← hup]; rfl
  rw [A.f_mivb]
  simp only [step, aluMIb, hd_as, hd_os, hd_mod, hd_rm, hd_ip]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hfetch, hx, hip, hH, Outcome.bind_assoc, aluMemTailW, run_bind]

/-- The spec's `op r/m, imm` (`81 /digit iz`) memory form, up to the memory read. -/
theorem ALU_MEMv_IMMz_step (A : Alu) (w : Width) (σ : St) (pc : BitVec 64) (e : Enc) (md rm : Nat)
    (hmodrm : e.fields.modrm = some (md, A.digit, rm)) (ho : e.operandSize = w.bits) (addr nip upper : BitVec 64)
    {aw : Width} (haw : AddrW aw) (hasz : e.fields.asz = (aw == .W32))
    {u : Bool} (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip upper addr u)
    (hup : nip + BitVec.ofInt 64 (min (w.bits : Int) 32 / 8) = upper) (n : Nat) (x : BitVec n)
    (hfetch : (Mem_Fetch ⟨64, nip⟩ (Isa.Min w.bits 32)).run (resetStep σ) = .ok (⟨n, x⟩, resetStep σ)) :
    ∃ seg : Segment, NullData seg ∧
      (step (A.op.mivz.run (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ (w.bits : Int) .Memory_Read_Modify_Write).run (resetStep σ)).bind fun r =>
          (aluMemTailW A w seg addr upper ⟨w.bits, x.signExtend w.bits⟩ r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  obtain ⟨hd_as, hd_os, hd_mod, hd_rm, hd_ip⟩ := mi_decodeA e pc σ.ds md _ rm hmodrm w ho haw hasz
  have hx : Isa.Sign_Extend ⟨n, x⟩ (w.bits : Int) = ⟨w.bits, x.signExtend w.bits⟩ := by simp [Isa.Sign_Extend]
  have hdiv : Isa.div (Isa.Min (w.bits : Int) 32) 8 = .ok (min (w.bits : Int) 32 / 8) := by
    simp only [Isa.div, Isa.Min]; cases w <;> rfl
  have hip : (⟨64, nip⟩ : Bits) + (min (w.bits : Int) 32 / 8) = ⟨64, upper⟩ := by rw [← hup]; rfl
  rw [A.f_mivz]
  simp only [step, aluMIz, hd_as, hd_os, hd_mod, hd_rm, hd_ip]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hfetch, hx, run_lift_ok, hdiv, hip, hH, Outcome.bind_assoc, aluMemTailW, run_bind]

/-- The spec's `op r/m8, imm8` (`80 /digit ib`) memory form, up to the memory read. -/
theorem ALU_MEMb_IMMb_step (A : Alu) (σ : St) (pc : BitVec 64) (e : Enc) (md rm : Nat)
    (hmodrm : e.fields.modrm = some (md, A.digit, rm)) (ho : e.operandSize = 8) (addr nip upper : BitVec 64)
    {aw : Width} (haw : AddrW aw) (hasz : e.fields.asz = (aw == .W32))
    {u : Bool} (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip upper addr u)
    (hup : nip + 1#64 = upper) (x : BitVec 8)
    (hfetch : (Mem_Fetch ⟨64, nip⟩ 8).run (resetStep σ) = .ok (⟨8, x⟩, resetStep σ)) :
    ∃ seg : Segment, NullData seg ∧
      (step (A.op.mi8.run (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ ((Width.W8.bits : Nat) : Int) .Memory_Read_Modify_Write).run
          (resetStep σ)).bind fun r =>
          (aluMemTailW A .W8 seg addr upper ⟨8, x.signExtend 8⟩ r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  obtain ⟨hd_as, -, hd_mod, hd_rm, hd_ip⟩ := mi_decodeA e pc σ.ds md _ rm hmodrm .W8 ho haw hasz
  have hx : Isa.Sign_Extend ⟨8, x⟩ (8 : Int) = ⟨8, x.signExtend 8⟩ := by simp [Isa.Sign_Extend]
  have hip : (⟨64, nip⟩ : Bits) + (1 : Int) = ⟨64, upper⟩ := by rw [← hup]; rfl
  rw [A.f_mi8]
  simp only [step, aluMI8, hd_as, hd_mod, hd_rm, hd_ip]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hfetch, hx, hip, hH, Outcome.bind_assoc, aluMemTailW, run_bind]
  rfl

/-- The spec's step for any encoding of `op m, imm`: the constant has a value `v` and the
displacement a value `d`, and the step reads memory at Kraken's address, in a segment that is not
`FS` or `GS`, then applies `A` with `v` truncated to the width and writes back, ending at the
instruction's end. -/
theorem alu_mi_step [Labels] (A : Alu) {aw : Width} (haw : AddrW aw) (w : Width) (m : AddrExpr) (c : ConstExpr) (p : Std.Rco Int64) (choice : Nat)
    (e : Enc) (he : encode (.regular aw w (A.kop (.mem m) (.imm c))) choice (·.value p) = some e)
    (s₀ : MachineData) (σ : St) (hinv : Inv σ) (hrel : Rel ⟨s₀, p.lower⟩ σ) (hplaced : Placed e p σ) :
    ∃ v, c.value p = some v ∧ ∃ d, m.disp.value p = some d ∧ ∃ seg : Segment, NullData seg ∧
      Sdm.runAtA e p.lower.toBitVec σ =
        ((Logical_Mem_Read seg ⟨64, memAddrA aw s₀.regs.get64 p.upper.toBitVec m d⟩ (w.bits : Int)
          .Memory_Read_Modify_Write).run (resetStep σ)).bind fun r =>
          (aluMemTailW A w seg (memAddrA aw s₀.regs.get64 p.upper.toBitVec m d) p.upper.toBitVec
            ⟨w.bits, v.toBitVec.setWidth w.bits⟩ r.1).run r.2 := by
  obtain ⟨v, hv, hok, ho, hasz, wide, md, rm, b, x, tail, hm, hrm, hB, hX, pre, ib, hpre, hbytes, h15, hcase⟩ :=
    encode_alu_mi A haw w m c choice _ e he
  obtain ⟨d, hd, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel _ wide 1 m md rm b x tail (by rw [memFieldsN_one]; exact hm) hB hX aw haw
    pre ib hbytes h15
  refine ⟨v, hv, d, hd, ?_⟩
  rw [hpre] at hEA
  have hrip : σ.rip = p.lower.toBitVec := hrel.pc
  have hσ := Inv_resetStep σ hinv
  have hplaced' : Placed e p (resetStep σ) := ⟨hplaced.1, hplaced.2, hplaced.3⟩
  have hhead : (pre ++ tail).length = pre.length + tail.length := List.length_append
  rcases hcase with ⟨hform, hw, rfl, hse⟩ | ⟨hform, hw, rfl⟩ | ⟨hform, rfl, rfl⟩
  · obtain ⟨hf, hup⟩ := fetch_tail e p _ hσ hplaced' hrip _ _ 1 8 hbytes (by simp [leBytes]) rfl h15
    rw [hhead, hpre] at hf hup
    obtain ⟨seg, hseg, hs⟩ := ALU_MEMv_IMMb_step A w σ _ e _ _ hrm ho _ _ _ haw hasz hEA hup.symm _ hf
    refine ⟨seg, hseg, ?_⟩
    simp only [Sdm.runAtA, hform]
    rw [hs, imm_short w _ hse]
  · have hz : ((min (w.bits : Int) 32 / 8)).toNat = min w.bytes 4 := by cases w <;> first | exact absurd hw id | rfl
    have hz' : BitVec.ofInt 64 (min (w.bits : Int) 32 / 8) = BitVec.ofNat 64 (min w.bytes 4) := by
      cases w <;> first | exact absurd hw id | rfl
    have hm' : (Isa.Min (w.bits : Int) 32 / 8).toNat = min w.bytes 4 := hz
    obtain ⟨hf, hup⟩ := fetch_tail e p _ hσ hplaced' hrip _ _ (min w.bytes 4) (Isa.Min w.bits 32) hbytes
      (by simp [leBytes]) hm' h15
    rw [hhead, hpre] at hf hup
    have hx : (BitVec.ofNat (8 * min w.bytes 4) ((leBytes (min w.bytes 4) (v.toBitVec.setWidth w.bits).toNat).foldr
        (fun b acc => b.toNat + 256 * acc) 0)).signExtend w.bits = v.toBitVec.setWidth w.bits := by
      cases w <;> first | exact absurd hw id | skip
      · exact imm_full16 v
      · exact imm_full32 v
      · exact imm_full64 v hok
    obtain ⟨seg, hseg, hs⟩ := ALU_MEMv_IMMz_step A w σ _ e _ _ hrm ho _ _ _ haw hasz hEA (by rw [hz', hup]) _ _ hf
    refine ⟨seg, hseg, ?_⟩
    simp only [Sdm.runAtA, hform]
    rw [hs, hx]
  · obtain ⟨hf, hup⟩ := fetch_tail e p _ hσ hplaced' hrip _ _ 1 8 hbytes (by simp [leBytes]) rfl h15
    rw [hhead, hpre] at hf hup
    obtain ⟨seg, hseg, hs⟩ := ALU_MEMb_IMMb_step A σ _ e _ _ hrm ho _ _ _ haw hasz hEA hup.symm _ hf
    refine ⟨seg, hseg, ?_⟩
    simp only [Sdm.runAtA, hform]
    rw [hs, imm8]

/-- Kraken's `op m, imm` matches Intel's spec, at every width, for every constant (literal or
label) and every memory operand an assembler accepts, in each encoding (`83 /digit ib`,
`81 /digit iz`, `80 /digit ib`). -/
theorem alu_mi_matches (A : Alu) {aw : Width} (haw : AddrW aw) (w : Width) (m : AddrExpr) (c : ConstExpr) :
    MatchesSDM (.regular aw w (A.kop (.mem m) (.imm c))) := by
  refine matches_of_memA _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => MemStepG.ofPicks ?_
  obtain ⟨v, hv, d, hd, seg, hseg, hstep⟩ := alu_mi_step A haw w m c p choice e he s₀ σ hinv hrel hplaced
  refine ⟨_, w, seg, _, _, _, _, _, _, Inv_resetStep σ hinv, Rel_resetStep _ σ hrel, hseg, by decide, hstep, fun post => ?_, fun i hload =>
    have hr := aluMem_rel A w _ (v.toBitVec.setWidth w.bits) (BitVec.ofInt w.bits i) s₀ σ p.upper _ hinv hrel i hload
    ⟨aluMemTailW_run A w σ hinv s₀.dmem hrel.mem hrel.memLow seg hseg _ _ _ i hload,
      fun a => ⟨(hr a).1, rfl, (hr a).2⟩⟩⟩
  rw [interp_alu_mi A aw w m c s₀ p d hd hv]

/-- `op m, imm` is placeable with its full-immediate form (`81 /digit iz`, or `80 /digit ib` at 8
bits) and a 32-bit displacement, whose length depends on neither value. -/
theorem alu_mi_like (A : Alu) (w : Width) (m : AddrExpr) (c : ConstExpr) (val : Val)
    (hp : ((Instr.regular .W64 w (A.kop (.mem m) (.imm c))).inScope &&
      (Instr.regular .W64 w (A.kop (.mem m) (.imm c))).isEncodable val) = true) :
    ∃ r ∈ rows (.regular .W64 w (A.kop (.mem m) (.imm c))) val,
      r.Like (row w (if w = .W8 then A.op.mi8 else A.op.mivz) [.rmMem m, .imm (leBytes (min w.bytes 4) 0)]) ∧
      (r.encode val false).isSome := by
  let fm : FormName := if w = .W8 then A.op.mi8 else A.op.mivz
  obtain ⟨hrows, hscope, -, henc⟩ := (A.encoder w) (.mem m) (.imm c) val
  rw [hscope, henc] at hp
  cases hv : val c with
  | none => simp [hv, immOk] at hp
  | some v =>
  have hok : immOk w (some v) = true := by simp_all
  obtain ⟨short, full, hi⟩ : ∃ short full, immFields w v = some (short, full) := by
    have := immFields_isSome w v
    rw [hok] at this
    obtain ⟨⟨short, full⟩, h⟩ := Option.isSome_iff_exists.mp this
    exact ⟨short, full, h⟩
  have hfull : full = leBytes (min w.bytes 4) (v.toBitVec.setWidth w.bits).toNat := by
    cases w
    · exact (immFields_w8 v short full hi).2
    all_goals exact (immFields_spec _ (by trivial) v short full hi).2.1
  refine ⟨row w fm [.ofRm (RegOrMem.mem (w := w) m), .imm full], ?_,
    ⟨rfl, rfl, rfl, Places.Like.append_left
      (.cons (.inl rfl) (.cons (.inr ⟨_, _, rfl, rfl, by simp [hfull, leBytes]⟩) .nil)) _⟩, ?_⟩
  · cases w <;> simp (config := {decide := true}) [hrows, aluRows, hv, hi, isMem, fm]
  · rw [row_encode_isSome _ _ _ _ (by simp [Place.disjoint, Place.usesR, Place.usesB]), rexInfo_ofRm_imm]
    simp only [Bool.and_eq_true] at hp
    obtain ⟨⟨hs, -⟩, ⟨-, hmok⟩, -⟩ := hp
    simp [hs, hmok, RegOrMem.isHigh]

theorem alu_mi_placeable (A : Alu) (w : Width) (m : AddrExpr) (c : ConstExpr) :
    Placeable (.regular .W64 w (A.kop (.mem m) (.imm c))) :=
  placeable_of_row _ _ (alu_mi_like A w m c)

/-- `op m, imm` at a 32-bit address size, with `m` in scope there: the rows at 64 bits with a `67`. -/
theorem alu32_mi_placeable (A : Alu) (w : Width) (m : AddrExpr) (c : ConstExpr) (hm : m.inScope32 = true) :
    Placeable (.regular .W32 w (A.kop (.mem m) (.imm c))) :=
  placeable_of_rows32 _ _ (some m) _ (fun val => ((A.encoder32 w) _ _ val).1) hm
    (fun val => ((A.encoder32 w) _ _ val).2.2)
    (by rw [((A.encoder w) (.mem m) (.imm c) zeros).2.1]; exact inScope_of_memOf32 (.mem m : RegOrMem w) (.imm c) hm)
    (alu_mi_like A w m c)

-- Memory source: `op r, m`

/-- What `op r, m` does at width `w` once the operand has been read: write `Next_IP`, operate, write
the register, and finish the step. -/
def aluMemSrcTail (A : Alu) (w : Width) (d : Reg64) (nip : BitVec 64) (a v : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  let r ← A.instr (w.bits : Int) a v
  Write_GPR (idx d) r
  unless (← Branch_Taken) do RIP_write (← Next_IP)

/-- The spec's `op r, r/m` (`base+3 /r`) memory form at width `w`, up to the memory read. -/
theorem ALU_GPRv_MEMv_step_w (A : Alu) (w : Width) (d : Reg64) (σ : St) (h : Inv σ) (pc : BitVec 64) (e : Enc) (md rm : Nat)
    (hmodrm : e.fields.modrm = some (md, d.num % 8, rm)) (hrexR : e.fields.rexR = d.num / 8)
    (ho : e.operandSize = w.bits) (addr nip : BitVec 64)
    {aw : Width} (haw : AddrW aw) (hasz : e.fields.asz = (aw == .W32))
    {u : Bool} (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (A.op.rmv.run (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ (w.bits : Int)).run (resetStep σ)).bind fun r =>
          (aluMemSrcTail A w d nip ⟨w.bits, (σ.gpr d.fin).setWidth w.bits⟩ r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hlma := h.longMode.2; have hcs := h.cs64
  have hd_as : (e.decodeA pc σ.ds).address_size = aw.bits := e.addressSize_eq haw hasz
  have hd_os : (e.decodeA pc σ.ds).operand_size = w.bits := by simp [Enc.decodeA, Enc.decode, ho]
  have hd_mod : (e.decodeA pc σ.ds).mod = Isa.bv 2 md := by simp only [Enc.decodeA, Enc.decode, hmodrm, Option.getD_some]
  have hd_rm : (e.decodeA pc σ.ds).rm = Isa.bv 3 rm := by simp only [Enc.decodeA, Enc.decode, hmodrm, Option.getD_some]
  have hd_ip : (e.decodeA pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  have hd_reg : (e.decodeA pc σ.ds).context.rex_r4 ++ (e.decodeA pc σ.ds).context.rex_r3 ++ (e.decodeA pc σ.ds).reg = idx d := by
    simp only [Enc.decodeA, Enc.contextA, Enc.decode, Enc.context, hmodrm, hrexR, Option.getD_some, idx_bits]
  have hd_lock : (e.decodeA pc σ.ds).context.lock_prefix_present = false := rfl
  rw [A.f_rmv]
  simp only [step, aluRM, hd_as, hd_os, hd_mod, hd_rm, hd_ip, hd_reg]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, cond_LockPrefix_run, hd_lock, Bool.false_eq_true, ite_false, hH, run_bind]
  rw [Read_GPR_run (resetStep σ) hlma hcs]
  simp only [Outcome.bind, slice_low, Outcome.bind_assoc, aluMemSrcTail, run_bind]
  rfl

theorem aluMemSrcTail_run (A : Alu) (w : Width) (hw : Wide w) (d : Reg64) (σ : St) (h : Inv σ) (nip : BitVec 64)
    (v : BitVec w.bits) :
    (aluMemSrcTail A w d nip ⟨w.bits, (σ.gpr d.fin).setWidth w.bits⟩ ⟨w.bits, v⟩).run (resetStep σ) =
      pick A.afU fun a => .ok ((), aluPost A w d v σ nip a) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  simp only [aluMemSrcTail, run_bind, Outcome.bind, run_Next_IP_write, A.run _ (Wide.le w hw)]
  simp only [pick_bind, Outcome.bind]
  refine pick_congr _ fun a => ?_
  rw [Write_GPR_run_w { resetStep σ with rflags := _, nextIp := _ } hlma hcs d w hw]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- Kraken's `op r, m` at width `w`: the load at `memAddr` must succeed, and then the register gets
the result. -/
theorem interp_alu_rm [Labels] (A : Alu) (aw : Width) (w : Width) (dr : Reg w) (m : AddrExpr) (st : MachineData)
    (p : Std.Rco Int64) (d : Int64) (hd : m.disp.value p = some d) (post : MachineState → Prop) :
    (Kraken.run (.regular aw w (A.kop (.reg dr) (.regOrMem (.mem m)))) st p).All post ↔
    ∃ i, Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m d) w.bytes = some i ∧
      let x := st.regs.get dr; let y := BitVec.ofInt w.bits i; let c := st.status.cf
      Pick.all A.afU fun a => post ⟨{ st with
          regs := st.regs.set dr (A.res c x y)
          status := StatusFlags.from_result (A.res c x y) ⟨A.cf c x y, A.af c x y a, A.of c x y⟩ }, p.upper⟩ := by
  simp only [Kraken.run, Instr.interp, Alu.interp, readPair, Operand.interp, RegOrMem.interp, MachineData.load,
    MachineData.set, MachineData.setReg, Effects.All]
  cases A.dstFirst <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;>
  · simp only [interp_addrA hd, zeroExtend_memAddr]
    rw [Effects.All_require_read_access]
    cases Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m d) w.bytes with
    | none => simp [Effects.All]
    | some i => simp only [Effects.All, kpick_all, Option.some.injEq, exists_eq_left']

theorem interp_alu_rm_w [Labels] (A : Alu) (aw : Width) (w : Width) (dr : Reg64) (m : AddrExpr) (st : MachineData)
    (p : Std.Rco Int64) (d : Int64) (hd : m.disp.value p = some d) (post : MachineState → Prop) :
    (Kraken.run (.regular aw w (A.kop (.reg (.low dr w)) (.regOrMem (.mem m)))) st p).All post ↔
    ∃ i, Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m d) w.bytes = some i ∧
      Pick.all A.afU (fun a => post (aluK A w dr (BitVec.ofInt w.bits i) st p.upper a)) := by
  rw [interp_alu_rm A aw w _ m st p d hd]; rfl

theorem encode_alu_rm (A : Alu) {aw : Width} (haw : AddrW aw) (w : Width) (hw : Wide w) (dr : Reg64) (m : AddrExpr) (choice : Nat) (val : Val)
    (e : Enc) (he : encode (.regular aw w (A.kop (.reg (.low dr w)) (.regOrMem (.mem m)))) choice val = some e) :
    e.form = A.op.rmv ∧ e.operandSize = w.bits ∧ e.fields.asz = (aw == .W32) ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, dr.num % 8, rm) ∧ e.fields.rexR = dr.num / 8 ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ [] ∧
      e.bytes.length ≤ 15 := by
  obtain ⟨r, hr, wide, he⟩ := mem_encodings (mem_of_encode he)
  have hr := alu_rows_aw A haw w _ _ val r hr
  generalize (aw == .W32) = a at hr ⊢
  simp only [aluRows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
  subst hr
  have h8 : (w == .W8) = false := by cases w <;> first | exact absurd hw id | rfl
  obtain ⟨hf, ho, -, md, rm, b, x, tail, hm, hfl, pre, hpre, hb, h15⟩ :=
    encode_mem_rowA val wide _ _ _ _ a rfl (FormName.opcodeBytes_length _) _ (Place.ofReg_inReg (Reg.low dr w)) m [] (pre_len_le _ _)
      (Or.inl ⟨by simp [Row.withAsz, row, formRow, h8, FormName.digits, Alu.encoding, aluEnc], rfl⟩) e he
  simp only [Place.regBits_ofReg, regNum_low_fst] at hfl
  refine ⟨by simp [hf, Row.withAsz, row, formRow, h8], ?_, by simp [hfl], wide, md, rm, b, x, tail, hm, by simp [hfl], by simp [hfl], by simp [hfl],
    by simp [hfl], pre, hpre, hb, h15⟩
  rw [ho]; cases w <;> first | exact absurd hw id | simp [Row.withAsz, row, formRow, Alu.encoding, aluEnc, FormEncoding.sizeFor, Width.beq_eq]

/-- The spec's step for an encoding of `op r, m` at a wide width, up to the memory read. -/
theorem alu_rm_step (A : Alu) {aw : Width} (haw : AddrW aw) (w : Width) (hw : Wide w) (dr : Reg64) (m : AddrExpr) (choice : Nat) (val : Val)
    (e : Enc) (he : encode (.regular aw w (A.kop (.reg (.low dr w)) (.regOrMem (.mem m)))) choice val = some e)
    (s₀ : MachineData) (p : Std.Rco Int64) (σ : St) (hinv : Inv σ) (hrel : Rel ⟨s₀, p.lower⟩ σ)
    (hplaced : Placed e p σ) :
    ∃ d, val m.disp = some d ∧ ∃ seg : Segment, NullData seg ∧
      Sdm.runAtA e p.lower.toBitVec σ =
        ((Logical_Mem_Read seg ⟨64, memAddrA aw s₀.regs.get64 p.upper.toBitVec m d⟩ (w.bits : Int)).run
          (resetStep σ)).bind fun r =>
          (aluMemSrcTail A w dr p.upper.toBitVec ⟨w.bits, (σ.gpr dr.fin).setWidth w.bits⟩ r.1).run r.2 := by
  obtain ⟨hform, ho, hasz, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_alu_rm A haw w hw dr m choice val e he
  obtain ⟨d, hd, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel val wide 1 m md rm b x tail (by rw [memFieldsN_one]; exact hm) hB hX aw haw
    pre [] hbytes h15
  refine ⟨d, hd, ?_⟩
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  simp only [Sdm.runAtA, hform]
  exact ALU_GPRv_MEMv_step_w A w dr σ hinv p.lower.toBitVec e _ _ hrm hR ho _ _ haw hasz hEA

/-- Kraken's `op r, m` at 16, 32 or 64 bits matches Intel's spec, for every memory operand an
assembler accepts. -/
theorem alu_rm_matches (A : Alu) {aw : Width} (haw : AddrW aw) (w : Width) (hw : Wide w) (dr : Reg64) (m : AddrExpr) :
    MatchesSDM (.regular aw w (A.kop (.reg (.low dr w)) (.regOrMem (.mem m)))) := by
  refine matches_of_memA _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => MemStepG.ofPicks ?_
  obtain ⟨d, hd, seg, hseg, hstep⟩ := alu_rm_step A haw w hw dr m choice _ e he s₀ p σ hinv hrel hplaced
  exact ⟨_, w, seg, _, _, _, _, _, _, Inv_resetStep σ hinv, Rel_resetStep _ σ hrel, hseg, by decide, hstep, interp_alu_rm_w A aw w dr m s₀ p d hd, fun i _ =>
    have hr := alu_rel A w hw dr (BitVec.ofInt w.bits i) s₀ σ p.upper _ hinv hrel
    ⟨by rw [aluMemSrcTail_run A w hw dr σ hinv _ _]; exact Outcome.picks_ok _ _, fun a => ⟨(hr a).1, rfl, (hr a).2⟩⟩⟩

theorem encode_alu_rm8 (A : Alu) {aw : Width} (haw : AddrW aw) (dr : Reg .W8) (m : AddrExpr) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular aw .W8 (A.kop (.reg dr) (.regOrMem (.mem m)))) choice val = some e) :
    e.form = A.op.rm8 ∧ ((regNum dr).2.1 → e.rex = true) ∧ ((regNum dr).2.2 → e.rex = false) ∧
      e.fields.asz = (aw == .W32) ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, (regNum dr).1 % 8, rm) ∧ e.fields.rexR = (regNum dr).1 / 8 ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ [] ∧
      e.bytes.length ≤ 15 := by
  obtain ⟨r, hr, wide, he⟩ := mem_encodings (mem_of_encode he)
  have hr := alu_rows_aw A haw .W8 _ _ val r hr
  generalize (aw == .W32) = a at hr ⊢
  simp only [aluRows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
  subst hr
  have h8 : (Width.W8 == .W8) = true := rfl
  obtain ⟨hf, -, ⟨y, hy⟩, md, rm, b, x, tail, hm, hfl, pre, hpre, hb, h15⟩ :=
    encode_mem_rowA val wide _ _ _ _ a rfl (FormName.opcodeBytes_length _) _ (Place.ofReg_inReg dr) m [] (pre_len_le _ _)
      (Or.inl ⟨by simp [Row.withAsz, row, formRow, h8, FormName.digits, Alu.encoding, aluEnc], rfl⟩) e he
  obtain ⟨h1, h2⟩ := Enc.rex_of_fields e y hy
  simp only [hfl, Place.regBits_ofReg] at h1 h2
  refine ⟨by simp [hf, Row.withAsz, row, formRow, h8], h1, h2, by simp [hfl], wide, md, rm, b, x, tail, hm, by simp [hfl], by simp [hfl], by simp [hfl],
    by simp [hfl], pre, hpre, hb, h15⟩

/-- What `op r8, m8` does once the operand has been read. -/
def aluMemSrcTail8 (A : Alu) (d : Reg .W8) (rex : Bool) (nip : BitVec 64) (a v : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  let r ← A.instr 8 a v
  Write_GPR8 ((Isa.bv 1 0 ++ Isa.bv 1 ((regNum d).1 / 8)) ++ Isa.bv 3 ((regNum d).1 % 8)) rex r
  unless (← Branch_Taken) do RIP_write (← Next_IP)

/-- The spec's `op r8, r/m8` (`base+2 /r`) memory form, up to the memory read. -/
theorem ALU_GPR8_MEMb_step (A : Alu) (d : Reg .W8) (σ : St) (h : Inv σ) (regs : Reg64s)
    (hg : ∀ q : Reg64, σ.gpr q.fin = regs.get64 q) (pc : BitVec 64) (e : Enc)
    (md rm : Nat) (hmodrm : e.fields.modrm = some (md, (regNum d).1 % 8, rm)) (hrexR : e.fields.rexR = (regNum d).1 / 8)
    (hd1 : (regNum d).2.1 → e.rex = true)
    (hd2 : (regNum d).2.2 → e.rex = false) (addr nip : BitVec 64)
    {aw : Width} (haw : AddrW aw) (hasz : e.fields.asz = (aw == .W32))
    {u : Bool} (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (A.op.rm8.run (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ ((Width.W8.bits : Nat) : Int)).run (resetStep σ)).bind
          fun r => (aluMemSrcTail8 A d e.rex nip ⟨8, regs.get d⟩ r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hlma := h.longMode.2; have hcs := h.cs64
  have hd_as : (e.decodeA pc σ.ds).address_size = aw.bits := e.addressSize_eq haw hasz
  have hd_mod : (e.decodeA pc σ.ds).mod = Isa.bv 2 md := by simp only [Enc.decodeA, Enc.decode, hmodrm, Option.getD_some]
  have hd_rm : (e.decodeA pc σ.ds).rm = Isa.bv 3 rm := by simp only [Enc.decodeA, Enc.decode, hmodrm, Option.getD_some]
  have hd_ip : (e.decodeA pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  have hd_reg : (e.decodeA pc σ.ds).context.rex_r4 ++ (e.decodeA pc σ.ds).context.rex_r3 ++ (e.decodeA pc σ.ds).reg =
      (Isa.bv 1 0 ++ Isa.bv 1 ((regNum d).1 / 8)) ++ Isa.bv 3 ((regNum d).1 % 8) := by
    simp only [Enc.decodeA, Enc.contextA, Enc.decode, Enc.context, hmodrm, hrexR, Option.getD_some]
  have hd_lock : (e.decodeA pc σ.ds).context.lock_prefix_present = false := rfl
  have hg' : ∀ q : Reg64, (resetStep σ).gpr q.fin = regs.get64 q := hg
  rw [A.f_rm8]
  simp only [step, aluRM8, hd_as, hd_mod, hd_rm, hd_ip, hd_reg, rexflagA]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hH]
  rw [Read_GPR8_run (resetStep σ) hlma hcs d _ hd1 hd2 regs hg']
  simp only [Outcome.bind, cond_LockPrefix_run, hd_lock, Bool.false_eq_true, ite_false, Outcome.bind_assoc,
    aluMemSrcTail8, run_bind]
  rfl

theorem aluMemSrcTail8_run (A : Alu) (d : Reg .W8) (rex : Bool) (hd1 : (regNum d).2.1 → rex = true)
    (hd2 : (regNum d).2.2 → rex = false) (σ : St) (h : Inv σ) (regs : Reg64s)
    (hg : ∀ q : Reg64, σ.gpr q.fin = regs.get64 q) (nip : BitVec 64) (v : BitVec 8) :
    (aluMemSrcTail8 A d rex nip ⟨8, regs.get d⟩ ⟨8, v⟩).run (resetStep σ) = pick A.afU fun a => .ok ((), alu8Post A d v regs σ nip a) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  simp only [aluMemSrcTail8, run_bind, Outcome.bind, run_Next_IP_write]
  rw [show ((8 : Int)) = ((8 : Nat) : Int) from rfl, A.run 8 (by decide)]
  simp only [pick_bind, Outcome.bind]
  refine pick_congr _ fun a => ?_
  rw [Write_GPR8_run { resetStep σ with rflags := _, nextIp := _ } hlma hcs d _ hd1 hd2 regs hg]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

theorem interp_alu_rm8 [Labels] (A : Alu) (aw : Width) (dr : Reg .W8) (m : AddrExpr) (st : MachineData)
    (p : Std.Rco Int64) (d : Int64) (hd : m.disp.value p = some d) (post : MachineState → Prop) :
    (Kraken.run (.regular aw .W8 (A.kop (.reg dr) (.regOrMem (.mem m)))) st p).All post ↔
    ∃ i, Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m d) 1 = some i ∧
      Pick.all A.afU (fun a => post (alu8K A dr (BitVec.ofInt 8 i) st p.upper a)) := by
  rw [interp_alu_rm A aw .W8 dr m st p d hd]; rfl

/-- The spec's step for an encoding of `op r8, m`, up to the memory read. -/
theorem alu_rm8_step (A : Alu) {aw : Width} (haw : AddrW aw) (dr : Reg .W8) (m : AddrExpr) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular aw .W8 (A.kop (.reg dr) (.regOrMem (.mem m)))) choice val = some e)
    (s₀ : MachineData) (p : Std.Rco Int64) (σ : St) (hinv : Inv σ) (hrel : Rel ⟨s₀, p.lower⟩ σ)
    (hplaced : Placed e p σ) :
    ((regNum dr).2.1 → e.rex = true) ∧ ((regNum dr).2.2 → e.rex = false) ∧
    ∃ d, val m.disp = some d ∧ ∃ seg : Segment, NullData seg ∧
      Sdm.runAtA e p.lower.toBitVec σ =
        ((Logical_Mem_Read seg ⟨64, memAddrA aw s₀.regs.get64 p.upper.toBitVec m d⟩ ((Width.W8.bits : Nat) : Int)).run
          (resetStep σ)).bind fun r =>
          (aluMemSrcTail8 A dr e.rex p.upper.toBitVec ⟨8, s₀.regs.get dr⟩ r.1).run r.2 := by
  obtain ⟨hform, hd1, hd2, hasz, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_alu_rm8 A haw dr m choice val e he
  obtain ⟨d, hd, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel val wide 1 m md rm b x tail (by rw [memFieldsN_one]; exact hm) hB hX aw haw
    pre [] hbytes h15
  refine ⟨hd1, hd2, d, hd, ?_⟩
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  simp only [Sdm.runAtA, hform]
  exact ALU_GPR8_MEMb_step A dr σ hinv s₀.regs hrel.gpr p.lower.toBitVec e _ _ hrm hR hd1 hd2 _ _ haw hasz hEA

/-- Kraken's 8-bit `op r8, m` matches Intel's spec, for every 8-bit register and memory operand an
assembler accepts. -/
theorem alu_rm8_matches (A : Alu) {aw : Width} (haw : AddrW aw) (dr : Reg .W8) (m : AddrExpr) :
    MatchesSDM (.regular aw .W8 (A.kop (.reg dr) (.regOrMem (.mem m)))) := by
  refine matches_of_memA _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => MemStepG.ofPicks ?_
  obtain ⟨hd1, hd2, d, hd, seg, hseg, hstep⟩ := alu_rm8_step A haw dr m choice _ e he s₀ p σ hinv hrel hplaced
  exact ⟨_, .W8, seg, _, _, _, _, _, _, Inv_resetStep σ hinv, Rel_resetStep _ σ hrel, hseg, by decide, hstep, interp_alu_rm8 A aw dr m s₀ p d hd, fun i _ =>
    have hr := alu8_rel A dr (BitVec.ofInt 8 i) s₀ σ p.upper _ hinv hrel
    ⟨by rw [aluMemSrcTail8_run A dr _ hd1 hd2 σ hinv s₀.regs hrel.gpr _ _]; exact Outcome.picks_ok _ _,
      fun a => ⟨(hr a).1, rfl, (hr a).2⟩⟩⟩

/-- `encode_mem_rowA` for a row whose base has a mandatory `F2`/`F3` (`Row.withRep`). The prefix
takes one byte, so the `67`, the `66` and the immediate bytes take at most four. -/
theorem encode_mem_row_repA (val : Val) (wide : Bool) (r : Row) (op : List UInt8) (o W a : Bool) (rp : RepPrefix)
    (hbase : r.base = { opcode := op, osz := o, rexW := W, rep := some rp, asz := a }) (hop : op.length ≤ 3)
    (q : Place) (hq : q.InReg) (m : AddrExpr) (ib : List UInt8) (hlen : a.toNat + o.toNat + ib.length ≤ 4)
    (hp : r.places = [q, .rmMem m] ∧ ib = [] ∨ r.places = [q, .rmMem m, .imm ib])
    (e : Enc) (he : r.encode val wide = some e) :
    e.form = r.form ∧ e.operandSize = r.operandSize ∧ (∃ y, e.fields.rex? = some y) ∧
    ∃ md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields = { opcode := op, osz := o, rexW := W, modrm := some (md, q.regBits.1, rm),
                   rexR := q.regBits.2.1, rexB := b, rexX := x, needRex := q.regBits.2.2.1,
                   noRex := q.regBits.2.2.2, tail, imm := ib, rep := some rp, asz := a } ∧
      ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ ib ∧ e.bytes.length ≤ 15 := by
  simp only [Row.encode, hbase] at he
  cases hm : memFields val wide m with
  | none =>
    cases q <;> simp only [Place.InReg] at hq <;>
      rcases hp with ⟨hp, rfl⟩ | hp <;> simp [hp, List.foldlM, Place.apply, hm] at he
  | some f =>
    obtain ⟨md, rm, b, x, tail⟩ := f
    have ht := (memFields_tail val wide m md rm b x tail hm).1
    generalize hg : q.regBits = g
    obtain ⟨reg, R, need, no⟩ := g
    cases q <;> simp only [Place.InReg] at hq <;>
      rcases hp with ⟨hp, rfl⟩ | hp <;>
      simp only [hp, List.foldlM, Place.apply, hm, bind, Option.bind, pure, Option.getD_some, Option.getD_none,
        Fields.finish] at he <;>
      split at he <;> rename_i rex hrex <;> (try simp at he) <;> subst he <;>
      refine ⟨rfl, rfl, ⟨rex, by simpa using hrex⟩, md, rm, b, x, tail, rfl, by simp_all [Place.regBits],
        (if a then [0x67] else []) ++ (if o then [0x66] else []) ++ [rp.byte] ++
          (rex.toList ++ (op ++ [UInt8.ofNat (64 * md + 8 * reg + rm)])),
        by simp [Fields.pre]; omega, by simp_all [Place.regBits, Fields.pre], ?_⟩ <;>
      rcases rex with _ | _ <;> cases a <;> cases o <;> simp [Fields.pre] at hlen ⊢ <;> omega

/-- `encode_mem_row` for a row whose base has a mandatory `F2`/`F3` (`Row.withRep`): `encode_mem_row_repA`
without the `67`. -/
theorem encode_mem_row_rep (val : Val) (wide : Bool) (r : Row) (op : List UInt8) (o W : Bool) (rp : RepPrefix)
    (hbase : r.base = { opcode := op, osz := o, rexW := W, rep := some rp }) (hop : op.length ≤ 3)
    (q : Place) (hq : q.InReg) (m : AddrExpr) (ib : List UInt8) (hib : ib.length ≤ 3)
    (hp : r.places = [q, .rmMem m] ∧ ib = [] ∨ r.places = [q, .rmMem m, .imm ib])
    (e : Enc) (he : r.encode val wide = some e) :
    e.form = r.form ∧ e.operandSize = r.operandSize ∧ (∃ y, e.fields.rex? = some y) ∧
    ∃ md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields = { opcode := op, osz := o, rexW := W, modrm := some (md, q.regBits.1, rm),
                   rexR := q.regBits.2.1, rexB := b, rexX := x, needRex := q.regBits.2.2.1,
                   noRex := q.regBits.2.2.2, tail, imm := ib, rep := some rp } ∧
      ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ ib ∧ e.bytes.length ≤ 15 :=
  encode_mem_row_repA val wide r op o W false rp hbase hop q hq m ib (by cases o <;> simp <;> omega) hp e he


end KrakenSDM.Spec
