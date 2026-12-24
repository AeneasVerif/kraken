module

public import KrakenSDM.Proofs.Movx
import all Kraken.Mem

open Kraken.X64

/-!
# `movbe`

Soundness and completeness of Kraken's `movbe` (kraken#429) at 16, 32 and 64 bits, at either
address size, for every memory operand in scope:

- `movbe r, m` (`0F 38 F0 /r`): Kraken loads the bytes and writes their value in reverse order to
  the register (`interp_movbe_rm`); the spec reads the value and applies `Byte_Reverse`;
- `movbe m, r` (`0F 38 F1 /r`): Kraken stores the register's bytes in reverse order
  (`interp_movbe_mr`); the spec stores `Byte_Reverse` of the register. Nothing is read first, and
  the store faults on both sides or on neither (`movStore_step`).

Both sides reverse bytes, Kraken on byte lists and the spec bit by bit. `bswapK` is the swap on
the value, stated on Kraken's byte lists; `bswapK_getLsbD` gives each of its bits,
`Byte_Reverse_16`, `Byte_Reverse_32'` and `Byte_Reverse_64'` equate it with the spec's loop, and
`bswapK_ofBytes` and `wbytes_bswapK` with Kraken's reversed loads and stores. `movbe` sets no
flags; a 32-bit write zeroes the register's upper half on both sides and a 16-bit one merges
(`regPost`). Neither form checks a processor feature (its `MOVBE` CPUID flag is metadata in the
spec, not an exception condition).
-/

@[expose] public section

namespace KrakenSDM.Spec

/-- `x` with its `w.bytes` bytes in reverse order: Kraken's `movbe` value. -/
def bswapK (w : Width) (x : BitVec w.bits) : BitVec w.bits :=
  BitVec.ofInt w.bits (Int.ofBytes (wbytes w.bytes x).reverse)

theorem Int_ofBytes_eq_nat (L : List UInt8) : Int.ofBytes L = (Nat.ofBytes L : Int) := by
  induction L with
  | nil => rfl
  | cons b L ih => simp [Int.ofBytes_cons, Nat.ofBytes_cons, ih]

theorem Nat_ofBytes_testBit (L : List UInt8) (i : Nat) :
    (Nat.ofBytes L).testBit i = if h : i / 8 < L.length then (L[i / 8]).toNat.testBit (i % 8) else false := by
  induction L generalizing i with
  | nil => simp [Nat.ofBytes]
  | cons b L ih =>
    rw [Nat.ofBytes_cons, show Nat.ofBytes L * 256 + b.toNat = 2 ^ 8 * Nat.ofBytes L + b.toNat by omega,
      Nat.testBit_two_pow_mul_add _ (show b.toNat < 2 ^ 8 from b.toBitVec.isLt)]
    by_cases hi : i < 8
    · have : i / 8 = 0 := by omega
      simp [hi, this, Nat.mod_eq_of_lt hi]
    · simp only [hi, ↓reduceIte]; rw [ih]
      have h1 : i / 8 = (i - 8) / 8 + 1 := by omega
      have h2 : i % 8 = (i - 8) % 8 := by omega
      simp [h1, h2]

theorem wbytes_length' (n : Nat) {w} (x : BitVec w) : (wbytes n x).length = n := by simp [wbytes]

theorem wbytes_getElem (n : Nat) {w} (x : BitVec w) (k : Nat) (hk : k < (wbytes n x).length) :
    ((wbytes n x)[k]).toNat = (x >>> (8 * k)).toNat % 256 := by
  simp [wbytes]

theorem bswapK_getLsbD (w : Width) (x : BitVec w.bits) (i : Nat) (hi : i < w.bits) :
    (bswapK w x).getLsbD i = x.getLsbD (8 * (w.bytes - 1 - i / 8) + i % 8) := by
  have hb : w.bits = 8 * w.bytes := by cases w <;> rfl
  have hk : i / 8 < w.bytes := by omega
  rw [bswapK, Int_ofBytes_eq_nat, BitVec.ofInt_natCast, BitVec.getLsbD_ofNat, Nat_ofBytes_testBit,
    dite_eq_left (by rw [List.length_reverse, wbytes_length']; exact hk), List.getElem_reverse, wbytes_getElem]
  rw [show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, BitVec.toNat_ushiftRight, Nat.testBit_shiftRight]
  simp [hi, BitVec.getLsbD, wbytes_length', Nat.mod_lt _ (by decide : 8 > 0)]

/-- The spec's `Byte_Reverse` at 16, 32 and 64 bits is Kraken's byte swap. -/
theorem Byte_Reverse_16 (x : BitVec 16) : Byte_Reverse ⟨16, x⟩ 2 = ⟨16, bswapK .W16 x⟩ := by
  simp [Byte_Reverse, Isa.intRange, Isa.Zero, List.range, List.range.loop]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [bswapK_getLsbD .W16 x i hi]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_setWidth]
  revert i
  simp only [forall_lt_succ', forall_lt_zero', true_and]
  simp

theorem Byte_Reverse_32' (x : BitVec 32) : Byte_Reverse ⟨32, x⟩ 4 = ⟨32, bswapK .W32 x⟩ := by
  simp [Byte_Reverse, Isa.intRange, Isa.Zero, List.range, List.range.loop]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [bswapK_getLsbD .W32 x i hi]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_setWidth]
  revert i
  simp only [forall_lt_succ', forall_lt_zero', true_and]
  simp

theorem Byte_Reverse_64' (x : BitVec 64) : Byte_Reverse ⟨64, x⟩ 8 = ⟨64, bswapK .W64 x⟩ := by
  simp [Byte_Reverse, Isa.intRange, Isa.Zero, List.range, List.range.loop]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [bswapK_getLsbD .W64 x i hi]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_setWidth]
  revert i
  simp only [forall_lt_succ', forall_lt_zero', true_and]
  simp

theorem Instr_MOVBE_run (w : Width) (hw : Wide w) (σ : St) (x : BitVec w.bits) :
    (Instr_MOVBE (w.bits : Int) ⟨w.bits, x⟩).run σ = .ok (⟨w.bits, bswapK w x⟩, σ) := by
  cases w <;> try exact absurd hw id
  all_goals
    simp (config := {decide := true}) only [Instr_MOVBE, Width.bits, run_bind, Isa.div, run_pure]
  · exact congrArg (fun r => Outcome.ok (r, σ)) (Byte_Reverse_16 x)
  · exact congrArg (fun r => Outcome.ok (r, σ)) (Byte_Reverse_32' x)
  · exact congrArg (fun r => Outcome.ok (r, σ)) (Byte_Reverse_64' x)

/-- The bytes of `ofInt (ofBytes bs)` at `bs`'s length are `bs`. -/
theorem wbytes_ofBytes (w : Width) (bs : List UInt8) (h : bs.length = w.bytes) :
    wbytes w.bytes (BitVec.ofInt w.bits (Int.ofBytes bs)) = bs := by
  rw [wbytes_eq_w, BitVec.toInt_ofInt]
  rw [show 2 ^ w.bits = 256 ^ w.bytes by cases w <;> rfl]
  exact Int.toBytes_bmod_ofBytes _ _ h

/-- Swapping the value of loaded bytes is the value of the reversed bytes. -/
theorem bswapK_ofBytes (w : Width) (bs : List UInt8) (h : bs.length = w.bytes) :
    bswapK w (BitVec.ofInt w.bits (Int.ofBytes bs)) = BitVec.ofInt w.bits (Int.ofBytes bs.reverse) := by
  rw [bswapK, wbytes_ofBytes w bs h]

/-- The bytes of a swapped value are the value's bytes reversed. -/
theorem wbytes_bswapK (w : Width) (x : BitVec w.bits) :
    wbytes w.bytes (bswapK w x) = (wbytes w.bytes x).reverse :=
  wbytes_ofBytes w _ (by rw [List.length_reverse, wbytes_length'])

theorem movbe_loadBytes_length (m : Mem 64) (a : BitVec 64) (n : Nat) (bs : List UInt8)
    (h : m.loadBytes a n = some bs) : bs.length = n := by
  have := (mapM_id_some _ _ h).1; simpa using this

/-- Kraken's `movbe r, m`: the load at `memAddr` must succeed, and the register gets its bytes
reversed. -/
theorem interp_movbe_rm [Labels] {aw w : Width} (dr : Reg w) (m : AddrExpr) (st : MachineData)
    (p : Std.Rco Int64) (dp : Int64) (hd : m.disp.interp! p = dp) (post : MachineState → Prop) :
    (Kraken.run (.regular aw w (.movbe (.reg dr) (.mem m))) st p).All post ↔
    ∃ i, Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) w.bytes = some i ∧
      Pick.all false fun _ => post ⟨st.setReg dr (bswapK w (BitVec.ofInt w.bits i)), p.upper⟩ := by
  simp only [Kraken.run, Instr.interp, Operation.interp, MachineData.loadBytes, Kraken.Effects.loadBytes,
    Kraken.Effects.All]
  simp only [interp_addrA hd, zeroExtend_memAddr]
  rw [Kraken.Effects.All_require_read_access]
  simp only [Mem.loadInt]
  cases hb : Mem.loadBytes st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) w.bytes with
  | none => simp [Kraken.Effects.All]
  | some bs =>
    simp only [Kraken.Effects.All, Option.map_some, Option.some.injEq, exists_eq_left', Pick.all,
      Bool.false_eq_true, ite_false]
    rw [bswapK_ofBytes w bs (movbe_loadBytes_length _ _ _ _ hb)]

/-- Kraken's `movbe m, r`: the store must succeed, and stores the register's bytes reversed. -/
theorem interp_movbe_mr [Labels] {aw w : Width} (m : AddrExpr) (r : Reg w) (st : MachineData)
    (p : Std.Rco Int64) (dp : Int64) (hd : m.disp.interp! p = dp) (post : MachineState → Prop) :
    (Kraken.run (.regular aw w (.movbe (.mem m) (.reg r))) st p).All post ↔
      (∃ j, Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) w.bytes = some j) ∧
      Pick.all false (fun _ => post (movMemK w (memAddrA aw st.regs.get64 p.upper.toBitVec m dp)
        (bswapK w (st.regs.get r)) st p.upper)) := by
  have hL : ((st.regs.get r).toBytes w.bytes).reverse = Int.toBytes w.bytes (bswapK w (st.regs.get r)).toInt := by
    rw [← wbytes_eq_w, wbytes_bswapK, wbytes_eq_w]
  have hlen : (Int.toBytes w.bytes (bswapK w (st.regs.get r)).toInt).length = w.bytes := Int.toBytes_length _ _
  simp only [Kraken.run, Instr.interp, Operation.interp, MachineData.storeBytes, Kraken.Effects.storeBytes,
    Kraken.Effects.All]
  simp only [interp_addrA hd, zeroExtend_memAddr, hL, hlen]
  rw [Kraken.Effects.All_require_write_access]
  simp only [movMemK, Mem.storeInt, Mem.loadInt]
  cases hb : Mem.loadBytes st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) w.bytes with
  | none => simp [Kraken.Effects.All]
  | some bs => simp [Kraken.Effects.All, Pick.all]

/-! ## Encodings -/

theorem movbeRows_withAsz_false (w : Width) (dst src : RegOrMem w) :
    (movbeRows w dst src).map (·.withAsz false) = movbeRows w dst src := by
  cases dst <;> cases src <;> cases w <;> rfl

/-- The rows of `movbe dst, src` at address size `aw`: those at 64 bits, with a `67` at 32. -/
theorem movbe_rows_aw {aw : Width} (haw : AddrW aw) (w : Width) (dst src : RegOrMem w) (val : Val)
    (r : Row) (hr : r ∈ rows (.regular aw w (.movbe dst src)) val) :
    r ∈ (movbeRows w dst src).map (·.withAsz (aw == .W32)) := by
  rcases haw with rfl | rfl
  · rw [show rows (.regular .W32 w (.movbe dst src)) val = rows32 (movbeMem? dst src) (movbeRows w dst src)
      from rfl] at hr
    unfold rows32 at hr
    split at hr
    · exact hr
    · cases hr
  · rw [show (Width.W64 == Width.W32) = false from rfl, movbeRows_withAsz_false]
    exact hr

/-- What `encode` gives for `movbe r, m` (`load`) or `movbe m, r`: `0F 38 F0 /r` or `0F 38 F1 /r`,
with the register `d` in `ModRM.reg`, no `F2`/`F3`. -/
theorem encode_movbe {aw : Width} (haw : AddrW aw) (w : Width) (hw : Wide w) (load : Bool) (d : Reg64)
    (m : AddrExpr) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular aw w (if load then .movbe (.reg (.low d w)) (.mem m) else .movbe (.mem m) (.reg (.low d w))))
      choice val = some e) :
    e.form = (if load then .MOVBE_GPRv_MEMv else .MOVBE_MEMv_GPRv) ∧ e.operandSize = w.bits ∧
    e.fields.asz = (aw == .W32) ∧ e.fields.rep = none ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, d.num % 8, rm) ∧ e.fields.rexR = d.num / 8 ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ [] ∧
      e.bytes.length ≤ 15 := by
  have h8 : (w == .W8) = false := by cases w <;> first | exact absurd hw id | rfl
  cases load <;> simp only [Bool.false_eq_true, ↓reduceIte] at he ⊢
  all_goals
    obtain ⟨r, hr, wide, he⟩ := mem_encodings (mem_of_encode he)
    have hr := movbe_rows_aw haw w _ _ val r hr
    generalize (aw == .W32) = a at hr ⊢
    simp only [movbeRows, h8, Bool.false_eq_true, ite_false, List.map_cons, List.map_nil,
      List.mem_singleton] at hr
    subst hr
    obtain ⟨hf, ho, -, md, rm, b, x, tail, hm, hfl, pre, hpre, hb, h15⟩ :=
      encode_mem_rowA val wide _ _ _ _ a rfl (FormName.opcodeBytes_length _) _ (Place.ofReg_inReg (Reg.low d w)) m
        [] (pre_len_le _ _) (Or.inl ⟨rfl, rfl⟩) e he
    simp only [Place.regBits_ofReg, regNum_low_fst] at hfl
    refine ⟨by simp [hf, Row.withAsz, row, formRow], ?_, by simp [hfl], by simp [hfl, row, formRow],
      wide, md, rm, b, x, tail, hm, by simp [hfl], by simp [hfl], by simp [hfl], by simp [hfl], pre, hpre, hb, h15⟩
    rw [ho]; cases w <;> first | exact absurd hw id |
      simp (config := {decide := true}) [Row.withAsz, row, formRow, form_encoding, FormEncoding.sizeFor]

/-! ## The spec's forms -/

/-- What `movbe r, m` does once the operand has been read. -/
def movbeLoadTail (w : Width) (d : Reg64) (nip : BitVec 64) (v : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  let result := (← Instr_MOVBE (w.bits : Int) v)
  Write_GPR (idx d) result
  unless (← Branch_Taken) do RIP_write (← Next_IP)

theorem rep_cond_false (e : Enc) (pc : BitVec 64) (ds : Segment) (hrep : e.fields.rep = none) :
    ∀ τ, (cond_REP_Not0 (e.decodeA pc ds).context).run τ = .ok (false, τ) := fun τ => by
  have : (e.decodeA pc ds).context.rep_prefix = 0 := by
    simp only [Enc.decodeA, Enc.contextA, Enc.decode, Enc.context, Fields.repByte, hrep]
  simp only [cond_REP_Not0, this, bne_self_eq_false]; rfl

/-- The spec's `movbe r, m` form (`0F 38 F0 /r`), up to the memory read. -/
theorem MOVBE_GPRv_MEMv_step (w : Width) (d : Reg64) (σ : St) (pc : BitVec 64) (e : Enc)
    (md rm : Nat) (hmodrm : e.fields.modrm = some (md, d.num % 8, rm)) (hrexR : e.fields.rexR = d.num / 8)
    (hrep : e.fields.rep = none) (ho : e.operandSize = w.bits) {aw : Width} (haw : AddrW aw)
    (hasz : e.fields.asz = (aw == .W32)) (addr nip : BitVec 64) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip nip
      addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (Form.MOVBE_GPRv_MEMv (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ (w.bits : Int)).run (resetStep σ)).bind fun r =>
          (movbeLoadTail w d nip r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hd_as : (e.decodeA pc σ.ds).address_size = aw.bits := e.addressSize_eq haw hasz
  have hd_os : (e.decodeA pc σ.ds).operand_size = w.bits := by simp [Enc.decodeA, Enc.decode, ho]
  have hd_mod : (e.decodeA pc σ.ds).mod = Isa.bv 2 md := by
    simp only [Enc.decodeA, Enc.decode, hmodrm, Option.getD_some]
  have hd_rm : (e.decodeA pc σ.ds).rm = Isa.bv 3 rm := by
    simp only [Enc.decodeA, Enc.decode, hmodrm, Option.getD_some]
  have hd_ip : (e.decodeA pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  have hd_reg : (e.decodeA pc σ.ds).context.rex_r4 ++ (e.decodeA pc σ.ds).context.rex_r3 ++
      (e.decodeA pc σ.ds).reg = idx d := by
    simp only [Enc.decodeA, Enc.contextA, Enc.decode, Enc.context, hmodrm, hrexR, Option.getD_some, idx_bits]
  have hd_lock : (e.decodeA pc σ.ds).context.lock_prefix_present = false := rfl
  simp only [step, Form.MOVBE_GPRv_MEMv, hd_as, hd_os, hd_mod, hd_rm, hd_ip, hd_reg]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hH, cond_LockPrefix_run, hd_lock, Bool.false_eq_true, ite_false,
    rep_cond_false e pc σ.ds hrep, Outcome.bind_assoc, movbeLoadTail, run_bind]

theorem movbeLoadTail_run (w : Width) (hw : Wide w) (d : Reg64) (σ : St) (h : Inv σ) (nip : BitVec 64)
    (v : BitVec w.bits) :
    (movbeLoadTail w d nip ⟨w.bits, v⟩).run (resetStep σ) = .ok ((), regPost w d (bswapK w v) σ nip) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  simp only [movbeLoadTail, run_bind, Outcome.bind, run_Next_IP_write, Instr_MOVBE_run w hw]
  rw [Write_GPR_run_w { resetStep σ with nextIp := _ } hlma hcs d w hw]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- The spec's `movbe m, r` form (`0F 38 F1 /r`), up to the store. -/
theorem MOVBE_MEMv_GPRv_step (w : Width) (hw : Wide w) (s : Reg64) (σ : St) (h : Inv σ) (pc : BitVec 64)
    (e : Enc) (md rm : Nat) (hmodrm : e.fields.modrm = some (md, s.num % 8, rm)) (hrexR : e.fields.rexR = s.num / 8)
    (hrep : e.fields.rep = none) (ho : e.operandSize = w.bits) {aw : Width} (haw : AddrW aw)
    (hasz : e.fields.asz = (aw == .W32)) (addr nip : BitVec 64) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip nip
      addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (Form.MOVBE_MEMv_GPRv (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Write seg ⟨64, addr⟩ ⟨w.bits, bswapK w ((σ.gpr s.fin).setWidth w.bits)⟩).run
          (popStart σ nip)).bind fun r => setMemTail.run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hlma := h.longMode.2; have hcs := h.cs64
  have hd_as : (e.decodeA pc σ.ds).address_size = aw.bits := e.addressSize_eq haw hasz
  have hd_os : (e.decodeA pc σ.ds).operand_size = w.bits := by simp [Enc.decodeA, Enc.decode, ho]
  have hd_mod : (e.decodeA pc σ.ds).mod = Isa.bv 2 md := by
    simp only [Enc.decodeA, Enc.decode, hmodrm, Option.getD_some]
  have hd_rm : (e.decodeA pc σ.ds).rm = Isa.bv 3 rm := by
    simp only [Enc.decodeA, Enc.decode, hmodrm, Option.getD_some]
  have hd_ip : (e.decodeA pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  have hd_reg : (e.decodeA pc σ.ds).context.rex_r4 ++ (e.decodeA pc σ.ds).context.rex_r3 ++
      (e.decodeA pc σ.ds).reg = idx s := by
    simp only [Enc.decodeA, Enc.contextA, Enc.decode, Enc.context, hmodrm, hrexR, Option.getD_some, idx_bits]
  have hd_lock : (e.decodeA pc σ.ds).context.lock_prefix_present = false := rfl
  simp only [step, Form.MOVBE_MEMv_GPRv, hd_as, hd_os, hd_mod, hd_rm, hd_ip, hd_reg]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind]
  rw [Read_GPR_run (resetStep σ) hlma hcs]
  simp only [Outcome.bind, hH, slice_low, cond_LockPrefix_run, hd_lock, Bool.false_eq_true, ite_false, run_bind,
    rep_cond_false e pc σ.ds hrep, run_Next_IP_write, Instr_MOVBE_run w hw]
  rfl

/-! ## Soundness and completeness -/

/-- Kraken's `movbe r, m` matches Intel's spec at 16, 32 and 64 bits, for every memory operand in
scope, at either address size. -/
theorem movbe_rm_matches {aw : Width} (haw : AddrW aw) (w : Width) (hw : Wide w) (d : Reg64) (m : AddrExpr) :
    MatchesSDM (.regular aw w (.movbe (.reg (.low d w)) (.mem m))) := by
  refine matches_of_memA _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => MemStepG.ofPicks ?_
  obtain ⟨hform, ho, hasz, hrep, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_movbe haw w hw true d m choice _ e he
  obtain ⟨dp, hd, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) hB hX aw haw pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  obtain ⟨seg, hseg, hstep⟩ :=
    MOVBE_GPRv_MEMv_step w d σ p.lower.toBitVec e md rm hrm hR hrep ho haw hasz _ _ hEA
  refine ⟨_, w, seg, _, .Memory_Read, _, false,
    fun i _ => regPost w d (bswapK w (BitVec.ofInt w.bits i)) σ p.upper.toBitVec,
    fun i _ => ⟨s₀.setReg (.low d w) (bswapK w (BitVec.ofInt w.bits i)), p.upper⟩,
    Inv_resetStep σ hinv, Rel_resetStep _ σ hrel, hseg, by decide,
    by simp only [Sdm.runAtA, hform, ite_true]; exact hstep, interp_movbe_rm _ m s₀ p dp hd, fun i _ => ?_⟩
  have hr := regPost_rel w hw d (bswapK w (BitVec.ofInt w.bits i)) s₀ σ p.upper _ hinv hrel
  refine ⟨?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩
  rw [movbeLoadTail_run w hw d σ hinv _ _]
  exact Outcome.picks_ok false fun _ => ((), regPost w d (bswapK w (BitVec.ofInt w.bits i)) σ p.upper.toBitVec)

/-- Kraken's `movbe m, r` matches Intel's spec at 16, 32 and 64 bits, for every memory operand in
scope, at either address size: nothing is read first, and the store faults on both sides or on
neither. -/
theorem movbe_mr_matches {aw : Width} (haw : AddrW aw) (w : Width) (hw : Wide w) (m : AddrExpr) (s : Reg64) :
    MatchesSDM (.regular aw w (.movbe (.mem m) (.reg (.low s w)))) := by
  refine matches_of_faultA _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ?_
  obtain ⟨hform, ho, hasz, hrep, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_movbe haw w hw false s m choice _ e he
  obtain ⟨dp, hd, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) hB hX aw haw pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  obtain ⟨seg, hseg, hstep⟩ :=
    MOVBE_MEMv_GPRv_step w hw s σ hinv p.lower.toBitVec e md rm hrm hR hrep ho haw hasz _ _ hEA
  have hx : (σ.gpr s.fin).setWidth w.bits = s₀.regs.get (.low s w) := by rw [Reg64s.get_low, hrel.gpr]
  refine movStore_step _ e s₀ p σ hinv hrel w seg hseg _ (bswapK w (s₀.regs.get (.low s w))) ?_
    (interp_movbe_mr m _ s₀ p dp hd)
  simp only [Sdm.runAtA, hform, Bool.false_eq_true, ite_false]
  rw [show FormName.MOVBE_MEMv_GPRv.run = Form.MOVBE_MEMv_GPRv from rfl, hstep, hx]

/-- Each `movbe` shape the encoder emits has one row. -/
theorem movbe_rm_placeable (w : Width) (d : Reg w) (m : AddrExpr) :
    Placeable (.regular .W64 w (.movbe (.reg d) (.mem m))) := by
  cases w <;> first
    | exact placeable_of_one_row _ _ fun _ => rfl
    | exact placeable_of_no_rows _ fun _ => rfl

theorem movbe_mr_placeable (w : Width) (m : AddrExpr) (s : Reg w) :
    Placeable (.regular .W64 w (.movbe (.mem m) (.reg s))) := by
  cases w <;> first
    | exact placeable_of_one_row _ _ fun _ => rfl
    | exact placeable_of_no_rows _ fun _ => rfl

end KrakenSDM.Spec
