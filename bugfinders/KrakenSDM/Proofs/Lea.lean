module

public import KrakenSDM.Proofs.Movx

open Kraken.X64

/-!
# `lea`

Soundness and completeness of Kraken's `lea` (`8D /r`) at 16, 32 and 64 bits, for every memory
operand in scope, at either address size. Neither side accesses memory: the spec's `Instr_LEA`
slices the effective address, computed at the address size and zero-extended to 64 bits, to the
operand size; Kraken zero-extends or truncates the address, computed at the address size, to the
operand size; and at 32 bits both zero the upper half of the register.
-/

@[expose] public section

namespace KrakenSDM.Spec

/-- Truncating to `n ≤ 64` bits through 64 bits is truncating directly. -/
theorem setWidth_via64 {a : Nat} (y : BitVec a) (ha : a ≤ 64) (n : Nat) :
    (y.setWidth 64).setWidth n = y.setWidth n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le y.isLt (Nat.pow_le_pow_right (by decide) ha))]

theorem interp_lea [Labels] {aw w : Width} (dr : Reg w) (m : AddrExpr) (st : MachineData) (p : Std.Rco Int64)
    (dp : Int64) (hd : m.disp.interp! p = dp) (post : MachineState → Prop) :
    (Kraken.run (.regular aw w (.lea dr m)) st p).All post ↔
      post ⟨st.setReg dr ((memAddrA aw st.regs.get64 p.upper.toBitVec m dp).setWidth w.bits), p.upper⟩ := by
  simp only [Kraken.run, Instr.interp, Operation.interp, Kraken.Effects.All]
  simp only [interp_addrA hd, BitVec.zeroExtend_eq_setWidth]
  rw [memAddrA, setWidth_via64 _ (by cases aw <;> decide)]

/-- `leaRows` without a `67` is `leaRows`. -/
theorem leaRows_withAsz_false (w : Width) (d : Reg w) (m : AddrExpr) :
    (leaRows w d m).map (·.withAsz false) = leaRows w d m := by
  unfold leaRows; split <;> rfl

/-- The rows of `lea r, m` at address size `aw`: those at 64 bits, with a `67` at 32. -/
theorem lea_rows {aw : Width} (haw : AddrW aw) (w : Width) (d : Reg w) (m : AddrExpr) (val : Val) (r : Row)
    (hr : r ∈ rows (.regular aw w (.lea d m)) val) :
    r ∈ (leaRows w d m).map (·.withAsz (aw == .W32)) := by
  rcases haw with rfl | rfl
  · rw [show rows (.regular .W32 w (.lea d m)) val = rows32 (some m) (leaRows w d m) from rfl] at hr
    unfold rows32 at hr
    split at hr
    · exact hr
    · cases hr
  · rw [rows_lea] at hr
    rw [show (Width.W64 == Width.W32) = false from rfl, leaRows_withAsz_false]; exact hr

theorem encode_lea {aw : Width} (haw : AddrW aw) (w : Width) (hw : Wide w) (d : Reg64) (m : AddrExpr)
    (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular aw w (.lea (.low d w) m)) choice val = some e) :
    e.form = .LEA_GPRv_AGEN ∧ e.operandSize = w.bits ∧ e.fields.asz = (aw == .W32) ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, d.num % 8, rm) ∧ e.fields.rexR = d.num / 8 ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ [] ∧
      e.bytes.length ≤ 15 := by
  obtain ⟨r, hr, wide, he⟩ := mem_encodings (mem_of_encode he)
  have hr := lea_rows haw w _ m val r hr
  generalize (aw == .W32) = a at hr ⊢
  have h8 : (w == .W8) = false := by cases w <;> first | exact absurd hw id | rfl
  simp only [leaRows, h8, Bool.false_eq_true, ite_false, List.map_cons, List.map_nil, List.mem_singleton] at hr
  subst hr
  obtain ⟨hf, ho, -, md, rm, b, x, tail, hm, hfl, pre, hpre, hb, h15⟩ :=
    encode_mem_rowA val wide _ _ _ _ a rfl (FormName.opcodeBytes_length _) _ (Place.ofReg_inReg (Reg.low d w)) m []
      (pre_len_le _ _) (Or.inl ⟨by simp [Row.withAsz, row, formRow, FormName.digits, form_encoding], rfl⟩) e he
  simp only [Place.regBits_ofReg, regNum_low_fst] at hfl
  refine ⟨by simp [hf, Row.withAsz, row, formRow], ?_, by simp [hfl], wide, md, rm, b, x, tail, hm, by simp [hfl],
    by simp [hfl], by simp [hfl], by simp [hfl], pre, hpre, hb, h15⟩
  rw [ho]; cases w <;> first | exact absurd hw id |
    simp (config := {decide := true}) [Row.withAsz, row, formRow, form_encoding, FormEncoding.sizeFor]

/-- The spec's `lea` (`8D /r`) at address size `aw` (with a `67` exactly at 32): no memory access;
the effective address, truncated to the operand size, is written to the register. -/
theorem LEA_run (w : Width) (hw : Wide w) (d : Reg64) (σ : St) (h : Inv σ) (pc : BitVec 64) (e : Enc)
    (md rm : Nat) (hmodrm : e.fields.modrm = some (md, d.num % 8, rm)) (hrexR : e.fields.rexR = d.num / 8)
    (ho : e.operandSize = w.bits) {aw : Width} (haw : AddrW aw) (hasz : e.fields.asz = (aw == .W32))
    (addr nip : BitVec 64) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip nip
      addr u) :
    (step (Form.LEA_GPRv_AGEN (e.decodeA pc σ.ds))).run σ = .ok ((), regPost w d (addr.setWidth w.bits) σ nip) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  obtain ⟨ea, seg, rr, hE, -, hH⟩ := hEA
  obtain ⟨hd_as, hd_os, hd_mod, hd_rm, hd_ip⟩ := mi_decodeA e pc σ.ds md _ rm hmodrm w ho haw hasz
  have hd_reg : (e.decodeA pc σ.ds).context.rex_r4 ++ (e.decodeA pc σ.ds).context.rex_r3 ++
      (e.decodeA pc σ.ds).reg = idx d := by
    simp only [Enc.decodeA, Enc.contextA, Enc.decode, Enc.context, hmodrm, hrexR, Option.getD_some, idx_bits]
  have hd_lock : (e.decodeA pc σ.ds).context.lock_prefix_present = false := rfl
  simp only [step, Form.LEA_GPRv_AGEN, hd_as, hd_os, hd_mod, hd_rm, hd_ip, hd_reg]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hH, cond_LockPrefix_run, hd_lock, Bool.false_eq_true, ite_false, run_bind,
    run_Next_IP_write, Instr_LEA, Id.run, slice_low, pure]
  rw [show ({ resetStep σ with nextIp := nip } : St) = { resetStep σ with nextIp := nip } from rfl]
  rw [Write_GPR_run_w { resetStep σ with nextIp := _ } hlma hcs d w hw]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- Kraken's `lea r, m` matches Intel's spec at 16, 32 and 64 bits, for every memory operand in
scope, at either address size. Nothing is read; both sides write the address, computed at the
address size, truncated to the operand size. -/
theorem lea_matches {aw : Width} (haw : AddrW aw) (w : Width) (hw : Wide w) (d : Reg64) (m : AddrExpr) :
    MatchesSDM (.regular aw w (.lea (.low d w) m)) := by
  refine matches_of_stepA _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨hform, ho, hasz, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_lea haw w hw d m choice _ e he
  obtain ⟨dp, hd, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) hB hX aw haw pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  have hr := regPost_rel w hw d ((memAddrA aw s₀.regs.get64 p.upper.toBitVec m dp).setWidth w.bits) s₀ σ p.upper _
    hinv hrel
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩, fun post => interp_lea _ m s₀ p dp hd post⟩
  simp only [Sdm.runAtA, hform]
  rw [show FormName.LEA_GPRv_AGEN.run = Form.LEA_GPRv_AGEN from rfl,
    LEA_run w hw d σ hinv _ e md rm hrm hR ho haw hasz _ _ hEA]
  exact Outcome.picks_ok false fun _ => ((), regPost w d _ σ p.upper.toBitVec)

theorem lea_placeable (w : Width) (d : Reg w) (m : AddrExpr) : Placeable (.regular .W64 w (.lea d m)) := by
  cases w
  · exact placeable_of_no_rows _ fun _ => rfl
  all_goals exact placeable_of_one_row _ _ fun _ => rfl

end KrakenSDM.Spec
