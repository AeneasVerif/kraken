module

public import KrakenSDM.Proofs.Bswap

open Kraken.X64

/-!
# `cbw` and `cwd`

Soundness and completeness of Kraken's `cbw` (`cbw`, `cwde`, `cdqe`: `98`) and `cwd` (`cwd`, `cdq`,
`cqo`: `99`) at 16, 32 and 64 bits, the widths with an encoding. `cbw` sign-extends the low half of
the accumulator into all of it (`SIGNEXTEND1`); `cwd` writes the sign of the accumulator to every
bit of RDX at the same width (`SIGNEXTEND2`: the upper half of the doubled value). Both sides write
the register as `mov` does (`Merge_GPR`, `wr`): at 16 bits the rest of the register is kept, at 32
bits it is zeroed. No flag changes.
-/

@[expose] public section

namespace KrakenSDM.Spec

/-- Kraken's `cbw` (`cwd` if `cwd`). -/
def cbwOp (cwd : Bool) (w : Width) : Operation w := if cwd then .cwd else .cbw

/-- The register `cbw` (`cwd` if `cwd`) writes. -/
def cbwDst (cwd : Bool) : Reg64 := if cwd then .rdx else .rax

/-- The value `cbw` (`cwd` if `cwd`) writes at width `w`, given RAX. -/
def cbwVal (cwd : Bool) (w : Width) (x : BitVec 64) : BitVec w.bits :=
  if cwd then BitVec.fill w.bits (x.setWidth w.bits).msb else (x.take (w.bits / 2)).signExtend w.bits

/-- The upper half of a sign-extension to twice the width is the sign, in every bit. -/
theorem signExtend_upper (n m : Nat) (hm : m = n * 2) (y : BitVec n) :
    ((y.signExtend m) >>> n).setWidth n = BitVec.fill n y.msb := by
  subst hm
  ext i hi
  simp [BitVec.getLsbD_signExtend, BitVec.fill, BitVec.msb_eq_getLsbD_last]
  have h1 : n + i < n * 2 := by omega
  have h2 : ¬ n + i < n := by omega
  by_cases hb : y.getLsbD (n - 1) <;> simp [hb, h1, h2, BitVec.neg_one_eq_allOnes]

theorem setWidth_eq_take (n : Nat) (x : BitVec 64) : x.setWidth n = x.extractLsb' 0 n := by
  ext i hi; simp

/-- Kraken's `cbw` and `cwd`: write `cbwVal` and fall through. -/
theorem interp_cbw [Labels] (cwd : Bool) (w : Width) (st : MachineData) (p : Std.Rco Int64)
    (post : MachineState → Prop) :
    (Kraken.run (.regular .W64 w (cbwOp cwd w)) st p).All post ↔
      post ⟨st.setReg (.low (cbwDst cwd) w) (cbwVal cwd w (st.regs.get64 .rax)), p.upper⟩ := by
  cases cwd
  · rfl
  · show post _ ↔ post _
    rw [Reg64s.get_low]; rfl

/-- What `encode` gives for `cbw` and `cwd`: 16, 32 or 64 bits, `98` or `99` with `66` or `REX.W`. -/
theorem encode_cbw (cwd : Bool) (w : Width) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular .W64 w (cbwOp cwd w)) choice val = some e) :
    Wide w ∧ e.form = cbwForm cwd w ∧ e.bytes.length = e.ipOffset ∧ e.fields.rexW = (w == .W64) ∧
      e.fields.osz = (w == .W16) := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  cases cwd <;> cases w <;>
    simp (config := {decide := true}) only [cbwOp, instr_eqns, cbwRows, cbwForm, ite_true, ite_false,
      List.mem_singleton, List.not_mem_nil] at hr
  all_goals first
    | exact absurd hr id
    | (subst hr
       simp [Row.encode, row, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor,
         form_encoding, escOf, Fields.finish, Fields.rex?] at hm
       subst hm
       simp (config := {decide := true}) [Wide])

theorem SIGNEXTEND1_run (w : Width) (hw : Wide w) {n : Int} (hn : n = w.bits := by rfl) (σ : St) :
    (Instr_SIGNEXTEND1 n).run σ =
      .ok ((), { σ with
        gpr := update σ.gpr Reg64.rax.fin (wr w (σ.gpr Reg64.rax.fin) (cbwVal false w (σ.gpr Reg64.rax.fin))) }) := by
  subst hn
  cases w <;> try exact absurd hw id
  all_goals simp [Instr_SIGNEXTEND1, RAX, gprRead, Isa.div, Isa.Sign_Extend, Write_RAX, RAX_write, gprWrite,
    Merge_GPR, wr, replaceLow16, Bits.as_zext32, cbwVal, BitVec.take, setWidth_eq_take] <;> rfl

theorem SIGNEXTEND2_run (w : Width) (hw : Wide w) {n : Int} (hn : n = w.bits := by rfl) (σ : St) :
    (Instr_SIGNEXTEND2 n).run σ =
      .ok ((), { σ with
        gpr := update σ.gpr Reg64.rdx.fin (wr w (σ.gpr Reg64.rdx.fin) (cbwVal true w (σ.gpr Reg64.rax.fin))) }) := by
  subst hn
  cases w <;> try exact absurd hw id
  all_goals simp [Instr_SIGNEXTEND2, RAX, RDX, gprRead, Isa.Sign_Extend, Write_RDX, RDX_write, gprWrite,
    Merge_GPR, wr, replaceLow16, Bits.as_zext32, cbwVal, Isa.setSlice_mk, Bits.as_mk]
  · rw [signExtend_upper 16 32 rfl]; rfl
  · rw [signExtend_upper 32 64 rfl]; rfl
  · rw [signExtend_upper 64 128 rfl]; rfl

theorem cbw_step (cwd : Bool) (w : Width) (hw : Wide w) (σ : St) (pc : BitVec 64) (e : Enc)
    (hf : e.form = cbwForm cwd w) (hW : e.fields.rexW = (w == .W64)) (hO : e.fields.osz = (w == .W16)) :
    Sdm.runAt e pc σ =
      .ok ((), regPost w (cbwDst cwd) (cbwVal cwd w (σ.gpr Reg64.rax.fin)) σ (pc + BitVec.ofNat 64 e.ipOffset)) := by
  have hip : (e.decode pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  have hctx : (e.decode pc σ.ds).context = e.context σ.ds := rfl
  have hl : (e.context σ.ds).lock_prefix_present = false := rfl
  have hos : (e.context σ.ds).osz_prefix_present = (w == .W16) := by simp [Enc.context, hO]
  have hrw : (e.context σ.ds).rex_w.v.toNat = (w == .W64).toNat := by
    rw [show (e.context σ.ds).rex_w = Isa.bv 1 e.fields.rexW.toNat from rfl, hW]
    cases w <;> rfl
  simp only [Sdm.runAt, hf, step, run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  generalize e.context σ.ds = c at hctx hl hos hrw
  cases w <;> try exact absurd hw id
  all_goals cases cwd
  all_goals simp only [cbwForm, ite_true, ite_false, Bool.false_eq_true, FormName.run_CBW_2, FormName.run_CWDE_2,
      FormName.run_CDQE, FormName.run_CWD_2, FormName.run_CDQ_2, FormName.run_CQO, Form.CBW_2, Form.CWDE_2,
      Form.CDQE, Form.CWD_2, Form.CDQ_2, Form.CQO, hip, hctx]
  all_goals simp only [show (Width.W16 == Width.W64) = false from rfl,
    show (Width.W32 == Width.W64) = false from rfl,
    show (Width.W64 == Width.W64) = true from rfl, show (Width.W16 == Width.W16) = true from rfl,
    show (Width.W32 == Width.W16) = false from rfl, show (Width.W64 == Width.W16) = false from rfl,
    Bool.toNat_false, Bool.toNat_true] at hrw hos
  all_goals simp only [run_bind, cond_LockPrefix_run, hl, cond_VEX_W_0, cond_VEX_W_1, cond_OSZ_Prefix, run_pure,
    hrw, hos, Outcome.bind, Bool.false_eq_true, ite_false, run_Next_IP_write, show (0 == 1) = false from rfl,
    show (1 == 0) = false from rfl, SIGNEXTEND1_run .W16 trivial (n := 16),
    SIGNEXTEND1_run .W32 trivial (n := 32), SIGNEXTEND1_run .W64 trivial (n := 64),
    SIGNEXTEND2_run .W16 trivial (n := 16), SIGNEXTEND2_run .W32 trivial (n := 32),
    SIGNEXTEND2_run .W64 trivial (n := 64), run_Branch_Taken, run_Next_IP, run_RIP_write]
  all_goals rfl

/-- Kraken's `cbw` and `cwd` match Intel's spec, at 16, 32 and 64 bits (every width with an
encoding). -/
theorem cbw_matches' (cwd : Bool) (w : Width) : MatchesSDM (.regular .W64 w (cbwOp cwd w)) := by
  refine matches_of_step _ (fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩) (by cases cwd <;> rfl)
  obtain ⟨hw, hf, hlen, hW, hO⟩ := encode_cbw cwd w choice _ e he
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  have hx : σ.gpr Reg64.rax.fin = s₀.regs.get64 .rax := hrel.gpr .rax
  have hr := regPost_rel w hw (cbwDst cwd) (cbwVal cwd w (s₀.regs.get64 .rax)) s₀ σ p.upper _ hinv hrel
  have hrun : Sdm.runAt e p.lower.toBitVec σ =
      .ok ((), regPost w (cbwDst cwd) (cbwVal cwd w (s₀.regs.get64 .rax)) σ p.upper.toBitVec) := by
    rw [cbw_step cwd w hw σ _ e hf hW hO, hu, hx]
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩,
    fun post => interp_cbw cwd w s₀ p post⟩
  rw [hrun]
  exact Outcome.picks_ok false
    fun _ => ((), regPost w (cbwDst cwd) (cbwVal cwd w (s₀.regs.get64 .rax)) σ p.upper.toBitVec)

theorem cbw_matches (w : Width) : MatchesSDM (.regular .W64 w .cbw) := cbw_matches' false w
theorem cwd_matches (w : Width) : MatchesSDM (.regular .W64 w .cwd) := cbw_matches' true w

theorem cbw_placeable (w : Width) : Placeable (.regular .W64 w .cbw) :=
  placeable_of_noMem _ (cbwRows false w) (fun _ => rfl) (by cases w <;> rows_noMem [cbwRows])
theorem cwd_placeable (w : Width) : Placeable (.regular .W64 w .cwd) :=
  placeable_of_noMem _ (cbwRows true w) (fun _ => rfl) (by cases w <;> rows_noMem [cbwRows])

end KrakenSDM.Spec
