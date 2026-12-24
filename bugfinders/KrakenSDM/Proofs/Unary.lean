module

public import KrakenSDM.Proofs.AddMem
public import KrakenSDM.Proofs.UnaryForms
public import KrakenSDM.Proofs.Placeable
import all Kraken.Mem

open Kraken.X64

/-!
# One-operand ALU operations: `inc`, `dec`, `neg`, `not`

Soundness and completeness of Kraken's `inc`, `dec`, `neg` and `not` at every width, into a
register (every 8-bit register an assembler accepts, and `low` registers at 16, 32 and 64 bits)
and into every memory operand in scope, read-modify-write. The four spec operations have forms that
differ only in the operation they call, so, as for `Alu`, `Unary` abstracts the call and each
proof holds for all four:

- `inc` and `dec` keep CF and set OF, SF, ZF, AF and PF;
- `neg` sets CF to whether the operand is nonzero, and the other five;
- `not` changes no flag (its spec operation is pure: `Unary.not` wraps it in `pure`).
-/

@[expose] public section

namespace KrakenSDM.Spec

/-! ## Flags -/

theorem getLsbD_setFlag (i j : Nat) (hi : i < 64) (c : Bool) (r : BitVec 64) :
    (setFlag i c r).getLsbD j = if j = i then c else r.getLsbD j := by
  simp only [setFlag]
  by_cases hj : j < 64
  · by_cases h : j = i
    · subst h; cases c <;> simp [hj]
    · rcases Nat.lt_or_gt_of_ne h with h' | h'
      · cases c <;> simp [hj, h', h]
      · have h1 : ¬ j < i := by omega
        have h2 : j - i ≠ 0 := by omega
        cases c <;> simp [hj, h1, h2, h]
  · simp [BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt hj)]; omega

theorem setFlag_self (i : Nat) (hi : i < 64) (r : BitVec 64) : setFlag i (r.getLsbD i) r = r := by
  ext j hj
  rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem, getLsbD_setFlag i j hi]
  split <;> simp_all

/-- `aluFlags` that sets CF to its old value writes only the other five flags. -/
theorem aluFlags_keep_cf {n} (r : BitVec 64) (v : BitVec n) (af of : Bool) :
    aluFlags r v (r.getLsbD 0) af of =
      (r |> setFlag 11 of |> setFlag 7 v.msb |> setFlag 6 (v == 0) |> setFlag 4 af |>
        setFlag 2 (Isa.Is_Parity_Even ⟨8, v.setWidth 8⟩)) := by
  simp only [aluFlags, setStatus]
  conv => lhs; rw [show r.getLsbD 0 = (r |> setFlag 11 of |> setFlag 7 v.msb |> setFlag 6 (v == 0) |> setFlag 4 af |>
        setFlag 2 (Isa.Is_Parity_Even ⟨8, v.setWidth 8⟩)).getLsbD 0 by
      simp only [getLsbD_setFlag _ 0 (by decide : 2 < 64), getLsbD_setFlag _ 0 (by decide : 4 < 64),
        getLsbD_setFlag _ 0 (by decide : 6 < 64), getLsbD_setFlag _ 0 (by decide : 7 < 64),
        getLsbD_setFlag _ 0 (by decide : 11 < 64)]
      rfl]
  exact setFlag_self 0 (by decide) _

/-- `RFLAGS` `r` after a one-operand operation with result `v`: the status flags as `aluFlags`
sets them if `flags`, else unchanged. -/
def unFlags (flags : Bool) {n} (r : BitVec 64) (v : BitVec n) (cf af of : Bool) : BitVec 64 :=
  if flags then aluFlags r v cf af of else r

/-- Kraken's status flags `st` after a one-operand operation with result `v`. -/
def unStatus (flags : Bool) (st : StatusFlags) {n} (v : BitVec n) (cf af of : Bool) : StatusFlags :=
  if flags then StatusFlags.from_result v ⟨cf, af, of⟩ else st

theorem flagsOf_unFlags (flags : Bool) {n} (r : BitVec 64) (v : BitVec n) (cf af of : Bool) :
    flagsOf (unFlags flags r v cf af of) = unStatus flags (flagsOf r) v cf af of := by
  cases flags
  · rfl
  · exact flagsOf_aluFlags r v cf af of

@[simp] theorem unFlags_ac (flags : Bool) {n} (r : BitVec 64) (v : BitVec n) (cf af of : Bool) :
    (unFlags flags r v cf af of).getLsbD 18 = r.getLsbD 18 := by
  cases flags
  · rfl
  · exact setStatus_ac _ _ _ _ _ _ _

@[simp] theorem unFlags_df (flags : Bool) {n} (r : BitVec 64) (v : BitVec n) (cf af of : Bool) :
    (unFlags flags r v cf af of).getLsbD 10 = r.getLsbD 10 := by
  cases flags
  · rfl
  · exact setStatus_df _ _ _ _ _ _ _

@[simp] theorem signed_zero (n : Nat) : (0#n).signed = 0 := by simp [BitVec.signed]
@[simp] theorem take_zero (n m : Nat) : (0#n).take m = 0#m := by simp [BitVec.take]
@[simp] theorem unsigned_zero (n : Nat) : (0#n).unsigned = 0 := by simp [BitVec.unsigned]

/-- `neg`'s AF: the spec's borrow into bit 4 of `0 - x` is whether `x`'s low nibble is nonzero. -/
theorem neg_af {n} (hn : 4 ≤ n) (x : BitVec n) :
    (((-x).take 4).unsigned != - (x.take 4).unsigned) = (x.take 4 != 0) := by
  simp only [BitVec.take, BitVec.unsigned, extractLsb'_zero, BitVec.setWidth_neg_of_le hn]
  generalize x.setWidth 4 = y
  revert y; decide

/-! ## The operations -/

/-- A one-operand operation, as Kraken's `kop dst` and as the spec's `instr`, which agree: on the
carry flag `c` before the operation and value `x` both compute `res x`, and, if `flags`, set the
status flags from `cf c x`, `af x` and `of x`; otherwise they leave them. `op` gives the encoder's
forms, whose encoding strings are `opc /digit` (8 bits) and `opc+1 /digit`, and each form is the
abstracted `un*` code at `instr`. -/
structure Unary where
  op : UnOp
  opc : Nat
  digit : Nat
  enc : op.r8.encoding = aluEnc opc (some (some digit)) false true ∧
    op.m8.encoding = aluEnc opc (some (some digit)) true true ∧
    op.rv.encoding = aluEnc (opc + 1) (some (some digit)) false false ∧
    op.mv.encoding = aluEnc (opc + 1) (some (some digit)) true false
  kop : ∀ {w}, RegOrMem w → Operation w
  instr : Int → Bits → M Bits
  flags : Bool
  res : ∀ {n}, BitVec n → BitVec n
  cf : ∀ {n}, Bool → BitVec n → Bool
  af : ∀ {n}, BitVec n → Bool
  of : ∀ {n}, BitVec n → Bool
  run : ∀ (n : Nat), 8 ≤ n → ∀ (x : BitVec n) (σ : St),
    (instr n ⟨n, x⟩).run σ = .ok (⟨n, res x⟩,
      { σ with rflags := (unFlags flags σ.rflags (res x) (cf (σ.rflags.getLsbD 0) x) (af x) (of x)) })
  interp : ∀ [Labels] [AddressSize] {w} (dst : RegOrMem w) (p : Std.Rco Int64) (s : MachineData)
      (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects),
    Operation.interp (kop dst) p s next jmp =
      RegOrMem.interp dst s p (fun x s =>
        { s with status := unStatus flags s.status (res x) (cf s.status.cf x) (af x) (of x) }.set dst (res x) p next)
  rows : ∀ w (dst : RegOrMem w) (val : Val), rows (.regular .W64 w (kop dst)) val = unRows op w dst
  /-- At a 32-bit address size, the rows at 64 bits with a `67` (`rows32`). -/
  rows32 : ∀ w (dst : RegOrMem w) (val : Val),
    KrakenSDM.Spec.rows (.regular .W32 w (kop dst)) val = rows32 dst.mem? (unRows op w dst) := by intros; rfl
  f_r8 : op.r8.run = unR8 instr
  f_rv : op.rv.run = unRv instr
  f_m8 : op.m8.run = unM8 instr
  f_mv : op.mv.run = unMv instr
  /-- `kop` is legacy-encoded (for `addr64_tac`). -/
  kop_vex : ∀ {w} (d : RegOrMem w), (kop d).vex = false := by intros; rfl

attribute [op_legacy] Unary.kop_vex

/-- `inc`: CF is kept. -/
def Unary.inc : Unary where
  op := .inc
  opc := 0xFE
  digit := 0
  enc := ⟨rfl, rfl, rfl, rfl⟩
  kop := .inc
  instr := Instr_INC
  flags := true
  res x := x + 1
  cf c _ := c
  af x := ((x + 1).take 4).unsigned != (x.take 4).unsigned + 1
  of x := (x + 1).signed != x.signed + 1
  run n hn x σ := by
    have h := Add_eq_c n (by omega) x 0 true
    have hz : Isa.Zero (n : Int) = ⟨n, 0⟩ := by simp [Isa.Zero]
    have hb : Isa.bv 1 0x1 = ⟨1, BitVec.ofBool true⟩ := rfl
    simp only [Instr_INC, run_bind, run_RFLAGS, Outcome.bind, hz, hb, h]
    simp only [unFlags, ↓reduceIte]; rw [aluFlags_keep_cf]
    simp [RFLAGS_Type.set_OF, RFLAGS_Type.set_SF, RFLAGS_Type.set_ZF, RFLAGS_Type.set_AF, RFLAGS_Type.set_PF,
      setFlag, BitVec.unsigned, BitVec.signed, BitVec.take, extractLsb'_zero]
    have haf : ((((x.toNat : Int) + 1) % 2 ^ n % 16 != (x.toNat : Int) % 16 + 1)) =
        ((x.toNat + 1) % 2 ^ n % 16 != x.toNat % 16 + 1) := by
      rw [show ((x.toNat : Int) + 1) % 2 ^ n % 16 = (((x.toNat + 1) % 2 ^ n % 16 : Nat) : Int) by push_cast; rfl,
        show (x.toNat : Int) % 16 + 1 = ((x.toNat % 16 + 1 : Nat) : Int) by push_cast; rfl, bne_natCast]
    rw [haf]
  interp _ _ _ _ _ := rfl
  rows _ _ _ := rfl
  f_r8 := rfl
  f_rv := rfl
  f_m8 := rfl
  f_mv := rfl

/-- `dec`: CF is kept. -/
def Unary.dec : Unary where
  op := .dec
  opc := 0xFE
  digit := 1
  enc := ⟨rfl, rfl, rfl, rfl⟩
  kop := .dec
  instr := Instr_DEC
  flags := true
  res x := x - 1
  cf c _ := c
  af x := ((x - 1).take 4).unsigned != (x.take 4).unsigned - 1
  of x := (x - 1).signed != x.signed - 1
  run n hn x σ := by
    have h := Subtract_eq_c n (by omega) x 0 true
    have hz : Isa.Zero (n : Int) = ⟨n, 0⟩ := by simp [Isa.Zero]
    have hb : Isa.bv 1 0x1 = ⟨1, BitVec.ofBool true⟩ := rfl
    simp only [Instr_DEC, run_bind, run_RFLAGS, Outcome.bind, hz, hb, h]
    simp only [unFlags, ↓reduceIte]; rw [aluFlags_keep_cf]
    simp [RFLAGS_Type.set_OF, RFLAGS_Type.set_SF, RFLAGS_Type.set_ZF, RFLAGS_Type.set_AF, RFLAGS_Type.set_PF, setFlag]
  interp _ _ _ _ _ := rfl
  rows _ _ _ := rfl
  f_r8 := rfl
  f_rv := rfl
  f_m8 := rfl
  f_mv := rfl

/-- `neg`: CF is whether the operand is nonzero. -/
def Unary.neg : Unary where
  op := .neg
  opc := 0xF6
  digit := 3
  enc := ⟨rfl, rfl, rfl, rfl⟩
  kop := .neg
  instr := Instr_NEG
  flags := true
  res x := -x
  cf _ x := x != 0
  af x := x.take 4 != 0
  of x := (-x).signed != - x.signed
  run n hn x σ := by
    have h := Subtract_eq n (by omega) 0 x
    have hz : Isa.Zero (n : Int) = ⟨n, 0⟩ := by simp [Isa.Zero]
    simp only [Instr_NEG, run_bind, run_RFLAGS, Outcome.bind, hz, h]
    simp only [unFlags, ↓reduceIte]
    simp [RFLAGS_Type.set_OF, RFLAGS_Type.set_SF, RFLAGS_Type.set_ZF, RFLAGS_Type.set_AF, RFLAGS_Type.set_PF,
      RFLAGS_Type.set_CF, aluFlags, setStatus, setFlag, neg_af (show 4 ≤ n by omega)]
    by_cases hx : x = 0#n
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hx)]; subst hx; simp [Isa.bv]
    · have hx' : (x != 0#n) = true := by simpa using hx
      rw [ite_eq_right_of_eq_false _ _ (eq_false hx)]; simp [hx', Isa.bv]
  interp _ _ _ _ _ := rfl
  rows _ _ _ := rfl
  f_r8 := rfl
  f_rv := rfl
  f_m8 := rfl
  f_mv := rfl

/-- `not`: no flag changes. -/
def Unary.not : Unary where
  op := .not
  opc := 0xF6
  digit := 2
  enc := ⟨rfl, rfl, rfl, rfl⟩
  kop := .not
  instr n x := pure (Instr_NOT n x)
  flags := false
  res x := ~~~x
  cf _ _ := false
  af _ := false
  of _ := false
  run n hn x σ := by
    simp [Instr_NOT, unFlags]
    rfl
  interp _ _ _ _ _ := rfl
  rows _ _ _ := rfl
  f_r8 := rfl
  f_rv := rfl
  f_m8 := rfl
  f_mv := rfl

/-- `Inv` survives a one-operand operation's changes: the only place in this file that lists `Inv`'s
fields. -/
theorem Inv_unFlags (σ : St) (h : Inv σ) (flags : Bool) {n} (v : BitVec n) (cf af o : Bool)
    (g : Fin 32 → BitVec 64) (m : Mem 64) (ip nip : BitVec 64) (bt : Bool) (dec : BitVec 32) :
    Inv { σ with
      gpr := g, mem := m, rflags := unFlags flags σ.rflags v cf af o
      rip := ip, nextIp := nip, branchTaken := bt, defaultErrorCode := dec } :=
  h.congr rfl (by rw [unFlags_ac])

/-! ## Into a register at 16, 32 or 64 bits -/

/-- The state after Intel's `U` on the low `w` bits of register `d`, ending at `nip`. -/
def unPost (U : Unary) (w : Width) (d : Reg64) (σ : St) (nip : BitVec 64) : St :=
  let x := (σ.gpr d.fin).setWidth w.bits
  { σ with
    gpr := update σ.gpr d.fin (wr w (σ.gpr d.fin) (U.res x))
    rflags := unFlags U.flags σ.rflags (U.res x) (U.cf (σ.rflags.getLsbD 0) x) (U.af x) (U.of x)
    rip := nip, nextIp := nip, branchTaken := false, defaultErrorCode := 0 }

/-- Kraken's state after `U` on the low `w` bits of register `d`. -/
def unK (U : Unary) (w : Width) (d : Reg64) (s : MachineData) (pc : Int64) : MachineState :=
  let x := s.regs.get (Reg.low d w)
  ⟨{ s with
      regs := s.regs.set (Reg.low d w) (U.res x)
      status := unStatus U.flags s.status (U.res x) (U.cf s.status.cf x) (U.af x) (U.of x) }, pc⟩

theorem un_rel (U : Unary) (w : Width) (hw : Wide w) (d : Reg64) (s : MachineData) (σ : St)
    (pc pc' : Int64) (hinv : Inv σ) (hrel : Rel ⟨s, pc'⟩ σ) :
    Inv (unPost U w d σ pc.toBitVec) ∧ Rel (unK U w d s pc) (unPost U w d σ pc.toBitVec) := by
  have hc : _ = s.status.cf := hrel.cf
  refine ⟨Inv_unFlags σ hinv _ _ _ _ _ _ _ _ _ _ _, ?_⟩
  obtain ⟨hg, hz, hfl, hdf, _, hm, hlow⟩ := id hrel
  refine { hrel with gpr := ?_, flags := ?_, df := ?_, pc := rfl }
  · intro r
    simp only [unK, unPost, update_fin, Reg64s.set_low _ _ w hw, Reg64s.get_low, Reg64s.get64_set64, hg]
  · simp only [unK, unPost, Reg64s.get_low, ← hg, hc, flagsOf_unFlags, hfl]
  · simp only [unPost, unFlags_df]; exact hdf

/-- The register fields of a one-operand form with opcode `op`, `/g` and ModRM register `rm`. -/
def unFields (w : Width) (op : UInt8) (g : Nat) (rm : Reg64) : Fields :=
  { osz := w == .W16, rexW := w == .W64, rexB := rm.num / 8, opcode := [op], modrm := some (3, g, rm.num % 8) }

/-- The spec's `U r/m` (`opc+1 /digit`), register form, at width `w`. -/
theorem UN_GPRv_run_w (U : Unary) (w : Width) (hw : Wide w) (d : Reg64) (σ : St) (h : Inv σ) (pc : BitVec 64)
    (e : Enc) (hf : e.fields = unFields w (UInt8.ofNat (U.opc + 1)) U.digit d) (ho : e.operandSize = w.bits) :
    (step (U.op.rv.run (e.decode pc σ.ds))).run σ = .ok ((), unPost U w d σ (pc + BitVec.ofNat 64 e.ipOffset)) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  rw [U.f_rv]
  simp only [step, unRv, Enc.decode, Enc.context, hf, unFields, ho, Option.getD_some, idx_bits]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  simp only [Read_GPR_run, hlma, hcs, run_bind, Outcome.bind, cond_LockPrefix_run,
    run_Next_IP_write, slice_low, U.run _ (Wide.le w hw), run_Branch_Taken, Bool.false_eq_true, ite_false]
  simp only [Write_GPR_run_w, hlma, hcs, hw]
  simp only [Outcome.bind, run_Next_IP, run_RIP_write, Bool.false_eq_true, ite_false, run_bind]
  rfl

theorem interp_un_r [Labels] (U : Unary) (w : Width) (d : Reg64) (st : MachineData) (p : Std.Rco Int64)
    (post : MachineState → Prop) :
    (Kraken.run (.regular .W64 w (U.kop (.reg (.low d w)))) st p).All post ↔ post (unK U w d st p.upper) := by
  simp only [Kraken.run, Instr.interp, Unary.interp, RegOrMem.interp, MachineData.set, MachineData.setReg, Kraken.Effects.All]
  rfl

/-- What `encode` gives for `U r` at a wide width: `opc+1 /digit`, with `66` for 16 bits and `REX.W`
for 64. -/
theorem encode_un_r (U : Unary) (w : Width) (hw : Wide w) (d : Reg64) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular .W64 w (U.kop (.reg (.low d w)))) choice val = some e) :
    e.operandSize = w.bits ∧ e.bytes.length = e.ipOffset ∧ e.form = U.op.rv ∧
      e.fields = unFields w (UInt8.ofNat (U.opc + 1)) U.digit d := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [U.rows] at hr
  obtain ⟨-, -, h3, -⟩ := U.enc
  cases w <;> try exact absurd hw id
  all_goals
    simp (config := {decide := true}) only [unRows, isMem, Width.beq_eq, decide_false, List.mem_cons,
      List.not_mem_nil, or_false] at hr
    subst hr
    simp [Row.encode, row, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor, h3, aluEnc, escOf,
      Width.beq_eq, Place.ofRm, Place.apply, regNum, Fields.finish, Fields.rex?, List.foldlM] at hm
    subst hm
    simp (config := {decide := true}) [unFields] <;> omega

/-- Kraken's `U r` at 16, 32 or 64 bits matches Intel's spec. -/
theorem un_r_matches (U : Unary) (w : Width) (hw : Wide w) (d : Reg64) :
    MatchesSDM (.regular .W64 w (U.kop (.reg (.low d w)))) := by
  refine matches_of_step _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨ho, hlen, hform, hf⟩ := encode_un_r U w hw d choice _ e he
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  have hr := un_rel U w hw d s₀ σ p.upper _ hinv hrel
  refine ⟨false, fun _ => unPost U w d σ p.upper.toBitVec, fun _ => unK U w d s₀ p.upper, ?_,
    fun _ => ⟨hr.1, rfl, hr.2⟩, fun post => interp_un_r U w d s₀ p post⟩
  simp only [Sdm.runAt, hform, UN_GPRv_run_w U w hw d σ hinv _ e hf ho, hu]
  exact Outcome.picks_ok false fun _ => ((), unPost U w d σ p.upper.toBitVec)

/-! ## Into an 8-bit register -/

/-- The state after Intel's 8-bit `U` on register `d`, whose value is `regs.get d`. -/
def un8Post (U : Unary) (d : Reg .W8) (regs : Reg64s) (σ : St) (nip : BitVec 64) : St :=
  let x := regs.get d
  { σ with
    gpr := update σ.gpr d.base.fin ((regs.set d (U.res x)).get64 d.base)
    rflags := unFlags U.flags σ.rflags (U.res x) (U.cf (σ.rflags.getLsbD 0) x) (U.af x) (U.of x)
    rip := nip, nextIp := nip, branchTaken := false, defaultErrorCode := 0 }

/-- Kraken's state after 8-bit `U` on register `d`. -/
def un8K (U : Unary) (d : Reg .W8) (s : MachineData) (pc : Int64) : MachineState :=
  let x := s.regs.get d
  ⟨{ s with
      regs := s.regs.set d (U.res x)
      status := unStatus U.flags s.status (U.res x) (U.cf s.status.cf x) (U.af x) (U.of x) }, pc⟩

theorem un8_rel (U : Unary) (d : Reg .W8) (s : MachineData) (σ : St) (pc pc' : Int64)
    (hinv : Inv σ) (hrel : Rel ⟨s, pc'⟩ σ) :
    Inv (un8Post U d s.regs σ pc.toBitVec) ∧ Rel (un8K U d s pc) (un8Post U d s.regs σ pc.toBitVec) := by
  have hc : _ = s.status.cf := hrel.cf
  refine ⟨Inv_unFlags σ hinv _ _ _ _ _ _ _ _ _ _ _, ?_⟩
  obtain ⟨hg, hz, hfl, hdf, _, hm, hlow⟩ := id hrel
  refine { hrel with gpr := ?_, flags := ?_, df := ?_, pc := rfl }
  · intro r
    simp only [un8K, un8Post, update_fin]
    split
    · subst_vars; rfl
    · rw [Reg64s.get64_set_other _ _ _ _ (by assumption)]; exact hg r
  · simp only [un8K, un8Post, hc, flagsOf_unFlags, hfl]
  · simp only [un8Post, unFlags_df]; exact hdf

theorem encode_un_r8 (U : Unary) (d : Reg .W8) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular .W64 .W8 (U.kop (.reg d))) choice val = some e) :
    e.form = U.op.r8 ∧ e.bytes.length = e.ipOffset ∧
    ((regNum d).2.1 → e.rex = true) ∧ ((regNum d).2.2 → e.rex = false) ∧
    e.fields.modrm = some (3, U.digit, (regNum d).1 % 8) ∧ e.fields.rexB = (regNum d).1 / 8 := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [U.rows] at hr
  obtain ⟨h1, -, -, -⟩ := U.enc
  simp (config := {decide := true}) only [unRows, isMem, Width.beq_eq, decide_true, List.mem_cons,
      List.not_mem_nil, or_false] at hr
  subst hr
  simp only [Row.encode, row, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor, h1, aluEnc,
    escOf, Width.beq_eq, Place.ofRm, Place.apply, List.singleton_append, List.foldlM, bind, Option.bind, Fields.finish,
    pure,
    decide_false, ite_true, ite_false, Bool.false_or, Bool.false_and, reduceCtorEq, List.nil_append,
    Option.getD_some] at hm
  split at hm
  · simp at hm
  · rename_i x hx
    simp only [Option.some.injEq] at hm
    subst hm
    obtain ⟨h1, h2, h3, h4⟩ := rex_facts _ x hx
    simp only [Enc.rex]
    rw [hx]; simp only [Option.getD_some]
    refine ⟨trivial, by simp, ?_, ?_, ?_, ?_⟩
    all_goals first
      | (intro hh; first | exact h1 (by simp [hh]) | exact h4 (by simp [hh]))
      | simp

/-- The spec's `U r/m8` (`opc /digit`), register form. -/
theorem UN_GPR8_run (U : Unary) (d : Reg .W8) (σ : St) (h : Inv σ) (regs : Reg64s)
    (hg : ∀ q : Reg64, σ.gpr q.fin = regs.get64 q) (pc : BitVec 64) (e : Enc)
    (hrm : e.fields.modrm = some (3, U.digit, (regNum d).1 % 8)) (hB : e.fields.rexB = (regNum d).1 / 8)
    (hd1 : (regNum d).2.1 → e.rex = true) (hd2 : (regNum d).2.2 → e.rex = false) :
    (step (U.op.r8.run (e.decode pc σ.ds))).run σ = .ok ((), un8Post U d regs σ (pc + BitVec.ofNat 64 e.ipOffset)) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  have hdr : (e.decode pc σ.ds).context.rex_b4 ++ (e.decode pc σ.ds).context.rex_b3 ++ (e.decode pc σ.ds).rm =
      (Isa.bv 1 0 ++ Isa.bv 1 ((regNum d).1 / 8)) ++ Isa.bv 3 ((regNum d).1 % 8) := by
    simp only [Enc.decode, Enc.context, hrm, hB, Option.getD_some]
  rw [U.f_r8]
  simp only [step, unR8, hdr, rexflag]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  rw [Read_GPR8_run (resetStep σ) hlma hcs d _ hd1 hd2 regs hg]
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hip : (e.decode pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  simp only [Outcome.bind, cond_LockPrefix_run, hlock, Bool.false_eq_true, ite_false, run_bind, hip,
    run_Next_IP_write]
  rw [show ((8 : Int)) = ((8 : Nat) : Int) from rfl, U.run 8 (by decide)]
  simp only [Outcome.bind]
  rw [Write_GPR8_run { resetStep σ with rflags := _, nextIp := _ } hlma hcs d _ hd1 hd2 regs hg]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

theorem interp_un_r8 [Labels] (U : Unary) (d : Reg .W8) (st : MachineData) (p : Std.Rco Int64)
    (post : MachineState → Prop) :
    (Kraken.run (.regular .W64 .W8 (U.kop (.reg d))) st p).All post ↔ post (un8K U d st p.upper) := by
  simp only [Kraken.run, Instr.interp, Unary.interp, RegOrMem.interp, MachineData.set, MachineData.setReg, Kraken.Effects.All]
  rfl

/-- Kraken's 8-bit `U r8` matches Intel's spec, for every 8-bit register an assembler accepts. -/
theorem un_r8_matches (U : Unary) (d : Reg .W8) : MatchesSDM (.regular .W64 .W8 (U.kop (.reg d))) := by
  refine matches_of_step _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨hform, hlen, hd1, hd2, hrm, hB⟩ := encode_un_r8 U d choice _ e he
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  have hr := un8_rel U d s₀ σ p.upper _ hinv hrel
  refine ⟨false, fun _ => un8Post U d s₀.regs σ p.upper.toBitVec, fun _ => un8K U d s₀ p.upper, ?_,
    fun _ => ⟨hr.1, rfl, hr.2⟩, fun post => interp_un_r8 U d s₀ p post⟩
  simp only [Sdm.runAt, hform, UN_GPR8_run U d σ hinv s₀.regs hrel.gpr _ e hrm hB hd1 hd2, hu]
  exact Outcome.picks_ok false fun _ => ((), un8Post U d s₀.regs σ p.upper.toBitVec)

/-! ## Into memory -/

/-- `U`'s memory form at width `w`. -/
def Unary.mf (U : Unary) (w : Width) : FormName := if w = .W8 then U.op.m8 else U.op.mv

/-- Kraken's state after `U` into memory at `addr` at width `w`, where memory held `x`. -/
def unMemK (U : Unary) (w : Width) (addr : BitVec 64) (x : BitVec w.bits) (s : MachineData) (pc : Int64) :
    MachineState :=
  ⟨{ s with
      dmem := Mem.storeInt s.dmem addr w.bytes (U.res x).toInt
      status := unStatus U.flags s.status (U.res x) (U.cf s.status.cf x) (U.af x) (U.of x) }, pc⟩

/-- Kraken's `U m` at address size `aw`: the load at `memAddrA` must succeed, and then memory gets
the result. -/
theorem interp_un_m [Labels] (U : Unary) (aw : Width) {w : Width} (m : AddrExpr) (st : MachineData)
    (p : Std.Rco Int64) (d : Int64) (hd : m.disp.interp! p = d) (post : MachineState → Prop) :
    (Kraken.run (.regular aw w (U.kop (.mem m))) st p).All post ↔
    ∃ i, Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m d) w.bytes = some i ∧
      Pick.all false (fun _ => post (unMemK U w (memAddrA aw st.regs.get64 p.upper.toBitVec m d)
        (BitVec.ofInt w.bits i) st p.upper)) := by
  simp only [Kraken.run, Instr.interp, Unary.interp, RegOrMem.interp, MachineData.load_eq, MachineData.set,
    MachineData.store_eq, Kraken.Effects.All]
  simp only [interp_addrA hd, zeroExtend_memAddr]
  rw [Kraken.Effects.All_require_read_access]
  cases h : Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m d) w.bytes with
  | none => simp [Kraken.Effects.All]
  | some i =>
    simp only [Option.some.injEq, exists_eq_left']
    simp only [Kraken.Effects.All_require_write_access,
      Kraken.Effects.All]
    rfl

/-- The state after Intel's `U` at width `w` into memory at `addr`, which held `x`. -/
def unMemPost (U : Unary) (w : Width) (addr : BitVec 64) (x : BitVec w.bits) (σ : St) (nip : BitVec 64) : St :=
  { σ with
    mem := σ.mem.storeBytes addr (wbytes w.bytes (U.res x))
    rflags := unFlags U.flags σ.rflags (U.res x) (U.cf (σ.rflags.getLsbD 0) x) (U.af x) (U.of x)
    rip := nip, nextIp := nip, branchTaken := false, defaultErrorCode := 0 }

/-- What `U m` does once memory has been read, at width `w`. -/
def unMemTail (U : Unary) (w : Width) (seg : Segment) (addr nip : BitVec 64) (src : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  let r ← U.instr (w.bits : Int) src
  Logical_Mem_Write seg ⟨64, addr⟩ r
  unless (← Branch_Taken) do RIP_write (← Next_IP)

theorem unMemTail_run (U : Unary) (w : Width) (σ : St) (h : Inv σ) (dmem : Mem 64) (hm : σ.mem = dmem)
    (hlow : ∀ a, a ∈ dmem → Low a) (seg : Segment) (hseg : NullData seg) (addr nip : BitVec 64) (i : Int)
    (hload : Mem.loadInt dmem addr w.bytes = some i) :
    ((unMemTail U w seg addr nip ⟨w.bits, BitVec.ofInt w.bits i⟩).run (resetStep σ)).Det
      ((), unMemPost U w addr (BitVec.ofInt w.bits i) σ nip) := by
  have hσ := Inv_resetStep σ h
  have h8 : 8 ≤ w.bits := by cases w <;> decide
  simp only [unMemTail, run_bind, run_Next_IP_write, Outcome.bind, U.run _ h8]
  generalize hτ : ({ resetStep σ with rflags := _, nextIp := nip } : St) = τ
  have hτi : Inv τ := by subst hτ; exact Inv_unFlags _ hσ _ _ _ _ _ _ _ _ _ _ _
  have hτm : τ.mem = dmem := by subst hτ; exact hm
  refine (Logical_Mem_Write_det_w w τ hτi dmem hτm hlow seg hseg addr i hload _).bind_det ?_
  subst hτ
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

theorem unMem_rel (U : Unary) (w : Width) (addr : BitVec 64) (x : BitVec w.bits) (s : MachineData) (σ : St)
    (pc pc' : Int64) (hinv : Inv σ) (hrel : Rel ⟨s, pc'⟩ σ) (i : Int)
    (hload : Mem.loadInt s.dmem addr w.bytes = some i) :
    Inv (unMemPost U w addr x σ pc.toBitVec) ∧ Rel (unMemK U w addr x s pc) (unMemPost U w addr x σ pc.toBitVec) := by
  have hc : _ = s.status.cf := hrel.cf
  refine ⟨Inv_unFlags σ hinv _ _ _ _ _ _ _ _ _ _ _, ?_⟩
  obtain ⟨hg, hz, hfl, hdf, _, hm, hlow⟩ := id hrel
  have hmem : (unMemPost U w addr x σ pc.toBitVec).mem = (unMemK U w addr x s pc).data.dmem := by
    simp only [unMemPost, unMemK, Mem.storeInt, hm, wbytes_eq_w]
  refine { hrel with flags := ?_, df := ?_, pc := rfl, mem := hmem, memLow := ?_ }
  · simp only [unMemK, unMemPost, hc, flagsOf_unFlags, hfl]
  · simp only [unMemPost, unFlags_df]; exact hdf
  · rw [← hmem]
    simp only [unMemPost]
    rw [hm]
    exact low_storeBytes s.dmem hlow addr w.bytes i hload _ (by simp [wbytes])

/-- The spec's `U r/m` memory form at width `w` (`opc /digit` at 8 bits, else `opc+1 /digit`), up
to the memory read, at address size `aw` (with a `67` exactly at 32). -/
theorem UN_MEM_step (U : Unary) (w : Width) (σ : St) (pc : BitVec 64) (e : Enc) (md rm : Nat)
    (hmodrm : e.fields.modrm = some (md, U.digit, rm)) (ho : e.operandSize = w.bits) {aw : Width} (haw : AddrW aw)
    (hasz : e.fields.asz = (aw == .W32)) (addr nip : BitVec 64) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip nip
      addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step ((U.mf w).run (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ (w.bits : Int) .Memory_Read_Modify_Write).run (resetStep σ)).bind fun r =>
          (unMemTail U w seg addr nip r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  obtain ⟨hd_as, hd_os, hd_mod, hd_rm, hd_ip⟩ := mi_decodeA e pc σ.ds md _ rm hmodrm w ho haw hasz
  cases w
  case W8 =>
    simp only [Unary.mf, ite_true]
    rw [U.f_m8]
    simp only [step, unM8, hd_as, hd_mod, hd_rm, hd_ip]
    simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
    rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
    simp only [Outcome.bind, hH, Outcome.bind_assoc, unMemTail, run_bind]
    rfl
  all_goals
    simp only [Unary.mf, reduceCtorEq, ite_false]
    rw [U.f_mv]
    simp only [step, unMv, hd_as, hd_os, hd_mod, hd_rm, hd_ip]
    simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
    rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
    simp only [Outcome.bind, hH, Outcome.bind_assoc, unMemTail, run_bind]

/-- `unRows` without a `67` is `unRows`. -/
theorem unRows_withAsz_false (op : UnOp) (w : Width) (d : RegOrMem w) :
    (unRows op w d).map (·.withAsz false) = unRows op w d := by
  cases w <;> rfl

/-- The rows of `U m` at address size `aw`: those at 64 bits, with a `67` at 32. -/
theorem un_m_rows (U : Unary) {aw : Width} (haw : AddrW aw) (w : Width) (m : AddrExpr) (val : Val) (r : Row)
    (hr : r ∈ rows (.regular aw w (U.kop (.mem m))) val) :
    r ∈ (unRows U.op w (.mem m)).map (·.withAsz (aw == .W32)) := by
  rcases haw with rfl | rfl
  · rw [U.rows32] at hr; unfold rows32 at hr
    split at hr
    · exact hr
    · cases hr
  · rw [U.rows, ← unRows_withAsz_false] at hr; exact hr

theorem encode_un_m (U : Unary) {aw : Width} (haw : AddrW aw) (w : Width) (m : AddrExpr) (choice : Nat) (val : Val)
    (e : Enc) (he : encode (.regular aw w (U.kop (.mem m))) choice val = some e) :
    e.form = U.mf w ∧ e.operandSize = w.bits ∧ e.fields.asz = (aw == .W32) ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, U.digit, rm) ∧ e.fields.rexB = b ∧ e.fields.rexX = x ∧
      ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ [] ∧ e.bytes.length ≤ 15 := by
  obtain ⟨r, hr, wide, he⟩ := mem_encodings (mem_of_encode he)
  have hr := un_m_rows U haw w m val r hr
  generalize (aw == .W32) = a at hr ⊢
  obtain ⟨-, h2, -, h4⟩ := U.enc
  cases w
  all_goals
    simp (config := {decide := true}) only [unRows, isMem, Width.beq_eq, decide_true, decide_false, List.map_cons,
      List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr
    obtain ⟨hf, ho, -, md, rm, b, x, tail, hm, hfl, pre, hpre, hb, h15⟩ :=
      encode_mem_rowA val wide _ _ _ _ a rfl (FormName.opcodeBytes_length _) (.digit U.digit) trivial m
        [] (pre_len_le _ _)
        (Or.inl ⟨by simp [Row.withAsz, row, formRow, FormName.digits, h2, h4, aluEnc, Place.ofRm], rfl⟩) e he
    refine ⟨by simp [hf, Row.withAsz, row, formRow, Unary.mf], ?_, by simp [hfl], wide, md, rm, b, x, tail, hm,
      by simp [hfl, Place.regBits], by simp [hfl], by simp [hfl], pre, hpre, hb, h15⟩
    rw [ho]; simp [Row.withAsz, row, formRow, h2, h4, aluEnc, FormEncoding.sizeFor, Width.beq_eq]

/-- The spec's step for an encoding of `U m`, up to the memory read: the displacement has a value
`d`, and the spec reads Kraken's address, at address size `aw`. -/
theorem un_m_step (U : Unary) {aw : Width} (haw : AddrW aw) (w : Width) (m : AddrExpr) (choice : Nat) (val : Val)
    (e : Enc) (he : encode (.regular aw w (U.kop (.mem m))) choice val = some e)
    (s₀ : MachineData) (p : Std.Rco Int64) (σ : St) (hinv : Inv σ) (hrel : Rel ⟨s₀, p.lower⟩ σ)
    (hplaced : Placed e p σ) :
    ∃ d, val m.disp = d ∧ ∃ seg : Segment, NullData seg ∧
      Sdm.runAtA e p.lower.toBitVec σ =
        ((Logical_Mem_Read seg ⟨64, memAddrA aw s₀.regs.get64 p.upper.toBitVec m d⟩ (w.bits : Int)
          .Memory_Read_Modify_Write).run (resetStep σ)).bind fun r =>
          (unMemTail U w seg (memAddrA aw s₀.regs.get64 p.upper.toBitVec m d) p.upper.toBitVec r.1).run r.2 := by
  obtain ⟨hform, ho, hasz, wide, md, rm, b, x, tail, hm, hrm, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_un_m U haw w m choice val e he
  obtain ⟨d, hd, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel val wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) hB hX aw haw pre [] hbytes h15
  refine ⟨d, hd, ?_⟩
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  simp only [Sdm.runAtA, hform]
  exact UN_MEM_step U w σ p.lower.toBitVec e _ _ hrm ho haw hasz _ _ hEA

/-- Kraken's `U m` matches Intel's spec, at every width and for every memory operand an assembler
accepts, at either address size: the read faults on both sides or on neither, and the store then
succeeds on both. -/
theorem un_m_matches (U : Unary) {aw : Width} (haw : AddrW aw) (w : Width) (m : AddrExpr) :
    MatchesSDM (.regular aw w (U.kop (.mem m))) := by
  refine matches_of_memA _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => MemStepG.ofPicks ?_
  obtain ⟨d, hd, seg, hseg, hstep⟩ := un_m_step U haw w m choice _ e he s₀ p σ hinv hrel hplaced
  exact ⟨_, w, seg, _, _, _, false, fun i _ => unMemPost U w _ (BitVec.ofInt w.bits i) σ p.upper.toBitVec,
    fun i _ => unMemK U w _ (BitVec.ofInt w.bits i) s₀ p.upper, Inv_resetStep σ hinv, Rel_resetStep _ σ hrel, hseg,
    by decide, hstep, interp_un_m U aw m s₀ p d hd, fun i hload =>
    have hr := unMem_rel U w _ (BitVec.ofInt w.bits i) s₀ σ p.upper _ hinv hrel i hload
    ⟨fun P => (unMemTail_run U w σ hinv s₀.dmem hrel.mem hrel.memLow seg hseg _ _ i hload).all P,
      fun _ => ⟨hr.1, rfl, hr.2⟩⟩⟩

/-- `U dst` has one row, whatever its constants' values. -/
theorem un_placeable (U : Unary) (w : Width) (dst : RegOrMem w) : Placeable (.regular .W64 w (U.kop dst)) :=
  placeable_of_one_row _ _ fun val => U.rows w dst val

/-- Every `inc`, `dec`, `neg` and `not` at a 32-bit address size has `MatchesSDM` and `Placeable`:
into a memory operand in scope there (`memInScope32`), it has the row at 64 bits with a `67`, and
otherwise none. -/
theorem un32_proved (U : Unary) (w : Width) (dst : RegOrMem w) :
    MatchesSDM (.regular .W32 w (U.kop dst)) ∧ Placeable (.regular .W32 w (U.kop dst)) := by
  cases h : memInScope32 dst.mem?
  · exact matches_of_no_rows _ fun val => by rw [U.rows32]; unfold rows32; rw [h]; rfl
  · rcases dst with d | m
    · cases h
    · exact ⟨un_m_matches U (.inl rfl) w m,
        placeable_of_one_row _ _ fun val => by rw [U.rows32]; unfold rows32; rw [h]; rfl⟩

end KrakenSDM.Spec
