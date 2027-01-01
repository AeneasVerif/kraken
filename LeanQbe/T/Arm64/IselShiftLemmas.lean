module

public import LeanQbe.T.Arm64.IselShift
public import LeanQbe.T.Arm64.IselLemmas30
import Kraken.AArch64.Parser

/-!
# Arm64 Shifted- & Extended-Register ALU/CMP Correctness Proofs (`IselShiftLemmas`)

Proves `FallsTo armMach` simulation, `FlagCmpOk`, `zero32`, and label-freedom for:
* `armShiftedAlu?` (`ADD_s`/`SUB_s`/`AND_s`/`ORR_s`/`EOR_s`)
* `armShiftedCmp?` (`SUBS_s` with `LSL`/`LSR`/`ASR` on LHS or RHS)
* `armExtAlu?` (`ADD_e`/`SUB_e` with `UXTB`/`SXTB`/`UXTH`/`SXTH`/`UXTW`/`SXTW`)
* `armExtCmp?` (`SUBS_e` with `UXTB`..`SXTW` on LHS or RHS)
plus `ParserChecks` verifying every emitted instruction matches `Kraken.AArch64.Parser`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64

open LeanQbe.T Kraken.AArch64

section

/-! ## 1. Width & `armShiftedAlu?` Correctness -/

/-- Valid `armShiftWidth?` widths are strictly `32` (`W32`) or `64` (`W64`). -/
theorem armShiftWidth?_eq {w : Nat} {rw : RegWidth}
    (h : armShiftWidth? w = some rw) :
    (w = 32 ∧ rw = .W32) ∨ (w = 64 ∧ rw = .W64) := by
  unfold armShiftWidth? at h
  split at h
  · left; exact ⟨rfl, (Option.some.inj h).symm⟩
  · right; exact ⟨rfl, (Option.some.inj h).symm⟩
  · cases h

private theorem armShiftWidth?_bits {w : Nat} {rw : RegWidth} (h : armShiftWidth? w = some rw) :
    w = rw.bits := by
  rcases armShiftWidth?_eq h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

/-- Any `armShiftedAlu?` result carries `maskNone` flags. -/
theorem armShiftedAlu?_clob_none {w : Nat}
    {c : OpCode [.bits w, .bits w] [.bits w]}
    {ra rb : Reg} {sh : ArmShiftOp} {k : Nat} {rd : Reg}
    {dirs : List Directive} {clob : FlagMask}
    (h : armShiftedAlu? w c ra rb sh k rd = some (dirs, clob)) :
    clob = maskNone := by
  rcases emitCleanPair_eq_some.mp h with ⟨_, hraw, _⟩
  rcases Option.map_eq_some_iff.mp hraw with ⟨_, _, hpair⟩
  cases hpair; rfl

/-- Every directive emitted by `armShiftedAlu?` is an `.instr` (never a `.label`). -/
theorem armShiftedAlu_noLab {w : Nat}
    {c : OpCode [.bits w, .bits w] [.bits w]}
    {ra rb : Reg} {sh : ArmShiftOp} {k : Nat} {rd : Reg}
    {dirs : List Directive} {clob : FlagMask}
    (h : armShiftedAlu? w c ra rb sh k rd = some (dirs, clob)) (l : Sym) :
    Kraken.Directive.label l ∉ dirs :=
  emitCleanPair_noLab h l

private theorem if_not_true_eq {α : Type} {a b : α} :
    (if (!true) = true then a else b) = b := rfl

private theorem armRegX?_eq {r : Reg} {x : XReg} (h : armRegX? r = some x) : r = .reg x := by
  cases r with | reg _ => exact congrArg XRegOrSp.reg (Option.some.inj h) | SP => cases h

/-- Deconstruct a successful `armShiftedAlu?` call into its validated components. -/
theorem armShiftedAlu?_eq_some {w : Nat}
    {c : OpCode [.bits w, .bits w] [.bits w]}
    {ra rb : Reg} {sh : ArmShiftOp} {k : Nat} {rd : Reg}
    {dirs : List Directive} {clob : FlagMask}
    (h : armShiftedAlu? w c ra rb sh k rd = some (dirs, clob)) :
    ∃ rw op d a b,
      k < w ∧
      armShiftWidth? w = some rw ∧
      armShiftAluOfOpCode? c = some op ∧
      rd = .reg d ∧ ra = .reg a ∧ rb = .reg b ∧
      dirs = [armShiftedAluDirI op rw d a b sh k] ∧
      clob = maskNone := by
  unfold armShiftedAlu? armShiftedAluIns at h
  rcases emitCleanPair_eq_some.mp h with ⟨raw, hraw, rfl⟩
  rcases Option.map_eq_some_iff.mp hraw with ⟨insList, hinsList, hpair⟩
  cases hpair
  cases hklt : Nat.blt k w
  · rw [hklt] at hinsList; cases hinsList
  · rw [hklt, if_not_true_eq] at hinsList
    cases hw : armShiftWidth? w with
    | none => rw [hw] at hinsList; cases hinsList
    | some rw =>
      rw [hw] at hinsList
      cases hop : armShiftAluOfOpCode? c with
      | none => rw [hop] at hinsList; cases hinsList
      | some op =>
        rw [hop] at hinsList
        cases hrd : armRegX? rd with
        | none => rw [hrd] at hinsList; cases hinsList
        | some d =>
          rw [hrd] at hinsList
          cases hra : armRegX? ra with
          | none => rw [hra] at hinsList; cases hinsList
          | some a =>
            rw [hra] at hinsList
            cases hrb : armRegX? rb with
            | none => rw [hrb] at hinsList; cases hinsList
            | some b =>
              rw [hrb] at hinsList; cases Option.some.inj hinsList
              exact ⟨rw, op, d, a, b, Nat.blt_eq.mp hklt, rfl, rfl, armRegX?_eq hrd,
                armRegX?_eq hra, armRegX?_eq hrb, rfl, rfl⟩

/-- When `k < w`, `ShiftRegExpr.interp` matches `ArmShiftOp.eval`. -/
theorem armShiftRegExpr_interp (rw : RegWidth) (rb : XReg)
    (sh : ArmShiftOp) (k : Nat) (hk : k < rw.bits)
    (regs : Reg64s) (mem : Std.Rco Int64) :
    (armShiftRegExpr rw rb sh k).interp regs mem =
      sh.eval ((regs.getXReg rb).toBitVec.setWidth rw.bits) k := by
  have hk64 : k < 2 ^ 63 := Nat.lt_trans hk (by cases rw <;> decide)
  have hrz : regs.getRegOrZr (zr rb rw) = (regs.getXReg rb).toBitVec.setWidth rw.bits :=
    getRegOrZr_zr regs rb rw
  cases sh <;>
    (dsimp only [armShiftRegExpr, ArmShiftOp.toKraken, ArmShiftOp.eval, ShiftRegExpr.interp]
     rw [hrz, Int64.toInt_ofNat_of_lt hk64, Int.toNat_natCast]; try rfl)

/-- Single-instruction WP for `armShiftedAluDirI` updating `rd` and leaving memory untouched. -/
theorem armShiftedAluDir_wp [Host] (op : ArmShiftAluOp) (rw : RegWidth)
    (rd ra rb : XReg) (sh : ArmShiftOp) (k : Nat) (hk : k < rw.bits)
    (s : MachineData) :
    _root_.Program.wp [armShiftedAluDirI op rw rd ra rb sh k]
      (fun s' =>
        let va := (s.regs.getXReg ra).toBitVec.setWidth rw.bits
        let vb := sh.eval ((s.regs.getXReg rb).toBitVec.setWidth rw.bits) k
        s' = wr s rd ((op.eval va vb).setWidth 64))
      (fun _ _ => False) s := by
  have hs := fun p => armShiftRegExpr_interp rw rb sh k hk s.regs p
  cases op <;> cases rw <;>
    exact armDirFallsTo_wp fun {_} p next jmp Q hk' => by
      have hsp := hs p
      dsimp only [armShiftedAluDirI, armShiftedAluInstrI, armIselInsI, RegWidth.bits,
        MemWidth.bits] at hsp ⊢
      simp only [t_step_simp, RegWidth.bits, MemWidth.bits] at hsp ⊢
      rw [hsp]; exact hk' _ (by simp [wr, ArmShiftAluOp.eval, RegWidth.bits, MemWidth.bits])

private theorem armShiftAluOfOpCode?_eq {w : Nat}
    {c : OpCode [.bits w, .bits w] [.bits w]} {op : ArmShiftAluOp}
    (hc : armShiftAluOfOpCode? c = some op) :
    (c = .add (.bits w) ∧ op = .add) ∨ (c = .sub (.bits w) ∧ op = .sub) ∨
    (c = .and (.bits w) ∧ op = .and) ∨ (c = .or (.bits w) ∧ op = .or) ∨
    (c = .xor (.bits w) ∧ op = .xor) := by
  apply Classical.byContradiction; intro h
  cases c with
  | add _ => cases hc; exact h (Or.inl ⟨rfl, rfl⟩)
  | sub _ => cases hc; exact h (Or.inr (Or.inl ⟨rfl, rfl⟩))
  | and _ => cases hc; exact h (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  | or  _ => cases hc; exact h (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  | xor _ => cases hc; exact h (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
  | _ => exact Option.some_ne_none _ hc.symm

/-- Relate `ArmShiftAluOp.eval` on `va, vb` from `OpCode.wp`. -/
theorem armShiftAluOfOpCode_wp {w : Nat}
    {c : OpCode [.bits w, .bits w] [.bits w]} {op : ArmShiftAluOp}
    (hc : armShiftAluOfOpCode? c = some op)
    {va vb : BitVec w} {post : BitVec w → Prop} :
    c.wp (va, vb, ()) (fun (res, ()) => post res) →
    post (op.eval va vb) := by
  intro hp
  rcases armShiftAluOfOpCode?_eq hc with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hp

/-- Lift `post (op.eval va vb)` into `OpCode.wp`. -/
theorem armShiftAluOfOpCode_wp_of {w : Nat}
    {c : OpCode [.bits w, .bits w] [.bits w]} {op : ArmShiftAluOp}
    (hc : armShiftAluOfOpCode? c = some op)
    {va vb : BitVec w} {post : BitVec w → Prop}
    (hp : post (op.eval va vb)) :
    c.wp (va, vb, ()) (fun (res, ()) => post res) := by
  rcases armShiftAluOfOpCode?_eq hc with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hp

/-- Width-32 or width-64 truncation of a 64-bit extension is the identity. -/
theorem setWidth_setWidth64_eq {w : Nat} (hw : w ≤ 64) (v : BitVec w) :
    (v.setWidth 64).setWidth w = v := by
  simpa using BitVec.setWidth_setWidth_of_le (x := v) hw

private theorem gprHoldsZ_wr_rw {rw : RegWidth} (s : MachineData) (d : XReg) (v : BitVec rw.bits) :
    GprHoldsZ (armMach.getGpr (wr s d (v.setWidth 64)) (.reg d)) rw.bits v := by
  have hw64 : rw.bits ≤ 64 := by cases rw <;> decide
  refine ⟨⟨hw64, by simp [get_wr_same, setWidth_setWidth64_eq hw64]⟩, fun h32 => ?_⟩
  cases rw
  · simp [get_wr_same]
  · cases h32

private theorem armShiftedAlu_wp_full [Host] {w : Nat}
    {c : OpCode [.bits w, .bits w] [.bits w]} {op : ArmShiftAluOp}
    {ra rb : Reg} {sh : ArmShiftOp} {k : Nat} {rd : Reg}
    {dirs : List Directive} {clob : FlagMask}
    (hins : armShiftedAlu? w c ra rb sh k rd = some (dirs, clob))
    (hop : armShiftAluOfOpCode? c = some op)
    {s : MachineData} {va vb : BitVec w}
    (ha : GprHolds (armMach.getGpr s ra) (.bits w) va)
    (hb : GprHolds (armMach.getGpr s rb) (.bits w) vb) :
    _root_.Program.wp dirs
      (fun s' =>
        GprHoldsZ (armMach.getGpr s' rd) w (op.eval va (sh.eval vb k)) ∧
        armMach.mem s' = armMach.mem s ∧
        armMach.Frame armCondReads s s' (rd :: armScratch) [] clob ∧
        (rd ≠ .reg .X16 → armMach.getGpr s' (.reg .X16) = armMach.getGpr s (.reg .X16)))
      (fun _ _ => False) s := by
  rcases armShiftedAlu?_eq_some hins with
    ⟨rw, op', d, a, b, hk, hw, hop', rfl, rfl, rfl, rfl, rfl⟩
  rw [hop] at hop'; injection hop' with hopEq; subst hopEq
  have hbits := armShiftWidth?_bits hw; subst hbits
  have hva : (s.regs.getXReg a).toBitVec.setWidth rw.bits = va := ha.2
  have hvb : (s.regs.getXReg b).toBitVec.setWidth rw.bits = vb := hb.2
  have hdir := armShiftedAluDir_wp op rw d a b sh k hk s
  simp only [hva, hvb] at hdir
  refine armWp_mono hdir ?_; rintro _ rfl
  exact ⟨gprHoldsZ_wr_rw s d _, rfl, frame_wr d _ List.mem_cons_self maskNone,
    fun hne => get_wr_of_ne s d _ (.reg .X16) hne.symm⟩

/-- Full WP theorem for `armShiftedAlu?` with `GprHoldsZ` and `rd :: armScratch` framing. -/
theorem armShiftedAlu_wp [Host] {w : Nat}
    {c : OpCode [.bits w, .bits w] [.bits w]} {op : ArmShiftAluOp}
    {ra rb : Reg} {sh : ArmShiftOp} {k : Nat} {rd : Reg}
    {dirs : List Directive} {clob : FlagMask}
    (hins : armShiftedAlu? w c ra rb sh k rd = some (dirs, clob))
    (hop : armShiftAluOfOpCode? c = some op)
    {s : MachineData} {va vb : BitVec w}
    (ha : GprHolds (armMach.getGpr s ra) (.bits w) va)
    (hb : GprHolds (armMach.getGpr s rb) (.bits w) vb) :
    _root_.Program.wp dirs
      (fun s' =>
        GprHoldsZ (armMach.getGpr s' rd) w (op.eval va (sh.eval vb k)) ∧
        armMach.mem s' = armMach.mem s ∧
        armMach.Frame armCondReads s s' (rd :: armScratch) [] clob)
      (fun _ _ => False) s :=
  armWp_mono (armShiftedAlu_wp_full hins hop ha hb) fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩

/-- Exact-register `FallsTo` theorem with `OpCode.wp` semantics (matching `GprTarget`). -/
theorem armShiftedAlu_spec (h : Host) {steps : Nat} {w : Nat}
    (c : OpCode [.bits w, .bits w] [.bits w])
    (ra rb : Reg) (sh : ArmShiftOp) (k : Nat) (rd : Reg)
    (dirs : List Directive) (clob : FlagMask)
    (hins : armShiftedAlu? w c ra rb sh k rd = some (dirs, clob))
    (s : MachineData) (va vb : BitVec w)
    (ha : GprHolds (armMach.getGpr s ra) (.bits w) va)
    (hb : GprHolds (armMach.getGpr s rb) (.bits w) vb)
    (post : MachineState → Prop) :
    armMach.FallsTo armCondReads h steps dirs (rd :: armScratch) [] clob s
      (fun s' =>
        c.wp (va, sh.eval vb k, ()) (fun (res, ()) =>
          GprHolds (armMach.getGpr s' rd) (.bits w) res) ∧
        armMach.mem s' = armMach.mem s ∧
        armMach.Frame armCondReads s s' (rd :: armScratch) [] clob)
      post := by
  rcases armShiftedAlu?_eq_some hins with ⟨_, op, _, _, _, _, _, hop, _, _, _, _, _⟩
  apply armFallsTo_of_wp
  refine armWp_mono (@armShiftedAlu_wp h w c op ra rb sh k rd dirs clob hins hop s va vb ha hb) ?_
  intro s' hs
  exact ⟨⟨armShiftAluOfOpCode_wp_of hop
    (post := fun res => GprHolds (armMach.getGpr s' rd) (.bits w) res) hs.1.holds,
    hs.2.1, hs.2.2⟩, hs.2.2⟩

/-- Frame-preserving variant of `armShiftedAlu_spec` proving `.X16` is unmodified. -/
theorem armShiftedAlu_scrReg_spec {sr : Reg} (h : Host) {steps : Nat} {w : Nat}
    (c : OpCode [.bits w, .bits w] [.bits w])
    (ra rb : Reg) (sh : ArmShiftOp) (k : Nat) (rd : Reg)
    (dirs : List Directive) (clob : FlagMask)
    (hsr : armGpr.scrAddrReg? = some sr)
    (hins : armShiftedAlu? w c ra rb sh k rd = some (dirs, clob))
    (_ : ra ∉ armScratch) (_ : rb ∉ armScratch) (hrd : rd ∉ armScratch)
    (s : MachineData) (va vb : BitVec w)
    (ha : GprHolds (armMach.getGpr s ra) (.bits w) va)
    (hb : GprHolds (armMach.getGpr s rb) (.bits w) vb)
    (post : MachineState → Prop) :
    armMach.FallsTo armCondReads h steps dirs (rd :: armScratch) [] clob s
      (fun s' =>
        c.wp (va, sh.eval vb k, ()) (fun (res, ()) =>
          GprHolds (armMach.getGpr s' rd) (.bits w) res ∧
          (w = 32 → armGpr.zeroUpper32ShiftAlu = true → armMach.getGpr s' rd = res.setWidth 64)) ∧
        armMach.mem s' = armMach.mem s ∧
        armMach.getGpr s' sr = armMach.getGpr s sr)
      post := by
  letI := h
  obtain rfl : sr = .reg .X16 := Option.some.inj hsr.symm
  rcases armShiftedAlu?_eq_some hins with ⟨_, op, _, _, _, _, _, hop, _, _, _, _, _⟩
  have hx16 : rd ≠ .reg .X16 := fun e => hrd (e ▸ x16_mem_scratch)
  apply armFallsTo_of_wp
  refine armWp_mono (armShiftedAlu_wp_full hins hop ha hb) ?_
  intro s' hs
  exact ⟨⟨armShiftAluOfOpCode_wp_of hop
    (post := fun res => GprHolds (armMach.getGpr s' rd) (.bits w) res ∧
      (w = 32 → armGpr.zeroUpper32ShiftAlu = true → armMach.getGpr s' rd = res.setWidth 64))
    ⟨hs.1.holds, fun h32 _ => by subst h32; exact hs.1.zero32⟩, hs.2.1, hs.2.2.2 hx16⟩, hs.2.2.1⟩

/-- Zero-extending `armMach.FallsTo` spec for `w = 32`: guarantees upper 32 bits of `rd` are 0. -/
theorem armShiftedAlu_zero32 (h : Host) {steps : Nat}
    (c : OpCode [.bits 32, .bits 32] [.bits 32])
    (ra rb : Reg) (sh : ArmShiftOp) (k : Nat) (rd : Reg)
    (dirs : List Directive) (clob : FlagMask)
    (hins : armShiftedAlu? 32 c ra rb sh k rd = some (dirs, clob))
    (s : MachineData) (va vb : BitVec 32)
    (ha : GprHolds (armMach.getGpr s ra) (.bits 32) va)
    (hb : GprHolds (armMach.getGpr s rb) (.bits 32) vb)
    (post : MachineState → Prop) :
    armMach.FallsTo armCondReads h steps dirs (rd :: armScratch) [] clob s
      (fun s' =>
        c.wp (va, sh.eval vb k, ()) (fun (res, ()) =>
          armMach.getGpr s' rd = res.setWidth 64) ∧
        armMach.mem s' = armMach.mem s ∧
        armMach.Frame armCondReads s s' (rd :: armScratch) [] clob)
      post := by
  rcases armShiftedAlu?_eq_some hins with ⟨_, op, _, _, _, _, _, hop, _, _, _, _, _⟩
  apply armFallsTo_of_wp
  refine armWp_mono (@armShiftedAlu_wp h 32 c op ra rb sh k rd dirs clob hins hop s va vb ha hb) ?_
  intro s' hs
  exact ⟨⟨armShiftAluOfOpCode_wp_of hop
    (post := fun res => armMach.getGpr s' rd = res.setWidth 64) hs.1.zero32,
    hs.2.1, hs.2.2⟩, hs.2.2⟩

/-- Exact-result `FallsTo` theorem exposing `ArmShiftAluOp.eval` and `[rd]` framing directly. -/
theorem armShiftedAlu_fallsTo_eval (h : Host) {steps : Nat} {w : Nat}
    {c : OpCode [.bits w, .bits w] [.bits w]} {op : ArmShiftAluOp}
    (ra rb : Reg) (sh : ArmShiftOp) (k : Nat) (rd : Reg)
    (dirs : List Directive) (clob : FlagMask)
    (hins : armShiftedAlu? w c ra rb sh k rd = some (dirs, clob))
    (hop : armShiftAluOfOpCode? c = some op)
    (s : MachineData) (va vb : BitVec w)
    (ha : GprHolds (armMach.getGpr s ra) (.bits w) va)
    (hb : GprHolds (armMach.getGpr s rb) (.bits w) vb)
    (post : MachineState → Prop) :
    armMach.FallsTo armCondReads h steps dirs (rd :: armScratch) [] clob s
      (fun s' =>
        GprHoldsZ (armMach.getGpr s' rd) w (op.eval va (sh.eval vb k)) ∧
        armMach.mem s' = armMach.mem s)
      post := by
  apply armFallsTo_of_wp
  exact armWp_mono (@armShiftedAlu_wp h w c op ra rb sh k rd dirs clob hins hop s va vb ha hb)
    (fun _ hs => ⟨⟨hs.1, hs.2.1⟩, hs.2.2⟩)

/-! ## 2. Shared `armCmpFinish` Combinator & Shifted `CMP` (`SUBS_s`) -/

theorem armCmpFinish_wp [Host] {cmpIns : Instr} {cond : ArmCond}
    {dst : PDst Reg Empty ArmCond .bool} {c : List Instr} {clob : FlagMask}
    {w : Nat} {x y : BitVec w} {res : Bool} {s : MachineData}
    (hw : w = 32 ∨ w = 64)
    (hcmp : _root_.Program.wp (emitClean [cmpIns]) (fun sx =>
      sx.status = StatusFlags.subs (x - y) x y ∧ sx.dmem = s.dmem ∧
      armMach.Frame armCondReads s sx armScratch [] maskNZCV) (fun _ _ => False) s)
    (hres : cond.interp (StatusFlags.subs (x - y) x y) = res)
    (hfin : armCmpFinish cmpIns cond dst = some (c, clob)) :
    _root_.Program.wp (emitClean c) (fun s' =>
      armMach.PDstHolds s' .bool dst res ∧
      (∀ rd, dst = .gpr rd → AbiGprHolds (armMach.getGpr s' rd) .bool res) ∧
      FlagCmpOk armMach armGpr s' x y false ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (dst.gprs ++ armScratch) [] clob)
      (fun _ _ => False) s := by
  have hfc : ∀ {sx : MachineData}, sx.status = StatusFlags.subs (x - y) x y →
      FlagCmpOk armMach armGpr sx x y false := by
    intro sx hst co cnd _ hco
    cases hco; dsimp only [Machine.evalCond, armMach]; rw [hst]
    exact armCmpCond_subs hw co x y
  cases dst with
  | vec v => exact v.elim
  | flag cf =>
    dsimp only [armCmpFinish] at hfin; split at hfin
    · rename_i heq; simp only [beq_iff_eq] at heq; subst heq
      rcases Option.some.inj hfin with ⟨rfl, rfl⟩
      refine armWp_mono hcmp ?_; rintro sx ⟨hst, hdm, hfr⟩
      exact ⟨by change cf.interp sx.status = res; rw [hst]; exact hres,
        (fun _ h => nomatch h), hfc hst, hdm, hfr⟩
    · cases hfin
  | gpr r => cases r with
    | SP => cases hfin
    | reg d =>
      rcases Option.some.inj hfin with ⟨rfl, rfl⟩
      rw [emitClean_cons, emitClean_cons, emitClean_nil]
      refine armWp_cons (by simpa [emitClean_cons, emitClean_nil] using hcmp) ?_
      rintro sx ⟨hst, hdm, hfr⟩
      refine armWp_mono (armCset64_wp d cond sx) ?_; rintro sy rfl
      have hcc : cond.interp sx.status = res := by rw [hst]; exact hres
      have habi : AbiGprHolds (armMach.getGpr (wr sx d
          (BitVec.ofNat 64 (cond.interp sx.status).toNat)) (.reg d)) .bool res := by
        simp only [AbiGprHolds, get_wr_same, hcc]
      refine ⟨habi.toGprHolds, (fun _ h => by cases h; exact habi), hfc hst, hdm,
        armFrame_nzcv fun r hr => ?_⟩
      have hne : r ≠ .reg d ∧ r ∉ armScratch :=
        ⟨fun e => hr (e ▸ List.mem_cons_self), fun hm => hr (List.mem_cons_of_mem _ hm)⟩
      rw [get_wr_of_ne sx d _ r hne.1]; exact hfr.1 r hne.2

private theorem armShiftedCmpInstr_wp [Host] (rw : RegWidth) (baseR shiftR : XReg)
    (sh : ArmShiftOp) (k : Nat) (hk : k < rw.bits) (s : MachineData) :
    _root_.Program.wp (emitClean [armShiftedCmpInstrI rw baseR shiftR sh k])
      (fun sx =>
        let va := (s.regs.getXReg baseR).toBitVec.setWidth rw.bits
        let vb := sh.eval ((s.regs.getXReg shiftR).toBitVec.setWidth rw.bits) k
        sx.status = StatusFlags.subs (va - vb) va vb ∧ sx.dmem = s.dmem ∧
        armMach.Frame armCondReads s sx armScratch [] maskNZCV)
      (fun _ _ => False) s := by
  rw [emitClean_cons, emitClean_nil]
  have hs := fun p => armShiftRegExpr_interp rw shiftR sh k hk s.regs p
  cases rw <;>
    exact armWp_mono (armStatusScratch_after (armDirFallsTo_wp fun {_} p next jmp Q hk' => by
      have hsp := hs p
      dsimp only [armShiftedCmpInstrI, armIselInsI, RegWidth.bits, MemWidth.bits] at hsp ⊢
      simp only [t_step_simp, Reg64s.setRegOrZr_xzr, RegWidth.bits, MemWidth.bits,
        BitVec.setWidth_eq] at hsp ⊢
      rw [hsp]; exact hk' _ rfl) rfl
      (Machine.Frame.refl (M := armMach) armCondReads s armScratch [] maskNone))
      (fun _ hs => ⟨hs.2.1, hs.2.2.1, hs.2.2.2⟩)

private theorem armShiftedCmpFlagsOut_eq {o : CmpOp} {w : Nat} {lhsShift : Bool}
    {dst : PDst Reg Empty ArmCond .bool} {lf : Bool}
    (h : armShiftedCmpFlagsOut o w lhsShift dst = some lf) : lf = !lhsShift := by
  dsimp only [armShiftedCmpFlagsOut] at h
  cases hbw : (w == 32 || w == 64)
  · rw [hbw] at h; cases h
  · rw [hbw, if_not_true_eq] at h
    cases dst with
    | vec v => exact v.elim
    | gpr r => cases r with | SP => cases h | reg _ => exact (Option.some.inj h).symm
    | flag cf =>
      by_cases hcf : (cf == armCmpCond (if lhsShift then o.swap else o)) = true
      · simp only [hcf] at h; exact (Option.some.inj h).symm
      · simp only [hcf, Bool.false_eq_true, ↓reduceIte] at h; cases h

/-- Label-freedom for `armShiftedCmp?`. -/
theorem armShiftedCmp_noLab {o : CmpOp} {w : Nat} {ra rb : Reg} {sh : ArmShiftOp} {k : Nat}
    {lhsShift : Bool} {dst : PDst Reg Empty ArmCond .bool}
    {dirs : List Directive} {clob : FlagMask}
    (h : armShiftedCmp? o w ra rb sh k lhsShift dst = some (dirs, clob)) (l : Sym) :
    Kraken.Directive.label l ∉ dirs :=
  emitCleanPair_noLab h l

/-- Full WP theorem for `armShiftedCmp?`, proving bool + ABI dest semantics + `FlagCmpOk`. -/
theorem armShiftedCmp_wp [Host] {o : CmpOp} {w : Nat} {ra rb : Reg} {sh : ArmShiftOp} {k : Nat}
    {lhsShift : Bool} {dst : PDst Reg Empty ArmCond .bool}
    {dirs : List Directive} {clob : FlagMask}
    (hins : armShiftedCmp? o w ra rb sh k lhsShift dst = some (dirs, clob))
    {s : MachineData} {va vb : BitVec w}
    (ha : GprHolds (armMach.getGpr s ra) (.bits w) va)
    (hb : GprHolds (armMach.getGpr s rb) (.bits w) vb) :
    let lhs := if lhsShift then sh.eval va k else va
    let rhs := if lhsShift then vb else sh.eval vb k
    _root_.Program.wp dirs
      (fun s' =>
        armMach.PDstHolds s' .bool dst (o.evalBits lhs rhs) ∧
        (∀ rd, dst = .gpr rd → AbiGprHolds (armMach.getGpr s' rd) .bool (o.evalBits lhs rhs)) ∧
        (∀ {lf}, armShiftedCmpFlagsOut o w lhsShift dst = some lf →
          FlagCmpOk armMach armGpr s' (if lf then lhs else rhs) (if lf then rhs else lhs) false) ∧
        armMach.mem s' = armMach.mem s ∧
        armMach.Frame armCondReads s s' (dst.gprs ++ armScratch) [] clob)
      (fun _ _ => False) s := by
  obtain ⟨ci, hci, rfl⟩ := emitCleanPair_eq_some.mp hins
  dsimp only [armShiftedCmpIns] at hci
  cases hklt : Nat.blt k w
  · rw [hklt] at hci; cases hci
  · rw [hklt, if_not_true_eq] at hci
    have hk : k < w := Nat.blt_eq.mp hklt
    cases hw : armShiftWidth? w with
    | none => rw [hw] at hci; cases hci
    | some rw =>
      rw [hw] at hci
      cases hra : armRegX? ra with
      | none => rw [hra] at hci; cases hci
      | some a =>
        rw [hra] at hci
        cases hrb : armRegX? rb with
        | none => rw [hrb] at hci; cases hci
        | some b =>
          rw [hrb] at hci
          obtain rfl := armRegX?_eq hra; obtain rfl := armRegX?_eq hrb
          have hbits := armShiftWidth?_bits hw; subst hbits
          have hw3264 : rw.bits = 32 ∨ rw.bits = 64 := by
            cases rw <;> simp [RegWidth.bits, MemWidth.bits]
          have ha' : (s.regs.getXReg a).toBitVec.setWidth rw.bits = va := ha.2
          have hb' : (s.regs.getXReg b).toBitVec.setWidth rw.bits = vb := hb.2
          cases lhsShift
          · simp only [Bool.false_eq_true, ↓reduceIte] at hci ⊢
            have hwp := armCmpFinish_wp hw3264 (armShiftedCmpInstr_wp rw a b sh k hk s)
              (armCmpCond_subs hw3264 o _ _) hci
            rw [ha', hb'] at hwp
            exact armWp_mono hwp fun _ hs =>
              ⟨hs.1, hs.2.1, fun hfl => by rw [armShiftedCmpFlagsOut_eq hfl]; exact hs.2.2.1,
                hs.2.2.2.1, hs.2.2.2.2⟩
          · simp only [↓reduceIte] at hci ⊢
            have hwp := armCmpFinish_wp hw3264 (armShiftedCmpInstr_wp rw b a sh k hk s)
              (by rw [armCmpCond_subs hw3264, CmpOp.swap_evalBits]) hci
            rw [ha', hb'] at hwp
            exact armWp_mono hwp fun _ hs =>
              ⟨hs.1, hs.2.1, fun hfl => by rw [armShiftedCmpFlagsOut_eq hfl]; exact hs.2.2.1,
                hs.2.2.2.1, hs.2.2.2.2⟩

/-- `FallsTo` specification for `armShiftedCmp?`. -/
theorem armShiftedCmp_spec (h : Host) {steps : Nat} {o : CmpOp} {w : Nat}
    (ra rb : Reg) (sh : ArmShiftOp) (k : Nat) (lhsShift : Bool)
    (dst : PDst Reg Empty ArmCond .bool) (dirs : List Directive) (clob : FlagMask)
    (hins : armShiftedCmp? o w ra rb sh k lhsShift dst = some (dirs, clob))
    (s : MachineData) (va vb : BitVec w)
    (ha : GprHolds (armMach.getGpr s ra) (.bits w) va)
    (hb : GprHolds (armMach.getGpr s rb) (.bits w) vb)
    (post : MachineState → Prop) :
    let lhs := if lhsShift then sh.eval va k else va
    let rhs := if lhsShift then vb else sh.eval vb k
    armMach.FallsTo armCondReads h steps dirs (dst.gprs ++ armScratch) [] clob s
      (fun s' =>
        armMach.PDstHolds s' .bool dst (o.evalBits lhs rhs) ∧
        (∀ {lf}, armShiftedCmpFlagsOut o w lhsShift dst = some lf →
          FlagCmpOk armMach armGpr s' (if lf then lhs else rhs) (if lf then rhs else lhs) false) ∧
        armMach.mem s' = armMach.mem s)
      post := by
  letI := h
  refine armFallsTo_of_wp (armWp_mono (armShiftedCmp_wp hins ha hb) ?_)
  rintro s' ⟨hpd, _, hfc, hdm, hfr⟩
  exact ⟨⟨hpd, hfc, hdm⟩, hfr⟩

/-! ## 3. Extended-Register Semantics & `ADD_e`/`SUB_e`/`SUBS_e` Correctness -/

private theorem apply_extend_shift (v : BitVec 64) (t : ExtendType) (k : Nat) {amt : ExtendAmount}
    (hamt : armExtShiftAmount? k = some amt) :
    BitVec.apply_extend v { type := t, amount := amt } =
      (BitVec.apply_extend v { type := t, amount := .E0 }) <<< k := by
  rcases k with _ | _ | _ | _ | _ | k <;> dsimp only [armExtShiftAmount?] at hamt
  · cases hamt; exact (Int.shiftLeft_zero _).symm
  · cases hamt; rfl
  · cases hamt; rfl
  · cases hamt; rfl
  · cases hamt; rfl
  · cases hamt

private theorem ofInt_shiftLeft (w : Nat) (z : Int) (m : Nat) :
    BitVec.ofInt w (z <<< m) = BitVec.ofInt w z <<< m := by
  rw [Int.shiftLeft_eq, show (2 : Int) ^ m = ((2 ^ m : Nat) : Int) from by simp,
    BitVec.ofInt_mul, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    Nat.mul_mod_mod]

private theorem ofInt_apply_extend_E0 (rw : RegWidth) (v : BitVec 64) (e : ArmExtType) :
    BitVec.ofInt rw.bits (BitVec.apply_extend v { type := e.toKraken, amount := .E0 }) =
      if e.isSigned then (v.setWidth e.srcBits).signExtend rw.bits
      else (v.setWidth e.srcBits).zeroExtend rw.bits := by
  have hunsigned : ∀ {n : Nat} (hn : n ≤ rw.bits) (x : BitVec n),
      BitVec.ofInt rw.bits x.unsigned = x.zeroExtend rw.bits := fun {n} hn x => by
    rw [BitVec.unsigned, BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    have hpow : 2 ^ n ≤ 2 ^ rw.bits := Nat.pow_le_pow_right (by decide) hn
    simp only [BitVec.toNat_ofNat, BitVec.zeroExtend, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt hpow)]
  have hsigned : ∀ {n : Nat} (hn : n ≤ rw.bits) (x : BitVec n),
      BitVec.ofInt rw.bits x.signed = x.signExtend rw.bits := fun hn x => by
    have hx : x.signed = (x.signExtend rw.bits).signed := by
      rw [BitVec.signed, BitVec.signed, BitVec.toInt_signExtend_of_le hn]
    rw [hx, BitVec.signed, BitVec.ofInt_toInt]
  have htake : ∀ (n : Nat), v.take n = v.setWidth n := fun n => by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.take, BitVec.extractLsb']
  have h8 : 8 ≤ rw.bits := by cases rw <;> decide
  have h16 : 16 ≤ rw.bits := by cases rw <;> decide
  have h32 : 32 ≤ rw.bits := by cases rw <;> decide
  cases e
  · change BitVec.ofInt rw.bits (v.take 8).unsigned = (v.setWidth 8).zeroExtend rw.bits
    rw [htake, hunsigned h8]
  · change BitVec.ofInt rw.bits (v.take 8).signed = (v.setWidth 8).signExtend rw.bits
    rw [htake, hsigned h8]
  · change BitVec.ofInt rw.bits (v.take 16).unsigned = (v.setWidth 16).zeroExtend rw.bits
    rw [htake, hunsigned h16]
  · change BitVec.ofInt rw.bits (v.take 16).signed = (v.setWidth 16).signExtend rw.bits
    rw [htake, hsigned h16]
  · change BitVec.ofInt rw.bits (v.take 32).unsigned = (v.setWidth 32).zeroExtend rw.bits
    rw [htake, hunsigned h32]
  · change BitVec.ofInt rw.bits (v.take 32).signed = (v.setWidth 32).signExtend rw.bits
    rw [htake, hsigned h32]

private theorem ofInt_apply_extend (rw : RegWidth) (rb : XReg) (e : ArmExtType)
    (k : Nat) {amt : ExtendAmount} (hamt : armExtShiftAmount? k = some amt)
    (regs : Reg64s) (mem : Std.Rco Int64) :
    BitVec.ofInt rw.bits ((armExtRegExpr rb e amt).interp regs mem) =
      e.eval ((regs.getXReg rb).toBitVec.setWidth e.srcBits) k := by
  change BitVec.ofInt rw.bits
    (BitVec.apply_extend (regs.getXReg rb).toBitVec { type := e.toKraken, amount := amt }) = _
  rw [apply_extend_shift _ _ k hamt, ofInt_shiftLeft, ofInt_apply_extend_E0]
  rfl

private theorem armExtAluDir_wp [Host] (op : ArmExtAluOp) (rw : RegWidth)
    (rd ra rb : XReg) (e : ArmExtType) (k : Nat) {amt : ExtendAmount}
    (hamt : armExtShiftAmount? k = some amt) (s : MachineData) :
    _root_.Program.wp [armExtAluDirI op rw rd ra rb e amt]
      (fun s' =>
        let va := (s.regs.getXReg ra).toBitVec.setWidth rw.bits
        let vb : BitVec rw.bits := e.eval ((s.regs.getXReg rb).toBitVec.setWidth e.srcBits) k
        s' = wr s rd ((op.eval va vb).setWidth 64))
      (fun _ _ => False) s := by
  have he := fun p => ofInt_apply_extend rw rb e k hamt s.regs p
  cases rw <;> cases op <;>
    exact armDirFallsTo_wp fun {_} p next jmp Q hk => by
      have hep := he p
      dsimp only [armExtAluDirI, armExtAluInstrI, RegWidth.bits, MemWidth.bits] at hep ⊢
      simp only [t_step_simp, BitVec.setWidth_eq] at hep ⊢
      rw [hep]; exact hk _ (by simp [ArmExtAluOp.eval, wr])

private theorem armExtAluOfOpCode_wp_of {w : Nat}
    {c : OpCode [.bits w, .bits w] [.bits w]} {op : ArmExtAluOp}
    (hc : armExtAluOfOpCode? c = some op)
    {va vb : BitVec w} {post : BitVec w → Prop} (hp : post (op.eval va vb)) :
    c.wp (va, vb, ()) (fun (res, ()) => post res) := by
  have heq : (c = .add (.bits w) ∧ op = .add) ∨ (c = .sub (.bits w) ∧ op = .sub) := by
    apply Classical.byContradiction; intro h
    cases c with
    | add _ => cases hc; exact h (Or.inl ⟨rfl, rfl⟩)
    | sub _ => cases hc; exact h (Or.inr ⟨rfl, rfl⟩)
    | _ => exact Option.some_ne_none _ hc.symm
  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hp

/-- Label-freedom for `armExtAlu?`. -/
theorem armExtAlu_noLab {w : Nat} {c : OpCode [.bits w, .bits w] [.bits w]}
    {ra rb : Reg} {e : ArmExtType} {k : Nat} {rd : Reg}
    {dirs : List Directive} {clob : FlagMask}
    (h : armExtAlu? w c ra rb e k rd = some (dirs, clob)) (l : Sym) :
    Kraken.Directive.label l ∉ dirs :=
  emitCleanPair_noLab h l

private theorem armExtAlu?_eq_some {w : Nat} {c : OpCode [.bits w, .bits w] [.bits w]}
    {ra rb : Reg} {e : ArmExtType} {k : Nat} {rd : Reg}
    {dirs : List Directive} {clob : FlagMask}
    (hins : armExtAlu? w c ra rb e k rd = some (dirs, clob)) :
    ∃ rw op amt d a b,
      armShiftWidth? w = some rw ∧
      armExtAluOfOpCode? c = some op ∧
      armExtShiftAmount? k = some amt ∧
      rd = .reg d ∧ ra = .reg a ∧ rb = .reg b ∧
      dirs = [armExtAluDirI op rw d a b e amt] ∧
      clob = maskNone := by
  unfold armExtAlu? armExtAluIns at hins
  rcases emitCleanPair_eq_some.mp hins with ⟨raw, hraw, rfl⟩
  rcases Option.map_eq_some_iff.mp hraw with ⟨insList, hinsList, hpair⟩
  cases hpair
  cases hw : armShiftWidth? w with
  | none => rw [hw] at hinsList; cases hinsList
  | some rw =>
    rw [hw] at hinsList
    cases hop : armExtAluOfOpCode? c with
    | none => rw [hop] at hinsList; cases hinsList
    | some op =>
      rw [hop] at hinsList
      cases hamt : armExtShiftAmount? k with
      | none => rw [hamt] at hinsList; cases hinsList
      | some amt =>
        rw [hamt] at hinsList
        cases hrd : armRegX? rd with
        | none => rw [hrd] at hinsList; cases hinsList
        | some d =>
          rw [hrd] at hinsList
          cases hra : armRegX? ra with
          | none => rw [hra] at hinsList; cases hinsList
          | some a =>
            rw [hra] at hinsList
            cases hrb : armRegX? rb with
            | none => rw [hrb] at hinsList; cases hinsList
            | some b =>
              rw [hrb] at hinsList; cases Option.some.inj hinsList
              exact ⟨rw, op, amt, d, a, b, rfl, rfl, rfl, armRegX?_eq hrd, armRegX?_eq hra,
                armRegX?_eq hrb, rfl, rfl⟩

/-- Full WP theorem for `armExtAlu?` with `GprHoldsZ` and `rd :: armScratch` framing. -/
theorem armExtAlu_wp [Host] {w : Nat}
    {c : OpCode [.bits w, .bits w] [.bits w]} {op : ArmExtAluOp}
    {ra rb : Reg} {e : ArmExtType} {k : Nat} {rd : Reg}
    {dirs : List Directive} {clob : FlagMask}
    (hins : armExtAlu? w c ra rb e k rd = some (dirs, clob))
    (hop : armExtAluOfOpCode? c = some op)
    {s : MachineData} {va : BitVec w} {vb : BitVec e.srcBits}
    (ha : GprHolds (armMach.getGpr s ra) (.bits w) va)
    (hb : GprHolds (armMach.getGpr s rb) (.bits e.srcBits) vb) :
    _root_.Program.wp dirs
      (fun s' =>
        GprHoldsZ (armMach.getGpr s' rd) w (op.eval va (e.eval vb k)) ∧
        armMach.mem s' = armMach.mem s ∧
        armMach.Frame armCondReads s s' (rd :: armScratch) [] clob)
      (fun _ _ => False) s := by
  rcases armExtAlu?_eq_some hins with
    ⟨rw, op', amt, d, a, b, hw, hop', hamt, rfl, rfl, rfl, rfl, rfl⟩
  rw [hop] at hop'; injection hop' with hopEq; subst hopEq
  have hbits := armShiftWidth?_bits hw; subst hbits
  have hw64 : rw.bits ≤ 64 := by cases rw <;> decide
  have hva : (s.regs.getXReg a).toBitVec.setWidth rw.bits = va := ha.2
  have hvb : (s.regs.getXReg b).toBitVec.setWidth e.srcBits = vb := hb.2
  have hdir := armExtAluDir_wp op rw d a b e k hamt s
  simp only [hva, hvb] at hdir
  exact armWrDst_of_eq hw64 d hdir (setWidth_setWidth64_eq hw64 _) (fun _ => rfl)

/-- `FallsTo` specification for `armExtAlu?` against `OpCode.wp`. -/
theorem armExtAlu_spec (h : Host) {steps : Nat} {w : Nat}
    (c : OpCode [.bits w, .bits w] [.bits w])
    (ra rb : Reg) (e : ArmExtType) (k : Nat) (rd : Reg)
    (dirs : List Directive) (clob : FlagMask)
    (hins : armExtAlu? w c ra rb e k rd = some (dirs, clob))
    (s : MachineData) (va : BitVec w) (vb : BitVec e.srcBits)
    (ha : GprHolds (armMach.getGpr s ra) (.bits w) va)
    (hb : GprHolds (armMach.getGpr s rb) (.bits e.srcBits) vb)
    (post : MachineState → Prop) :
    armMach.FallsTo armCondReads h steps dirs (rd :: armScratch) [] clob s
      (fun s' =>
        c.wp (va, e.eval vb k, ()) (fun (res, ()) =>
          GprHolds (armMach.getGpr s' rd) (.bits w) res) ∧
        armMach.mem s' = armMach.mem s ∧
        armMach.Frame armCondReads s s' (rd :: armScratch) [] clob)
      post := by
  rcases armExtAlu?_eq_some hins with ⟨_, op, _, _, _, _, _, hop, _, _, _, _, _, _⟩
  apply armFallsTo_of_wp
  refine armWp_mono (@armExtAlu_wp h w c op ra rb e k rd dirs clob hins hop s va vb ha hb) ?_
  intro s' hs
  exact ⟨⟨armExtAluOfOpCode_wp_of hop
    (post := fun res => GprHolds (armMach.getGpr s' rd) (.bits w) res) hs.1.holds,
    hs.2.1, hs.2.2⟩, hs.2.2⟩

/-- Zero-extending `FallsTo` specification for 32-bit `armExtAlu?`. -/
theorem armExtAlu_zero32 (h : Host) {steps : Nat}
    (c : OpCode [.bits 32, .bits 32] [.bits 32])
    (ra rb : Reg) (e : ArmExtType) (k : Nat) (rd : Reg)
    (dirs : List Directive) (clob : FlagMask)
    (hins : armExtAlu? 32 c ra rb e k rd = some (dirs, clob))
    (s : MachineData) (va : BitVec 32) (vb : BitVec e.srcBits)
    (ha : GprHolds (armMach.getGpr s ra) (.bits 32) va)
    (hb : GprHolds (armMach.getGpr s rb) (.bits e.srcBits) vb)
    (post : MachineState → Prop) :
    armMach.FallsTo armCondReads h steps dirs (rd :: armScratch) [] clob s
      (fun s' =>
        c.wp (va, e.eval vb k, ()) (fun (res, ()) =>
          armMach.getGpr s' rd = res.setWidth 64) ∧
        armMach.mem s' = armMach.mem s ∧
        armMach.Frame armCondReads s s' (rd :: armScratch) [] clob)
      post := by
  rcases armExtAlu?_eq_some hins with ⟨_, op, _, _, _, _, _, hop, _, _, _, _, _, _⟩
  apply armFallsTo_of_wp
  refine armWp_mono (@armExtAlu_wp h 32 c op ra rb e k rd dirs clob hins hop s va vb ha hb) ?_
  intro s' hs
  exact ⟨⟨armExtAluOfOpCode_wp_of hop
    (post := fun res => armMach.getGpr s' rd = res.setWidth 64) hs.1.zero32,
    hs.2.1, hs.2.2⟩, hs.2.2⟩

private theorem armExtCmpInstr_wp [Host] (rw : RegWidth) (baseR extR : XReg)
    (e : ArmExtType) (k : Nat) {amt : ExtendAmount} (hamt : armExtShiftAmount? k = some amt)
    (s : MachineData) :
    _root_.Program.wp (emitClean [armExtCmpInstrI rw baseR extR e amt])
      (fun sx =>
        let va := (s.regs.getXReg baseR).toBitVec.setWidth rw.bits
        let vb : BitVec rw.bits := e.eval ((s.regs.getXReg extR).toBitVec.setWidth e.srcBits) k
        sx.status = StatusFlags.subs (va - vb) va vb ∧ sx.dmem = s.dmem ∧
        armMach.Frame armCondReads s sx armScratch [] maskNZCV)
      (fun _ _ => False) s := by
  rw [emitClean_cons, emitClean_nil]
  have hext := fun p => ofInt_apply_extend rw extR e k hamt s.regs p
  cases rw <;>
    exact armWp_mono (armStatusScratch_after (armDirFallsTo_wp fun {_} p next jmp Q hk' => by
      have hextp := hext p
      simp only [armExtCmpInstrI, armIselInsI, t_step_simp, Reg64s.setRegOrZr_xzr,
        RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq] at hextp ⊢
      rw [hextp]; exact hk' _ rfl) rfl
      (Machine.Frame.refl (M := armMach) armCondReads s armScratch [] maskNone))
      (fun _ hs => ⟨hs.2.1, hs.2.2.1, hs.2.2.2⟩)

/-- Label-freedom for `armExtCmp?`. -/
theorem armExtCmp_noLab {o : CmpOp} {w : Nat} {ra rb : Reg} {e : ArmExtType} {k : Nat}
    {lhsExt : Bool} {dst : PDst Reg Empty ArmCond .bool}
    {dirs : List Directive} {clob : FlagMask}
    (h : armExtCmp? o w ra rb e k lhsExt dst = some (dirs, clob)) (l : Sym) :
    Kraken.Directive.label l ∉ dirs :=
  emitCleanPair_noLab h l

/-- Full WP theorem for `armExtCmp?`, proving boolean destination semantics + `FlagCmpOk`. -/
theorem armExtCmp_wp [Host] {o : CmpOp} {w : Nat} {ra rb : Reg} {e : ArmExtType} {k : Nat}
    {lhsExt : Bool} {dst : PDst Reg Empty ArmCond .bool}
    {dirs : List Directive} {clob : FlagMask}
    (hins : armExtCmp? o w ra rb e k lhsExt dst = some (dirs, clob))
    {s : MachineData} {vBase : BitVec w} {vExt : BitVec e.srcBits}
    (hBase : GprHolds (armMach.getGpr s (if lhsExt then rb else ra)) (.bits w) vBase)
    (hExt : GprHolds (armMach.getGpr s (if lhsExt then ra else rb)) (.bits e.srcBits) vExt) :
    let lhs : BitVec w := if lhsExt then e.eval vExt k else vBase
    let rhs : BitVec w := if lhsExt then vBase else e.eval vExt k
    _root_.Program.wp dirs
      (fun s' =>
        armMach.PDstHolds s' .bool dst (o.evalBits lhs rhs) ∧
        (∀ {lf}, armExtCmpFlagsOut o w lhsExt dst = some lf →
          FlagCmpOk armMach armGpr s' (if lf then lhs else rhs) (if lf then rhs else lhs) false) ∧
        armMach.mem s' = armMach.mem s ∧
        armMach.Frame armCondReads s s' (dst.gprs ++ armScratch) [] clob)
      (fun _ _ => False) s := by
  obtain ⟨ci, hci, rfl⟩ := emitCleanPair_eq_some.mp hins
  dsimp only [armExtCmpIns] at hci
  cases hw : armShiftWidth? w with
  | none => rw [hw] at hci; cases hci
  | some rw =>
    rw [hw] at hci
    cases hamt : armExtShiftAmount? k with
    | none => rw [hamt] at hci; cases hci
    | some amt =>
      rw [hamt] at hci
      cases hra : armRegX? ra with
      | none => rw [hra] at hci; cases hci
      | some a =>
        rw [hra] at hci
        cases hrb : armRegX? rb with
        | none => rw [hrb] at hci; cases hci
        | some b =>
          rw [hrb] at hci
          obtain rfl := armRegX?_eq hra; obtain rfl := armRegX?_eq hrb
          have hbits := armShiftWidth?_bits hw; subst hbits
          have hw3264 : rw.bits = 32 ∨ rw.bits = 64 := by
            cases rw <;> simp [RegWidth.bits, MemWidth.bits]
          cases lhsExt
          · simp only [Bool.false_eq_true, ↓reduceIte] at hci hBase hExt ⊢
            have ha' : (s.regs.getXReg a).toBitVec.setWidth rw.bits = vBase := hBase.2
            have hb' : (s.regs.getXReg b).toBitVec.setWidth e.srcBits = vExt := hExt.2
            have hwp := armCmpFinish_wp hw3264 (armExtCmpInstr_wp rw a b e k hamt s)
              (armCmpCond_subs hw3264 o _ _) hci
            rw [ha', hb'] at hwp
            exact armWp_mono hwp fun _ hs =>
              ⟨hs.1, fun hfl => by rw [armShiftedCmpFlagsOut_eq hfl]; exact hs.2.2.1,
                hs.2.2.2.1, hs.2.2.2.2⟩
          · simp only [↓reduceIte] at hci hBase hExt ⊢
            have ha' : (s.regs.getXReg a).toBitVec.setWidth e.srcBits = vExt := hExt.2
            have hb' : (s.regs.getXReg b).toBitVec.setWidth rw.bits = vBase := hBase.2
            have hwp := armCmpFinish_wp hw3264 (armExtCmpInstr_wp rw b a e k hamt s)
              (by rw [armCmpCond_subs hw3264, CmpOp.swap_evalBits]) hci
            rw [ha', hb'] at hwp
            exact armWp_mono hwp fun _ hs =>
              ⟨hs.1, fun hfl => by rw [armShiftedCmpFlagsOut_eq hfl]; exact hs.2.2.1,
                hs.2.2.2.1, hs.2.2.2.2⟩

/-- `FallsTo` specification for `armExtCmp?`. -/
theorem armExtCmp_spec (h : Host) {steps : Nat} {o : CmpOp} {w : Nat}
    (ra rb : Reg) (e : ArmExtType) (k : Nat) (lhsExt : Bool)
    (dst : PDst Reg Empty ArmCond .bool) (dirs : List Directive) (clob : FlagMask)
    (hins : armExtCmp? o w ra rb e k lhsExt dst = some (dirs, clob))
    (s : MachineData) (vBase : BitVec w) (vExt : BitVec e.srcBits)
    (hBase : GprHolds (armMach.getGpr s (if lhsExt then rb else ra)) (.bits w) vBase)
    (hExt : GprHolds (armMach.getGpr s (if lhsExt then ra else rb)) (.bits e.srcBits) vExt)
    (post : MachineState → Prop) :
    let lhs : BitVec w := if lhsExt then e.eval vExt k else vBase
    let rhs : BitVec w := if lhsExt then vBase else e.eval vExt k
    armMach.FallsTo armCondReads h steps dirs (dst.gprs ++ armScratch) [] clob s
      (fun s' =>
        armMach.PDstHolds s' .bool dst (o.evalBits lhs rhs) ∧
        (∀ {lf}, armExtCmpFlagsOut o w lhsExt dst = some lf →
          FlagCmpOk armMach armGpr s' (if lf then lhs else rhs) (if lf then rhs else lhs) false) ∧
        armMach.mem s' = armMach.mem s)
      post := by
  letI := h
  refine armFallsTo_of_wp (armWp_mono (armExtCmp_wp hins hBase hExt) ?_)
  rintro s' ⟨hpd, hfc, hdm, hfr⟩
  exact ⟨⟨hpd, hfc, hdm⟩, hfr⟩

end

section ParserChecks

open Kraken.AArch64.Parser

private example : armShiftedAlu? 32 (.add _) (.reg .X0) (.reg .X1) .lsl 0 (.reg .X0) =
    some (⸨prog| add w0, w0, w1, lsl #0 ⸩, maskNone) := by rfl

private example : armShiftedAlu? 32 (.add _) (.reg .X1) (.reg .X2) .lsl 3 (.reg .X0) =
    some (⸨prog| add w0, w1, w2, lsl #3 ⸩, maskNone) := by rfl

private example : armShiftedAlu? 64 (.add _) (.reg .X1) (.reg .X2) .lsl 63 (.reg .X0) =
    some (⸨prog| add x0, x1, x2, lsl #63 ⸩, maskNone) := by rfl

private example : armShiftedAlu? 32 (.sub _) (.reg .X3) (.reg .X4) .lsr 31 (.reg .X5) =
    some (⸨prog| sub w5, w3, w4, lsr #31 ⸩, maskNone) := by rfl

private example : armShiftedAlu? 64 (.sub _) (.reg .X3) (.reg .X4) .asr 17 (.reg .X5) =
    some (⸨prog| sub x5, x3, x4, asr #17 ⸩, maskNone) := by rfl

private example : armShiftedAlu? 32 (.and _) (.reg .X6) (.reg .X7) .lsr 12 (.reg .X8) =
    some (⸨prog| and w8, w6, w7, lsr #12 ⸩, maskNone) := by rfl

private example : armShiftedAlu? 64 (.or _) (.reg .X9) (.reg .X10) .asr 40 (.reg .X11) =
    some (⸨prog| orr x11, x9, x10, asr #40 ⸩, maskNone) := by rfl

private example : armShiftedAlu? 32 (.xor _) (.reg .X12) (.reg .X13) .asr 15 (.reg .X14) =
    some (⸨prog| eor w14, w12, w13, asr #15 ⸩, maskNone) := by rfl

private example :
    ⸨prog|
      subs xzr, x1, x2, lsl #3
      subs wzr, w3, w4, lsr #5
      subs xzr, x6, x5, asr #9
      csinc x0, xzr, xzr, lt
      add x0, x1, w2, uxtw #2
      sub x3, x4, w5, sxtw #1
      add w6, w7, w8, sxtb #0
      sub w9, w10, w11, uxth #4
      subs xzr, x1, w2, sxtw #3
      subs wzr, w4, w3, uxtb #1
      csinc x0, xzr, xzr, eq
    ⸩ =
      (armShiftedCmp? .eq 64 (.reg .X1) (.reg .X2) .lsl 3 false (.flag .eq)).elim [] Prod.fst ++
      (armShiftedCmp? .ult 32 (.reg .X3) (.reg .X4) .lsr 5 false (.flag .cc)).elim [] Prod.fst ++
      (armShiftedCmp? .sle 64 (.reg .X5) (.reg .X6) .asr 9 true
        (.gpr (.reg .X0))).elim [] Prod.fst ++
      (armExtAlu? 64 (.add _) (.reg .X1) (.reg .X2) .uxtw 2 (.reg .X0)).elim [] Prod.fst ++
      (armExtAlu? 64 (.sub _) (.reg .X4) (.reg .X5) .sxtw 1 (.reg .X3)).elim [] Prod.fst ++
      (armExtAlu? 32 (.add _) (.reg .X7) (.reg .X8) .sxtb 0 (.reg .X6)).elim [] Prod.fst ++
      (armExtAlu? 32 (.sub _) (.reg .X10) (.reg .X11) .uxth 4 (.reg .X9)).elim [] Prod.fst ++
      (armExtCmp? .sgt 64 (.reg .X1) (.reg .X2) .sxtw 3 false (.flag .gt)).elim [] Prod.fst ++
      (armExtCmp? .ne 32 (.reg .X3) (.reg .X4) .uxtb 1 true
        (.gpr (.reg .X0))).elim [] Prod.fst := by rfl

end ParserChecks

/-! ## `PureB` Bounds for `armShiftAlu` and `armShiftCmp` -/

theorem armShiftAlu_pureB {w o rd ra sh amt rb c cl}
    (h : armShiftAlu w o rd ra sh amt rb = some (c, cl)) : PureB c := by
  dsimp only [armShiftAlu] at h
  rcases armShiftedAlu?_eq_some h with ⟨rw, op, d, a, b, _, _, _, _, _, _, rfl, _⟩
  exact (PureIns.single (by cases op <;> rfl :
    isPureInstr (armShiftedAluInstrI op rw d a b _ amt) = true)).emitClean (by decide)

theorem armCmpFinish_pure {cmpIns : Instr} {c : ArmCond}
    {pd : PDst Reg Empty ArmCond .bool} {ci : List Instr} {cl : FlagMask}
    (hc : isPureInstr cmpIns = true) (h : armCmpFinish cmpIns c pd = some (ci, cl)) :
    PureIns 3 ci := by
  cases pd with
  | vec v => exact v.elim
  | flag cf =>
    dsimp only [armCmpFinish] at h
    by_cases hcf : (cf == c) = true
    · simp only [hcf] at h; cases Option.some.inj h
      exact (PureIns.single hc).mono (by decide)
    · simp only [hcf, Bool.false_eq_true, ↓reduceIte] at h; cases h
  | gpr r => cases r with
    | SP => cases h
    | reg d => cases h; exact (PureIns.two hc (armCset64I_pure d c)).mono (by decide)

private theorem armShiftedCmp?_pureB {o w ra rb sh n lhsShift pd c cl}
    (h : armShiftedCmp? o w ra rb sh n lhsShift pd = some (c, cl)) : PureB c :=
  PureB.of_emitCleanPair h fun _ _ h1 => by
    dsimp only [armShiftedCmpIns] at h1
    cases hklt : Nat.blt n w
    · rw [hklt] at h1; cases h1
    · rw [hklt, if_not_true_eq] at h1
      cases hw : armShiftWidth? w with
      | none => rw [hw] at h1; cases h1
      | some rw =>
        rw [hw] at h1
        cases ha : armRegX? ra with
        | none => rw [ha] at h1; cases h1
        | some a =>
          rw [ha] at h1
          cases hb : armRegX? rb with
          | none => rw [hb] at h1; cases h1
          | some b =>
            rw [hb] at h1
            cases lhsShift <;> exact armCmpFinish_pure rfl h1

theorem armShiftCmp_pureB {o w ra rb sh n lhsShift pd c cl}
    (h : armShiftCmp o w ra rb sh n lhsShift pd = some (c, cl)) : PureB c :=
  armShiftedCmp?_pureB h

end LeanQbe.T.Arm64
