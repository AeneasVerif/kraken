module

meta import Lean.Elab.Deriving.ToExpr
meta import Lean.Elab.Command
public import LeanQbe.T.CodeLayout
public import Kraken.AArch64.OmniSemantics
public import LeanQbe.T.Arm64.Host
public import LeanQbe.T.CodeWp
public import Kraken.AArch64.Sep
public import LeanQbe.T.Arm64.Regs
public import LeanQbe.T.Target
public import LeanQbe.T.StepSimp

/-!
# Shared Kraken AArch64 Target Base

Shared directive/register/memory abbreviations, `get`/`wr` register-file accessors, `ArmCond`
(restricting `CondCode` to the 14 invertible conditions), flag masks, `armCondReads`,
`armNegCond`, `armMach : Machine Reg Empty ArmCond Directive`, `keepsFlags_of_bits`, and
`[t_step_simp]` rules for `LeanQbe.T.Arm64.*` (isel and frames).
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64

@[expose] public section

/-! ## 1. Directive, register, and addressing abbreviations -/

/-- Program-independent AArch64 layout specification. -/
abbrev LayoutSpec := Kraken.LayoutSpec Instr ConstExpr

/-- Kraken AArch64 omnisemantic step interface for `LeanQbe.T.CodeWp`. -/
@[reducible] def armCodeSem :
    LeanQbe.T.CodeSem Instr ConstExpr MachineData MachineState Effects where
  mkState s a := ⟨s, a⟩
  getPc st := st.pc
  getData st := st.data
  pc_mk _ _ := rfl
  data_mk _ _ := rfl
  mk_eta _ := rfl
  done := Kraken.Effects.done
  all := Kraken.Effects.All
  all_done _ _ := Iff.rfl
  dirInterp e d s r next jmp :=
    letI : Kraken.Labels := Kraken.Executable.labels e
    Directive.interp d s r next jmp
  step1 := _root_.step1
  inert_of_size_zero := fun {p} _ _ _ hd hsz s r next jmp => by
    letI : Kraken.Labels := Kraken.Executable.labels p.toExecutable
    exact inert_of_size_zero hd hsz s r next jmp
  step1_of_zeroSizePrefix := fun {p} _ _ _ _ hpre s post => by
    unfold _root_.step1 Executable.step
    letI : Kraken.Labels := Kraken.Executable.labels p.toExecutable
    change (Directives.interp (p.toExecutable.directivesAtAddress _) s _ _).All post ↔ _
    rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix hpre]
    rfl
  dirInterp_label _ _ _ _ _ _ := rfl
  hostExe h := @Host.exe h
  hostExe_eq _ := rfl

/-- Weakest precondition of an AArch64 `Program` fragment embedded in an ambient `Host`. -/
abbrev _root_.Program.wp [Host] (p : _root_.Program) (Q : MachineData → Prop)
    (E : Int64 → MachineData → Prop) (s : MachineData) : Prop :=
  LeanQbe.T.CodeWp armCodeSem p Q E s

theorem _root_.Program.wp_mono [Host] {p : _root_.Program} {Q₁ Q₂ : MachineData → Prop}
    {E₁ E₂ : Int64 → MachineData → Prop} (hQ : ∀ s, Q₁ s → Q₂ s) (hE : ∀ a s, E₁ a s → E₂ a s)
    {s : MachineData} (h : _root_.Program.wp p Q₁ E₁ s) : _root_.Program.wp p Q₂ E₂ s :=
  LeanQbe.T.CodeWp.mono hQ hE h

theorem _root_.Program.wp_cons [Host] {d : Directive} {p : _root_.Program}
    {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    (h : _root_.Program.wp [d] (fun s' => _root_.Program.wp p Q E s') E s) :
    _root_.Program.wp (d :: p) Q E s :=
  LeanQbe.T.CodeWp.cons h

theorem _root_.Program.wp_append [Host] {p q : _root_.Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData}
    (h : _root_.Program.wp p (fun s' => _root_.Program.wp q Q E s') E s) :
    _root_.Program.wp (p ++ q) Q E s :=
  LeanQbe.T.CodeWp.append h

theorem _root_.Program.wp_nil [Host] {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} (h : Q s) : _root_.Program.wp [] Q E s :=
  LeanQbe.T.CodeWp.nil h

theorem _root_.Program.wp_singleton [Host] {d : Directive} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData}
    (h : ∀ k, Host.prog[k]? = some d →
      (d.interp s ⟨Host.addrOf k, Host.addrOf (k + 1)⟩
        (fun s' => .done ⟨s', Host.addrOf (k + 1)⟩) (fun a s' => .done ⟨s', a⟩)).All
          (fun st => (st.pc = Host.addrOf (k + 1) ∧ Q st.data) ∨ E st.pc st.data)) :
    _root_.Program.wp [d] Q E s :=
  LeanQbe.T.CodeWp.singleton (sem := armCodeSem) h

theorem _root_.Program.wp_label [Host] {l : Label} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} (h : Q s) :
    _root_.Program.wp [.label l] Q E s :=
  LeanQbe.T.CodeWp.label (sem := armCodeSem) h

theorem _root_.Program.step1_of_wp_at [Host] {p : _root_.Program}
    {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {post : @_root_.Post MachineState} {k : Nat} (hk : p.IsInfixAt Host.prog k)
    (hwp : _root_.Program.wp p Q E s)
    (hQ : ∀ s', Q s' → post ⟨s', Host.addrOf (k + p.length)⟩)
    (hE : ∀ a s', E a s' → post ⟨s', a⟩) :
    Eventually (step1 Host.exe) post ⟨s, Host.addrOf k⟩ :=
  LeanQbe.T.CodeWp.step1_of_wp_at hk hwp hQ hE

theorem _root_.Host.eventually_of_interp [Host] {k : Nat} {d : Directive} {p : _root_.Program}
    (hdp : (d :: p).IsInfixAt Host.prog k) {post : @_root_.Post MachineState} {s : MachineData}
    (h : (d.interp s ⟨Host.addrOf k, Host.addrOf (k + 1)⟩
      (fun s' => .done ⟨s', Host.addrOf (k + 1)⟩) (fun a s' => .done ⟨s', a⟩)).All post) :
    Eventually (step1 Host.exe) post ⟨s, Host.addrOf k⟩ :=
  LeanQbe.T.CodeHost.eventually_of_interp (sem := armCodeSem) hdp h

theorem _root_.Host.eventually_of_interp_cps [Host] {i : Nat} {d : Directive}
    {post : @_root_.Post MachineState} {s : MachineData} (hi : Host.prog[i]? = some d)
    (h : (d.interp s ⟨Host.addrOf i, Host.addrOf (i + 1)⟩
      (fun s' => .done ⟨s', Host.addrOf (i + 1)⟩) (fun a s' => .done ⟨s', a⟩)).All
        (fun st => Eventually (step1 Host.exe) post st)) :
    Eventually (step1 Host.exe) post ⟨s, Host.addrOf i⟩ :=
  LeanQbe.T.CodeHost.eventually_of_interp_cps (sem := armCodeSem) hi h

theorem _root_.Host.step1_iff_interp [Host] {k : Nat} {d : Directive}
    (hd : Host.prog[k]? = some d) (hz : 0 < Host.layout.size k)
    {post : @_root_.Post MachineState} {s : MachineData} :
    step1 Host.exe ⟨s, Host.addrOf k⟩ post ↔
      (d.interp s ⟨Host.addrOf k, Host.addrOf (k + 1)⟩
        (fun s' => .done ⟨s', Host.addrOf (k + 1)⟩) (fun a s' => .done ⟨s', a⟩)).All post :=
  LeanQbe.T.CodeHost.step1_iff_interp (sem := armCodeSem) hd hz

theorem _root_.Host.eventually_label [Host] {i : Nat} {l : Label}
    {post : @_root_.Post MachineState} {s : MachineData} (hi : Host.prog[i]? = some (.label l))
    (h : Eventually (step1 Host.exe) post ⟨s, Host.addrOf (i + 1)⟩) :
    Eventually (step1 Host.exe) post ⟨s, Host.addrOf i⟩ :=
  LeanQbe.T.CodeHost.eventually_label (sem := armCodeSem) hi h

/-- Architectural GP or stack-pointer register. -/
abbrev Reg := XRegOrSp

/-- AArch64 directive wrapper. -/
abbrev ins {w : RegWidth} (op : Operation w) : Directive :=
  .instr { operation_size := w, operation := op }

/-- `x_r` or `w_r`. -/
abbrev zr (r : XReg) (w : RegWidth) : RegOrZr w := .low (.reg r) w

/-- `xzr` or `wzr`. -/
abbrev xzr (w : RegWidth) : RegOrZr w := .low .XZR w

/-- Immediate `#0` operand for arithmetic instructions. -/
abbrev imm0 : ExtOrImmReg := .imm { imm := .int64 0, shift := .S0 }

/-- Unshifted register operand. -/
abbrev sh {w : RegWidth} (r : XReg) : ShiftRegExpr w :=
  { reg := zr r w, amount := 0, shift := .LSL }

/-- Memory operand `[r]`. -/
abbrev atReg (r : XReg) : AddrExpr :=
  { base := .low (.reg r) .W64, off := .imm { imm := .int64 0, index := none } }

/-- Memory operand `[b, #o]`. -/
abbrev atOff (b : Reg) (o : Nat) : AddrExpr :=
  { base := .low b .W64, off := .imm { imm := .int64 (Int64.ofNat o), index := none } }

/-- Load 64-bit constant `c` into `x_d` via literal pool (`ldr x_d, =c`). -/
abbrev armLdrPoolBv (d : XReg) (c : BitVec 64) : Directive :=
  ins (w := .W64) (.LDR (zr d .W64) (.lit (.pool { expr := .int64 (Int64.ofBitVec c) })))

/-- Copy 64-bit GP or stack register `s` into `x_d` (`add x_d, s, #0` / `mov x_d, s`). -/
abbrev armMovToX (d : XReg) (s : Reg) : Directive :=
  ins (w := .W64) (.ADD_e (.low (.reg d) .W64) (.low s .W64) imm0)

/-- Copy 64-bit GP register `s` into `sp` (`add sp, x_s, #0` / `mov sp, x_s`). -/
abbrev armMovToSp (s : XReg) : Directive :=
  ins (w := .W64) (.ADD_e (.low .SP .W64) (.low (.reg s) .W64) imm0)

/-- `adrp xd, L` directive. -/
abbrev armDirAdrp (d : XReg) (L : Label) : Directive :=
  ins (.ADRP (.low (.reg d) .W64) (.label L))

/-- `add xd, xs, :lo12:L` directive. -/
abbrev armDirAddLo12 (d s : XReg) (L : Label) : Directive :=
  ins (.ADD_e (.low (.reg d) .W64) (.low (.reg s) .W64)
    (.imm { imm := .lo12 (.label L), shift := .S0 }))

/-- Materialize 64-bit symbol address `sym` into `x_d`
(`adrp x_d, sym; add x_d, x_d, :lo12:sym`). -/
def armSymAddr (d : XReg) (sym : Sym) : List Directive :=
  [armDirAdrp d sym, armDirAddLo12 d d sym]

/-! ## 2. 64-bit register accessors and update rules -/

/-- Read 64-bit GP or stack register `r`. -/
def get (s : MachineData) (r : Reg) : BitVec 64 :=
  s.regs.getRegOrSp64 r

/-- Write 64-bit GP register `d` in `s`. -/
abbrev wr (s : MachineData) (d : XReg) (v : BitVec 64) : MachineData :=
  { s with regs := s.regs.setXReg d v }

end

public section

theorem get_reg (s : MachineData) (r : XReg) : get s (.reg r) = (s.regs.getXReg r).toBitVec := rfl

theorem get_sp (s : MachineData) : get s .SP = s.regs.SP.toBitVec := rfl

@[simp, grind =] theorem get_wr_same (s : MachineData) (d : XReg) (v : BitVec 64) :
    get (wr s d v) (.reg d) = v := by
  rw [get_reg]; dsimp only [wr]; rw [Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec]

@[simp, grind =] theorem get_wr_of_ne (s : MachineData) (d : XReg) (v : BitVec 64) (r : Reg)
    (h : r ≠ .reg d) : get (wr s d v) r = get s r := by
  cases r with
  | SP => dsimp only [wr]; rw [get_sp, Reg64s.SP_setXReg, get_sp]
  | reg r =>
    have h' : d ≠ r := fun e => h (e ▸ rfl)
    dsimp only [wr]; rw [get_reg, Reg64s.getXReg_setXReg_of_ne _ _ _ _ h', get_reg]

@[grind =] theorem get_wr (s : MachineData) (d : XReg) (v : BitVec 64) (r : Reg) :
    get (wr s d v) r = if r = .reg d then v else get s r := by
  by_cases h : r = .reg d
  · subst h; rw [ite_eq_left rfl]; exact get_wr_same s d v
  · rw [ite_eq_right h]; exact get_wr_of_ne s d v r h

@[simp, grind =] theorem wr_wr_same (s : MachineData) (d : XReg) (v v' : BitVec 64) :
    wr (wr s d v) d v' = wr s d v' := by
  dsimp only [wr]; rw [Reg64s.setXReg_setXReg_same]

@[simp, grind =] theorem getXReg_with_SP (regs : Reg64s) (v : UInt64) (xr : XReg) :
    ({ regs with SP := v } : Reg64s).getXReg xr = regs.getXReg xr := by
  cases xr <;> rfl

@[simp] theorem dmem_wr (s : MachineData) (d : XReg) (v : BitVec 64) :
    (wr s d v).dmem = s.dmem := rfl

end

@[expose] public section

/-! ## 3. `ArmCond`, clobber masks (`N=0, Z=1, C=2, V=3`), and `armCondReads` -/

/-- The 14 genuine invertible AArch64 NZCV conditions (excluding `AL` and `NV`). -/
inductive ArmCond
  | eq | ne | cs | cc | mi | pl | vs | vc | hi | ls | ge | lt | gt | le
  deriving DecidableEq, Repr, Inhabited, Hashable

end

public meta section

deriving instance Lean.ToExpr for ArmCond

end

@[expose] public section

/-- Lower `ArmCond` to Kraken's architectural `CondCode`. -/
def ArmCond.toKraken : ArmCond → CondCode
  | .eq => .EQ | .ne => .NE | .cs => .CS | .cc => .CC
  | .mi => .MI | .pl => .PL | .vs => .VS | .vc => .VC
  | .hi => .HI | .ls => .LS | .ge => .GE | .lt => .LT
  | .gt => .GT | .le => .LE

/-- Evaluate `ArmCond` against architectural `StatusFlags`. -/
@[reducible] def ArmCond.interp (c : ArmCond) (st : StatusFlags) : Bool :=
  c.toKraken.interp st

/-- Logical negation of an `ArmCond`. -/
def armNegCond : ArmCond → ArmCond
  | .eq => .ne | .ne => .eq | .cs => .cc | .cc => .cs
  | .mi => .pl | .pl => .mi | .vs => .vc | .vc => .vs
  | .hi => .ls | .ls => .hi | .ge => .lt | .lt => .ge
  | .gt => .le | .le => .gt

def maskNone : FlagMask := 0x00#8
def maskN    : FlagMask := 0x01#8
def maskZ    : FlagMask := 0x02#8
def maskC    : FlagMask := 0x04#8
def maskV    : FlagMask := 0x08#8
def maskNZCV : FlagMask := 0x0F#8
def maskAll  : FlagMask := 0xFF#8

/-- Status flags read by each `ArmCond`. -/
def armCondReads : ArmCond → FlagMask
  | .eq | .ne => maskZ
  | .cs | .cc => maskC
  | .mi | .pl => maskN
  | .vs | .vc => maskV
  | .hi | .ls => maskC ||| maskZ
  | .ge | .lt => maskN ||| maskV
  | .gt | .le => maskZ ||| maskN ||| maskV

end

public section

@[grind =] theorem armNegCond_interp (c : ArmCond) (st : StatusFlags) :
    (armNegCond c).interp st = !c.interp st := by
  rcases st with ⟨n, z, c', v⟩
  cases c <;> cases n <;> cases z <;> cases c' <;> cases v <;> rfl

theorem armNegCond_reads (c : ArmCond) :
    armCondReads (armNegCond c) = armCondReads c := by
  cases c <;> rfl

end

@[expose] public section

/-! ## 4. Scratch registers, `armMach`, and flag framing -/

/-- Scratch registers reserved for AArch64 lowering (`x16`, `x17`). -/
@[reducible] def armScratch : List Reg := [.reg .X16, .reg .X17]

end

public section

theorem ne_of_not_mem_armScratch {r : Reg} (hr : r ∉ armScratch) :
    r ≠ .reg .X16 ∧ r ≠ .reg .X17 := by
  simp only [armScratch, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  exact hr

end

@[expose] public section

/-- Single-step relation of a laid-out Kraken AArch64 host program. -/
def hostStep (h : Host) : MachineState → (MachineState → Prop) → Prop :=
  letI := h; step1 Host.exe

/-- Address resolved for label `l` in Kraken AArch64 host `h`. -/
def hostLabel (h : Host) (l : Label) : Int64 :=
  letI := h; Kraken.Labels.label! l

/-- Kraken AArch64 packaged as a `LeanQbe.T.Machine`. -/
@[reducible] def armMach : Machine Reg Empty ArmCond Directive where
  MData := MachineData
  Addr := Int64
  State := MachineState
  Host := Host
  getGpr := get
  getVec _ v := v.elim
  evalCond s c := c.interp s.status
  mem s := s.dmem
  mkState s a := ⟨s, a⟩
  pc st := st.pc
  data st := st.data
  pc_mk _ _ := rfl
  data_mk _ _ := rfl
  mk_eta _ := rfl
  prog h := @Host.prog h
  addrOf h k := @Host.addrOf h k
  labelAddr := hostLabel
  addrBits a := a.toBitVec
  ofBits bv := Int64.ofBitVec bv
  addrBits_ofBits bv := Int64.toBitVec_ofBitVec bv
  ofBits_addrBits _ := Int64.ofBitVec_toBitVec _
  step := hostStep

end

private theorem flag_bit_clear {m clob : FlagMask} {b : Nat}
    (hm : m.getLsbD b = true) (hdisj : FlagMask.disjoint m clob = true) :
    clob.getLsbD b = false := by
  have h0 : (m &&& clob).getLsbD b = false := by
    simp only [FlagMask.disjoint, beq_iff_eq] at hdisj
    rw [hdisj]; simp
  simpa [BitVec.getLsbD_and, hm] using h0

public section

/-- Bit-level sufficient condition for `armMach.UpdFlags armCondReads`. -/
theorem keepsFlags_of_bits {s s' : MachineData} {clob : FlagMask}
    (hn : clob.getLsbD 0 = false → s'.status.n = s.status.n)
    (hz : clob.getLsbD 1 = false → s'.status.z = s.status.z)
    (hc : clob.getLsbD 2 = false → s'.status.c = s.status.c)
    (hv : clob.getLsbD 3 = false → s'.status.v = s.status.v) :
    armMach.UpdFlags armCondReads s s' clob := by
  intro c hdisj
  cases c <;> dsimp only [armCondReads, ArmCond.interp, ArmCond.toKraken,
    CondCode.interp] at hdisj ⊢ <;>
    (try rw [hn (flag_bit_clear (b := 0) (by decide) hdisj)]) <;>
    (try rw [hz (flag_bit_clear (b := 1) (by decide) hdisj)]) <;>
    (try rw [hc (flag_bit_clear (b := 2) (by decide) hdisj)]) <;>
    (try rw [hv (flag_bit_clear (b := 3) (by decide) hdisj)]) <;> rfl

end

@[expose] public section

/-! ## 5. `Program.wp` / `armMach.FallsTo` combinators and `[t_step_simp]` rules -/

/-- Directive `d`, run from `s`, falls through into a state satisfying `Q`. -/
def armDirFallsTo (d : Directive) (s : MachineData) (Q : MachineData → Prop) : Prop :=
  ∀ [Kraken.Labels] (p : Std.Rco Int64) (next : MachineData → Effects)
    (jmp : Int64 → MachineData → Effects) (P : MachineState → Prop),
    (∀ s', Q s' → (next s').All P) → (d.interp s p next jmp).All P

end

public section

theorem armDirFallsTo_wp [Host] {d : Directive} {s : MachineData}
    {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} (h : armDirFallsTo d s Q) :
    _root_.Program.wp [d] Q E s :=
  _root_.Program.wp_singleton fun _ _ => h _ _ _ _ fun _ hq => Or.inl ⟨rfl, hq⟩

theorem armWp_nil [Host] {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} (h : Q s) : _root_.Program.wp [] Q E s :=
  _root_.Program.wp_nil h

theorem armWp_mono [Host] {p : _root_.Program} {Q Q' : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData}
    (h : _root_.Program.wp p Q E s) (hQ : ∀ s', Q s' → Q' s') : _root_.Program.wp p Q' E s :=
  _root_.Program.wp_mono hQ (fun _ _ he => he) h

theorem armWp_cons [Host] {d : Directive} {p : _root_.Program}
    {Qd Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    (hd : _root_.Program.wp [d] Qd E s) (hp : ∀ s', Qd s' → _root_.Program.wp p Q E s') :
    _root_.Program.wp (d :: p) Q E s :=
  _root_.Program.wp_cons (_root_.Program.wp_mono hp (fun _ _ he => he) hd)

theorem arm_wp_step_dir [Host] {E : Int64 → MachineData → Prop}
    {dir : Directive} {rest : _root_.Program} {s : MachineData}
    {P Q : MachineData → Prop}
    (hd : armDirFallsTo dir s P)
    (hk : ∀ s', P s' → _root_.Program.wp rest Q E s') :
    _root_.Program.wp (dir :: rest) Q E s :=
  armWp_cons (armDirFallsTo_wp hd) hk

theorem armWp_append [Host] {p q : _root_.Program}
    {Qp Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    (hp : _root_.Program.wp p Qp E s) (hq : ∀ s', Qp s' → _root_.Program.wp q Q E s') :
    _root_.Program.wp (p ++ q) Q E s :=
  _root_.Program.wp_append (_root_.Program.wp_mono hq (fun _ _ he => he) hp)

theorem armFallsTo_of_wp {h : Host} {k : Nat} {c : List Directive}
    {gClob : List Reg} {fClob : FlagMask} {s : MachineData}
    {Q : MachineData → Prop} {post : MachineState → Prop}
    (hwp : @Program.wp h c (fun s' => Q s' ∧ armMach.Frame armCondReads s s' gClob [] fClob)
      (fun _ _ => False) s) :
    armMach.FallsTo armCondReads h k c gClob [] fClob s Q post := by
  letI := h
  intro hc hk
  refine eventually_trans _ _ _ _ (hwp k hc) ?_
  rintro ⟨s', a⟩ (⟨ha, ⟨hq, hfr⟩⟩ | hf)
  · dsimp only at ha; subst ha; exact hk s' hq hfr
  · exact False.elim hf

run_cmd Lean.Elab.Command.liftCoreM do
  let some ext ← Lean.Meta.getSimpExtension? `t_step_simp
    | Lean.throwError "missing simp extension t_step_simp"
  for nm in [``Directive.interp, ``Instr.interp, ``Operation.interp, ``ConstExpr.interp!,
      ``ConstExpr.evalBranchTarget, ``ExtOrImmReg.interp, ``ShiftRegExpr.interp,
      ``AddrOrLit.interpLoad, ``AddrExpr.interpLoad, ``AddrExpr.interpStore,
      ``AddrExpr.checkSPAlignment, ``AddrExpr.eval, ``Kraken.Effects.All,
      ``MachineData.setRegOrZr, ``MachineData.setRegOrSp] do
    ext.add (.toUnfold nm) .global

attribute [grind =] Reg64s.getXReg_setXReg_same Reg64s.getXReg_setXReg_of_ne
  Reg64s.setXReg_setXReg_same Reg64s.SP_setXReg Reg64s.getRegOrSp_reg64 Reg64s.getRegOrSp_sp64
  Reg64s.setRegOrSp_reg64 Reg64s.setRegOrSp_sp64

@[t_step_simp, grind =]
theorem setRegOrZr_zr (regs : Reg64s) (d : XReg) (w : RegWidth) (v : BitVec w.bits) :
    regs.setRegOrZr (zr d w) v = regs.setXReg d (v.setWidth 64) := by
  cases w <;> rfl

@[t_step_simp, grind =]
theorem getRegOrZr_zr (regs : Reg64s) (r : XReg) (w : RegWidth) :
    regs.getRegOrZr (zr r w) = (regs.getXReg r).toBitVec.setWidth w.bits := by
  cases w
  · rfl
  · dsimp only [zr, Reg64s.getRegOrZr, Reg64s.getRegOrZr64, RegOrZr.base]
    rw [BitVec.take, BitVec.extractLsb'_eq_self, BitVec.setWidth_eq]

@[t_step_simp, grind =]
theorem getRegOrZr_xzr (regs : Reg64s) (w : RegWidth) :
    regs.getRegOrZr (xzr w) = 0#w.bits := by
  cases w <;> rfl

theorem armLdrPoolBv_wp [Host] (d : XReg) (c : BitVec 64) (s : MachineData) :
    _root_.Program.wp [armLdrPoolBv d c]
      (fun s' => s' = wr s d c) (fun _ _ => False) s := by
  refine armDirFallsTo_wp (by
    intro _ p next jmp P hk
    dsimp only [armLdrPoolBv, ins, Directive.interp, Instr.interp, Operation.interp,
      AddrOrLit.interpLoad, Literal.interpLoad, ConstExpr.interp!, MachineData.setRegOrZr,
      Kraken.Effects.All]
    rw [setRegOrZr_zr, BitVec.setWidth_eq, ← Int64.toInt_toBitVec, Int64.toBitVec_ofBitVec,
      BitVec.ofInt_toInt]
    exact hk _ rfl)

theorem armMovToX_wp [Host] (d : XReg) (rs : Reg) (s : MachineData) :
    _root_.Program.wp [armMovToX d rs]
      (fun s' => s' = wr s d (get s rs)) (fun _ _ => False) s := by
  refine armDirFallsTo_wp (by
    intro _ p next jmp P hk
    dsimp only [armMovToX, ins, imm0, Directive.interp, Instr.interp, Operation.interp,
      ExtOrImmReg.interp, ConstExpr.interp!, MachineData.setRegOrSp, Reg64s.setRegOrSp,
      Reg64s.setRegOrSp64, Kraken.Effects.All]
    rw [Int64.toInt_zero, show BitVec.ofInt RegWidth.W64.bits 0 = 0#64 from rfl, BitVec.add_zero]
    cases rs with
    | SP => rw [Reg64s.getRegOrSp_sp64]; exact hk _ rfl
    | reg x => rw [Reg64s.getRegOrSp_reg64]; exact hk _ rfl)

theorem armMovToSp_wp [Host] (xs : XReg) (s : MachineData) :
    _root_.Program.wp [armMovToSp xs]
      (fun s' => s' = { s with regs := { s.regs with SP := UInt64.ofBitVec (get s (.reg xs)) } })
      (fun _ _ => False) s := by
  refine armDirFallsTo_wp (by
    intro _ p next jmp P hk
    dsimp only [armMovToSp, ins, imm0, Directive.interp, Instr.interp, Operation.interp,
      ExtOrImmReg.interp, ConstExpr.interp!, MachineData.setRegOrSp, Kraken.Effects.All]
    rw [Int64.toInt_zero, Reg64s.setRegOrSp_sp64, Reg64s.getRegOrSp_reg64,
      show BitVec.ofInt RegWidth.W64.bits 0 = 0#64 from rfl, BitVec.add_zero]
    exact hk _ rfl)

theorem armSymAddr_noLab (d : XReg) (sym l : Sym) :
    Kraken.Directive.label l ∉ armSymAddr d sym := by
  dsimp only [armSymAddr, armDirAdrp, armDirAddLo12, ins]
  simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, not_false_eq_true]

end

private theorem bv64_page_add_lo12 (x : BitVec 64) :
    (x &&& ~~~0xFFF#64) + (x &&& 0xFFF#64) = x := by
  have hlo : (x &&& 0xFFF#64).toNat = x.toNat % 4096 := by
    rw [BitVec.toNat_and, show (0xFFF#64 : BitVec 64).toNat = 2 ^ 12 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod _ 12]
  have hhi : (x &&& ~~~0xFFF#64).toNat = (x.toNat >>> 12) <<< 12 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [BitVec.toNat_and, Nat.testBit_and, Nat.testBit_shiftLeft,
      show (~~~0xFFF#64 : BitVec 64).toNat = (2 ^ 52 - 1) <<< 12 from rfl,
      Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
    by_cases hi12 : i < 12
    · have hge : decide (12 ≤ i) = false := decide_eq_false (by omega)
      simp [hge]
    · have hge : decide (12 ≤ i) = true := decide_eq_true (by omega)
      by_cases hi64 : i < 64
      · have hlt52 : decide (i - 12 < 52) = true := decide_eq_true (by omega)
        simp [hge, hlt52, Nat.testBit_shiftRight]
        congr 1; omega
      · have hx : x.toNat.testBit i = false :=
          Nat.testBit_lt_two_pow
            (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
        have hlt52 : decide (i - 12 < 52) = false := decide_eq_false (by omega)
        have hsh : (x.toNat >>> 12).testBit (i - 12) = false := by
          rw [Nat.testBit_shiftRight]
          exact Nat.testBit_lt_two_pow
            (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [hx, hge, hlt52, hsh]
  have hdiv : x.toNat / 2 ^ 12 * 2 ^ 12 + x.toNat % 4096 = x.toNat := by omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, hhi, hlo, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    hdiv, Nat.mod_eq_of_lt x.isLt]

public section

theorem armSymAddr_wp [Host] (d : XReg) (sym : Sym) (s : MachineData) :
    _root_.Program.wp (armSymAddr d sym)
      (fun s' => s' = wr s d (Kraken.Labels.label! sym).toBitVec) (fun _ _ => False) s := by
  refine _root_.Program.wp_cons (_root_.Program.wp_singleton (fun k hk => ?_))
  · dsimp only [armSymAddr, armDirAdrp, armDirAddLo12, ins, Directive.interp, Instr.interp,
      Operation.interp, ExtOrImmReg.interp, ConstExpr.interp!, MachineData.setRegOrZr,
      MachineData.setRegOrSp, Reg64s.setRegOrZr, Reg64s.setRegOrZr64, Reg64s.setRegOrSp,
      Reg64s.setRegOrSp64, Reg64s.getRegOrSp, Reg64s.getRegOrSp64, RegOrSp.base, Kraken.Effects.All]
    rw [← Int64.toInt_toBitVec, BitVec.ofInt_toInt]
    refine Or.inl ⟨rfl, _root_.Program.wp_singleton (fun k' hk' => ?_)⟩
    dsimp only [Directive.interp, Instr.interp, Operation.interp, ExtOrImmReg.interp,
      ConstExpr.interp!, MachineData.setRegOrSp, Reg64s.setRegOrSp, Reg64s.setRegOrSp64,
      Reg64s.getRegOrSp, Reg64s.getRegOrSp64, RegOrSp.base, Kraken.Effects.All]
    rw [BitVec.take, BitVec.extractLsb'_eq_self]
    have hval : BitVec.ofInt 64 (Int64.toInt (Kraken.Labels.label! sym)) =
        (Kraken.Labels.label! sym).toBitVec := by
      rw [← Int64.toInt_toBitVec, BitVec.ofInt_toInt]
    have hlo : BitVec.ofInt 64
        (Int64.toInt (Int64.ofNat (((Kraken.Labels.label! sym).toBitVec &&& 0xFFF#64).toNat))) =
        (Kraken.Labels.label! sym).toBitVec &&& 0xFFF#64 := by
      rw [← Int64.toInt_toBitVec, BitVec.ofInt_toInt]
      exact (BitVec.ofNat_toNat (m := 64) _).trans (BitVec.setWidth_eq _)
    have hget : ((s.regs.setXReg d ((Kraken.Labels.label! sym).toBitVec &&& ~~~0xFFF#64)).getXReg
        d).toBitVec = (Kraken.Labels.label! sym).toBitVec &&& ~~~0xFFF#64 := by
      cases d <;> rfl
    have hset : ((s.regs.setXReg d ((Kraken.Labels.label! sym).toBitVec &&& ~~~0xFFF#64)).setXReg d
        (Kraken.Labels.label! sym).toBitVec) =
          s.regs.setXReg d (Kraken.Labels.label! sym).toBitVec := by
      cases d <;> rfl
    rw [hval, hlo, hget, bv64_page_add_lo12, hset]
    exact Or.inl ⟨rfl, rfl⟩

section
open Std.ExtHashMap

/-- `store_sep` at the level of `Effects.All`, with the write-access effect discharged. -/
theorem store_All_of_sep (s : MachineData) (addr : BitVec 64) (w : MemWidth) (v : w.type)
    (ret : MachineData → Effects) (post : MachineState → Prop) (bs : List UInt8)
    (R : DataMem → Prop) (h_mem : s.dmem =⋆ Eq (bs.At addr) ⋆ R) (h_len : bs.length = w.bytes) :
    (MachineData.store s addr v ret).All post ↔
      (ret { s with dmem := Mem.storeInt s.dmem addr w.bytes v.toInt }).All post := by
  have h := store_sep s addr w v ret bs R h_mem h_len
  simp only at h
  rw [h, Kraken.Effects.All_require_write_access]

/-- `load_sep` at the level of `Effects.All`, with the read-access effect discharged. -/
theorem load_All_of_sep (s : MachineData) (addr : BitVec 64) (w : MemWidth)
    (ret : w.type → MachineData → Effects) (post : MachineState → Prop) (bs : List UInt8)
    (R : DataMem → Prop) (h_mem : s.dmem =⋆ Eq (bs.At addr) ⋆ R) (h_len : bs.length = w.bytes) :
    (MachineData.load s addr w ret).All post ↔
      (ret (.ofInt w.bits (Int.ofBytes bs)) s).All post := by
  rw [load_sep s addr w ret bs R h_mem h_len, Kraken.Effects.All_require_read_access]

end

theorem armSymAddr_spec {h : Host} {k : Nat} {d : XReg} {sym : Sym} {s : MachineData}
    {post : MachineState → Prop} :
    armMach.FallsTo armCondReads h k (armSymAddr d sym) [.reg d] [] maskNone s
      (fun s' => get s' (.reg d) = (armMach.labelAddr h sym).toBitVec ∧ s'.dmem = s.dmem)
      post := by
  letI := h
  refine armFallsTo_of_wp (armWp_mono (armSymAddr_wp d sym s) ?_)
  rintro s' rfl
  refine ⟨⟨get_reg _ _ ▸ get_wr_same _ _ _, rfl⟩,
    ⟨fun r hr => get_wr_of_ne s d _ r (fun e => hr (e ▸ List.mem_cons_self)),
      fun v => v.elim, fun _ _ => rfl⟩⟩

end

end LeanQbe.T.Arm64
