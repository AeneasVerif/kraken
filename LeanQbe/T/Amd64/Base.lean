module

public import LeanQbe.T.CodeLayout
public import Kraken.X64.OmniSemantics
public import LeanQbe.T.Amd64.Host
public import LeanQbe.T.CodeWp
public import Kraken.X64.Sep
public import LeanQbe.T.Amd64.Regs
public import LeanQbe.T.Target
public import LeanQbe.T.StepSimp
meta import Lean.Elab.Command

/-!
# Shared Kraken x64 Target Base

Shared directive/register/memory abbreviations, flag clobber masks, condition-code helpers,
`x64Mach : Machine Reg64 RegMm CondCode Directive`, `[t_step_simp]` rules, and self-contained
`Directive.FallsTo` / `Program.wp` combinators for `LeanQbe.T.Amd64.*` (isel and frames).
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64

open Kraken.X64

@[expose] public section

/-! ## 1. Directive, register, and addressing abbreviations -/

/-- Program-independent x64 layout specification. -/
abbrev LayoutSpec := Kraken.LayoutSpec Instr ConstExpr

/-- Kraken x86-64 omnisemantic step interface for `LeanQbe.T.CodeWp`. -/
@[reducible] def x64CodeSem :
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
  step1 := Kraken.X64.step1
  inert_of_size_zero := fun {p} _ _ _ hd hsz s r hr next jmp => by
    letI : Kraken.Labels := Kraken.Executable.labels p.toExecutable
    exact inert_of_size_zero hd hsz s r hr next jmp
  step1_of_zeroSizePrefix := fun {p} _ _ _ _ hpre s post => by
    unfold Kraken.X64.step1 Executable.step
    letI : Kraken.Labels := Kraken.Executable.labels p.toExecutable
    change (Directives.interp (p.toExecutable.directivesAtAddress _) s _ _).All post ↔ _
    rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix hpre]
    rfl
  dirInterp_label _ _ _ _ _ _ := rfl
  hostExe h := @Host.exe h
  hostExe_eq _ := rfl

/-- Weakest precondition of an x86-64 `Program` fragment embedded in an ambient `Host`. -/
abbrev _root_.Program.wp [Host] (p : Kraken.X64.Program) (Q : MachineData → Prop)
    (E : Int64 → MachineData → Prop) (s : MachineData) : Prop :=
  LeanQbe.T.CodeWp x64CodeSem p Q E s

end

public section

theorem _root_.Program.wp_mono [Host] {p : Kraken.X64.Program} {Q₁ Q₂ : MachineData → Prop}
    {E₁ E₂ : Int64 → MachineData → Prop} (hQ : ∀ s, Q₁ s → Q₂ s) (hE : ∀ a s, E₁ a s → E₂ a s)
    {s : MachineData} (h : _root_.Program.wp p Q₁ E₁ s) : _root_.Program.wp p Q₂ E₂ s :=
  LeanQbe.T.CodeWp.mono hQ hE h

theorem _root_.Program.wp_cons [Host] {d : Directive} {p : Kraken.X64.Program}
    {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    (h : _root_.Program.wp [d] (fun s' => _root_.Program.wp p Q E s') E s) :
    _root_.Program.wp (d :: p) Q E s :=
  LeanQbe.T.CodeWp.cons h

theorem _root_.Program.wp_append [Host] {p q : Kraken.X64.Program} {Q : MachineData → Prop}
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
  LeanQbe.T.CodeWp.singleton (sem := x64CodeSem) h

theorem _root_.Program.wp_label [Host] {l : Label} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} (h : Q s) :
    _root_.Program.wp [.label l] Q E s :=
  LeanQbe.T.CodeWp.label (sem := x64CodeSem) h

theorem _root_.Program.step1_of_wp_at [Host] {p : Kraken.X64.Program}
    {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {post : @_root_.Post MachineState} {k : Nat} (hk : p.IsInfixAt Host.prog k)
    (hwp : _root_.Program.wp p Q E s)
    (hQ : ∀ s', Q s' → post ⟨s', Host.addrOf (k + p.length)⟩)
    (hE : ∀ a s', E a s' → post ⟨s', a⟩) :
    Eventually (step1 Host.exe) post ⟨s, Host.addrOf k⟩ :=
  LeanQbe.T.CodeWp.step1_of_wp_at hk hwp hQ hE

theorem _root_.Host.eventually_of_interp [Host] {k : Nat} {d : Directive} {p : Kraken.X64.Program}
    (hdp : (d :: p).IsInfixAt Host.prog k) {post : @_root_.Post MachineState} {s : MachineData}
    (h : (d.interp s ⟨Host.addrOf k, Host.addrOf (k + 1)⟩
      (fun s' => .done ⟨s', Host.addrOf (k + 1)⟩) (fun a s' => .done ⟨s', a⟩)).All post) :
    Eventually (step1 Host.exe) post ⟨s, Host.addrOf k⟩ :=
  LeanQbe.T.CodeHost.eventually_of_interp (sem := x64CodeSem) hdp h

theorem _root_.Host.eventually_of_interp_cps [Host] {i : Nat} {d : Directive}
    {post : @_root_.Post MachineState} {s : MachineData} (hi : Host.prog[i]? = some d)
    (h : (d.interp s ⟨Host.addrOf i, Host.addrOf (i + 1)⟩
      (fun s' => .done ⟨s', Host.addrOf (i + 1)⟩) (fun a s' => .done ⟨s', a⟩)).All
        (fun st => Eventually (step1 Host.exe) post st)) :
    Eventually (step1 Host.exe) post ⟨s, Host.addrOf i⟩ :=
  LeanQbe.T.CodeHost.eventually_of_interp_cps (sem := x64CodeSem) hi h

theorem _root_.Host.step1_iff_interp [Host] {k : Nat} {d : Directive}
    (hd : Host.prog[k]? = some d) (hz : 0 < Host.layout.size k)
    {post : @_root_.Post MachineState} {s : MachineData} :
    step1 Host.exe ⟨s, Host.addrOf k⟩ post ↔
      (d.interp s ⟨Host.addrOf k, Host.addrOf (k + 1)⟩
        (fun s' => .done ⟨s', Host.addrOf (k + 1)⟩) (fun a s' => .done ⟨s', a⟩)).All post :=
  LeanQbe.T.CodeHost.step1_iff_interp (sem := x64CodeSem) hd hz

theorem _root_.Host.eventually_label [Host] {i : Nat} {l : Label}
    {post : @_root_.Post MachineState} {s : MachineData} (hi : Host.prog[i]? = some (.label l))
    (h : Eventually (step1 Host.exe) post ⟨s, Host.addrOf (i + 1)⟩) :
    Eventually (step1 Host.exe) post ⟨s, Host.addrOf i⟩ :=
  LeanQbe.T.CodeHost.eventually_label (sem := x64CodeSem) hi h

end

@[expose] public section

/-- 64-bit x64 directive wrapper. -/
abbrev ins (op : Operation .W64) : Directive := .instr (.regular .W64 .W64 op)

/-- 32-bit x64 directive wrapper (64-bit address size). -/
abbrev ins32 (op : Operation .W32) : Directive := .instr (.regular .W64 .W32 op)

/-- 16-bit x64 directive wrapper (64-bit address size). -/
abbrev ins16 (op : Operation .W16) : Directive := .instr (.regular .W64 .W16 op)

/-- 8-bit x64 directive wrapper (64-bit address size). -/
abbrev ins8 (op : Operation .W8) : Directive := .instr (.regular .W64 .W8 op)

/-- 64-bit view of general-purpose register `r`. -/
abbrev q (r : Reg64) : Reg .W64 := .low r .W64

/-- 32-bit view of general-purpose register `r`. -/
abbrev d (r : Reg64) : Reg .W32 := .low r .W32

/-- 16-bit view of general-purpose register `r`. -/
abbrev h16 (r : Reg64) : Reg .W16 := .low r .W16

/-- Low 8-bit view of general-purpose register `r`. -/
abbrev b8 (r : Reg64) : Reg .W8 := .low r .W8

/-- Memory operand `[r]`. -/
abbrev atReg (r : Reg64) : AddrExpr := { base := some (.reg r), idx := none }

/-- Memory operand `[r + off]`. -/
abbrev atDisp (r : Reg64) (off : Int64) : AddrExpr :=
  { base := some (.reg r), idx := none, disp := .int64 off }

/-- Map `AddrScale` to Kraken SIB index `Width` (`1/2/4/8` bytes). -/
def scaleWidth : AddrScale → Width
  | .s1 => .W8
  | .s2 => .W16
  | .s4 => .W32
  | .s8 => .W64

/-- SIB scaled-index memory operand `[rb + ri * scale + off]`. -/
abbrev atSIB (rb ri : Reg64) (sc : AddrScale) (off : Int64) : AddrExpr :=
  { base := some (.reg rb), idx := some ⟨ri, scaleWidth sc⟩, disp := .int64 off }

/-- True iff `a` is encodable in x64 SIB/disp hardware (`%rsp` cannot be a SIB index). -/
def x64AddrValid : AddrArg Reg64 → Bool
  | .baseIdxDisp _ .rsp _ _ => false
  | _ => true

/-!
## 2. Status-flag masks, `x64CondReads`, and `x64NegCond` (`CF=0, PF=1, AF=2, ZF=3, SF=4, OF=5`)
-/

def maskNone   : FlagMask := 0x00#8
def maskCF     : FlagMask := 0x01#8
def maskPF     : FlagMask := 0x02#8
def maskAF     : FlagMask := 0x04#8
def maskZF     : FlagMask := 0x08#8
def maskSF     : FlagMask := 0x10#8
def maskOF     : FlagMask := 0x20#8
def maskAll    : FlagMask := 0xFF#8
def maskDecInc : FlagMask := maskPF ||| maskAF ||| maskZF ||| maskSF ||| maskOF

/-- Status flags read by each x64 `CondCode`. -/
def x64CondReads : CondCode → FlagMask
  | .o  | .no => maskOF
  | .c  | .nc => maskCF
  | .z  | .nz => maskZF
  | .be | .a  => maskCF ||| maskZF
  | .s  | .ns => maskSF
  | .p  | .np => maskPF
  | .l  | .ge => maskSF ||| maskOF
  | .le | .g  => maskZF ||| maskSF ||| maskOF

/-- Logical negation of an x64 `CondCode`. -/
def x64NegCond : CondCode → CondCode
  | .o => .no | .no => .o
  | .c => .nc | .nc => .c
  | .z => .nz | .nz => .z
  | .be => .a | .a => .be
  | .s => .ns | .ns => .s
  | .p => .np | .np => .p
  | .l => .ge | .ge => .l
  | .le => .g | .g => .le

end

public section

@[grind =] theorem x64NegCond_interp (cc : CondCode) (st : StatusFlags) :
    (x64NegCond cc).interp st = !cc.interp st := by
  rcases st with ⟨cf, pf, af, zf, sf, of⟩
  cases cc <;> cases cf <;> cases pf <;> cases zf <;> cases sf <;> cases of <;> rfl

theorem x64NegCond_reads (cc : CondCode) :
    x64CondReads (x64NegCond cc) = x64CondReads cc := by
  cases cc <;> rfl

end

@[expose] public section

/-! ## 3. Scratch registers, `x64Mach`, and flag framing -/

/-- Caller-saved scratch GPRs reserved for lowering (`%r10`, `%r11`). -/
@[reducible] def x64Scratch : List Reg64 := [.r10, .r11]
/-- Scratch vector registers reserved for lowering (`%xmm14`/`%ymm14`/`%zmm14`, `15`). -/
@[reducible] def x64VecScratch : List RegMm := [.mm14, .mm15]

end

public section

theorem ne_of_not_mem_x64Scratch {r : Reg64} (hr : r ∉ x64Scratch) :
    r ≠ .r10 ∧ r ≠ .r11 := by
  simp only [x64Scratch, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  exact hr

end

@[expose] public section

/-- Single-step relation of a laid-out Kraken x64 host program. -/
def hostStep (h : Host) : MachineState → (MachineState → Prop) → Prop :=
  letI := h; step1 Host.exe

/-- Address resolved for label `l` in Kraken x64 host `h`. -/
def hostLabel (h : Host) (l : Label) : Int64 :=
  letI := h; Kraken.Labels.label! l

/-- Kraken x64 packaged as a `LeanQbe.T.Machine`. -/
@[reducible] def x64Mach : Machine Reg64 RegMm CondCode Directive where
  MData := MachineData
  Addr := Int64
  State := MachineState
  Host := Host
  getGpr s r := s.regs.get64 r
  getVec s vr := s.zmms.get512 vr
  evalCond s cc := cc.interp s.status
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

/-- Bit-level sufficient condition for `x64Mach.UpdFlags x64CondReads`. -/
theorem keepsFlags_of_bits {s s' : MachineData} {clob : FlagMask}
    (hcf : clob.getLsbD 0 = false → s'.status.cf = s.status.cf)
    (hpf : clob.getLsbD 1 = false → s'.status.pf = s.status.pf)
    (hzf : clob.getLsbD 3 = false → s'.status.zf = s.status.zf)
    (hsf : clob.getLsbD 4 = false → s'.status.sf = s.status.sf)
    (hof : clob.getLsbD 5 = false → s'.status.of = s.status.of) :
    x64Mach.UpdFlags x64CondReads s s' clob := by
  intro cc hdisj
  cases cc <;> dsimp only [x64CondReads, CondCode.interp] at hdisj ⊢ <;>
    (try rw [hcf (flag_bit_clear (b := 0) (by decide) hdisj)]) <;>
    (try rw [hpf (flag_bit_clear (b := 1) (by decide) hdisj)]) <;>
    (try rw [hzf (flag_bit_clear (b := 3) (by decide) hdisj)]) <;>
    (try rw [hsf (flag_bit_clear (b := 4) (by decide) hdisj)]) <;>
    (try rw [hof (flag_bit_clear (b := 5) (by decide) hdisj)])

end

@[expose] public section

/-! ## 4. Self-contained `Directive.FallsTo` and `Program.wp` helpers -/

/-- Directive `d`, run from `s`, falls through into a state satisfying `Q`. -/
def Directive.FallsTo (d : Directive) (s : MachineData) (Q : MachineData → Prop) : Prop :=
  ∀ [Kraken.Labels] (p : Std.Rco Int64) (next : MachineData → Effects)
    (jmp : Int64 → MachineData → Effects) (P : MachineState → Prop),
    (∀ s', Q s' → (next s').All P) → (d.interp s p next jmp).All P

end

public section

theorem Directive.FallsTo.wp [Host] {d : Directive} {s : MachineData} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} (h : Directive.FallsTo d s Q) :
    _root_.Program.wp [d] Q E s :=
  _root_.Program.wp_singleton fun _ _ => h _ _ _ _ fun _ hq => Or.inl ⟨rfl, hq⟩

namespace Program

variable [Host] {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}

theorem wp.cons {d : Directive} {p : Kraken.X64.Program} {Qd : MachineData → Prop}
    (hd : _root_.Program.wp [d] Qd E s) (hp : ∀ s', Qd s' → _root_.Program.wp p Q E s') :
    _root_.Program.wp (d :: p) Q E s :=
  _root_.Program.wp_cons (_root_.Program.wp_mono hp (fun _ _ h => h) hd)

theorem wp.append {p q : Kraken.X64.Program} {Qp : MachineData → Prop}
    (hp : _root_.Program.wp p Qp E s) (hq : ∀ s', Qp s' → _root_.Program.wp q Q E s') :
    _root_.Program.wp (p ++ q) Q E s :=
  _root_.Program.wp_append (_root_.Program.wp_mono hq (fun _ _ h => h) hp)

theorem wp.mono {p : Kraken.X64.Program} {Q' : MachineData → Prop} (h : _root_.Program.wp p Q E s)
    (hQ : ∀ s', Q s' → Q' s') : _root_.Program.wp p Q' E s :=
  _root_.Program.wp_mono hQ (fun _ _ h => h) h

theorem wp.eventually {p : Kraken.X64.Program} {k : Nat} {post : MachineState → Prop}
    (h : _root_.Program.wp p Q E s) (hk : p.IsInfixAt Host.prog k)
    (hQ : ∀ s', Q s' → Eventually (step1 Host.exe) post ⟨s', Host.addrOf (k + p.length)⟩)
    (hE : ∀ a s', E a s' → Eventually (step1 Host.exe) post ⟨s', a⟩) :
    Eventually (step1 Host.exe) post ⟨s, Host.addrOf k⟩ := by
  refine eventually_trans _ _ _ _ (h k hk) ?_
  rintro ⟨s', a⟩ (⟨ha, hq⟩ | he)
  · dsimp only at ha hq; subst ha; exact hQ s' hq
  · exact hE a s' he

end Program

/-! ## 5. `[t_step_simp]` and `grind` rules -/

run_cmd Lean.Elab.Command.liftCoreM do
  let some ext ← Lean.Meta.getSimpExtension? `t_step_simp
    | Lean.throwError "missing simp extension t_step_simp"
  for nm in [``Directive.interp, ``Instr.interp, ``Operation.interp, ``Operand.interp,
      ``RegOrMem.interp, ``RelRegOrMem.interp, ``ConstExpr.interp!, ``ShiftCountExpr.interp,
      ``ShiftCountExpr.interpMasked, ``Kraken.Effects.All, ``MachineData.set,
      ``MachineData.setReg] do
    ext.add (.toUnfold nm) .global

attribute [t_step_simp] Reg64s.get_low32 Reg64s.set_low32

attribute [grind =] Reg64s.get64_set64 Reg64s.get64_set64_same Reg64s.get64_set64_of_ne
  Reg64s.get_low64 Reg64s.set_low64 Reg64s.get_low32 Reg64s.set_low32
  Reg64s.set64_set64_same Reg64s.set64_set64_comm Reg64s.set64_get64_self

@[grind hom]
theorem take_eq_setWidth {m n : Nat} (v : BitVec m) : BitVec.take v n = v.setWidth n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.take, hi]

theorem getLsbD_take {w : Nat} (x : BitVec w) (n i : Nat) :
    (x.take n).getLsbD i = (decide (i < n) && x.getLsbD i) := by
  rw [take_eq_setWidth, BitVec.getLsbD_setWidth]

theorem getLsbD_drop {w : Nat} (x : BitVec w) (n i : Nat) :
    (x.drop n).getLsbD i = (decide (i < w - n) && x.getLsbD (n + i)) := by
  simp [BitVec.drop, BitVec.getLsbD_extractLsb']

theorem getLsbD_replaceLow {w n : Nat} (old : BitVec w) (v : BitVec n) (i : Nat) :
    (old.replaceLow v).getLsbD i =
      (decide (i < w) && if i < n then v.getLsbD i else old.getLsbD i) := by
  simp only [BitVec.replaceLow, BitVec.getLsbD_setWidth]
  rw [show (old.drop n).append v = (old.drop n) ++ v from rfl, BitVec.getLsbD_append, getLsbD_drop]
  by_cases hw : i < w
  · by_cases hn : i < n
    · simp [hw, hn]
    · have hsub : i - n < w - n := by omega
      have hadd : n + (i - n) = i := by omega
      simp [hw, hn, hsub, hadd]
  · simp [hw]

@[grind =]
theorem setWidth_replaceLow {w n : Nat} (hn : n ≤ w) (old : BitVec w) (new : BitVec n) :
    (old.replaceLow new).setWidth n = new := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hw : i < w := Nat.lt_of_lt_of_le hi hn
  rw [BitVec.getLsbD_setWidth, getLsbD_replaceLow]
  simp [hi, hw]

@[grind =]
theorem Reg64s.get64_set_low32 (regs : Reg64s) (r r' : Reg64) (v : BitVec 32) :
    (regs.set (d r) v).get64 r' = if r = r' then v.setWidth 64 else regs.get64 r' := by
  rw [Reg64s.set_low32, BitVec.zeroExtend_eq_setWidth, Reg64s.get64_set64]

@[simp, grind =] theorem MachineData.dmem_setReg (s : MachineData) {w : Width}
    (r : Reg w) (v : w.type) : (s.setReg r v).dmem = s.dmem := rfl
@[simp, grind =] theorem MachineData.status_setReg (s : MachineData) {w : Width}
    (r : Reg w) (v : w.type) : (s.setReg r v).status = s.status := rfl
@[simp, grind =] theorem MachineData.zmms_setReg (s : MachineData) {w : Width}
    (r : Reg w) (v : w.type) : (s.setReg r v).zmms = s.zmms := rfl
@[simp, grind =] theorem MachineData.regs_setReg (s : MachineData) {w : Width}
    (r : Reg w) (v : w.type) : (s.setReg r v).regs = s.regs.set r v := rfl
@[simp, grind =] theorem MachineData.dmem_setAvxReg (s : MachineData) {w : AvxWidth}
    (r : AvxReg w) (v : w.type) : (s.setAvxReg r v).dmem = s.dmem := rfl
@[simp, grind =] theorem MachineData.status_setAvxReg (s : MachineData) {w : AvxWidth}
    (r : AvxReg w) (v : w.type) : (s.setAvxReg r v).status = s.status := rfl
@[simp, grind =] theorem MachineData.regs_setAvxReg (s : MachineData) {w : AvxWidth}
    (r : AvxReg w) (v : w.type) : (s.setAvxReg r v).regs = s.regs := rfl
@[simp, grind =] theorem MachineData.zmms_setAvxReg (s : MachineData) {w : AvxWidth}
    (r : AvxReg w) (v : w.type) : (s.setAvxReg r v).zmms = s.zmms.set r v := rfl
@[simp, grind =] theorem MachineData.dmem_setAvxLegacyReg (s : MachineData) {w : AvxWidth}
    (r : AvxReg w) (v : w.type) : (s.setAvxLegacyReg r v).dmem = s.dmem := rfl
@[simp, grind =] theorem MachineData.status_setAvxLegacyReg (s : MachineData) {w : AvxWidth}
    (r : AvxReg w) (v : w.type) : (s.setAvxLegacyReg r v).status = s.status := rfl
@[simp, grind =] theorem MachineData.regs_setAvxLegacyReg (s : MachineData) {w : AvxWidth}
    (r : AvxReg w) (v : w.type) : (s.setAvxLegacyReg r v).regs = s.regs := rfl
@[simp, grind =] theorem MachineData.zmms_setAvxLegacyReg (s : MachineData) {w : AvxWidth}
    (r : AvxReg w) (v : w.type) : (s.setAvxLegacyReg r v).zmms = s.zmms.setLegacy r v := rfl

@[t_step_simp, grind =]
theorem get_q (regs : Reg64s) (r : Reg64) : regs.get (q r) = regs.get64 r :=
  Reg64s.get_low64 ..

@[t_step_simp, grind =]
theorem set_q (regs : Reg64s) (r : Reg64) (v : BitVec 64) : regs.set (q r) v = regs.set64 r v :=
  rfl

@[t_step_simp, grind =]
theorem get_b8 (regs : Reg64s) (r : Reg64) : regs.get (b8 r) = (regs.get64 r).setWidth 8 := by
  simp [Reg64s.get, take_eq_setWidth, BitVec.drop, Reg.base, Reg.offset]

@[t_step_simp, grind =]
theorem get_h16 (regs : Reg64s) (r : Reg64) : regs.get (h16 r) = (regs.get64 r).setWidth 16 := by
  simp [Reg64s.get, take_eq_setWidth, BitVec.drop, Reg.base, Reg.offset]

@[t_step_simp]
theorem atReg_interp [Kraken.Labels] (regs : Reg64s) (r : Reg64) (p : Std.Rco Int64) :
    (@AddrExpr.interp _ ⟨.W64⟩ (atReg r) regs p).zeroExtend 64 = regs.get64 r := by
  simp [AddrExpr.interp, ConstExpr.interp!, BitVec.toAddressSize, BitVec.signed,
    BitVec.ofInt_toInt, take_eq_setWidth]

theorem atSIB_interp [Kraken.Labels] (regs : Reg64s) (rb ri : Reg64) (sc : AddrScale)
    (off : Int64) (p : Std.Rco Int64) :
    (@AddrExpr.interp _ ⟨.W64⟩ (atSIB rb ri sc off) regs p).zeroExtend 64 =
      regs.get64 rb + (regs.get64 ri <<< sc.shift) + off.toBitVec := by
  simp only [AddrExpr.interp, BitVec.toAddressSize, take_eq_setWidth, ConstExpr.interp!,
    BitVec.signed, BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq, Width.bits,
    BitVec.ofInt_add, BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_natCast,
    ← Int64.toInt_toBitVec]
  cases sc <;> (delta scaleWidth AddrScale.shift Width.bytes; dsimp only; bv_omega)

section
open Std.ExtHashMap

/-- `store_sep` at the level of `Effects.All`, with the write-access effect discharged. -/
theorem store_All_of_sep (s : MachineData) (addr : BitVec 64) (w : Width) (v : w.type)
    (ret : MachineData → Effects) (post : MachineState → Prop) (bs : List UInt8)
    (R : DataMem → Prop) (h_mem : s.dmem =⋆ Eq (bs.At addr) ⋆ R) (h_len : bs.length = w.bytes) :
    (MachineData.store s addr v ret).All post ↔
      (ret { s with dmem := Mem.storeInt s.dmem addr w.bytes v.toInt }).All post := by
  have h := store_sep s addr w v ret bs R h_mem h_len
  simp only at h
  rw [h, Kraken.Effects.All_require_write_access]

/-- `load_sep` at the level of `Effects.All`, with the read-access effect discharged. -/
theorem load_All_of_sep (s : MachineData) (addr : BitVec 64) (w : Width)
    (ret : w.type → MachineData → Effects) (post : MachineState → Prop) (bs : List UInt8)
    (R : DataMem → Prop) (h_mem : s.dmem =⋆ Eq (bs.At addr) ⋆ R) (h_len : bs.length = w.bytes) :
    (MachineData.load s addr w ret).All post ↔
      (ret (.ofInt w.bits (Int.ofBytes bs)) s).All post := by
  rw [load_sep s addr w ret bs R h_mem h_len, Kraken.Effects.All_require_read_access]

end

end

end LeanQbe.T.Amd64
