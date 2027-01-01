module

public import Kraken.X64.OmniSemantics
public import LeanQbe.T.Amd64.Base
public import LeanQbe.T.Amd64.Isel
public import LeanQbe.T.SemExt.TrapLayout

/-!
# SysV x86-64 Semantic Extensions (`ExtOmniSemantics`, `x64TrapAt`, `x64NoCtl`, & `S-B` DOIT)

Provides the x86-64 machine-level foundations for `sem-ext` S1 (MMIO/DMA) and S2 (DOIT
Constant-Time) with **zero edits to `Kraken/*`**:

* `X64IoModel`, `X64IoEvent`, `X64Leak`, `X64Ghost`, `Effects.allExt`, and `step1Ext`:
  additive `ExtOmniSemantics` handling `nonmem_load` / `nonmem_store` (including DMA `DataMem`
  updates) and recording hardware instruction counts (`steps`) and address/PC observations
  (`leaks`).
* `Effects.allExt_of_all` & `eventually_step1Ext_of_step1`: lifts any standard RAM/ALU `step1`
  derivation (`x64Target.FnSpec`) into `step1Ext`, preserving device state and I/O trace.
* `x64MmioRead32Instr` / `x64MmioWrite32Instr`: verified 32-bit MMIO machine stubs (`movl (%rdi),
  %eax` and `movl %esi, (%rdi)`) proved over `Effects.allExt` on unmapped MMIO addresses.
* `x64TrapAt`: same-address sentinel `Host.trapAt` preserving all `addrOf` offsets and label
  resolutions (`x64TrapAt_addrOf`, `x64TrapAt_labels`, `x64TrapAt_step_eq`, `x64TrapAt_traps`).
* `x64InstrNoCtl` / `x64InstrIsDoit` (`S-B` backend CT audit): decidable straight-line and DOIT
  instruction predicates rejecting `.div`/`.idiv`, with verified proofs that `.select` lowering
  (`selectFlagSeqIns`, `opSelectIns`) is 100% branch-free and DOIT-safe.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Amd64

open LeanQbe.T.SemExt Kraken.X64

/-! ## 1. Additive `ExtOmniSemantics` (`Effects.allExt` & `step1Ext`) -/

/-- Observable x86-64 MMIO event on unmapped device addresses. -/
inductive X64IoEvent where
  | rd (addr : BitVec 64) (bits : Nat) (val : BitVec 64)
  | wr (addr : BitVec 64) (bits : Nat) (val : BitVec 64)
  deriving DecidableEq, Repr

/-- Microarchitectural address/PC observation emitted by Kraken's `require_*_access` effects. -/
inductive X64Leak where
  | read (span : Std.Rco Kraken.AddressBound)
  | write (span : Std.Rco Kraken.AddressBound)
  | exec (pc : Std.Rco Int64)

/-- External MMIO & DMA device transition model over x86-64 `DataMem`. -/
structure X64IoModel where
  Dev : Type
  load : Dev → DataMem → BitVec 64 → (bits : Nat) → (BitVec bits → Dev → DataMem → Prop) → Prop
  store : Dev → DataMem → BitVec 64 → {bits : Nat} → BitVec bits → (Dev → DataMem → Prop) → Prop
  load_mono : ∀ dev dmem addr bits (k₁ k₂ : BitVec bits → Dev → DataMem → Prop),
    (∀ v dev' dmem', k₁ v dev' dmem' → k₂ v dev' dmem') →
    load dev dmem addr bits k₁ → load dev dmem addr bits k₂
  store_mono : ∀ dev dmem addr {bits : Nat} (v : BitVec bits) (k₁ k₂ : Dev → DataMem → Prop),
    (∀ dev' dmem', k₁ dev' dmem' → k₂ dev' dmem') →
    store dev dmem addr v k₁ → store dev dmem addr v k₂

/-- Ghost machine state tracking peripheral state, MMIO trace, instruction count, and leaks. -/
structure X64Ghost (io : X64IoModel) where
  dev : io.Dev
  trace : List X64IoEvent := []
  steps : Nat := 0
  leaks : List X64Leak := []

/-- Extended omnisemantics handler over `Kraken.Effects` (`0` edits to `Kraken/*`). -/
def Effects.allExt (io : X64IoModel) (post : MachineState → X64Ghost io → Prop) :
    X64Ghost io → Effects → Prop
  | g, .done a => post a g
  | _, .unimplemented _ => False
  | _, .gp_unaligned .. => False
  | _, .divide_error => False
  | _, .unaligned_sp .. => False
  | g, .nonmem_load dmem addr bytes ret =>
    io.load g.dev dmem addr (8 * bytes) fun v dev' dmem' =>
      Effects.allExt io post
        { g with dev := dev', trace := g.trace ++ [.rd addr (8 * bytes) (v.setWidth 64)] }
        (ret (Int.toBytes bytes v.toInt) dmem')
  | g, .nonmem_store dmem addr bs ret =>
    let v : BitVec (8 * bs.length) := .ofInt (8 * bs.length) (Int.ofBytes bs)
    io.store g.dev dmem addr v fun dev' dmem' =>
      Effects.allExt io post
        { g with dev := dev', trace := g.trace ++ [.wr addr (8 * bs.length) (v.setWidth 64)] }
        (ret dmem')
  | _, .nonmem_rmw .. => False
  | g, @Kraken.Effects.undefined _ _ α _ cont => ∀ v : α, Effects.allExt io post g (cont v)
  | g, .require_read_access span cont =>
    Effects.allExt io post { g with leaks := g.leaks ++ [.read span] } (cont ())
  | g, .require_write_access span cont =>
    Effects.allExt io post { g with leaks := g.leaks ++ [.write span] } (cont ())
  | g, .require_exec_access p cont =>
    Effects.allExt io post
      { g with steps := g.steps + 1, leaks := g.leaks ++ [.exec p] }
      (cont ())

/-- Extended single-step relation over `(MachineState × X64Ghost io)`. -/
def step1Ext (io : X64IoModel) (e : Executable)
    (sg : MachineState × X64Ghost io) (post : MachineState × X64Ghost io → Prop) : Prop :=
  Effects.allExt io (fun st' g' => post (st', g')) sg.2 (Executable.step e sg.1 .done)

theorem Effects.allExt_mono (io : X64IoModel) {P Q : MachineState → X64Ghost io → Prop}
    (hPQ : ∀ st g, P st g → Q st g) :
    ∀ (e : Effects) (g : X64Ghost io), Effects.allExt io P g e → Effects.allExt io Q g e
  | .done a, g, h => hPQ a g h
  | .unimplemented _, _, h => False.elim h
  | .gp_unaligned .., _, h => False.elim h
  | .divide_error, _, h => False.elim h
  | .unaligned_sp .., _, h => False.elim h
  | .nonmem_load dmem addr bytes ret, g, h =>
    io.load_mono g.dev dmem addr (8 * bytes) _ _
      (fun v _ dmem' hr => Effects.allExt_mono io hPQ (ret (Int.toBytes bytes v.toInt) dmem') _ hr)
      h
  | .nonmem_store dmem addr bs ret, g, h =>
    io.store_mono g.dev dmem addr (.ofInt (8 * bs.length) (Int.ofBytes bs)) _ _
      (fun _ dmem' hr => Effects.allExt_mono io hPQ (ret dmem') _ hr) h
  | .nonmem_rmw .., _, h => False.elim h
  | @Kraken.Effects.undefined _ _ _ _ cont, g, h =>
    fun v => Effects.allExt_mono io hPQ (cont v) g (h v)
  | .require_read_access _ cont, _, h =>
    Effects.allExt_mono io hPQ (cont ()) _ h
  | .require_write_access _ cont, _, h =>
    Effects.allExt_mono io hPQ (cont ()) _ h
  | .require_exec_access _ cont, _, h =>
    Effects.allExt_mono io hPQ (cont ()) _ h

/-- Any standard RAM/ALU `Effects.All` derivation lifts to `Effects.allExt`, preserving `dev` and
`trace` while advancing `steps` monotonically. -/
theorem Effects.allExt_of_all (io : X64IoModel) {P : MachineState → Prop} :
    ∀ (e : Effects) (g : X64Ghost io), e.All P →
      Effects.allExt io
        (fun st g' => P st ∧ g'.dev = g.dev ∧ g'.trace = g.trace ∧ g.steps ≤ g'.steps) g e
  | .done _, _, h => ⟨h, rfl, rfl, Nat.le_refl _⟩
  | .unimplemented _, _, h => False.elim h
  | .gp_unaligned .., _, h => False.elim h
  | .divide_error, _, h => False.elim h
  | .unaligned_sp .., _, h => False.elim h
  | .nonmem_load .., _, h => False.elim h
  | .nonmem_store .., _, h => False.elim h
  | .nonmem_rmw .., _, h => False.elim h
  | @Kraken.Effects.undefined _ _ _ _ cont, g, h =>
    fun v => Effects.allExt_of_all io (cont v) g (h v)
  | .require_read_access _ cont, _, h =>
    Effects.allExt_mono io (fun _ _ ⟨hp, hd, ht, hs⟩ => ⟨hp, hd, ht, hs⟩)
      (cont ()) _ (Effects.allExt_of_all io (cont ()) _ h)
  | .require_write_access _ cont, _, h =>
    Effects.allExt_mono io (fun _ _ ⟨hp, hd, ht, hs⟩ => ⟨hp, hd, ht, hs⟩)
      (cont ()) _ (Effects.allExt_of_all io (cont ()) _ h)
  | .require_exec_access _ cont, _, h =>
    Effects.allExt_mono io
      (fun _ _ ⟨hp, hd, ht, hs⟩ => ⟨hp, hd, ht, Nat.le_of_succ_le hs⟩)
      (cont ()) _ (Effects.allExt_of_all io (cont ()) _ h)

theorem step1Ext_of_step1 (io : X64IoModel) (e : Executable)
    {st : MachineState} {post : MachineState → Prop} (g : X64Ghost io)
    (h : step1 e st post) :
    step1Ext io e (st, g)
      (fun sg => post sg.1 ∧ sg.2.dev = g.dev ∧ sg.2.trace = g.trace ∧ g.steps ≤ sg.2.steps) :=
  Effects.allExt_of_all io (Executable.step e st .done) g h

/-- Lift any multi-step `Eventually (step1 e)` computation (including any `x64Target.FnSpec`!)
into `Eventually (step1Ext io e)` with unchanged device state and MMIO trace. -/
theorem eventually_step1Ext_of_step1 (io : X64IoModel) (e : Executable)
    {post : MachineState → Prop} {st : MachineState}
    (hev : Eventually (step1 e) post st) (g : X64Ghost io) :
    Eventually (step1Ext io e)
      (fun sg => post sg.1 ∧ sg.2.dev = g.dev ∧ sg.2.trace = g.trace ∧ g.steps ≤ sg.2.steps)
      (st, g) := by
  induction hev generalizing g with
  | done s hp => exact Eventually.done _ ⟨hp, rfl, rfl, Nat.le_refl _⟩
  | step s _ hstep _ ih =>
    refine Eventually.step _ _ (step1Ext_of_step1 io e g hstep) ?_
    rintro ⟨st', g'⟩ ⟨hb, hdev, htr, hle⟩
    refine eventually_weaken _ _ _ _ ?_ (ih st' hb g')
    rintro ⟨st'', g''⟩ ⟨hp, hdev', htr', hle'⟩
    exact ⟨hp, hdev'.trans hdev, htr'.trans htr, Nat.le_trans hle hle'⟩

/-! ## 2. Verified x86-64 `MmioLib` Instructions (`movl (%rdi), %eax` & `movl %esi, (%rdi)`) -/

/-- `movl (%rdi), %eax`: 32-bit MMIO load from SysV arg0 `%rdi` into `%rax` (zero-extended). -/
def x64MmioRead32Instr : Instr :=
  x64InsI .W32 (.mov (.reg (d .rax)) (.regOrMem (.mem (atReg .rdi))))

/-- `movl %esi, (%rdi)`: 32-bit MMIO store of SysV arg1 `%esi` to MMIO address `%rdi`. -/
def x64MmioWrite32Instr : Instr :=
  x64InsI .W32 (.mov (.mem (atReg .rdi)) (.reg (d .rsi)))

private theorem allExt_require_read (io : X64IoModel) (addr : BitVec 64) (bytes : BitVec 64)
    (ok : Unit → Effects) (post : MachineState → X64Ghost io → Prop) (g : X64Ghost io)
    (h : ∀ leaks', Effects.allExt io post { g with leaks := leaks' } (ok ())) :
    Effects.allExt io post g (Kraken.require_access Kraken.Effects.require_read_access addr
      bytes ok) := by
  dsimp only [Kraken.require_access]
  split
  · exact h _
  · exact h _

private theorem allExt_require_write (io : X64IoModel) (addr : BitVec 64) (bytes : BitVec 64)
    (ok : Unit → Effects) (post : MachineState → X64Ghost io → Prop) (g : X64Ghost io)
    (h : ∀ leaks', Effects.allExt io post { g with leaks := leaks' } (ok ())) :
    Effects.allExt io post g (Kraken.require_access Kraken.Effects.require_write_access addr
      bytes ok) := by
  dsimp only [Kraken.require_access]
  split
  · exact h _
  · exact h _

/-- Executing `x64MmioRead32Instr` (`movl (%rdi), %eax`) when `%rdi` is unmapped in RAM (`dmem`)
invokes `io.load`, updates `dmem` (enabling DMA completions!), writes zero-extended `v` to `%rax`,
and appends `.rd addr 32 (v.setWidth 64)` to `g.trace`. -/
theorem x64MmioRead32_interp_ext [Kraken.Labels] (io : X64IoModel) (s : MachineData) (p :
  Std.Rco Int64)
    (nextAddr : Int64) (post : MachineState → X64Ghost io → Prop) (g : X64Ghost io)
    (hunmapped : Mem.loadInt s.dmem (s.regs.get64 .rdi) 4 = none)
    (hload : io.load g.dev s.dmem (s.regs.get64 .rdi) 32 fun v dev' dmem' =>
      ∀ leaks', post ⟨{ { s with dmem := dmem' } with regs := s.regs.set (d .rax) v }, nextAddr⟩
        { dev := dev'
          trace := g.trace ++ [.rd (s.regs.get64 .rdi) 32 (v.setWidth 64)]
          steps := g.steps + 1
          leaks := leaks' }) :
    Effects.allExt io post g
      (x64MmioRead32Instr.interp s p (fun s' => .done ⟨s', nextAddr⟩)
        (fun a s' => .done ⟨s', a⟩)) := by
  dsimp only [x64MmioRead32Instr, x64InsI, Instr.interp, Effects.allExt, Operation.interp,
    Operand.interp, RegOrMem.interp, AddrExpr.interp, ConstExpr.interp!, atReg,
    BitVec.toAddressSize, Width.bits, MachineData.load, MachineData.loadBytes,
    Kraken.Effects.loadBytes]
  have haddr : BitVec.zeroExtend 64
      (BitVec.ofInt 64 ((BitVec.take (s.regs.get64 .rdi) 64).signed + 0 + Int64.toInt 0)) =
      s.regs.get64 .rdi := by
    simp [BitVec.take, BitVec.signed]
  have hunm : Mem.loadBytes s.dmem (s.regs.get64 .rdi) 4 = none := by
    unfold Mem.loadInt at hunmapped
    cases hb : Mem.loadBytes s.dmem (s.regs.get64 .rdi) 4 with
    | none => rfl
    | some _ => simp [hb] at hunmapped
  rw [show Width.bytes .W32 = 4 from rfl, haddr]
  refine allExt_require_read io (s.regs.get64 .rdi) (BitVec.ofNat 64 4) _ post _ fun leaks' => ?_
  rw [hunm]
  dsimp only [Effects.allExt, MachineData.set]
  refine io.load_mono g.dev s.dmem (s.regs.get64 .rdi) 32 _ _ (fun v dev' dmem' hk => ?_) hload
  have hv : BitVec.ofBytes 32 (Int.toBytes 4 v.toInt) = v :=
    BitVec.ofInt_ofBytes_toBytes 32 4 rfl v
  rw [hv]
  exact hk leaks'

/-- Executing `x64MmioWrite32Instr` (`movl %esi, (%rdi)`) when `%rdi` is unmapped in RAM (`dmem`)
invokes `io.store`, updates `dmem` (enabling DMA submissions!), and appends `.wr` to `g.trace`. -/
theorem x64MmioWrite32_interp_ext [Kraken.Labels] (io : X64IoModel) (s : MachineData) (p :
  Std.Rco Int64)
    (nextAddr : Int64) (post : MachineState → X64Ghost io → Prop) (g : X64Ghost io)
    (hunmapped : Mem.loadInt s.dmem (s.regs.get64 .rdi) 4 = none)
    (hstore : io.store g.dev s.dmem (s.regs.get64 .rdi) (s.regs.get (d .rsi)) fun dev' dmem' =>
      ∀ leaks', post ⟨{ s with dmem := dmem' }, nextAddr⟩
        { dev := dev'
          trace := g.trace ++ [.wr (s.regs.get64 .rdi) 32 ((s.regs.get (d .rsi)).setWidth 64)]
          steps := g.steps + 1
          leaks := leaks' }) :
    Effects.allExt io post g
      (x64MmioWrite32Instr.interp s p (fun s' => .done ⟨s', nextAddr⟩)
        (fun a s' => .done ⟨s', a⟩)) := by
  dsimp only [x64MmioWrite32Instr, x64InsI, Instr.interp, Effects.allExt, Operation.interp,
    Operand.interp, RegOrMem.interp, Reg.interp, MachineData.set, AddrExpr.interp,
    ConstExpr.interp!, atReg, BitVec.toAddressSize, Width.bits, MachineData.store,
    MachineData.storeBytes, Kraken.Effects.storeBytes]
  have haddr : BitVec.zeroExtend 64
      (BitVec.ofInt 64 ((BitVec.take (s.regs.get64 .rdi) 64).signed + 0 + Int64.toInt 0)) =
      s.regs.get64 .rdi := by
    simp [BitVec.take, BitVec.signed]
  have hunm : Mem.loadBytes s.dmem (s.regs.get64 .rdi) 4 = none := by
    unfold Mem.loadInt at hunmapped
    cases hb : Mem.loadBytes s.dmem (s.regs.get64 .rdi) 4 with
    | none => rfl
    | some _ => simp [hb] at hunmapped
  have hlen : (BitVec.toBytes (s.regs.get (d .rsi)) 4).length = 4 := Int.toBytes_length 4 _
  rw [show Width.bytes .W32 = 4 from rfl, haddr, hlen]
  refine allExt_require_write io (s.regs.get64 .rdi) (BitVec.ofNat 64 4) _ post _ fun leaks' => ?_
  rw [hunm]
  dsimp only [Effects.allExt]
  have hv : BitVec.ofInt 32 (Int.ofBytes (BitVec.toBytes (s.regs.get (d .rsi)) 4)) =
      s.regs.get (d .rsi) :=
    BitVec.ofInt_ofBytes_toBytes 32 4 rfl (s.regs.get (d .rsi))
  have hcast : ∀ (bs : List UInt8) (hl : bs.length = 4)
      (hv' : BitVec.ofInt 32 (Int.ofBytes bs) = s.regs.get (d .rsi)),
      io.store g.dev s.dmem (s.regs.get64 .rdi)
        (BitVec.ofInt (8 * bs.length) (Int.ofBytes bs)) (fun dev' dmem' =>
          post ⟨{ s with dmem := dmem' }, nextAddr⟩
            { dev := dev'
              trace := g.trace ++ [.wr (s.regs.get64 .rdi) (8 * bs.length)
                ((BitVec.ofInt (8 * bs.length) (Int.ofBytes bs)).setWidth 64)]
              steps := g.steps + 1
              leaks := leaks' }) := by
    intro bs hl hv'
    generalize hn : bs.length = n at hl ⊢
    subst hl
    rw [hv']
    exact io.store_mono g.dev s.dmem (s.regs.get64 .rdi) (s.regs.get (d .rsi)) _ _
      (fun dev' dmem' hk => hk leaks') hstore
  exact hcast _ hlen hv

/-! ## 3. Same-Address Sentinel `x64TrapAt` (`Host.trapAt`) -/

/-- Construct a same-address x86-64 `Host` trapping at `@Host.addrOf h j` while keeping all byte
offsets and label addresses identical to `h`. -/
@[reducible] def x64TrapAt (h : Host) (j : Nat) : Host where
  prog := trapProgAtAddr (l := h.layout.toSpec) (.int64 0) h.prog (@Host.addrOf h j)
  layout := h.layout.toSpec.toLayout _
  addr_determines_offset m n heq := by
    change (h.layout.toSpec.apply (trapProgAtAddr (l := h.layout.toSpec) (.int64 0) h.prog
        (@Host.addrOf h j))).addrOf m =
      (h.layout.toSpec.apply (trapProgAtAddr (l := h.layout.toSpec) (.int64 0) h.prog
        (@Host.addrOf h j))).addrOf n at heq
    rw [trapProgAtAddr_addrOf, trapProgAtAddr_addrOf] at heq
    change (h.layout.toSpec.apply (trapProgAtAddr (l := h.layout.toSpec) (.int64 0) h.prog
        (@Host.addrOf h j))).sizeBefore m =
      (h.layout.toSpec.apply (trapProgAtAddr (l := h.layout.toSpec) (.int64 0) h.prog
        (@Host.addrOf h j))).sizeBefore n
    rw [trapProgAtAddr_sizeBefore, trapProgAtAddr_sizeBefore]
    exact h.addr_determines_offset m n heq

theorem x64TrapAt_addrOf (h : Host) (j k : Nat) :
    @Host.addrOf (x64TrapAt h j) k = @Host.addrOf h k :=
  trapProgAtAddr_addrOf (l := h.layout.toSpec) (.int64 0) h.prog (@Host.addrOf h j) k

theorem x64TrapAt_labels (h : Host) (j : Nat) :
    Kraken.Executable.labels (@Host.exe (x64TrapAt h j)) = Kraken.Executable.labels (@Host.exe h) :=
      by
  dsimp only [Kraken.Executable.labels]
  congr 1
  funext lab
  exact trapProgAtAddr_findLabel (l := h.layout.toSpec) (.int64 0) h.prog (@Host.addrOf h j) lab

/-- At any PC other than `@Host.addrOf h j`, `Executable.step` on `x64TrapAt h j` is identical to
`@Host.exe h` (lifting straight-line specs without PC/label shifts!). -/
theorem x64TrapAt_step_eq (h : Host) (j : Nat) {st : MachineState}
    (hne : st.pc ≠ @Host.addrOf h j) (ret : MachineState → Effects) :
    Executable.step (@Host.exe (x64TrapAt h j)) st ret = Executable.step (@Host.exe h) st ret := by
  unfold Executable.step
  rw [x64TrapAt_labels h j]
  have hd := trapProgAtAddr_directivesAtAddress_ne (l := h.layout.toSpec) (.int64 0) h.prog
    (@Host.addrOf h j) st.pc hne
  change (@Host.exe (x64TrapAt h j)).directivesAtAddress st.pc =
    (@Host.exe h).directivesAtAddress st.pc at hd
  rw [hd]

/-- At `@Host.addrOf h j`, any positive-size directive traps (`step1 ↔ False`) in
`x64TrapAt h j`. -/
theorem x64TrapAt_traps (h : Host) {j : Nat} {d : Directive}
    (hd : h.prog[j]? = some d) (hsz : 0 < h.layout.size j)
    (s : MachineData) (post : MachineState → Prop) :
    step1 (@Host.exe (x64TrapAt h j)) ⟨s, @Host.addrOf h j⟩ post ↔ False := by
  rw [← x64TrapAt_addrOf h j j]
  have hsz_eq : h.layout.toSpec.size d j = h.layout.size j :=
    (Kraken.LayoutSpec.toLayout_size h.layout.toSpec hd).symm
  have hd_trap : (trapProgAtAddr (l := h.layout.toSpec) (.int64 0) h.prog (@Host.addrOf h j))[j]? =
      some (.word (h.layout.size j) (.int64 0)) := by
    rw [trapProgAtAddr_getElem?, hd]
    have haddr_eq : (h.layout.toSpec.apply h.prog).addrOf j = @Host.addrOf h j := rfl
    simp [haddr_eq, hsz_eq, hsz]
  have hsz_trap : 0 < (x64TrapAt h j).layout.size j := by
    rw [Kraken.LayoutSpec.toLayout_size h.layout.toSpec hd_trap]; exact hsz
  rw [@Host.step1_iff_interp (x64TrapAt h j) j _ hd_trap hsz_trap]
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hsz)
  rw [hn]
  rfl

/-! ## 4. `NoCtl` & `S-B` Backend DOIT Constant-Time Audit (`Amd64`) -/

/-- True iff `op` is a straight-line x86-64 operation (never invokes `jmp`). -/
def x64OpNoCtl {w : Width} (op : Operation w) : Bool :=
  match op with
  | .jcc _ _ | .jrcxz _ | .loop _ _ | .jmp _ | .call _ | .ret => false
  | _ => true

/-- True iff `ins` is a straight-line x86-64 instruction (`NoCtl`). -/
def x64InstrNoCtl : Instr → Bool
  | .regular _ _ op => x64OpNoCtl op
  | .avx _ _ _ => true

/-- True iff directive `d` contains no control-flow transfer (`NoCtl`). -/
def x64DirNoCtl : Directive → Bool
  | .instr ins => x64InstrNoCtl ins
  | .label _ | .byteArray _ | .word _ _ | .align _ _ | .nop _ | .nops _ => true

/-- True iff every directive in `prog` satisfies `x64DirNoCtl`. -/
def x64ProgNoCtl (prog : List Directive) : Bool :=
  prog.all x64DirNoCtl

/-- True iff directive `d` is an x86-64 `ret` instruction. -/
def isX64RetDir : Directive → Bool
  | .instr (.regular _ _ .ret) => true | _ => false

/-- True iff `op` satisfies the Intel DOIT / AMD constant-time instruction set contract
(rejecting variable-latency hardware division `.div` and `.idiv`, and string `rep`). -/
def x64OpIsDoit {w : Width} (op : Operation w) : Bool :=
  match op with
  | .div _ | .idiv _ => false
  | .movs rep | .stos rep => !rep
  | _ => true

/-- True iff `avxOp` is an integer/bitwise/AES/SHA DOIT-safe SIMD instruction (excluding SSE FP). -/
def x64AvxIsDoit {w : AvxWidth} (op : AvxOperation w) : Bool :=
  match op with
  | .subps _ _ | .addps _ _
  | .vaddsd .. | .vsubsd .. | .vmulsd .. | .vdivsd .. | .vsqrtsd ..
  | .vfmadd231sd .. | .vucomisd .. | .vcvtsi2sd .. | .vcvttsd2si ..
  | .vaddpd .. | .vsubpd .. | .vmulpd .. | .vfmadd231pd ..
  | .vbroadcastsd .. | .vcvtps2pd .. | .vunpcklpd .. | .vunpckhpd ..
  | .vinsertf128 .. | .vextractf128 ..
  | .vmovupd .. | .vinsertf64x4 .. | .vextractf64x4 .. => false
  | _ => true

/-- True iff `ins` is DOIT constant-time safe. -/
def x64InstrIsDoit : Instr → Bool
  | .regular _ _ op => x64OpIsDoit op
  | .avx _ _ op => x64AvxIsDoit op

/-- True iff directive `d` is DOIT constant-time safe. -/
def x64DirIsDoit : Directive → Bool
  | .instr ins => x64InstrIsDoit ins
  | .label _ | .nop _ | .nops _ => true
  | .byteArray _ | .word _ _ | .align _ _ => false

/-- True iff every directive in `prog` is DOIT constant-time safe (`0` `.div`/`.idiv`/FP). -/
def x64ProgIsDoit (prog : List Directive) : Bool :=
  prog.all x64DirIsDoit

private theorem selectFlagMaskIns_noCtl_doit (w : Width) (cc : CondCode)
    (ca cb : BitVec w.bits) (rd : Reg64) {seq : List Instr} {cl : FlagMask}
    (h : selectFlagMaskIns w cc ca cb rd = some (seq, cl)) :
    seq.all x64InstrNoCtl = true ∧ seq.all x64InstrIsDoit = true := by
  have hemit : ∀ (cc0 : CondCode) (orOne : Bool),
      (let cw : Width := if w == .W64 then .W64 else .W32
       let orIns : List Instr :=
         if orOne then [x64InsI cw (.or (.reg (regW cw rd)) (immBitsOp cw 1#cw.bits))] else []
       let orIns8 : List Instr :=
         if orOne then [x64InsI .W8 (.or (.reg (b8 rd)) (immBitsOp .W8 1#8))] else []
       if cc0 == .c then
         some ([x64InsI cw (.sbb (.reg (regW cw rd)) (.reg (regW cw rd)))] ++ orIns, maskAll)
       else if w == .W8 then
         some ([x64InsI .W8 (.setcc cc0 (.reg (b8 rd))),
                x64InsI .W8 (.neg (.reg (b8 rd)))] ++ orIns8, maskAll)
       else if !orOne then
         some ([x64InsI .W8 (.setcc cc0 (.reg (b8 rd))),
                x64InsI .W32 (.movzx (.reg (d rd)) (.reg (b8 rd))),
                x64InsI cw (.neg (.reg (regW cw rd)))], maskAll)
       else none) = some (seq, cl) →
      seq.all x64InstrNoCtl = true ∧ seq.all x64InstrIsDoit = true := by
    intro cc0 orOne hh
    dsimp only at hh
    split at hh
    · obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj hh)
      cases orOne <;> exact ⟨rfl, rfl⟩
    · split at hh
      · obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj hh)
        cases orOne <;> exact ⟨rfl, rfl⟩
      · split at hh
        · obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj hh)
          exact ⟨rfl, rfl⟩
        · cases hh
  unfold selectFlagMaskIns at h
  dsimp only at h
  split at h
  · exact hemit cc false h
  · split at h
    · exact hemit (x64NegCond cc) false h
    · split at h
      · exact hemit cc true h
      · split at h
        · exact hemit (x64NegCond cc) true h
        · cases h

private theorem selectGprMaskIns_noCtl_doit (w : Width) (rc : Reg64)
    (ca cb : BitVec w.bits) (rd : Reg64) {seq : List Instr} {cl : FlagMask}
    (h : selectGprMaskIns w rc ca cb rd = some (seq, cl)) :
    seq.all x64InstrNoCtl = true ∧ seq.all x64InstrIsDoit = true := by
  have hmovi : ∀ r imm,
      x64InstrNoCtl (moviI r imm) = true ∧ x64InstrIsDoit (moviI r imm) = true := by
    intro r imm; unfold moviI; split <;> (try split) <;> exact ⟨rfl, rfl⟩
  have hprep :
      (if w == .W8 then (if rc == rd then [] else [movWI .W8 rd rc])
       else [x64InsI .W32 (.movzx (.reg (d rd)) (.reg (b8 rc)))]).all x64InstrNoCtl = true ∧
      (if w == .W8 then (if rc == rd then [] else [movWI .W8 rd rc])
       else [x64InsI .W32 (.movzx (.reg (d rd)) (.reg (b8 rc)))]).all x64InstrIsDoit = true := by
    constructor <;> (cases w <;> (try split) <;> (try split) <;> rfl)
  unfold selectGprMaskIns at h
  dsimp only at h
  split at h
  · obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨by simp [(hmovi _ _).1], by simp [(hmovi _ _).2]⟩
  · split at h
    · obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj h); exact ⟨rfl, rfl⟩
    · split at h
      · obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj h); exact ⟨rfl, rfl⟩
      · split at h
        · obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj h)
          exact ⟨by simpa [List.all_append, x64InsI, x64InstrNoCtl, x64OpNoCtl] using hprep.1,
                 by simpa [List.all_append, x64InsI, x64InstrIsDoit, x64OpIsDoit] using hprep.2⟩
        · split at h
          · obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj h)
            exact ⟨by simpa [List.all_append, x64InsI, x64InstrNoCtl, x64OpNoCtl] using hprep.1,
                   by simpa [List.all_append, x64InsI, x64InstrIsDoit, x64OpIsDoit] using hprep.2⟩
          · split at h
            · obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj h)
              exact ⟨by simpa [List.all_append, x64InsI, x64InstrNoCtl, x64OpNoCtl] using hprep.1,
                     by simpa [List.all_append, x64InsI, x64InstrIsDoit, x64OpIsDoit] using hprep.2⟩
            · split at h
              · obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj h)
                exact ⟨by simpa [List.all_append, x64InsI, x64InstrNoCtl, x64OpNoCtl] using hprep.1,
                       by simpa [List.all_append, x64InsI,
                         x64InstrIsDoit, x64OpIsDoit] using hprep.2⟩
              · cases h

/-- `S-B` verification: `selectFlagSeqIns` (`cmovcc` / bitmask lowering) is 100% branch-free
(`NoCtl`) and DOIT constant-time across all widths, condition codes, and operand classes. -/
theorem x64_selectFlagSeqIns_noCtl_doit (w : Width) (cc : CondCode)
    (pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)) (rd : Reg64)
    {seq : List Instr} {cl : FlagMask}
    (h : selectFlagSeqIns w cc pa pb rd = some (seq, cl)) :
    seq.all x64InstrNoCtl = true ∧ seq.all x64InstrIsDoit = true := by
  have hmovW : ∀ cw r1 r2,
      x64InstrNoCtl (movWI cw r1 r2) = true ∧ x64InstrIsDoit (movWI cw r1 r2) = true := by
    intro cw _ _; cases cw <;> exact ⟨rfl, rfl⟩
  have hmovi : ∀ r imm,
      x64InstrNoCtl (moviI r imm) = true ∧ x64InstrIsDoit (moviI r imm) = true := by
    intro r imm; unfold moviI; split <;> (try split) <;> exact ⟨rfl, rfl⟩
  have hcmov : ∀ cw cond r1 r2,
      x64InstrNoCtl (x64InsI cw (.cmovcc cond r1 r2)) = true ∧
      x64InstrIsDoit (x64InsI cw (.cmovcc cond r1 r2)) = true :=
    fun _ _ _ _ => ⟨rfl, rfl⟩
  unfold selectFlagSeqIns at h
  cases pa <;> cases pb <;> dsimp only at h <;> try contradiction
  · split at h
    · obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj h)
      split
      · exact ⟨rfl, rfl⟩
      · exact ⟨by simp [(hmovW _ _ _).1], by simp [(hmovW _ _ _).2]⟩
    · split at h
      · obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj h); exact ⟨rfl, rfl⟩
      · split at h
        · obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj h); exact ⟨rfl, rfl⟩
        · obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj h)
          exact ⟨by simp [(hmovW _ _ _).1, (hcmov _ _ _ _).1],
                 by simp [(hmovW _ _ _).2, (hcmov _ _ _ _).2]⟩
  · split at h <;> (
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨by simp [(hmovi _ _).1, (hcmov _ _ _ _).1],
             by simp [(hmovi _ _).2, (hcmov _ _ _ _).2]⟩)
  · split at h <;> (
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨by simp [(hmovi _ _).1, (hcmov _ _ _ _).1],
             by simp [(hmovi _ _).2, (hcmov _ _ _ _).2]⟩)
  · split at h
    · obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨by simp [(hmovi _ _).1], by simp [(hmovi _ _).2]⟩
    · split at h
      · obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj h); exact ⟨rfl, rfl⟩
      · split at h
        · obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj h); exact ⟨rfl, rfl⟩
        · rename_i ca cb _ _ _
          cases hfm : selectFlagMaskIns w cc ca cb rd with
          | some res =>
            rw [hfm] at h; obtain rfl := Option.some.inj h
            exact selectFlagMaskIns_noCtl_doit w cc ca cb rd hfm
          | none =>
            rw [hfm] at h; obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj h)
            exact ⟨by simp [(hmovi _ _).1, (hcmov _ _ _ _).1],
                   by simp [(hmovi _ _).2, (hcmov _ _ _ _).2]⟩

/-- `S-B` verification: `opSelectIns` (`.select` lowering on x86-64) never emits branches or
variable-latency instructions. -/
theorem x64_opSelectIns_noCtl_doit (w : Width) (pc : PArg Reg64 RegMm CondCode .bool)
    (pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)) (rd : Reg64)
    {seq : List Instr} {cl : FlagMask}
    (h : opSelectIns w pc pa pb rd = some (seq, cl)) :
    seq.all x64InstrNoCtl = true ∧ seq.all x64InstrIsDoit = true := by
  have hmovW : ∀ cw r1 r2,
      x64InstrNoCtl (movWI cw r1 r2) = true ∧ x64InstrIsDoit (movWI cw r1 r2) = true := by
    intro cw _ _; cases cw <;> exact ⟨rfl, rfl⟩
  have hmovi : ∀ r imm,
      x64InstrNoCtl (moviI r imm) = true ∧ x64InstrIsDoit (moviI r imm) = true := by
    intro r imm; unfold moviI; split <;> (try split) <;> exact ⟨rfl, rfl⟩
  have hfallback : ∀ (a b : PArg Reg64 RegMm CondCode (.bits w.bits)) (rc : Reg64),
      Option.map (fun p => (x64InsI Width.W8 (.test (↑(b8 rc)) (.reg (b8 rc))) :: p.1, maskAll))
        (selectFlagSeqIns w .nz a b rd) = some (seq, cl) →
      seq.all x64InstrNoCtl = true ∧ seq.all x64InstrIsDoit = true := by
    intro a b rc hm
    obtain ⟨⟨s, _⟩, hs, h1⟩ := Option.map_eq_some_iff.mp hm
    obtain ⟨rfl, _⟩ := Prod.mk.inj h1
    have ⟨hnc, hdt⟩ := x64_selectFlagSeqIns_noCtl_doit w .nz a b rd hs
    exact ⟨by simpa [x64InsI, x64InstrNoCtl, x64OpNoCtl] using hnc,
           by simpa [x64InsI, x64InstrIsDoit, x64OpIsDoit] using hdt⟩
  unfold opSelectIns at h
  cases pc with
  | gpr rc =>
    dsimp only at h
    cases pa <;> cases pb <;> dsimp only at h
    all_goals try exact hfallback _ _ rc h
    cases hfast : selectGprMaskIns w rc _ _ rd with
    | some res =>
      rw [hfast] at h; obtain rfl := Option.some.inj h
      exact selectGprMaskIns_noCtl_doit w rc _ _ rd hfast
    | none =>
      rw [hfast] at h; exact hfallback _ _ rc h
  | vec _ => cases h
  | flag cc => exact x64_selectFlagSeqIns_noCtl_doit w cc pa pb rd h
  | imm b =>
    dsimp only at h
    unfold opCopyBitsIns at h
    cases hsrc : (if b = true then pa else pb) with
    | gpr r =>
      rw [hsrc] at h; dsimp only at h
      split at h
      · obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj h); exact ⟨rfl, rfl⟩
      · obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj h)
        exact ⟨by simp [(hmovW _ _ _).1], by simp [(hmovW _ _ _).2]⟩
    | vec _ => rw [hsrc] at h; cases h
    | imm v =>
      rw [hsrc] at h; dsimp only at h
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨by simp [(hmovi _ _).1], by simp [(hmovi _ _).2]⟩

end LeanQbe.T.Amd64
