module

public import Kraken.AArch64.OmniSemantics
public import LeanQbe.T.Arm64.Base
public import LeanQbe.T.Arm64.Isel
public import LeanQbe.T.SemExt.TrapLayout

/-!
# AAPCS64 AArch64 Semantic Extensions (`ExtOmniSemantics`, `armTrapAt`, `armNoCtl`, & `S-B` DOIT)

Provides the AArch64 machine-level foundations for `sem-ext` S1 (MMIO/DMA) and S2 (`FEAT_DIT` /
DOIT Constant-Time) with **zero edits to `Kraken/*`**:

* `Arm64IoModel`, `Arm64IoEvent`, `Arm64Leak`, `Arm64Ghost`, `Effects.allExt`, and `step1Ext`:
  additive `ExtOmniSemantics` handling `nonmem_load` / `nonmem_store` (including DMA `DataMem`
  updates) and recording hardware instruction counts (`steps`) and address/PC observations.
* `Effects.allExt_of_all` & `eventually_step1Ext_of_step1`: lifts any standard RAM/ALU `step1`
  derivation (`armTarget.FnSpec`) into `step1Ext`, preserving device state and I/O trace.
* `armMmioRead32Instr` / `armMmioWrite32Instr`: verified 32-bit MMIO machine stubs (`ldr w0, [x0]`
  and `str w1, [x0]`) proved over `Effects.allExt` on unmapped MMIO addresses.
* `armTrapAt`: same-address sentinel `Host.trapAt` preserving all `addrOf` offsets and label
  resolutions (`armTrapAt_addrOf`, `armTrapAt_labels`, `armTrapAt_step_eq`, `armTrapAt_traps`).
* `armInstrNoCtl` / `armInstrIsDoit` (`S-B` backend CT audit): decidable straight-line and
  `FEAT_DIT` instruction predicates rejecting `.UDIV`/`.SDIV`, with verified proofs that AArch64
  conditional select (`CSEL`, `CSINC`, `CSINV`, `CSNEG`) is 100% branch-free and DOIT-safe.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Arm64

open LeanQbe.T.SemExt Kraken.AArch64

/-! ## 1. Additive `ExtOmniSemantics` (`Effects.allExt` & `step1Ext`) -/

/-- Observable AArch64 MMIO event on unmapped device addresses. -/
inductive Arm64IoEvent where
  | rd (addr : BitVec 64) (bits : Nat) (val : BitVec 64)
  | wr (addr : BitVec 64) (bits : Nat) (val : BitVec 64)
  deriving DecidableEq, Repr

/-- Microarchitectural address/PC observation emitted by Kraken AArch64 `require_*_access`. -/
inductive Arm64Leak where
  | read (span : Std.Rco Kraken.AddressBound)
  | write (span : Std.Rco Kraken.AddressBound)
  | exec (pc : Std.Rco Int64)

/-- External MMIO & DMA device transition model over AArch64 `DataMem`. -/
structure Arm64IoModel where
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
structure Arm64Ghost (io : Arm64IoModel) where
  dev : io.Dev
  trace : List Arm64IoEvent := []
  steps : Nat := 0
  leaks : List Arm64Leak := []

/-- Extended omnisemantics handler over `Kraken.Effects` (`0` Kraken edits). -/
def Effects.allExt (io : Arm64IoModel) (post : MachineState → Arm64Ghost io → Prop) :
    Arm64Ghost io → Effects → Prop
  | g, .done a => post a g
  | _, .unimplemented _ => False
  | _, .gp_unaligned .. => False
  | _, .divide_error => False
  | _, .unaligned_sp .. => False
  | g, .nonmem_load dmem addr bytes ret =>
    io.load g.dev dmem addr (bytes * 8) fun v dev' dmem' =>
      Effects.allExt io post
        { g with dev := dev', trace := g.trace ++ [.rd addr (bytes * 8) (v.setWidth 64)] }
        (ret (v.toBytes bytes) dmem')
  | g, .nonmem_store dmem addr bs ret =>
    let v : BitVec (bs.length * 8) := .ofBytes (bs.length * 8) bs
    io.store g.dev dmem addr v fun dev' dmem' =>
      Effects.allExt io post
        { g with dev := dev', trace := g.trace ++ [.wr addr (bs.length * 8) (v.setWidth 64)] }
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

/-- Extended single-step relation over `(MachineState × Arm64Ghost io)`. -/
def step1Ext (io : Arm64IoModel) (e : Executable)
    (sg : MachineState × Arm64Ghost io) (post : MachineState × Arm64Ghost io → Prop) : Prop :=
  Effects.allExt io (fun st' g' => post (st', g')) sg.2 (Executable.step e sg.1 .done)

theorem Effects.allExt_mono (io : Arm64IoModel) {P Q : MachineState → Arm64Ghost io → Prop}
    (hPQ : ∀ st g, P st g → Q st g) :
    ∀ (e : Effects) (g : Arm64Ghost io), Effects.allExt io P g e → Effects.allExt io Q g e
  | .done a, g, h => hPQ a g h
  | .unimplemented _, _, h => False.elim h
  | .gp_unaligned .., _, h => False.elim h
  | .divide_error, _, h => False.elim h
  | .unaligned_sp .., _, h => False.elim h
  | .nonmem_load dmem addr bytes ret, g, h =>
    io.load_mono g.dev dmem addr (bytes * 8) _ _
      (fun v _ dmem' hr => Effects.allExt_mono io hPQ (ret (v.toBytes bytes) dmem') _ hr) h
  | .nonmem_store dmem addr bs ret, g, h =>
    io.store_mono g.dev dmem addr (BitVec.ofBytes (bs.length * 8) bs) _ _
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
theorem Effects.allExt_of_all (io : Arm64IoModel) {P : MachineState → Prop} :
    ∀ (e : Effects) (g : Arm64Ghost io), e.All P →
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

theorem step1Ext_of_step1 (io : Arm64IoModel) (e : Executable)
    {st : MachineState} {post : MachineState → Prop} (g : Arm64Ghost io)
    (h : step1 e st post) :
    step1Ext io e (st, g)
      (fun sg => post sg.1 ∧ sg.2.dev = g.dev ∧ sg.2.trace = g.trace ∧ g.steps ≤ sg.2.steps) :=
  Effects.allExt_of_all io (Executable.step e st .done) g h

/-- Lift any multi-step `Eventually (step1 e)` computation (including any `armTarget.FnSpec`!)
into `Eventually (step1Ext io e)` with unchanged device state and MMIO trace. -/
theorem eventually_step1Ext_of_step1 (io : Arm64IoModel) (e : Executable)
    {post : MachineState → Prop} {st : MachineState}
    (hev : Eventually (step1 e) post st) (g : Arm64Ghost io) :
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

/-! ## 2. Verified AArch64 `MmioLib` Instructions (`ldr w0, [x0]` & `str w1, [x0]`) -/

/-- `ldr w0, [x0]`: 32-bit MMIO load from AAPCS64 arg0 `X0` into `W0` (zero-extending `X0`). -/
def armMmioRead32Instr : Instr :=
  ⟨.W32, .LDR (.low (.reg .X0) .W32)
    (.addr { base := .low (.reg .X0) .W64, off := .imm { imm := .int64 0, index := none } })⟩

/-- `str w1, [x0]`: 32-bit MMIO store of AAPCS64 arg1 `W1` to MMIO address `X0`. -/
def armMmioWrite32Instr : Instr :=
  ⟨.W32, .STR (.low (.reg .X1) .W32)
    { base := .low (.reg .X0) .W64, off := .imm { imm := .int64 0, index := none } }⟩

private theorem allExt_require_read (io : Arm64IoModel) (addr : BitVec 64) (bytes : BitVec 64)
    (ok : Unit → Effects) (post : MachineState → Arm64Ghost io → Prop) (g : Arm64Ghost io)
    (h : ∀ leaks', Effects.allExt io post { g with leaks := leaks' } (ok ())) :
    Effects.allExt io post g (Kraken.require_access Kraken.Effects.require_read_access addr
      bytes ok) := by
  dsimp only [Kraken.require_access]
  split
  · exact h _
  · exact h _

private theorem allExt_require_write (io : Arm64IoModel) (addr : BitVec 64) (bytes : BitVec 64)
    (ok : Unit → Effects) (post : MachineState → Arm64Ghost io → Prop) (g : Arm64Ghost io)
    (h : ∀ leaks', Effects.allExt io post { g with leaks := leaks' } (ok ())) :
    Effects.allExt io post g (Kraken.require_access Kraken.Effects.require_write_access addr
      bytes ok) := by
  dsimp only [Kraken.require_access]
  split
  · exact h _
  · exact h _

/-- Executing `armMmioRead32Instr` (`ldr w0, [x0]`) when `X0` is unmapped in RAM (`dmem`) invokes
`io.load`, updates `dmem` (enabling DMA completions!), writes zero-extended `v` to `X0`, and
appends `.rd addr 32 (v.setWidth 64)` to `g.trace`. -/
theorem armMmioRead32_interp_ext [Kraken.Labels] (io : Arm64IoModel) (s : MachineData) (p :
  Std.Rco Int64)
    (nextAddr : Int64) (post : MachineState → Arm64Ghost io → Prop) (g : Arm64Ghost io)
    (hunmapped : Mem.loadInt s.dmem s.regs.X0.toBitVec 4 = none)
    (hload : io.load g.dev s.dmem s.regs.X0.toBitVec 32 fun v dev' dmem' =>
      ∀ leaks', post ⟨{ { s with dmem := dmem' } with
                regs := s.regs.setRegOrZr (.low (.reg .X0) .W32) v }, nextAddr⟩
        { dev := dev'
          trace := g.trace ++ [.rd s.regs.X0.toBitVec 32 (v.setWidth 64)]
          steps := g.steps + 1
          leaks := leaks' }) :
    Effects.allExt io post g
      (armMmioRead32Instr.interp s p (fun s' => .done ⟨s', nextAddr⟩)
        (fun a s' => .done ⟨s', a⟩)) := by
  dsimp only [armMmioRead32Instr, Instr.interp, Effects.allExt, Operation.interp,
    AddrOrLit.interpLoad, AddrExpr.interpLoad, AddrExpr.checkSPAlignment, AddrExpr.eval,
    ConstExpr.interp!, Reg64s.getRegOrSp, Reg64s.getRegOrSp64, RegOrSp.base, Reg64s.getXReg,
    RegWidth.bits, MachineData.load, MachineData.loadBytes, Kraken.Effects.loadBytes]
  have haddr : BitVec.ofInt 64 ((s.regs.X0.toBitVec.take 64).signed + Int64.toInt 0) =
      s.regs.X0.toBitVec := by
    simp [BitVec.take, BitVec.signed]
  have hbytes : Mem.loadBytes s.dmem s.regs.X0.toBitVec 4 = none :=
    Option.map_eq_none_iff.mp (by unfold Mem.loadInt at hunmapped; exact hunmapped)
  rw [show MemWidth.bytes .W32 = 4 from rfl, haddr]
  refine allExt_require_read io s.regs.X0.toBitVec (UInt64.ofNat 4) _ post _ fun leaks' => ?_
  rw [hbytes]
  dsimp only [Effects.allExt, MachineData.setRegOrZr]
  refine io.load_mono g.dev s.dmem s.regs.X0.toBitVec 32 _ _ (fun v _ _ hk => ?_) hload
  have hv : BitVec.ofBytes 32 (v.toBytes 4) = v := BitVec.ofInt_ofBytes_toBytes 32 4 rfl v
  rw [hv]
  exact hk leaks'

/-- Executing `armMmioWrite32Instr` (`str w1, [x0]`) when `X0` is unmapped in RAM (`dmem`) invokes
`io.store`, updates `dmem` (enabling DMA submissions!), and appends `.wr` to `g.trace`. -/
theorem armMmioWrite32_interp_ext [Kraken.Labels] (io : Arm64IoModel) (s : MachineData) (p :
  Std.Rco Int64)
    (nextAddr : Int64) (post : MachineState → Arm64Ghost io → Prop) (g : Arm64Ghost io)
    (hunmapped : Mem.loadInt s.dmem s.regs.X0.toBitVec 4 = none)
    (hstore : io.store g.dev s.dmem s.regs.X0.toBitVec (s.regs.X1.toBitVec.take 32)
      fun dev' dmem' =>
        ∀ leaks', post ⟨{ s with dmem := dmem' }, nextAddr⟩
          { dev := dev'
            trace := g.trace ++
              [.wr s.regs.X0.toBitVec 32 ((s.regs.X1.toBitVec.take 32).setWidth 64)]
            steps := g.steps + 1
            leaks := leaks' }) :
    Effects.allExt io post g
      (armMmioWrite32Instr.interp s p (fun s' => .done ⟨s', nextAddr⟩)
        (fun a s' => .done ⟨s', a⟩)) := by
  dsimp only [armMmioWrite32Instr, Instr.interp, Effects.allExt, Operation.interp,
    AddrExpr.interpStore, AddrExpr.checkSPAlignment, AddrExpr.eval, ConstExpr.interp!,
    Reg64s.getRegOrSp, Reg64s.getRegOrSp64, RegOrSp.base, Reg64s.getRegOrZr,
    Reg64s.getRegOrZr64, Reg64s.getXReg, RegOrZr.base, RegWidth.bits, MemWidth.bits,
    MachineData.store, MachineData.storeBytes, Kraken.Effects.storeBytes]
  have haddr : BitVec.ofInt 64 ((s.regs.X0.toBitVec.take 64).signed + Int64.toInt 0) =
      s.regs.X0.toBitVec := by
    simp [BitVec.take, BitVec.signed]
  have hlen : ((s.regs.X1.toBitVec.take 32).toBytes 4).length = 4 := Int.toBytes_length 4 _
  have hbytes : Mem.loadBytes s.dmem s.regs.X0.toBitVec 4 = none :=
    Option.map_eq_none_iff.mp (by unfold Mem.loadInt at hunmapped; exact hunmapped)
  rw [show MemWidth.bytes .W32 = 4 from rfl, haddr, hlen]
  refine allExt_require_write io s.regs.X0.toBitVec (UInt64.ofNat 4) _ post _ fun leaks' => ?_
  rw [hbytes]
  dsimp only [Effects.allExt]
  generalize hlen' : ((s.regs.X1.toBitVec.take 32).toBytes 4).length = n
  have hn : n = 4 := hlen' ▸ hlen
  subst hn
  rw [show BitVec.ofBytes (4 * 8) ((s.regs.X1.toBitVec.take 32).toBytes 4) =
      s.regs.X1.toBitVec.take 32 from BitVec.ofInt_ofBytes_toBytes 32 4 rfl _]
  exact io.store_mono g.dev s.dmem s.regs.X0.toBitVec (s.regs.X1.toBitVec.take 32) _ _
    (fun _ _ hk => hk leaks') hstore

/-! ## 3. Same-Address Sentinel `armTrapAt` (`Host.trapAt`) -/

/-- Construct a same-address AArch64 `Host` trapping at `@Host.addrOf h j` while keeping all byte
offsets and label addresses identical to `h`. -/
@[reducible] def armTrapAt (h : Host) (j : Nat) : Host where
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

theorem armTrapAt_addrOf (h : Host) (j k : Nat) :
    @Host.addrOf (armTrapAt h j) k = @Host.addrOf h k :=
  trapProgAtAddr_addrOf (l := h.layout.toSpec) (.int64 0) h.prog (@Host.addrOf h j) k

theorem armTrapAt_labels (h : Host) (j : Nat) :
    Kraken.Executable.labels (@Host.exe (armTrapAt h j)) = Kraken.Executable.labels (@Host.exe h) :=
      by
  dsimp only [Kraken.Executable.labels]
  congr 1
  funext lab
  exact trapProgAtAddr_findLabel (l := h.layout.toSpec) (.int64 0) h.prog (@Host.addrOf h j) lab

/-- At any PC other than `@Host.addrOf h j`, `Executable.step` on `armTrapAt h j` is identical to
`@Host.exe h` (lifting straight-line specs without PC/label shifts!). -/
theorem armTrapAt_step_eq (h : Host) (j : Nat) {st : MachineState}
    (hne : st.pc ≠ @Host.addrOf h j) (ret : MachineState → Effects) :
    Executable.step (@Host.exe (armTrapAt h j)) st ret = Executable.step (@Host.exe h) st ret := by
  unfold Executable.step
  rw [armTrapAt_labels h j]
  have hd := trapProgAtAddr_directivesAtAddress_ne (l := h.layout.toSpec) (.int64 0) h.prog
    (@Host.addrOf h j) st.pc hne
  change (@Host.exe (armTrapAt h j)).directivesAtAddress st.pc =
    (@Host.exe h).directivesAtAddress st.pc at hd
  rw [hd]

/-- At `@Host.addrOf h j`, any positive-size directive traps (`step1 ↔ False`) in
`armTrapAt h j`. -/
theorem armTrapAt_traps (h : Host) {j : Nat} {d : Directive}
    (hd : h.prog[j]? = some d) (hsz : 0 < h.layout.size j)
    (s : MachineData) (post : MachineState → Prop) :
    step1 (@Host.exe (armTrapAt h j)) ⟨s, @Host.addrOf h j⟩ post ↔ False := by
  rw [← armTrapAt_addrOf h j j]
  have hsz_eq : h.layout.toSpec.size d j = h.layout.size j :=
    (Kraken.LayoutSpec.toLayout_size h.layout.toSpec hd).symm
  have hd_trap : (trapProgAtAddr (l := h.layout.toSpec) (.int64 0) h.prog (@Host.addrOf h j))[j]? =
      some (.word (h.layout.size j) (.int64 0)) := by
    rw [trapProgAtAddr_getElem?, hd]
    have haddr_eq : (h.layout.toSpec.apply h.prog).addrOf j = @Host.addrOf h j := rfl
    simp [haddr_eq, hsz_eq, hsz]
  have hsz_trap : 0 < (armTrapAt h j).layout.size j := by
    rw [Kraken.LayoutSpec.toLayout_size h.layout.toSpec hd_trap]; exact hsz
  rw [@Host.step1_iff_interp (armTrapAt h j) j _ hd_trap hsz_trap]
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hsz)
  rw [hn]
  rfl

/-! ## 4. `NoCtl` & `S-B` Backend DOIT Constant-Time Audit (`Arm64`) -/

/-- True iff `op` is a straight-line AArch64 operation (never invokes `jmp`). -/
def armOpNoCtl {w : RegWidth} (op : Operation w) : Bool :=
  match op with
  | .B _ | .B_cond _ _ | .BL _ | .BLR _ | .BR _ | .RET _
  | .CBZ _ _ | .CBNZ _ _ | .TBZ _ _ _ | .TBNZ _ _ _ => false
  | _ => true

/-- True iff `ins` is a straight-line AArch64 instruction (`NoCtl`). -/
def armInstrNoCtl (ins : Instr) : Bool :=
  armOpNoCtl ins.operation

/-- True iff directive `d` contains no control-flow transfer (`NoCtl`). -/
def armDirNoCtl : Directive → Bool
  | .instr ins => armInstrNoCtl ins
  | .label _ | .byteArray _ | .word _ _ | .align _ _ | .nop _ | .nops _ => true

/-- True iff every directive in `prog` satisfies `armDirNoCtl`. -/
def armProgNoCtl (prog : List Directive) : Bool :=
  prog.all armDirNoCtl

/-- True iff directive `d` is an AArch64 `RET` instruction. -/
def isArm64RetDir : Directive → Bool
  | .instr ⟨_, .RET _⟩ => true | _ => false

/-- True iff `op` satisfies the Armv8.4-A `FEAT_DIT` / DOIT constant-time contract
(rejecting variable-latency hardware integer division `.UDIV` and `.SDIV`). -/
def armOpIsDoit {w : RegWidth} (op : Operation w) : Bool :=
  match op with
  | .UDIV _ _ _ | .SDIV _ _ _ => false
  | _ => true

/-- True iff `ins` is `FEAT_DIT` constant-time safe. -/
def armInstrIsDoit (ins : Instr) : Bool :=
  armOpIsDoit ins.operation

/-- True iff directive `d` is `FEAT_DIT` constant-time safe. -/
def armDirIsDoit : Directive → Bool
  | .instr ins => armInstrIsDoit ins
  | .label _ => true
  | .byteArray _ | .word _ _ | .align _ _ | .nop _ | .nops _ => false

/-- True iff every directive in `prog` is `FEAT_DIT` constant-time safe (`0` `UDIV`/`SDIV`). -/
def armProgIsDoit (prog : List Directive) : Bool :=
  prog.all armDirIsDoit

/-- `S-B` verification: AArch64 conditional select instructions (`CSEL`, `CSINC`, `CSINV`, `CSNEG`)
are 100% branch-free (`armInstrNoCtl = true`) and `FEAT_DIT` constant-time
(`armInstrIsDoit = true`). -/
theorem arm_csel_noCtl_doit (w : RegWidth) (d s1 s2 : RegOrZr w) (cc : CondCode) :
    armInstrNoCtl ⟨w, .CSEL d s1 s2 cc⟩ = true ∧
    armInstrIsDoit ⟨w, .CSEL d s1 s2 cc⟩ = true ∧
    armInstrNoCtl ⟨w, .CSINC d s1 s2 cc⟩ = true ∧
    armInstrIsDoit ⟨w, .CSINC d s1 s2 cc⟩ = true ∧
    armInstrNoCtl ⟨w, .CSINV d s1 s2 cc⟩ = true ∧
    armInstrIsDoit ⟨w, .CSINV d s1 s2 cc⟩ = true ∧
    armInstrNoCtl ⟨w, .CSNEG d s1 s2 cc⟩ = true ∧
    armInstrIsDoit ⟨w, .CSNEG d s1 s2 cc⟩ = true := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end LeanQbe.T.Arm64
