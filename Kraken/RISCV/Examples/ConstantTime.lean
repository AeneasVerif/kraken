module

public import Kraken.RISCV.CT
public import Kraken.RISCV.CTByteSem
public import Kraken.RISCV.Encode
import Kraken.RISCV.Parser
public import Kraken.RISCV.Sep

/-!
# Constant-Time RISC-V Verification Examples (`Examples.RISCV.ConstantTime`)

Audit-ready single-copy constant-time + functional correctness proofs directly on
`Kraken.RISCV.CT` and `Kraken.RISCV.CTByteSem` (following Conoly, Erbsen, Chlipala, PLDI 2025,
`ct.pdf`), using absorbing-exit `IsConstantTimeAt` / `ByteIsConstantTimeAt` and total operational
noninterference (`noninterference_operational_total`), each paired with an explicit non-degeneracy
witness `∃ sec₁ sec₂, sec₁ ≠ sec₂ ∧ valid pub sec₁ ∧ valid pub sec₂`:
1. **`ctSelect` (`ct_select_constant_time`)**: branchless conditional select
   `mask = -bit; (a & mask) | (b & ~mask)`, valid for all 32-bit `(cond, a, b)` under any
   `CtProfile`, with leakage depending solely on the static code layout.
2. **`ctSwap` (`ct_swap_constant_time`, `ct.pdf` §3.1.1)**: swapping `*pa` and `*pb` in memory,
   with frame predicate `R` quantified inside `Sec` (so distinct secret ambient heaps emit the
   exact same trace!) and leakage depending solely on public addresses `(pa, pb)`.
3. **`ctMemequal` (`ct_memequal_constant_time`, `ct.pdf` §8.1)**: constant-time byte-buffer
   comparison loop returning `a0 = if xs == ys then 1#32 else 0#32` with memory preserved and
   leakage depending solely on public `(xPtr, yPtr, n)`.
4. **Byte-level `ByteIsConstantTimeAt` examples**:
   - `ctSelectImg` (`ct_select_bytes_constant_time`): `ctSelect` assembled to 24 bytes via
     `encode32 .RV32`, verified via `byteStepCT_of_fetch32` + `noninterference_operational_total`.
   - `mixedRvcImg` (`mixed_rvc_bytes_constant_time`): mixed RV32C (16-bit) + RV32I (32-bit)
     machine-code snippet returning to public `ra`, verified via `byteStepCT_of_fetch16` and
     `byteStepCT_of_fetch32` + `noninterference_operational_total`.

All headline theorems are guarded strictly `<= std3` (`propext`, `Classical.choice`, `Quot.sound`).
-/

set_option autoImplicit false

open Kraken (WellFormedLayout)
open Kraken.RISCV
open Kraken.RISCV.CT
open Kraken.RISCV.Parser

public section

namespace Examples.RISCV.ConstantTime

private theorem exit_nil_of_last_instr {p : Program} [l : WellFormedLayout p] {i : Instr}
    (hne : 0 < p.length) (hlast : p[p.length - 1]? = some (.instr i)) :
    p.toExecutable.directivesAtAddress (p.toExecutable.addrOf p.length) = [] :=
  directivesAtAddress_addrOf_length hne (by
    unfold Kraken.Layout.size; rw [hlast]; exact l.instrSize_pos (p.length - 1))

/-! ## 1. Branchless Constant-Time Select (`ct_select_constant_time`) -/

/-- Branchless constant-time conditional select (`a0 = if cond ≠ 0 then a else b`):
computes `bit = (0 <u cond)`, `mask = -bit`, `(a & mask) | (b & ~mask)` using only base
`Zkt` data-independent instructions (zero branches, zero memory accesses). -/
def ctSelect : Program := ⸨prog|
  sltu t0, zero, a0
  sub  t0, zero, t0
  and  t1, a1, t0
  xori t2, t0, -1
  and  t2, a2, t2
  or   a0, t1, t2⸩

/-- Public leakage trace of `ctSelect`: purely the 6 static instruction fetch addresses. -/
def ctSelectLeak (exe : Executable) : LeakTrace 32 :=
  [ .execPc (exe.addrOf 0),
    .execPc (exe.addrOf 1),
    .execPc (exe.addrOf 2),
    .execPc (exe.addrOf 3),
    .execPc (exe.addrOf 4),
    .execPc (exe.addrOf 5) ]

private theorem ctSelect_arith (cond a b : BitVec 32) :
    let bit : BitVec 32 := if (0#32).ult cond then 1#32 else 0#32
    let mask : BitVec 32 := 0#32 - bit
    let negMask : BitVec 32 := mask ^^^ BitVec.setWidth 32 (Int64.toBitVec (-1))
    (a &&& mask) ||| (b &&& negMask) = if cond != 0#32 then a else b := by
  by_cases h0 : cond = 0#32
  · subst h0
    have hult : (0#32).ult 0#32 = false := by decide
    have hbne : (0#32 != 0#32) = false := by decide
    have hm : (0#32 - 0#32 : BitVec 32) = 0#32 := by decide
    have hnm : (0#32 ^^^ BitVec.setWidth 32 (Int64.toBitVec (-1)) : BitVec 32) =
        BitVec.allOnes 32 := by decide
    simp only [hult, hbne, Bool.false_eq_true, ↓reduceIte, hm, hnm,
      BitVec.and_zero, BitVec.and_allOnes, BitVec.zero_or]
  · have hpos : 0 < cond.toNat := by
      rcases Nat.eq_zero_or_pos cond.toNat with hz | hp
      · exact absurd (BitVec.eq_of_toNat_eq hz) h0
      · exact hp
    have hult : (0#32).ult cond = true := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.zero_mod, decide_eq_true_eq]
      exact hpos
    have hbne : (cond != 0#32) = true := bne_iff_ne.mpr h0
    have hm : (0#32 - 1#32 : BitVec 32) = BitVec.allOnes 32 := by decide
    have hnm : (BitVec.allOnes 32 ^^^ BitVec.setWidth 32 (Int64.toBitVec (-1)) : BitVec 32) =
        0#32 := by decide
    simp only [hult, hbne, ↓reduceIte, hm, hnm,
      BitVec.and_allOnes, BitVec.and_zero, BitVec.or_zero]

/-- **Single-Copy Constant-Time Proof for `ctSelect` (`ct_select_constant_time`, `<= std3`):**
holds for ALL secret `(cond, a, b)` and ANY timing profile `prof`, reaching absorbing exit
`addrOf ctSelect.length` with zero dependence of leakage on secret state. -/
theorem ct_select_constant_time [l : WellFormedLayout ctSelect] (prof : CtProfile) :
    IsConstantTimeAt (Pub := Unit) (Sec := MachineData 32) .rv32im prof ctSelect.toExecutable
      (fun _ => ctSelect.toExecutable.addrOf ctSelect.length)
      (fun _ s => ⟨s, ctSelect.toExecutable.addrOf 0⟩)
      (fun _ _ => True)
      (fun _ s ms' =>
        ms'.data.regs.X10 = (if s.regs.X10 != 0#32 then s.regs.X11 else s.regs.X12) ∧
        ms'.data.dmem = s.dmem) := by
  refine ⟨fun _ => ctSelectLeak ctSelect.toExecutable,
    HasPubLeakAt.of_nil (fun _ => exit_nil_of_last_instr (by decide) rfl) fun _ s _ => ?_⟩
  rcases s with ⟨⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16,
    x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31⟩, dm⟩
  refine stepCT_at_instr .rv32im prof (k := 0) rfl ?_
  dsimp only [Instr.interp, Operation.interp, MachineData.setReg, Kraken.Effects.All,
    RegFile.get, RegFile.set, Instr.leakEvents, Operation.leakEvents, Operation.ctClass,
    List.nil_append]
  refine stepCT_at_instr .rv32im prof (k := 1) rfl ?_
  dsimp only [Instr.interp, Operation.interp, MachineData.setReg, Kraken.Effects.All,
    RegFile.get, RegFile.set, Instr.leakEvents, Operation.leakEvents, Operation.ctClass,
    List.cons_append, List.nil_append]
  refine stepCT_at_instr .rv32im prof (k := 2) rfl ?_
  dsimp only [Instr.interp, Operation.interp, MachineData.setReg, Kraken.Effects.All,
    RegFile.get, RegFile.set, Instr.leakEvents, Operation.leakEvents, Operation.ctClass,
    List.cons_append, List.nil_append]
  refine stepCT_at_instr .rv32im prof (k := 3) rfl ?_
  dsimp only [Instr.interp, Operation.interp, MachineData.setReg, Kraken.Effects.All,
    RegFile.get, RegFile.set, ConstExpr.interp!, Instr.leakEvents, Operation.leakEvents,
    Operation.ctClass, List.cons_append, List.nil_append]
  refine stepCT_at_instr .rv32im prof (k := 4) rfl ?_
  dsimp only [Instr.interp, Operation.interp, MachineData.setReg, Kraken.Effects.All,
    RegFile.get, RegFile.set, Instr.leakEvents, Operation.leakEvents, Operation.ctClass,
    List.cons_append, List.nil_append]
  refine stepCT_at_instr .rv32im prof (k := 5) rfl ?_
  dsimp only [Instr.interp, Operation.interp, MachineData.setReg, Kraken.Effects.All,
    RegFile.get, RegFile.set, Instr.leakEvents, Operation.leakEvents, Operation.ctClass,
    List.cons_append, List.nil_append]
  exact Eventually.done _ ⟨rfl, ⟨ctSelect_arith x10 x11 x12, rfl⟩, rfl⟩

/-- **Total Operational Noninterference for `ctSelect` (`ct_select_noninterference`, `<= std3`):**
both secret inputs terminate via `StepsCT` at `addrOf ctSelect.length`, produce the selected value,
and emit identical final leakage traces (`st₁'.leak = st₂'.leak`). -/
theorem ct_select_noninterference [WellFormedLayout ctSelect] (prof : CtProfile)
    (s₁ s₂ : MachineData 32) (k₀ : LeakTrace 32 := []) :
    let exe := ctSelect.toExecutable
    let exit := exe.addrOf ctSelect.length
    (∃ st₁', StepsCT .rv32im prof exe ⟨⟨s₁, exe.addrOf 0⟩, k₀⟩ st₁' ∧ st₁'.ms.pc = exit) ∧
    (∃ st₂', StepsCT .rv32im prof exe ⟨⟨s₂, exe.addrOf 0⟩, k₀⟩ st₂' ∧ st₂'.ms.pc = exit) ∧
    (∀ st₁' st₂',
      StepsCT .rv32im prof exe ⟨⟨s₁, exe.addrOf 0⟩, k₀⟩ st₁' → st₁'.ms.pc = exit →
      StepsCT .rv32im prof exe ⟨⟨s₂, exe.addrOf 0⟩, k₀⟩ st₂' → st₂'.ms.pc = exit →
      st₁'.leak = st₂'.leak ∧
      (st₁'.ms.data.regs.X10 = (if s₁.regs.X10 != 0#32 then s₁.regs.X11 else s₁.regs.X12) ∧
       st₁'.ms.data.dmem = s₁.dmem) ∧
      (st₂'.ms.data.regs.X10 = (if s₂.regs.X10 != 0#32 then s₂.regs.X11 else s₂.regs.X12) ∧
       st₂'.ms.data.dmem = s₂.dmem)) :=
  (ct_select_constant_time prof).noninterference_operational_total (pub := ())
    (sec₁ := s₁) (sec₂ := s₂) trivial trivial k₀

/-- Explicit non-degeneracy witness for `ctSelect`: two distinct valid secrets with opposing
selector bits (`cond = 0` vs `cond = 1`) terminate via `StepsCT` at `addrOf ctSelect.length` with
**identical final leakage traces** yet **distinct observable final outputs** (`a0 = b = 2#32` vs
`a0 = a = 1#32`). -/
theorem ct_select_nondegenerate [WellFormedLayout ctSelect] (prof : CtProfile) :
    let exe := ctSelect.toExecutable
    let exit := exe.addrOf ctSelect.length
    ∃ sec₁ sec₂ : MachineData 32,
      sec₁ ≠ sec₂ ∧
      ∃ st₁' st₂' : MachineStateCT 32,
        StepsCT .rv32im prof exe ⟨⟨sec₁, exe.addrOf 0⟩, []⟩ st₁' ∧ st₁'.ms.pc = exit ∧
        StepsCT .rv32im prof exe ⟨⟨sec₂, exe.addrOf 0⟩, []⟩ st₂' ∧ st₂'.ms.pc = exit ∧
        st₁'.leak = st₂'.leak ∧
        st₁'.ms.data.regs.X10 = 2#32 ∧
        st₂'.ms.data.regs.X10 = 1#32 ∧
        st₁'.ms.data.regs.X10 ≠ st₂'.ms.data.regs.X10 := by
  intro exe exit
  let sec₁ : MachineData 32 := { regs := { X10 := 0#32, X11 := 1#32, X12 := 2#32 } }
  let sec₂ : MachineData 32 := { regs := { X10 := 1#32, X11 := 1#32, X12 := 2#32 } }
  have hne : sec₁ ≠ sec₂ := fun h =>
    absurd (congrArg (fun s : MachineData 32 => s.regs.X10) h) (by decide)
  obtain ⟨⟨st₁', hs₁, hpc₁⟩, ⟨st₂', hs₂, hpc₂⟩, hni⟩ :=
    ct_select_noninterference prof sec₁ sec₂ []
  obtain ⟨hleak, ⟨hout₁, _⟩, ⟨hout₂, _⟩⟩ := hni st₁' st₂' hs₁ hpc₁ hs₂ hpc₂
  have hval₁ : st₁'.ms.data.regs.X10 = 2#32 := hout₁
  have hval₂ : st₂'.ms.data.regs.X10 = 1#32 := hout₂
  refine ⟨sec₁, sec₂, hne, st₁', st₂', hs₁, hpc₁, hs₂, hpc₂, hleak, hval₁, hval₂, ?_⟩
  rw [hval₁, hval₂]
  decide

/-! ## 2. Constant-Time Memory Swap (`ct_swap_constant_time`, `ct.pdf` §3.1.1) -/

/-- In-memory swap `swap(uint32_t *pa, uint32_t *pb)`, `a0 = pa`, `a1 = pb` (`ct.pdf` §3.1.1). -/
def ctSwap : Program := ⸨prog|
  lw t0, 0(a0)
  lw t1, 0(a1)
  sw t1, 0(a0)
  sw t0, 0(a1)⸩

/-- Public leakage trace of `ctSwap`: depends solely on public addresses `(pa, pb)`. -/
def ctSwapLeak (exe : Executable) (pa pb : BitVec 32) : LeakTrace 32 :=
  [ .execPc (exe.addrOf 0), .load pa .W32,
    .execPc (exe.addrOf 1), .load pb .W32,
    .execPc (exe.addrOf 2), .store pa .W32,
    .execPc (exe.addrOf 3), .store pb .W32 ]

private theorem bitvec32_ofInt_ofBytes_u32 (v : UInt32) :
    BitVec.ofInt 32 (Int.ofBytes v.toBytes) = v.toBitVec :=
  BitVec.ofInt_ofBytes_toBytes 32 4 rfl v.toBitVec

/-- **Single-Copy Constant-Time Proof for `ctSwap` (`ct_swap_constant_time`, `ct.pdf` §3.1.1,
`<= std3`):**
swaps `*pa` and `*pb` in separation-logic memory while leaking ONLY `(pa, pb)` — completely
independent of the secret stored words `(v1, v2)`, the secret frame predicate `R` (quantified
inside `Sec`!), and all other registers. -/
theorem ct_swap_constant_time [l : WellFormedLayout ctSwap] (prof : CtProfile) :
    IsConstantTimeAt
      (Pub := BitVec 32 × BitVec 32)
      (Sec := UInt32 × UInt32 × (Mem 32 → Prop) × MachineData 32)
      .rv32im prof ctSwap.toExecutable
      (fun _ => ctSwap.toExecutable.addrOf ctSwap.length)
      (fun (pa, pb) (_, _, _, s) =>
        ⟨{ s with regs := (s.regs.set .a0 pa).set .a1 pb }, ctSwap.toExecutable.addrOf 0⟩)
      (fun (pa, pb) (v1, v2, R, s) =>
        isAligned .W32 pa = true ∧
        isAligned .W32 pb = true ∧
        (s.dmem =⋆ Eq (v1.At pa) ⋆ Eq (v2.At pb) ⋆ R))
      (fun (pa, pb) (v1, v2, R, _) ms' =>
        ms'.data.dmem =⋆ Eq (v2.At pa) ⋆ Eq (v1.At pb) ⋆ R) := by
  refine ⟨fun (pa, pb) => ctSwapLeak ctSwap.toExecutable pa pb,
    HasPubLeakAt.of_nil (fun _ => exit_nil_of_last_instr (by decide) rfl)
      fun (pa, pb) (v1, v2, R, s) ⟨hpa, hpb, hmem⟩ => ?_⟩
  rcases s with ⟨⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16,
    x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31⟩, dm⟩
  dsimp only [RegFile.set] at hmem ⊢
  have hadd0 : ∀ a : BitVec 32, a + BitVec.setWidth 32 (Int64.toBitVec 0) = a := fun a => by
    change a + 0#32 = a; exact BitVec.add_zero a
  have hmem_pa : dm =⋆ Eq (v1.toBytes.At pa) ⋆ (Eq (v2.At pb) ⋆ R) := by
    rw [Std.ExtHashMap.sep_assoc] at hmem; exact hmem
  have hmem_pb : dm =⋆ Eq (v2.toBytes.At pb) ⋆ (Eq (v1.At pa) ⋆ R) := by
    rw [Std.ExtHashMap.sep_comm (Eq (v1.At pa)) (Eq (v2.At pb)), Std.ExtHashMap.sep_assoc] at hmem
    exact hmem
  -- Step 0: lw t0, 0(a0)
  refine stepCT_at_instr .rv32im prof (k := 0) rfl ?_
  dsimp only [Instr.interp, Operation.interp, MemExpr.eval, ConstExpr.interp!,
    RegFile.get, RegFile.set, Instr.leakEvents, Operation.leakEvents, Operation.ctClass,
    List.nil_append, Kraken.Effects.All]
  rw [hadd0 pa]
  rw [load_sep32 _ pa .W32 _ v1.toBytes (Eq (v2.At pb) ⋆ R) hmem_pa (UInt32.toBytes_length v1) hpa]
  simp only [Kraken.Effects.All_require_read_access, MachineData.setReg, RegFile.set,
    bitvec32_ofInt_ofBytes_u32, BitVec.signExtend_eq]
  -- Step 1: lw t1, 0(a1)
  refine stepCT_at_instr .rv32im prof (k := 1) rfl ?_
  dsimp only [Instr.interp, Operation.interp, MemExpr.eval, ConstExpr.interp!,
    RegFile.get, RegFile.set, Instr.leakEvents, Operation.leakEvents, Operation.ctClass,
    List.cons_append, List.nil_append, Kraken.Effects.All]
  rw [hadd0 pb]
  rw [load_sep32 _ pb .W32 _ v2.toBytes (Eq (v1.At pa) ⋆ R) hmem_pb (UInt32.toBytes_length v2) hpb]
  simp only [Kraken.Effects.All_require_read_access, MachineData.setReg, RegFile.set,
    bitvec32_ofInt_ofBytes_u32, BitVec.signExtend_eq]
  -- Step 2: sw t1, 0(a0)
  refine stepCT_at_instr .rv32im prof (k := 2) rfl ?_
  dsimp only [Instr.interp, Operation.interp, MemExpr.eval, ConstExpr.interp!,
    RegFile.get, RegFile.set, Instr.leakEvents, Operation.leakEvents, Operation.ctClass,
    List.cons_append, List.nil_append, Kraken.Effects.All]
  rw [hadd0 pa]
  rw [store_sep32 _ pa .W32 _ _ v1.toBytes (Eq (v2.At pb) ⋆ R) hmem_pa
    (UInt32.toBytes_length v1) hpa]
  simp only [Kraken.Effects.All_require_write_access]
  let dm1 := Mem.storeInt dm pa 4 (BitVec.setWidth 32 v2.toBitVec).toInt
  have hmem1 : dm1 =⋆ Eq (v2.At pa) ⋆ (Eq (v2.At pb) ⋆ R) := by
    have h1 := Mem.storeInt_sep pa 4 v1.toBytes (Eq (v2.At pb) ⋆ R) dm
      ⟨hmem_pa, UInt32.toBytes_length v1⟩ (BitVec.setWidth 32 v2.toBitVec).toInt
    simpa [dm1, UInt32.At, UInt32.toBytes, BitVec.setWidth_eq] using h1
  have hmem1_pb : dm1 =⋆ Eq (v2.toBytes.At pb) ⋆ (Eq (v2.At pa) ⋆ R) := by
    rw [Std.ExtHashMap.sep_comm_l] at hmem1; exact hmem1
  -- Step 3: sw t0, 0(a1)
  refine stepCT_at_instr .rv32im prof (k := 3) rfl ?_
  dsimp only [Instr.interp, Operation.interp, MemExpr.eval, ConstExpr.interp!,
    RegFile.get, RegFile.set, Instr.leakEvents, Operation.leakEvents, Operation.ctClass,
    List.cons_append, List.nil_append, Kraken.Effects.All]
  rw [hadd0 pb]
  rw [store_sep32 _ pb .W32 _ _ v2.toBytes (Eq (v2.At pa) ⋆ R) hmem1_pb
    (UInt32.toBytes_length v2) hpb]
  simp only [Kraken.Effects.All_require_write_access]
  have hmem2 : (Mem.storeInt dm1 pb 4 (BitVec.setWidth 32 v1.toBitVec).toInt) =⋆
      Eq (v1.At pb) ⋆ (Eq (v2.At pa) ⋆ R) := by
    have h2 := Mem.storeInt_sep pb 4 v2.toBytes (Eq (v2.At pa) ⋆ R) dm1
      ⟨hmem1_pb, UInt32.toBytes_length v2⟩ (BitVec.setWidth 32 v1.toBitVec).toInt
    simpa [UInt32.At, UInt32.toBytes, BitVec.setWidth_eq] using h2
  have hmem2_final :
      (Mem.storeInt dm1 pb 4 (BitVec.setWidth 32 v1.toBitVec).toInt) =⋆
      Eq (v2.At pa) ⋆ Eq (v1.At pb) ⋆ R := by
    rw [Std.ExtHashMap.sep_comm_l, ← Std.ExtHashMap.sep_assoc] at hmem2; exact hmem2
  exact Eventually.done _ ⟨rfl, hmem2_final, rfl⟩

/-- **Total Operational Noninterference for `ctSwap` (`ct_swap_noninterference`, `<= std3`):**
holds across distinct secret words `(v1, v2)` vs `(w1, w2)` AND distinct secret ambient frames
`R₁` vs `R₂`! -/
theorem ct_swap_noninterference [WellFormedLayout ctSwap] (prof : CtProfile)
    (pa pb : BitVec 32)
    (v1 v2 w1 w2 : UInt32) (R₁ R₂ : Mem 32 → Prop) (s₁ s₂ : MachineData 32)
    (hpa : isAligned .W32 pa = true) (hpb : isAligned .W32 pb = true)
    (hm₁ : s₁.dmem =⋆ Eq (v1.At pa) ⋆ Eq (v2.At pb) ⋆ R₁)
    (hm₂ : s₂.dmem =⋆ Eq (w1.At pa) ⋆ Eq (w2.At pb) ⋆ R₂)
    (k₀ : LeakTrace 32 := []) :
    let exe := ctSwap.toExecutable
    let exit := exe.addrOf ctSwap.length
    let init₁ : MachineState 32 :=
      ⟨{ s₁ with regs := (s₁.regs.set .a0 pa).set .a1 pb }, exe.addrOf 0⟩
    let init₂ : MachineState 32 :=
      ⟨{ s₂ with regs := (s₂.regs.set .a0 pa).set .a1 pb }, exe.addrOf 0⟩
    (∃ st₁', StepsCT .rv32im prof exe ⟨init₁, k₀⟩ st₁' ∧ st₁'.ms.pc = exit) ∧
    (∃ st₂', StepsCT .rv32im prof exe ⟨init₂, k₀⟩ st₂' ∧ st₂'.ms.pc = exit) ∧
    (∀ st₁' st₂',
      StepsCT .rv32im prof exe ⟨init₁, k₀⟩ st₁' → st₁'.ms.pc = exit →
      StepsCT .rv32im prof exe ⟨init₂, k₀⟩ st₂' → st₂'.ms.pc = exit →
      st₁'.leak = st₂'.leak ∧
      (st₁'.ms.data.dmem =⋆ Eq (v2.At pa) ⋆ Eq (v1.At pb) ⋆ R₁) ∧
      (st₂'.ms.data.dmem =⋆ Eq (w2.At pa) ⋆ Eq (w1.At pb) ⋆ R₂)) :=
  (ct_swap_constant_time prof).noninterference_operational_total
    (pub := (pa, pb)) (sec₁ := (v1, v2, R₁, s₁)) (sec₂ := (w1, w2, R₂, s₂))
    ⟨hpa, hpb, hm₁⟩ ⟨hpa, hpb, hm₂⟩ k₀

/-- Explicit non-degeneracy witness for `ctSwap` at public `(0x1000#32, 0x1004#32)`. -/
theorem ct_swap_nondegenerate :
    let pub : BitVec 32 × BitVec 32 := (0x1000#32, 0x1004#32)
    let valid (p : BitVec 32 × BitVec 32)
        (sec : UInt32 × UInt32 × (Mem 32 → Prop) × MachineData 32) : Prop :=
      isAligned .W32 p.1 = true ∧ isAligned .W32 p.2 = true ∧
      (sec.2.2.2.dmem =⋆ Eq (sec.1.At p.1) ⋆ Eq (sec.2.1.At p.2) ⋆ sec.2.2.1)
    ∃ sec₁ sec₂, sec₁ ≠ sec₂ ∧ valid pub sec₁ ∧ valid pub sec₂ := by
  have hmk : ∀ (u v : UInt32),
      ((u.toBytes ++ v.toBytes).At 0x1000#32) =⋆
        Eq (u.At 0x1000#32) ⋆ Eq (v.At 0x1004#32) ⋆ Std.ExtHashMap.emp := by
    intro u v
    rw [Std.ExtHashMap.sep_emp]
    have hlen : u.toBytes.length + v.toBytes.length ≤ 2 ^ 32 := by
      rw [UInt32.toBytes_length, UInt32.toBytes_length]; decide
    have hsep := Mem.At_append_sep u.toBytes v.toBytes 0x1000#32 hlen
    have haddr : 0x1000#32 + BitVec.ofNat 32 u.toBytes.length = 0x1004#32 := by
      rw [UInt32.toBytes_length]; decide
    rw [haddr] at hsep
    exact (congrFun hsep _).mp rfl
  let s₁ : MachineData 32 := { dmem := ((1 : UInt32).toBytes ++ (2 : UInt32).toBytes).At 0x1000#32 }
  let s₂ : MachineData 32 := { dmem := ((3 : UInt32).toBytes ++ (4 : UInt32).toBytes).At 0x1000#32 }
  refine ⟨(1, 2, Std.ExtHashMap.emp, s₁), (3, 4, Std.ExtHashMap.emp, s₂), ?_,
    ⟨by decide, by decide, hmk 1 2⟩, ⟨by decide, by decide, hmk 3 4⟩⟩
  intro h
  have h1 := congrArg Prod.fst h
  exact absurd h1 (by decide)

/-! ## 3. Constant-Time Byte-Buffer Comparison (`ct_memequal_constant_time`, `ct.pdf` §8.1) -/

/-- Constant-time byte-buffer comparison `memequal(xPtr, yPtr, n) ~> (xs == ys ? 1 : 0)`
(`ct.pdf` §8.1), with `a0 = xPtr`, `a1 = yPtr`, `a2 = n`, returning `a0 ∈ {0, 1}`. -/
def ctMemequal : Program := ⸨prog|
  addi  t0, zero, 0
  beq   a2, zero, done
loop:
  lbu   t1, 0(a0)
  lbu   t2, 0(a1)
  xor   t1, t1, t2
  or    t0, t0, t1
  addi  a0, a0, 1
  addi  a1, a1, 1
  addi  a2, a2, -1
  bne   a2, zero, loop
done:
  sltiu a0, t0, 1⸩

/-- Leakage events emitted by a single iteration of the `ctMemequal` loop at pointers `(xp, yp)`
with `cont` indicating whether the loop continues (`rem > 1`). -/
def memequalIterLeak (exe : Executable) (xp yp : BitVec 32) (cont : Bool) : LeakTrace 32 :=
  [ .execPc (exe.addrOf 3), .load xp .W8,
    .execPc (exe.addrOf 4), .load yp .W8,
    .execPc (exe.addrOf 5),
    .execPc (exe.addrOf 6),
    .execPc (exe.addrOf 7),
    .execPc (exe.addrOf 8),
    .execPc (exe.addrOf 9),
    .execPc (exe.addrOf 10), .branch cont ]

/-- Leakage trace of `rem` remaining iterations of `ctMemequal` starting at `(xp, yp)`. -/
def memequalLoopLeak (exe : Executable) (xp yp : BitVec 32) : Nat → LeakTrace 32
  | 0 => []
  | 1 => memequalIterLeak exe xp yp false
  | rem + 2 =>
    memequalIterLeak exe xp yp true ++
      memequalLoopLeak exe (xp + 1#32) (yp + 1#32) (rem + 1)

/-- Full public leakage predictor for `ctMemequal`: depends ONLY on public `(xPtr, yPtr, n)`,
with ZERO dependence on secret buffer contents `xs, ys`. -/
def memequalLeak (exe : Executable) (xPtr yPtr : BitVec 32) (n : Nat) : LeakTrace 32 :=
  [ .execPc (exe.addrOf 0),
    .execPc (exe.addrOf 1), .branch (n == 0) ] ++
  memequalLoopLeak exe xPtr yPtr n ++
  [ .execPc (exe.addrOf 12) ]

/-! ### Separation-Logic Byte-Slice & Bitwise Helpers for `ctMemequal` -/

private theorem sep_byte_at {m : Mem 32} {ptr : BitVec 32} {bs : List UInt8}
    {R : Mem 32 → Prop} (hmem : m =⋆ Eq (bs.At ptr) ⋆ R) (hlen : bs.length < 2 ^ 32)
    {i : Nat} (hi : i < bs.length) :
    ∃ R', m =⋆ Eq ([bs[i]].At (ptr + BitVec.ofNat 32 i)) ⋆ R' := by
  have hsplit : bs = bs.take i ++ ([bs[i]] ++ bs.drop (i + 1)) := by
    have h1 := List.take_append_drop i bs
    have h2 : bs.drop i = bs[i] :: bs.drop (i + 1) := List.drop_eq_getElem_cons hi
    rw [h2] at h1
    exact h1.symm
  have htake : (bs.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
  have hdrop : (bs.drop (i + 1)).length = bs.length - (i + 1) := List.length_drop
  have hlen1 : (bs.take i).length + ([bs[i]] ++ bs.drop (i + 1)).length ≤ 2 ^ 32 := by
    simp [htake]; omega
  have hlen2 : ([bs[i]] : List UInt8).length + (bs.drop (i + 1)).length ≤ 2 ^ 32 := by
    simp [hdrop]; omega
  rw [hsplit, Mem.At_append_sep _ _ ptr hlen1, htake,
    Mem.At_append_sep [bs[i]] (bs.drop (i + 1)) (ptr + BitVec.ofNat 32 i) hlen2] at hmem
  rw [Std.ExtHashMap.sep_assoc, Std.ExtHashMap.sep_comm_l, Std.ExtHashMap.sep_assoc] at hmem
  exact ⟨_, hmem⟩

private theorem ofInt8_ofBytes_singleton (b : UInt8) :
    BitVec.ofInt 8 (Int.ofBytes [b]) = b.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  change ((0 * 256 + (b.toNat : Int)) % (2 ^ 8 : Nat)).toNat = b.toNat
  have hlt : b.toNat < 256 := b.toBitVec.isLt
  omega

private theorem or_xor_eq_zero_iff (acc : BitVec 32) (x y : UInt8) :
    (acc ||| (x.toBitVec.zeroExtend 32 ^^^ y.toBitVec.zeroExtend 32)) = 0#32 ↔
      acc = 0#32 ∧ x = y := by
  constructor
  · intro h
    have hacc : acc = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hbi := congrArg (fun v => v.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero] at hbi
      have h1 : acc.getLsbD i = false := by
        cases hc : acc.getLsbD i <;> simp_all
      simpa [BitVec.getLsbD_zero] using h1
    have hxy : x.toBitVec.zeroExtend 32 ^^^ y.toBitVec.zeroExtend 32 = 0#32 := by
      simpa [hacc, BitVec.zero_or] using h
    have heq32 : x.toBitVec.zeroExtend 32 = y.toBitVec.zeroExtend 32 := by
      have h2 := congrArg (· ^^^ y.toBitVec.zeroExtend 32) hxy
      simpa [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, BitVec.zero_xor] using h2
    have hxEq : x = y := by
      apply UInt8.eq_of_toBitVec_eq
      have h8 := congrArg (BitVec.setWidth 8) heq32
      simp only [BitVec.zeroExtend,
        BitVec.setWidth_setWidth_of_le x.toBitVec (by decide : 8 ≤ 32),
        BitVec.setWidth_setWidth_of_le y.toBitVec (by decide : 8 ≤ 32)] at h8
      exact h8
    exact ⟨hacc, hxEq⟩
  · rintro ⟨rfl, rfl⟩
    simp [BitVec.xor_self]

private theorem ult_one_eq_beq_zero (acc : BitVec 32) :
    acc.ult 1#32 = (acc == 0#32) := by
  cases h : (acc == 0#32) with
  | true =>
    have h0 : acc = 0#32 := beq_iff_eq.mp h
    subst h0
    decide
  | false =>
    have hne : acc ≠ 0#32 := fun heq => by rw [beq_iff_eq.mpr heq] at h; cases h
    have hpos : 0 < acc.toNat := by
      rcases Nat.eq_zero_or_pos acc.toNat with hz | hp
      · exact absurd (BitVec.eq_of_toNat_eq hz) hne
      · exact hp
    simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 32),
      decide_eq_false_iff_not]
    omega

private theorem memequalLoopLeak_one (exe : Executable) (xp yp : BitVec 32) :
    memequalLoopLeak exe xp yp 1 = memequalIterLeak exe xp yp false := rfl

private theorem memequalLoopLeak_gt_one (exe : Executable) (xp yp : BitVec 32) {rem : Nat}
    (h : 1 < rem) :
    memequalLoopLeak exe xp yp rem =
      memequalIterLeak exe xp yp true ++
        memequalLoopLeak exe (xp + 1#32) (yp + 1#32) (rem - 1) := by
  match rem, h with
  | _ + 2, _ => rfl

/-- **Single-Copy Constant-Time Proof for `ctMemequal` (`ct_memequal_constant_time`,
`ct.pdf` §8.1, `<= std3`):**
compares two `n`-byte buffers `xs, ys` mapped at `xPtr, yPtr` (`n < 2^32`, disjoint or
overlapping), returning `a0 = if xs == ys then 1#32 else 0#32` with data memory unchanged, while
emitting `memequalLeak exe xPtr yPtr n` — completely independent of the secret buffer contents
`xs, ys` under ANY timing profile `prof`. -/
theorem ct_memequal_constant_time [l : WellFormedLayout ctMemequal] (prof : CtProfile) :
    IsConstantTimeAt
      (Pub := BitVec 32 × BitVec 32 × Nat)
      (Sec := List UInt8 × List UInt8 × (Mem 32 → Prop) × (Mem 32 → Prop) × MachineData 32)
      .rv32im prof ctMemequal.toExecutable
      (fun _ => ctMemequal.toExecutable.addrOf ctMemequal.length)
      (fun (xPtr, yPtr, n) (_, _, _, _, s) =>
        ⟨{ s with regs := ((s.regs.set .a0 xPtr).set .a1 yPtr).set .a2 (BitVec.ofNat 32 n) },
         ctMemequal.toExecutable.addrOf 0⟩)
      (fun (xPtr, yPtr, n) (xs, ys, Rx, Ry, s) =>
        n < 2 ^ 32 ∧ xs.length = n ∧ ys.length = n ∧
        (s.dmem =⋆ Eq (xs.At xPtr) ⋆ Rx) ∧
        (s.dmem =⋆ Eq (ys.At yPtr) ⋆ Ry))
      (fun _ (xs, ys, _, _, s) ms' =>
        ms'.data.regs.X10 = (if xs == ys then 1#32 else 0#32) ∧
        ms'.data.dmem = s.dmem) := by
  refine ⟨fun (xPtr, yPtr, n) => memequalLeak ctMemequal.toExecutable xPtr yPtr n,
    HasPubLeakAt.of_nil (fun _ => exit_nil_of_last_instr (by decide) rfl)
      fun (xPtr, yPtr, n) (xs, ys, Rx, Ry, s)
        ⟨hn_lt, hxs_len, hys_len, hxs, hys⟩ => ?_⟩
  rcases s with ⟨⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16,
    x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31⟩, dm0⟩
  dsimp only [RegFile.set] at hxs hys ⊢
  have hadd0 : ∀ a : BitVec 32, a + BitVec.setWidth 32 (Int64.toBitVec 0) = a := fun a => by
    change a + 0#32 = a; exact BitVec.add_zero a
  have hadd1 : ∀ a : BitVec 32, a + BitVec.setWidth 32 (Int64.toBitVec 1) = a + 1#32 :=
    fun _ => rfl
  have hneg1 : BitVec.setWidth 32 (Int64.toBitVec (-1)) = -1#32 := by decide
  have hsub1 : ∀ a : BitVec 32, a + BitVec.setWidth 32 (Int64.toBitVec (-1)) = a - 1#32 :=
    fun a => by rw [hneg1, BitVec.sub_eq_add_neg]
  have hlbl_loop : @Kraken.label! ctMemequal.toExecutable.labels "loop" =
      ctMemequal.toExecutable.addrOf 2 := by
    have hidx : ctMemequal.findIdx? (·.isLabel "loop") = some 2 := by decide
    exact Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf (p := ctMemequal) hidx)
  have hlbl_done : @Kraken.label! ctMemequal.toExecutable.labels "done" =
      ctMemequal.toExecutable.addrOf 11 := by
    have hidx : ctMemequal.findIdx? (·.isLabel "done") = some 11 := by decide
    exact Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf (p := ctMemequal) hidx)
  have haddr_loop : ctMemequal.toExecutable.addrOf 3 = ctMemequal.toExecutable.addrOf 2 :=
    addrOf_succ_of_label (k := 2) rfl
  have haddr_done : ctMemequal.toExecutable.addrOf 12 = ctMemequal.toExecutable.addrOf 11 :=
    addrOf_succ_of_label (k := 11) rfl
  -- Step 0: addi t0, zero, 0
  refine stepCT_at_instr .rv32im prof (k := 0) rfl ?_
  dsimp only [Instr.interp, Operation.interp, MachineData.setReg, ConstExpr.interp!,
    RegFile.get, RegFile.set, Instr.leakEvents, Operation.leakEvents, Operation.ctClass,
    List.nil_append, Kraken.Effects.All]
  -- Step 1: beq a2, zero, done
  refine stepCT_at_instr .rv32im prof (k := 1) rfl ?_
  dsimp only [Instr.interp, Operation.interp, ConstExpr.evalBranchTarget, ConstExpr.interp!,
    RegFile.get, RegFile.set, Instr.leakEvents, Operation.leakEvents, Operation.ctClass,
    Operation.isTaken, List.cons_append, List.nil_append, Kraken.Effects.All]
  by_cases hn0 : n = 0
  · subst hn0
    have hxs0 : xs = [] := List.eq_nil_of_length_eq_zero hxs_len
    have hys0 : ys = [] := List.eq_nil_of_length_eq_zero hys_len
    subst hxs0; subst hys0
    simp only [beq_self_eq_true, ↓reduceIte]
    rw [hlbl_done, ← haddr_done]
    refine stepCT_at_instr .rv32im prof (k := 12) rfl ?_
    dsimp only [Instr.interp, Operation.interp, MachineData.setReg, ConstExpr.interp!,
      RegFile.get, RegFile.set, Instr.leakEvents, Operation.leakEvents, Operation.ctClass,
      List.cons_append, List.nil_append, Kraken.Effects.All]
    refine Eventually.done _ ⟨rfl, ⟨?_, rfl⟩, ?_⟩
    · change (if (0#32 + BitVec.setWidth 32 (Int64.toBitVec 0)).ult
          (BitVec.setWidth 32 (Int64.toBitVec 1)) then 1#32 else 0#32) =
        (if ([] : List UInt8) == [] then 1#32 else 0#32)
      decide
    · unfold memequalLeak memequalLoopLeak
      rfl
  · have hbeq : (BitVec.ofNat 32 n == 0#32) = false := by
      cases h : (BitVec.ofNat 32 n == 0#32) with
      | false => rfl
      | true =>
        have heq := congrArg BitVec.toNat (beq_iff_eq.mp h)
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn_lt] at heq
        exact absurd heq hn0
    have hnat0 : (n == 0) = false := by
      cases h : (n == 0) with
      | false => rfl
      | true => exact absurd (beq_iff_eq.mp h) hn0
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    rw [← haddr_loop]
    refine tailrec_loop
      (onLoop := fun rem st =>
        0 < rem ∧ rem ≤ n ∧
        st.ms.pc = ctMemequal.toExecutable.addrOf 3 ∧
        st.ms.data.dmem = dm0 ∧
        st.ms.data.regs.X10 = xPtr + BitVec.ofNat 32 (n - rem) ∧
        st.ms.data.regs.X11 = yPtr + BitVec.ofNat 32 (n - rem) ∧
        st.ms.data.regs.X12 = BitVec.ofNat 32 rem ∧
        (st.ms.data.regs.X5 = 0#32 ↔
          ∀ j (hj : j < n - rem),
            xs[j]'(by omega) = ys[j]'(by omega)) ∧
        st.leak ++ memequalLoopLeak ctMemequal.toExecutable (xPtr + BitVec.ofNat 32 (n - rem))
            (yPtr + BitVec.ofNat 32 (n - rem)) rem =
          [ .execPc (ctMemequal.toExecutable.addrOf 0),
            .execPc (ctMemequal.toExecutable.addrOf 1), .branch false ] ++
            memequalLoopLeak ctMemequal.toExecutable xPtr yPtr n)
      (onExit := fun _ st =>
        st.ms.pc = ctMemequal.toExecutable.addrOf ctMemequal.length ∧
        st.ms.data.regs.X10 = (if xs == ys then 1#32 else 0#32) ∧
        st.ms.data.dmem = dm0 ∧
        st.leak = memequalLeak ctMemequal.toExecutable xPtr yPtr n)
      (· < ·) Nat.lt_wfRel.wf n ?_ ?_ (fun _ ⟨h1, h2, h3, h4⟩ => ⟨h1, ⟨h2, h3⟩, h4⟩)
    · refine ⟨by omega, Nat.le_refl n, rfl, rfl, ?_, ?_, rfl, ?_, ?_⟩
      · simp [Nat.sub_self, BitVec.add_zero]
      · simp [Nat.sub_self, BitVec.add_zero]
      · constructor
        · intro _ j hj; omega
        · intro _; change 0#32 + BitVec.setWidth 32 (Int64.toBitVec 0) = 0#32; decide
      · simp only [Nat.sub_self, BitVec.add_zero, List.cons_append, List.nil_append]
    · intro rem st ⟨hrem_pos, hrem_le, hpc, hdmem, hx10, hx11, hx12, hacc_inv, hleak_inv⟩
      rcases st with ⟨⟨⟨⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15, y16,
        y17, y18, y19, y20, y21, y22, y23, y24, y25, y26, y27, y28, y29, y30, y31⟩, dm⟩, stPc⟩,
        stLeak⟩
      dsimp only at hpc hdmem hx10 hx11 hx12 hacc_inv hleak_inv
      subst hpc
      subst hdmem
      have hi_lt : n - rem < n := by omega
      obtain ⟨Rx', hsep_x⟩ := sep_byte_at hxs (by omega) (i := n - rem) (by omega)
      obtain ⟨Ry', hsep_y⟩ := sep_byte_at hys (by omega) (i := n - rem) (by omega)
      let bx : UInt8 := xs[n - rem]'(by omega)
      let by_ : UInt8 := ys[n - rem]'(by omega)
      -- Step 3: lbu t1, 0(a0)
      refine stepCT_at_instr .rv32im prof (k := 3) rfl ?_
      dsimp only [Instr.interp, Operation.interp, MemExpr.eval, ConstExpr.interp!,
        RegFile.get, RegFile.set, Instr.leakEvents, Operation.leakEvents, Operation.ctClass,
        Kraken.Effects.All]
      rw [hx10, hadd0]
      rw [load_sep_byte _ _ _ [bx] Rx' hsep_x rfl]
      simp only [Kraken.Effects.All_require_read_access, MachineData.setReg, RegFile.set,
        ofInt8_ofBytes_singleton]
      -- Step 4: lbu t2, 0(a1)
      refine stepCT_at_instr .rv32im prof (k := 4) rfl ?_
      dsimp only [Instr.interp, Operation.interp, MemExpr.eval, ConstExpr.interp!,
        RegFile.get, RegFile.set, Instr.leakEvents, Operation.leakEvents, Operation.ctClass,
        Kraken.Effects.All]
      rw [hx11, hadd0]
      rw [load_sep_byte _ _ _ [by_] Ry' hsep_y rfl]
      simp only [Kraken.Effects.All_require_read_access, MachineData.setReg, RegFile.set,
        ofInt8_ofBytes_singleton]
      -- Step 5: xor t1, t1, t2
      refine stepCT_at_instr .rv32im prof (k := 5) rfl ?_
      dsimp only [Instr.interp, Operation.interp, MachineData.setReg,
        RegFile.get, RegFile.set, Instr.leakEvents, Operation.leakEvents, Operation.ctClass,
        Kraken.Effects.All]
      -- Step 6: or t0, t0, t1
      refine stepCT_at_instr .rv32im prof (k := 6) rfl ?_
      dsimp only [Instr.interp, Operation.interp, MachineData.setReg,
        RegFile.get, RegFile.set, Instr.leakEvents, Operation.leakEvents, Operation.ctClass,
        Kraken.Effects.All]
      -- Step 7: addi a0, a0, 1
      refine stepCT_at_instr .rv32im prof (k := 7) rfl ?_
      dsimp only [Instr.interp, Operation.interp, MachineData.setReg, ConstExpr.interp!,
        RegFile.get, RegFile.set, Instr.leakEvents, Operation.leakEvents, Operation.ctClass,
        Kraken.Effects.All]
      -- Step 8: addi a1, a1, 1
      refine stepCT_at_instr .rv32im prof (k := 8) rfl ?_
      dsimp only [Instr.interp, Operation.interp, MachineData.setReg, ConstExpr.interp!,
        RegFile.get, RegFile.set, Instr.leakEvents, Operation.leakEvents, Operation.ctClass,
        Kraken.Effects.All]
      -- Step 9: addi a2, a2, -1
      refine stepCT_at_instr .rv32im prof (k := 9) rfl ?_
      dsimp only [Instr.interp, Operation.interp, MachineData.setReg, ConstExpr.interp!,
        RegFile.get, RegFile.set, Instr.leakEvents, Operation.leakEvents, Operation.ctClass,
        Kraken.Effects.All]
      have hdec_a2 : y12 + BitVec.setWidth 32 (Int64.toBitVec (-1)) =
          BitVec.ofNat 32 (rem - 1) := by
        rw [hsub1, hx12]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega
      rw [hdec_a2]
      -- Step 10: bne a2, zero, loop
      refine stepCT_at_instr .rv32im prof (k := 10) rfl ?_
      dsimp only [Instr.interp, Operation.interp, ConstExpr.evalBranchTarget, ConstExpr.interp!,
        RegFile.get, RegFile.set, Instr.leakEvents, Operation.leakEvents, Operation.ctClass,
        Operation.isTaken, Kraken.Effects.All]
      have hacc_next :
          (y5 ||| (bx.toBitVec.zeroExtend 32 ^^^ by_.toBitVec.zeroExtend 32) = 0#32) ↔
            ∀ j (hj : j < n - (rem - 1)),
              xs[j]'(by omega) = ys[j]'(by omega) := by
        rw [or_xor_eq_zero_iff, hacc_inv]
        constructor
        · rintro ⟨hprev, hcur⟩ j hj
          by_cases hlt : j < n - rem
          · exact hprev j hlt
          · have hjEq : j = n - rem := by omega
            subst hjEq
            exact hcur
        · intro hall
          exact ⟨fun j hj => hall j (by omega), hall (n - rem) (by omega)⟩
      by_cases hrem1 : rem = 1
      · subst hrem1
        simp only [Nat.sub_self, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        rw [← haddr_done]
        -- Step 12: sltiu a0, t0, 1
        refine stepCT_at_instr .rv32im prof (k := 12) rfl ?_
        dsimp only [Instr.interp, Operation.interp, MachineData.setReg, ConstExpr.interp!,
          RegFile.get, RegFile.set, Instr.leakEvents, Operation.leakEvents, Operation.ctClass,
          Kraken.Effects.All]
        refine Eventually.done _ (.break ⟨rfl, ?_, rfl, ?_⟩)
        · dsimp only [Config.bits, Xlen.bits]
          have hult_eq : ∀ v : BitVec 32,
              v.ult (BitVec.setWidth 32 (Int64.toBitVec 1)) = (v == 0#32) :=
            fun v => ult_one_eq_beq_zero v
          have hxs_eq_ys :
              (y5 ||| (bx.toBitVec.zeroExtend 32 ^^^ by_.toBitVec.zeroExtend 32) == 0#32) =
                (xs == ys) := by
            cases hEq : (xs == ys) with
            | true =>
              have hlist : xs = ys := beq_iff_eq.mp hEq
              rw [beq_iff_eq]
              exact hacc_next.mpr (fun j _ => by simp [hlist])
            | false =>
              cases hc : (y5 |||
                  (bx.toBitVec.zeroExtend 32 ^^^ by_.toBitVec.zeroExtend 32) == 0#32) with
              | false => rfl
              | true =>
                have hall := hacc_next.mp (beq_iff_eq.mp hc)
                have hlist : xs = ys := List.ext_getElem (by omega) fun j hj₁ hj₂ =>
                  hall j (by omega)
                rw [beq_iff_eq.mpr hlist] at hEq
                cases hEq
          simp only [hult_eq, hxs_eq_ys]
        · unfold memequalLeak
          rw [hnat0, ← hleak_inv, memequalLoopLeak_one]
          unfold memequalIterLeak
          simp only [List.append_assoc, List.cons_append, List.nil_append]
      · have hrem_gt : 1 < rem := by omega
        have hne0 : (BitVec.ofNat 32 (rem - 1) != 0#32) = true := by
          apply bne_iff_ne.mpr
          intro heq
          have hnat := congrArg BitVec.toNat heq
          simp only [BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : rem - 1 < 2 ^ 32)] at hnat
          omega
        simp only [hne0, ↓reduceIte]
        rw [hlbl_loop, ← haddr_loop]
        have hstep_ptr : ∀ base : BitVec 32,
            base + BitVec.ofNat 32 (n - rem) + 1#32 =
              base + BitVec.ofNat 32 (n - (rem - 1)) := fun base => by
          rw [BitVec.add_assoc]
          refine congrArg (base + ·) ?_
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          omega
        refine Eventually.done _ (.loop (rem - 1)
          ⟨by omega, by omega, rfl, rfl, ?_, ?_, rfl, hacc_next, ?_⟩ (by omega) (fun _ h => h))
        · dsimp only [Config.bits, Xlen.bits]
          rw [hadd1, hstep_ptr xPtr]
        · dsimp only [Config.bits, Xlen.bits]
          rw [hadd1, hstep_ptr yPtr]
        · dsimp only
          rw [memequalLoopLeak_gt_one ctMemequal.toExecutable _ _ hrem_gt] at hleak_inv
          rw [hstep_ptr xPtr, hstep_ptr yPtr] at hleak_inv
          unfold memequalIterLeak at hleak_inv
          simp only [List.append_assoc, List.cons_append, List.nil_append] at hleak_inv ⊢
          exact hleak_inv

/-- **Total Operational Noninterference for `ctMemequal` (`ct_memequal_noninterference`, `<= std3`):**
any two pairs of secret buffers `(xs₁, ys₁)` and `(xs₂, ys₂)` of the same public length `n` at
public addresses `(xPtr, yPtr)` terminate via `StepsCT` and emit identical final leakage traces
(`st₁'.leak = st₂'.leak`). -/
theorem ct_memequal_noninterference [WellFormedLayout ctMemequal] (prof : CtProfile)
    (xPtr yPtr : BitVec 32) (n : Nat) (hn : n < 2 ^ 32)
    (xs₁ ys₁ xs₂ ys₂ : List UInt8)
    (Rx₁ Ry₁ Rx₂ Ry₂ : Mem 32 → Prop) (s₁ s₂ : MachineData 32)
    (hlx₁ : xs₁.length = n) (hly₁ : ys₁.length = n)
    (hlx₂ : xs₂.length = n) (hly₂ : ys₂.length = n)
    (hx₁ : s₁.dmem =⋆ Eq (xs₁.At xPtr) ⋆ Rx₁) (hy₁ : s₁.dmem =⋆ Eq (ys₁.At yPtr) ⋆ Ry₁)
    (hx₂ : s₂.dmem =⋆ Eq (xs₂.At xPtr) ⋆ Rx₂) (hy₂ : s₂.dmem =⋆ Eq (ys₂.At yPtr) ⋆ Ry₂)
    (k₀ : LeakTrace 32 := []) :
    let exe := ctMemequal.toExecutable
    let exit := exe.addrOf ctMemequal.length
    let init₁ : MachineState 32 :=
      ⟨{ s₁ with regs := ((s₁.regs.set .a0 xPtr).set .a1 yPtr).set .a2 (BitVec.ofNat 32 n) },
       exe.addrOf 0⟩
    let init₂ : MachineState 32 :=
      ⟨{ s₂ with regs := ((s₂.regs.set .a0 xPtr).set .a1 yPtr).set .a2 (BitVec.ofNat 32 n) },
       exe.addrOf 0⟩
    (∃ st₁', StepsCT .rv32im prof exe ⟨init₁, k₀⟩ st₁' ∧ st₁'.ms.pc = exit) ∧
    (∃ st₂', StepsCT .rv32im prof exe ⟨init₂, k₀⟩ st₂' ∧ st₂'.ms.pc = exit) ∧
    (∀ st₁' st₂',
      StepsCT .rv32im prof exe ⟨init₁, k₀⟩ st₁' → st₁'.ms.pc = exit →
      StepsCT .rv32im prof exe ⟨init₂, k₀⟩ st₂' → st₂'.ms.pc = exit →
      st₁'.leak = st₂'.leak ∧
      (st₁'.ms.data.regs.X10 = (if xs₁ == ys₁ then 1#32 else 0#32) ∧
       st₁'.ms.data.dmem = s₁.dmem) ∧
      (st₂'.ms.data.regs.X10 = (if xs₂ == ys₂ then 1#32 else 0#32) ∧
       st₂'.ms.data.dmem = s₂.dmem)) :=
  (ct_memequal_constant_time prof).noninterference_operational_total
    (pub := (xPtr, yPtr, n))
    (sec₁ := (xs₁, ys₁, Rx₁, Ry₁, s₁))
    (sec₂ := (xs₂, ys₂, Rx₂, Ry₂, s₂))
    ⟨hn, hlx₁, hly₁, hx₁, hy₁⟩ ⟨hn, hlx₂, hly₂, hx₂, hy₂⟩ k₀

/-- Explicit non-degeneracy witness for `ctMemequal`: equal buffers `[0xAA, 0xBB]` vs `[0xAA, 0xBB]`
(returning `1`) and unequal buffers `[0xAA, 0xBB]` vs `[0xAA, 0xCC]` (returning `0`) at public
`(0x1000#32, 0x1002#32, 2)`. -/
theorem ct_memequal_nondegenerate :
    let pub : BitVec 32 × BitVec 32 × Nat := (0x1000#32, 0x1002#32, 2)
    let valid (p : BitVec 32 × BitVec 32 × Nat)
        (sec : List UInt8 × List UInt8 × (Mem 32 → Prop) × (Mem 32 → Prop) × MachineData 32) :
        Prop :=
      p.2.2 < 2 ^ 32 ∧ sec.1.length = p.2.2 ∧ sec.2.1.length = p.2.2 ∧
      (sec.2.2.2.2.dmem =⋆ Eq (sec.1.At p.1) ⋆ sec.2.2.1) ∧
      (sec.2.2.2.2.dmem =⋆ Eq (sec.2.1.At p.2.1) ⋆ sec.2.2.2.1)
    ∃ sec₁ sec₂, sec₁ ≠ sec₂ ∧ valid pub sec₁ ∧ valid pub sec₂ := by
  have hmk : ∀ (xs ys : List UInt8), xs.length = 2 → ys.length = 2 →
      ((xs ++ ys).At 0x1000#32 =⋆ Eq (xs.At 0x1000#32) ⋆ Eq (ys.At 0x1002#32)) ∧
      ((xs ++ ys).At 0x1000#32 =⋆ Eq (ys.At 0x1002#32) ⋆ Eq (xs.At 0x1000#32)) := by
    intro xs ys hx hy
    have hsep := Mem.At_append_sep xs ys 0x1000#32 (by omega)
    have haddr : 0x1000#32 + BitVec.ofNat 32 xs.length = 0x1002#32 := by rw [hx]; decide
    rw [haddr] at hsep
    have h1 : (xs ++ ys).At 0x1000#32 =⋆ Eq (xs.At 0x1000#32) ⋆ Eq (ys.At 0x1002#32) :=
      (congrFun hsep _).mp rfl
    refine ⟨h1, ?_⟩
    rw [Std.ExtHashMap.sep_comm]; exact h1
  let xs₁ : List UInt8 := [0xAA, 0xBB]
  let ys₁ : List UInt8 := [0xAA, 0xBB]
  let xs₂ : List UInt8 := [0xAA, 0xBB]
  let ys₂ : List UInt8 := [0xAA, 0xCC]
  have hp1 := hmk xs₁ ys₁ rfl rfl
  have hp2 := hmk xs₂ ys₂ rfl rfl
  refine ⟨(xs₁, ys₁, Eq (ys₁.At 0x1002#32), Eq (xs₁.At 0x1000#32),
            { dmem := (xs₁ ++ ys₁).At 0x1000#32 }),
          (xs₂, ys₂, Eq (ys₂.At 0x1002#32), Eq (xs₂.At 0x1000#32),
            { dmem := (xs₂ ++ ys₂).At 0x1000#32 }),
    ?_, ⟨by decide, rfl, rfl, hp1.1, hp1.2⟩, ⟨by decide, rfl, rfl, hp2.1, hp2.2⟩⟩
  intro h
  have hy := congrArg (fun t => t.2.1) h
  exact absurd hy (by decide)

/-! ## 4. Concrete Byte-Level `ByteIsConstantTimeAt` Examples (`encode32` & Mixed RV32C+RV32I) -/

/-- Little-endian 4-byte encoding of a 32-bit RISC-V instruction word. -/
@[expose] def wordToBytesLE (w : BitVec 32) : Array UInt8 :=
  #[ UInt8.ofBitVec (w.extractLsb' 0 8),
     UInt8.ofBitVec (w.extractLsb' 8 8),
     UInt8.ofBitVec (w.extractLsb' 16 8),
     UInt8.ofBitVec (w.extractLsb' 24 8) ]

/-- Assemble a list of resolved 32-bit RISC-V instructions to a raw little-endian `ByteArray`
using `Kraken.RISCV.encode32`. -/
@[expose] def encodeInstrs32 (x : Xlen) (ins : List Instr) : ByteArray :=
  ⟨ins.foldl (fun acc i =>
    match encode32 x i with
    | some w => acc ++ wordToBytesLE w
    | none => acc) #[]⟩

/-- The 6 instructions of `ctSelect` assembled directly to raw RV32I machine-code bytes via
`encode32 .RV32`. -/
@[expose] def ctSelectImg : ByteArray :=
  encodeInstrs32 .RV32 [
    ⟨.SLTU .t0 .zero .a0⟩,
    ⟨.SUB  .t0 .zero .t0⟩,
    ⟨.AND  .t1 .a1 .t0⟩,
    ⟨.XORI .t2 .t0 (.int64 (-1))⟩,
    ⟨.AND  .t2 .a2 .t2⟩,
    ⟨.OR   .a0 .t1 .t2⟩
  ]

/-- Base address (`0x1000`) and absorbing post-image exit PC (`0x1018`) of `ctSelectImg`. -/
@[expose] def ctSelectBase : BitVec 32 := 0x1000#32
@[expose] def ctSelectExit : Int64 := 0x1018

/-- Public byte-level leakage trace of `ctSelectImg`: six 4-byte instruction fetches. -/
@[expose] def ctSelectByteLeak : LeakTrace 32 :=
  [ .fetch 0x1000#32 4, .fetch 0x1004#32 4, .fetch 0x1008#32 4,
    .fetch 0x100c#32 4, .fetch 0x1010#32 4, .fetch 0x1014#32 4 ]

private theorem ctSelectImg_size : ctSelectImg.size = 24 := by
  dsimp [ctSelectImg, encodeInstrs32, wordToBytesLE, encode32]; decide

/-- **Concrete Byte-Level `ByteIsConstantTimeAt` Proof for Assembled `ctSelectImg` (`<= std3`):**
proves `ctSelect` compiled through `encode32 .RV32` satisfies `ByteIsConstantTimeAt` under ANY
`CtProfile` with purely static `.fetch pc 4` leakage! -/
theorem ct_select_bytes_constant_time (prof : CtProfile) :
    ByteIsConstantTimeAt (Pub := Unit) (Sec := MachineData 32) .rv32im prof
      ctSelectImg ctSelectBase (fun _ => ctSelectExit)
      (fun _ s => ⟨s, 0x1000⟩)
      (fun _ _ => True)
      (fun _ s ms' =>
        ms'.data.regs.X10 = (if s.regs.X10 != 0#32 then s.regs.X11 else s.regs.X12) ∧
        ms'.data.dmem = s.dmem) := by
  refine ⟨fun _ => ctSelectByteLeak,
    ByteHasPubLeakAt.of_nil (fun _ => by
      dsimp [ctSelectBase, ctSelectExit]; rw [ctSelectImg_size]; decide) fun _ s _ => ?_⟩
  rcases s with ⟨⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16,
    x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31⟩, dm⟩
  -- Step 0: 0x1000 sltu t0, zero, a0
  refine byteStepCT_fetch32_step (ins := ⟨.SLTU .x5 .x0 .x10⟩)
    (by dsimp [ctSelectBase]; rw [ctSelectImg_size]; decide)
    (by decide)
    (by dsimp [ctSelectBase]; rw [ctSelectImg_size]; decide)
    (by dsimp [ctSelectImg, ctSelectBase, encodeInstrs32, wordToBytesLE, encode32]; decide) ?_
  dsimp only [execDecodedCT, execDecoded, Instr.interp, Operation.interp, MachineData.setReg,
    RegFile.get, RegFile.set, Operation.leakEvents, Operation.ctClass, Kraken.Effects.All,
    List.nil_append]
  change Eventually _ _ (⟨⟨_, 0x1004⟩, [.fetch 0x1000#32 4]⟩ : MachineStateCT 32)
  -- Step 1: 0x1004 sub t0, zero, t0
  refine byteStepCT_fetch32_step (ins := ⟨.SUB .x5 .x0 .x5⟩)
    (by dsimp [ctSelectBase]; rw [ctSelectImg_size]; decide)
    (by decide)
    (by dsimp [ctSelectBase]; rw [ctSelectImg_size]; decide)
    (by dsimp [ctSelectImg, ctSelectBase, encodeInstrs32, wordToBytesLE, encode32]; decide) ?_
  dsimp only [execDecodedCT, execDecoded, Instr.interp, Operation.interp, MachineData.setReg,
    RegFile.get, RegFile.set, Operation.leakEvents, Operation.ctClass, Kraken.Effects.All,
    List.cons_append, List.nil_append]
  change Eventually _ _ (⟨⟨_, 0x1008⟩, [.fetch 0x1000#32 4, .fetch 0x1004#32 4]⟩ : MachineStateCT 32)
  -- Step 2: 0x1008 and t1, a1, t0
  refine byteStepCT_fetch32_step (ins := ⟨.AND .x6 .x11 .x5⟩)
    (by dsimp [ctSelectBase]; rw [ctSelectImg_size]; decide)
    (by decide)
    (by dsimp [ctSelectBase]; rw [ctSelectImg_size]; decide)
    (by dsimp [ctSelectImg, ctSelectBase, encodeInstrs32, wordToBytesLE, encode32]; decide) ?_
  dsimp only [execDecodedCT, execDecoded, Instr.interp, Operation.interp, MachineData.setReg,
    RegFile.get, RegFile.set, Operation.leakEvents, Operation.ctClass, Kraken.Effects.All,
    List.cons_append, List.nil_append]
  change Eventually _ _ (⟨⟨_, 0x100c⟩,
    [.fetch 0x1000#32 4, .fetch 0x1004#32 4, .fetch 0x1008#32 4]⟩ : MachineStateCT 32)
  -- Step 3: 0x100c xori t2, t0, -1
  refine byteStepCT_fetch32_step (ins := ⟨.XORI .x7 .x5 (.int64 (-1))⟩)
    (by dsimp [ctSelectBase]; rw [ctSelectImg_size]; decide)
    (by decide)
    (by dsimp [ctSelectBase]; rw [ctSelectImg_size]; decide)
    (by dsimp [ctSelectImg, ctSelectBase, encodeInstrs32, wordToBytesLE, encode32]; decide) ?_
  dsimp only [execDecodedCT, execDecoded, Instr.interp, Operation.interp, MachineData.setReg,
    ConstExpr.interp!, RegFile.get, RegFile.set, Operation.leakEvents, Operation.ctClass,
    Kraken.Effects.All, List.cons_append, List.nil_append]
  change Eventually _ _ (⟨⟨_, 0x1010⟩,
    [.fetch 0x1000#32 4, .fetch 0x1004#32 4, .fetch 0x1008#32 4, .fetch 0x100c#32 4]⟩ : MachineStateCT 32)
  -- Step 4: 0x1010 and t2, a2, t2
  refine byteStepCT_fetch32_step (ins := ⟨.AND .x7 .x12 .x7⟩)
    (by dsimp [ctSelectBase]; rw [ctSelectImg_size]; decide)
    (by decide)
    (by dsimp [ctSelectBase]; rw [ctSelectImg_size]; decide)
    (by dsimp [ctSelectImg, ctSelectBase, encodeInstrs32, wordToBytesLE, encode32]; decide) ?_
  dsimp only [execDecodedCT, execDecoded, Instr.interp, Operation.interp, MachineData.setReg,
    RegFile.get, RegFile.set, Operation.leakEvents, Operation.ctClass, Kraken.Effects.All,
    List.cons_append, List.nil_append]
  change Eventually _ _ (⟨⟨_, 0x1014⟩,
    [.fetch 0x1000#32 4, .fetch 0x1004#32 4, .fetch 0x1008#32 4, .fetch 0x100c#32 4,
     .fetch 0x1010#32 4]⟩ : MachineStateCT 32)
  -- Step 5: 0x1014 or a0, t1, t2
  refine byteStepCT_fetch32_step (ins := ⟨.OR .x10 .x6 .x7⟩)
    (by dsimp [ctSelectBase]; rw [ctSelectImg_size]; decide)
    (by decide)
    (by dsimp [ctSelectBase]; rw [ctSelectImg_size]; decide)
    (by dsimp [ctSelectImg, ctSelectBase, encodeInstrs32, wordToBytesLE, encode32]; decide) ?_
  dsimp only [execDecodedCT, execDecoded, Instr.interp, Operation.interp, MachineData.setReg,
    RegFile.get, RegFile.set, Operation.leakEvents, Operation.ctClass, Kraken.Effects.All,
    List.cons_append, List.nil_append]
  change Eventually _ _ (⟨⟨_, ctSelectExit⟩, ctSelectByteLeak⟩ : MachineStateCT 32)
  exact Eventually.done _ ⟨rfl, ⟨ctSelect_arith x10 x11 x12, rfl⟩, rfl⟩

/-- **Total Operational Byte-Level Noninterference for `ctSelectImg` (`<= std3`):**
any two secret machine states terminate via `ByteStepsCT` at `0x1018`, return the selected value,
and emit identical final byte-level leakage traces! -/
theorem ct_select_bytes_noninterference (prof : CtProfile)
    (s₁ s₂ : MachineData 32) (k₀ : LeakTrace 32 := []) :
    (∃ st₁', ByteStepsCT .rv32im prof ctSelectImg ctSelectBase ⟨⟨s₁, 0x1000⟩, k₀⟩ st₁' ∧
      st₁'.ms.pc = ctSelectExit) ∧
    (∃ st₂', ByteStepsCT .rv32im prof ctSelectImg ctSelectBase ⟨⟨s₂, 0x1000⟩, k₀⟩ st₂' ∧
      st₂'.ms.pc = ctSelectExit) ∧
    (∀ st₁' st₂',
      ByteStepsCT .rv32im prof ctSelectImg ctSelectBase ⟨⟨s₁, 0x1000⟩, k₀⟩ st₁' →
      st₁'.ms.pc = ctSelectExit →
      ByteStepsCT .rv32im prof ctSelectImg ctSelectBase ⟨⟨s₂, 0x1000⟩, k₀⟩ st₂' →
      st₂'.ms.pc = ctSelectExit →
      st₁'.leak = st₂'.leak ∧
      (st₁'.ms.data.regs.X10 = (if s₁.regs.X10 != 0#32 then s₁.regs.X11 else s₁.regs.X12) ∧
       st₁'.ms.data.dmem = s₁.dmem) ∧
      (st₂'.ms.data.regs.X10 = (if s₂.regs.X10 != 0#32 then s₂.regs.X11 else s₂.regs.X12) ∧
       st₂'.ms.data.dmem = s₂.dmem)) :=
  (ct_select_bytes_constant_time prof).noninterference_operational_total (pub := ())
    (sec₁ := s₁) (sec₂ := s₂) trivial trivial k₀

/-- Mixed RV32C (16-bit compressed) + RV32I (32-bit standard) byte-level constant-time snippet:
```asm
  0x1000 (2B): c.addi a0, 5        # 0x0515
  0x1002 (4B): xor    a0, a0, a1   # 0x00b54533
  0x1006 (2B): c.jr   ra           # 0x8082
```
computes `a0 := (a0 + 5) ^ a1` and returns to public return address `ra` (`ra % 2 = 0`). -/
@[expose] def mixedRvcImg : ByteArray :=
  ByteArray.mk #[
    0x15, 0x05,             -- 0x0515: c.addi a0, 5       (2 bytes)
    0x33, 0x45, 0xb5, 0x00, -- 0x00b54533: xor a0, a0, a1 (4 bytes)
    0x82, 0x80              -- 0x8082: c.jr ra            (2 bytes)
  ]

@[expose] def mixedRvcBase : BitVec 32 := 0x1000#32

/-- Valid public return address for `mixedRvcImg` (outside `[0x1000, 0x1008)`, 32-bit, 2-byte
aligned under RV32C `IALIGN = 2`). -/
abbrev MixedRvcPub : Type :=
  { ra : Int64 //
    ¬ pcInImage mixedRvcBase mixedRvcImg.size ra ∧
    ra.toUInt64.toNat < 2 ^ 32 ∧
    ra.toUInt64.toNat % 2 = 0 }

/-- Public byte-level leakage predictor for `mixedRvcImg`: records exact 2-byte and 4-byte fetch
widths plus the public indirect return target `ra`. -/
@[expose] def mixedRvcLeak (pub : MixedRvcPub) : LeakTrace 32 :=
  [ .fetch 0x1000#32 2,
    .fetch 0x1002#32 4,
    .fetch 0x1006#32 2,
    .jalr (pub.val.toBitVec.setWidth 32) ]

/-- **Mixed RV32C+RV32I `ByteIsConstantTimeAt` Proof (`mixed_rvc_bytes_constant_time`, `<= std3`):**
exercises BOTH `byteStepCT_of_fetch16` and `byteStepCT_of_fetch32` with a `Pub`-dependent
return address `ra : MixedRvcPub → Int64`! -/
theorem mixed_rvc_bytes_constant_time (prof : CtProfile) :
    ByteIsConstantTimeAt (Pub := MixedRvcPub) (Sec := MachineData 32) .rv32imc prof
      mixedRvcImg mixedRvcBase Subtype.val
      (fun pub s => ⟨{ s with regs := s.regs.set .x1 (pub.val.toBitVec.setWidth 32) }, 0x1000⟩)
      (fun _ _ => True)
      (fun _ s ms' =>
        ms'.data.regs.X10 = ((s.regs.X10 + 5#32) ^^^ s.regs.X11) ∧
        ms'.data.dmem = s.dmem) := by
  refine ⟨mixedRvcLeak, ByteHasPubLeakAt.of_nil (fun pub => pub.property.1) fun pub s _ => ?_⟩
  rcases pub with ⟨ra, hra_out, hra_bounds, hra_align⟩
  rcases s with ⟨⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16,
    x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31⟩, dm⟩
  dsimp only [RegFile.set]
  -- Step 0: 0x1000 (2B) c.addi a0, 5
  refine byteStepCT_fetch16_step (ins := ⟨.ADDI .x10 .x10 5⟩)
    rfl
    (by dsimp [mixedRvcImg, mixedRvcBase]; decide)
    (by decide)
    (by dsimp [mixedRvcImg, mixedRvcBase]; decide)
    (by dsimp [mixedRvcImg, mixedRvcBase]; decide) ?_
  dsimp only [execDecodedCT, execDecoded, Instr.interp, Operation.interp, MachineData.setReg,
    ConstExpr.interp!, RegFile.get, RegFile.set, Operation.leakEvents, Operation.ctClass,
    Kraken.Effects.All, List.nil_append]
  change Eventually _ _ (⟨⟨_, 0x1002⟩, [.fetch 0x1000#32 2]⟩ : MachineStateCT 32)
  -- Step 1: 0x1002 (4B) xor a0, a0, a1
  refine byteStepCT_fetch32_step (ins := ⟨.XOR .x10 .x10 .x11⟩)
    (by dsimp [mixedRvcImg, mixedRvcBase]; decide)
    (by decide)
    (by dsimp [mixedRvcImg, mixedRvcBase]; decide)
    (by dsimp [mixedRvcImg, mixedRvcBase]; decide) ?_
  dsimp only [execDecodedCT, execDecoded, Instr.interp, Operation.interp, MachineData.setReg,
    RegFile.get, RegFile.set, Operation.leakEvents, Operation.ctClass, Kraken.Effects.All,
    List.cons_append, List.nil_append]
  change Eventually _ _ (⟨⟨_, 0x1006⟩, [.fetch 0x1000#32 2, .fetch 0x1002#32 4]⟩ : MachineStateCT 32)
  -- Step 2: 0x1006 (2B) c.jr ra
  refine byteStepCT_fetch16_step (ins := ⟨.JALR .x0 .x1 0⟩)
    rfl
    (by dsimp [mixedRvcImg, mixedRvcBase]; decide)
    (by decide)
    (by dsimp [mixedRvcImg, mixedRvcBase]; decide)
    (by dsimp [mixedRvcImg, mixedRvcBase]; decide) ?_
  dsimp only [execDecodedCT, execDecoded, Instr.interp, Operation.interp, MachineData.setReg,
    ConstExpr.interp!, RegFile.get, RegFile.set, Operation.leakEvents, Operation.ctClass,
    Config.rv32imc, Config.bits, Config.ialign, Xlen.bits, Kraken.Effects.All,
    List.cons_append, List.nil_append]
  have hrv : ra.toBitVec.toNat = ra.toUInt64.toNat := rfl
  have hra_val : (ra.toBitVec.setWidth 32).toNat = ra.toUInt64.toNat := by
    rw [BitVec.toNat_setWidth, hrv, Nat.mod_eq_of_lt hra_bounds]
  have hmask : (ra.toBitVec.setWidth 32 + BitVec.setWidth 32 (Int64.toBitVec 0) &&& ~~~1#32) =
      ra.toBitVec.setWidth 32 := by
    change (ra.toBitVec.setWidth 32 + 0#32 &&& ~~~1#32) = ra.toBitVec.setWidth 32
    rw [BitVec.add_zero]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    cases i with
    | zero =>
      have hlsb0 : (ra.toBitVec.setWidth 32).getLsbD 0 = false := by
        rw [BitVec.getLsbD, Nat.testBit_zero, hra_val]
        simp only [decide_eq_false_iff_not]; omega
      simpa [BitVec.getLsbD] using hlsb0
    | succ j =>
      have h1 : (1#32).getLsbD (j + 1) = false := by
        rw [BitVec.getLsbD, Nat.testBit_succ]; simp
      simp [h1]
  have hpc : Int64.ofBitVec (BitVec.zeroExtend 64 (ra.toBitVec.setWidth 32)) = ra := by
    cases ra with
    | ofUInt64 u =>
      cases u with
      | ofBitVec bv =>
        congr 2
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, hra_val]
        exact Nat.mod_eq_of_lt bv.isLt
  simp only [hmask, hra_val, hra_align, ↓reduceIte, Kraken.Effects.All, hpc]
  exact Eventually.done _ ⟨rfl, ⟨rfl, rfl⟩, rfl⟩

/-- **Total Operational Noninterference for Mixed RV32C+RV32I `mixedRvcImg` (`<= std3`).** -/
theorem mixed_rvc_bytes_noninterference (prof : CtProfile) (pub : MixedRvcPub)
    (s₁ s₂ : MachineData 32) (k₀ : LeakTrace 32 := []) :
    let init₁ : MachineState 32 :=
      ⟨{ s₁ with regs := s₁.regs.set .x1 (pub.val.toBitVec.setWidth 32) }, 0x1000⟩
    let init₂ : MachineState 32 :=
      ⟨{ s₂ with regs := s₂.regs.set .x1 (pub.val.toBitVec.setWidth 32) }, 0x1000⟩
    (∃ st₁', ByteStepsCT .rv32imc prof mixedRvcImg mixedRvcBase ⟨init₁, k₀⟩ st₁' ∧
      st₁'.ms.pc = pub.val) ∧
    (∃ st₂', ByteStepsCT .rv32imc prof mixedRvcImg mixedRvcBase ⟨init₂, k₀⟩ st₂' ∧
      st₂'.ms.pc = pub.val) ∧
    (∀ st₁' st₂',
      ByteStepsCT .rv32imc prof mixedRvcImg mixedRvcBase ⟨init₁, k₀⟩ st₁' →
      st₁'.ms.pc = pub.val →
      ByteStepsCT .rv32imc prof mixedRvcImg mixedRvcBase ⟨init₂, k₀⟩ st₂' →
      st₂'.ms.pc = pub.val →
      st₁'.leak = st₂'.leak ∧
      (st₁'.ms.data.regs.X10 = ((s₁.regs.X10 + 5#32) ^^^ s₁.regs.X11) ∧
       st₁'.ms.data.dmem = s₁.dmem) ∧
      (st₂'.ms.data.regs.X10 = ((s₂.regs.X10 + 5#32) ^^^ s₂.regs.X11) ∧
       st₂'.ms.data.dmem = s₂.dmem)) :=
  (mixed_rvc_bytes_constant_time prof).noninterference_operational_total (pub := pub)
    (sec₁ := s₁) (sec₂ := s₂) trivial trivial k₀

/-- Explicit non-degeneracy witness for `mixedRvcImg`: public `ra = 0x2000` is a valid
`MixedRvcPub`, and two distinct valid secret states terminate via `ByteStepsCT` at `ra` with
**identical final byte-level leakage traces** yet **distinct observable final `a0` outputs**
(`(1 + 5) ^ 0xAA = 0xAC` vs `(2 + 5) ^ 0xBB = 0xBC`). -/
theorem mixed_rvc_nondegenerate (prof : CtProfile) :
    ∃ (pub : MixedRvcPub) (sec₁ sec₂ : MachineData 32),
      sec₁ ≠ sec₂ ∧
      let init₁ : MachineState 32 :=
        ⟨{ sec₁ with regs := sec₁.regs.set .x1 (pub.val.toBitVec.setWidth 32) }, 0x1000⟩
      let init₂ : MachineState 32 :=
        ⟨{ sec₂ with regs := sec₂.regs.set .x1 (pub.val.toBitVec.setWidth 32) }, 0x1000⟩
      ∃ st₁' st₂' : MachineStateCT 32,
        ByteStepsCT .rv32imc prof mixedRvcImg mixedRvcBase ⟨init₁, []⟩ st₁' ∧
        st₁'.ms.pc = pub.val ∧
        ByteStepsCT .rv32imc prof mixedRvcImg mixedRvcBase ⟨init₂, []⟩ st₂' ∧
        st₂'.ms.pc = pub.val ∧
        st₁'.leak = st₂'.leak ∧
        st₁'.ms.data.regs.X10 = 0xAC#32 ∧
        st₂'.ms.data.regs.X10 = 0xBC#32 ∧
        st₁'.ms.data.regs.X10 ≠ st₂'.ms.data.regs.X10 := by
  let pub : MixedRvcPub :=
    ⟨0x2000, by dsimp [mixedRvcImg, mixedRvcBase]; decide, by decide, by decide⟩
  let sec₁ : MachineData 32 := { regs := { X10 := 1#32, X11 := 0xAA#32 } }
  let sec₂ : MachineData 32 := { regs := { X10 := 2#32, X11 := 0xBB#32 } }
  have hne : sec₁ ≠ sec₂ := fun h =>
    absurd (congrArg (fun s : MachineData 32 => s.regs.X10) h) (by decide)
  obtain ⟨⟨st₁', hs₁, hpc₁⟩, ⟨st₂', hs₂, hpc₂⟩, hni⟩ :=
    mixed_rvc_bytes_noninterference prof pub sec₁ sec₂ []
  obtain ⟨hleak, ⟨hout₁, _⟩, ⟨hout₂, _⟩⟩ := hni st₁' st₂' hs₁ hpc₁ hs₂ hpc₂
  have hval₁ : st₁'.ms.data.regs.X10 = 0xAC#32 := hout₁.trans (by decide)
  have hval₂ : st₂'.ms.data.regs.X10 = 0xBC#32 := hout₂.trans (by decide)
  refine ⟨pub, sec₁, sec₂, hne, st₁', st₂', hs₁, hpc₁, hs₂, hpc₂, hleak, hval₁, hval₂, ?_⟩
  rw [hval₁, hval₂]
  decide

/-! ## 5. Axiom Hygiene Audit (`<= std3`) -/

/-- info: 'Examples.RISCV.ConstantTime.ct_select_constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Examples.RISCV.ConstantTime.ct_select_constant_time

/-- info: 'Examples.RISCV.ConstantTime.ct_select_noninterference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Examples.RISCV.ConstantTime.ct_select_noninterference

/-- info: 'Examples.RISCV.ConstantTime.ct_swap_constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Examples.RISCV.ConstantTime.ct_swap_constant_time

/-- info: 'Examples.RISCV.ConstantTime.ct_swap_noninterference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Examples.RISCV.ConstantTime.ct_swap_noninterference

/-- info: 'Examples.RISCV.ConstantTime.ct_memequal_constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Examples.RISCV.ConstantTime.ct_memequal_constant_time

/-- info: 'Examples.RISCV.ConstantTime.ct_memequal_noninterference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Examples.RISCV.ConstantTime.ct_memequal_noninterference

/-- info: 'Examples.RISCV.ConstantTime.ct_select_bytes_constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Examples.RISCV.ConstantTime.ct_select_bytes_constant_time

/-- info: 'Examples.RISCV.ConstantTime.ct_select_bytes_noninterference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Examples.RISCV.ConstantTime.ct_select_bytes_noninterference

/-- info: 'Examples.RISCV.ConstantTime.mixed_rvc_bytes_constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Examples.RISCV.ConstantTime.mixed_rvc_bytes_constant_time

/-- info: 'Examples.RISCV.ConstantTime.mixed_rvc_bytes_noninterference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Examples.RISCV.ConstantTime.mixed_rvc_bytes_noninterference

/-- info: 'Examples.RISCV.ConstantTime.ct_select_nondegenerate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Examples.RISCV.ConstantTime.ct_select_nondegenerate

/-- info: 'Examples.RISCV.ConstantTime.mixed_rvc_nondegenerate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Examples.RISCV.ConstantTime.mixed_rvc_nondegenerate

end Examples.RISCV.ConstantTime
