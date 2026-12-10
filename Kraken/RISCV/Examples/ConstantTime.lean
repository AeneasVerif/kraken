module

public import Kraken.RISCV.CT
import Kraken.RISCV.Parser
public import Kraken.RISCV.Sep
import Kraken.SeparationTactics

/-!
# Constant-Time RISC-V Verification Examples (`Examples.RISCV.ConstantTime`)

Audit-ready single-copy constant-time + functional correctness proofs directly on
`Kraken.RISCV.CT` (following Conoly, Erbsen, Chlipala, PLDI 2025, `ct.pdf`):
1. **`ctSelect` (`ct_select_constant_time`)**: branchless conditional select
   `mask = -bit; (a & mask) | (b & ~mask)`, valid for all 32-bit `(cond, a, b)` under any
   `CtProfile`, with leakage depending solely on the static code layout.
2. **`ctSwap` (`ct_swap_constant_time`, `ct.pdf` §3.1.1)**: swapping `*pa` and `*pb` in memory,
   proved functionally via separation logic (`Eq (v2.At pa) ⋆ Eq (v1.At pb) ⋆ R`) and
   constant-time with leakage depending solely on public addresses `(pa, pb)`.
3. **`ctMemequal` (`ct_memequal_constant_time`, `ct.pdf` §8.1)**: constant-time byte-buffer
   comparison loop proved functionally (`a0 = if xs == ys then 1#32 else 0#32`, memory preserved)
   and constant-time with leakage depending solely on public `(xPtr, yPtr, n)` — zero dependence
   on secret buffer contents `xs, ys` (supporting both disjoint and overlapping buffers).

All headline theorems are guarded strictly `<= std3` (`propext`, `Classical.choice`, `Quot.sound`).
-/

set_option autoImplicit false

open Kraken (WellFormedLayout)
open Kraken.RISCV
open Kraken.RISCV.Parser
open Std.ExtHashMap

public section

namespace Examples.RISCV.ConstantTime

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
holds for ALL secret `(cond, a, b)` and ANY timing profile `prof` (`.zkt` or `.noZkt`),
with zero dependence of leakage on `(cond, a, b)` or ambient state. -/
theorem ct_select_constant_time [l : WellFormedLayout ctSelect] (prof : CtProfile) :
    IsConstantTime (Pub := Unit) (Sec := MachineData 32) .rv32im prof ctSelect.toExecutable
      (fun _ s => ⟨s, ctSelect.toExecutable.addrOf 0⟩)
      (fun _ _ => True)
      (fun _ s ms' =>
        ms'.pc = ctSelect.toExecutable.addrOf ctSelect.length ∧
        ms'.data.regs.X10 = (if s.regs.X10 != 0#32 then s.regs.X11 else s.regs.X12) ∧
        ms'.data.dmem = s.dmem) := by
  refine ⟨fun _ => ctSelectLeak ctSelect.toExecutable, HasPubLeak.of_nil fun _ s _ => ?_⟩
  rcases s with ⟨⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16,
    x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31⟩, dm⟩
  refine stepCT_at_instr .rv32im prof (k := 0) rfl ?_
  dsimp only [Instr.interp, Operation.interp, MachineData.setReg, Kraken.Effects.All,
    RegFile.get, RegFile.set, Instr.leakEvents, Operation.leakEvents, List.nil_append]
  refine stepCT_at_instr .rv32im prof (k := 1) rfl ?_
  dsimp only [Instr.interp, Operation.interp, MachineData.setReg, Kraken.Effects.All,
    RegFile.get, RegFile.set, Instr.leakEvents, Operation.leakEvents, List.cons_append,
    List.nil_append]
  refine stepCT_at_instr .rv32im prof (k := 2) rfl ?_
  dsimp only [Instr.interp, Operation.interp, MachineData.setReg, Kraken.Effects.All,
    RegFile.get, RegFile.set, Instr.leakEvents, Operation.leakEvents, List.cons_append,
    List.nil_append]
  refine stepCT_at_instr .rv32im prof (k := 3) rfl ?_
  dsimp only [Instr.interp, Operation.interp, MachineData.setReg, Kraken.Effects.All,
    RegFile.get, RegFile.set, ConstExpr.interp!, Instr.leakEvents, Operation.leakEvents,
    List.cons_append, List.nil_append]
  refine stepCT_at_instr .rv32im prof (k := 4) rfl ?_
  dsimp only [Instr.interp, Operation.interp, MachineData.setReg, Kraken.Effects.All,
    RegFile.get, RegFile.set, Instr.leakEvents, Operation.leakEvents, List.cons_append,
    List.nil_append]
  refine stepCT_at_instr .rv32im prof (k := 5) rfl ?_
  dsimp only [Instr.interp, Operation.interp, MachineData.setReg, Kraken.Effects.All,
    RegFile.get, RegFile.set, Instr.leakEvents, Operation.leakEvents, List.cons_append,
    List.nil_append]
  exact Eventually.done _ ⟨⟨rfl, ctSelect_arith x10 x11 x12, rfl⟩, rfl⟩

/-- Two-run noninterference corollary for `ctSelect`. -/
theorem ct_select_noninterference [WellFormedLayout ctSelect] (prof : CtProfile)
    (s₁ s₂ : MachineData 32) (k₀ : LeakTrace 32 := []) :
    ∃ L : LeakTrace 32,
      Eventually (stepCT .rv32im prof ctSelect.toExecutable)
        (fun st' =>
          st'.ms.pc = ctSelect.toExecutable.addrOf ctSelect.length ∧
          st'.ms.data.regs.X10 = (if s₁.regs.X10 != 0#32 then s₁.regs.X11 else s₁.regs.X12) ∧
          st'.ms.data.dmem = s₁.dmem ∧
          st'.leak = k₀ ++ L)
        ⟨⟨s₁, ctSelect.toExecutable.addrOf 0⟩, k₀⟩ ∧
      Eventually (stepCT .rv32im prof ctSelect.toExecutable)
        (fun st' =>
          st'.ms.pc = ctSelect.toExecutable.addrOf ctSelect.length ∧
          st'.ms.data.regs.X10 = (if s₂.regs.X10 != 0#32 then s₂.regs.X11 else s₂.regs.X12) ∧
          st'.ms.data.dmem = s₂.dmem ∧
          st'.leak = k₀ ++ L)
        ⟨⟨s₂, ctSelect.toExecutable.addrOf 0⟩, k₀⟩ := by
  obtain ⟨L, h1, h2⟩ := (ct_select_constant_time prof).noninterference (pub := ())
    (sec₁ := s₁) (sec₂ := s₂) trivial trivial k₀
  exact ⟨L,
    eventually_weaken _ _ _ _ (fun _ ⟨⟨h1, h2, h3⟩, hl⟩ => ⟨h1, h2, h3, hl⟩) h1,
    eventually_weaken _ _ _ _ (fun _ ⟨⟨h1, h2, h3⟩, hl⟩ => ⟨h1, h2, h3, hl⟩) h2⟩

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
independent of the secret stored words `(v1, v2)`, the frame memory `R`, and other registers. -/
theorem ct_swap_constant_time [l : WellFormedLayout ctSwap] (prof : CtProfile)
    (R : Mem 32 → Prop) :
    IsConstantTime
      (Pub := BitVec 32 × BitVec 32)
      (Sec := UInt32 × UInt32 × MachineData 32)
      .rv32im prof ctSwap.toExecutable
      (fun (pa, pb) (_, _, s) =>
        ⟨{ s with regs := (s.regs.set .a0 pa).set .a1 pb }, ctSwap.toExecutable.addrOf 0⟩)
      (fun (pa, pb) (v1, v2, s) =>
        isAligned .W32 pa = true ∧
        isAligned .W32 pb = true ∧
        (s.dmem =⋆ Eq (v1.At pa) ⋆ Eq (v2.At pb) ⋆ R))
      (fun (pa, pb) (v1, v2, _) ms' =>
        ms'.pc = ctSwap.toExecutable.addrOf ctSwap.length ∧
        (ms'.data.dmem =⋆ Eq (v2.At pa) ⋆ Eq (v1.At pb) ⋆ R)) := by
  refine ⟨fun (pa, pb) => ctSwapLeak ctSwap.toExecutable pa pb,
    HasPubLeak.of_nil fun (pa, pb) (v1, v2, s) ⟨hpa, hpb, hmem⟩ => ?_⟩
  rcases s with ⟨⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16,
    x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31⟩, dm⟩
  dsimp only [RegFile.set] at hmem ⊢
  have hadd0 : ∀ a : BitVec 32, a + BitVec.setWidth 32 (Int64.toBitVec 0) = a := fun a => by
    change a + 0#32 = a; exact BitVec.add_zero a
  have hmem_pa : dm =⋆ Eq (v1.toBytes.At pa) ⋆ (Eq (v2.At pb) ⋆ R) := by
    rw [sep_assoc] at hmem; exact hmem
  have hmem_pb : dm =⋆ Eq (v2.toBytes.At pb) ⋆ (Eq (v1.At pa) ⋆ R) := by
    rw [sep_comm (Eq (v1.At pa)) (Eq (v2.At pb)), sep_assoc] at hmem; exact hmem
  -- Step 0: lw t0, 0(a0)
  refine stepCT_at_instr .rv32im prof (k := 0) rfl ?_
  dsimp only [Instr.interp, Operation.interp, MemExpr.eval, ConstExpr.interp!,
    RegFile.get, RegFile.set, Instr.leakEvents, Operation.leakEvents, List.nil_append,
    Kraken.Effects.All]
  rw [hadd0 pa]
  rw [load_sep32 _ pa .W32 _ v1.toBytes (Eq (v2.At pb) ⋆ R) hmem_pa (UInt32.toBytes_length v1) hpa]
  simp only [Kraken.Effects.All_require_read_access, MachineData.setReg, RegFile.set,
    bitvec32_ofInt_ofBytes_u32, BitVec.signExtend_eq]
  -- Step 1: lw t1, 0(a1)
  refine stepCT_at_instr .rv32im prof (k := 1) rfl ?_
  dsimp only [Instr.interp, Operation.interp, MemExpr.eval, ConstExpr.interp!,
    RegFile.get, RegFile.set, Instr.leakEvents, Operation.leakEvents, List.cons_append,
    List.nil_append, Kraken.Effects.All]
  rw [hadd0 pb]
  rw [load_sep32 _ pb .W32 _ v2.toBytes (Eq (v1.At pa) ⋆ R) hmem_pb (UInt32.toBytes_length v2) hpb]
  simp only [Kraken.Effects.All_require_read_access, MachineData.setReg, RegFile.set,
    bitvec32_ofInt_ofBytes_u32, BitVec.signExtend_eq]
  -- Step 2: sw t1, 0(a0)
  refine stepCT_at_instr .rv32im prof (k := 2) rfl ?_
  dsimp only [Instr.interp, Operation.interp, MemExpr.eval, ConstExpr.interp!,
    RegFile.get, RegFile.set, Instr.leakEvents, Operation.leakEvents, List.cons_append,
    List.nil_append, Kraken.Effects.All]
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
    rw [sep_comm_l] at hmem1; exact hmem1
  -- Step 3: sw t0, 0(a1)
  refine stepCT_at_instr .rv32im prof (k := 3) rfl ?_
  dsimp only [Instr.interp, Operation.interp, MemExpr.eval, ConstExpr.interp!,
    RegFile.get, RegFile.set, Instr.leakEvents, Operation.leakEvents, List.cons_append,
    List.nil_append, Kraken.Effects.All]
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
    rw [sep_comm_l, ← sep_assoc] at hmem2; exact hmem2
  exact Eventually.done _ ⟨⟨rfl, hmem2_final⟩, rfl⟩

/-- Two-run noninterference corollary for `ctSwap`. -/
theorem ct_swap_noninterference [WellFormedLayout ctSwap] (prof : CtProfile)
    (R : Mem 32 → Prop) (pa pb : BitVec 32)
    (v1 v2 w1 w2 : UInt32) (s₁ s₂ : MachineData 32)
    (hpa : isAligned .W32 pa = true) (hpb : isAligned .W32 pb = true)
    (hm₁ : s₁.dmem =⋆ Eq (v1.At pa) ⋆ Eq (v2.At pb) ⋆ R)
    (hm₂ : s₂.dmem =⋆ Eq (w1.At pa) ⋆ Eq (w2.At pb) ⋆ R)
    (k₀ : LeakTrace 32 := []) :
    ∃ L : LeakTrace 32,
      Eventually (stepCT .rv32im prof ctSwap.toExecutable)
        (fun st' =>
          st'.ms.pc = ctSwap.toExecutable.addrOf ctSwap.length ∧
          (st'.ms.data.dmem =⋆ Eq (v2.At pa) ⋆ Eq (v1.At pb) ⋆ R) ∧
          st'.leak = k₀ ++ L)
        ⟨⟨{ s₁ with regs := (s₁.regs.set .a0 pa).set .a1 pb },
          ctSwap.toExecutable.addrOf 0⟩, k₀⟩ ∧
      Eventually (stepCT .rv32im prof ctSwap.toExecutable)
        (fun st' =>
          st'.ms.pc = ctSwap.toExecutable.addrOf ctSwap.length ∧
          (st'.ms.data.dmem =⋆ Eq (w2.At pa) ⋆ Eq (w1.At pb) ⋆ R) ∧
          st'.leak = k₀ ++ L)
        ⟨⟨{ s₂ with regs := (s₂.regs.set .a0 pa).set .a1 pb },
          ctSwap.toExecutable.addrOf 0⟩, k₀⟩ := by
  obtain ⟨L, h1, h2⟩ := (ct_swap_constant_time prof R).noninterference
    (pub := (pa, pb)) (sec₁ := (v1, v2, s₁)) (sec₂ := (w1, w2, s₂))
    ⟨hpa, hpb, hm₁⟩ ⟨hpa, hpb, hm₂⟩ k₀
  exact ⟨L,
    eventually_weaken _ _ _ _ (fun _ ⟨⟨h1, h2⟩, hl⟩ => ⟨h1, h2, hl⟩) h1,
    eventually_weaken _ _ _ _ (fun _ ⟨⟨h1, h2⟩, hl⟩ => ⟨h1, h2, hl⟩) h2⟩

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
  rw [sep_assoc, sep_comm_l, sep_assoc] at hmem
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
`xs, ys` under BOTH `.zkt` and `.noZkt`. -/
theorem ct_memequal_constant_time [l : WellFormedLayout ctMemequal] (prof : CtProfile) :
    IsConstantTime
      (Pub := BitVec 32 × BitVec 32 × Nat)
      (Sec := List UInt8 × List UInt8 × (Mem 32 → Prop) × (Mem 32 → Prop) × MachineData 32)
      .rv32im prof ctMemequal.toExecutable
      (fun (xPtr, yPtr, n) (_, _, _, _, s) =>
        ⟨{ s with regs := ((s.regs.set .a0 xPtr).set .a1 yPtr).set .a2 (BitVec.ofNat 32 n) },
         ctMemequal.toExecutable.addrOf 0⟩)
      (fun (xPtr, yPtr, n) (xs, ys, Rx, Ry, s) =>
        n < 2 ^ 32 ∧ xs.length = n ∧ ys.length = n ∧
        (s.dmem =⋆ Eq (xs.At xPtr) ⋆ Rx) ∧
        (s.dmem =⋆ Eq (ys.At yPtr) ⋆ Ry))
      (fun _ (xs, ys, _, _, s) ms' =>
        ms'.pc = ctMemequal.toExecutable.addrOf ctMemequal.length ∧
        ms'.data.regs.X10 = (if xs == ys then 1#32 else 0#32) ∧
        ms'.data.dmem = s.dmem) := by
  refine ⟨fun (xPtr, yPtr, n) => memequalLeak ctMemequal.toExecutable xPtr yPtr n,
    HasPubLeak.of_nil fun (xPtr, yPtr, n) (xs, ys, Rx, Ry, s)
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
    RegFile.get, RegFile.set, Instr.leakEvents, Operation.leakEvents, List.nil_append,
    Kraken.Effects.All]
  -- Step 1: beq a2, zero, done
  refine stepCT_at_instr .rv32im prof (k := 1) rfl ?_
  dsimp only [Instr.interp, Operation.interp, ConstExpr.evalBranchTarget, ConstExpr.interp!,
    RegFile.get, RegFile.set, Instr.leakEvents, Operation.leakEvents, List.cons_append,
    List.nil_append, Kraken.Effects.All]
  by_cases hn0 : n = 0
  · subst hn0
    have hxs0 : xs = [] := List.eq_nil_of_length_eq_zero hxs_len
    have hys0 : ys = [] := List.eq_nil_of_length_eq_zero hys_len
    subst hxs0; subst hys0
    simp only [beq_self_eq_true, ↓reduceIte]
    rw [hlbl_done, ← haddr_done]
    refine stepCT_at_instr .rv32im prof (k := 12) rfl ?_
    dsimp only [Instr.interp, Operation.interp, MachineData.setReg, ConstExpr.interp!,
      RegFile.get, RegFile.set, Instr.leakEvents, Operation.leakEvents, List.cons_append,
      List.nil_append, Kraken.Effects.All]
    refine Eventually.done _ ⟨⟨rfl, ?_, rfl⟩, ?_⟩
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
      (· < ·) Nat.lt_wfRel.wf n ?_ ?_ (fun _ ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, h4⟩)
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
        RegFile.get, RegFile.set, Instr.leakEvents, Operation.leakEvents, Kraken.Effects.All]
      rw [hx10, hadd0]
      rw [load_sep_byte _ _ _ [bx] Rx' hsep_x rfl]
      simp only [Kraken.Effects.All_require_read_access, MachineData.setReg, RegFile.set,
        ofInt8_ofBytes_singleton]
      -- Step 4: lbu t2, 0(a1)
      refine stepCT_at_instr .rv32im prof (k := 4) rfl ?_
      dsimp only [Instr.interp, Operation.interp, MemExpr.eval, ConstExpr.interp!,
        RegFile.get, RegFile.set, Instr.leakEvents, Operation.leakEvents, Kraken.Effects.All]
      rw [hx11, hadd0]
      rw [load_sep_byte _ _ _ [by_] Ry' hsep_y rfl]
      simp only [Kraken.Effects.All_require_read_access, MachineData.setReg, RegFile.set,
        ofInt8_ofBytes_singleton]
      -- Step 5: xor t1, t1, t2
      refine stepCT_at_instr .rv32im prof (k := 5) rfl ?_
      dsimp only [Instr.interp, Operation.interp, MachineData.setReg,
        RegFile.get, RegFile.set, Instr.leakEvents, Operation.leakEvents, Kraken.Effects.All]
      -- Step 6: or t0, t0, t1
      refine stepCT_at_instr .rv32im prof (k := 6) rfl ?_
      dsimp only [Instr.interp, Operation.interp, MachineData.setReg,
        RegFile.get, RegFile.set, Instr.leakEvents, Operation.leakEvents, Kraken.Effects.All]
      -- Step 7: addi a0, a0, 1
      refine stepCT_at_instr .rv32im prof (k := 7) rfl ?_
      dsimp only [Instr.interp, Operation.interp, MachineData.setReg, ConstExpr.interp!,
        RegFile.get, RegFile.set, Instr.leakEvents, Operation.leakEvents, Kraken.Effects.All]
      -- Step 8: addi a1, a1, 1
      refine stepCT_at_instr .rv32im prof (k := 8) rfl ?_
      dsimp only [Instr.interp, Operation.interp, MachineData.setReg, ConstExpr.interp!,
        RegFile.get, RegFile.set, Instr.leakEvents, Operation.leakEvents, Kraken.Effects.All]
      -- Step 9: addi a2, a2, -1
      refine stepCT_at_instr .rv32im prof (k := 9) rfl ?_
      dsimp only [Instr.interp, Operation.interp, MachineData.setReg, ConstExpr.interp!,
        RegFile.get, RegFile.set, Instr.leakEvents, Operation.leakEvents, Kraken.Effects.All]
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
        RegFile.get, RegFile.set, Instr.leakEvents, Operation.leakEvents, Kraken.Effects.All]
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
          RegFile.get, RegFile.set, Instr.leakEvents, Operation.leakEvents, Kraken.Effects.All]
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

/-- Two-run noninterference corollary for `ctMemequal`: any two pairs of secret buffers
`(xs₁, ys₁)` and `(xs₂, ys₂)` of the same public length `n` at public addresses `(xPtr, yPtr)`
emit the **exact same** leakage trace `k₀ ++ L`. -/
theorem ct_memequal_noninterference [WellFormedLayout ctMemequal] (prof : CtProfile)
    (xPtr yPtr : BitVec 32) (n : Nat) (hn : n < 2 ^ 32)
    (xs₁ ys₁ xs₂ ys₂ : List UInt8)
    (Rx₁ Ry₁ Rx₂ Ry₂ : Mem 32 → Prop) (s₁ s₂ : MachineData 32)
    (hlx₁ : xs₁.length = n) (hly₁ : ys₁.length = n)
    (hlx₂ : xs₂.length = n) (hly₂ : ys₂.length = n)
    (hx₁ : s₁.dmem =⋆ Eq (xs₁.At xPtr) ⋆ Rx₁) (hy₁ : s₁.dmem =⋆ Eq (ys₁.At yPtr) ⋆ Ry₁)
    (hx₂ : s₂.dmem =⋆ Eq (xs₂.At xPtr) ⋆ Rx₂) (hy₂ : s₂.dmem =⋆ Eq (ys₂.At yPtr) ⋆ Ry₂)
    (k₀ : LeakTrace 32 := []) :
    ∃ L : LeakTrace 32,
      Eventually (stepCT .rv32im prof ctMemequal.toExecutable)
        (fun st' =>
          st'.ms.pc = ctMemequal.toExecutable.addrOf ctMemequal.length ∧
          st'.ms.data.regs.X10 = (if xs₁ == ys₁ then 1#32 else 0#32) ∧
          st'.ms.data.dmem = s₁.dmem ∧
          st'.leak = k₀ ++ L)
        ⟨⟨{ s₁ with regs := ((s₁.regs.set .a0 xPtr).set .a1 yPtr).set .a2 (BitVec.ofNat 32 n) },
          ctMemequal.toExecutable.addrOf 0⟩, k₀⟩ ∧
      Eventually (stepCT .rv32im prof ctMemequal.toExecutable)
        (fun st' =>
          st'.ms.pc = ctMemequal.toExecutable.addrOf ctMemequal.length ∧
          st'.ms.data.regs.X10 = (if xs₂ == ys₂ then 1#32 else 0#32) ∧
          st'.ms.data.dmem = s₂.dmem ∧
          st'.leak = k₀ ++ L)
        ⟨⟨{ s₂ with regs := ((s₂.regs.set .a0 xPtr).set .a1 yPtr).set .a2 (BitVec.ofNat 32 n) },
          ctMemequal.toExecutable.addrOf 0⟩, k₀⟩ := by
  obtain ⟨L, h1, h2⟩ := (ct_memequal_constant_time prof).noninterference
    (pub := (xPtr, yPtr, n))
    (sec₁ := (xs₁, ys₁, Rx₁, Ry₁, s₁))
    (sec₂ := (xs₂, ys₂, Rx₂, Ry₂, s₂))
    ⟨hn, hlx₁, hly₁, hx₁, hy₁⟩ ⟨hn, hlx₂, hly₂, hx₂, hy₂⟩ k₀
  exact ⟨L,
    eventually_weaken _ _ _ _ (fun _ ⟨⟨h1, h2, h3⟩, hl⟩ => ⟨h1, h2, h3, hl⟩) h1,
    eventually_weaken _ _ _ _ (fun _ ⟨⟨h1, h2, h3⟩, hl⟩ => ⟨h1, h2, h3, hl⟩) h2⟩

/-! ## 4. Axiom Hygiene Audit (`<= std3`) -/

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

end Examples.RISCV.ConstantTime
