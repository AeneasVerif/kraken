/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash.Core3Subr
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Core 3 Constant-Time Shoup Table Builder (`BioCrypto.Ghash.Core3Table`)

Symbolic `Kraken.RISCV.CT` (`CtReach`) correctness and full address + PC constant-time proof
for `build_table` (`0x22c` → `ra`, unified for both 6-bit tables `T3/T2/T1` and 4-bit table `T0`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa

@[expose] public section

/-! ## 1. Deterministic Key-Independent Full `LeakTrace` of `build_table` -/

noncomputable def btPow2IterLeak (base p : Nat) (cont : Bool) : LeakTrace 32 :=
  let a := 0x02D0#32 + BitVec.ofNat 32 (4 * (base + 4 * p))
  [ .fetch 0x238#32 4, .fetch 0x23c#32 2,
    .fetch 0x23e#32 2, .store a .W32,
    .fetch 0x240#32 2, .store (a + 4#32) .W32,
    .fetch 0x242#32 2, .store (a + 8#32) .W32,
    .fetch 0x244#32 2, .store (a + 12#32) .W32,
    .fetch 0x246#32 2, .fetch 0x248#32 2, .fetch 0x24a#32 4, .fetch 0x24e#32 4,
    .fetch 0x252#32 2, .fetch 0x254#32 4, .fetch 0x258#32 2,
    .fetch 0x25a#32 2, .fetch 0x25c#32 4, .fetch 0x260#32 2,
    .fetch 0x262#32 2, .fetch 0x264#32 4, .fetch 0x268#32 2,
    .fetch 0x26a#32 2, .fetch 0x26c#32 2, .fetch 0x26e#32 2,
    .fetch 0x270#32 2, .branch cont ]

noncomputable def btPow2Leak (base : Nat) : Nat → LeakTrace 32
  | 0 => []
  | 1 => btPow2IterLeak base 1 false
  | k + 2 => btPow2IterLeak base (2 ^ (k + 1)) true ++ btPow2Leak base (k + 1)

noncomputable def btInnerIterLeak (base p j : Nat) (cont : Bool) : LeakTrace 32 :=
  let src := 0x02D0#32 + BitVec.ofNat 32 (4 * (base + 4 * j))
  let dst := 0x02D0#32 + BitVec.ofNat 32 (4 * (base + 4 * (p + j)))
  [ .fetch 0x292#32 2, .load src .W32, .fetch 0x294#32 2, .fetch 0x296#32 2, .store dst .W32,
    .fetch 0x298#32 2, .load (src + 4#32) .W32, .fetch 0x29a#32 2,
    .fetch 0x29c#32 2, .store (dst + 4#32) .W32,
    .fetch 0x29e#32 2, .load (src + 8#32) .W32, .fetch 0x2a0#32 2,
    .fetch 0x2a2#32 2, .store (dst + 8#32) .W32,
    .fetch 0x2a4#32 2, .load (src + 12#32) .W32, .fetch 0x2a6#32 2,
    .fetch 0x2a8#32 2, .store (dst + 12#32) .W32,
    .fetch 0x2aa#32 2, .fetch 0x2ac#32 2, .fetch 0x2ae#32 4, .branch cont ]

noncomputable def btInnerLeak (base p : Nat) : Nat → Nat → LeakTrace 32
  | _, 0 => []
  | j, 1 => btInnerIterLeak base p j false
  | j, n + 2 => btInnerIterLeak base p j true ++ btInnerLeak base p (j + 1) (n + 1)

noncomputable def btOuterIterLeak (base p : Nat) (cont : Bool) : LeakTrace 32 :=
  let pa := 0x02D0#32 + BitVec.ofNat 32 (4 * (base + 4 * p))
  [ .fetch 0x27c#32 4, .fetch 0x280#32 2, .fetch 0x282#32 2,
    .fetch 0x284#32 2, .load pa .W32, .fetch 0x286#32 2, .load (pa + 4#32) .W32,
    .fetch 0x288#32 2, .load (pa + 8#32) .W32, .fetch 0x28a#32 2, .load (pa + 12#32) .W32,
    .fetch 0x28c#32 4, .fetch 0x290#32 2 ] ++
  btInnerLeak base p 1 (p - 1) ++
  [ .fetch 0x2b2#32 2, .fetch 0x2b4#32 4, .branch cont ]

noncomputable def btOuterLoopLeak (base : Nat) : Nat → Nat → LeakTrace 32
  | _, 0 => []
  | p, 1 => btOuterIterLeak base p false
  | p, n + 2 => btOuterIterLeak base p true ++ btOuterLoopLeak base (2 * p) (n + 1)

/-- Complete deterministic `LeakTrace` of `build_table(base, w, ra)` (independent of `H`). -/
noncomputable def buildTableLeak (base w : Nat) (ra : BitVec 32) : LeakTrace 32 :=
  let b := 0x02D0#32 + BitVec.ofNat 32 (4 * base)
  [ .fetch 0x22c#32 2,
    .fetch 0x22e#32 2, .store b .W32, .fetch 0x230#32 2, .store (b + 4#32) .W32,
    .fetch 0x232#32 2, .store (b + 8#32) .W32, .fetch 0x234#32 2, .store (b + 12#32) .W32,
    .fetch 0x236#32 2 ] ++
  btPow2Leak base w ++
  [ .fetch 0x272#32 2, .store 0x02E8#32 .W32, .fetch 0x274#32 2, .store 0x02EC#32 .W32,
    .fetch 0x276#32 2, .store 0x02F0#32 .W32, .fetch 0x278#32 2, .store 0x02F4#32 .W32,
    .fetch 0x27a#32 2 ] ++
  btOuterLoopLeak base 2 (w - 1) ++
  [ .fetch 0x2b8#32 2, .load 0x02E8#32 .W32, .fetch 0x2ba#32 2, .load 0x02EC#32 .W32,
    .fetch 0x2bc#32 2, .load 0x02F0#32 .W32, .fetch 0x2be#32 2, .load 0x02F4#32 .W32,
    .fetch 0x2c0#32 2, .jalr ra ]

/-! ## 2. Shared Private Helpers -/

private theorem sramAddr_add4 (idx t : Nat) :
    0x02D0#32 + BitVec.ofNat 32 (4 * idx) + BitVec.ofNat 32 (4 * t) =
      0x02D0#32 + BitVec.ofNat 32 (4 * (idx + t)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact congrArg (0x02D0#32 + BitVec.ofNat 32 ·) (by omega)

private theorem sramWords4_congr {s₁ s₂ : Fin 844 → BitVec 32} {idx : Nat} (hf : idx + 3 < 844)
    (h : ∀ (t : Nat) (_ht : t < 4), s₁ ⟨idx + t, by omega⟩ = s₂ ⟨idx + t, by omega⟩) :
    sramWords4 s₁ idx hf = sramWords4 s₂ idx hf := by
  dsimp only [sramWords4]
  rw [show s₁ ⟨idx, by omega⟩ = s₂ ⟨idx, by omega⟩ from h 0 (by omega),
    h 1 (by omega), h 2 (by omega), h 3 (by omega)]

private theorem ct_sram_sw4 {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    {regs : RegFile 32} {m : GhashMemState} {csrs : CsrFile 32}
    (hdma : GhashDmaValid cfg m.dmaBase m.dmaWords)
    {pc idx : Nat} {base r0 r1 r2 r3 : Reg} {o0 o1 o2 o3 : Int64}
    (hpc : pc + 8 < 2 ^ 32) (hfit : idx + 3 < 844)
    (ha0 : regs.get base + o0.toBitVec.setWidth 32 = 0x02D0#32 + BitVec.ofNat 32 (4 * idx))
    (ha1 : regs.get base + o1.toBitVec.setWidth 32 = 0x02D0#32 + BitVec.ofNat 32 (4 * (idx + 1)))
    (ha2 : regs.get base + o2.toBitVec.setWidth 32 = 0x02D0#32 + BitVec.ofNat 32 (4 * (idx + 2)))
    (ha3 : regs.get base + o3.toBitVec.setWidth 32 = 0x02D0#32 + BitVec.ofNat 32 (4 * (idx + 3)))
    (hfd0 : fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat pc) =
      some (2, ⟨.SW r0 { base := base, offset := .int64 o0 }⟩))
    (hfd1 : fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat (pc + 2)) =
      some (2, ⟨.SW r1 { base := base, offset := .int64 o1 }⟩))
    (hfd2 : fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat (pc + 4)) =
      some (2, ⟨.SW r2 { base := base, offset := .int64 o2 }⟩))
    (hfd3 : fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat (pc + 6)) =
      some (2, ⟨.SW r3 { base := base, offset := .int64 o3 }⟩)) :
    let a := 0x02D0#32 + BitVec.ofNat 32 (4 * idx)
    let m' := { m with
      sram := sramSet4 m.sram idx hfit (regs.get r0, regs.get r1, regs.get r2, regs.get r3) }
    CtReach ⟨⟨regs, mkGhashMem m, csrs⟩, Int64.ofNat pc⟩
      ⟨⟨regs, mkGhashMem m', csrs⟩, Int64.ofNat (pc + 8)⟩
      [ .fetch (BitVec.ofNat 32 pc) 2, .store a .W32,
        .fetch (BitVec.ofNat 32 (pc + 2)) 2, .store (a + 4#32) .W32,
        .fetch (BitVec.ofNat 32 (pc + 4)) 2, .store (a + 8#32) .W32,
        .fetch (BitVec.ofNat 32 (pc + 6)) 2, .store (a + 12#32) .W32 ] := by
  let sm1 := { m with sram := wordArrSet m.sram ⟨idx, by omega⟩ (regs.get r0) }
  let sm2 := { sm1 with sram := wordArrSet sm1.sram ⟨idx + 1, by omega⟩ (regs.get r1) }
  let sm3 := { sm2 with sram := wordArrSet sm2.sram ⟨idx + 2, by omega⟩ (regs.get r2) }
  have i0 := ct_sw_sram_f (idx := ⟨idx, by omega⟩) (regs := regs) (m := m) (csrs := csrs)
    hcfg hdma hfd0 ha0 (by omega)
  have i1 := ct_sw_sram_f (idx := ⟨idx + 1, by omega⟩) (regs := regs) (m := sm1) (csrs := csrs)
    hcfg hdma hfd1 ha1 (by omega)
  have i2 := ct_sw_sram_f (idx := ⟨idx + 2, by omega⟩) (regs := regs) (m := sm2) (csrs := csrs)
    hcfg hdma hfd2 ha2 (by omega)
  have i3 := ct_sw_sram_f (idx := ⟨idx + 3, by omega⟩) (regs := regs) (m := sm3) (csrs := csrs)
    hcfg hdma hfd3 ha3 (by omega)
  simpa only [sm3, sm2, sm1, sramSet4, List.cons_append, List.nil_append,
    ← sramAddr_add4 idx 1, ← sramAddr_add4 idx 2, ← sramAddr_add4 idx 3] using
    i0.trans (i1.trans (i2.trans i3))

private theorem ct_sram_lw4 {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    {regs : RegFile 32} {m : GhashMemState} {csrs : CsrFile 32}
    (hdma : GhashDmaValid cfg m.dmaBase m.dmaWords)
    {pc idx : Nat} {base : Reg} {o0 o1 o2 o3 : Int64}
    (hpc : pc + 8 < 2 ^ 32) (hfit : idx + 3 < 844)
    (hb8 : base ≠ .x8) (hb9 : base ≠ .x9) (hb10 : base ≠ .x10)
    (ha0 : regs.get base + o0.toBitVec.setWidth 32 = 0x02D0#32 + BitVec.ofNat 32 (4 * idx))
    (ha1 : regs.get base + o1.toBitVec.setWidth 32 = 0x02D0#32 + BitVec.ofNat 32 (4 * (idx + 1)))
    (ha2 : regs.get base + o2.toBitVec.setWidth 32 = 0x02D0#32 + BitVec.ofNat 32 (4 * (idx + 2)))
    (ha3 : regs.get base + o3.toBitVec.setWidth 32 = 0x02D0#32 + BitVec.ofNat 32 (4 * (idx + 3)))
    (hfd0 : fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat pc) =
      some (2, ⟨.LW .x8 { base := base, offset := .int64 o0 }⟩))
    (hfd1 : fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat (pc + 2)) =
      some (2, ⟨.LW .x9 { base := base, offset := .int64 o1 }⟩))
    (hfd2 : fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat (pc + 4)) =
      some (2, ⟨.LW .x10 { base := base, offset := .int64 o2 }⟩))
    (hfd3 : fetchDecode Config.rv32imc ghashImg 0#32 (Int64.ofNat (pc + 6)) =
      some (2, ⟨.LW .x11 { base := base, offset := .int64 o3 }⟩)) :
    let a := 0x02D0#32 + BitVec.ofNat 32 (4 * idx)
    let r' := (((regs.set .x8 (m.sram ⟨idx, by omega⟩)).set .x9 (m.sram ⟨idx + 1, by omega⟩)).set
      .x10 (m.sram ⟨idx + 2, by omega⟩)).set .x11 (m.sram ⟨idx + 3, by omega⟩)
    CtReach ⟨⟨regs, mkGhashMem m, csrs⟩, Int64.ofNat pc⟩
      ⟨⟨r', mkGhashMem m, csrs⟩, Int64.ofNat (pc + 8)⟩
      [ .fetch (BitVec.ofNat 32 pc) 2, .load a .W32,
        .fetch (BitVec.ofNat 32 (pc + 2)) 2, .load (a + 4#32) .W32,
        .fetch (BitVec.ofNat 32 (pc + 4)) 2, .load (a + 8#32) .W32,
        .fetch (BitVec.ofNat 32 (pc + 6)) 2, .load (a + 12#32) .W32 ] := by
  let r1 := regs.set .x8 (m.sram ⟨idx, by omega⟩)
  let r2 := r1.set .x9 (m.sram ⟨idx + 1, by omega⟩)
  let r3 := r2.set .x10 (m.sram ⟨idx + 2, by omega⟩)
  have i0 := ct_lw_sram_f (idx := ⟨idx, by omega⟩) (regs := regs) (m := m) (csrs := csrs)
    hcfg hdma hfd0 ha0 (by omega)
  have i1 := ct_lw_sram_f (idx := ⟨idx + 1, by omega⟩) (regs := r1) (m := m) (csrs := csrs)
    hcfg hdma hfd1 (by
        simp only [r1, RegFile.get_set_of_ne _ (Ne.symm hb8)]
        exact ha1) (by omega)
  have i2 := ct_lw_sram_f (idx := ⟨idx + 2, by omega⟩) (regs := r2) (m := m) (csrs := csrs)
    hcfg hdma hfd2
    (by
      simp only [r2, r1, RegFile.get_set_of_ne _ (Ne.symm hb9),
        RegFile.get_set_of_ne _ (Ne.symm hb8)]
      exact ha2) (by omega)
  have i3 := ct_lw_sram_f (idx := ⟨idx + 3, by omega⟩) (regs := r3) (m := m) (csrs := csrs)
    hcfg hdma hfd3
    (by
      simp only [r3, r2, r1, RegFile.get_set_of_ne _ (Ne.symm hb10),
        RegFile.get_set_of_ne _ (Ne.symm hb9), RegFile.get_set_of_ne _ (Ne.symm hb8)]
      exact ha3)
    (by omega)
  simpa only [r3, r2, r1, List.cons_append, List.nil_append,
    ← sramAddr_add4 idx 1, ← sramAddr_add4 idx 2, ← sramAddr_add4 idx 3] using
    i0.trans (i1.trans (i2.trans i3))

/-! ## 3. Power-of-2 & Gray-Tree Loop Proofs -/

private theorem bt_pow2_iter {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    {regs : RegFile 32} {m : GhashMemState} {csrs : CsrFile 32}
    (hdma : GhashDmaValid cfg m.dmaBase m.dmaWords)
    {base p : Nat} (hfit : base + 4 * p + 3 < 844) (hpPos : 0 < p) (hpLt : p ≤ 32)
    (hgp : regs.get .x3 = 0xE1000000#32)
    (ha2 : regs.get .x12 = 0x02D0#32 + BitVec.ofNat 32 (4 * base))
    (ha3 : regs.get .x13 = BitVec.ofNat 32 p) :
    let v : BioWords4 := (regs.get .x8, regs.get .x9, regs.get .x10, regs.get .x11)
    let v' := mulXWords4 v
    let m' := { m with sram := sramSet4 m.sram (base + 4 * p) hfit v }
    let cont : Bool := decide (1 < p)
    ∃ regs' : RegFile 32,
      CtReach ⟨⟨regs, mkGhashMem m, csrs⟩, Int64.ofNat 0x238⟩
        ⟨⟨regs', mkGhashMem m', csrs⟩, Int64.ofNat (if cont then 0x238 else 0x272)⟩
        (btPow2IterLeak base p cont) ∧
      (regs'.get .x8, regs'.get .x9, regs'.get .x10, regs'.get .x11) = v' ∧
      regs'.get .x13 = BitVec.ofNat 32 (p / 2) ∧
      (∀ r : Reg, r ≠ .x8 → r ≠ .x9 → r ≠ .x10 → r ≠ .x11 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 →
        regs'.get r = regs.get r) := by
  let w0 := regs.get .x8
  let w1 := regs.get .x9
  let w2 := regs.get .x10
  let w3 := regs.get .x11
  let ps4 := regs.get .x13 <<< 4
  let ptr := 0x02D0#32 + BitVec.ofNat 32 (4 * (base + 4 * p))
  have ha5 : ps4 + regs.get .x12 = ptr := by
    dsimp only [ps4, ptr]
    rw [ha3, ha2]
    wnf_omega
  let r0 := regs.set .x15 ps4
  let r1 := r0.set .x15 ptr
  let m' := { m with sram := sramSet4 m.sram (base + 4 * p) hfit (w0, w1, w2, w3) }
  let b0 := w0 &&& 1#32
  let negB := 0#32 - b0
  let mask := negB &&& 0xE1000000#32
  let w0r := w0 >>> 1
  let w1s := w1 <<< 31
  let w0' := w0r ||| w1s
  let w1r := w1 >>> 1
  let w2s := w2 <<< 31
  let w1' := w1r ||| w2s
  let w2r := w2 >>> 1
  let w3s := w3 <<< 31
  let w2' := w2r ||| w3s
  let w3r := w3 >>> 1
  let w3' := w3r ^^^ mask
  let p2 := BitVec.ofNat 32 (p / 2)
  have hsh : regs.get .x13 >>> 1 = p2 := by
    rw [ha3]
    apply BitVec.eq_of_toNat_eq
    simp [p2, BitVec.toNat_ushiftRight]
    omega
  let r2 := r1.set .x14 w0
  let r3 := r2.set .x14 b0
  let r4 := r3.set .x14 negB
  let r5 := r4.set .x14 mask
  let r6 := r5.set .x8 w0r
  let r7 := r6.set .x15 w1s
  let r8 := r7.set .x8 w0'
  let r9 := r8.set .x9 w1r
  let r10 := r9.set .x15 w2s
  let r11 := r10.set .x9 w1'
  let r12 := r11.set .x10 w2r
  let r13 := r12.set .x15 w3s
  let r14 := r13.set .x10 w2'
  let r15 := r14.set .x11 w3r
  let r16 := r15.set .x11 w3'
  let r17 := r16.set .x13 p2
  have i0 := ct_slli_v (d := ⟨regs, mkGhashMem m, csrs⟩) (v := ps4) dec_0x238.1 rfl
  have i1 := ct_add_v (d := ⟨r0, mkGhashMem m, csrs⟩) (v := ptr) dec_0x23c.1 ha5.symm
  have iSw := ct_sram_sw4 hcfg hdma (regs := r1) (m := m) (csrs := csrs)
    (pc := 0x23e) (idx := base + 4 * p) (by decide) hfit
    (by simp [r1, ptr]) (by simpa [r1] using sramAddr_add4 (base + 4 * p) 1)
    (by simpa [r1] using sramAddr_add4 (base + 4 * p) 2)
    (by simpa [r1] using sramAddr_add4 (base + 4 * p) 3)
    dec_0x23e.1 dec_0x240.1 dec_0x242.1 dec_0x244.1
  have i6 := ct_add_v (d := ⟨r1, mkGhashMem m', csrs⟩) (v := w0) dec_0x246.1 (by simp [w0, r1, r0])
  have i7 := ct_andi_v (d := ⟨r2, mkGhashMem m', csrs⟩) (v := b0) dec_0x248.1 (by simp [r2, b0])
  have i8 := ct_sub_v (d := ⟨r3, mkGhashMem m', csrs⟩) (v := negB) dec_0x24a.1 (by simp [r3, negB])
  have i9 := ct_and_v (d := ⟨r4, mkGhashMem m', csrs⟩) (v := mask) dec_0x24e.1
    (by simp [r4, r3, r2, r1, r0, mask, hgp])
  have i10 := ct_srli_v (d := ⟨r5, mkGhashMem m', csrs⟩) (v := w0r) dec_0x252.1
    (by simp [r5, r4, r3, r2, r1, r0, w0r, w0])
  have i11 := ct_slli_v (d := ⟨r6, mkGhashMem m', csrs⟩) (v := w1s) dec_0x254.1
    (by simp [r6, r5, r4, r3, r2, r1, r0, w1s, w1])
  have i12 := ct_or_v (d := ⟨r7, mkGhashMem m', csrs⟩) (v := w0') dec_0x258.1
    (by simp [r7, r6, w0'])
  have i13 := ct_srli_v (d := ⟨r8, mkGhashMem m', csrs⟩) (v := w1r) dec_0x25a.1
    (by simp [r8, r7, r6, r5, r4, r3, r2, r1, r0, w1r, w1])
  have i14 := ct_slli_v (d := ⟨r9, mkGhashMem m', csrs⟩) (v := w2s) dec_0x25c.1
    (by simp [r9, r8, r7, r6, r5, r4, r3, r2, r1, r0, w2s, w2])
  have i15 := ct_or_v (d := ⟨r10, mkGhashMem m', csrs⟩) (v := w1') dec_0x260.1
    (by simp [r10, r9, w1'])
  have i16 := ct_srli_v (d := ⟨r11, mkGhashMem m', csrs⟩) (v := w2r) dec_0x262.1
    (by simp [r11, r10, r9, r8, r7, r6, r5, r4, r3, r2, r1, r0, w2r, w2])
  have i17 := ct_slli_v (d := ⟨r12, mkGhashMem m', csrs⟩) (v := w3s) dec_0x264.1
    (by simp [r12, r11, r10, r9, r8, r7, r6, r5, r4, r3, r2, r1, r0, w3s, w3])
  have i18 := ct_or_v (d := ⟨r13, mkGhashMem m', csrs⟩) (v := w2') dec_0x268.1
    (by simp [r13, r12, w2'])
  have i19 := ct_srli_v (d := ⟨r14, mkGhashMem m', csrs⟩) (v := w3r) dec_0x26a.1
    (by simp [r14, r13, r12, r11, r10, r9, r8, r7, r6, r5, r4, r3, r2, r1, r0, w3r, w3])
  have i20 := ct_xor_v (d := ⟨r15, mkGhashMem m', csrs⟩) (v := w3') dec_0x26c.1
    (by simp [r15, r14, r13, r12, r11, r10, r9, r8, r7, r6, r5, w3'])
  have i21 := ct_srli_v (d := ⟨r16, mkGhashMem m', csrs⟩) (v := p2) dec_0x26e.1 (by
    simp only [r16, r15, r14, r13, r12, r11, r10, r9, r8, r7, r6, r5, r4, r3, r2, r1, r0,
      RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    exact hsh.symm)
  have htk : (p2 != 0#32) = decide (1 < p) := by
    by_cases h1 : 1 < p
    · simp only [decide_eq_true h1, bne_iff_ne, ne_eq]
      intro heq
      have := congrArg BitVec.toNat heq
      simp [p2] at this
      omega
    · rw [decide_eq_false h1]
      simp [p2, show p / 2 = 0 by omega]
  have i22 := ct_branch (d := ⟨r17, mkGhashMem m', csrs⟩) (pc := 0x270) (sz := 2) (tgt := 0x238)
    (taken := decide (1 < p)) (by omega) (by omega) (by omega) dec_0x270.1
    (Or.inr (Or.inl ⟨.x13, .x0, -56, rfl, by simp [r17, htk], by decide⟩))
  have hall : CtReach ⟨⟨regs, mkGhashMem m, csrs⟩, Int64.ofNat 0x238⟩
      ⟨⟨r17, mkGhashMem m', csrs⟩, Int64.ofNat (if decide (1 < p) then 0x238 else 0x272)⟩
      (btPow2IterLeak base p (decide (1 < p))) := by
    have hSw := iSw
    dsimp only at hSw
    simp only [r1, r0, RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true] at hSw
    have h0 := i0.trans (i1.trans (hSw.trans (i6.trans (i7.trans (i8.trans (i9.trans (i10.trans
      (i11.trans (i12.trans (i13.trans (i14.trans (i15.trans (i16.trans (i17.trans (i18.trans
      (i19.trans (i20.trans (i21.trans i22))))))))))))))))))
    simpa only [btPow2IterLeak, List.cons_append, List.nil_append] using h0
  refine ⟨r17, hall, ?_, by simp [r17, p2], ?_⟩
  · simp [r17, r16, r15, r14, r13, r12, r11, r10, r9, r8, w0', w1', w2', w3', w0r, w1r, w2r, w3r,
      w1s, w2s, w3s, mask, negB, b0, w0, w1, w2, w3, mulXWords4]
  intro r h8 h9 h10 h11 h13 h14 h15
  simp only [r17, r16, r15, r14, r13, r12, r11, r10, r9, r8, r7, r6, r5, r4, r3, r2, r1, r0,
    RegFile.get_set_of_ne _ (Ne.symm h8), RegFile.get_set_of_ne _ (Ne.symm h9),
    RegFile.get_set_of_ne _ (Ne.symm h10), RegFile.get_set_of_ne _ (Ne.symm h11),
    RegFile.get_set_of_ne _ (Ne.symm h13), RegFile.get_set_of_ne _ (Ne.symm h14),
    RegFile.get_set_of_ne _ (Ne.symm h15)]

private theorem bt_pow2_loop {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    {base w : Nat} (hw : w ≤ 6) (hfit : base + 4 * 2 ^ w ≤ 844) :
    ∀ (rem : Nat) (_hrem : 1 ≤ rem) (_hremLe : rem ≤ w)
      (regs : RegFile 32) (m : GhashMemState) (csrs : CsrFile 32) (v : BitVec 128),
      GhashDmaValid cfg m.dmaBase m.dmaWords →
      regs.get .x3 = 0xE1000000#32 →
      regs.get .x12 = 0x02D0#32 + BitVec.ofNat 32 (4 * base) →
      regs.get .x13 = BitVec.ofNat 32 (2 ^ (rem - 1)) →
      (regs.get .x8, regs.get .x9, regs.get .x10, regs.get .x11) = bv128ToWords4 v →
      ∃ (regs' : RegFile 32) (sram' : Fin 844 → BitVec 32),
        CtReach ⟨⟨regs, mkGhashMem m, csrs⟩, Int64.ofNat 0x238⟩
          ⟨⟨regs', mkGhashMem { m with sram := sram' }, csrs⟩, Int64.ofNat 0x272⟩
          (btPow2Leak base rem) ∧
        (regs'.get .x8, regs'.get .x9, regs'.get .x10, regs'.get .x11) =
          bv128ToWords4 (mulXIter rem v) ∧
        (∀ j < rem, (hf : base + 4 * 2 ^ j + 3 < 844) →
          sramWords4 sram' (base + 4 * 2 ^ j) hf = bv128ToWords4 (mulXIter (rem - 1 - j) v)) ∧
        (∀ i : Fin 844, (∀ j < rem, i.val < base + 4 * 2 ^ j ∨ base + 4 * 2 ^ j + 4 ≤ i.val) →
          sram' i = m.sram i) ∧
        (∀ r : Reg, r ≠ .x8 → r ≠ .x9 → r ≠ .x10 → r ≠ .x11 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 →
          regs'.get r = regs.get r) := by
  intro rem
  induction rem with
  | zero =>
    intro h
    omega
  | succ k ih =>
    intro _ hkLe regs m csrs v hdma hgp ha2 ha3 hv
    have hpLt : 2 ^ k < 2 ^ w := Nat.pow_lt_pow_right (by decide) (by omega)
    have hp32 : 2 ^ k ≤ 32 := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 5 by omega)
    have hf0 : base + 4 * 2 ^ k + 3 < 844 := by omega
    obtain ⟨r1, hStep, hV1, hA3', hFr1⟩ :=
      bt_pow2_iter hcfg hdma hf0 (Nat.two_pow_pos k) hp32 hgp ha2 ha3
    have hV1' :
        (r1.get .x8, r1.get .x9, r1.get .x10, r1.get .x11) = bv128ToWords4 (mulX128 v) := by
      rw [hV1, hv]
      apply words4ToBv128_inj
      rw [words4ToBv128_mulXWords4, words4ToBv128_bv128ToWords4, words4ToBv128_bv128ToWords4]
    cases k with
    | zero =>
      simp only [Nat.pow_zero, show decide (1 < 1) = false from rfl, Bool.false_eq_true,
        ↓reduceIte] at hStep
      refine ⟨r1, _, hStep, by simpa [mulXIter] using hV1', ?_, ?_, hFr1⟩
      · intro j hj hf
        have hj0 : j = 0 := by omega
        subst hj0
        simpa [hv, mulXIter] using sramWords4_sramSet4_same m.sram (base + 4 * 1) hf _
      · intro i hout
        exact sramSet4_apply_outside m.sram (base + 4 * 1) hf0 _ i (hout 0 (by omega))
    | succ k' =>
      have hgt1 : decide (1 < 2 ^ (k' + 1)) = true :=
        decide_eq_true (Nat.lt_of_lt_of_le (by decide) (Nat.le_self_pow (by omega) 2))
      simp only [hgt1, ↓reduceIte] at hStep
      rw [show 2 ^ (k' + 1) / 2 = 2 ^ k' by
        rw [Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]] at hA3'
      let sram1 := sramSet4 m.sram (base + 4 * 2 ^ (k' + 1)) hf0
        (regs.get .x8, regs.get .x9, regs.get .x10, regs.get .x11)
      obtain ⟨r2, sram2, hTail, hV2, hTab2, hSramFr2, hFr2⟩ :=
        ih (by omega) (by omega) r1 { m with sram := sram1 } csrs (mulX128 v) hdma
          (by rw [hFr1 .x3 (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide), hgp])
          (by rw [hFr1 .x12 (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide), ha2])
          hA3' hV1'
      refine ⟨r2, sram2, hStep.trans hTail, by rw [hV2, ← mulXIter_succ_right], ?_, ?_,
        fun r h8 h9 h10 h11 h13 h14 h15 =>
          (hFr2 r h8 h9 h10 h11 h13 h14 h15).trans (hFr1 r h8 h9 h10 h11 h13 h14 h15)⟩
      · intro j hj hf
        by_cases heq : j = k' + 1
        · subst heq
          rw [sramWords4_congr (s₂ := sram1) hf fun t ht => hSramFr2 _ fun l hl =>
            Or.inr (by
                dsimp only
                have := Nat.pow_lt_pow_right (by decide : 1 < 2) hl
                omega)]
          simpa [sram1, hv, mulXIter] using sramWords4_sramSet4_same m.sram _ hf0
            (regs.get .x8, regs.get .x9, regs.get .x10, regs.get .x11)
        · rw [hTab2 j (by omega) hf, ← mulXIter_succ_right,
            show k' + 1 - 1 - j + 1 = k' + 1 + 1 - 1 - j by omega]
      · intro i hout
        rw [hSramFr2 i (fun j hj => hout j (by omega))]
        exact sramSet4_apply_outside m.sram (base + 4 * 2 ^ (k' + 1)) hf0 _ i
          (hout (k' + 1) (by omega))

private theorem bt_inner_iter {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    {regs : RegFile 32} {m : GhashMemState} {csrs : CsrFile 32}
    (hdma : GhashDmaValid cfg m.dmaBase m.dmaWords)
    {base p j : Nat} (hj : j < p) (hfit : base + 4 * (p + j) + 3 < 844)
    (ht1 : regs.get .x6 = 0x02D0#32 + BitVec.ofNat 32 (4 * (base + 4 * p)))
    (ha5 : regs.get .x15 = 0x02D0#32 + BitVec.ofNat 32 (4 * (base + 4 * j)))
    (ha3 : regs.get .x13 = 0x02D0#32 + BitVec.ofNat 32 (4 * (base + 4 * (p + j)))) :
    let pv : BioWords4 := (regs.get .x8, regs.get .x9, regs.get .x10, regs.get .x11)
    let jv := sramWords4 m.sram (base + 4 * j) (by omega)
    let m' := { m with sram := sramSet4 m.sram (base + 4 * (p + j)) hfit (BioWords4.xor jv pv) }
    let cont : Bool := decide (j + 1 < p)
    ∃ regs' : RegFile 32,
      CtReach ⟨⟨regs, mkGhashMem m, csrs⟩, Int64.ofNat 0x292⟩
        ⟨⟨regs', mkGhashMem m', csrs⟩, Int64.ofNat (if cont then 0x292 else 0x2b2)⟩
        (btInnerIterLeak base p j cont) ∧
      regs'.get .x15 = 0x02D0#32 + BitVec.ofNat 32 (4 * (base + 4 * (j + 1))) ∧
      regs'.get .x13 = 0x02D0#32 + BitVec.ofNat 32 (4 * (base + 4 * (p + (j + 1)))) ∧
      (∀ r : Reg, r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → regs'.get r = regs.get r) := by
  have hdisj (k : Nat) (hk : k < 4) (l : Nat) (hl : l < k) :
      (⟨base + 4 * j + k, by omega⟩ : Fin 844) ≠ ⟨base + 4 * (p + j) + l, by omega⟩ := fun heq => by
    have := congrArg Fin.val heq
    dsimp only at this
    omega
  let s0 := m.sram ⟨base + 4 * j, by omega⟩
  let s1 := m.sram ⟨base + 4 * j + 1, by omega⟩
  let s2 := m.sram ⟨base + 4 * j + 2, by omega⟩
  let s3 := m.sram ⟨base + 4 * j + 3, by omega⟩
  let y0 := s0 ^^^ regs.get .x8
  let y1 := s1 ^^^ regs.get .x9
  let y2 := s2 ^^^ regs.get .x10
  let y3 := s3 ^^^ regs.get .x11
  let m1 := { m with sram := wordArrSet m.sram ⟨base + 4 * (p + j), by omega⟩ y0 }
  let m2 := { m1 with sram := wordArrSet m1.sram ⟨base + 4 * (p + j) + 1, by omega⟩ y1 }
  let m3 := { m2 with sram := wordArrSet m2.sram ⟨base + 4 * (p + j) + 2, by omega⟩ y2 }
  let m4 := { m3 with sram := wordArrSet m3.sram ⟨base + 4 * (p + j) + 3, by omega⟩ y3 }
  let r1 := regs.set .x14 s0
  let r2 := r1.set .x14 y0
  let r3 := r2.set .x14 s1
  let r4 := r3.set .x14 y1
  let r5 := r4.set .x14 s2
  let r6 := r5.set .x14 y2
  let r7 := r6.set .x14 s3
  let r8 := r7.set .x14 y3
  let ha5'v := 0x02D0#32 + BitVec.ofNat 32 (4 * (base + 4 * (j + 1)))
  let ha3'v := 0x02D0#32 + BitVec.ofNat 32 (4 * (base + 4 * (p + (j + 1))))
  let r9 := r8.set .x15 ha5'v
  let r10 := r9.set .x13 ha3'v
  have hAdd16 (k : Nat) :
      0x02D0#32 + BitVec.ofNat 32 (4 * k) + (16 : Int64).toBitVec.setWidth 32 =
        0x02D0#32 + BitVec.ofNat 32 (4 * (k + 4)) := by
    simpa [Nat.mul_add] using sramAddr_add4 k 4
  have ha5' : regs.get .x15 + (16 : Int64).toBitVec.setWidth 32 = ha5'v := by
    rw [ha5, hAdd16]
    exact congrArg (0x02D0#32 + BitVec.ofNat 32 ·) (by omega)
  have ha3' : regs.get .x13 + (16 : Int64).toBitVec.setWidth 32 = ha3'v := by
    rw [ha3, hAdd16]
    exact congrArg (0x02D0#32 + BitVec.ofNat 32 ·) (by omega)
  have i0 := ct_lw_sram_f (idx := ⟨base + 4 * j, by omega⟩) (regs := regs) (csrs := csrs) hcfg hdma
    dec_0x292.1 (by simp [ha5])
  have i1 := ct_xor_v (d := ⟨r1, mkGhashMem m, csrs⟩) (v := y0) dec_0x294.1 (by simp [r1, y0])
  have i2 := ct_sw_sram_f (idx := ⟨base + 4 * (p + j), by omega⟩) (regs := r2) (csrs := csrs)
    hcfg hdma dec_0x296.1 (by simp [r2, r1, ha3])
  rw [show wordArrSet m.sram ⟨base + 4 * (p + j), by omega⟩ (r2.get .x14) = m1.sram by
    simp [m1, r2]] at i2
  have i3 := ct_lw_sram_f (idx := ⟨base + 4 * j + 1, by omega⟩) (regs := r2) (m := m1)
    (csrs := csrs) hcfg hdma dec_0x298.1
    (by simpa [r2, r1, ha5] using sramAddr_add4 (base + 4 * j) 1)
  rw [show m1.sram ⟨base + 4 * j + 1, by omega⟩ = s1 from
    wordArrSet_ne _ (hdisj 1 (by omega) 0 (by omega)) _] at i3
  have i4 := ct_xor_v (d := ⟨r3, mkGhashMem m1, csrs⟩) (v := y1) dec_0x29a.1
    (by simp [r3, r2, r1, y1])
  have i5 := ct_sw_sram_f (idx := ⟨base + 4 * (p + j) + 1, by omega⟩) (regs := r4) (m := m1)
    (csrs := csrs) hcfg hdma dec_0x29c.1
    (by simpa [r4, r3, r2, r1, ha3] using sramAddr_add4 (base + 4 * (p + j)) 1)
  rw [show wordArrSet m1.sram ⟨base + 4 * (p + j) + 1, by omega⟩ (r4.get .x14) = m2.sram by
    simp [m2, r4]] at i5
  have i6 := ct_lw_sram_f (idx := ⟨base + 4 * j + 2, by omega⟩) (regs := r4) (m := m2)
    (csrs := csrs) hcfg hdma dec_0x29e.1
    (by simpa [r4, r3, r2, r1, ha5] using sramAddr_add4 (base + 4 * j) 2)
  rw [show m2.sram ⟨base + 4 * j + 2, by omega⟩ = s2 by
    dsimp only [m2, m1]
    rw [wordArrSet_ne _ (hdisj 2 (by omega) 1 (by omega)),
      wordArrSet_ne _ (by simpa using hdisj 2 (by omega) 0 (by omega))]] at i6
  have i7 := ct_xor_v (d := ⟨r5, mkGhashMem m2, csrs⟩) (v := y2) dec_0x2a0.1
    (by simp [r5, r4, r3, r2, r1, y2])
  have i8 := ct_sw_sram_f (idx := ⟨base + 4 * (p + j) + 2, by omega⟩) (regs := r6) (m := m2)
    (csrs := csrs) hcfg hdma dec_0x2a2.1
    (by simpa [r6, r5, r4, r3, r2, r1, ha3] using sramAddr_add4 (base + 4 * (p + j)) 2)
  rw [show wordArrSet m2.sram ⟨base + 4 * (p + j) + 2, by omega⟩ (r6.get .x14) = m3.sram by
    simp [m3, r6]] at i8
  have i9 := ct_lw_sram_f (idx := ⟨base + 4 * j + 3, by omega⟩) (regs := r6) (m := m3)
    (csrs := csrs) hcfg hdma dec_0x2a4.1
    (by simpa [r6, r5, r4, r3, r2, r1, ha5] using sramAddr_add4 (base + 4 * j) 3)
  rw [show m3.sram ⟨base + 4 * j + 3, by omega⟩ = s3 by
    dsimp only [m3, m2, m1]
    rw [wordArrSet_ne _ (hdisj 3 (by omega) 2 (by omega)),
      wordArrSet_ne _ (hdisj 3 (by omega) 1 (by omega)),
      wordArrSet_ne _ (by simpa using hdisj 3 (by omega) 0 (by omega))]] at i9
  have i10 := ct_xor_v (d := ⟨r7, mkGhashMem m3, csrs⟩) (v := y3) dec_0x2a6.1
    (by simp [r7, r6, r5, r4, r3, r2, r1, y3])
  have i11 := ct_sw_sram_f (idx := ⟨base + 4 * (p + j) + 3, by omega⟩) (regs := r8) (m := m3)
    (csrs := csrs) hcfg hdma dec_0x2a8.1
    (by simpa [r8, r7, r6, r5, r4, r3, r2, r1, ha3] using sramAddr_add4 (base + 4 * (p + j)) 3)
  rw [show wordArrSet m3.sram ⟨base + 4 * (p + j) + 3, by omega⟩ (r8.get .x14) = m4.sram by
    simp [m4, r8]] at i11
  have i12 := ct_addi_v (d := ⟨r8, mkGhashMem m4, csrs⟩) (v := ha5'v) dec_0x2aa.1 (by
    simp only [r8, r7, r6, r5, r4, r3, r2, r1, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
      not_false_eq_true]
    exact ha5'.symm)
  have i13 := ct_addi_v (d := ⟨r9, mkGhashMem m4, csrs⟩) (v := ha3'v) dec_0x2ac.1 (by
    simp only [r9, r8, r7, r6, r5, r4, r3, r2, r1, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
      not_false_eq_true]
    exact ha3'.symm)
  have hslt : ha5'v.slt (0x02D0#32 + BitVec.ofNat 32 (4 * (base + 4 * p))) =
      decide (j + 1 < p) := by
    have ha : ha5'v.toNat = 720 + 4 * (base + 4 * (j + 1)) := by
      simp only [ha5'v, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hb : (0x02D0#32 + BitVec.ofNat 32 (4 * (base + 4 * p))).toNat =
        720 + 4 * (base + 4 * p) := by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          omega
    simp only [BitVec.slt, BitVec.toInt_eq_toNat_of_lt (by omega : 2 * ha5'v.toNat < 2 ^ 32),
      BitVec.toInt_eq_toNat_of_lt
        (by omega : 2 * (0x02D0#32 + BitVec.ofNat 32 (4 * (base + 4 * p))).toNat < 2 ^ 32),
      Int.ofNat_lt, ha, hb]
    exact decide_eq_decide.mpr (by omega)
  have i14 := ct_branch (d := ⟨r10, mkGhashMem m4, csrs⟩) (pc := 0x2ae) (sz := 4) (tgt := 0x292)
    (taken := decide (j + 1 < p)) (by omega) (by omega) (by omega) dec_0x2ae.1
    (Or.inr (Or.inr (Or.inl ⟨.x15, .x6, -28, rfl, by
      simp only [r10, r9, r8, r7, r6, r5, r4, r3, r2, r1, RegFile.get_set_same,
        RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, ht1]
      exact hslt,
      by decide⟩)))
  have hall : CtReach ⟨⟨regs, mkGhashMem m, csrs⟩, Int64.ofNat 0x292⟩
      ⟨⟨r10, mkGhashMem m4, csrs⟩, Int64.ofNat (if decide (j + 1 < p) then 0x292 else 0x2b2)⟩
      (btInnerIterLeak base p j (decide (j + 1 < p))) := by
    have h0 := i0.trans (i1.trans (i2.trans (i3.trans (i4.trans (i5.trans (i6.trans (i7.trans
      (i8.trans (i9.trans (i10.trans (i11.trans (i12.trans (i13.trans i14)))))))))))))
    simpa only [btInnerIterLeak, List.cons_append, List.nil_append,
      ← sramAddr_add4 (base + 4 * j) 1, ← sramAddr_add4 (base + 4 * j) 2,
      ← sramAddr_add4 (base + 4 * j) 3, ← sramAddr_add4 (base + 4 * (p + j)) 1,
      ← sramAddr_add4 (base + 4 * (p + j)) 2, ← sramAddr_add4 (base + 4 * (p + j)) 3] using h0
  refine ⟨r10, hall, by simp [r10, r9, ha5'v], by simp [r10, ha3'v], fun r h13 h14 h15 => ?_⟩
  simp only [r10, r9, r8, r7, r6, r5, r4, r3, r2, r1,
    RegFile.get_set_of_ne _ (Ne.symm h13), RegFile.get_set_of_ne _ (Ne.symm h14),
    RegFile.get_set_of_ne _ (Ne.symm h15)]

private theorem bt_inner_loop {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    {base p w m0 : Nat} {v : BitVec 128}
    (hp : p = 2 ^ m0) (hfit : base + 4 * (2 * p) ≤ 844) :
    ∀ (rem j : Nat) (_hrem : 1 ≤ rem) (_hsum : j + rem = p)
      (regs : RegFile 32) (m : GhashMemState) (csrs : CsrFile 32),
      GhashDmaValid cfg m.dmaBase m.dmaWords →
      regs.get .x6 = 0x02D0#32 + BitVec.ofNat 32 (4 * (base + 4 * p)) →
      regs.get .x15 = 0x02D0#32 + BitVec.ofNat 32 (4 * (base + 4 * j)) →
      regs.get .x13 = 0x02D0#32 + BitVec.ofNat 32 (4 * (base + 4 * (p + j))) →
      (regs.get .x8, regs.get .x9, regs.get .x10, regs.get .x11) = shoupTableEntry v w p →
      (∀ idx < p, (hf : base + 4 * idx + 3 < 844) →
        sramWords4 m.sram (base + 4 * idx) hf = shoupTableEntry v w idx) →
      ∃ (regs' : RegFile 32) (sram' : Fin 844 → BitVec 32),
        CtReach ⟨⟨regs, mkGhashMem m, csrs⟩, Int64.ofNat 0x292⟩
          ⟨⟨regs', mkGhashMem { m with sram := sram' }, csrs⟩, Int64.ofNat 0x2b2⟩
          (btInnerLeak base p j rem) ∧
        (∀ idx, j ≤ idx → idx < p → (hf : base + 4 * (p + idx) + 3 < 844) →
          sramWords4 sram' (base + 4 * (p + idx)) hf = shoupTableEntry v w (p + idx)) ∧
        (∀ i : Fin 844, (i.val < base + 4 * (p + j) ∨ base + 4 * (2 * p) ≤ i.val) →
          sram' i = m.sram i) ∧
        (∀ r : Reg, r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → regs'.get r = regs.get r) := by
  intro rem
  induction rem with
  | zero =>
    intro _ h
    omega
  | succ k ih =>
    intro j _ hsum regs m csrs hdma ht1 ha5 ha3 hpv hLo
    have hf0 : base + 4 * (p + j) + 3 < 844 := by omega
    obtain ⟨r1, hStep, ha5', ha3', hFr1⟩ := bt_inner_iter hcfg hdma (by omega) hf0 ht1 ha5 ha3
    have hgray : BioWords4.xor (sramWords4 m.sram (base + 4 * j) (by omega))
        (regs.get .x8, regs.get .x9, regs.get .x10, regs.get .x11) =
        shoupTableEntry v w (p + j) := by
      rw [hLo j (by omega) (by omega), hpv]
      apply words4ToBv128_inj
      simp only [shoupTableEntry, words4ToBv128_xor, words4ToBv128_bv128ToWords4]
      rw [hp, gf128SliceSum_gray m0 j w v (by omega), BitVec.xor_comm]
    cases k with
    | zero =>
      simp only [decide_eq_false (show ¬ (j + 1 < p) by omega),
        Bool.false_eq_true, ↓reduceIte] at hStep
      refine ⟨r1, _, hStep, ?_, fun i hout => sramSet4_apply_outside _ _ hf0 _ i (by omega), hFr1⟩
      intro idx hi1 hi2 hf
      have hidx : idx = j := by omega
      subst hidx
      rw [sramWords4_sramSet4_same, hgray]
    | succ k' =>
      simp only [decide_eq_true (show j + 1 < p by omega), ↓reduceIte] at hStep
      let sram1 := sramSet4 m.sram (base + 4 * (p + j)) hf0
        (BioWords4.xor (sramWords4 m.sram (base + 4 * j) (by omega))
          (regs.get .x8, regs.get .x9, regs.get .x10, regs.get .x11))
      have hLo1 (idx : Nat) (hidx : idx < p) (hf : base + 4 * idx + 3 < 844) :
          sramWords4 sram1 (base + 4 * idx) hf = shoupTableEntry v w idx := by
        rw [sramWords4_congr (s₂ := m.sram) hf fun t ht =>
          sramSet4_apply_outside _ _ hf0 _ _ (Or.inl (by
              dsimp only
              omega))]
        exact hLo idx hidx hf
      obtain ⟨r2, sram2, hTail, hHi2, hFrS2, hFr2⟩ :=
        ih (j + 1) (by omega) (by omega) r1 { m with sram := sram1 } csrs hdma
          (by rw [hFr1 .x6 (by decide) (by decide) (by decide), ht1]) ha5' ha3'
          (by
            rw [hFr1 .x8 (by decide) (by decide) (by decide),
              hFr1 .x9 (by decide) (by decide) (by decide),
              hFr1 .x10 (by decide) (by decide) (by decide),
              hFr1 .x11 (by decide) (by decide) (by decide)]
            exact hpv) hLo1
      refine ⟨r2, sram2, hStep.trans hTail, ?_,
        fun i hout => by
          rw [hFrS2 i (by omega)]
          exact sramSet4_apply_outside _ _ hf0 _ i (by omega),
        fun r h13 h14 h15 => (hFr2 r h13 h14 h15).trans (hFr1 r h13 h14 h15)⟩
      intro idx hi1 hi2 hf
      by_cases heq : idx = j
      · rcases heq with rfl
        rw [sramWords4_congr (s₂ := sram1) hf fun t ht => hFrS2 _ (Or.inl (by
            dsimp only
            omega)),
          sramWords4_sramSet4_same, hgray]
      · exact hHi2 idx (by omega) hi2 hf

private theorem bt_outer_loop {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    {base w : Nat} {v : BitVec 128} (hw : 2 ≤ w) (hw6 : w ≤ 6)
    (hfit : base + 4 * 2 ^ w ≤ 844) :
    ∀ (rem m0 : Nat) (_hrem : 1 ≤ rem) (_hm0 : 1 ≤ m0) (_hsum : m0 + rem = w)
      (regs : RegFile 32) (m : GhashMemState) (csrs : CsrFile 32),
      GhashDmaValid cfg m.dmaBase m.dmaWords →
      regs.get .x12 = 0x02D0#32 + BitVec.ofNat 32 (4 * base) →
      regs.get .x4 = BitVec.ofNat 32 (2 ^ (w - 1)) →
      regs.get .x5 = BitVec.ofNat 32 (2 ^ m0) →
      (∀ idx < 2 ^ m0, (hf : base + 4 * idx + 3 < 844) →
        sramWords4 m.sram (base + 4 * idx) hf = shoupTableEntry v w idx) →
      (∀ k, m0 ≤ k → k < w → (hf : base + 4 * 2 ^ k + 3 < 844) →
        sramWords4 m.sram (base + 4 * 2 ^ k) hf = shoupTableEntry v w (2 ^ k)) →
      ∃ (regs' : RegFile 32) (sram' : Fin 844 → BitVec 32),
        CtReach ⟨⟨regs, mkGhashMem m, csrs⟩, Int64.ofNat 0x27c⟩
          ⟨⟨regs', mkGhashMem { m with sram := sram' }, csrs⟩, Int64.ofNat 0x2b8⟩
          (btOuterLoopLeak base (2 ^ m0) rem) ∧
        SramHasTable sram' base w v ∧
        (∀ i : Fin 844, (i.val < base + 4 * 2 ^ m0 ∨ base + 4 * 2 ^ w ≤ i.val) →
          sram' i = m.sram i) ∧
        (∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x8 → r ≠ .x9 → r ≠ .x10 → r ≠ .x11 →
          r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → regs'.get r = regs.get r) := by
  intro rem
  induction rem with
  | zero =>
    intro _ h
    omega
  | succ k ih =>
    intro m0 _ hm0 hsum regs m csrs hdma ha2 htp ht0 hLo hPow
    let p := 2 ^ m0
    have hpGe2 : 2 ≤ p := Nat.le_self_pow (by omega) 2
    have h2p : 2 * p = 2 ^ (m0 + 1) := by simp [p, Nat.pow_succ, Nat.mul_comm]
    have h2pLe : 2 * p ≤ 2 ^ w := h2p ▸ Nat.pow_le_pow_right (by decide) (by omega)
    have hfitP : base + 4 * (2 * p) ≤ 844 := by omega
    let pa := 0x02D0#32 + BitVec.ofNat 32 (4 * (base + 4 * p))
    let ps4 := regs.get .x5 <<< 4
    have hpa : ps4 + regs.get .x12 = pa := by
      dsimp only [ps4, pa, p]
      rw [ht0, ha2]
      wnf_omega
    let r0 := regs.set .x6 ps4
    let r1 := r0.set .x6 pa
    let r2 := r1.set .x13 pa
    let r6 := (((r2.set .x8 (m.sram ⟨base + 4 * p, by omega⟩)).set .x9
      (m.sram ⟨base + 4 * p + 1, by omega⟩)).set .x10 (m.sram ⟨base + 4 * p + 2, by omega⟩)).set
      .x11 (m.sram ⟨base + 4 * p + 3, by omega⟩)
    let a5_1 := 0x02D0#32 + BitVec.ofNat 32 (4 * (base + 4 * 1))
    let a3_1 := 0x02D0#32 + BitVec.ofNat 32 (4 * (base + 4 * (p + 1)))
    let r7 := r6.set .x15 a5_1
    let r8 := r7.set .x13 a3_1
    have i0 := ct_slli_v (d := ⟨regs, mkGhashMem m, csrs⟩) (v := ps4) dec_0x27c.1 rfl
    have i1 := ct_add_v (d := ⟨r0, mkGhashMem m, csrs⟩) (v := pa) dec_0x280.1 (by
      simp only [r0, RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true]
      exact hpa.symm)
    have i2 := ct_add_v (d := ⟨r1, mkGhashMem m, csrs⟩) (v := pa) dec_0x282.1 (by simp [r1])
    have iLw := ct_sram_lw4 hcfg hdma (regs := r2) (m := m) (csrs := csrs)
      (pc := 0x284) (idx := base + 4 * p) (by decide) (by omega)
      (by decide) (by decide) (by decide)
      (by simp [r2, pa]) (by simpa [r2] using sramAddr_add4 (base + 4 * p) 1)
      (by simpa [r2] using sramAddr_add4 (base + 4 * p) 2)
      (by simpa [r2] using sramAddr_add4 (base + 4 * p) 3)
      dec_0x284.1 dec_0x286.1 dec_0x288.1 dec_0x28a.1
    have i7 := ct_addi_v (d := ⟨r6, mkGhashMem m, csrs⟩) (v := a5_1) dec_0x28c.1 (by
      simp only [r6, r2, r1, r0, RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, ha2]
      simpa [a5_1] using (sramAddr_add4 base 4).symm)
    have i8 := ct_addi_v (d := ⟨r7, mkGhashMem m, csrs⟩) (v := a3_1) dec_0x290.1 (by
      simp only [r7, r6, r2, RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true]
      dsimp only [a3_1, pa]
      rw [show (16 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * 4) from rfl, sramAddr_add4]
      exact congrArg (0x02D0#32 + BitVec.ofNat 32 ·) (by omega))
    obtain ⟨rMid, sram1, hIn, hHi1, hFrS1, hFrIn⟩ :=
      bt_inner_loop hcfg (m0 := m0) (v := v) (w := w) rfl hfitP (p - 1) 1 (by omega) (by omega)
        r8 m csrs hdma (by simp [r8, r7, r6, r2, r1, pa, p])
        (by simp [r8, r7, a5_1]) (by simp [r8, a3_1, p])
        (by
            simp [r8, r7, r6]
            exact hPow m0 (by omega) (by omega) (by omega)) hLo
    let t0Next := BitVec.ofNat 32 (2 ^ (m0 + 1))
    have ht0' : rMid.get .x5 <<< 1 = t0Next := by
      rw [hFrIn .x5 (by decide) (by decide) (by decide)]
      simp only [r8, r7, r6, r2, r1, r0, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true, ht0]
      dsimp only [t0Next]
      rw [Nat.pow_succ]
      wnf_omega
    have htpMid : rMid.get .x4 = BitVec.ofNat 32 (2 ^ (w - 1)) := by
      rw [hFrIn .x4 (by decide) (by decide) (by decide)]
      simp [r8, r7, r6, r2, r1, r0, htp]
    have i9 := ct_slli_v (d := ⟨rMid, mkGhashMem { m with sram := sram1 }, csrs⟩) (v := t0Next)
      dec_0x2b2.1 ht0'.symm
    have hbge : (!((BitVec.ofNat 32 (2 ^ (w - 1))).slt t0Next)) = decide (0 < k) := by
      have hw32 : 2 ^ (w - 1) ≤ 32 :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (show w - 1 ≤ 5 by omega)
      have hm64 : 2 ^ (m0 + 1) ≤ 64 :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (show m0 + 1 ≤ 6 by omega)
      have h1 : (BitVec.ofNat 32 (2 ^ (w - 1))).toNat = 2 ^ (w - 1) := by
        simp [Nat.mod_eq_of_lt (by omega : 2 ^ (w - 1) < 2 ^ 32)]
      have h2 : t0Next.toNat = 2 ^ (m0 + 1) := by
        simp [t0Next, Nat.mod_eq_of_lt (by omega : 2 ^ (m0 + 1) < 2 ^ 32)]
      simp only [BitVec.slt,
        BitVec.toInt_eq_toNat_of_lt (by omega : 2 * (BitVec.ofNat 32 (2 ^ (w - 1))).toNat < 2 ^ 32),
        BitVec.toInt_eq_toNat_of_lt (by omega : 2 * t0Next.toNat < 2 ^ 32), Int.ofNat_lt, h1, h2]
      by_cases h0 : 0 < k
      · have := Nat.pow_le_pow_right (by decide : 0 < 2) (show m0 + 1 ≤ w - 1 by omega)
        simp [show ¬ (2 ^ (w - 1) < 2 ^ (m0 + 1)) by omega, h0]
      · have := Nat.pow_lt_pow_right (by decide : 1 < 2) (show w - 1 < m0 + 1 by omega)
        simp [this, h0]
    have i10 := ct_branch (d := ⟨rMid.set .x5 t0Next, mkGhashMem { m with sram := sram1 }, csrs⟩)
      (pc := 0x2b4) (sz := 4) (tgt := 0x27c) (taken := decide (0 < k))
      (by omega) (by omega) (by omega) dec_0x2b4.1
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x4, .x5, -56, rfl, by
        simp only [RegFile.get_set_of_ne, RegFile.get_set_same, ne_eq, reduceCtorEq,
          not_false_eq_true, htpMid]
        exact hbge, by decide⟩))))
    have hOne : CtReach ⟨⟨regs, mkGhashMem m, csrs⟩, Int64.ofNat 0x27c⟩
        ⟨⟨rMid.set .x5 t0Next, mkGhashMem { m with sram := sram1 }, csrs⟩,
          Int64.ofNat (if decide (0 < k) then 0x27c else 0x2b8)⟩
        (btOuterIterLeak base p (decide (0 < k))) := by
      have h0 := i0.trans (i1.trans (i2.trans (iLw.trans (i7.trans (i8.trans
        (hIn.trans (i9.trans i10)))))))
      simpa only [btOuterIterLeak, pa, p, List.cons_append, List.nil_append, List.append_assoc]
        using h0
    have hLoNext (idx : Nat) (hidx : idx < 2 ^ (m0 + 1)) (hf : base + 4 * idx + 3 < 844) :
        sramWords4 sram1 (base + 4 * idx) hf = shoupTableEntry v w idx := by
      by_cases hlt : idx < p
      · rw [sramWords4_congr (s₂ := m.sram) hf fun t ht => hFrS1 _ (Or.inl (by
            dsimp only
            omega))]
        exact hLo idx hlt hf
      · by_cases heq : idx = p
        · subst heq
          rw [sramWords4_congr (s₂ := m.sram) hf fun t ht => hFrS1 _ (Or.inl (by
              dsimp only
              omega))]
          exact hPow m0 (by omega) (by omega) hf
        · simpa only [show 2 ^ m0 + (idx - p) = idx by
            dsimp only [p]
            omega] using
            hHi1 (idx - p) (by omega) (by omega) (by omega)
    have hFrStep : ∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x8 → r ≠ .x9 → r ≠ .x10 → r ≠ .x11 →
        r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → (rMid.set .x5 t0Next).get r = regs.get r :=
      fun r h5 h6 h8 h9 h10 h11 h13 h14 h15 => by
        rw [RegFile.get_set_of_ne _ (Ne.symm h5), hFrIn r h13 h14 h15]
        simp only [r8, r7, r6, r2, r1, r0, RegFile.get_set_of_ne _ (Ne.symm h13),
          RegFile.get_set_of_ne _ (Ne.symm h15), RegFile.get_set_of_ne _ (Ne.symm h11),
          RegFile.get_set_of_ne _ (Ne.symm h10), RegFile.get_set_of_ne _ (Ne.symm h9),
          RegFile.get_set_of_ne _ (Ne.symm h8), RegFile.get_set_of_ne _ (Ne.symm h6)]
    cases k with
    | zero =>
      simp only [show decide (0 < 0) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hOne
      exact ⟨_, sram1, hOne, fun idx hidx hf => hLoNext idx (by rwa [show m0 + 1 = w by omega]) hf,
        fun i hout => hFrS1 i (by omega), hFrStep⟩
    | succ k' =>
      simp only [decide_eq_true (Nat.zero_lt_succ k'), ↓reduceIte] at hOne
      have hPowNext (j : Nat) (hj1 : m0 + 1 ≤ j) (hj2 : j < w) (hf : base + 4 * 2 ^ j + 3 < 844) :
          sramWords4 sram1 (base + 4 * 2 ^ j) hf = shoupTableEntry v w (2 ^ j) := by
        have : 2 * p ≤ 2 ^ j := h2p ▸ Nat.pow_le_pow_right (by decide) hj1
        rw [sramWords4_congr (s₂ := m.sram) hf fun t ht => hFrS1 _ (Or.inr (by
            dsimp only
            omega))]
        exact hPow j (by omega) hj2 hf
      obtain ⟨rFin, sram2, hTail, hTab, hFrS2, hFr2⟩ :=
        ih (m0 + 1) (by omega) (by omega) (by omega) (rMid.set .x5 t0Next)
          { m with sram := sram1 } csrs hdma
          (by rw [hFrStep .x12 (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide), ha2])
          (by
              rw [RegFile.get_set_of_ne _ (by decide)]
              exact htpMid)
          (by rw [RegFile.get_set_same _ (by decide)]) hLoNext hPowNext
      exact ⟨rFin, sram2, by simpa only [btOuterLoopLeak, h2p, p] using hOne.trans hTail,
        hTab, fun i hout => by
          rw [hFrS2 i (by omega)]
          exact hFrS1 i (by omega),
        fun r h5 h6 h8 h9 h10 h11 h13 h14 h15 =>
          (hFr2 r h5 h6 h8 h9 h10 h11 h13 h14 h15).trans
            (hFrStep r h5 h6 h8 h9 h10 h11 h13 h14 h15)⟩

/-! ## 4. Purity & Local-SRAM Bounds for `buildTableLeak` -/

private def BtLocalPure (e : LeakEvent 32) : Prop :=
  match e with
  | .fetch pc _ => pc.toNat ∈ ghashValidPcs ∧ isGhashClkPc pc = false
  | .load a _ => a.toNat < 0x1000
  | .store a _ => 0x02D0 ≤ a.toNat ∧ a.toNat < 0x1000
  | _ => True

private theorem btLocalPure_out {L : LeakTrace 32} (h : ∀ e ∈ L, BtLocalPure e) :
    GhashPureLeak L ∧
    (∀ e ∈ L, (∀ a mw, e = .load a mw → a.toNat < 0x1000) ∧
      (∀ a mw, e = .store a mw → a.toNat < 0x1000)) :=
  ⟨fun e he => by
      have hp := h e he
      cases e <;> first | exact hp | exact hp.1 | trivial,
   fun e he => by
     have hp := h e he
     cases e <;>
     exact ⟨fun _ _ h' => by cases h' <;> exact hp, fun _ _ h' => by cases h' <;> exact hp.2⟩⟩

private theorem btLocalPure_append {L₁ L₂ : LeakTrace 32}
    (h1 : ∀ e ∈ L₁, BtLocalPure e) (h2 : ∀ e ∈ L₂, BtLocalPure e) :
    ∀ e ∈ L₁ ++ L₂, BtLocalPure e := fun e he => (List.mem_append.mp he).elim (h1 e) (h2 e)

private theorem btFetch_ok {pc sz : Nat}
    (hv : pc ∈ ghashValidPcs) (hn : isGhashClkPc (BitVec.ofNat 32 pc) = false := by decide)
    (hlt : pc < 2 ^ 32 := by decide) :
    BtLocalPure (.fetch (BitVec.ofNat 32 pc) sz) := by
  simp only [BtLocalPure, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  exact ⟨hv, hn⟩

private theorem btSram_bounds (idx : Nat) (hidx : idx + 3 < 844) (t : Nat) (ht : t < 4) :
    0x02D0 ≤ (0x02D0#32 + BitVec.ofNat 32 (4 * idx) + BitVec.ofNat 32 (4 * t)).toNat ∧
    (0x02D0#32 + BitVec.ofNat 32 (4 * idx) + BitVec.ofNat 32 (4 * t)).toNat < 0x1000 := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem btSram0_bounds (idx : Nat) (hidx : idx < 844) :
    0x02D0 ≤ (0x02D0#32 + BitVec.ofNat 32 (4 * idx)).toNat ∧
    (0x02D0#32 + BitVec.ofNat 32 (4 * idx)).toNat < 0x1000 := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem buildTableLeak_pure (base w : Nat) (ra : BitVec 32)
    (hw : 2 ≤ w) (hw6 : w ≤ 6) (hfit : base + 4 * 2 ^ w ≤ 844) :
    GhashPureLeak (buildTableLeak base w ra) ∧
    (∀ e ∈ buildTableLeak base w ra,
      (∀ a mw, e = .load a mw → a.toNat < 0x1000) ∧
      (∀ a mw, e = .store a mw → a.toNat < 0x1000)) := by
  apply btLocalPure_out
  have hP2 : ∀ k ≤ w, ∀ e ∈ btPow2Leak base k, BtLocalPure e := by
    have hIt (p : Nat) (hp : p < 2 ^ w) (c : Bool) :
        ∀ e ∈ btPow2IterLeak base p c, BtLocalPure e := by
      simp only [btPow2IterLeak, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true]
      exact ⟨btFetch_ok dec_0x238.2, btFetch_ok dec_0x23c.2, btFetch_ok dec_0x23e.2,
        btSram0_bounds (base + 4 * p) (by omega), btFetch_ok dec_0x240.2,
        btSram_bounds (base + 4 * p) (by omega) 1 (by omega), btFetch_ok dec_0x242.2,
        btSram_bounds (base + 4 * p) (by omega) 2 (by omega), btFetch_ok dec_0x244.2,
        btSram_bounds (base + 4 * p) (by omega) 3 (by omega), btFetch_ok dec_0x246.2,
        btFetch_ok dec_0x248.2, btFetch_ok dec_0x24a.2, btFetch_ok dec_0x24e.2,
        btFetch_ok dec_0x252.2, btFetch_ok dec_0x254.2, btFetch_ok dec_0x258.2,
        btFetch_ok dec_0x25a.2, btFetch_ok dec_0x25c.2, btFetch_ok dec_0x260.2,
        btFetch_ok dec_0x262.2, btFetch_ok dec_0x264.2, btFetch_ok dec_0x268.2,
        btFetch_ok dec_0x26a.2, btFetch_ok dec_0x26c.2, btFetch_ok dec_0x26e.2,
        btFetch_ok dec_0x270.2, trivial⟩
    intro k hk
    induction k with
    | zero =>
      intro _ h
      nomatch h
    | succ k' ih =>
      cases k' with
      | zero => exact hIt 1 (Nat.lt_of_lt_of_le (by decide) (Nat.le_self_pow (by omega) 2)) false
      | succ k'' =>
        exact btLocalPure_append
          (hIt (2 ^ (k'' + 1)) (Nat.pow_lt_pow_right (by decide) (by omega)) true) (ih (by omega))
  have hIn (p : Nat) (hp : 2 * p ≤ 2 ^ w) : ∀ n j, j + n ≤ p →
      ∀ e ∈ btInnerLeak base p j n, BtLocalPure e := by
    have hIt (j : Nat) (hj : j < p) (c : Bool) :
        ∀ e ∈ btInnerIterLeak base p j c, BtLocalPure e := by
      simp only [btInnerIterLeak, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true]
      exact ⟨btFetch_ok dec_0x292.2, (btSram0_bounds (base + 4 * j) (by omega)).2,
        btFetch_ok dec_0x294.2, btFetch_ok dec_0x296.2,
        btSram0_bounds (base + 4 * (p + j)) (by omega), btFetch_ok dec_0x298.2,
        (btSram_bounds (base + 4 * j) (by omega) 1 (by omega)).2, btFetch_ok dec_0x29a.2,
        btFetch_ok dec_0x29c.2, btSram_bounds (base + 4 * (p + j)) (by omega) 1 (by omega),
        btFetch_ok dec_0x29e.2, (btSram_bounds (base + 4 * j) (by omega) 2 (by omega)).2,
        btFetch_ok dec_0x2a0.2, btFetch_ok dec_0x2a2.2,
        btSram_bounds (base + 4 * (p + j)) (by omega) 2 (by omega), btFetch_ok dec_0x2a4.2,
        (btSram_bounds (base + 4 * j) (by omega) 3 (by omega)).2, btFetch_ok dec_0x2a6.2,
        btFetch_ok dec_0x2a8.2, btSram_bounds (base + 4 * (p + j)) (by omega) 3 (by omega),
        btFetch_ok dec_0x2aa.2, btFetch_ok dec_0x2ac.2, btFetch_ok dec_0x2ae.2, trivial⟩
    intro n
    induction n with
    | zero =>
      intro _ _ _ h
      nomatch h
    | succ n' ih =>
      intro j hj
      cases n' with
      | zero => exact hIt j (by omega) false
      | succ n'' => exact btLocalPure_append (hIt j (by omega) true) (ih (j + 1) (by omega))
  have hOut : ∀ n p, p * 2 ^ n ≤ 2 ^ w → 1 ≤ p →
      ∀ e ∈ btOuterLoopLeak base p n, BtLocalPure e := by
    have hOIt (p : Nat) (hp : 2 * p ≤ 2 ^ w) (hp1 : 1 ≤ p) (c : Bool) :
        ∀ e ∈ btOuterIterLeak base p c, BtLocalPure e := by
      refine btLocalPure_append (btLocalPure_append ?_ (hIn p hp (p - 1) 1 (by omega))) ?_
      · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨btFetch_ok dec_0x27c.2, btFetch_ok dec_0x280.2, btFetch_ok dec_0x282.2,
          btFetch_ok dec_0x284.2, (btSram0_bounds (base + 4 * p) (by omega)).2,
          btFetch_ok dec_0x286.2, (btSram_bounds (base + 4 * p) (by omega) 1 (by omega)).2,
          btFetch_ok dec_0x288.2, (btSram_bounds (base + 4 * p) (by omega) 2 (by omega)).2,
          btFetch_ok dec_0x28a.2, (btSram_bounds (base + 4 * p) (by omega) 3 (by omega)).2,
          btFetch_ok dec_0x28c.2, btFetch_ok dec_0x290.2⟩
      · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨btFetch_ok dec_0x2b2.2, btFetch_ok dec_0x2b4.2, trivial⟩
    intro n
    induction n with
    | zero =>
      intro _ _ _ _ h
      nomatch h
    | succ n' ih =>
      intro p hp hp1
      cases n' with
      | zero => exact hOIt p (by simpa [Nat.mul_comm] using hp) hp1 false
      | succ n'' =>
        have hp2 : 2 * p ≤ 2 ^ w := by
          have := Nat.le_self_pow (by omega : n'' + 2 ≠ 0) 2
          calc 2 * p = p * 2 := Nat.mul_comm ..
            _ ≤ p * 2 ^ (n'' + 2) := Nat.mul_le_mul_left p this
            _ ≤ 2 ^ w := hp
        exact btLocalPure_append (hOIt p hp2 hp1 true) (ih (2 * p) (by
          rw [show 2 * p * 2 ^ (n'' + 1) = p * 2 ^ (n'' + 2) by
            rw [Nat.pow_succ]
            grind]
          exact hp) (by omega))
  have hw4 : 4 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide : 0 < 2) hw
  unfold buildTableLeak
  refine btLocalPure_append (btLocalPure_append (btLocalPure_append (btLocalPure_append ?_
    (hP2 w (Nat.le_refl _))) ?_) (hOut (w - 1) 2 (by
      rw [← Nat.pow_succ', show (w - 1).succ = w by omega]
      exact Nat.le_refl _) (by omega))) ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨btFetch_ok dec_0x22c.2, btFetch_ok dec_0x22e.2, btSram0_bounds base (by omega),
      btFetch_ok dec_0x230.2, btSram_bounds base (by omega) 1 (by omega), btFetch_ok dec_0x232.2,
      btSram_bounds base (by omega) 2 (by omega), btFetch_ok dec_0x234.2,
      btSram_bounds base (by omega) 3 (by omega), btFetch_ok dec_0x236.2⟩
  · simp only [BtLocalPure, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    exact ⟨⟨dec_0x272.2, by decide⟩, by decide, ⟨dec_0x274.2, by decide⟩,
      by decide, ⟨dec_0x276.2, by decide⟩, by decide, ⟨dec_0x278.2, by decide⟩,
      by decide, ⟨dec_0x27a.2, by decide⟩⟩
  · simp only [BtLocalPure, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    exact ⟨⟨dec_0x2b8.2, by decide⟩, by decide, ⟨dec_0x2ba.2, by decide⟩,
      by decide, ⟨dec_0x2bc.2, by decide⟩, by decide, ⟨dec_0x2be.2, by decide⟩,
      by decide, ⟨dec_0x2c0.2, by decide⟩⟩

/-- **`build_table` (`0x22c` → `ra`, Unified for `w ∈ {4, 6}`, Full Address+PC CT!).** -/
theorem build_table_spec {cfg : FilterConfig} (hcfg : Ifram0Window0Config cfg)
    {regs : RegFile 32} {m : GhashMemState} {csrs : CsrFile 32}
    (hdma : GhashDmaValid cfg m.dmaBase m.dmaWords)
    {base w : Nat} {v : BitVec 128} {ra : BitVec 32}
    (hw : 2 ≤ w) (hw6 : w ≤ 6) (hbase : 12 ≤ base) (hfit : base + 4 * 2 ^ w ≤ 844)
    (hraEven : ra.toNat % 2 = 0)
    (hsp : regs.get .x2 = 0x02D0#32) (hgp : regs.get .x3 = 0xE1000000#32)
    (htp : regs.get .x4 = BitVec.ofNat 32 (2 ^ (w - 1)))
    (ha2 : regs.get .x12 = 0x02D0#32 + BitVec.ofNat 32 (4 * base))
    (hra : regs.get .x1 = ra)
    (hv : (regs.get .x8, regs.get .x9, regs.get .x10, regs.get .x11) = bv128ToWords4 v) :
    ∃ (regs' : RegFile 32) (sram' : Fin 844 → BitVec 32),
      CtReach ⟨⟨regs, mkGhashMem m, csrs⟩, Int64.ofNat 0x22c⟩
        ⟨⟨regs', mkGhashMem { m with sram := sram' }, csrs⟩, Int64.ofBitVec (ra.zeroExtend 64)⟩
        (buildTableLeak base w ra) ∧
      (regs'.get .x8, regs'.get .x9, regs'.get .x10, regs'.get .x11) =
        bv128ToWords4 (mulXIter w v) ∧
      SramHasTable sram' base w v ∧
      (∀ i : Fin 844, (i.val < 6 ∨ (10 ≤ i.val ∧ i.val < base) ∨ base + 4 * 2 ^ w ≤ i.val) →
        sram' i = m.sram i) ∧
      (∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x8 → r ≠ .x9 → r ≠ .x10 → r ≠ .x11 →
        r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → regs'.get r = regs.get r) ∧
      GhashPureLeak (buildTableLeak base w ra) := by
  have hw4 : 4 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide : 0 < 2) hw
  have hf0 : base + 3 < 844 := by omega
  let r0 := regs.set .x14 0#32
  let m0 := { m with sram := sramSet4 m.sram base hf0 BioWords4.zero }
  let r0' := r0.set .x13 (BitVec.ofNat 32 (2 ^ (w - 1)))
  have p0 := ct_addi_v (d := ⟨regs, mkGhashMem m, csrs⟩) (v := 0#32) dec_0x22c.1 (by simp)
  have pSw := ct_sram_sw4 hcfg hdma (regs := r0) (m := m) (csrs := csrs)
    (pc := 0x22e) (idx := base) (by decide) hf0
    (by simp [r0, ha2]) (by simpa [r0, ha2] using sramAddr_add4 base 1)
    (by simpa [r0, ha2] using sramAddr_add4 base 2)
    (by simpa [r0, ha2] using sramAddr_add4 base 3)
    dec_0x22e.1 dec_0x230.1 dec_0x232.1 dec_0x234.1
  dsimp only at pSw
  simp only [r0, RegFile.get_set_same, ne_eq, reduceCtorEq, not_false_eq_true] at pSw
  have p5 := ct_add_v (d := ⟨r0, mkGhashMem m0, csrs⟩) (v := BitVec.ofNat 32 (2 ^ (w - 1)))
    dec_0x236.1 (by simp [r0, htp])
  obtain ⟨r1, sram1, hPow, hV1, hPowTab, hFrPow, hFr1⟩ :=
    bt_pow2_loop hcfg hw6 hfit w (by omega) (Nat.le_refl _) r0' m0 csrs v hdma
      (by simp [r0', r0, hgp]) (by simp [r0', r0, ha2]) (by simp [r0']) (by simp [r0', r0, hv])
  have hsp1 : r1.get .x2 = 0x02D0#32 := by
    rw [hFr1 .x2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]
    simp [r0', r0, hsp]
  let sram1' := sramSet4 sram1 6 (by omega) (r1.get .x8, r1.get .x9, r1.get .x10, r1.get .x11)
  have qSw := ct_sram_sw4 hcfg hdma (regs := r1) (m := { m with sram := sram1 }) (csrs := csrs)
    (pc := 0x272) (idx := 6) (by decide) (by omega)
    (by
        rw [hsp1]
        decide) (by
          rw [hsp1]
          decide)
    (by
        rw [hsp1]
        decide) (by
          rw [hsp1]
          decide)
    dec_0x272.1 dec_0x274.1 dec_0x276.1 dec_0x278.1
  have q4 := ct_addi_v (d := ⟨r1, mkGhashMem { m with sram := sram1' }, csrs⟩) (v := 2#32)
    dec_0x27a.1 (by simp)
  have hLo1 (idx : Nat) (hidx : idx < 2 ^ 1) (hf : base + 4 * idx + 3 < 844) :
      sramWords4 sram1' (base + 4 * idx) hf = shoupTableEntry v w idx := by
    rw [sramWords4_congr (s₂ := sram1) hf fun t ht =>
      sramSet4_apply_outside _ 6 (by omega) _ _ (Or.inr (by
          dsimp only
          omega))]
    rcases (show idx = 0 ∨ idx = 1 by omega) with rfl | rfl
    · rw [sramWords4_congr (idx := base + 4 * 0) (s₂ := m0.sram) hf fun t ht =>
        hFrPow _ fun j hj => Or.inl (by
            dsimp only
            have := Nat.two_pow_pos j
            omega)]
      have hzero : shoupTableEntry v w 0 = BioWords4.zero := by
        simp [shoupTableEntry, gf128SliceSum_zero_idx]
        decide
      rw [show sramWords4 m0.sram (base + 4 * 0) hf = sramWords4 m0.sram base hf0 by
        simp only [sramWords4, Nat.mul_zero, Nat.add_zero], hzero]
      exact sramWords4_sramSet4_same m.sram base hf0 BioWords4.zero
    · have hpow : shoupTableEntry v w 1 = bv128ToWords4 (mulXIter (w - 1) v) := by
        simp only [shoupTableEntry]
        congr 1
        simpa using gf128SliceSum_two_pow 0 w v (by omega)
      simpa [hpow] using hPowTab 0 (by omega) (by omega)
  have hPow1 (k : Nat) (hk1 : 1 ≤ k) (hk2 : k < w) (hf : base + 4 * 2 ^ k + 3 < 844) :
      sramWords4 sram1' (base + 4 * 2 ^ k) hf = shoupTableEntry v w (2 ^ k) := by
    rw [sramWords4_congr (s₂ := sram1) hf fun t ht =>
      sramSet4_apply_outside _ 6 (by omega) _ _ (Or.inr (by
          dsimp only
          omega))]
    simpa [shoupTableEntry, gf128SliceSum_two_pow k w v hk2] using hPowTab k hk2 hf
  obtain ⟨r2, sram2, hOut, hTab, hFrOut, hFr2⟩ :=
    bt_outer_loop hcfg (v := v) hw hw6 hfit (w - 1) 1 (by omega) (by omega) (by omega)
      (r1.set .x5 2#32) { m with sram := sram1' } csrs hdma
      (by
        rw [RegFile.get_set_of_ne _ (by decide),
          hFr1 .x12 (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)]
        exact ha2)
      (by
        rw [RegFile.get_set_of_ne _ (by decide),
          hFr1 .x4 (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)]
        exact htp)
      rfl hLo1 hPow1
  have hsp2 : r2.get .x2 = 0x02D0#32 := by
    rw [hFr2 .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), RegFile.get_set_of_ne _ (by decide), hsp1]
  have hra2 : r2.get .x1 = ra := by
    rw [hFr2 .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), RegFile.get_set_of_ne _ (by decide),
      hFr1 .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hra
  let eR4 := (((r2.set .x8 (sram2 ⟨6, by omega⟩)).set .x9 (sram2 ⟨7, by omega⟩)).set .x10
    (sram2 ⟨8, by omega⟩)).set .x11 (sram2 ⟨9, by omega⟩)
  have eLw := ct_sram_lw4 hcfg hdma (regs := r2) (m := { m with sram := sram2 }) (csrs := csrs)
    (pc := 0x2b8) (idx := 6) (by decide) (by omega) (by decide) (by decide) (by decide)
    (by
        rw [hsp2]
        decide) (by
          rw [hsp2]
          decide)
    (by
        rw [hsp2]
        decide) (by
          rw [hsp2]
          decide)
    dec_0x2b8.1 dec_0x2ba.1 dec_0x2bc.1 dec_0x2be.1
  have e4 := ct_ret (d := ⟨eR4, mkGhashMem { m with sram := sram2 }, csrs⟩) (pc := 0x2c0) (sz := 2)
    (ra := ra) (by omega) hraEven dec_0x2c0.1 (by simp [eR4, hra2])
  have hall : CtReach ⟨⟨regs, mkGhashMem m, csrs⟩, Int64.ofNat 0x22c⟩
      ⟨⟨eR4, mkGhashMem { m with sram := sram2 }, csrs⟩, Int64.ofBitVec (ra.zeroExtend 64)⟩
      (buildTableLeak base w ra) := by
    have h0 := p0.trans (pSw.trans (p5.trans (hPow.trans (qSw.trans (q4.trans (hOut.trans
      (eLw.trans e4)))))))
    simpa only [buildTableLeak, List.cons_append, List.nil_append, List.append_assoc,
      show 0x02D0#32 + BitVec.ofNat 32 (4 * 6) = 0x02E8#32 from rfl,
      show 0x02E8#32 + 4#32 = 0x02EC#32 from rfl,
      show 0x02E8#32 + 8#32 = 0x02F0#32 from rfl,
      show 0x02E8#32 + 12#32 = 0x02F4#32 from rfl, Nat.pow_one] using h0
  have hSav : (eR4.get .x8, eR4.get .x9, eR4.get .x10, eR4.get .x11) =
      bv128ToWords4 (mulXIter w v) := by
    have h4eq : sramWords4 sram2 6 (by omega) = sramWords4 sram1' 6 (by omega) :=
      sramWords4_congr (by omega) fun t ht => hFrOut _ (Or.inl (by
          dsimp only
          omega))
    simp only [eR4, RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
      not_false_eq_true]
    change sramWords4 sram2 6 (by omega) = bv128ToWords4 (mulXIter w v)
    rw [h4eq]
    simpa [sram1', hV1] using sramWords4_sramSet4_same sram1 6 (by omega) _
  refine ⟨eR4, sram2, hall, hSav, hTab, fun i hout => ?_,
    fun r h5 h6 h8 h9 h10 h11 h13 h14 h15 => ?_, (buildTableLeak_pure base w ra hw hw6 hfit).1⟩
  · rw [hFrOut i (by omega)]
    dsimp only [sram1']
    rw [sramSet4_apply_outside _ 6 (by omega) _ i (by omega),
      hFrPow i (fun j hj => by
          have := Nat.pow_lt_pow_right (by decide : 1 < 2) hj
          omega)]
    exact sramSet4_apply_outside _ base hf0 _ i (by omega)
  · have hEq2 : r2.get r = regs.get r := by
      rw [hFr2 r h5 h6 h8 h9 h10 h11 h13 h14 h15, RegFile.get_set_of_ne _ (Ne.symm h5),
        hFr1 r h8 h9 h10 h11 h13 h14 h15]
      simp only [r0', r0, RegFile.get_set_of_ne _ (Ne.symm h13),
        RegFile.get_set_of_ne _ (Ne.symm h14)]
    simp only [eR4, RegFile.get_set_of_ne _ (Ne.symm h8), RegFile.get_set_of_ne _ (Ne.symm h9),
      RegFile.get_set_of_ne _ (Ne.symm h10), RegFile.get_set_of_ne _ (Ne.symm h11), hEq2]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash
