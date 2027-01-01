/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.Core2CmdNttPolyOp
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.Core2CodecMath
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Core 2 Streaming `CBD_2` Command (`.Lcmd_cbd`, `0x4f0 → 0x070`) (`Core2CmdCbd`)

End-to-end Kraken `CTByteSem` (`CtProfile.bao1x`) + `Core2StreamExec` proof for `.Lcmd_cbd`
(`0x4f0..0x594` → `0x070`) in `baoweb_2k1p_768_c2`:
- Streams 32 words (`128` PRF bytes) from `FIFO{0,1,2}` (`src : Fin 3`, strictly `≠ FIFO3`),
- Unpacks 256 `CBD_2` coefficients via SWAR bit-hack + `0x1001` multiply (`cbd2_mul_1001_unpack`),
  supporting both store mode (`addMode = false`, producing `3327 + n ∈ [3327, 3331] ≤ 3332`,
  congruent to `BoringSsl.Ref.MlKem768.samplePolyCBD2` mod `3329`) and add-biased mode
  (`addMode = true`),
- Optional fused `do_ntt` (`arg &&& 4 ≠ 0`) + optional canonical `scale_1` (`arg &&& 8 ≠ 0`),
  producing exact `samplePolyCBD2` or `ntt (samplePolyCBD2)`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math

local macro "reg_norm" : tactic =>
  `(tactic| repeat (first
    | rw [RegFile.get_set_same _ (by decide)]
    | rw [RegFile.get_set_of_ne _ (by decide)]
    | rw [RegFile.get_x0]))

local macro "c2_safe" : tactic =>
  `(tactic| repeat (first
    | exact c2LeakSafe_nil
    | refine c2LeakSafe_append ?_ ?_
    | exact c2LeakSafe_check_events _ (by decide +kernel)
    | refine c2LeakSafe_cons ?_ ?_
    | exact isCore2PurePc_of_check (by decide +kernel)
    | exact trivial
    | assumption))

local macro "c2_alu " d:term "," pc:term "," sz:term "," op:term "," rd:term "," v:term ","
    p:term : term =>
  `(c2_step_alu3 (d := $d) (rd := $rd) (v := $v) (by decide)
    (c2_fd $pc $sz ⟨$op⟩ (by decide +kernel))
    (by
      repeat (first
        | exact Or.inl ⟨_, _, rfl, $p⟩
        | exact ⟨_, _, rfl, $p⟩
        | refine Or.inr ?_)))

local macro "c2_imm " d:term "," pc:term "," sz:term "," op:term "," rd:term "," v:term ","
    p:term : term =>
  `(c2_step_imm (d := $d) (rd := $rd) (v := $v) (by decide)
    (c2_fd $pc $sz ⟨$op⟩ (by decide +kernel))
    (by
      repeat (first
        | exact Or.inl ⟨_, _, rfl, $p⟩
        | exact Or.inl ⟨_, rfl, $p⟩
        | exact Or.inl ⟨_, _, rfl, by decide, $p⟩
        | exact ⟨_, _, rfl, by decide, $p⟩
        | refine Or.inr ?_)))

local macro "c2_lws " r:term "," st:term "," c:term "," idx:term "," pc:term "," sz:term
    "," op:term "," p:term : term =>
  `(c2_step_lw_stack (regs := $r) (st := $st) (csrs := $c) (idx := $idx) (by decide)
    (c2_fd $pc $sz ⟨$op⟩ (by decide +kernel)) $p)

local macro "c2_lwr " r:term "," st:term "," c:term "," idx:term "," pc:term "," sz:term
    "," op:term "," p:term : term =>
  `(c2_step_lw_rodata (regs := $r) (st := $st) (csrs := $c) (idx := $idx) (by decide)
    (c2_fd $pc $sz ⟨$op⟩ (by decide +kernel)) $p)

@[expose] public section

/-! ## 1. Pure SWAR `CBD_2` Word Unpacking & Stack Semantics -/

/-- Exact 32-bit packed word emitted by one `.Lcbd2_p` iteration (`p < 4`) from `s = cbd2SwarWord
w`. -/
noncomputable def cbd2PairWord (w : BitVec 32) (p : Nat) : BitVec 32 :=
  ((((cbd2SwarWord w).ushiftRight (8 * p)) &&& 255#32) * 0x00001001#32) &&& 0x00070007#32

theorem cbd2PairWord_lanes (w : BitVec 32) (p : Nat) (hp : p < 4) :
    let n0 := ((cbd2SwarWord w >>> (4 * (2 * p))) &&& 0xF#32).toNat
    let n1 := ((cbd2SwarWord w >>> (4 * (2 * p + 1))) &&& 0xF#32).toNat
    n0 ≤ 4 ∧ n1 ≤ 4 ∧
    cbd2PairWord w p = BitVec.ofNat 32 (packSwar16 n0 n1) := by
  have hle : ∀ k < 8, ((cbd2SwarWord w >>> (4 * k)) &&& 0xF#32).toNat ≤ 4 := fun k hk => by
    have h0 := cbd2SwarWord_nibble_exact w k hk
    have h2 := cbd2SwarNibble_exact (BitVec.ofNat 4 ((w.toNat / 2 ^ (4 * k)) % 16))
    rw [← h0] at h2
    dsimp only [mlkemQ] at h2
    omega
  have hle0 := hle (2 * p) (by omega)
  have hle1 := hle (2 * p + 1) (by omega)
  refine ⟨hle0, hle1, ?_⟩
  have hbyte : (((cbd2SwarWord w).ushiftRight (8 * p)) &&& 255#32) =
      BitVec.ofNat 32 (((cbd2SwarWord w >>> (4 * (2 * p))) &&& 0xF#32).toNat +
        16 * ((cbd2SwarWord w >>> (4 * (2 * p + 1))) &&& 0xF#32).toNat) := by
    apply BitVec.eq_of_toNat_eq
    have hSh : ∀ (v : BitVec 32) (k : Nat), (v >>> k).toNat = v.toNat / 2 ^ k := fun v k =>
      Nat.shiftRight_eq_div_pow v.toNat k
    have hA255 : ∀ v : BitVec 32, (v &&& 255#32).toNat = v.toNat % 256 := fun v => by
      simp only [BitVec.toNat_and, show (255#32 : BitVec 32).toNat = 2 ^ 8 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
    have hA15 : ∀ v : BitVec 32, (v &&& 0xF#32).toNat = v.toNat % 16 := fun v => by
      simp only [BitVec.toNat_and, show (0xF#32 : BitVec 32).toNat = 2 ^ 4 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
    change (((cbd2SwarWord w) >>> (8 * p)) &&& 255#32).toNat = _
    rw [hA255, hSh, BitVec.toNat_ofNat, hA15, hA15, hSh, hSh]
    have h2 : 2 ^ (4 * (2 * p + 1)) = 2 ^ (8 * p) * 16 := by
      rw [show 4 * (2 * p + 1) = 8 * p + 4 by omega, Nat.pow_add]
    rw [show 4 * (2 * p) = 8 * p by omega, h2, ← Nat.div_div_eq_div_mul]
    omega
  unfold cbd2PairWord
  rw [hbyte]
  exact cbd2_mul_1001_unpack _ _ hle0 hle1

/-- Functional stack update of the 32-word `.Lcbd2_loop` on buffer `buf`. -/
noncomputable def swarCbdLoopStack (buf addMode : Bool) (ws : List (BitVec 32))
    (st : Fin 392 → BitVec 32) : Fin 392 → BitVec 32 := fun i =>
  let base := polyBufWordOff buf
  if base ≤ i.val ∧ i.val < base + 128 then
    let j := i.val - base
    let pair := cbd2PairWord (ws.getD (j / 4) 0#32) (j % 4)
    if addMode then pair + st i else pair + 0x0CFF0CFF#32
  else st i

/-- Full `.Lcmd_cbd` stack transformation (slot 6 + 32-word loop + optional `do_ntt` +
optional `scale_1`). -/
noncomputable def swarCmdCbdStack (buf addMode doNtt canon : Bool) (ws : List (BitVec 32))
    (st : Fin 392 → BitVec 32) : Fin 392 → BitVec 32 :=
  let st1 := c2StackSet st ⟨6, by decide⟩ (polyBufAddr buf)
  let st2 := swarCbdLoopStack buf addMode ws st1
  let st3 := if doNtt then swarDoNttStack buf 0x580#32 st2 else st2
  swarCanonBufStack buf canon st3

/-! ## 2. Pure Inner Unpack (`0x520 → 0x51c` / `0x570`) `C2Reach` Lemma -/

/-- Exact secret-independent leakage trace of one `.Lcbd2_p` iteration (`p < 4`). -/
noncomputable def c2CbdInnerIterLeak (buf addMode : Bool) (k p : Nat) : LeakTrace 32 :=
  let addr := 0x09e0#32 + BitVec.ofNat 32 (4 * (polyBufWordOff buf + 4 * k + p))
  [ .fetch 0x540#32 4, .fetch 0x544#32 4, .fetch 0x548#32 4, .fetch 0x54c#32 4
  , .branch (!addMode) ] ++
  (if addMode then [ .fetch 0x550#32 4, .load addr .W32, .fetch 0x554#32 2, .fetch 0x556#32 2,
    .jump ]
   else [ .fetch 0x558#32 4 ]) ++
  [ .fetch 0x55c#32 4, .store addr .W32, .fetch 0x560#32 2, .fetch 0x562#32 2
  , .fetch 0x564#32 2, .fetch 0x566#32 2, .branch (decide (p + 1 ≠ 4)) ]

/-- Exact secret-independent leakage trace of `.Lcbd2_loop` body after `read_fifo_sel` (`0x520`). -/
noncomputable def c2CbdWordBodyLeak (buf addMode : Bool) (k : Nat) : LeakTrace 32 :=
  [ .fetch 0x520#32 4, .fetch 0x524#32 4, .fetch 0x528#32 2, .fetch 0x52a#32 2
  , .fetch 0x52c#32 4, .fetch 0x530#32 2, .fetch 0x532#32 2, .fetch 0x534#32 2
  , .fetch 0x536#32 2, .fetch 0x538#32 4, .fetch 0x53c#32 4 ] ++
  ((List.range 4).map (c2CbdInnerIterLeak buf addMode k)).flatten ++
  [ .fetch 0x568#32 4, .branch (decide (k + 1 ≠ 32)) ]

theorem c2CbdWordBodyLeak_safe (buf addMode : Bool) (k : Nat) (hk : k < 32) :
    C2LeakSafe (c2CbdWordBodyLeak buf addMode k) := by
  have hBaseLe : polyBufWordOff buf + 128 ≤ 392 :=
    (show ∀ b : Bool, polyBufWordOff b + 128 ≤ 392 by decide) buf
  have hIn : ∀ p < 4, C2LeakSafe (c2CbdInnerIterLeak buf addMode k p) := fun p hp => by
    have ha : 0x09e0 ≤ (0x09e0#32 + BitVec.ofNat 32 (4 * (polyBufWordOff buf + 4 * k + p))).toNat ∧
        (0x09e0#32 + BitVec.ofNat 32 (4 * (polyBufWordOff buf + 4 * k + p))).toNat < 0x1000 := by
      constructor <;> wnf_omega
    unfold c2CbdInnerIterLeak
    cases addMode <;> dsimp only [Bool.false_eq_true, ↓reduceIte] <;> c2_safe
  unfold c2CbdWordBodyLeak
  refine c2LeakSafe_append (c2LeakSafe_append ?_ (c2LeakSafe_flatten fun l hl => ?_)) ?_
  · c2_safe
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hl
    exact hIn p (List.mem_range.mp hp)
  · c2_safe

/-- Pure `C2Reach` spec for unpacking 1 32-bit PRF word `w` into 4 packed words (`0x520 →
0x51c`/`0x56c`). -/
private theorem c2_cbd_word_body {regs : RegFile 32} {st : Fin 392 → BitVec 32} {csrs : CsrFile 32}
    {buf addMode : Bool} {k : Nat} {w : BitVec 32} (hk : k < 32)
    (_hx2 : regs.get .x2 = 0x09e0#32) (_hx3 : regs.get .x3 = 3329#32)
    (hx4 : regs.get .x4 = 0x00070007#32) (hx5 : regs.get .x5 = 0xCCCCCCCC#32)
    (hx6 : regs.get .x6 = 0x0CFF0CFF#32) (hx8 : regs.get .x8 = 0x55555555#32)
    (hx9 : regs.get .x9 = 0x33333333#32)
    (hx10 : regs.get .x10 = 0x09e0#32 + BitVec.ofNat 32 (4 * (polyBufWordOff buf + 4 * k)))
    (hx11 : regs.get .x11 = 0x09e0#32 + BitVec.ofNat 32 (4 * (polyBufWordOff buf + 128)))
    (hx15 : regs.get .x15 = w) (hx27 : (regs.get .x27 == 0#32) = !addMode) :
    let base := polyBufWordOff buf
    let st' : Fin 392 → BitVec 32 := fun i =>
      if base + 4 * k ≤ i.val ∧ i.val < base + 4 * (k + 1) then
        let pair := cbd2PairWord w (i.val - (base + 4 * k))
        if addMode then pair + st i else pair + 0x0CFF0CFF#32
      else st i
    ∃ regs',
      C2Reach ⟨⟨regs, mkCore2Mem st, csrs⟩, Int64.ofNat 0x520⟩
        ⟨⟨regs', mkCore2Mem st', csrs⟩, Int64.ofNat (if k + 1 = 32 then 0x56c else 0x51c)⟩
        (c2CbdWordBodyLeak buf addMode k) ∧
      regs'.get .x10 = 0x09e0#32 + BitVec.ofNat 32 (4 * (base + 4 * (k + 1))) ∧
      (∀ r : Reg, r ≠ .x10 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → r ≠ .x26 →
        regs'.get r = regs.get r) := by
  let base := polyBufWordOff buf
  have hBaseLe : base + 128 ≤ 392 :=
    (show ∀ b : Bool, polyBufWordOff b + 128 ≤ 392 by decide) buf
  let t0 := w ^^^ 0xCCCCCCCC#32
  have s0 := c2_alu ⟨regs, mkCore2Mem st, csrs⟩, 0x520, 4, .XOR .x12 .x15 .x5, .x12, t0,
    (by rw [hx15, hx5])
  let r1 := regs.set .x12 t0
  have s1 := c2_imm ⟨r1, mkCore2Mem st, csrs⟩, 0x524, 4, .SRLI .x13 .x12 1, .x13,
    t0.ushiftRight 1, (by reg_norm)
  let r2 := r1.set .x13 (t0.ushiftRight 1)
  have s2 := c2_alu ⟨r2, mkCore2Mem st, csrs⟩, 0x528, 2, .AND .x13 .x13 .x8, .x13,
    t0.ushiftRight 1 &&& 0x55555555#32, (by reg_norm; rw [hx8])
  let r3 := r2.set .x13 (t0.ushiftRight 1 &&& 0x55555555#32)
  let t1 := t0 - (t0.ushiftRight 1 &&& 0x55555555#32)
  have s3 := c2_alu ⟨r3, mkCore2Mem st, csrs⟩, 0x52a, 2, .SUB .x12 .x12 .x13, .x12, t1,
    (by dsimp only [r3, r2, r1, t1]; reg_norm)
  let r4 := r3.set .x12 t1
  have s4 := c2_alu ⟨r4, mkCore2Mem st, csrs⟩, 0x52c, 4, .AND .x13 .x12 .x9, .x13,
    t1 &&& 0x33333333#32, (by reg_norm; rw [hx9])
  let r5 := r4.set .x13 (t1 &&& 0x33333333#32)
  have s5 := c2_imm ⟨r5, mkCore2Mem st, csrs⟩, 0x530, 2, .SRLI .x12 .x12 2, .x12,
    t1.ushiftRight 2, (by reg_norm)
  let r6 := r5.set .x12 (t1.ushiftRight 2)
  have s6 := c2_alu ⟨r6, mkCore2Mem st, csrs⟩, 0x532, 2, .AND .x12 .x12 .x9, .x12,
    t1.ushiftRight 2 &&& 0x33333333#32,
    (by reg_norm; rw [hx9])
  let r7 := r6.set .x12 (t1.ushiftRight 2 &&& 0x33333333#32)
  have hSwarEq : (t1.ushiftRight 2 &&& 0x33333333#32) + (t1 &&& 0x33333333#32) =
      cbd2SwarWord w := by
    unfold cbd2SwarWord
    dsimp only [t1, t0]
    rw [BitVec.add_comm]
    rfl
  have s7 := c2_alu ⟨r7, mkCore2Mem st, csrs⟩, 0x534, 2, .ADD .x12 .x12 .x13, .x12,
    cbd2SwarWord w, (by reg_norm; exact hSwarEq.symm)
  let r8 := r7.set .x12 (cbd2SwarWord w)
  have s8 := c2_imm ⟨r8, mkCore2Mem st, csrs⟩, 0x536, 2, .ADDI .x13 .x0 (.int64 4), .x13, 4#32,
    (by reg_norm; decide)
  let r9 := r8.set .x13 4#32
  have s9 := c2_imm ⟨r9, mkCore2Mem st, csrs⟩, 0x538, 4, .LUI .x14 (.int64 1), .x14,
    0x00001000#32, (by decide)
  let r10 := r9.set .x14 0x00001000#32
  have s10 := c2_imm ⟨r10, mkCore2Mem st, csrs⟩, 0x53c, 4, .ADDI .x14 .x14 (.int64 1), .x14,
    0x00001001#32, (by reg_norm; decide)
  let r11 := r10.set .x14 0x00001001#32
  have hr11P : ∀ r : Reg, r ≠ .x12 → r ≠ .x13 → r ≠ .x14 → r11.get r = regs.get r := by
    intro r h12r h13r h14r
    dsimp only [r11, r10, r9, r8, r7, r6, r5, r4, r3, r2, r1]
    simp only [RegFile.get_set_of_ne _ h14r.symm, RegFile.get_set_of_ne _ h13r.symm,
      RegFile.get_set_of_ne _ h12r.symm]
  -- 4-iteration inner loop `.Lcbd2_p` (`0x540 → 0x568`)
  let Inv : Nat → MachineState 32 → Prop := fun p s =>
    ∃ rf stP,
      s = ⟨⟨rf, mkCore2Mem stP, csrs⟩, Int64.ofNat (if p = 4 then 0x568 else 0x540)⟩ ∧
      rf.get .x10 = 0x09e0#32 + BitVec.ofNat 32 (4 * (base + 4 * k + p)) ∧
      rf.get .x12 = (cbd2SwarWord w).ushiftRight (8 * p) ∧
      rf.get .x13 = BitVec.ofNat 32 (4 - p) ∧
      rf.get .x14 = 0x00001001#32 ∧
      (∀ r : Reg, r ≠ .x10 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → r ≠ .x26 →
        rf.get r = regs.get r) ∧
      (∀ i : Fin 392, stP i =
        if base + 4 * k ≤ i.val ∧ i.val < base + 4 * k + p then
          let pair := cbd2PairWord w (i.val - (base + 4 * k))
          if addMode then pair + st i else pair + 0x0CFF0CFF#32
        else st i)
  have hInit : Inv 0 ⟨⟨r11, mkCore2Mem st, csrs⟩, Int64.ofNat 0x540⟩ :=
    ⟨r11, st, rfl,
      by rw [hr11P .x10 (by decide) (by decide) (by decide), hx10]; simp [base],
      by reg_norm; simp,
      by reg_norm,
      RegFile.get_set_same _ (by decide) _,
      fun r _ h12r h13r h14r _ _ => hr11P r h12r h13r h14r,
      fun i => by rw [ite_eq_right (by omega)]⟩
  obtain ⟨sF, hInvF, hLoop⟩ := c2Reach_loop (n := 4) (Inv := Inv)
    (Δf := c2CbdInnerIterLeak buf addMode k) hInit fun p hp s hs => by
      rcases hs with ⟨rf, stP, rfl, h10, h12, h13, h14, hPres, hStP⟩
      simp only [show p ≠ 4 by omega, ↓reduceIte]
      let ip : Fin 392 := ⟨base + 4 * k + p, by omega⟩
      have hstP : stP ip = st ip := by rw [hStP ip, ite_eq_right (by dsimp only [ip]; omega)]
      let b8 := (cbd2SwarWord w).ushiftRight (8 * p) &&& 255#32
      have a0 := c2_imm ⟨rf, mkCore2Mem stP, csrs⟩, 0x540, 4, .ANDI .x15 .x12 (.int64 255),
        .x15, b8, (by rw [h12, show (255 : Int64).toBitVec.setWidth 32 = 255#32 by decide])
      let f1 := rf.set .x15 b8
      have a1 := c2_alu ⟨f1, mkCore2Mem stP, csrs⟩, 0x544, 4, .MUL .x15 .x15 .x14, .x15,
        b8 * 0x00001001#32, (by reg_norm; rw [h14])
      let f2 := f1.set .x15 (b8 * 0x00001001#32)
      let pair := cbd2PairWord w p
      have a2 := c2_alu ⟨f2, mkCore2Mem stP, csrs⟩, 0x548, 4, .AND .x15 .x15 .x4, .x15, pair,
        (by
          dsimp only [f2, f1, pair, cbd2PairWord, b8]
          reg_norm
          rw [hPres .x4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hx4])
      let f3 := f2.set .x15 pair
      have hbeq27 : (f3.get .x27 == f3.get .x0) = !addMode := by
        reg_norm
        rw [hPres .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hx27]
      have a3 := c2_step_branch (d := ⟨f3, mkCore2Mem stP, csrs⟩) (tgt := 0x558) (taken := !addMode)
        (by decide) (by decide) (by decide)
        (c2_fd 0x54c 4 ⟨.BEQ .x27 .x0 (.int64 12)⟩ (by decide +kernel))
        (Or.inl ⟨.x27, .x0, rfl, hbeq27⟩) (by decide)
      let outW := if addMode then pair + st ip else pair + 0x0CFF0CFF#32
      have hMid : ∃ f4,
          C2Reach ⟨⟨f3, mkCore2Mem stP, csrs⟩,
            Int64.ofNat (if (!addMode) = true then 0x558 else 0x550)⟩
            ⟨⟨f4, mkCore2Mem stP, csrs⟩, Int64.ofNat 0x55c⟩
            (if addMode then [.fetch 0x550#32 4,
              .load (0x09e0#32 + BitVec.ofNat 32 (4 * ip.val)) .W32,
              .fetch 0x554#32 2, .fetch 0x556#32 2, .jump] else [.fetch 0x558#32 4]) ∧
          f4.get .x15 = outW ∧
          (∀ r : Reg, r ≠ .x15 → r ≠ .x26 → f4.get r = rf.get r) := by
        cases addMode
        · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
          have c0 := c2_alu ⟨f3, mkCore2Mem stP, csrs⟩, 0x558, 4, .ADD .x15 .x15 .x6, .x15,
            pair + 0x0CFF0CFF#32,
            (by
              reg_norm
              rw [hPres .x6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                hx6])
          refine ⟨f3.set .x15 (pair + 0x0CFF0CFF#32), c0, RegFile.get_set_same _ (by decide) _,
            fun r h15r _ => by
              dsimp only [f3, f2, f1]
              simp only [RegFile.get_set_of_ne _ h15r.symm]⟩
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have c0 := c2_lws f3, stP, csrs, ip, 0x550, 4,
              .LW .x26 { base := .x10, offset := .int64 0 }, (by
              reg_norm
              rw [h10]
              simp [ip])
          rw [hstP] at c0
          let f3a := f3.set .x26 (st ip)
          have c1 := c2_alu ⟨f3a, mkCore2Mem stP, csrs⟩, 0x554, 2, .ADD .x15 .x15 .x26, .x15,
            pair + st ip, (by dsimp only [f3a]; reg_norm)
          let f3b := f3a.set .x15 (pair + st ip)
          have c2 := c2_step_jal (d := ⟨f3b, mkCore2Mem stP, csrs⟩) (tgt := 0x55c) (by decide)
            (by decide) (by decide) (c2_fd 0x556 2 ⟨.JAL .x0 (.int64 6)⟩ (by decide +kernel))
            (by decide)
          rw [RegFile.set_x0] at c2
          refine ⟨f3b, (c0.trans c1).trans c2, RegFile.get_set_same _ (by decide) _,
            fun r h15r h26r => by
              dsimp only [f3b, f3a, f3, f2, f1]
              simp only [RegFile.get_set_of_ne _ h15r.symm, RegFile.get_set_of_ne _ h26r.symm]⟩
      obtain ⟨f4, hMidR, hf4_15, hf4P⟩ := hMid
      have a4 := c2_step_sw_stack (regs := f4) (st := stP) (csrs := csrs) (idx := ip) (by decide)
        (c2_fd 0x55c 4 ⟨.SW .x15 { base := .x10, offset := .int64 0 }⟩ (by decide +kernel))
        (by rw [hf4P .x10 (by decide) (by decide), h10]; simp [ip])
      rw [hf4_15] at a4
      let stP' := c2StackSet stP ip outW
      have hShr8 : ((cbd2SwarWord w).ushiftRight (8 * p)).ushiftRight 8 =
          (cbd2SwarWord w).ushiftRight (8 * (p + 1)) := by
        apply BitVec.eq_of_toNat_eq
        change ((cbd2SwarWord w).toNat >>> (8 * p)) >>> 8 = (cbd2SwarWord w).toNat >>> (8 * (p + 1))
        simp only [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
        rw [← Nat.pow_add, show 8 * p + 8 = 8 * (p + 1) by omega]
      have a5 := c2_imm ⟨f4, mkCore2Mem stP', csrs⟩, 0x560, 2, .SRLI .x12 .x12 8, .x12,
        (cbd2SwarWord w).ushiftRight (8 * (p + 1)),
        (by rw [hf4P .x12 (by decide) (by decide), h12]; exact hShr8.symm)
      let f5 := f4.set .x12 ((cbd2SwarWord w).ushiftRight (8 * (p + 1)))
      let n10 := 0x09e0#32 + BitVec.ofNat 32 (4 * (base + 4 * k + (p + 1)))
      have hAdd10 : (0x09e0#32 + BitVec.ofNat 32 (4 * (base + 4 * k + p))) + 4#32 = n10 := by
        dsimp only [n10]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      have a6 := c2_imm ⟨f5, mkCore2Mem stP', csrs⟩, 0x562, 2, .ADDI .x10 .x10 (.int64 4), .x10,
        n10, (by
          reg_norm
          rw [hf4P .x10 (by decide) (by decide), h10]
          exact hAdd10.symm)
      let f6 := f5.set .x10 n10
      have hp4 : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by omega
      have hSub1 : BitVec.ofNat 32 (4 - p) + (-1 : Int64).toBitVec.setWidth 32 =
          BitVec.ofNat 32 (4 - (p + 1)) := by
        rcases hp4 with rfl | rfl | rfl | rfl <;> decide
      have a7 := c2_imm ⟨f6, mkCore2Mem stP', csrs⟩, 0x564, 2, .ADDI .x13 .x13 (.int64 (-1)),
        .x13, BitVec.ofNat 32 (4 - (p + 1)), (by
          reg_norm
          rw [hf4P .x13 (by decide) (by decide), h13]
          exact hSub1.symm)
      let f7 := f6.set .x13 (BitVec.ofNat 32 (4 - (p + 1)))
      have hbne13 : (f7.get .x13 != f7.get .x0) = decide (p + 1 ≠ 4) := by
        reg_norm
        rcases hp4 with rfl | rfl | rfl | rfl <;> decide
      have a8 := c2_step_branch (d := ⟨f7, mkCore2Mem stP', csrs⟩) (tgt := 0x540)
        (taken := decide (p + 1 ≠ 4)) (by decide) (by decide) (by decide)
        (c2_fd 0x566 2 ⟨.BNE .x13 .x0 (.int64 (-38))⟩ (by decide +kernel))
        (Or.inr (Or.inl ⟨.x13, .x0, rfl, hbne13⟩)) (by decide)
      have hPcP : (if decide (p + 1 ≠ 4) = true then 0x540 else 0x566 + 2) =
          if p + 1 = 4 then 0x568 else 0x540 := by
        rcases hp4 with rfl | rfl | rfl | rfl <;> decide
      rw [hPcP] at a8
      refine ⟨_, ⟨f7, stP', rfl,
        by reg_norm,
        by reg_norm,
        RegFile.get_set_same _ (by decide) _,
        by reg_norm; rw [hf4P .x14 (by decide) (by decide), h14],
        fun r h10r h12r h13r h14r h15r h26r => by
          dsimp only [f7, f6, f5]
          rw [RegFile.get_set_of_ne _ h13r.symm, RegFile.get_set_of_ne _ h10r.symm,
            RegFile.get_set_of_ne _ h12r.symm, hf4P r h15r h26r,
            hPres r h10r h12r h13r h14r h15r h26r],
        fun i => ?_⟩, ?_⟩
      · dsimp only [stP']
        by_cases hi : i = ip
        · subst hi
          rw [c2StackSet_same, ite_eq_left (by dsimp only [ip]; omega),
            show ip.val - (base + 4 * k) = p by dsimp only [ip]; omega]
        · rw [c2StackSet_ne _ hi, hStP i]
          have hne : i.val ≠ base + 4 * k + p := fun h => hi (Fin.ext h)
          by_cases hc : base + 4 * k ≤ i.val ∧ i.val < base + 4 * k + p
          · simp only [hc, show base + 4 * k ≤ i.val ∧ i.val < base + 4 * k + (p + 1) by omega]
          · simp only [hc, show ¬ (base + 4 * k ≤ i.val ∧ i.val < base + 4 * k + (p + 1)) by omega]
      · have hAll := ((((((((a0.trans a1).trans a2).trans a3).trans hMidR).trans a4).trans
          a5).trans a6).trans a7).trans a8
        simpa only [c2CbdInnerIterLeak, ip, base, List.append_assoc, List.cons_append,
          List.nil_append] using hAll
  -- Outer loop branch `0x568`
  rcases hInvF with ⟨rfF, stF, rfl, h10F, _, _, _, hPresF, hStF⟩
  simp only [↓reduceIte] at hLoop
  have h10F' : rfF.get .x10 = 0x09e0#32 + BitVec.ofNat 32 (4 * (base + 4 * (k + 1))) := by
    rw [h10F, show 4 * (base + 4 * k + 4) = 4 * (base + 4 * (k + 1)) by omega]
  have h11F : rfF.get .x11 = 0x09e0#32 + BitVec.ofNat 32 (4 * (base + 128)) :=
    (hPresF .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx11
  have hbneOuter : (rfF.get .x10 != rfF.get .x11) = decide (k + 1 ≠ 32) := by
    rw [h10F', h11F]
    by_cases he : k + 1 = 32
    · rw [he]
      simp
    · have hne : 0x09e0#32 + BitVec.ofNat 32 (4 * (base + 4 * (k + 1))) ≠
          0x09e0#32 + BitVec.ofNat 32 (4 * (base + 128)) := by
        intro h
        have h1 := congrArg BitVec.toNat h
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1
        omega
      simp only [hne, he, bne_iff_ne, ne_eq, not_false_eq_true, decide_true]
  let stF' : Fin 392 → BitVec 32 := fun i =>
    if base + 4 * k ≤ i.val ∧ i.val < base + 4 * (k + 1) then
      let pair := cbd2PairWord w (i.val - (base + 4 * k))
      if addMode then pair + st i else pair + 0x0CFF0CFF#32
    else st i
  have hstFEq : stF = stF' := funext fun i => by
    rw [hStF i, show base + 4 * k + 4 = base + 4 * (k + 1) by omega]
  rw [hstFEq] at hLoop
  have bEnd := c2_step_branch (d := ⟨rfF, mkCore2Mem stF', csrs⟩) (tgt := 0x51c)
    (taken := decide (k + 1 ≠ 32)) (by decide) (by decide) (by decide)
    (c2_fd 0x568 4 ⟨.BNE .x10 .x11 (.int64 (-76))⟩ (by decide +kernel))
    (Or.inr (Or.inl ⟨.x10, .x11, rfl, hbneOuter⟩)) (by decide)
  rw [show (if decide (k + 1 ≠ 32) = true then 0x51c else 0x568 + 4) =
      if k + 1 = 32 then 0x56c else 0x51c by by_cases h : k + 1 = 32 <;> simp [h]] at bEnd
  have hTot := (((((((((((s0.trans s1).trans s2).trans s3).trans s4).trans s5).trans s6).trans
    s7).trans s8).trans s9).trans s10).trans hLoop).trans bEnd
  refine ⟨rfF, ?_, h10F', hPresF⟩
  simpa only [c2CbdWordBodyLeak, List.cons_append, List.nil_append] using hTot

/-! ## 3. Algebraic Soundness of `swarCbdLoopStack` → `samplePolyCBD2` -/

theorem swarCbdLoopStack_store_sound (buf : Bool) (ws : List (BitVec 32)) (hws : ws.length = 32)
    (st : Fin 392 → BitVec 32) :
    let st' := swarCbdLoopStack buf false ws st
    (∀ (i : Nat) (hi : i < 128),
      let w := st' ⟨polyBufWordOff buf + i,
        by cases buf <;> simp only [polyBufWordOff, Bool.false_eq_true, ↓reduceIte] <;> omega⟩
      swarLo16 w.toNat ≤ 3332 ∧ swarHi16 w.toNat ≤ 3332) ∧
    PolyModEq (c2Poly st' buf) (samplePolyCBD2 (u32ListToBytesLE ws)) := by
  have hBiasLo : swarLo16 (0x0CFF0CFF#32 : BitVec 32).toNat = mlkemQ - 2 := by decide
  have hBiasHi : swarHi16 (0x0CFF0CFF#32 : BitVec 32).toNat = mlkemQ - 2 := by decide
  have hWordAt : ∀ (j : Nat) (hj : j < 128),
      let w := swarCbdLoopStack buf false ws st ⟨polyBufWordOff buf + j,
        by cases buf <;> simp only [polyBufWordOff, Bool.false_eq_true, ↓reduceIte] <;> omega⟩
      let n0 := ((cbd2SwarWord (ws.getD (j / 4) 0#32) >>> (4 * (2 * (j % 4)))) &&& 0xF#32).toNat
      let n1 := ((cbd2SwarWord (ws.getD (j / 4) 0#32) >>> (4 * (2 * (j % 4) + 1))) &&& 0xF#32).toNat
      swarLo16 w.toNat = n0 + (mlkemQ - 2) ∧ swarHi16 w.toNat = n1 + (mlkemQ - 2) ∧
      n0 ≤ 4 ∧ n1 ≤ 4 := fun j hj => by
    have hPl := cbd2PairWord_lanes (ws.getD (j / 4) 0#32) (j % 4) (Nat.mod_lt _ (by decide))
    have hEqW : swarCbdLoopStack buf false ws st ⟨polyBufWordOff buf + j,
        by cases buf <;> simp only [polyBufWordOff, Bool.false_eq_true, ↓reduceIte] <;> omega⟩ =
        cbd2PairWord (ws.getD (j / 4) 0#32) (j % 4) + 0x0CFF0CFF#32 := by
      unfold swarCbdLoopStack
      rw [ite_eq_left (by dsimp only; omega)]
      simp only [Bool.false_eq_true, ↓reduceIte,
        show polyBufWordOff buf + j - polyBufWordOff buf = j by omega]
    have hPackUn :
        swarLo16 (cbd2PairWord (ws.getD (j / 4) 0#32) (j % 4)).toNat =
          ((cbd2SwarWord (ws.getD (j / 4) 0#32) >>> (4 * (2 * (j % 4)))) &&& 0xF#32).toNat ∧
        swarHi16 (cbd2PairWord (ws.getD (j / 4) 0#32) (j % 4)).toNat =
          ((cbd2SwarWord (ws.getD (j / 4) 0#32) >>> (4 * (2 * (j % 4) + 1))) &&& 0xF#32).toNat := by
      rw [hPl.2.2, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by unfold packSwar16; have := hPl.1; have := hPl.2.1; omega)]
      exact swar16_unpack_pack _ _ (by have := hPl.1; omega)
    have hq : mlkemQ = 3329 := rfl
    have hAdd := swar_bv32_add_lanes (cbd2PairWord (ws.getD (j / 4) 0#32) (j % 4)) 0x0CFF0CFF#32
      (by rw [hPackUn.1, hBiasLo, hq]; have := hPl.1; omega)
      (by rw [hPackUn.2, hBiasHi, hq]; have := hPl.2.1; omega)
    dsimp only
    rw [hEqW, hAdd.1, hAdd.2, hPackUn.1, hPackUn.2, hBiasLo, hBiasHi]
    exact ⟨rfl, rfl, hPl.1, hPl.2.1⟩
  refine ⟨fun i hi => by
    have h := hWordAt i hi
    have hq : mlkemQ = 3329 := rfl
    dsimp only at h ⊢
    omega, fun idx hidx => ?_⟩
  have hw : idx / 2 < 128 := by dsimp only [mlkemN] at hidx; omega
  have hCbd := cbd2_words32_coeff_exact ws hws idx hidx
  have hW := hWordAt (idx / 2) hw
  have hDiv8 : idx / 2 / 4 = idx / 8 := by rw [Nat.div_div_eq_div_mul]
  dsimp only [c2Poly]
  rw [polyOfWords128_getD _ hidx, c2PolyWords_getD _ buf hw,
    show (samplePolyCBD2 (u32ListToBytesLE ws)).getD idx 0 % mlkemQ =
      (samplePolyCBD2 (u32ListToBytesLE ws)).getD idx 0 by rw [← hCbd.2, Nat.mod_mod],
    ← hCbd.2]
  by_cases he : idx % 2 = 0
  · simp only [he, ↓reduceIte]
    rw [hW.1, hDiv8, show 2 * ((idx / 2) % 4) = idx % 8 by omega, Nat.add_comm]
  · simp only [he, ↓reduceIte]
    rw [hW.2.1, hDiv8, show 2 * ((idx / 2) % 4) + 1 = idx % 8 by omega, Nat.add_comm]

/-- `swarDoNttStack` preserves `polyBufAddr buf` in stack slot 6 (`24(sp)`). -/
private theorem swarDoNttStack_slot6 (buf : Bool) (ra : BitVec 32) (st : Fin 392 → BitVec 32) :
    swarDoNttStack buf ra st ⟨6, by decide⟩ = polyBufAddr buf := by
  have hBaseGe : 8 ≤ polyBufWordOff buf :=
    (show ∀ b : Bool, 8 ≤ polyBufWordOff b by decide) buf
  dsimp only [swarDoNttStack]
  have hL : ∀ m ≤ 7,
      ((List.range m).foldl (fun acc l => swarNttLayerUpdate buf l acc)
        (swarNttBiasUpdate buf (c2StackSet (c2StackSet st ⟨1, by decide⟩ ra)
          ⟨6, by decide⟩ (polyBufAddr buf)))) ⟨6, by decide⟩ = polyBufAddr buf := by
    intro m hm
    induction m with
    | zero =>
      simp only [List.range_zero, List.foldl_nil, swarNttBiasUpdate,
        show ¬ (polyBufWordOff buf ≤ 6 ∧ 6 < polyBufWordOff buf + 64) by omega, ↓reduceIte,
        c2StackSet_same]
    | succ r ihr =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hSnd : ∀ (stM : Fin 392 → BitVec 32),
          swarNttLayerUpdate buf r stM ⟨6, by decide⟩ = stM ⟨6, by decide⟩ := fun stM => by
        dsimp only [swarNttLayerUpdate]
        have hAux : ∀ q ≤ 2 ^ r,
            ((List.range q).foldl (fun acc blk =>
              swarNttBlockUpdate (polyBufWordOff buf) (64 / 2 ^ r) blk
                (BitVec.ofNat 32 ((core2ZetaU16 (2 ^ r + blk) * mlkemQInv32) % 2 ^ 32)) acc)
              stM) ⟨6, by decide⟩ = stM ⟨6, by decide⟩ := by
          intro q hq
          induction q with
          | zero => rfl
          | succ s ihs =>
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
            simp only [swarNttBlockUpdate,
              show ¬ (polyBufWordOff buf + s * (2 * (64 / 2 ^ r)) ≤ 6 ∧
                6 < polyBufWordOff buf + s * (2 * (64 / 2 ^ r)) + 64 / 2 ^ r) by omega,
              show ¬ (polyBufWordOff buf + s * (2 * (64 / 2 ^ r)) + 64 / 2 ^ r ≤ 6 ∧
                6 < polyBufWordOff buf + s * (2 * (64 / 2 ^ r)) + 2 * (64 / 2 ^ r)) by omega,
              ↓reduceIte]
            exact ihs (by omega)
        exact hAux (2 ^ r) (Nat.le_refl _)
      exact (hSnd _).trans (ihr (by omega))
  exact hL 7 (Nat.le_refl _)

/-- Pure `C2Reach` spec for `.Lcbd_post_ntt` (`0x56c → 0x070`). -/
private theorem c2_cbd_epilogue_spec {regs : RegFile 32} {st2 : Fin 392 → BitVec 32}
    {csrs : CsrFile 32} {buf : Bool} {arg : BitVec 32}
    (hx2 : regs.get .x2 = 0x09e0#32) (hx3 : regs.get .x3 = 3329#32)
    (hst4 : st2 ⟨4, by decide⟩ = 0x0758#32) (hst6 : st2 ⟨6, by decide⟩ = polyBufAddr buf)
    (hst7 : st2 ⟨7, by decide⟩ = arg)
    (hBndNtt : ((arg &&& 4#32) != 0#32) = true →
      ∀ (i : Nat) (hi : i < 128),
        let w := st2 ⟨polyBufWordOff buf + i,
          by cases buf <;> simp only [polyBufWordOff, Bool.false_eq_true, ↓reduceIte] <;> omega⟩
        swarLo16 w.toNat ≤ 3332 ∧ swarHi16 w.toNat ≤ 3332) :
    let doNtt := (arg &&& 4#32) != 0#32
    let canon := (arg &&& 8#32) != 0#32
    let st3 := if doNtt then swarDoNttStack buf 0x580#32 st2 else st2
    let st' := swarCanonBufStack buf canon st3
    ∃ regs' lk,
      C2Reach ⟨⟨regs, mkCore2Mem st2, csrs⟩, Int64.ofNat 0x56c⟩
        ⟨⟨regs', mkCore2Mem st', csrs⟩, Int64.ofNat 0x070⟩ lk ∧
      C2LeakSafe lk ∧
      fetchPcsOfLeak lk =
        [0x56c#32, 0x570#32, 0x574#32, 0x578#32] ++
        (if doNtt then [0x57c#32, 0x57e#32] ++ fetchPcsOfLeak (c2DoNttLeak buf 0x580#32) else []) ++
        [0x580#32, 0x584#32] ++ fetchPcsOfLeak (c2PostCanonChkLeak buf canon) ∧
      regs'.get .x2 = 0x09e0#32 ∧ regs'.get .x3 = 3329#32 := by
  let doNtt := (arg &&& 4#32) != 0#32
  let canon := (arg &&& 8#32) != 0#32
  let st3 := if doNtt then swarDoNttStack buf 0x580#32 st2 else st2
  have hBaseGe : 8 ≤ polyBufWordOff buf :=
    (show ∀ b : Bool, 8 ≤ polyBufWordOff b by decide) buf
  have e0 := c2_step_jal (d := ⟨regs, mkCore2Mem st2, csrs⟩) (tgt := 0x570)
    (by decide) (by decide) (by decide)
    (c2_fd 0x56c 4 ⟨.JAL .x0 (.int64 4)⟩ (by decide +kernel)) (by decide)
  rw [RegFile.set_x0] at e0
  have e1 := c2_lws regs, st2, csrs, ⟨7, by decide⟩, 0x570, 4,
      .LW .x12 { base := .x2, offset := .int64 28 }, (by
      rw [hx2]
      decide)
  rw [hst7] at e1
  let re1 := regs.set .x12 arg
  have e2 := c2_imm ⟨re1, mkCore2Mem st2, csrs⟩, 0x574, 4, .ANDI .x13 .x12 (.int64 4), .x13,
    arg &&& 4#32, (by reg_norm; rw [show (4 : Int64).toBitVec.setWidth 32 = 4#32 by decide])
  let re2 := re1.set .x13 (arg &&& 4#32)
  have hbeq4 : (re2.get .x13 == re2.get .x0) = !doNtt := by
    dsimp only [re2, doNtt]
    reg_norm
    cases h : (arg &&& 4#32 == 0#32) <;> simp [bne, h]
  have e3 := c2_step_branch (d := ⟨re2, mkCore2Mem st2, csrs⟩) (tgt := 0x580) (taken := !doNtt)
    (by decide) (by decide) (by decide)
    (c2_fd 0x578 4 ⟨.BEQ .x13 .x0 (.int64 8)⟩ (by decide +kernel))
    (Or.inl ⟨.x13, .x0, rfl, hbeq4⟩) (by decide)
  have hNttBranch : ∃ re3 lkNtt,
      C2Reach ⟨⟨re2, mkCore2Mem st2, csrs⟩, Int64.ofNat (if (!doNtt) = true then 0x580 else 0x57c)⟩
        ⟨⟨re3, mkCore2Mem st3, csrs⟩, Int64.ofNat 0x580⟩ lkNtt ∧
      C2LeakSafe lkNtt ∧
      fetchPcsOfLeak lkNtt =
        (if doNtt then [0x57c#32, 0x57e#32] ++ fetchPcsOfLeak (c2DoNttLeak buf 0x580#32) else []) ∧
      re3.get .x2 = 0x09e0#32 ∧ re3.get .x3 = 3329#32 ∧
      st3 ⟨4, by decide⟩ = 0x0758#32 ∧ st3 ⟨6, by decide⟩ = polyBufAddr buf ∧
      st3 ⟨7, by decide⟩ = arg := by
    by_cases hN : doNtt = true
    · have hSt3 : st3 = swarDoNttStack buf 0x580#32 st2 := by
        dsimp only [st3]
        rw [ite_eq_left hN]
      simp only [hN, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have n0 := c2_lws re2, st2, csrs, ⟨6, by decide⟩, 0x57c, 2,
          .LW .x10 { base := .x2, offset := .int64 24 }, (by
          reg_norm
          rw [hx2]
          decide)
      rw [hst6] at n0
      let rn1 := re2.set .x10 (polyBufAddr buf)
      have n1 := c2_step_jal (d := ⟨rn1, mkCore2Mem st2, csrs⟩) (tgt := 0x194) (by decide)
        (by decide) (by decide) (c2_fd 0x57e 2 ⟨.JAL .x1 (.int64 (-1002))⟩ (by decide +kernel))
        (by decide)
      let rn2 := rn1.set .x1 0x580#32
      obtain ⟨rn3, hNttR, _, hn3_2, hn3_3, _, hst3_4, hst3Out, _, _⟩ :=
        c2_do_ntt_spec (regs := rn2) (st := st2) (csrs := csrs) (buf := buf) (ra := 0x580#32)
          (by decide) (RegFile.get_set_same _ (by decide) _)
          (by reg_norm; exact hx2)
          (by reg_norm; exact hx3)
          (by reg_norm) hst4 (hBndNtt hN)
      rw [hSt3]
      refine ⟨rn3, _, (n0.trans n1).trans hNttR,
        c2LeakSafe_append (c2LeakSafe_check_events _ (by decide +kernel))
          (c2DoNttLeak_safe buf 0x580#32),
        by simp only [fetchPcsOfLeak, List.cons_append, List.nil_append],
        hn3_2, hn3_3, hst3_4, swarDoNttStack_slot6 buf 0x580#32 st2,
        by rw [hst3Out ⟨7, by decide⟩ (by decide) (by decide) (by dsimp only; omega), hst7]⟩
    · have hNF : doNtt = false := by cases h : doNtt <;> simp_all
      have hSt3 : st3 = st2 := by
        dsimp only [st3]
        rw [ite_eq_right (by rw [hNF]; decide)]
      simp only [hNF, Bool.not_false, ↓reduceIte]
      rw [hSt3]
      refine ⟨re2, [], C2Reach.refl _, c2LeakSafe_nil, rfl,
        by reg_norm; exact hx2,
        by reg_norm; exact hx3,
        hst4, hst6, hst7⟩
  obtain ⟨re3, lkNtt, hNttBR, hNttBSafe, hNttBPcs, hre3_2, hre3_3, hst3_4, hst3_6, hst3_7⟩ :=
    hNttBranch
  have e4 := c2_lws re3, st3, csrs, ⟨7, by decide⟩, 0x580, 4,
      .LW .x12 { base := .x2, offset := .int64 28 }, (by
      rw [hre3_2]
      decide)
  rw [hst3_7] at e4
  let re4 := re3.set .x12 arg
  have e5 := c2_imm ⟨re4, mkCore2Mem st3, csrs⟩, 0x584, 4, .ANDI .x13 .x12 (.int64 8), .x13,
    arg &&& 8#32, (by reg_norm; rw [show (8 : Int64).toBitVec.setWidth 32 = 8#32 by decide])
  let re5 := re4.set .x13 (arg &&& 8#32)
  have hbeq8 : (re5.get .x13 == 0#32) = !canon := by
    dsimp only [re5, canon]
    reg_norm
    cases h : (arg &&& 8#32 == 0#32) <;> simp [bne, h]
  obtain ⟨re6, hCanR, hre6_2, hre6_3⟩ := c2_post_canon_chk_spec (regs := re5) (st := st3)
    (csrs := csrs) (buf := buf) (canon := canon)
    (by reg_norm; exact hre3_2)
    (by reg_norm; exact hre3_3)
    hbeq8 hst3_4 hst3_6
  have hCanSafe := c2PostCanonChkLeak_safe buf canon
  refine ⟨re6, _, ((((((e0.trans e1).trans e2).trans e3).trans hNttBR).trans e4).trans e5).trans
    hCanR, by c2_safe,
    by
      simp only [fetchPcsOfLeak_append, hNttBPcs, fetchPcsOfLeak, List.append_assoc,
        List.cons_append, List.nil_append]
      rfl,
    hre6_2, hre6_3⟩

/-! ## 4. Full `.Lcmd_cbd` (`0x4f0 → 0x070`) `Core2StreamExec` Spec -/

/-- Exact secret-independent PC trace of `.Lcmd_cbd` (`0x4f0 → 0x070`). -/
noncomputable def c2CmdCbdPcs (buf addMode doNtt canon : Bool) (src : Fin 3) : List (BitVec 32) :=
  [0x4f0#32, 0x4f4#32] ++
  (if buf then [0x0e4#32, 0x0e8#32, 0x0ea#32] else [0x0e4#32, 0x0ec#32, 0x0ee#32]) ++
  [0x4f8#32, 0x4fa#32, 0x4fc#32, 0x500#32, 0x504#32, 0x508#32, 0x50a#32, 0x50c#32,
   0x510#32, 0x514#32, 0x518#32] ++
  ((List.range 32).map fun k =>
    [0x51c#32] ++ c2ReadFifoSelPcs src ++
      fetchPcsOfLeak (c2CbdWordBodyLeak buf addMode k)).flatten ++
  [0x56c#32, 0x570#32, 0x574#32, 0x578#32] ++
  (if doNtt then [0x57c#32, 0x57e#32] ++ fetchPcsOfLeak (c2DoNttLeak buf 0x580#32) else []) ++
  [0x580#32, 0x584#32] ++ fetchPcsOfLeak (c2PostCanonChkLeak buf canon)

private theorem swarCbd_store_post_mod (rf0 : RegFile 32) (buf doNtt canon : Bool)
    (ws : List (BitVec 32)) (hws : ws.length = 32)
    (st1 : Fin 392 → BitVec 32) (hst1_4 : st1 ⟨4, by decide⟩ = 0x0758#32) :
    let st2 := swarCbdLoopStack buf false ws st1
    let st3 := if doNtt then swarDoNttStack buf 0x580#32 st2 else st2
    PolyModEq (c2Poly (swarCanonBufStack buf canon st3) buf)
      (if doNtt then ntt (samplePolyCBD2 (u32ListToBytesLE ws))
       else samplePolyCBD2 (u32ListToBytesLE ws)) := by
  intro st2 st3
  have hCanMod := (swarCanonBufStack_sound buf canon st3).2.1
  have hCbdSnd := swarCbdLoopStack_store_sound buf ws hws st1
  cases doNtt
  · exact polyModEq_trans hCanMod hCbdSnd.2
  · have hst2_4 : st2 ⟨4, by decide⟩ = 0x0758#32 := by
      dsimp only [st2, swarCbdLoopStack]
      have h4 : ¬ (polyBufWordOff buf ≤ 4 ∧ 4 < polyBufWordOff buf + 128) := by
        cases buf <;> simp only [polyBufWordOff, Bool.false_eq_true, ↓reduceIte] <;> omega
      simp only [h4, ↓reduceIte]
      exact hst1_4
    let rfD : RegFile 32 :=
      ((((rf0.set .x1 0x580#32).set .x2 0x09e0#32).set .x3 3329#32).set .x10 (polyBufAddr buf))
    obtain ⟨_, _, _, _, _, _, _, _, _, hNttMod⟩ :=
      c2_do_ntt_spec (regs := rfD) (st := st2) (csrs := {}) (buf := buf) (ra := 0x580#32)
        (by decide) (by dsimp only [rfD]; reg_norm) (by dsimp only [rfD]; reg_norm)
        (by dsimp only [rfD]; reg_norm) (by dsimp only [rfD]; reg_norm) hst2_4 hCbdSnd.1
    have hNttCongr : ntt (c2Poly st2 buf) = ntt (samplePolyCBD2 (u32ListToBytesLE ws)) :=
      ntt_congr_mod hCbdSnd.2
    exact polyModEq_trans hCanMod (by simpa only [st3, ↓reduceIte, hNttCongr] using hNttMod)

private theorem cbd_in_stream_eq (src : Fin 3) (ws : List (BitVec 32)) (hws : ws.length = 32) :
    ((List.range 32).map fun k => [(core2SrcFifoId src, ws.getD k 0#32)]).flatten =
      ws.map fun w => (core2SrcFifoId src, w) := by
  have hfl : ∀ l : List Nat,
      (l.map fun j => [(core2SrcFifoId src, ws.getD j 0#32)]).flatten =
      l.map fun j => (core2SrcFifoId src, ws.getD j 0#32) := by
    intro l
    induction l with
    | nil => rfl
    | cons a tl ihtl => simp only [List.map_cons, List.flatten_cons, List.singleton_append, ihtl]
  rw [hfl]
  apply List.ext_getElem (by rw [List.length_map, List.length_map, List.length_range, hws])
  intro k hk _
  have hk32 : k < 32 := by rw [List.length_map, List.length_range] at hk; exact hk
  rw [List.getElem_map, List.getElem_map, List.getElem_range]
  exact congrArg (fun v => (core2SrcFifoId src, v))
    (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl)

private theorem c2_cbd_prologue_spec {regs : RegFile 32} {st : Fin 392 → BitVec 32}
    {arg : BitVec 32} (hsrcLt : ((arg.ushiftRight 4) &&& 3#32).toNat < 3)
    (hx2 : regs.get .x2 = 0x09e0#32) (hx3 : regs.get .x3 = 3329#32) (hx12 : regs.get .x12 = arg)
    (hst4 : st ⟨4, by decide⟩ = 0x0758#32) :
    let buf := (arg &&& 1#32) != 0#32
    let src : Fin 3 := ⟨((arg.ushiftRight 4) &&& 3#32).toNat, hsrcLt⟩
    let addMode := (arg &&& 128#32) != 0#32
    let base := polyBufWordOff buf
    let st1 := c2StackSet st ⟨6, by decide⟩ (polyBufAddr buf)
    ∃ rf lk,
      C2Reach ⟨⟨regs, mkCore2Mem st, {}⟩, Int64.ofNat 0x4f0⟩
        ⟨⟨rf, mkCore2Mem st1, {}⟩, Int64.ofNat 0x51c⟩ lk ∧
      C2LeakSafe lk ∧
      fetchPcsOfLeak lk = [0x4f0#32, 0x4f4#32] ++
        (if buf then [0x0e4#32, 0x0e8#32, 0x0ea#32] else [0x0e4#32, 0x0ec#32, 0x0ee#32]) ++
        [0x4f8#32, 0x4fa#32, 0x4fc#32, 0x500#32, 0x504#32, 0x508#32, 0x50a#32, 0x50c#32,
         0x510#32, 0x514#32, 0x518#32] ∧
      rf.get .x2 = 0x09e0#32 ∧ rf.get .x3 = 3329#32 ∧
      rf.get .x4 = 0x00070007#32 ∧ rf.get .x5 = 0xCCCCCCCC#32 ∧
      rf.get .x6 = 0x0CFF0CFF#32 ∧ rf.get .x7 = BitVec.ofNat 32 src.val ∧
      rf.get .x8 = 0x55555555#32 ∧ rf.get .x9 = 0x33333333#32 ∧
      rf.get .x10 = 0x09e0#32 + BitVec.ofNat 32 (4 * base) ∧
      rf.get .x11 = 0x09e0#32 + BitVec.ofNat 32 (4 * (base + 128)) ∧
      (rf.get .x27 == 0#32) = !addMode := by
  let buf := (arg &&& 1#32) != 0#32
  let src : Fin 3 := ⟨((arg.ushiftRight 4) &&& 3#32).toNat, hsrcLt⟩
  let addMode := (arg &&& 128#32) != 0#32
  let base := polyBufWordOff buf
  have hBufAddr : polyBufAddr buf = 0x09e0#32 + BitVec.ofNat 32 (4 * base) :=
    (show ∀ b : Bool, polyBufAddr b = 0x09e0#32 + BitVec.ofNat 32 (4 * polyBufWordOff b) by decide)
      buf
  have hBufEnd : polyBufAddr buf + 512#32 = 0x09e0#32 + BitVec.ofNat 32 (4 * (base + 128)) :=
    (show ∀ b : Bool, polyBufAddr b + 512#32 =
      0x09e0#32 + BitVec.ofNat 32 (4 * (polyBufWordOff b + 128)) by decide) buf
  have p0 := c2_imm ⟨regs, mkCore2Mem st, {}⟩, 0x4f0, 4, .ANDI .x10 .x12 (.int64 1), .x10,
    arg &&& 1#32, (by rw [hx12, show (1 : Int64).toBitVec.setWidth 32 = 1#32 by decide])
  let r1 := regs.set .x10 (arg &&& 1#32)
  have p1 := c2_step_jal (d := ⟨r1, mkCore2Mem st, {}⟩) (tgt := 0x0e4) (by decide) (by decide)
    (by decide) (c2_fd 0x4f4 4 ⟨.JAL .x26 (.int64 (-1040))⟩ (by decide +kernel)) (by decide)
  let r2 := r1.set .x26 0x4f8#32
  have h10Eq : r2.get .x10 = if buf then 1#32 else 0#32 := by
    dsimp only [r2, r1, buf]
    reg_norm
    have hBit : (arg &&& 1#32).toNat < 2 := by wnf_omega
    by_cases h0 : arg &&& 1#32 = 0#32
    · simp [h0]
    · have h1 : arg &&& 1#32 = 1#32 := BitVec.eq_of_toNat_eq (by
        have hne : (arg &&& 1#32).toNat ≠ 0 := fun hz => h0 (BitVec.eq_of_toNat_eq hz)
        simp only [BitVec.toNat_ofNat]
        omega)
      simp [h1]
  have p2 := c2_get_buf_ptr_spec (regs := r2) (st := st) (csrs := {}) (buf := buf) (ra := 0x4f8#32)
    (by reg_norm; exact hx2) h10Eq (RegFile.get_set_same _ (by decide) _)
    (by decide)
  let r3 := r2.set .x10 (polyBufAddr buf)
  have p3 := c2_step_sw_stack (regs := r3) (st := st) (csrs := {}) (idx := ⟨6, by decide⟩)
    (by decide) (c2_fd 0x4f8 2 ⟨.SW .x10 { base := .x2, offset := .int64 24 }⟩ (by decide +kernel))
    (by reg_norm; rw [hx2]; decide)
  rw [RegFile.get_set_same _ (by decide)] at p3
  let st1 := c2StackSet st ⟨6, by decide⟩ (polyBufAddr buf)
  have hst1_4 : st1 ⟨4, by decide⟩ = 0x0758#32 := by
    dsimp only [st1]
    rw [c2StackSet_ne _ (by decide), hst4]
  have p4 := c2_lws r3, st1, {}, ⟨4, by decide⟩, 0x4fa, 2,
      .LW .x14 { base := .x2, offset := .int64 16 }, (by
      reg_norm
      rw [hx2]
      decide)
  rw [hst1_4] at p4
  let r4 := r3.set .x14 0x0758#32
  have p5 := c2_imm ⟨r4, mkCore2Mem st1, {}⟩, 0x4fc, 4, .SRLI .x7 .x12 4, .x7,
    arg.ushiftRight 4, (by reg_norm; rw [hx12])
  let r5 := r4.set .x7 (arg.ushiftRight 4)
  have hSrcBv : (arg.ushiftRight 4) &&& 3#32 = BitVec.ofNat 32 src.val := by
    apply BitVec.eq_of_toNat_eq
    dsimp only [src]
    rw [BitVec.toNat_ofNat]
    omega
  have p6 := c2_imm ⟨r5, mkCore2Mem st1, {}⟩, 0x500, 4, .ANDI .x7 .x7 (.int64 3), .x7,
    BitVec.ofNat 32 src.val,
    (by reg_norm; rw [show (3 : Int64).toBitVec.setWidth 32 = 3#32 by decide, hSrcBv])
  let r6 := r5.set .x7 (BitVec.ofNat 32 src.val)
  have p7 := c2_imm ⟨r6, mkCore2Mem st1, {}⟩, 0x504, 4, .ANDI .x27 .x12 (.int64 128), .x27,
    arg &&& 128#32, (by
      reg_norm
      rw [hx12, show (128 : Int64).toBitVec.setWidth 32 = 128#32 by decide])
  let r7 := r6.set .x27 (arg &&& 128#32)
  have hroCbd : core2RodataWords.getD 7 0#32 = 0x55555555#32 ∧
      core2RodataWords.getD 8 0#32 = 0x33333333#32 ∧
      core2RodataWords.getD 9 0#32 = 0xCCCCCCCC#32 ∧
      core2RodataWords.getD 10 0#32 = 0x0CFF0CFF#32 ∧
      core2RodataWords.getD 11 0#32 = 0x00070007#32 := by decide
  have p8 := c2_lwr r7, st1, {}, ⟨7, by decide⟩, 0x508, 2,
      .LW .x8 { base := .x14, offset := .int64 28 }, (by
      reg_norm
      decide)
  rw [hroCbd.1] at p8
  let r8 := r7.set .x8 0x55555555#32
  have p9 := c2_lwr r8, st1, {}, ⟨8, by decide⟩, 0x50a, 2,
      .LW .x9 { base := .x14, offset := .int64 32 }, (by
      reg_norm
      decide)
  rw [hroCbd.2.1] at p9
  let r9 := r8.set .x9 0x33333333#32
  have p10 := c2_lwr r9, st1, {}, ⟨9, by decide⟩, 0x50c, 4,
      .LW .x5 { base := .x14, offset := .int64 36 }, (by
      reg_norm
      decide)
  rw [hroCbd.2.2.1] at p10
  let r10 := r9.set .x5 0xCCCCCCCC#32
  have p11 := c2_lwr r10, st1, {}, ⟨10, by decide⟩, 0x510, 4,
      .LW .x6 { base := .x14, offset := .int64 40 }, (by
      reg_norm
      decide)
  rw [hroCbd.2.2.2.1] at p11
  let r11 := r10.set .x6 0x0CFF0CFF#32
  have p12 := c2_lwr r11, st1, {}, ⟨11, by decide⟩, 0x514, 4,
      .LW .x4 { base := .x14, offset := .int64 44 }, (by
      reg_norm
      decide)
  rw [hroCbd.2.2.2.2] at p12
  let r12 := r11.set .x4 0x00070007#32
  have hr12_10 : r12.get .x10 = polyBufAddr buf := by
    reg_norm
  have p13 := c2_imm ⟨r12, mkCore2Mem st1, {}⟩, 0x518, 4, .ADDI .x11 .x10 (.int64 512), .x11,
    0x09e0#32 + BitVec.ofNat 32 (4 * (base + 128)),
    (by rw [hr12_10]; exact hBufEnd.symm)
  let r13 := r12.set .x11 (0x09e0#32 + BitVec.ofNat 32 (4 * (base + 128)))
  have hBufSafe := c2GetBufPtrLeak_safe buf 0x4f8#32
  have hBufPcs : fetchPcsOfLeak (c2GetBufPtrLeak buf 0x4f8#32) =
      if buf then [0x0e4#32, 0x0e8#32, 0x0ea#32] else [0x0e4#32, 0x0ec#32, 0x0ee#32] := by
    cases buf <;> decide
  refine ⟨r13, _,
    (((((((((((((p0.trans p1).trans p2).trans p3).trans p4).trans p5).trans p6).trans
      p7).trans p8).trans p9).trans p10).trans p11).trans p12).trans p13),
    by c2_safe,
    by
      simp only [fetchPcsOfLeak_append, hBufPcs, fetchPcsOfLeak,
        List.cons_append, List.append_assoc]
      rfl,
    by reg_norm; exact hx2,
    by reg_norm; exact hx3,
    by reg_norm,
    by reg_norm,
    by reg_norm,
    by reg_norm,
    by reg_norm,
    by reg_norm,
    by dsimp only [r13]; rw [RegFile.get_set_of_ne _ (by decide), hr12_10, hBufAddr],
    RegFile.get_set_same _ (by decide) _,
    by
      dsimp only [r13, r12, r11, r10, r9, r8, addMode]
      reg_norm
      cases h : (arg &&& 128#32 == 0#32) <;> simp [bne, h]⟩

/-- **Full `.Lcmd_cbd` (`0x4f0 → 0x070`) `Core2StreamExec` + Functional Correctness + CT Spec:**
Streams 32 PRF words `ws` from `FIFO[src]` (`src : Fin 3`, strictly `≠ FIFO3`), executes
32-word SWAR `CBD_2` (store mode `addMode = false` or add-biased `addMode = true`), optional
`do_ntt` (`doNtt`), and optional canonical `scale_1` (`canon`), preserving `FIFO3`, `eventBits`,
`Core2ImemLoaded`, and all stack slots outside `{1, 6} ∪ buf`.
In store mode (`addMode = false`), proves exact functional equivalence to
`BoringSsl.Ref.MlKem768.samplePolyCBD2` (and `ntt (samplePolyCBD2 ...)` when `doNtt = true`)! -/
theorem core2_cmd_cbd_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {st : Fin 392 → BitVec 32} {arg : BitVec 32} {ws : List (BitVec 32)}
    (hws : ws.length = 32)
    (hsrcLt : ((arg.ushiftRight 4) &&& 3#32).toNat < 3)
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none) (hpc : c₀.pc = 0x4f0#32)
    (hx2 : c₀.regs.get .x2 = 0x09e0#32) (hx3 : c₀.regs.get .x3 = 3329#32)
    (hx12 : c₀.regs.get .x12 = arg)
    (hst4 : st ⟨4, by decide⟩ = 0x0758#32) (hst7 : st ⟨7, by decide⟩ = arg)
    (hNttPre : ((arg &&& 4#32) != 0#32) = true → ((arg &&& 128#32) != 0#32) = false)
    (him : Core2ImemLoaded sh₀.imems)
    (hst : readBioWords 2 sh₀ 0x09e0#32 392 = List.ofFn st)
    (hempty : (sh₀.fifos.get ⟨((arg.ushiftRight 4) &&& 3#32).toNat, by omega⟩).entries = []) :
    let buf := (arg &&& 1#32) != 0#32
    let src : Fin 3 := ⟨((arg.ushiftRight 4) &&& 3#32).toNat, hsrcLt⟩
    let addMode := (arg &&& 128#32) != 0#32
    let doNtt := (arg &&& 4#32) != 0#32
    let canon := (arg &&& 8#32) != 0#32
    let st' := swarCmdCbdStack buf addMode doNtt canon ws st
    ∃ c₁ sh₁ ops,
      Core2StreamExec c₀ sh₀ c₁ sh₁ (ws.map fun w => (core2SrcFifoId src, w)) [] ops
        (c2CmdCbdPcs buf addMode doNtt canon src) ∧
      c₁.trapped = false ∧ c₁.pendingWb = none ∧ c₁.pc = 0x070#32 ∧
      c₁.regs.get .x2 = 0x09e0#32 ∧ c₁.regs.get .x3 = 3329#32 ∧
      Core2ImemLoaded sh₁.imems ∧
      readBioWords 2 sh₁ 0x09e0#32 392 = List.ofFn st' ∧
      (sh₁.fifos.get (core2SrcFifoId src)).entries = [] ∧
      (∀ f' : FifoId, f' ≠ core2SrcFifoId src → sh₁.fifos.get f' = sh₀.fifos.get f') ∧
      sh₁.eventBits = sh₀.eventBits ∧ sh₁.fifoEvents = sh₀.fifoEvents ∧
      (addMode = false →
        PolyModEq (c2Poly st' buf)
          (if doNtt then ntt (samplePolyCBD2 (u32ListToBytesLE ws))
           else samplePolyCBD2 (u32ListToBytesLE ws))) := by
  let buf := (arg &&& 1#32) != 0#32
  let src : Fin 3 := ⟨((arg.ushiftRight 4) &&& 3#32).toNat, hsrcLt⟩
  let addMode := (arg &&& 128#32) != 0#32
  let doNtt := (arg &&& 4#32) != 0#32
  let canon := (arg &&& 8#32) != 0#32
  let base := polyBufWordOff buf
  let st1 := c2StackSet st ⟨6, by decide⟩ (polyBufAddr buf)
  have hBaseGe : 8 ≤ base := (show ∀ b : Bool, 8 ≤ polyBufWordOff b by decide) buf
  have hst1_4 : st1 ⟨4, by decide⟩ = 0x0758#32 := by
    dsimp only [st1]
    rw [c2StackSet_ne _ (by decide), hst4]
  -- Prologue `0x4f0 → 0x51c`
  obtain ⟨r13, lkPre, hPreR, hPreSafe, hPrePcs, h2P, h3P, h4P, h5P, h6P, h7P, h8P, h9P, h10P,
    h11P, h27P⟩ := c2_cbd_prologue_spec hsrcLt
    (by rw [BioCoreState.toScratchRegFile_get_lt16 _ (by decide)]; exact hx2)
    (by rw [BioCoreState.toScratchRegFile_get_lt16 _ (by decide)]; exact hx3)
    (by rw [BioCoreState.toScratchRegFile_get_lt16 _ (by decide)]; exact hx12) hst4
  obtain ⟨cA, shA, hExA, hntA, hnpA, hpcA, hregA, _, h27A, himA, hstA, hfifA, hevA, hfevA⟩ :=
    c2Reach_to_coreIoExec (by decide) (by decide) (by decide) hnt hnp hpc him hst hPreR hPreSafe
  -- 32-word streaming loop (`0x51c → 0x56c`)
  let Inv : Nat → BioCoreState → BioSharedState → Prop := fun k c sh =>
    ∃ stK : Fin 392 → BitVec 32,
      c.trapped = false ∧ c.pendingWb = none ∧
      c.pc = BitVec.ofNat 32 (if k = 32 then 0x56c else 0x51c) ∧
      c.regs.get .x2 = 0x09e0#32 ∧ c.regs.get .x3 = 3329#32 ∧
      c.regs.get .x4 = 0x00070007#32 ∧ c.regs.get .x5 = 0xCCCCCCCC#32 ∧
      c.regs.get .x6 = 0x0CFF0CFF#32 ∧ c.regs.get .x7 = BitVec.ofNat 32 src.val ∧
      c.regs.get .x8 = 0x55555555#32 ∧ c.regs.get .x9 = 0x33333333#32 ∧
      c.regs.get .x10 = 0x09e0#32 + BitVec.ofNat 32 (4 * (base + 4 * k)) ∧
      c.regs.get .x11 = 0x09e0#32 + BitVec.ofNat 32 (4 * (base + 128)) ∧
      (c.eventMask == 0#32) = !addMode ∧
      Core2ImemLoaded sh.imems ∧
      readBioWords 2 sh 0x09e0#32 392 = List.ofFn stK ∧
      (sh.fifos.get (core2SrcFifoId src)).entries = [] ∧
      (∀ f' : FifoId, f' ≠ core2SrcFifoId src → sh.fifos.get f' = sh₀.fifos.get f') ∧
      sh.eventBits = sh₀.eventBits ∧ sh.fifoEvents = sh₀.fifoEvents ∧
      (∀ i : Fin 392, stK i =
        if base ≤ i.val ∧ i.val < base + 4 * k then
          let j := i.val - base
          let pair := cbd2PairWord (ws.getD (j / 4) 0#32) (j % 4)
          if addMode then pair + st1 i else pair + 0x0CFF0CFF#32
        else st1 i)
  have hInit : Inv 0 cA shA :=
    ⟨st1, hntA, hnpA, hpcA,
      (hregA .x2 (by decide)).trans h2P, (hregA .x3 (by decide)).trans h3P,
      (hregA .x4 (by decide)).trans h4P, (hregA .x5 (by decide)).trans h5P,
      (hregA .x6 (by decide)).trans h6P, (hregA .x7 (by decide)).trans h7P,
      (hregA .x8 (by decide)).trans h8P, (hregA .x9 (by decide)).trans h9P,
      by rw [hregA .x10 (by decide), h10P]; simp [base, buf],
      (hregA .x11 (by decide)).trans h11P, by rw [h27A]; exact h27P,
      himA, hstA, by rw [hfifA]; exact hempty, fun f' _ => by rw [hfifA], hevA, hfevA,
      fun i => by rw [ite_eq_right (by omega)]⟩
  obtain ⟨cL, shL, hInvL, hLoopS⟩ := core2StreamExec_loop (n := 32) (Inv := Inv)
    (inF := fun k => [(core2SrcFifoId src, ws.getD k 0#32)])
    (outF := fun _ => [])
    (opsF := fun k => [.fifoPop (core2SrcFifoId src) (ws.getD k 0#32)])
    (pcsF := fun k => [0x51c#32] ++ c2ReadFifoSelPcs src ++
      fetchPcsOfLeak (c2CbdWordBodyLeak buf addMode k))
    hInit fun k hk c sh hs => by
      rcases hs with ⟨stK, hntK, hnpK, hpcK, h2K, h3K, h4K, h5K, h6K, h7K, h8K, h9K, h10K, h11K,
        h27K, himK, hstK, hEmpK, hOthK, hevK, hfevK, hStK⟩
      simp only [show k ≠ 32 by omega, ↓reduceIte] at hpcK
      let w := ws.getD k 0#32
      let shP : BioSharedState :=
        { sh with fifos := sh.fifos.set (core2SrcFifoId src) ((sh.fifos.get
          (core2SrcFifoId src)).push w) }
      have hPushStep : Core2StreamExec c sh c shP [(core2SrcFifoId src, w)] [] [] [] :=
        Core2StreamExec.peerPush (core2SrcFifoId_ne_3 src) (by rw [hEmpK]; decide)
      have hJal := c2_step_jal (d := ⟨c.toScratchRegFile, mkCore2Mem stK, {}⟩) (tgt := 0x0cc)
        (by decide) (by decide) (by decide)
        (c2_fd 0x51c 4 ⟨.JAL .x26 (.int64 (-1104))⟩ (by decide +kernel)) (by decide)
      obtain ⟨c1, sh1, hEx1, hnt1, hnp1, hpc1, hreg1, h26_1, h27_1, him1, hst1, hfif1, hev1,
        hfev1⟩ :=
        c2Reach_to_coreIoExec (core₀ := c) (sh₀ := shP) (by decide) (by decide) (by decide)
          hntK hnpK hpcK himK hstK hJal (c2LeakSafe_check_events _ (by decide +kernel))
      have hEnt1 : (sh1.fifos.get (core2SrcFifoId src)).entries = [w] := by
        rw [hfif1]
        dsimp only [shP]
        rw [Vec4.get_set_same]
        cases hf : sh.fifos.get (core2SrcFifoId src) with
        | mk es lr =>
          simp only [hf] at hEmpK
          subst hEmpK
          simp [BioFifo.push, BioFifo.writable, bioFifoDepth]
      obtain ⟨c2, sh2, hEx2, hSafe2, hnt2, hnp2, hpc2, h15_2, hPres2, _, h27_2, him2, hst2, hEnt2,
        hOth2, hev2, hfev2⟩ := core2_read_fifo_sel_exec (c₀ := c1) (sh₀ := sh1) (st := stK)
        (src := src) (v := w) (rest := []) (ra := 0x520) hnt1 hnp1 hpc1
        (by
          rw [hreg1 .x7 (by decide), RegFile.get_set_of_ne _ (by decide),
            BioCoreState.toScratchRegFile_get_lt16 _ (by decide), h7K])
        (by rw [h26_1, RegFile.get_set_same _ (by decide)])
        (by decide) (by decide) him1 hst1 hEnt1
      have hc2R : ∀ r : Reg, r.toNat < 16 → r ≠ .x15 → c2.toScratchRegFile.get r = c.regs.get r :=
        fun r hr16 hr15 => by
          rw [BioCoreState.toScratchRegFile_get_lt16 _ hr16, hPres2 r hr16 hr15, hreg1 r hr16,
            RegFile.get_set_of_ne _ (by intro h; subst h; exact absurd hr16 (by decide)),
            BioCoreState.toScratchRegFile_get_lt16 _ hr16]
      have hc2_27 : (c2.toScratchRegFile.get .x27 == 0#32) = !addMode := by
        rw [BioCoreState.toScratchRegFile_get_x27, h27_2, h27_1,
          RegFile.get_set_of_ne _ (by decide), BioCoreState.toScratchRegFile_get_x27]
        exact h27K
      obtain ⟨rf3, hBodyR, h3_10, h3P⟩ := c2_cbd_word_body (regs := c2.toScratchRegFile) (st := stK)
        (csrs := {}) (buf := buf) (addMode := addMode) (k := k) (w := w) hk
        ((hc2R .x2 (by decide) (by decide)).trans h2K)
        ((hc2R .x3 (by decide) (by decide)).trans h3K)
        ((hc2R .x4 (by decide) (by decide)).trans h4K)
        ((hc2R .x5 (by decide) (by decide)).trans h5K)
        ((hc2R .x6 (by decide) (by decide)).trans h6K)
        ((hc2R .x8 (by decide) (by decide)).trans h8K)
        ((hc2R .x9 (by decide) (by decide)).trans h9K)
        ((hc2R .x10 (by decide) (by decide)).trans h10K)
        ((hc2R .x11 (by decide) (by decide)).trans h11K)
        (by rw [BioCoreState.toScratchRegFile_get_lt16 _ (by decide)]; exact h15_2) hc2_27
      obtain ⟨c3, sh3, hEx3, hnt3, hnp3, hpc3, hreg3, _, h27_3, him3, hst3, hfif3, hev3, hfev3⟩ :=
        c2Reach_to_coreIoExec (core₀ := c2) (sh₀ := sh2) (by decide) (by decide)
          (by split <;> decide) hnt2 hnp2 hpc2 him2 hst2 hBodyR
          (c2CbdWordBodyLeak_safe buf addMode k hk)
      have hc3R : ∀ r : Reg, r.toNat < 16 → r ≠ .x10 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 →
          c3.regs.get r = c.regs.get r := fun r h16 h10 h12 h13 h14 h15 => by
        rw [hreg3 r h16,
          h3P r h10 h12 h13 h14 h15 (by intro h; subst h; exact absurd h16 (by decide)),
          hc2R r h16 h15]
      refine ⟨c3, sh3, ⟨_, hnt3, hnp3, hpc3,
        (hc3R .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          h2K,
        (hc3R .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          h3K,
        (hc3R .x4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          h4K,
        (hc3R .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          h5K,
        (hc3R .x6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          h6K,
        (hc3R .x7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          h7K,
        (hc3R .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          h8K,
        (hc3R .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          h9K,
        (hreg3 .x10 (by decide)).trans h3_10,
        (hc3R .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          h11K,
        by
          rw [h27_3, h3P .x27 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide)]
          exact hc2_27,
        him3, hst3, by rw [hfif3]; exact hEnt2,
        fun f' hf' => by
          rw [hfif3, hOth2 f' hf', hfif1]
          dsimp only [shP]
          rw [Vec4.get_set_of_ne _ hf'.symm, hOthK f' hf'],
        hev3.trans (hev2.trans (hev1.trans hevK)),
        hfev3.trans (hfev2.trans (hfev1.trans hfevK)), fun i => ?_⟩, ?_⟩
      · by_cases hc : base + 4 * k ≤ i.val ∧ i.val < base + 4 * (k + 1)
        · have hdiv : (i.val - base) / 4 = k := by omega
          have hmod : (i.val - base) % 4 = i.val - (base + 4 * k) := by omega
          have hstK_i : stK i = st1 i := by rw [hStK i, ite_eq_right (by omega)]
          have hlt2 : base ≤ i.val ∧ i.val < base + 4 * (k + 1) := by omega
          have hc' : polyBufWordOff buf + 4 * k ≤ i.val ∧
            i.val < polyBufWordOff buf + 4 * (k + 1) := hc
          simp only [hc', hlt2, hdiv, hmod, hstK_i, w]
          rfl
        · have hc' : ¬ (polyBufWordOff buf + 4 * k ≤ i.val ∧
            i.val < polyBufWordOff buf + 4 * (k + 1)) := hc
          rw [ite_eq_right hc', hStK i]
          by_cases hlt : base ≤ i.val ∧ i.val < base + 4 * k
          · simp only [hlt, show base ≤ i.val ∧ i.val < base + 4 * (k + 1) by omega]
          · simp only [hlt, show ¬ (base ≤ i.val ∧ i.val < base + 4 * (k + 1)) by omega]
      · have hB1 := Core2StreamExec.coreBurst hEx1 core2SafeOps_nil
        have hB2 := Core2StreamExec.coreBurst hEx2 hSafe2
        have hB3 := Core2StreamExec.coreBurst hEx3 core2SafeOps_nil
        have hS := ((hPushStep.trans hB1).trans hB2).trans hB3
        simpa [w, fetchPcsOfLeak, List.append_assoc] using hS
  -- Post-loop `.Lcbd_post_ntt` (`0x56c → 0x070`)
  rcases hInvL with ⟨st2F, hntF, hnpF, hpcF, h2F, h3F, _, _, _, _, _, _, _, _, _, himF, hstF,
    hEmpF, hOthF, hevF, hfevF, hSt2F⟩
  simp only [↓reduceIte] at hpcF
  let st2 := swarCbdLoopStack buf addMode ws st1
  rw [show st2F = st2 from funext hSt2F] at hstF
  have hst2_4 : st2 ⟨4, by decide⟩ = 0x0758#32 := by
    dsimp only [st2, swarCbdLoopStack]
    rw [ite_eq_right (by omega)]
    exact hst1_4
  have hst2_6 : st2 ⟨6, by decide⟩ = polyBufAddr buf := by
    dsimp only [st2, swarCbdLoopStack]
    rw [ite_eq_right (by omega)]
    exact c2StackSet_same _ _ _
  have hst2_7 : st2 ⟨7, by decide⟩ = arg := by
    dsimp only [st2, swarCbdLoopStack]
    rw [ite_eq_right (by omega)]
    dsimp only [st1]
    rw [c2StackSet_ne _ (by decide), hst7]
  let st3 := if doNtt then swarDoNttStack buf 0x580#32 st2 else st2
  obtain ⟨re6, lkEp, hEpR, hEpSafe, hEpPcs, hre6_2, hre6_3⟩ :=
    c2_cbd_epilogue_spec (regs := cL.toScratchRegFile) (st2 := st2) (csrs := {}) (buf := buf)
      (arg := arg)
      (by rw [BioCoreState.toScratchRegFile_get_lt16 _ (by decide)]; exact h2F)
      (by rw [BioCoreState.toScratchRegFile_get_lt16 _ (by decide)]; exact h3F)
      hst2_4 hst2_6 hst2_7
      (fun hN => by
        have hAddF : addMode = false := hNttPre hN
        dsimp only [st2]
        rw [hAddF]
        exact (swarCbdLoopStack_store_sound buf ws hws st1).1)
  obtain ⟨cEnd, shEnd, hExEnd, hntE, hnpE, hpcE, hregE, _, _, himE, hstE, hfifE, hevE, hfevE⟩ :=
    c2Reach_to_coreIoExec (core₀ := cL) (sh₀ := shL) (by decide) (by decide) (by decide)
      hntF hnpF hpcF himF hstF hEpR hEpSafe
  have hInEq := cbd_in_stream_eq src ws hws
  have hOutNil : ((List.range 32).map fun _ : Nat => ([] : List (BitVec 32))).flatten = [] := by
    decide
  have hTot := ((Core2StreamExec.coreBurst hExA core2SafeOps_nil).trans hLoopS).trans
    (Core2StreamExec.coreBurst hExEnd core2SafeOps_nil)
  have hTot' : Core2StreamExec c₀ sh₀ cEnd shEnd (ws.map fun w => (core2SrcFifoId src, w)) []
      ((List.range 32).map fun k => [.fifoPop (core2SrcFifoId src) (ws.getD k 0#32)]).flatten
      (c2CmdCbdPcs buf addMode doNtt canon src) := by
    rw [hPrePcs, hEpPcs, hInEq, hOutNil] at hTot
    simpa only [c2CmdCbdPcs, List.cons_append, List.nil_append, List.append_nil,
      List.append_assoc] using hTot
  refine ⟨cEnd, shEnd, _, hTot', hntE, hnpE, hpcE,
    (hregE .x2 (by decide)).trans hre6_2, (hregE .x3 (by decide)).trans hre6_3,
    himE, hstE, by rw [hfifE]; exact hEmpF, fun f' hf' => by rw [hfifE]; exact hOthF f' hf',
    hevE.trans hevF, hfevE.trans hfevF, fun hAddF => ?_⟩
  have hMod := swarCbd_store_post_mod c₀.toScratchRegFile buf doNtt canon ws hws st1 hst1_4
  dsimp only [st3, st2, addMode, doNtt, canon] at *
  simp only [hAddF] at hMod ⊢
  exact hMod

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p
