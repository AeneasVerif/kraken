/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio.FeMulRed

/-!
# P-256 256×256 Montgomery Multiply (`Verify1Bio.FeMul`)

Symbolic verification over `Eventually verifyStep` of `fe_mul` (`0x0f8..0x32c`, chaining into
`mont_red8_lazy_spec` at `0x32c`) and `.Llmul_j0_tail` (`0x0c0..0x0f6`) in `p256_verify_1core.S`.
Supports arbitrary aliasing among `dst`, `a`, `b` (disjoint from the 80-byte stack frame).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. 32-Bit MAC, Column Algebra, & Frame Helpers -/

private theorem u32_mac2_bound (a b x y : BitVec 32) :
    a.toNat * b.toNat + x.toNat + y.toNat < 2 ^ 32 * 2 ^ 32 := by
  have ha : a.toNat ≤ 2 ^ 32 - 1 := Nat.le_sub_one_of_lt a.isLt
  have hb : b.toNat ≤ 2 ^ 32 - 1 := Nat.le_sub_one_of_lt b.isLt
  have hx : x.toNat ≤ 2 ^ 32 - 1 := Nat.le_sub_one_of_lt x.isLt
  have hy : y.toNat ≤ 2 ^ 32 - 1 := Nat.le_sub_one_of_lt y.isLt
  have h1 : a.toNat * b.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul ha hb
  have h2 : (2 ^ 32 - 1) * (2 ^ 32 - 1) + (2 ^ 32 - 1) = (2 ^ 32 - 1) * 2 ^ 32 := by
    rw [← Nat.mul_succ]
  have h3 : (2 ^ 32 - 1) * 2 ^ 32 + 2 ^ 32 = 2 ^ 32 * 2 ^ 32 := by
    rw [← Nat.succ_mul]
  have hpos : 0 < 2 ^ 32 := by decide
  omega

private theorem u32_mul_add_spec (a b c : BitVec 32) :
    let lo := a * b
    let hi := rvMulhu a b
    let s := lo + c
    let k : BitVec 32 := if s.ult c then 1#32 else 0#32
    s.toNat + (hi + k).toNat * 2 ^ 32 = a.toNat * b.toNat + c.toNat := by
  dsimp only
  have hprod := u32_mul_mulhu_spec a b
  have ⟨_, hadd⟩ := u32_add_sltu_r (a * b) c
  have hbd := u32_mac2_bound a b c 0#32
  rw [show (0#32 : BitVec 32).toNat = 0 by decide, Nat.add_zero] at hbd
  generalize hlo : a * b = lo at hprod hadd ⊢
  generalize hhi : rvMulhu a b = hi at hprod ⊢
  generalize hs : lo + c = s at hadd ⊢
  generalize hk : (if s.ult c then 1#32 else 0#32) = k at hadd ⊢
  have hsum : s.toNat + (hi.toNat + k.toNat) * 2 ^ 32 = a.toNat * b.toNat + c.toNat := by
    rw [Nat.add_mul, ← Nat.add_assoc, Nat.add_right_comm, hadd, Nat.add_right_comm, hprod]
  have hlt : hi.toNat + k.toNat < 2 ^ 32 :=
    Nat.lt_of_mul_lt_mul_right (by omega : (hi.toNat + k.toNat) * 2 ^ 32 < 2 ^ 32 * 2 ^ 32)
  have hco : (hi + k).toNat = hi.toNat + k.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt hlt]
  rw [hco]
  exact hsum

private theorem u32_mac2_core {a b x y lo hi s1 s2 k1 k2 : BitVec 32}
    (hprod : lo.toNat + hi.toNat * 2 ^ 32 = a.toNat * b.toNat)
    (hs1 : s1.toNat + k1.toNat * 2 ^ 32 = lo.toNat + x.toNat)
    (hs2 : s2.toNat + k2.toNat * 2 ^ 32 = s1.toNat + y.toNat) :
    s2.toNat + (hi + k1 + k2).toNat * 2 ^ 32 = a.toNat * b.toNat + x.toNat + y.toNat := by
  have hbd := u32_mac2_bound a b x y
  have hsum : s2.toNat + (hi.toNat + k1.toNat + k2.toNat) * 2 ^ 32 =
      a.toNat * b.toNat + x.toNat + y.toNat := by
    have hI : (s2.toNat : Int) + (hi.toNat + k1.toNat + k2.toNat) * (2 ^ 32 : Int) =
        a.toNat * b.toNat + x.toNat + y.toNat := by
      have hp : (lo.toNat : Int) + hi.toNat * (2 ^ 32 : Int) = a.toNat * b.toNat := by
        exact_mod_cast hprod
      have h1 : (s1.toNat : Int) + k1.toNat * (2 ^ 32 : Int) = lo.toNat + x.toNat := by
        exact_mod_cast hs1
      have h2 : (s2.toNat : Int) + k2.toNat * (2 ^ 32 : Int) = s1.toNat + y.toNat := by
        exact_mod_cast hs2
      grobner
    exact_mod_cast hI
  have hlt : hi.toNat + k1.toNat + k2.toNat < 2 ^ 32 :=
    Nat.lt_of_mul_lt_mul_right
      (by omega : (hi.toNat + k1.toNat + k2.toNat) * 2 ^ 32 < 2 ^ 32 * 2 ^ 32)
  have hlt1 : hi.toNat + k1.toNat < 2 ^ 32 := by omega
  have hco : (hi + k1 + k2).toNat = hi.toNat + k1.toNat + k2.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt]
  rw [hco]
  exact hsum

private theorem u32_mac2_spec (a b x y : BitVec 32) :
    let lo := a * b
    let hi := rvMulhu a b
    let s1 := lo + x
    let k1 : BitVec 32 := if s1.ult x then 1#32 else 0#32
    let s2 := s1 + y
    let k2 : BitVec 32 := if s2.ult y then 1#32 else 0#32
    s2.toNat + (hi + k1 + k2).toNat * 2 ^ 32 = a.toNat * b.toNat + x.toNat + y.toNat :=
  u32_mac2_core (u32_mul_mulhu_spec a b) (u32_add_sltu_r (a * b) x).2
    (u32_add_sltu_r (a * b + x) y).2

private theorem u32_mac2_comm_spec (a b x y : BitVec 32) :
    let lo := a * b
    let hi := rvMulhu a b
    let s1 := lo + x
    let s2 := y + s1
    let k1 : BitVec 32 := if s1.ult x then 1#32 else 0#32
    let k2 : BitVec 32 := if s2.ult s1 then 1#32 else 0#32
    s2.toNat + (hi + k1 + k2).toNat * 2 ^ 32 = a.toNat * b.toNat + x.toNat + y.toNat := by
  have hs2 := (u32_add_sltu_r y (a * b + x)).2
  rw [Nat.add_comm y.toNat] at hs2
  exact u32_mac2_core (u32_mul_mulhu_spec a b) (u32_add_sltu_r (a * b) x).2 hs2

private theorem evalWords32_4 (w0 w1 w2 w3 : BitVec 32) :
    evalWords32 [w0, w1, w2, w3] =
      w0.toNat + w1.toNat * 2 ^ 32 + w2.toNat * 2 ^ 64 + w3.toNat * 2 ^ 96 := by
  simp only [evalWords32_cons, evalWords32_nil, Nat.mul_zero, Nat.add_zero, Nat.mul_add,
    ← Nat.mul_assoc]
  rw [show 2 ^ 32 * 2 ^ 32 = 2 ^ 64 by decide, show 2 ^ 64 * 2 ^ 32 = 2 ^ 96 by decide,
    Nat.mul_comm (2 ^ 32) w1.toNat, Nat.mul_comm (2 ^ 64) w2.toNat,
    Nat.mul_comm (2 ^ 96) w3.toNat]
  omega

private theorem int_pow32_mul (k : Nat) :
    ((2 ^ 32 : Int) ^ k) = ((2 ^ (32 * k) : Nat) : Int) := by
  change ((2 ^ 32 : Nat) : Int) ^ k = ((2 ^ (32 * k) : Nat) : Int)
  rw [← Int.natCast_pow, ← Nat.pow_mul]

private theorem lmul_col4_algebra (B a0 a1 a2 a3 b t w0 w1 w2 w3 o c0 w1' c1 w2' c2 w3' w4' : Int)
    (h0 : o + c0 * B = a0 * b + t + w0)
    (h1 : w1' + c1 * B = a1 * b + c0 + w1)
    (h2 : w2' + c2 * B = a2 * b + c1 + w2)
    (h3 : w3' + w4' * B = a3 * b + c2 + w3) :
    o + (w1' + w2' * B + w3' * B ^ 2 + w4' * B ^ 3) * B =
      t + (w0 + w1 * B + w2 * B ^ 2 + w3 * B ^ 3) +
      (a0 + a1 * B + a2 * B ^ 2 + a3 * B ^ 3) * b := by
  grobner

private theorem lmul_step_tel (B A4 b t o Wprev Wcur Sprev Scur Tprev Tcur Bprev Bcur pk : Nat)
    (hstep : o + Wcur * B = t + Wprev + A4 * b)
    (hinv : Sprev + Wprev * pk = Tprev + A4 * Bprev)
    (hS : Scur = Sprev + o * pk) (hT : Tcur = Tprev + t * pk) (hB : Bcur = Bprev + b * pk) :
    Scur + Wcur * (pk * B) = Tcur + A4 * Bcur := by
  have hI : (Scur : Int) + Wcur * (pk * B) = Tcur + A4 * Bcur := by
    have h1 : (o : Int) + Wcur * B = t + Wprev + A4 * b := by exact_mod_cast hstep
    have h2 : (Sprev : Int) + Wprev * pk = Tprev + A4 * Bprev := by exact_mod_cast hinv
    have h3 : (Scur : Int) = Sprev + o * pk := by exact_mod_cast hS
    have h4 : (Tcur : Int) = Tprev + t * pk := by exact_mod_cast hT
    have h5 : (Bcur : Int) = Bprev + b * pk := by exact_mod_cast hB
    grobner
  exact_mod_cast hI

private theorem lmul_pass_algebra (B A4 b0 b1 b2 b3 b4 b5 b6 b7 t0 t1 t2 t3 t4 t5 t6 t7
    o0 o1 o2 o3 o4 o5 o6 o7 W0 W1 W2 W3 W4 W5 W6 W7 : Nat)
    (h0 : o0 + W0 * B = t0 + A4 * b0) (h1 : o1 + W1 * B = t1 + W0 + A4 * b1)
    (h2 : o2 + W2 * B = t2 + W1 + A4 * b2) (h3 : o3 + W3 * B = t3 + W2 + A4 * b3)
    (h4 : o4 + W4 * B = t4 + W3 + A4 * b4) (h5 : o5 + W5 * B = t5 + W4 + A4 * b5)
    (h6 : o6 + W6 * B = t6 + W5 + A4 * b6) (h7 : o7 + W7 * B = t7 + W6 + A4 * b7) :
    (o0 + o1 * B + o2 * B ^ 2 + o3 * B ^ 3 + o4 * B ^ 4 + o5 * B ^ 5 + o6 * B ^ 6 + o7 * B ^ 7) +
      W7 * B ^ 8 =
    (t0 + t1 * B + t2 * B ^ 2 + t3 * B ^ 3 + t4 * B ^ 4 + t5 * B ^ 5 + t6 * B ^ 6 + t7 * B ^ 7) +
      A4 * (b0 + b1 * B + b2 * B ^ 2 + b3 * B ^ 3 +
            b4 * B ^ 4 + b5 * B ^ 5 + b6 * B ^ 6 + b7 * B ^ 7) := by
  have p0 : o0 + W0 * B ^ 1 = t0 + A4 * b0 := by simpa [Nat.pow_one] using h0
  have p1 := lmul_step_tel B A4 b1 t1 o1 W0 W1 _ _ _ _ _ _ (B ^ 1) h1 p0 rfl rfl rfl
  have p2 := lmul_step_tel B A4 b2 t2 o2 W1 W2 _ _ _ _ _ _ (B ^ 2) h2
    (by simpa [Nat.pow_succ] using p1) rfl rfl rfl
  have p3 := lmul_step_tel B A4 b3 t3 o3 W2 W3 _ _ _ _ _ _ (B ^ 3) h3
    (by simpa [Nat.pow_succ] using p2) rfl rfl rfl
  have p4 := lmul_step_tel B A4 b4 t4 o4 W3 W4 _ _ _ _ _ _ (B ^ 4) h4
    (by simpa [Nat.pow_succ] using p3) rfl rfl rfl
  have p5 := lmul_step_tel B A4 b5 t5 o5 W4 W5 _ _ _ _ _ _ (B ^ 5) h5
    (by simpa [Nat.pow_succ] using p4) rfl rfl rfl
  have p6 := lmul_step_tel B A4 b6 t6 o6 W5 W6 _ _ _ _ _ _ (B ^ 6) h6
    (by simpa [Nat.pow_succ] using p5) rfl rfl rfl
  have p7 := lmul_step_tel B A4 b7 t7 o7 W6 W7 _ _ _ _ _ _ (B ^ 7) h7
    (by simpa [Nat.pow_succ] using p6) rfl rfl rfl
  simpa [Nat.pow_succ, Nat.pow_one] using p7

private theorem framePreserved_idx {base : BitVec 32} {n k : Nat} {F : Mem 32 → Prop}
    {dm : Mem 32} {v : Int} (hF : FramePreserved base n F) (hfit : base.toNat + 4 * n ≤ 2 ^ 32)
    (hk : k < n) (hFd : F dm) :
    F (Mem.storeInt dm (base + BitVec.ofNat 32 (4 * k)) 4 v) := by
  have ha : (base + BitVec.ofNat 32 (4 * k)).toNat = base.toNat + 4 * k := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  exact hF dm _ v hFd (by rw [ha]; omega) (by rw [ha]; omega)

private theorem framePreserved_sub {base : BitVec 32} {n off len : Nat} {F : Mem 32 → Prop}
    (hF : FramePreserved base n F) (hbo : off + len ≤ n) (hfit : base.toNat + 4 * n ≤ 2 ^ 32) :
    FramePreserved (base + BitVec.ofNat 32 (4 * off)) len F := by
  intro dm a v hFd hlo hhi
  have hoff : (base + BitVec.ofNat 32 (4 * off)).toNat = base.toNat + 4 * off := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  exact hF dm a v hFd (by omega) (by omega)

private theorem bv32_off_eq (k : Nat) (_hk : k < 32) :
    (Int64.ofNat (4 * k)).toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * k) := by
  apply BitVec.eq_of_toNat_eq
  change ((BitVec.ofNat 64 (4 * k)).setWidth 32).toNat = (BitVec.ofNat 32 (4 * k)).toNat
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- Abstracting `LW` so chained loads never nest `{ d with regs := _ }` structures. -/
private theorem step_lw_buf {d : MachineData 32} {pc sz : Nat} {rd rs1 : Reg} {off : Int64}
    {v : BitVec 32} {post : MachineState 32 → Prop}
    (hchk : checkOp pc sz (.LW rd ⟨rs1, .int64 off⟩) = true)
    (hhas : MemHasU32 d.dmem (d.regs.get rs1 + off.toBitVec.setWidth 32) v)
    (hal : isAligned .W32 (d.regs.get rs1 + off.toBitVec.setWidth 32) = true)
    (hcont : ∀ d' : MachineData 32, d'.dmem = d.dmem → d'.regs = d.regs.set rd v →
      Eventually verifyStep post ⟨d', Int64.ofNat (pc + sz)⟩) :
    Eventually verifyStep post ⟨d, Int64.ofNat pc⟩ :=
  verifyStep_lw hchk hhas hal (hcont { d with regs := d.regs.set rd v } rfl rfl)

/-- Abstracting `SW` into a `WordsAt` buffer so chained stores never nest `{ d with dmem := _ }`. -/
private theorem step_sw_buf {d : MachineData 32} {pc sz i n : Nat} {rs2 rs1 : Reg} {off : Int64}
    {base v : BitVec 32} {ws : List (BitVec 32)} {R F : Mem 32 → Prop}
    {post : MachineState 32 → Prop}
    (hchk : checkOp pc sz (.SW rs2 ⟨rs1, .int64 off⟩) = true)
    (hlen : ws.length = n) (hfit : base.toNat + 4 * n ≤ 2 ^ 32) (hi : i < n)
    (haddr : d.regs.get rs1 + off.toBitVec.setWidth 32 = base + BitVec.ofNat 32 (4 * i))
    (hv : d.regs.get rs2 = v)
    (hal : isAligned .W32 (base + BitVec.ofNat 32 (4 * i)) = true)
    (hmem : d.dmem =⋆ WordsAt base ws ⋆ R)
    (hF : FramePreserved base n F) (hFd : F d.dmem)
    (hcont : ∀ d' : MachineData 32, d'.regs = d.regs →
      (d'.dmem =⋆ WordsAt base (ws.set i v) ⋆ R) → F d'.dmem →
      Eventually verifyStep post ⟨d', Int64.ofNat (pc + sz)⟩) :
    Eventually verifyStep post ⟨d, Int64.ofNat pc⟩ := by
  refine verifyStep_sw_wordsAt hchk hmem (by rw [hlen]; omega) (by omega) haddr hal ?_
  intro dm' hdm' hmem'
  rw [hv] at hdm' hmem'
  exact hcont { d with dmem := dm' } rfl hmem' (hdm' ▸ framePreserved_idx hF hfit hi hFd)

/-! ## 2. `.Llmul_j0_tail` (`0x0c0..0x0f6`) & Generic `L_P2_STEP` Helper -/

private theorem step_lmul_j0_tail {d : MachineData 32}
    {a1 a2 a3 b0 c0 : BitVec 32} {post : MachineState 32 → Prop}
    (ha1 : d.regs.get .x9 = a1) (ha2 : d.regs.get .x3 = a2) (ha3 : d.regs.get .x4 = a3)
    (hb0 : d.regs.get .x27 = b0) (hc0 : d.regs.get .x1 = c0)
    (hret : d.regs.get .x13 = 0x140#32)
    (hcont : ∀ (d' : MachineData 32) (w0 w1 w2 w3 : BitVec 32),
      d'.dmem = d.dmem →
      evalWords32 [w0, w1, w2, w3] =
        c0.toNat + (a1.toNat + a2.toNat * 2 ^ 32 + a3.toNat * 2 ^ 64) * b0.toNat →
      d'.regs.get .x6 = w0 → d'.regs.get .x7 = w1 →
      d'.regs.get .x26 = w2 → d'.regs.get .x5 = w3 →
      d'.regs.get .x10 = 2#32 →
      (∀ r : Reg, r ≠ .x1 → r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x10 →
        r ≠ .x14 → r ≠ .x15 → r ≠ .x26 → d'.regs.get r = d.regs.get r) →
      Eventually verifyStep post ⟨d', Int64.ofNat 0x140⟩) :
    Eventually verifyStep post ⟨d, Int64.ofNat 0x0c0⟩ := by
  refine verifyStep_aluRun (pc := 0x0c0) (n := 4) (pcEnd := 0x0d0)
    (ops := [(0x0c0, .MUL .x6 .x9 .x27), (0x0c4, .MULHU .x14 .x9 .x27),
      (0x0c8, .ADD .x6 .x6 .x1), (0x0cc, .SLTU .x15 .x6 .x1)]) (by decide) ?_
  have h1 := u32_mul_add_spec a1 b0 c0
  dsimp only at h1
  generalize hw0 : a1 * b0 + c0 = w0 at h1
  generalize hk1 : (if w0.ult c0 then 1#32 else 0#32) = k1 at h1
  generalize hhi1 : rvMulhu a1 b0 = hi1 at h1
  refine verifyStep_aluRun (pc := 0x0d0) (n := 5) (pcEnd := 0x0e0)
    (ops := [(0x0d0, .MUL .x7 .x3 .x27), (0x0d4, .MULHU .x1 .x3 .x27),
      (0x0d8, .ADD .x14 .x14 .x15), (0x0da, .ADD .x7 .x7 .x14),
      (0x0dc, .SLTU .x15 .x7 .x14)]) (by decide) ?_
  have h2 := u32_mul_add_spec a2 b0 (hi1 + k1)
  dsimp only at h2
  generalize hw1 : a2 * b0 + (hi1 + k1) = w1 at h2
  generalize hk2 : (if w1.ult (hi1 + k1) then 1#32 else 0#32) = k2 at h2
  generalize hhi2 : rvMulhu a2 b0 = hi2 at h2
  refine verifyStep_aluRun (pc := 0x0e0) (n := 7) (pcEnd := 0x0f6)
    (ops := [(0x0e0, .MUL .x26 .x4 .x27), (0x0e4, .MULHU .x5 .x4 .x27),
      (0x0e8, .ADD .x1 .x1 .x15), (0x0ea, .ADD .x26 .x26 .x1),
      (0x0ec, .SLTU .x15 .x26 .x1), (0x0f0, .ADD .x5 .x5 .x15),
      (0x0f4, .ADDI .x10 .x0 (.int64 2))]) (by decide) ?_
  have h3 := u32_mul_add_spec a3 b0 (hi2 + k2)
  dsimp only at h3
  generalize hw2 : a3 * b0 + (hi2 + k2) = w2 at h3
  generalize hw3 : rvMulhu a3 b0 + (if w2.ult (hi2 + k2) then 1#32 else 0#32) = w3 at h3
  refine verifyStep_jalr0 (pc := 0x0f6) (sz := 2) (rd := .x0) (rs1 := .x13) (retPc := 0x140)
    (by decide) (by vreg_norm; exact hret) (by decide) (by decide) ?_
  have hEq : evalWords32 [w0, w1, w2, w3] =
      c0.toNat + (a1.toNat + a2.toNat * 2 ^ 32 + a3.toNat * 2 ^ 64) * b0.toNat := by
    rw [evalWords32_4]
    have hI : (w0.toNat : Int) + w1.toNat * (2 ^ 32 : Int) + w2.toNat * (2 ^ 32 : Int) ^ 2 +
        w3.toNat * (2 ^ 32 : Int) ^ 3 =
        c0.toNat + (a1.toNat + a2.toNat * (2 ^ 32 : Int) + a3.toNat * (2 ^ 32 : Int) ^ 2) *
        b0.toNat := by
      have hc1 : (w0.toNat : Int) + (hi1 + k1).toNat * (2 ^ 32 : Int) =
          a1.toNat * b0.toNat + c0.toNat := by exact_mod_cast h1
      have hc2 : (w1.toNat : Int) + (hi2 + k2).toNat * (2 ^ 32 : Int) =
          a2.toNat * b0.toNat + (hi1 + k1).toNat := by exact_mod_cast h2
      have hc3 : (w2.toNat : Int) + w3.toNat * (2 ^ 32 : Int) =
          a3.toNat * b0.toNat + (hi2 + k2).toNat := by exact_mod_cast h3
      grobner
    simp only [int_pow32_mul, show 32 * 2 = 64 by decide, show 32 * 3 = 96 by decide] at hI
    exact_mod_cast hI
  refine hcont _ w0 w1 w2 w3 rfl hEq
    (by vreg_norm; rw [ha1, hb0, hc0, hw0])
    (by vreg_norm; rw [ha1, ha2, hb0, hc0, hw0, hk1, hhi1, hw1])
    (by vreg_norm; rw [ha1, ha2, ha3, hb0, hc0, hw0, hk1, hhi1, hw1, hk2, hhi2, hw2])
    (by vreg_norm; rw [ha1, ha2, ha3, hb0, hc0, hw0, hk1, hhi1, hw1, hk2, hhi2, hw2, hw3])
    (by vreg_norm; exact show (2 : Int64).toBitVec.setWidth 32 = 2#32 by decide) ?_
  intro r h1 h5 h6 h7 h10 h14 h15 h26
  by_cases hr0 : r = .x0
  · subst hr0; vreg_norm
  · simp only [applyAluRun, execAluOp, stepAluOp, Option.getD_some,
      RegFile.get_set_of_ne _ (Ne.symm hr0), RegFile.get_set_of_ne _ h1.symm,
      RegFile.get_set_of_ne _ h5.symm, RegFile.get_set_of_ne _ h6.symm,
      RegFile.get_set_of_ne _ h7.symm, RegFile.get_set_of_ne _ h10.symm,
      RegFile.get_set_of_ne _ h14.symm, RegFile.get_set_of_ne _ h15.symm,
      RegFile.get_set_of_ne _ h26.symm]

/-- Generic 8-op inner MAC column in `L_P2_STEP` (used for Columns 1, 2, 3 of every block). -/
private theorem step_p2_col {d : MachineData 32} {pc pcEnd : Nat}
    {rA rW rCin rCout : Reg} {vA vB vW vCin : BitVec 32}
    {post : MachineState 32 → Prop}
    (hrun : extractAluRun pc 8 = some (pcEnd, [(pc, .MUL .x13 rA .x27),
      (pc + 4, .MULHU rCout rA .x27), (pc + 8, .ADD .x13 .x13 rCin),
      (pc + 10, .ADD rW rW .x13), (pc + 12, .SLTU .x15 .x13 rCin),
      (pc + 16, .SLTU .x13 rW .x13), (pc + 20, .ADD rCout rCout .x15),
      (pc + 22, .ADD rCout rCout .x13)]))
    (hr1 : rA ≠ .x13 ∧ rA ≠ rCout ∧ rA ≠ .x15)
    (hr2 : rW ≠ .x13 ∧ rW ≠ rCout ∧ rW ≠ .x15 ∧ rW ≠ .x27 ∧ rW ≠ .x0)
    (hr3 : rCin ≠ .x13 ∧ rCin ≠ rCout ∧ rCin ≠ .x15 ∧ rCin ≠ rW)
    (hr4 : rCout ≠ .x13 ∧ rCout ≠ .x15 ∧ rCout ≠ .x27 ∧ rCout ≠ .x0)
    (hA : d.regs.get rA = vA) (hB : d.regs.get .x27 = vB)
    (hW : d.regs.get rW = vW) (hCin : d.regs.get rCin = vCin)
    (hcont : ∀ (d' : MachineData 32) (w' cout : BitVec 32),
      d'.dmem = d.dmem →
      w'.toNat + cout.toNat * 2 ^ 32 = vA.toNat * vB.toNat + vCin.toNat + vW.toNat →
      d'.regs.get rW = w' → d'.regs.get rCout = cout →
      (∀ r : Reg, r ≠ .x13 → r ≠ .x15 → r ≠ rW → r ≠ rCout →
        d'.regs.get r = d.regs.get r) →
      Eventually verifyStep post ⟨d', Int64.ofNat pcEnd⟩) :
    Eventually verifyStep post ⟨d, Int64.ofNat pc⟩ := by
  refine verifyStep_aluRun hrun ?_
  have hmac := u32_mac2_comm_spec vA vB vCin vW
  dsimp only at hmac
  have hrf : ∀ (rf : RegFile 32), rf = applyAluRun d.regs [(pc, .MUL .x13 rA .x27),
      (pc + 4, .MULHU rCout rA .x27), (pc + 8, .ADD .x13 .x13 rCin),
      (pc + 10, .ADD rW rW .x13), (pc + 12, .SLTU .x15 .x13 rCin),
      (pc + 16, .SLTU .x13 rW .x13), (pc + 20, .ADD rCout rCout .x15),
      (pc + 22, .ADD rCout rCout .x13)] →
      rf.get rW = vW + (vA * vB + vCin) ∧
      rf.get rCout = rvMulhu vA vB + (if (vA * vB + vCin).ult vCin then 1#32 else 0#32) +
        (if (vW + (vA * vB + vCin)).ult (vA * vB + vCin) then 1#32 else 0#32) ∧
      (∀ r : Reg, r ≠ .x13 → r ≠ .x15 → r ≠ rW → r ≠ rCout → rf.get r = d.regs.get r) := by
    intro rf heq
    subst heq
    refine ⟨?_, ?_, ?_⟩
    · simp only [applyAluRun, execAluOp, stepAluOp, Option.getD_some,
        RegFile.get_set_same, RegFile.get_set_of_ne,
        hr1.1.symm, hr2.1.symm, hr2.2.1.symm, hr2.2.2.1.symm, hr2.2.2.2.2,
        hr3.1.symm, hr3.2.1.symm, hr4.1,
        ne_eq, reduceCtorEq, not_false_eq_true, hA, hB, hW, hCin]
    · simp only [applyAluRun, execAluOp, stepAluOp, Option.getD_some,
        RegFile.get_set_same, RegFile.get_set_of_ne,
        hr1.1.symm, hr2.1, hr2.1.symm, hr2.2.1, hr2.2.1.symm, hr2.2.2.1.symm, hr2.2.2.2.2,
        hr3.1.symm, hr3.2.1.symm, hr3.2.2.2.symm, hr4.1, hr4.1.symm, hr4.2.1.symm,
        hr4.2.2.2, ne_eq, reduceCtorEq, not_false_eq_true, hA, hB, hW, hCin]
    · intro r h13 h15 hWne hCne
      simp only [applyAluRun, execAluOp, stepAluOp, Option.getD_some,
        RegFile.get_set_of_ne, h13.symm, h15.symm, hWne.symm, hCne.symm, ne_eq, not_false_eq_true]
  obtain ⟨hw', hco', hpres⟩ := hrf _ rfl
  exact hcont { d with regs := _ } _ _ rfl hmac hw' hco' hpres

private def P2RegsOk (r0 r1 r2 r3 : Reg) : Prop :=
  (r0 ≠ .x0 ∧ r0 ≠ .x1 ∧ r0 ≠ .x3 ∧ r0 ≠ .x4 ∧ r0 ≠ .x8 ∧ r0 ≠ .x9 ∧
   r0 ≠ .x13 ∧ r0 ≠ .x14 ∧ r0 ≠ .x15 ∧ r0 ≠ .x27) ∧
  (r1 ≠ .x0 ∧ r1 ≠ .x1 ∧ r1 ≠ .x3 ∧ r1 ≠ .x4 ∧ r1 ≠ .x8 ∧ r1 ≠ .x9 ∧
   r1 ≠ .x13 ∧ r1 ≠ .x14 ∧ r1 ≠ .x15 ∧ r1 ≠ .x27) ∧
  (r2 ≠ .x0 ∧ r2 ≠ .x1 ∧ r2 ≠ .x3 ∧ r2 ≠ .x4 ∧ r2 ≠ .x8 ∧ r2 ≠ .x9 ∧
   r2 ≠ .x13 ∧ r2 ≠ .x14 ∧ r2 ≠ .x15 ∧ r2 ≠ .x27) ∧
  (r3 ≠ .x0 ∧ r3 ≠ .x1 ∧ r3 ≠ .x3 ∧ r3 ≠ .x4 ∧ r3 ≠ .x8 ∧ r3 ≠ .x9 ∧
   r3 ≠ .x13 ∧ r3 ≠ .x14 ∧ r3 ≠ .x15 ∧ r3 ≠ .x27) ∧
  (r0 ≠ r1 ∧ r0 ≠ r2 ∧ r0 ≠ r3 ∧ r1 ≠ r2 ∧ r1 ≠ r3 ∧ r2 ≠ r3)

/-- One full 4-limb `L_P2_STEP` block (`0x140`, `0x1ac`, `0x218`, or `0x28c`). -/
private theorem step_p2_block {d : MachineData 32} {pc0 off tIdx : Nat}
    {r0 r1 r2 r3 : Reg} {tPtr baseT baseB a0 a1 a2 a3 bv w0 w1 w2 w3 : BitVec 32}
    {tWs : List (BitVec 32)} {Rest : Mem 32 → Prop} {Fp : Mem 32 → Prop}
    {post : MachineState 32 → Prop}
    (hLwB : checkOp pc0 4 (.LW .x27 ⟨.x12, .int64 (Int64.ofNat off)⟩) = true)
    (hRun0a : extractAluRun (pc0 + 4) 2 = some (pc0 + 12,
      [(pc0 + 4, .MUL .x13 .x8 .x27), (pc0 + 8, .MULHU .x1 .x8 .x27)]))
    (hLwT : checkOp (pc0 + 12) 4 (.LW .x14 ⟨.x11, .int64 (Int64.ofNat off)⟩) = true)
    (hRun0b : extractAluRun (pc0 + 16) 3 = some (pc0 + 26, [(pc0 + 16, .ADD .x13 .x13 .x14),
      (pc0 + 20, .SLTU .x15 .x13 .x14), (pc0 + 24, .ADD .x13 .x13 r0)]))
    (hSw : checkOp (pc0 + 26) 2 (.SW .x13 ⟨.x11, .int64 (Int64.ofNat off)⟩) = true)
    (hRun0c : extractAluRun (pc0 + 28) 3 = some (pc0 + 36, [(pc0 + 28, .SLTU .x14 .x13 r0),
      (pc0 + 32, .ADD .x1 .x1 .x15), (pc0 + 34, .ADD .x1 .x1 .x14)]))
    (hRun1 : extractAluRun (pc0 + 36) 8 = some (pc0 + 60, [(pc0 + 36, .MUL .x13 .x9 .x27),
      (pc0 + 40, .MULHU .x14 .x9 .x27), (pc0 + 44, .ADD .x13 .x13 .x1),
      (pc0 + 46, .ADD r1 r1 .x13), (pc0 + 48, .SLTU .x15 .x13 .x1),
      (pc0 + 52, .SLTU .x13 r1 .x13), (pc0 + 56, .ADD .x14 .x14 .x15),
      (pc0 + 58, .ADD .x14 .x14 .x13)]))
    (hRun2 : extractAluRun (pc0 + 60) 8 = some (pc0 + 84, [(pc0 + 60, .MUL .x13 .x3 .x27),
      (pc0 + 64, .MULHU .x1 .x3 .x27), (pc0 + 68, .ADD .x13 .x13 .x14),
      (pc0 + 70, .ADD r2 r2 .x13), (pc0 + 72, .SLTU .x15 .x13 .x14),
      (pc0 + 76, .SLTU .x13 r2 .x13), (pc0 + 80, .ADD .x1 .x1 .x15),
      (pc0 + 82, .ADD .x1 .x1 .x13)]))
    (hRun3 : extractAluRun (pc0 + 84) 8 = some (pc0 + 108, [(pc0 + 84, .MUL .x13 .x4 .x27),
      (pc0 + 88, .MULHU r0 .x4 .x27), (pc0 + 92, .ADD .x13 .x13 .x1),
      (pc0 + 94, .ADD r3 r3 .x13), (pc0 + 96, .SLTU .x15 .x13 .x1),
      (pc0 + 100, .SLTU .x13 r3 .x13), (pc0 + 104, .ADD r0 r0 .x15),
      (pc0 + 106, .ADD r0 r0 .x13)]))
    (hR : P2RegsOk r0 r1 r2 r3)
    (htLen : tWs.length = 8) (htIdx : tIdx < 8)
    (htAl : tPtr.toNat % 4 = 0) (htFit : tPtr.toNat + 32 ≤ 2 ^ 32)
    (hOffT : baseT + (Int64.ofNat off).toBitVec.setWidth 32 = tPtr + BitVec.ofNat 32 (4 * tIdx))
    (hx11 : d.regs.get .x11 = baseT) (hx12 : d.regs.get .x12 = baseB)
    (ha0 : d.regs.get .x8 = a0) (ha1 : d.regs.get .x9 = a1)
    (ha2 : d.regs.get .x3 = a2) (ha3 : d.regs.get .x4 = a3)
    (hw0 : d.regs.get r0 = w0) (hw1 : d.regs.get r1 = w1)
    (hw2 : d.regs.get r2 = w2) (hw3 : d.regs.get r3 = w3)
    (hhasB : MemHasU32 d.dmem (baseB + (Int64.ofNat off).toBitVec.setWidth 32) bv)
    (halB : isAligned .W32 (baseB + (Int64.ofNat off).toBitVec.setWidth 32) = true)
    (hmem : d.dmem =⋆ WordsAt tPtr tWs ⋆ Rest)
    (hFp : FramePreserved tPtr 8 Fp) (hFpd : Fp d.dmem)
    (hcont : ∀ (d' : MachineData 32) (out w1' w2' w3' w4' : BitVec 32),
      out.toNat + evalWords32 [w1', w2', w3', w4'] * 2 ^ 32 =
        (tWs[tIdx]'(by omega)).toNat + evalWords32 [w0, w1, w2, w3] +
        evalWords32 [a0, a1, a2, a3] * bv.toNat →
      d'.regs.get r1 = w1' → d'.regs.get r2 = w2' →
      d'.regs.get r3 = w3' → d'.regs.get r0 = w4' →
      (∀ r : Reg, r ≠ .x1 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → r ≠ .x27 →
        r ≠ r0 → r ≠ r1 → r ≠ r2 → r ≠ r3 → d'.regs.get r = d.regs.get r) →
      (d'.dmem =⋆ WordsAt tPtr (tWs.set tIdx out) ⋆ Rest) → Fp d'.dmem →
      Eventually verifyStep post ⟨d', Int64.ofNat (pc0 + 108)⟩) :
    Eventually verifyStep post ⟨d, Int64.ofNat pc0⟩ := by
  obtain ⟨⟨hr0_0, hr0_1, hr0_3, hr0_4, hr0_8, hr0_9, hr0_13, hr0_14, hr0_15, hr0_27⟩,
          ⟨hr1_0, hr1_1, hr1_3, hr1_4, hr1_8, hr1_9, hr1_13, hr1_14, hr1_15, hr1_27⟩,
          ⟨hr2_0, hr2_1, hr2_3, hr2_4, hr2_8, hr2_9, hr2_13, hr2_14, hr2_15, hr2_27⟩,
          ⟨hr3_0, hr3_1, hr3_3, hr3_4, hr3_8, hr3_9, hr3_13, hr3_14, hr3_15, hr3_27⟩,
          ⟨h01, h02, h03, h12, h13, h23⟩⟩ := hR
  have hhasT : MemHasU32 d.dmem (tPtr + BitVec.ofNat 32 (4 * tIdx)) (tWs[tIdx]'(by omega)) :=
    memHasWords_idx (memHasWords_of_sep hmem (by rw [htLen]; decide))
      (by rw [htLen]; decide) (by omega)
  have halT : isAligned .W32 (tPtr + BitVec.ofNat 32 (4 * tIdx)) = true :=
    aligned_base_idx htAl (by omega)
  refine step_lw_buf hLwB (by rw [hx12]; exact hhasB) (by rw [hx12]; exact halB) ?_
  intro da hdam hdar
  refine verifyStep_aluRun hRun0a ?_
  refine step_lw_buf hLwT
    (by dsimp only; rw [hdam, hdar]; vreg_norm; rw [hx11, hOffT]; exact hhasT)
    (by dsimp only; rw [hdar]; vreg_norm; rw [hx11, hOffT]; exact halT) ?_
  intro db hdbm hdbr
  rw [show pc0 + 12 + 4 = pc0 + 16 by omega]
  refine verifyStep_aluRun hRun0b ?_
  let out := a0 * bv + (tWs[tIdx]'(by omega)) + w0
  refine step_sw_buf (v := out) hSw htLen htFit htIdx
    (by dsimp only; rw [hdbr, hdar]; vreg_norm; rw [hx11, hOffT])
    (by dsimp only; rw [hdbr, hdar]; vreg_norm
        simp only [RegFile.get_set_of_ne _ hr0_15.symm, RegFile.get_set_of_ne _ hr0_13.symm,
          RegFile.get_set_of_ne _ hr0_14.symm, RegFile.get_set_of_ne _ hr0_1.symm,
          RegFile.get_set_of_ne _ hr0_27.symm, ha0, hw0]; rfl)
    halT (by rw [hdbm, hdam]; exact hmem) hFp (by rw [hdbm, hdam]; exact hFpd) ?_
  intro d0 hd0r hmem1 hFp1
  rw [show pc0 + 26 + 2 = pc0 + 28 by omega]
  refine verifyStep_aluRun hRun0c ?_
  have hc0Spec := u32_mac2_spec a0 bv (tWs[tIdx]'(by omega)) w0
  dsimp only at hc0Spec
  let c0 := rvMulhu a0 bv +
    (if (a0 * bv + (tWs[tIdx]'(by omega))).ult (tWs[tIdx]'(by omega)) then 1#32 else 0#32) +
    (if (a0 * bv + (tWs[tIdx]'(by omega)) + w0).ult w0 then 1#32 else 0#32)
  have hget0 : ∀ (r : Reg), r ≠ .x1 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → r ≠ .x27 →
      (applyAluRun d0.regs [(pc0 + 28, .SLTU .x14 .x13 r0),
        (pc0 + 32, .ADD .x1 .x1 .x15), (pc0 + 34, .ADD .x1 .x1 .x14)]).get r =
      d.regs.get r := by
    intro r h1 h13 h14 h15 h27
    rw [hd0r]; dsimp only; rw [hdbr, hdar]
    simp only [applyAluRun, execAluOp, stepAluOp, Option.getD_some,
      RegFile.get_set_of_ne _ h1.symm, RegFile.get_set_of_ne _ h13.symm,
      RegFile.get_set_of_ne _ h14.symm, RegFile.get_set_of_ne _ h15.symm,
      RegFile.get_set_of_ne _ h27.symm]
  have hget_c0 : (applyAluRun d0.regs [(pc0 + 28, .SLTU .x14 .x13 r0),
      (pc0 + 32, .ADD .x1 .x1 .x15), (pc0 + 34, .ADD .x1 .x1 .x14)]).get .x1 = c0 := by
    rw [hd0r]; dsimp only; rw [hdbr, hdar]
    vreg_norm
    simp only [RegFile.get_set_of_ne _ hr0_15.symm, RegFile.get_set_of_ne _ hr0_13.symm,
      RegFile.get_set_of_ne _ hr0_14.symm, RegFile.get_set_of_ne _ hr0_1.symm,
      RegFile.get_set_of_ne _ hr0_27.symm, ha0, hw0]
    rfl
  have hget_b : (applyAluRun d0.regs [(pc0 + 28, .SLTU .x14 .x13 r0),
      (pc0 + 32, .ADD .x1 .x1 .x15), (pc0 + 34, .ADD .x1 .x1 .x14)]).get .x27 = bv := by
    rw [hd0r]; dsimp only; rw [hdbr, hdar]
    vreg_norm
  refine step_p2_col (rA := .x9) (rW := r1) (rCin := .x1) (rCout := .x14)
    (vA := a1) (vB := bv) (vW := w1) (vCin := c0) hRun1
    (by decide) ⟨hr1_13, hr1_14, hr1_15, hr1_27, hr1_0⟩
    ⟨by decide, by decide, by decide, Ne.symm hr1_1⟩ (by decide)
    (by rw [hget0 .x9 (by decide) (by decide) (by decide) (by decide) (by decide), ha1])
    hget_b
    (by rw [hget0 r1 hr1_1 hr1_13 hr1_14 hr1_15 hr1_27, hw1]) hget_c0 ?_
  intro d1 w1' c1 hd1m hcol1 hw1' hc1 hp1
  refine step_p2_col (rA := .x3) (rW := r2) (rCin := .x14) (rCout := .x1)
    (vA := a2) (vB := bv) (vW := w2) (vCin := c1) hRun2
    (by decide) ⟨hr2_13, hr2_1, hr2_15, hr2_27, hr2_0⟩
    ⟨by decide, by decide, by decide, Ne.symm hr2_14⟩ (by decide)
    (by rw [hp1 .x3 (by decide) (by decide) (Ne.symm hr1_3) (by decide),
            hget0 .x3 (by decide) (by decide) (by decide) (by decide) (by decide), ha2])
    (by rw [hp1 .x27 (by decide) (by decide) (Ne.symm hr1_27) (by decide), hget_b])
    (by rw [hp1 r2 hr2_13 hr2_15 (Ne.symm h12) hr2_14,
            hget0 r2 hr2_1 hr2_13 hr2_14 hr2_15 hr2_27, hw2]) hc1 ?_
  intro d2 w2' c2 hd2m hcol2 hw2' hc2 hp2
  refine step_p2_col (rA := .x4) (rW := r3) (rCin := .x1) (rCout := r0)
    (vA := a3) (vB := bv) (vW := w3) (vCin := c2) hRun3
    ⟨by decide, Ne.symm hr0_4, by decide⟩ ⟨hr3_13, Ne.symm h03, hr3_15, hr3_27, hr3_0⟩
    ⟨by decide, Ne.symm hr0_1, by decide, Ne.symm hr3_1⟩ ⟨hr0_13, hr0_15, hr0_27, hr0_0⟩
    (by rw [hp2 .x4 (by decide) (by decide) (Ne.symm hr2_4) (by decide),
            hp1 .x4 (by decide) (by decide) (Ne.symm hr1_4) (by decide),
            hget0 .x4 (by decide) (by decide) (by decide) (by decide) (by decide), ha3])
    (by rw [hp2 .x27 (by decide) (by decide) (Ne.symm hr2_27) (by decide),
            hp1 .x27 (by decide) (by decide) (Ne.symm hr1_27) (by decide), hget_b])
    (by rw [hp2 r3 hr3_13 hr3_15 (Ne.symm h23) hr3_1,
            hp1 r3 hr3_13 hr3_15 (Ne.symm h13) hr3_14,
            hget0 r3 hr3_1 hr3_13 hr3_14 hr3_15 hr3_27, hw3]) hc2 ?_
  intro d3 w3' w4' hd3m hcol3 hw3' hw4' hp3
  have hAlg : out.toNat + evalWords32 [w1', w2', w3', w4'] * 2 ^ 32 =
      (tWs[tIdx]'(by omega)).toNat + evalWords32 [w0, w1, w2, w3] +
      evalWords32 [a0, a1, a2, a3] * bv.toNat := by
    rw [evalWords32_4, evalWords32_4, evalWords32_4]
    have hI := lmul_col4_algebra (2 ^ 32 : Int) a0.toNat a1.toNat a2.toNat a3.toNat bv.toNat
      (tWs[tIdx]'(by omega)).toNat w0.toNat w1.toNat w2.toNat w3.toNat
      out.toNat c0.toNat w1'.toNat c1.toNat w2'.toNat c2.toNat w3'.toNat w4'.toNat
      (by exact_mod_cast hc0Spec) (by exact_mod_cast hcol1)
      (by exact_mod_cast hcol2) (by exact_mod_cast hcol3)
    simp only [int_pow32_mul, show 32 * 2 = 64 by decide, show 32 * 3 = 96 by decide] at hI
    exact_mod_cast hI
  refine hcont d3 out w1' w2' w3' w4' hAlg
    (by rw [hp3 r1 hr1_13 hr1_15 h13 (Ne.symm h01),
            hp2 r1 hr1_13 hr1_15 h12 hr1_1]; exact hw1')
    (by rw [hp3 r2 hr2_13 hr2_15 h23 (Ne.symm h02)]; exact hw2')
    hw3' hw4' ?_ (by rw [hd3m, hd2m, hd1m]; exact hmem1) (by rw [hd3m, hd2m, hd1m]; exact hFp1)
  intro r h1 h13 h14 h15 h27 hr0n hr1n hr2n hr3n
  rw [hp3 r h13 h15 hr3n hr0n, hp2 r h13 h15 hr2n h1, hp1 r h13 h15 hr1n h14,
    hget0 r h1 h13 h14 h15 h27]

/-- 3 consecutive `L_P2_STEP` blocks (`0x140..0x284`),
  executed in both iterations of `.Llmul_4b`. -/
private theorem step_p2_3blocks {d : MachineData 32} {kOff : Nat}
    {tPtr baseT baseB a0 a1 a2 a3 b1 b2 b3 w0 w1 w2 w3 : BitVec 32}
    {tWs : List (BitVec 32)} {Rest : Mem 32 → Prop} {Fp : Mem 32 → Prop}
    {post : MachineState 32 → Prop}
    (htLen : tWs.length = 8) (hkOff : kOff + 3 < 8)
    (htAl : tPtr.toNat % 4 = 0) (htFit : tPtr.toNat + 32 ≤ 2 ^ 32)
    (hT1 : baseT + (4 : Int64).toBitVec.setWidth 32 = tPtr + BitVec.ofNat 32 (4 * (kOff + 1)))
    (hT2 : baseT + (8 : Int64).toBitVec.setWidth 32 = tPtr + BitVec.ofNat 32 (4 * (kOff + 2)))
    (hT3 : baseT + (12 : Int64).toBitVec.setWidth 32 = tPtr + BitVec.ofNat 32 (4 * (kOff + 3)))
    (hB1 : MemHasU32 d.dmem (baseB + (4 : Int64).toBitVec.setWidth 32) b1)
    (_hB2 : MemHasU32 d.dmem (baseB + (8 : Int64).toBitVec.setWidth 32) b2)
    (_hB3 : MemHasU32 d.dmem (baseB + (12 : Int64).toBitVec.setWidth 32) b3)
    (halB1 : isAligned .W32 (baseB + (4 : Int64).toBitVec.setWidth 32) = true)
    (halB2 : isAligned .W32 (baseB + (8 : Int64).toBitVec.setWidth 32) = true)
    (halB3 : isAligned .W32 (baseB + (12 : Int64).toBitVec.setWidth 32) = true)
    (hFpB2 : ∀ dm, Fp dm → MemHasU32 dm (baseB + (8 : Int64).toBitVec.setWidth 32) b2)
    (hFpB3 : ∀ dm, Fp dm → MemHasU32 dm (baseB + (12 : Int64).toBitVec.setWidth 32) b3)
    (hx11 : d.regs.get .x11 = baseT) (hx12 : d.regs.get .x12 = baseB)
    (ha0 : d.regs.get .x8 = a0) (ha1 : d.regs.get .x9 = a1)
    (ha2 : d.regs.get .x3 = a2) (ha3 : d.regs.get .x4 = a3)
    (hw0 : d.regs.get .x6 = w0) (hw1 : d.regs.get .x7 = w1)
    (hw2 : d.regs.get .x26 = w2) (hw3 : d.regs.get .x5 = w3)
    (hmem : d.dmem =⋆ WordsAt tPtr tWs ⋆ Rest)
    (hFp : FramePreserved tPtr 8 Fp) (hFpd : Fp d.dmem)
    (hcont : ∀ (d' : MachineData 32) (o1 o2 o3 z0 z1 z2 z3 : BitVec 32) (m1 m2 : Nat),
      o1.toNat + m1 * 2 ^ 32 = (tWs[kOff + 1]'(by omega)).toNat +
        evalWords32 [w0, w1, w2, w3] + evalWords32 [a0, a1, a2, a3] * b1.toNat →
      o2.toNat + m2 * 2 ^ 32 = (tWs[kOff + 2]'(by omega)).toNat +
        m1 + evalWords32 [a0, a1, a2, a3] * b2.toNat →
      o3.toNat + evalWords32 [z0, z1, z2, z3] * 2 ^ 32 = (tWs[kOff + 3]'(by omega)).toNat +
        m2 + evalWords32 [a0, a1, a2, a3] * b3.toNat →
      d'.regs.get .x5 = z0 → d'.regs.get .x6 = z1 →
      d'.regs.get .x7 = z2 → d'.regs.get .x26 = z3 →
      (∀ r : Reg, r ≠ .x1 → r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x13 → r ≠ .x14 →
        r ≠ .x15 → r ≠ .x26 → r ≠ .x27 → d'.regs.get r = d.regs.get r) →
      (d'.dmem =⋆ WordsAt tPtr
        (((tWs.set (kOff + 1) o1).set (kOff + 2) o2).set (kOff + 3) o3) ⋆ Rest) →
      Fp d'.dmem →
      Eventually verifyStep post ⟨d', Int64.ofNat 0x284⟩) :
    Eventually verifyStep post ⟨d, Int64.ofNat 0x140⟩ := by
  have hOk1 : P2RegsOk .x6 .x7 .x26 .x5 := by unfold P2RegsOk; repeat' constructor <;> decide
  have hOk2 : P2RegsOk .x7 .x26 .x5 .x6 := by unfold P2RegsOk; repeat' constructor <;> decide
  have hOk3 : P2RegsOk .x26 .x5 .x6 .x7 := by unfold P2RegsOk; repeat' constructor <;> decide
  refine step_p2_block (pc0 := 0x140) (off := 4) (tIdx := kOff + 1)
    (r0 := .x6) (r1 := .x7) (r2 := .x26) (r3 := .x5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hOk1
    htLen (by omega) htAl htFit hT1 hx11 hx12 ha0 ha1 ha2 ha3 hw0 hw1 hw2 hw3
    hB1 halB1 hmem hFp hFpd ?_
  intro d1 o1 u0 u1 u2 u3 heq1 hu0 hu1 hu2 hu3 hp1 hmem1 hFp1
  have hr1 : ∀ r, r = .x11 ∨ r = .x12 ∨ r = .x8 ∨ r = .x9 ∨ r = .x3 ∨ r = .x4 →
      d1.regs.get r = d.regs.get r := fun r h => by
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact hp1 _ (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
  refine step_p2_block (pc0 := 0x1ac) (off := 8) (tIdx := kOff + 2)
    (r0 := .x7) (r1 := .x26) (r2 := .x5) (r3 := .x6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hOk2
    (by simp [htLen]) (by omega) htAl htFit hT2
    (by rw [hr1 .x11 (by simp), hx11]) (by rw [hr1 .x12 (by simp), hx12])
    (by rw [hr1 .x8 (by simp), ha0]) (by rw [hr1 .x9 (by simp), ha1])
    (by rw [hr1 .x3 (by simp), ha2]) (by rw [hr1 .x4 (by simp), ha3])
    hu0 hu1 hu2 hu3 (hFpB2 d1.dmem hFp1) halB2 hmem1 hFp hFp1 ?_
  intro d2 o2 v0 v1 v2 v3 heq2 hv0 hv1 hv2 hv3 hp2 hmem2 hFp2
  have hget2 : (tWs.set (kOff + 1) o1)[kOff + 2]'(by simp [htLen]; omega) =
      tWs[kOff + 2]'(by omega) := by
    rw [List.getElem_set_ne (by omega)]
  rw [hget2] at heq2
  have hr2 : ∀ r, r = .x11 ∨ r = .x12 ∨ r = .x8 ∨ r = .x9 ∨ r = .x3 ∨ r = .x4 →
      d2.regs.get r = d.regs.get r := fun r h => by
    have h21 : d2.regs.get r = d1.regs.get r := by
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact hp2 _ (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)
    rw [h21, hr1 r h]
  refine step_p2_block (pc0 := 0x218) (off := 12) (tIdx := kOff + 3)
    (r0 := .x26) (r1 := .x5) (r2 := .x6) (r3 := .x7)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hOk3
    (by simp [htLen]) (by omega) htAl htFit hT3
    (by rw [hr2 .x11 (by simp), hx11]) (by rw [hr2 .x12 (by simp), hx12])
    (by rw [hr2 .x8 (by simp), ha0]) (by rw [hr2 .x9 (by simp), ha1])
    (by rw [hr2 .x3 (by simp), ha2]) (by rw [hr2 .x4 (by simp), ha3])
    hv0 hv1 hv2 hv3 (hFpB3 d2.dmem hFp2) halB3 hmem2 hFp hFp2 ?_
  intro d3 o3 z0 z1 z2 z3 heq3 hz0 hz1 hz2 hz3 hp3 hmem3 hFp3
  have hget3 : ((tWs.set (kOff + 1) o1).set (kOff + 2) o2)[kOff + 3]'(by simp [htLen]; omega) =
      tWs[kOff + 3]'(by omega) := by
    rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
  rw [hget3] at heq3
  have hpAll : ∀ r : Reg, r ≠ .x1 → r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x13 → r ≠ .x14 →
      r ≠ .x15 → r ≠ .x26 → r ≠ .x27 → d3.regs.get r = d.regs.get r := by
    intro r h1 h5 h6 h7 h13 h14 h15 h26 h27
    rw [hp3 r h1 h13 h14 h15 h27 h26 h5 h6 h7,
        hp2 r h1 h13 h14 h15 h27 h7 h26 h5 h6,
        hp1 r h1 h13 h14 h15 h27 h6 h7 h26 h5]
  exact hcont d3 o1 o2 o3 z0 z1 z2 z3 (evalWords32 [u0, u1, u2, u3])
    (evalWords32 [v0, v1, v2, v3]) heq1 heq2 heq3 hz0 hz1 hz2 hz3 hpAll hmem3 hFp3

/-! ## 3. Full `.Llmul_pass` (`0x114..0x300`) -/

/-- Head `0x114..0x140` (including `.Llmul_j0_tail`): loads `a[0..3], b0`, computes col 0. -/
private theorem step_lmul_j0 {d : MachineData 32}
    {aPtr bPtr tPtr a0 a1 a2 a3 b0 : BitVec 32} {tWs : List (BitVec 32)}
    {Rest Fp : Mem 32 → Prop} {post : MachineState 32 → Prop}
    (htLen : tWs.length = 8) (haAl : aPtr.toNat % 4 = 0) (haFit : aPtr.toNat + 16 ≤ 2 ^ 32)
    (hbAl : bPtr.toNat % 4 = 0)
    (htAl : tPtr.toNat % 4 = 0) (htFit : tPtr.toNat + 32 ≤ 2 ^ 32)
    (hx10 : d.regs.get .x10 = aPtr) (hx11 : d.regs.get .x11 = tPtr)
    (hx12 : d.regs.get .x12 = bPtr)
    (hHasA : MemHasWords d.dmem aPtr [a0, a1, a2, a3])
    (hHasB0 : MemHasU32 d.dmem bPtr b0)
    (hmem : d.dmem =⋆ WordsAt tPtr tWs ⋆ Rest)
    (hFp : FramePreserved tPtr 8 Fp) (hFpd : Fp d.dmem)
    (hcont : ∀ (d' : MachineData 32) (o0 w0 w1 w2 w3 : BitVec 32),
      o0.toNat + evalWords32 [w0, w1, w2, w3] * 2 ^ 32 =
        (tWs[0]'(by omega)).toNat + evalWords32 [a0, a1, a2, a3] * b0.toNat →
      d'.regs.get .x2 = d.regs.get .x2 → d'.regs.get .x11 = tPtr → d'.regs.get .x12 = bPtr →
      d'.regs.get .x8 = a0 → d'.regs.get .x9 = a1 → d'.regs.get .x3 = a2 → d'.regs.get .x4 = a3 →
      d'.regs.get .x6 = w0 → d'.regs.get .x7 = w1 → d'.regs.get .x26 = w2 → d'.regs.get .x5 = w3 →
      d'.regs.get .x10 = 2#32 →
      (d'.dmem =⋆ WordsAt tPtr (tWs.set 0 o0) ⋆ Rest) → Fp d'.dmem →
      Eventually verifyStep post ⟨d', Int64.ofNat 0x140⟩) :
    Eventually verifyStep post ⟨d, Int64.ofNat 0x114⟩ := by
  have haL4 : ([a0, a1, a2, a3] : List (BitVec 32)).length = 4 := rfl
  have hldA : ∀ (k : Nat) (hk : k < 4),
      MemHasU32 d.dmem (aPtr + (Int64.ofNat (4 * k)).toBitVec.setWidth 32)
        ([a0, a1, a2, a3][k]'(by omega)) :=
    fun k hk => by
      rw [bv32_off_eq k (by omega)]
      exact memHasWords_idx hHasA (by rw [haL4]; decide) (by omega)
  have halA : ∀ (k : Nat) (hk : k < 4),
      isAligned .W32 (aPtr + (Int64.ofNat (4 * k)).toBitVec.setWidth 32) = true :=
    fun k hk => by rw [bv32_off_eq k (by omega)]; exact aligned_base_idx haAl (by omega)
  refine step_lw_buf (pc := 0x114) (sz := 2) (rd := .x8) (rs1 := .x10) (off := 0) (v := a0)
    (by decide) (by rw [hx10]; exact hldA 0 (by decide)) (by rw [hx10]; exact halA 0 (by decide)) ?_
  intro da hdam hdar
  refine step_lw_buf (pc := 0x116) (sz := 2) (rd := .x9) (rs1 := .x10) (off := 4) (v := a1)
    (by decide) (by rw [hdam, hdar]; vreg_norm; rw [hx10]; exact hldA 1 (by decide))
    (by rw [hdar]; vreg_norm; rw [hx10]; exact halA 1 (by decide)) ?_
  intro db hdbm hdbr
  refine step_lw_buf (pc := 0x118) (sz := 4) (rd := .x3) (rs1 := .x10) (off := 8) (v := a2)
    (by decide) (by rw [hdbm, hdam, hdbr, hdar]; vreg_norm; rw [hx10]; exact hldA 2 (by decide))
    (by rw [hdbr, hdar]; vreg_norm; rw [hx10]; exact halA 2 (by decide)) ?_
  intro dc hdcm hdcr
  refine step_lw_buf (pc := 0x11c) (sz := 4) (rd := .x4) (rs1 := .x10) (off := 12) (v := a3)
    (by decide)
    (by rw [hdcm, hdbm, hdam, hdcr, hdbr, hdar]; vreg_norm; rw [hx10]; exact hldA 3 (by decide))
    (by rw [hdcr, hdbr, hdar]; vreg_norm; rw [hx10]; exact halA 3 (by decide)) ?_
  intro dd hddm hddr
  refine step_lw_buf (pc := 0x120) (sz := 4) (rd := .x27) (rs1 := .x12) (off := 0) (v := b0)
    (by decide)
    (by rw [hddm, hdcm, hdbm, hdam, hddr, hdcr, hdbr, hdar]; vreg_norm
        rw [hx12, bv32_add_zero_i64]; exact hHasB0)
    (by rw [hddr, hdcr, hdbr, hdar]; vreg_norm
        rw [hx12, bv32_add_zero_i64]; exact isAligned_w32_of_mod hbAl) ?_
  intro de hdem hder
  have hdeM : de.dmem = d.dmem := by rw [hdem, hddm, hdcm, hdbm, hdam]
  have hdeR : de.regs = ((((d.regs.set .x8 a0).set .x9 a1).set .x3 a2).set .x4 a3).set .x27 b0 := by
    rw [hder, hddr, hdcr, hdbr, hdar]
  refine verifyStep_aluRun (pc := 0x124) (n := 2) (pcEnd := 0x12c)
    (ops := [(0x124, .MUL .x13 .x8 .x27), (0x128, .MULHU .x1 .x8 .x27)]) (by decide) ?_
  let t0 := tWs[0]'(by omega)
  have ht0Has : MemHasU32 d.dmem (tPtr + 0#32) t0 :=
    memHasWords_idx (memHasWords_of_sep hmem (by rw [htLen]; decide)) (by rw [htLen]; decide) (by
      omega)
  refine step_lw_buf (pc := 0x12c) (sz := 4) (rd := .x14) (rs1 := .x11) (off := 0) (v := t0)
    (by decide)
    (by dsimp only; rw [hdeM, hdeR]; vreg_norm; rw [hx11, bv32_pos0]; exact ht0Has)
    (by dsimp only; rw [hdeR]; vreg_norm; rw [hx11,
      bv32_add_zero_i64]; exact isAligned_w32_of_mod htAl) ?_
  intro df hdfm hdfr
  refine verifyStep_aluRun (pc := 0x130) (n := 2) (pcEnd := 0x138)
    (ops := [(0x130, .ADD .x13 .x13 .x14), (0x134, .SLTU .x15 .x13 .x14)]) (by decide) ?_
  let o0 := a0 * b0 + t0
  let c0 := rvMulhu a0 b0 + (if o0.ult t0 then 1#32 else 0#32)
  have hc0Spec : o0.toNat + c0.toNat * 2 ^ 32 = a0.toNat * b0.toNat + t0.toNat :=
    u32_mul_add_spec a0 b0 t0
  refine step_sw_buf (pc := 0x138) (sz := 2) (rs2 := .x13) (rs1 := .x11) (off := 0)
    (base := tPtr) (ws := tWs) (i := 0) (v := o0) (by decide) htLen htFit (by decide)
    (by dsimp only; rw [hdfr, hdeR]; vreg_norm; rw [hx11, bv32_pos0])
    (by dsimp only; rw [hdfr, hdeR]; vreg_norm; rfl)
    (aligned_base_idx htAl (by omega))
    (by rw [hdfm, hdeM]; exact hmem) hFp (by rw [hdfm, hdeM]; exact hFpd) ?_
  intro dsw hdswr hmem0 hFp0
  refine verifyStep_alu (pc := 0x13a) (sz := 2) (op := .ADD .x1 .x1 .x15) (by decide) rfl ?_
  refine verifyStep_jal (pc := 0x13c) (sz := 4) (tgt := 0x0c0) (rd := .x13) (off := -124)
    (by decide) (by decide) (by decide) (by decide) ?_
  refine step_lmul_j0_tail (a1 := a1) (a2 := a2) (a3 := a3) (b0 := b0) (c0 := c0)
    (by dsimp only; rw [hdswr]; dsimp only; rw [hdfr, hdeR]; vreg_norm)
    (by dsimp only; rw [hdswr]; dsimp only; rw [hdfr, hdeR]; vreg_norm)
    (by dsimp only; rw [hdswr]; dsimp only; rw [hdfr, hdeR]; vreg_norm)
    (by dsimp only; rw [hdswr]; dsimp only; rw [hdfr, hdeR]; vreg_norm)
    (by dsimp only; rw [hdswr]; dsimp only; rw [hdfr, hdeR]; vreg_norm; rfl)
    (by vreg_norm) ?_
  intro d0 w0 w1 w2 w3 hd0m hW0 hw0 hw1 hw2 hw3 hx10_0 hp0
  have heq0 : o0.toNat + evalWords32 [w0, w1, w2, w3] * 2 ^ 32 =
      t0.toNat + evalWords32 [a0, a1, a2, a3] * b0.toNat := by
    rw [hW0, evalWords32_4]
    have hI : (o0.toNat : Int) + (c0.toNat + (a1.toNat + a2.toNat * (2 ^ 32 : Int) +
        a3.toNat * (2 ^ 32 : Int) ^ 2) * b0.toNat) * (2 ^ 32 : Int) =
        t0.toNat + (a0.toNat + a1.toNat * (2 ^ 32 : Int) + a2.toNat * (2 ^ 32 : Int) ^ 2 +
        a3.toNat * (2 ^ 32 : Int) ^ 3) * b0.toNat := by
      have h0 : (o0.toNat : Int) + c0.toNat * (2 ^ 32 : Int) =
          a0.toNat * b0.toNat + t0.toNat := by exact_mod_cast hc0Spec
      grobner
    simp only [int_pow32_mul, show 32 * 2 = 64 by decide, show 32 * 3 = 96 by decide] at hI
    exact_mod_cast hI
  have hkeep : ∀ r, r ≠ .x1 → r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x14 →
      r ≠ .x15 → r ≠ .x26 → r ≠ .x13 → r ≠ .x27 → r ≠ .x8 → r ≠ .x9 → r ≠ .x3 → r ≠ .x4 →
      d0.regs.get r = d.regs.get r := by
    intro r h1 h5 h6 h7 h10 h14 h15 h26 h13 h27 h8 h9 h3 h4
    rw [hp0 r h1 h5 h6 h7 h10 h14 h15 h26]
    dsimp only
    rw [RegFile.get_set_of_ne _ h13.symm, execAluOp, stepAluOp, Option.getD_some,
      RegFile.get_set_of_ne _ h1.symm, hdswr]
    dsimp only
    simp only [applyAluRun, execAluOp, stepAluOp, Option.getD_some,
      RegFile.get_set_of_ne _ h15.symm, RegFile.get_set_of_ne _ h13.symm]
    rw [hdfr]
    dsimp only
    rw [RegFile.get_set_of_ne _ h14.symm]
    simp only [applyAluRun, execAluOp, stepAluOp, Option.getD_some,
      RegFile.get_set_of_ne _ h1.symm, RegFile.get_set_of_ne _ h13.symm, hdeR,
      RegFile.get_set_of_ne _ h27.symm, RegFile.get_set_of_ne _ h4.symm,
      RegFile.get_set_of_ne _ h3.symm, RegFile.get_set_of_ne _ h9.symm,
      RegFile.get_set_of_ne _ h8.symm]
  exact hcont d0 o0 w0 w1 w2 w3 heq0
    (hkeep .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (by rw [hkeep .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hx11])
    (by rw [hkeep .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), hx12])
    (by rw [hp0 .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]; dsimp only; vreg_norm; rw [hdswr]; dsimp only; vreg_norm
        rw [hdfr]; dsimp only; vreg_norm; rw [hdeR]; vreg_norm)
    (by rw [hp0 .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]; dsimp only; vreg_norm; rw [hdswr]; dsimp only; vreg_norm
        rw [hdfr]; dsimp only; vreg_norm; rw [hdeR]; vreg_norm)
    (by rw [hp0 .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]; dsimp only; vreg_norm; rw [hdswr]; dsimp only; vreg_norm
        rw [hdfr]; dsimp only; vreg_norm; rw [hdeR]; vreg_norm)
    (by rw [hp0 .x4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]; dsimp only; vreg_norm; rw [hdswr]; dsimp only; vreg_norm
        rw [hdfr]; dsimp only; vreg_norm; rw [hdeR]; vreg_norm)
    hw0 hw1 hw2 hw3 hx10_0 (hd0m.symm ▸ hmem0) (hd0m.symm ▸ hFp0)

private theorem lmul_pass_spec {d : MachineData 32}
    {aPtr bPtr tPtr : BitVec 32}
    {a4 b8 t8 : List (BitVec 32)} {Rest : Mem 32 → Prop} {Fp : Mem 32 → Prop}
    {post : MachineState 32 → Prop}
    (haLen : a4.length = 4) (hbLen : b8.length = 8) (htLen : t8.length = 8)
    (haAl : aPtr.toNat % 4 = 0) (haFit : aPtr.toNat + 16 ≤ 2 ^ 32)
    (hbAl : bPtr.toNat % 4 = 0) (hbFit : bPtr.toNat + 32 ≤ 2 ^ 32)
    (htAl : tPtr.toNat % 4 = 0) (htFit : tPtr.toNat + 32 ≤ 2 ^ 32)
    (hdisjTB : tPtr.toNat + 32 ≤ bPtr.toNat ∨ bPtr.toNat + 32 ≤ tPtr.toNat)
    (hx10 : d.regs.get .x10 = aPtr) (hx11 : d.regs.get .x11 = tPtr)
    (hx12 : d.regs.get .x12 = bPtr)
    (hHasA : MemHasWords d.dmem aPtr a4) (hHasB : MemHasWords d.dmem bPtr b8)
    (hmem : d.dmem =⋆ WordsAt tPtr t8 ⋆ Rest)
    (hFp : FramePreserved tPtr 8 Fp) (hFpd : Fp d.dmem)
    (hcont : ∀ (d' : MachineData 32) (tOut : List (BitVec 32)) (z0 z1 z2 z3 : BitVec 32),
      tOut.length = 8 →
      evalWords32 tOut + evalWords32 [z0, z1, z2, z3] * 2 ^ 256 =
        evalWords32 t8 + evalWords32 a4 * evalWords32 b8 →
      d'.regs.get .x2 = d.regs.get .x2 →
      d'.regs.get .x11 = tPtr + 16#32 → d'.regs.get .x12 = bPtr + 16#32 →
      d'.regs.get .x5 = z0 → d'.regs.get .x6 = z1 →
      d'.regs.get .x7 = z2 → d'.regs.get .x26 = z3 →
      (d'.dmem =⋆ WordsAt tPtr tOut ⋆ Rest) → Fp d'.dmem →
      Eventually verifyStep post ⟨d', Int64.ofNat 0x300⟩) :
    Eventually verifyStep post ⟨d, Int64.ofNat 0x114⟩ := by
  rcases a4 with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩ <;> try (simp at haLen; done)
  rcases b8 with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp at hbLen; done)
  rcases t8 with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | ⟨t5, _ | ⟨t6, _ | ⟨t7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp at htLen; done)
  let bL := [b0, b1, b2, b3, b4, b5, b6, b7]
  let tL := [t0, t1, t2, t3, t4, t5, t6, t7]
  have hbL8 : bL.length = 8 := rfl
  have hldB : ∀ (dm : Mem 32), MemHasWords dm bPtr bL → ∀ (k : Nat) (hk : k < 8),
      MemHasU32 dm (bPtr + BitVec.ofNat 32 (4 * k)) (bL[k]'(by omega)) :=
    fun dm hm k hk => memHasWords_idx hm (by rw [hbL8]; decide) (by omega)
  have halB : ∀ (k : Nat) (hk : k < 8),
      isAligned .W32 (bPtr + BitVec.ofNat 32 (4 * k)) = true :=
    fun k hk => aligned_base_idx hbAl (by omega)
  have hFpB : FramePreserved tPtr 8 (fun dm => Fp dm ∧ MemHasWords dm bPtr bL) :=
    framePreserved_and hFp (framePreserved_hasWords (by omega) (by rw [hbL8]; omega)
      (by rw [hbL8]; exact hdisjTB))
  have h4eq : (4 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * 1) := by decide
  have h8eq : (8 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * 2) := by decide
  have h12eq : (12 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * 3) := by decide
  have hadd16_1 : ∀ (base : BitVec 32),
      base + 16#32 + (4 : Int64).toBitVec.setWidth 32 = base + BitVec.ofNat 32 (4 * 5) :=
        fun base => by
    rw [BitVec.add_assoc]; congr 1
  have hadd16_2 : ∀ (base : BitVec 32),
      base + 16#32 + (8 : Int64).toBitVec.setWidth 32 = base + BitVec.ofNat 32 (4 * 6) :=
        fun base => by
    rw [BitVec.add_assoc]; congr 1
  have hadd16_3 : ∀ (base : BitVec 32),
      base + 16#32 + (12 : Int64).toBitVec.setWidth 32 = base + BitVec.ofNat 32 (4 * 7) :=
        fun base => by
    rw [BitVec.add_assoc]; congr 1
  have hHasB0 : MemHasU32 d.dmem bPtr b0 := by
    have h := hldB d.dmem hHasB 0 (by decide)
    simpa [bL] using h
  refine step_lmul_j0 (tWs := tL) (Fp := fun dm => Fp dm ∧ MemHasWords dm bPtr bL)
    rfl haAl haFit hbAl htAl htFit hx10 hx11 hx12 hHasA hHasB0 hmem hFpB ⟨hFpd, hHasB⟩ ?_
  intro d0 o0 w0 w1 w2 w3 heq0 hx2_0 hx11_0 hx12_0 ha0_0 ha1_0 ha2_0 ha3_0 hw0 hw1 hw2 hw3
    hx10_0 hmem0 hFp0
  refine step_p2_3blocks (kOff := 0) (tPtr := tPtr) (baseT := tPtr) (baseB := bPtr)
    (a0 := a0) (a1 := a1) (a2 := a2) (a3 := a3) (b1 := b1) (b2 := b2) (b3 := b3)
    (w0 := w0) (w1 := w1) (w2 := w2) (w3 := w3) (tWs := tL.set 0 o0) (Rest := Rest)
    (Fp := fun dm => Fp dm ∧ MemHasWords dm bPtr bL)
    (by simp [tL]) (by decide) htAl htFit
    (by rw [h4eq]) (by rw [h8eq]) (by rw [h12eq])
    (by rw [h4eq]; exact hldB d0.dmem hFp0.2 1 (by decide))
    (by rw [h8eq]; exact hldB d0.dmem hFp0.2 2 (by decide))
    (by rw [h12eq]; exact hldB d0.dmem hFp0.2 3 (by decide))
    (by rw [h4eq]; exact halB 1 (by decide))
    (by rw [h8eq]; exact halB 2 (by decide))
    (by rw [h12eq]; exact halB 3 (by decide))
    (fun dm h => by rw [h8eq]; exact hldB dm h.2 2 (by decide))
    (fun dm h => by rw [h12eq]; exact hldB dm h.2 3 (by decide))
    hx11_0 hx12_0 ha0_0 ha1_0 ha2_0 ha3_0 hw0 hw1 hw2 hw3 hmem0 hFpB hFp0 ?_
  intro d1 o1 o2 o3 z10 z11 z12 z13 m1 m2 heq1 heq2 heq3 hz10 hz11 hz12 hz13 hp1 hmem1 hFp1
  refine verifyStep_alu (pc := 0x284) (sz := 4) (op := .ADDI .x10 .x10 (.int64 (-1)))
    (by decide) rfl ?_
  have hx10_1 : d1.regs.get .x10 = 2#32 := by
    rw [hp1 .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), hx10_0]
  refine verifyStep_beq (pc := 0x288) (sz := 4) (tgt := 0x300) (rs1 := .x10) (rs2 := .x0)
    (off := 120) (by decide) (by decide) (by decide) (by decide) ?_
  have hcond1 : ¬ ((execAluOp 0x284 d1.regs (.ADDI .x10 .x10 (.int64 (-1)))).get .x10 =
      (execAluOp 0x284 d1.regs (.ADDI .x10 .x10 (.int64 (-1)))).get .x0) := by
    vreg_norm; rw [hx10_1]; decide
  rw [ite_eq_right hcond1]
  have hr1k : ∀ r, r = .x2 ∨ r = .x11 ∨ r = .x12 ∨ r = .x8 ∨ r = .x9 ∨ r = .x3 ∨ r = .x4 →
      (execAluOp 0x284 d1.regs (.ADDI .x10 .x10 (.int64 (-1)))).get r = d0.regs.get r := fun r h =>
        by
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (vreg_norm
       exact hp1 _ (by decide) (by decide) (by decide) (by decide) (by decide)
         (by decide) (by decide) (by decide) (by decide))
  have hOk4 : P2RegsOk .x5 .x6 .x7 .x26 := by unfold P2RegsOk; repeat' constructor <;> decide
  refine step_p2_block (pc0 := 0x28c) (off := 16) (tIdx := 4)
    (r0 := .x5) (r1 := .x6) (r2 := .x7) (r3 := .x26)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hOk4
    (by simp [tL]) (by decide) htAl htFit (by rw [bv32_off_eq 4 (by decide)])
    (by rw [hr1k .x11 (by simp), hx11_0]) (by rw [hr1k .x12 (by simp), hx12_0])
    (by rw [hr1k .x8 (by simp), ha0_0]) (by rw [hr1k .x9 (by simp), ha1_0])
    (by rw [hr1k .x3 (by simp), ha2_0]) (by rw [hr1k .x4 (by simp), ha3_0])
    (by vreg_norm; exact hz10) (by vreg_norm; exact hz11)
    (by vreg_norm; exact hz12) (by vreg_norm; exact hz13)
    (by rw [bv32_off_eq 4 (by decide)]; exact hldB d1.dmem hFp1.2 4 (by decide))
    (by rw [bv32_off_eq 4 (by decide)]; exact halB 4 (by decide)) hmem1 hFpB hFp1 ?_
  intro d2 o4 u0 u1 u2 u3 heq4 hu0 hu1 hu2 hu3 hp2 hmem2 hFp2
  refine verifyStep_aluRun (pc := 0x2f8) (n := 2) (pcEnd := 0x2fc)
    (ops := [(0x2f8, .ADDI .x12 .x12 (.int64 16)), (0x2fa, .ADDI .x11 .x11 (.int64 16))])
    (by decide) ?_
  refine verifyStep_jal (pc := 0x2fc) (sz := 4) (tgt := 0x140) (rd := .x0) (off := -444)
    (by decide) (by decide) (by decide) (by decide) ?_
  have h16eq : (16 : Int64).toBitVec.setWidth 32 = 16#32 := by decide
  have hx11_2 : d2.regs.get .x11 = tPtr := by
    rw [hp2 .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), hr1k .x11 (by simp), hx11_0]
  have hx12_2 : d2.regs.get .x12 = bPtr := by
    rw [hp2 .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), hr1k .x12 (by simp), hx12_0]
  have hx10_2 : d2.regs.get .x10 = 1#32 := by
    rw [hp2 .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]
    vreg_norm; rw [hx10_1]; decide
  have hget2 : ∀ r, r = .x2 ∨ r = .x8 ∨ r = .x9 ∨ r = .x3 ∨ r = .x4 →
      ((applyAluRun d2.regs [(0x2f8, .ADDI .x12 .x12 (.int64 16)),
        (0x2fa, .ADDI .x11 .x11 (.int64 16))]).set .x0 (BitVec.ofNat 32 (0x2fc + 4))).get r =
      d0.regs.get r := fun r h => by
    rcases h with rfl | rfl | rfl | rfl | rfl <;>
      (vreg_norm
       rw [hp2 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
         (by decide) (by decide) (by decide)]
       exact hr1k _ (by simp))
  refine step_p2_3blocks (kOff := 4) (tPtr := tPtr) (baseT := tPtr + 16#32) (baseB := bPtr + 16#32)
    (a0 := a0) (a1 := a1) (a2 := a2) (a3 := a3) (b1 := b5) (b2 := b6) (b3 := b7)
    (w0 := u0) (w1 := u1) (w2 := u2) (w3 := u3)
    (tWs := ((((tL.set 0 o0).set 1 o1).set 2 o2).set 3 o3).set 4 o4) (Rest := Rest)
    (Fp := fun dm => Fp dm ∧ MemHasWords dm bPtr bL)
    (by simp [tL]) (by decide) htAl htFit
    (hadd16_1 tPtr) (hadd16_2 tPtr) (hadd16_3 tPtr)
    (by rw [hadd16_1 bPtr]; exact hldB d2.dmem hFp2.2 5 (by decide))
    (by rw [hadd16_2 bPtr]; exact hldB d2.dmem hFp2.2 6 (by decide))
    (by rw [hadd16_3 bPtr]; exact hldB d2.dmem hFp2.2 7 (by decide))
    (by rw [hadd16_1 bPtr]; exact halB 5 (by decide))
    (by rw [hadd16_2 bPtr]; exact halB 6 (by decide))
    (by rw [hadd16_3 bPtr]; exact halB 7 (by decide))
    (fun dm h => by rw [hadd16_2 bPtr]; exact hldB dm h.2 6 (by decide))
    (fun dm h => by rw [hadd16_3 bPtr]; exact hldB dm h.2 7 (by decide))
    (by vreg_norm; rw [hx11_2, h16eq]) (by vreg_norm; rw [hx12_2, h16eq])
    (by rw [hget2 .x8 (by simp), ha0_0]) (by rw [hget2 .x9 (by simp), ha1_0])
    (by rw [hget2 .x3 (by simp), ha2_0]) (by rw [hget2 .x4 (by simp), ha3_0])
    (by vreg_norm; exact hu0) (by vreg_norm; exact hu1)
    (by vreg_norm; exact hu2) (by vreg_norm; exact hu3) hmem2 hFpB hFp2 ?_
  intro d3 o5 o6 o7 z0 z1 z2 z3 m5 m6 heq5 heq6 heq7 hz0 hz1 hz2 hz3 hp3 hmem3 hFp3
  refine verifyStep_alu (pc := 0x284) (sz := 4) (op := .ADDI .x10 .x10 (.int64 (-1)))
    (by decide) rfl ?_
  have hx10_3 : d3.regs.get .x10 = 1#32 := by
    rw [hp3 .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]
    vreg_norm; exact hx10_2
  refine verifyStep_beq (pc := 0x288) (sz := 4) (tgt := 0x300) (rs1 := .x10) (rs2 := .x0)
    (off := 120) (by decide) (by decide) (by decide) (by decide) ?_
  have hcond2 : (execAluOp 0x284 d3.regs (.ADDI .x10 .x10 (.int64 (-1)))).get .x10 =
      (execAluOp 0x284 d3.regs (.ADDI .x10 .x10 (.int64 (-1)))).get .x0 := by
    vreg_norm; rw [hx10_3]; decide
  rw [ite_eq_left hcond2]
  have hListEq : (((((((tL.set 0 o0).set 1 o1).set 2 o2).set 3 o3).set 4 o4).set 5 o5).set 6 o6).set
    7 o7 =
      [o0, o1, o2, o3, o4, o5, o6, o7] := rfl
  rw [hListEq] at hmem3
  have hAlg : evalWords32 [o0, o1, o2, o3, o4, o5, o6, o7] +
      evalWords32 [z0, z1, z2, z3] * 2 ^ 256 =
      evalWords32 tL + evalWords32 [a0, a1, a2, a3] * evalWords32 bL := by
    dsimp only [bL, tL]
    rw [evalWords32_8, evalWords32_8, evalWords32_8]
    have hN := lmul_pass_algebra (2 ^ 32) (evalWords32 [a0, a1, a2, a3])
      b0.toNat b1.toNat b2.toNat b3.toNat b4.toNat b5.toNat b6.toNat b7.toNat
      t0.toNat t1.toNat t2.toNat t3.toNat t4.toNat t5.toNat t6.toNat t7.toNat
      o0.toNat o1.toNat o2.toNat o3.toNat o4.toNat o5.toNat o6.toNat o7.toNat
      (evalWords32 [w0, w1, w2, w3]) m1 m2 (evalWords32 [z10, z11, z12, z13])
      (evalWords32 [u0, u1, u2, u3]) m5 m6 (evalWords32 [z0, z1, z2, z3])
      heq0 (by simpa [tL] using heq1) (by simpa [tL] using heq2) (by simpa [tL] using heq3)
      (by simpa [tL, bL] using heq4) (by simpa [tL] using heq5) (by simpa [tL] using heq6)
      (by simpa [tL] using heq7)
    simp only [← Nat.pow_mul, show 32 * 2 = 64 by decide, show 32 * 3 = 96 by decide,
      show 32 * 4 = 128 by decide, show 32 * 5 = 160 by decide, show 32 * 6 = 192 by decide,
      show 32 * 7 = 224 by decide, show 32 * 8 = 256 by decide] at hN
    exact hN
  refine hcont _ [o0, o1, o2, o3, o4, o5, o6, o7] z0 z1 z2 z3 rfl hAlg
    (by vreg_norm
        rw [hp3 .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide), hget2 .x2 (by simp), hx2_0])
    (by vreg_norm
        rw [hp3 .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)]
        vreg_norm; rw [hx11_2, h16eq])
    (by vreg_norm
        rw [hp3 .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)]
        vreg_norm; rw [hx12_2, h16eq])
    (by vreg_norm; exact hz0) (by vreg_norm; exact hz1)
    (by vreg_norm; exact hz2) (by vreg_norm; exact hz3) hmem3 hFp3.1

/-! ## 4. Full `fe_mul` (`0x0f8`) Specification -/

private theorem bv32_sp80_sub (sp : BitVec 32) :
    sp + (-80 : Int64).toBitVec.setWidth 32 = sp - 80#32 := by
  have h : (-80 : Int64).toBitVec.setWidth 32 = -80#32 := by decide
  rw [h, BitVec.sub_eq_add_neg]

private theorem bv32_sp80_add (sp : BitVec 32) : (sp - 80#32) + 80#32 = sp := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, show (-80#32 : BitVec 32) + 80#32 = 0#32 by decide,
    BitVec.add_zero]

private theorem bv32_add_sub_cancel (x y : BitVec 32) : x + y - y = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add]
  have := x.isLt
  have := y.isLt
  omega

private theorem bv32_sub_cancel_add (x c : BitVec 32) : x + c - x = c := by
  rw [BitVec.add_comm, bv32_add_sub_cancel]

private theorem fe_mul_2pass_algebra (A0 A1 B T1L T1H T2 : Nat)
    (hp1 : T1L + 2 ^ 128 * T1H = A0 * B) (hp2 : T2 = T1H + A1 * B) :
    T1L + 2 ^ 128 * T2 = (A0 + 2 ^ 128 * A1) * B := by
  rw [hp2, Nat.mul_add, ← Nat.add_assoc, hp1, Nat.add_mul, Nat.mul_assoc]

/-- Prologue `0x0f8..0x114`: saves `ra/dst/a`, zeroes `T[0..7]`, sets `x10 = a`, `x11 = sp - 80`. -/
private theorem step_fe_mul_prologue {d : MachineData 32} {sp80 dst a b raV : BitVec 32}
    {stkOld : List (BitVec 32)} {R Fall : Mem 32 → Prop} {post : MachineState 32 → Prop}
    (hstkLen : stkOld.length = 20) (hsp80Al : sp80.toNat % 4 = 0) (hsp80Fit : sp80.toNat + 80 ≤
      2 ^ 32)
    (hra : d.regs.get .x1 = raV) (hsp : d.regs.get .x2 = sp80 + 80#32)
    (ha0 : d.regs.get .x10 = dst) (ha1 : d.regs.get .x11 = a) (ha2 : d.regs.get .x12 = b)
    (hmem : d.dmem =⋆ WordsAt sp80 stkOld ⋆ R)
    (hFall : FramePreserved sp80 20 Fall) (hFall0 : Fall d.dmem)
    (hcont : ∀ (d' : MachineData 32) (stkA : List (BitVec 32)) (hA20 : stkA.length = 20),
      stkA.take 8 = List.replicate 8 0#32 →
      stkA[16]'(by omega) = raV → stkA[17]'(by omega) = dst → stkA[18]'(by omega) = a →
      d'.regs.get .x2 = sp80 → d'.regs.get .x10 = a →
      d'.regs.get .x11 = sp80 → d'.regs.get .x12 = b →
      (d'.dmem =⋆ WordsAt sp80 stkA ⋆ R) → Fall d'.dmem →
      Eventually verifyStep post ⟨d', Int64.ofNat 0x114⟩) :
    Eventually verifyStep post ⟨d, Int64.ofNat 0x0f8⟩ := by
  have halK : ∀ k, k < 20 → isAligned .W32 (sp80 + BitVec.ofNat 32 (4 * k)) = true :=
    fun k hk => aligned_base_idx hsp80Al (by omega)
  refine verifyStep_alu (pc := 0x0f8) (sz := 2) (op := .ADDI .x2 .x2 (.int64 (-80)))
    (by decide) rfl ?_
  have hsp1 : (execAluOp 0x0f8 d.regs (.ADDI .x2 .x2 (.int64 (-80)))).get .x2 = sp80 := by
    vreg_norm
    rw [hsp, bv32_sp80_sub, bv32_add_sub_cancel]
  refine step_sw_buf (pc := 0x0fa) (sz := 2) (rs2 := .x1) (rs1 := .x2) (off := 64)
    (base := sp80) (ws := stkOld) (i := 16) (v := raV) (by decide) hstkLen hsp80Fit (by decide)
    (by rw [hsp1]; congr 1) (by vreg_norm; exact hra)
    (halK 16 (by decide)) hmem hFall hFall0 ?_
  intro d1 hd1r hmem1 hF1
  refine step_sw_buf (pc := 0x0fc) (sz := 2) (rs2 := .x10) (rs1 := .x2) (off := 68)
    (base := sp80) (i := 17) (v := dst) (by decide) (by simp [hstkLen]) hsp80Fit (by decide)
    (by rw [hd1r, hsp1]; congr 1)
    (by rw [hd1r]; vreg_norm; exact ha0) (halK 17 (by decide)) hmem1 hFall hF1 ?_
  intro d2 hd2r hmem2 hF2
  refine step_sw_buf (pc := 0x0fe) (sz := 2) (rs2 := .x11) (rs1 := .x2) (off := 72)
    (base := sp80) (i := 18) (v := a) (by decide) (by simp [hstkLen]) hsp80Fit (by decide)
    (by rw [hd2r, hd1r, hsp1]; congr 1)
    (by rw [hd2r, hd1r]; vreg_norm; exact ha1) (halK 18 (by decide)) hmem2 hFall hF2 ?_
  intro d3 hd3r hmem3 hF3
  have hd3sp : d3.regs.get .x2 = sp80 := by rw [hd3r, hd2r, hd1r]; exact hsp1
  refine step_sw_buf (pc := 0x100) (sz := 2) (rs2 := .x0) (rs1 := .x2) (off := 0)
    (base := sp80) (i := 0) (v := 0#32) (by decide) (by simp [hstkLen]) hsp80Fit (by decide)
    (by rw [hd3sp]; congr 1) (by vreg_norm) (halK 0 (by decide)) hmem3 hFall hF3 ?_
  intro d4 hd4r hmem4 hF4
  refine step_sw_buf (pc := 0x102) (sz := 2) (rs2 := .x0) (rs1 := .x2) (off := 4)
    (base := sp80) (i := 1) (v := 0#32) (by decide) (by simp [hstkLen]) hsp80Fit (by decide)
    (by rw [hd4r, hd3sp]; congr 1) (by vreg_norm) (halK 1 (by decide)) hmem4 hFall hF4 ?_
  intro d5 hd5r hmem5 hF5
  refine step_sw_buf (pc := 0x104) (sz := 2) (rs2 := .x0) (rs1 := .x2) (off := 8)
    (base := sp80) (i := 2) (v := 0#32) (by decide) (by simp [hstkLen]) hsp80Fit (by decide)
    (by rw [hd5r, hd4r, hd3sp]; congr 1) (by vreg_norm) (halK 2 (by decide)) hmem5 hFall hF5 ?_
  intro d6 hd6r hmem6 hF6
  refine step_sw_buf (pc := 0x106) (sz := 2) (rs2 := .x0) (rs1 := .x2) (off := 12)
    (base := sp80) (i := 3) (v := 0#32) (by decide) (by simp [hstkLen]) hsp80Fit (by decide)
    (by rw [hd6r, hd5r, hd4r,
      hd3sp]; congr 1) (by vreg_norm) (halK 3 (by decide)) hmem6 hFall hF6 ?_
  intro d7 hd7r hmem7 hF7
  refine step_sw_buf (pc := 0x108) (sz := 2) (rs2 := .x0) (rs1 := .x2) (off := 16)
    (base := sp80) (i := 4) (v := 0#32) (by decide) (by simp [hstkLen]) hsp80Fit (by decide)
    (by rw [hd7r, hd6r, hd5r, hd4r,
      hd3sp]; congr 1) (by vreg_norm) (halK 4 (by decide)) hmem7 hFall hF7 ?_
  intro d8 hd8r hmem8 hF8
  refine step_sw_buf (pc := 0x10a) (sz := 2) (rs2 := .x0) (rs1 := .x2) (off := 20)
    (base := sp80) (i := 5) (v := 0#32) (by decide) (by simp [hstkLen]) hsp80Fit (by decide)
    (by rw [hd8r, hd7r, hd6r, hd5r, hd4r,
      hd3sp]; congr 1) (by vreg_norm) (halK 5 (by decide)) hmem8 hFall hF8 ?_
  intro d9 hd9r hmem9 hF9
  refine step_sw_buf (pc := 0x10c) (sz := 2) (rs2 := .x0) (rs1 := .x2) (off := 24)
    (base := sp80) (i := 6) (v := 0#32) (by decide) (by simp [hstkLen]) hsp80Fit (by decide)
    (by rw [hd9r, hd8r, hd7r, hd6r, hd5r, hd4r,
      hd3sp]; congr 1) (by vreg_norm) (halK 6 (by decide)) hmem9 hFall hF9 ?_
  intro d10 hd10r hmem10 hF10
  refine step_sw_buf (pc := 0x10e) (sz := 2) (rs2 := .x0) (rs1 := .x2) (off := 28)
    (base := sp80) (i := 7) (v := 0#32) (by decide) (by simp [hstkLen]) hsp80Fit (by decide)
    (by rw [hd10r, hd9r, hd8r, hd7r, hd6r, hd5r, hd4r, hd3sp]; congr 1)
    (by vreg_norm) (halK 7 (by decide)) hmem10 hFall hF10 ?_
  intro d11 hd11r hmem11 hF11
  refine verifyStep_aluRun (pc := 0x110) (n := 2) (pcEnd := 0x114)
    (ops := [(0x110, .ADD .x10 .x0 .x11), (0x112, .ADD .x11 .x0 .x2)]) (by decide) ?_
  have hd11eq : d11.regs = execAluOp 0x0f8 d.regs (.ADDI .x2 .x2 (.int64 (-80))) := by
    rw [hd11r, hd10r, hd9r, hd8r, hd7r, hd6r, hd5r, hd4r, hd3r, hd2r, hd1r]
  refine hcont _ _ (by simp [hstkLen]) ?_ (by simp) (by simp) (by simp)
    (by dsimp only; rw [hd11eq]; vreg_norm; rw [hsp, bv32_sp80_sub, bv32_add_sub_cancel])
    (by dsimp only; rw [hd11eq]; vreg_norm; exact ha1)
    (by dsimp only; rw [hd11eq]; vreg_norm; rw [hsp, bv32_sp80_sub, bv32_add_sub_cancel])
    (by dsimp only; rw [hd11eq]; vreg_norm; exact ha2) hmem11 hF11
  apply List.ext_getElem (by simp [hstkLen])
  intro i hi _
  have hi8 : i < 8 := by simp [hstkLen] at hi; exact hi
  rw [List.getElem_take, List.getElem_replicate]
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> try omega
  all_goals simp

/-- Full specification of `fe_mul` (`0x0f8`): computes `montMul a b` modulo `p256` into `dst`,
supporting arbitrary aliasing among `dst`, `a`, `b` (disjoint from the 80-byte stack frame). -/
theorem fe_mul_spec {d : MachineData 32} {retPc : Nat}
    {sp dst a b : BitVec 32} {aWs bWs dstOld stkOld : List (BitVec 32)}
    {R : Mem 32 → Prop} {F : Mem 32 → Prop} {post : MachineState 32 → Prop}
    (haLen : aWs.length = 8) (hbLen : bWs.length = 8)
    (hdLen : dstOld.length = 8) (hstkLen : stkOld.length = 20)
    (hretEven : retPc % 2 = 0) (hretLt : retPc < 2 ^ 32)
    (hspGe : 80 ≤ sp.toNat) (hspAl : sp.toNat % 4 = 0)
    (hdAl : dst.toNat % 4 = 0) (hdFit : dst.toNat + 32 ≤ 2 ^ 32)
    (haAl : a.toNat % 4 = 0) (haFit : a.toNat + 32 ≤ 2 ^ 32)
    (hbAl : b.toNat % 4 = 0) (hbFit : b.toNat + 32 ≤ 2 ^ 32)
    (hdisjA : (sp - 80#32).toNat + 80 ≤ a.toNat ∨ a.toNat + 32 ≤ (sp - 80#32).toNat)
    (hdisjB : (sp - 80#32).toNat + 80 ≤ b.toNat ∨ b.toNat + 32 ≤ (sp - 80#32).toNat)
    (hFd : FramePreserved dst 8 F) (hFsp : FramePreserved (sp - 80#32) 20 F)
    (hra : d.regs.get .x1 = BitVec.ofNat 32 retPc) (hsp : d.regs.get .x2 = sp)
    (ha0 : d.regs.get .x10 = dst) (ha1 : d.regs.get .x11 = a) (ha2 : d.regs.get .x12 = b)
    (hHasA : MemHasWords d.dmem a aWs) (hHasB : MemHasWords d.dmem b bWs)
    (hmem : d.dmem =⋆ WordsAt (sp - 80#32) stkOld ⋆ (WordsAt dst dstOld ⋆ R))
    (hF : F d.dmem)
    (hpost : ∀ (d' : MachineData 32) (out stkNew : List (BitVec 32)),
      out.length = 8 → stkNew.length = 20 →
      evalWords32 out % p256 = montMul (evalWords32 aWs) (evalWords32 bWs) →
      d'.regs.get .x2 = sp → d'.regs.get .x10 = dst →
      (d'.dmem =⋆ WordsAt (sp - 80#32) stkNew ⋆ (WordsAt dst out ⋆ R)) →
      F d'.dmem → post ⟨d', Int64.ofNat retPc⟩) :
    Eventually verifyStep post ⟨d, Int64.ofNat 0x0f8⟩ := by
  let sp80 := sp - 80#32
  have hsp80Eq : sp80 = sp - 80#32 := rfl
  rw [← hsp80Eq] at hdisjA hdisjB hFsp hmem
  have hsp80Nat : sp80.toNat = sp.toNat - 80 := by
    simp only [sp80, BitVec.toNat_sub, show (80#32 : BitVec 32).toNat = 80 by decide]
    have := sp.isLt
    omega
  have hsp80Al : sp80.toNat % 4 = 0 := by omega
  have hsp80Fit : sp80.toNat + 80 ≤ 2 ^ 32 := by have := sp.isLt; omega
  have halK : ∀ k, k < 20 → isAligned .W32 (sp80 + BitVec.ofNat 32 (4 * k)) = true :=
    fun k hk => aligned_base_idx hsp80Al (by omega)
  let Fall : Mem 32 → Prop := fun dm => F dm ∧ MemHasWords dm a aWs ∧ MemHasWords dm b bWs
  have hFall : FramePreserved sp80 20 Fall :=
    framePreserved_and hFsp (framePreserved_and
      (framePreserved_hasWords (by omega) (by rw [haLen]; omega) (by rw [haLen]; exact hdisjA))
      (framePreserved_hasWords (by omega) (by rw [hbLen]; omega) (by rw [hbLen]; exact hdisjB)))
  let raV := BitVec.ofNat 32 retPc
  refine step_fe_mul_prologue (sp80 := sp80) (dst := dst) (a := a) (b := b) (raV := raV)
    hstkLen hsp80Al hsp80Fit hra (by rw [hsp, bv32_sp80_add]) ha0 ha1 ha2
    hmem hFall ⟨hF, hHasA, hHasB⟩ ?_
  intro dp0 stkA hstkALen hstkA_take hstkA16 hstkA17 hstkA18 hsp0 ha0_0 hx11_0 hx12_0 hmem0 hFall0
  have hHasA0 : MemHasWords dp0.dmem a (aWs.take 4) := by
    have h := memHasWords_slice hFall0.2.1 (by rw [haLen]; decide) (off := 0) (len := 4) (by omega)
    simpa [List.drop_zero] using h
  have hmemP1 : dp0.dmem =⋆ WordsAt sp80 (stkA.take 8) ⋆
      (WordsAt (sp80 + 32#32) (stkA.drop 8) ⋆ (WordsAt dst dstOld ⋆ R)) := by
    have hsp := WordsAt_append sp80 (stkA.take 8) (stkA.drop 8) (by simp [hstkALen])
    rw [List.take_append_drop, List.length_take_of_le (by omega : 8 ≤ stkA.length)] at hsp
    rw [hsp, Std.ExtHashMap.sep_assoc] at hmem0
    exact hmem0
  have hFp1 : FramePreserved sp80 8 Fall := by
    have h := framePreserved_sub hFall (off := 0) (len := 8) (by decide) (by omega)
    simpa [show sp80 + BitVec.ofNat 32 (4 * 0) = sp80 by simp] using h
  refine lmul_pass_spec (aPtr := a) (bPtr := b) (tPtr := sp80)
    (a4 := aWs.take 4) (b8 := bWs) (t8 := stkA.take 8)
    (Rest := WordsAt (sp80 + 32#32) (stkA.drop 8) ⋆ (WordsAt dst dstOld ⋆ R)) (Fp := Fall)
    (by simp [haLen]) hbLen (by simp [hstkALen])
    haAl (by omega) hbAl hbFit hsp80Al (by omega) (by rcases hdisjB with h | h <;> omega)
    ha0_0 hx11_0 hx12_0 hHasA0 hFall0.2.2 hmemP1 hFp1 hFall0 ?_
  intro dp1 t1 w8 w9 w10 w11 ht1Len hP1Eq hspP1 hx11P1 hx12P1 hw8 hw9 hw10 hw11 hmemP1' hFallP1
  rw [hstkA_take, evalWords32_replicate_zero, Nat.zero_add] at hP1Eq
  have hspP1Eq : dp1.regs.get .x2 = sp80 := by rw [hspP1, hsp0]
  have hmemP1Re : dp1.dmem =⋆ WordsAt sp80 (t1 ++ stkA.drop 8) ⋆ (WordsAt dst dstOld ⋆ R) := by
    have hsp := WordsAt_append sp80 t1 (stkA.drop 8) (by simp [ht1Len, hstkALen])
    rw [ht1Len] at hsp
    rw [← Std.ExtHashMap.sep_assoc, ← hsp] at hmemP1'
    exact hmemP1'
  let stkB := t1 ++ stkA.drop 8
  have hstkBLen : stkB.length = 20 := by simp [stkB, ht1Len, hstkALen]
  refine verifyStep_aluRun (pc := 0x300) (n := 2) (pcEnd := 0x308)
    (ops := [(0x300, .SUB .x13 .x11 .x2), (0x304, .ADDI .x13 .x13 (.int64 (-32)))]) (by decide) ?_
  refine verifyStep_beq (pc := 0x308) (sz := 4) (tgt := 0x324) (rs1 := .x13) (rs2 := .x0)
    (off := 28) (by decide) (by decide) (by decide) (by decide) ?_
  have hcondP1 : ¬ ((applyAluRun dp1.regs [(0x300, .SUB .x13 .x11 .x2),
      (0x304, .ADDI .x13 .x13 (.int64 (-32)))]).get .x13 =
      (applyAluRun dp1.regs [(0x300, .SUB .x13 .x11 .x2),
      (0x304, .ADDI .x13 .x13 (.int64 (-32)))]).get .x0) := by
    vreg_norm
    rw [hx11P1, hspP1Eq, bv32_sub_cancel_add]
    decide
  rw [ite_eq_right hcondP1]
  refine step_sw_buf (pc := 0x30c) (sz := 2) (rs2 := .x5) (rs1 := .x2) (off := 32)
    (base := sp80) (ws := stkB) (i := 8) (v := w8) (by decide) hstkBLen hsp80Fit (by decide)
    (by vreg_norm; rw [hspP1Eq]; congr 1)
    (by vreg_norm; exact hw8) (halK 8 (by decide)) hmemP1Re hFall hFallP1 ?_
  intro ds1 hds1r hmem12 hFall12
  refine step_sw_buf (pc := 0x30e) (sz := 2) (rs2 := .x6) (rs1 := .x2) (off := 36)
    (base := sp80) (i := 9) (v := w9) (by decide) (by simp [hstkBLen]) hsp80Fit (by decide)
    (by rw [hds1r]; vreg_norm; rw [hspP1Eq]; congr 1)
    (by rw [hds1r]; vreg_norm; exact hw9) (halK 9 (by decide)) hmem12 hFall hFall12 ?_
  intro ds2 hds2r hmem13 hFall13
  refine step_sw_buf (pc := 0x310) (sz := 2) (rs2 := .x7) (rs1 := .x2) (off := 40)
    (base := sp80) (i := 10) (v := w10) (by decide) (by simp [hstkBLen]) hsp80Fit (by decide)
    (by rw [hds2r, hds1r]; vreg_norm; rw [hspP1Eq]; congr 1)
    (by rw [hds2r, hds1r]; vreg_norm; exact hw10) (halK 10 (by decide)) hmem13 hFall hFall13 ?_
  intro ds3 hds3r hmem14 hFall14
  refine step_sw_buf (pc := 0x312) (sz := 2) (rs2 := .x26) (rs1 := .x2) (off := 44)
    (base := sp80) (i := 11) (v := w11) (by decide) (by simp [hstkBLen]) hsp80Fit (by decide)
    (by rw [hds3r, hds2r, hds1r]; vreg_norm; rw [hspP1Eq]; congr 1)
    (by rw [hds3r, hds2r,
      hds1r]; vreg_norm; exact hw11) (halK 11 (by decide)) hmem14 hFall hFall14 ?_
  intro ds4 hds4r hmem15 hFall15
  let stkC := (((stkB.set 8 w8).set 9 w9).set 10 w10).set 11 w11
  have hstkCLen : stkC.length = 20 := by simp [stkC, hstkBLen]
  have hds4sp : ds4.regs.get .x2 = sp80 := by
    rw [hds4r, hds3r, hds2r, hds1r]; vreg_norm; exact hspP1Eq
  have hds4x12 : ds4.regs.get .x12 = b + 16#32 := by
    rw [hds4r, hds3r, hds2r, hds1r]; vreg_norm; exact hx12P1
  have hstkC18 : stkC[18]'(by omega) = a := by
    simp only [stkC, List.getElem_set_ne (by omega : 11 ≠ 18),
      List.getElem_set_ne (by omega : 10 ≠ 18), List.getElem_set_ne (by omega : 9 ≠ 18),
      List.getElem_set_ne (by omega : 8 ≠ 18), stkB,
      List.getElem_append_right (by omega : t1.length ≤ 18), List.getElem_drop, ht1Len]
    exact hstkA18
  refine verifyStep_lw (pc := 0x314) (sz := 2) (rd := .x10) (rs1 := .x2) (off := 72) (v := a)
    (by decide)
    (by rw [hds4sp, show (72 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * 18) by decide]
        have h := memHasWords_idx (memHasWords_of_sep hmem15 (by rw [hstkCLen]; decide))
          (by rw [hstkCLen]; decide) (by omega : 18 < stkC.length)
        rwa [hstkC18] at h)
    (by rw [hds4sp, show (72 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * 18) by decide]
        exact halK 18 (by decide)) ?_
  refine verifyStep_aluRun (pc := 0x316) (n := 3) (pcEnd := 0x320)
    (ops := [(0x316, .ADDI .x10 .x10 (.int64 16)), (0x318, .ADDI .x12 .x12 (.int64 (-16))),
      (0x31c, .ADDI .x11 .x2 (.int64 16))]) (by decide) ?_
  refine verifyStep_jal (pc := 0x320) (sz := 4) (tgt := 0x114) (rd := .x0) (off := -524)
    (by decide) (by decide) (by decide) (by decide) ?_
  have hHasA1 : MemHasWords ds4.dmem (a + 16#32) (aWs.drop 4) := by
    have h := memHasWords_slice hFall15.2.1 (by rw [haLen]; decide) (off := 4) (len := 4) (by omega)
    have htake : (aWs.drop 4).take 4 = aWs.drop 4 := List.take_of_length_le (by simp [haLen])
    simpa [htake] using h
  have ha16Nat : (a + 16#32).toNat = a.toNat + 16 := by
    simp only [BitVec.toNat_add, show (16#32 : BitVec 32).toNat = 16 by decide]; omega
  have hsp16Nat : (sp80 + 16#32).toNat = sp80.toNat + 16 := by
    simp only [BitVec.toNat_add, show (16#32 : BitVec 32).toNat = 16 by decide]; omega
  have hmemP2 : ds4.dmem =⋆ WordsAt (sp80 + 16#32) ((stkC.drop 4).take 8) ⋆
      ((WordsAt sp80 (stkC.take 4) ⋆ WordsAt (sp80 + 48#32) (stkC.drop 12)) ⋆
        (WordsAt dst dstOld ⋆ R)) := by
    have hsl := wordsAt_slice_sep (base := sp80) (ws := stkC) (off := 4) (len := 8)
      (by omega) (by rw [hstkCLen]; decide)
    rw [hsl, Std.ExtHashMap.sep_assoc] at hmem15
    exact hmem15
  have hFp2 : FramePreserved (sp80 + 16#32) 8 Fall :=
    framePreserved_sub hFall (off := 4) (len := 8) (by decide) (by omega)
  have h16eq : (16 : Int64).toBitVec.setWidth 32 = 16#32 := by decide
  have hm16eq : (-16 : Int64).toBitVec.setWidth 32 = -16#32 := by decide
  refine lmul_pass_spec (aPtr := a + 16#32) (bPtr := b) (tPtr := sp80 + 16#32)
    (a4 := aWs.drop 4) (b8 := bWs) (t8 := (stkC.drop 4).take 8)
    (Rest := (WordsAt sp80 (stkC.take 4) ⋆ WordsAt (sp80 + 48#32) (stkC.drop 12)) ⋆
      (WordsAt dst dstOld ⋆ R)) (Fp := Fall)
    (by simp [haLen]) hbLen (by simp [hstkCLen])
    (by omega) (by omega) hbAl hbFit (by omega) (by omega)
    (by rw [hsp16Nat]; rcases hdisjB with h | h <;> omega)
    (by vreg_norm; rw [h16eq]) (by vreg_norm; rw [hds4sp, h16eq])
    (by vreg_norm; rw [hds4x12, hm16eq, BitVec.add_assoc,
      show (16#32 : BitVec 32) + -16#32 = 0#32 by decide, BitVec.add_zero])
    hHasA1 hFall15.2.2 hmemP2 hFp2 hFall15 ?_
  intro dp2 t2 t12 t13 t14 t15 ht2Len hP2Eq hspP2 hx11P2 _ ht12 ht13 ht14 ht15 hmemP2' hFallP2
  have hmemP2Re : dp2.dmem =⋆ WordsAt sp80 (replaceSlice stkC 4 8 t2) ⋆
      (WordsAt dst dstOld ⋆ R) := by
    have hrj := wordsAt_rejoin_sep (base := sp80) (ws := stkC) (sub := t2) (off := 4) (len := 8)
      (by omega) ht2Len (by rw [hstkCLen]; decide)
    rw [← Std.ExtHashMap.sep_assoc, hrj] at hmemP2'
    exact hmemP2'
  let stkD := replaceSlice stkC 4 8 t2
  have hstkDLen : stkD.length = 20 := by
    rw [show stkD = replaceSlice stkC 4 8 t2 from rfl,
      replaceSlice_length (ws := stkC) (off := 4) (len := 8) (by omega) ht2Len, hstkCLen]
  have hspP2Eq : dp2.regs.get .x2 = sp80 := by rw [hspP2]; vreg_norm; exact hds4sp
  refine verifyStep_aluRun (pc := 0x300) (n := 2) (pcEnd := 0x308)
    (ops := [(0x300, .SUB .x13 .x11 .x2), (0x304, .ADDI .x13 .x13 (.int64 (-32)))]) (by decide) ?_
  refine verifyStep_beq (pc := 0x308) (sz := 4) (tgt := 0x324) (rs1 := .x13) (rs2 := .x0)
    (off := 28) (by decide) (by decide) (by decide) (by decide) ?_
  have hcondP2 : (applyAluRun dp2.regs [(0x300, .SUB .x13 .x11 .x2),
      (0x304, .ADDI .x13 .x13 (.int64 (-32)))]).get .x13 =
      (applyAluRun dp2.regs [(0x300, .SUB .x13 .x11 .x2),
      (0x304, .ADDI .x13 .x13 (.int64 (-32)))]).get .x0 := by
    vreg_norm
    rw [hx11P2, hspP2Eq, BitVec.add_assoc, show (16#32 : BitVec 32) + 16#32 = 32#32 by decide,
      bv32_sub_cancel_add]
    decide
  rw [ite_eq_left hcondP2]
  refine step_sw_buf (pc := 0x324) (sz := 2) (rs2 := .x5) (rs1 := .x2) (off := 48)
    (base := sp80) (ws := stkD) (i := 12) (v := t12) (by decide) hstkDLen hsp80Fit (by decide)
    (by vreg_norm; rw [hspP2Eq]; congr 1)
    (by vreg_norm; exact ht12) (halK 12 (by decide)) hmemP2Re hFsp hFallP2.1 ?_
  intro dt1 hdt1r hmem16 hF16
  refine step_sw_buf (pc := 0x326) (sz := 2) (rs2 := .x6) (rs1 := .x2) (off := 52)
    (base := sp80) (i := 13) (v := t13) (by decide) (by simp [hstkDLen]) hsp80Fit (by decide)
    (by rw [hdt1r]; vreg_norm; rw [hspP2Eq]; congr 1)
    (by rw [hdt1r]; vreg_norm; exact ht13) (halK 13 (by decide)) hmem16 hFsp hF16 ?_
  intro dt2 hdt2r hmem17 hF17
  refine step_sw_buf (pc := 0x328) (sz := 2) (rs2 := .x7) (rs1 := .x2) (off := 56)
    (base := sp80) (i := 14) (v := t14) (by decide) (by simp [hstkDLen]) hsp80Fit (by decide)
    (by rw [hdt2r, hdt1r]; vreg_norm; rw [hspP2Eq]; congr 1)
    (by rw [hdt2r, hdt1r]; vreg_norm; exact ht14) (halK 14 (by decide)) hmem17 hFsp hF17 ?_
  intro dt3 hdt3r hmem18 hF18
  refine verifyStep_alu (pc := 0x32a) (sz := 2) (op := .ADD .x7 .x0 .x26) (by decide) rfl ?_
  let stkE := ((stkD.set 12 t12).set 13 t13).set 14 t14
  have hstkELen : stkE.length = 20 := by simp [stkE, hstkDLen]
  rcases t1 with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | ⟨p6, _ | ⟨p7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp at ht1Len; done)
  rcases t2 with _ | ⟨q4, _ | ⟨q5, _ | ⟨q6, _ | ⟨q7, _ | ⟨q8, _ | ⟨q9, _ | ⟨q10, _ | ⟨q11,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp at ht2Len; done)
  have hstkC_mid : (stkC.drop 4).take 8 = [p4, p5, p6, p7, w8, w9, w10, w11] := by
    apply List.ext_getElem (by simp [hstkCLen])
    intro i hi _
    have hi8 : i < 8 := by simp [hstkCLen] at hi; exact hi
    rw [List.getElem_take, List.getElem_drop]
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> try omega
    all_goals simp [stkC, stkB]
  have hstkE_eq : stkE = [p0, p1, p2, p3, q4, q5, q6, q7, q8, q9, q10, q11, t12, t13, t14] ++
      stkE.drop 15 := by
    apply List.ext_getElem (by simp [hstkELen])
    intro i hi _
    have hi20 : i < 20 := by omega
    by_cases h15 : i < 15
    · rw [List.getElem_append_left (by simp; omega)]
      rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> try omega
      all_goals simp [stkE, stkD, replaceSlice, stkC, stkB]
    · rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
      simp [show 15 + (i - 15) = i by omega]
  have hstkHiLen : (stkE.drop 15).length = 5 := by simp [hstkELen]
  have hstkHiRa : (stkE.drop 15)[1]'(by omega) = raV := by
    rw [List.getElem_drop]
    change stkE[16]'(by omega) = raV
    simp [stkE, stkD, replaceSlice, stkC, stkB, hstkA16]
  have hstkHiDst : (stkE.drop 15)[2]'(by omega) = dst := by
    rw [List.getElem_drop]
    change stkE[17]'(by omega) = dst
    simp [stkE, stkD, replaceSlice, stkC, stkB, hstkA17]
  have hAB : evalWords32 [p0, p1, p2, p3, q4, q5, q6, q7, q8, q9, q10, q11, t12, t13, t14, t15] =
      evalWords32 aWs * evalWords32 bWs := by
    have hP1Split : evalWords32 [p0, p1, p2, p3] +
        2 ^ 128 * evalWords32 [p4, p5, p6, p7, w8, w9, w10, w11] =
        evalWords32 (aWs.take 4) * evalWords32 bWs := by
      have h1 : evalWords32 [p0, p1, p2, p3, p4, p5, p6, p7] =
          evalWords32 [p0, p1, p2, p3] + 2 ^ 128 * evalWords32 [p4, p5, p6, p7] := by
        have h := evalWords32_append [p0, p1, p2, p3] [p4, p5, p6, p7]
        rw [show ([p0, p1, p2, p3] : List (BitVec 32)).length = 4 from rfl,
          show 32 * 4 = 128 from rfl] at h
        exact h
      have h2 : evalWords32 [p4, p5, p6, p7, w8, w9, w10, w11] =
          evalWords32 [p4, p5, p6, p7] + 2 ^ 128 * evalWords32 [w8, w9, w10, w11] := by
        have h := evalWords32_append [p4, p5, p6, p7] [w8, w9, w10, w11]
        rw [show ([p4, p5, p6, p7] : List (BitVec 32)).length = 4 from rfl,
          show 32 * 4 = 128 from rfl] at h
        exact h
      rw [h2, Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_add, show 128 + 128 = 256 from rfl,
        Nat.mul_comm (2 ^ 256), ← Nat.add_assoc, ← h1]
      exact hP1Eq
    have hP2Split : evalWords32 [q4, q5, q6, q7, q8, q9, q10, q11, t12, t13, t14, t15] =
        evalWords32 [p4, p5, p6, p7, w8, w9, w10, w11] +
        evalWords32 (aWs.drop 4) * evalWords32 bWs := by
      have h := evalWords32_append [q4, q5, q6, q7, q8, q9, q10, q11] [t12, t13, t14, t15]
      rw [show ([q4, q5, q6, q7, q8, q9, q10, q11] : List (BitVec 32)).length = 8 from rfl,
        show 32 * 8 = 256 from rfl, Nat.mul_comm (2 ^ 256)] at h
      rw [hstkC_mid] at hP2Eq
      exact h.trans hP2Eq
    have hFull : evalWords32 [p0, p1, p2, p3, q4, q5, q6, q7, q8, q9, q10, q11, t12, t13, t14,
      t15] =
        evalWords32 [p0, p1, p2, p3] +
        2 ^ 128 * evalWords32 [q4, q5, q6, q7, q8, q9, q10, q11, t12, t13, t14, t15] := by
      have h := evalWords32_append [p0, p1, p2, p3]
        [q4, q5, q6, q7, q8, q9, q10, q11, t12, t13, t14, t15]
      rw [show ([p0, p1, p2, p3] : List (BitVec 32)).length = 4 from rfl,
        show 32 * 4 = 128 from rfl] at h
      exact h
    have hAsplit : evalWords32 aWs =
        evalWords32 (aWs.take 4) + 2 ^ 128 * evalWords32 (aWs.drop 4) := by
      have h := evalWords32_append (aWs.take 4) (aWs.drop 4)
      rw [List.take_append_drop, List.length_take_of_le (by omega : 4 ≤ aWs.length),
        show 32 * 4 = 128 from rfl] at h
      exact h
    rw [hFull, hAsplit]
    exact fe_mul_2pass_algebra _ _ _ _ _ _ hP1Split hP2Split
  change (WordsAt sp80 stkE ⋆ (WordsAt dst dstOld ⋆ R)) dt3.dmem at hmem18
  rw [hstkE_eq] at hmem18
  refine mont_red8_lazy_spec (A := evalWords32 aWs) (B := evalWords32 bWs)
    hdLen hstkHiLen (evalWords32_8_lt haLen) (evalWords32_8_lt hbLen) hAB hretEven hretLt
    hsp80Al hsp80Fit hdAl hdFit hFd
    (by vreg_norm; rw [hdt3r, hdt2r, hdt1r]; vreg_norm; exact hspP2Eq)
    (by vreg_norm; rw [hdt3r, hdt2r, hdt1r]; vreg_norm; exact ht15)
    hstkHiRa hstkHiDst hmem18 hF18 ?_
  intro d' out hoLen houtEq hsp' ha0' hmem' hF'
  exact hpost d' out _ hoLen (by simp [hstkHiLen]) houtEq (by rw [hsp', bv32_sp80_add])
    ha0' hmem' hF'

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio
