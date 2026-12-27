/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.FusedSqr
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.StepEngine

/-!
# Core 3 Fused 2-Row Split-Multiply & 3-Way Merge (`X25519_4Bio.SplitMulLo2`)

Zero-Kraken-TCB `CoreIoExec` proof of Core 3's `fe_mul_lo2_3way` (`0x0578 -> 0x07e4 -> ret`),
tail-chained directly from `FusedSqr.c3_fe_sqr_stream_t_exec`:
- Reads `t[0..1]` from `0..4(a0)` (`88..92(sp)` = `32..36(caller_sp)`) and `x1[0..7]` from
  `120..148(sp)` (`64..92(caller_sp)`),
- Pops 11 words `rMid` from FIFO 1 (`x17`, Core 2) and 11 words `rHi` from FIFO 3 (`x19`, Core 0),
- Computes exact `mulLo2Merge16 x1 t0 t1 rMid rHi` and falls through into `c3_reduce512_exec`,
  writing `reduce512_8 (mulLo2Merge16 x1 t0 t1 rMid rHi)` to `56(sp) = 0(caller_sp)` (`z3'`)!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (readWords imemAgreeOutside imemAgreeOutside_writeWord readWords_eq_of_agreeOutside
   getSReg setSReg bv32_add_carry_eq)

@[expose] public section

/-! ## 1. Pure IO Trace Builder & Uniform-PC Lemma -/

/-- Helper trace blocks for `c3MulLo2Tr` (keeps `c3MulLo2Tr_pcs` instant). -/
def lo2W2Tr (pc : Nat) : List (BitVec 32 × BioIoOp) :=
  purePcs ([0, 2, 6, 10, 14, 18, 20, 22, 26, 30, 32, 34, 38, 40].map
    (fun d => BitVec.ofNat 32 (pc + d)))

def lo2M1Tr (pc : Nat) (m : BitVec 32) : List (BitVec 32 × BioIoOp) :=
  [(BitVec.ofNat 32 pc, .fifoPop 1 m)] ++
  purePcs ([2, 4, 8, 10, 12, 16].map (fun d => BitVec.ofNat 32 (pc + d)))

def lo2M2Tr (pc : Nat) (m h : BitVec 32) (lastOff : Nat) : List (BitVec 32 × BioIoOp) :=
  [(BitVec.ofNat 32 pc, .fifoPop 1 m)] ++
  purePcs ([2, 4].map (fun d => BitVec.ofNat 32 (pc + d))) ++
  [(BitVec.ofNat 32 (pc + 8), .fifoPop 3 h)] ++
  purePcs ([10, 12, 16, 18, 20, 24, lastOff].map (fun d => BitVec.ofNat 32 (pc + d)))

def lo2HiTr (pc : Nat) (m h : BitVec 32) : List (BitVec 32 × BioIoOp) :=
  [(BitVec.ofNat 32 pc, .fifoPop 1 m), (BitVec.ofNat 32 (pc + 2), .fifoPop 3 h)] ++
  purePcs ([4, 8, 12, 14, 16, 20].map (fun d => BitVec.ofNat 32 (pc + d)))

/-- Exact IO trace of Core 3 `fe_mul_lo2_3way` (`0x0578..0x07e2`) + `c3Reduce512Tr`. -/
def c3MulLo2Tr (rMid rHi : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  match rMid, rHi with
  | [m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10],
    [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10] =>
    purePcs ([0x0578, 0x057a, 0x057c, 0x057e, 0x0580, 0x0584, 0x0588, 0x058c, 0x0590, 0x0592,
      0x0594, 0x0598].map (BitVec.ofNat 32)) ++
    lo2W2Tr 0x059a ++ [(0x05c4#32, .pure)] ++
    lo2W2Tr 0x05c6 ++ [(0x05f0#32, .fifoPop 1 m0)] ++ purePcs [0x05f2#32, 0x05f4#32, 0x05f8#32] ++
    lo2W2Tr 0x05fa ++ lo2M1Tr 0x0624 m1 ++
    lo2W2Tr 0x0636 ++ lo2M1Tr 0x0660 m2 ++
    lo2W2Tr 0x0672 ++ lo2M2Tr 0x069c m3 h0 28 ++
    lo2W2Tr 0x06ba ++ lo2M2Tr 0x06e4 m4 h1 28 ++
    lo2W2Tr 0x0702 ++ lo2M2Tr 0x072c m5 h2 26 ++
    lo2M2Tr 0x0748 m6 h3 26 ++
    lo2M2Tr 0x0764 m7 h4 26 ++
    lo2HiTr 0x0780 m8 h5 ++
    lo2HiTr 0x0798 m9 h6 ++
    [(0x07b0#32, .fifoPop 1 m10), (0x07b2#32, .fifoPop 3 h7)] ++
    purePcs ([0x07b4, 0x07b8, 0x07bc, 0x07c0, 0x07c4].map (BitVec.ofNat 32)) ++
    [(0x07c8#32, .fifoPop 3 h8), (0x07ca#32, .pure), (0x07cc#32, .pure),
     (0x07d0#32, .fifoPop 3 h9), (0x07d2#32, .pure), (0x07d4#32, .pure),
     (0x07d8#32, .fifoPop 3 h10), (0x07da#32, .pure), (0x07dc#32, .pure),
     (0x07de#32, .pure), (0x07e0#32, .pure), (0x07e2#32, .pure)] ++
    c3Reduce512Tr
  | _, _ => []

theorem c3MulLo2Tr_pcs (rMid rHi : List (BitVec 32))
    (hm : rMid.length = 11) (hh : rHi.length = 11) :
    (c3MulLo2Tr rMid rHi).map Prod.fst =
      (c3MulLo2Tr (List.replicate 11 0#32) (List.replicate 11 0#32)).map Prod.fst := by
  have lo2M1Tr_pcs : ∀ (pc : Nat) (m : BitVec 32),
      (lo2M1Tr pc m).map Prod.fst = (lo2M1Tr pc 0#32).map Prod.fst := fun _ _ => by
    simp only [lo2M1Tr, List.map_append, List.map_cons, List.map_nil]
  have lo2M2Tr_pcs : ∀ (pc : Nat) (m h : BitVec 32) (lastOff : Nat),
      (lo2M2Tr pc m h lastOff).map Prod.fst = (lo2M2Tr pc 0#32 0#32 lastOff).map Prod.fst :=
    fun _ _ _ _ => by simp only [lo2M2Tr, List.map_append, List.map_cons, List.map_nil]
  have lo2HiTr_pcs : ∀ (pc : Nat) (m h : BitVec 32),
      (lo2HiTr pc m h).map Prod.fst = (lo2HiTr pc 0#32 0#32).map Prod.fst := fun _ _ _ => by
    simp only [lo2HiTr, List.map_append, List.map_cons, List.map_nil]
  have lo2M0Tr_pcs : ∀ (m : BitVec 32),
      ([(0x05f0#32, BioIoOp.fifoPop 1 m)]).map Prod.fst =
        ([(0x05f0#32, BioIoOp.fifoPop 1 0#32)]).map Prod.fst := fun _ => rfl
  have lo2Tail1Tr_pcs : ∀ (m10 h7 : BitVec 32),
      ([(0x07b0#32, BioIoOp.fifoPop 1 m10), (0x07b2#32, BioIoOp.fifoPop 3 h7)]).map Prod.fst =
        ([(0x07b0#32, BioIoOp.fifoPop 1 0#32), (0x07b2#32, BioIoOp.fifoPop 3 0#32)]).map Prod.fst :=
    fun _ _ => rfl
  have lo2Tail2Tr_pcs : ∀ (h8 h9 h10 : BitVec 32),
      ([(0x07c8#32, BioIoOp.fifoPop 3 h8), (0x07ca#32, .pure), (0x07cc#32, .pure),
        (0x07d0#32, .fifoPop 3 h9), (0x07d2#32, .pure), (0x07d4#32, .pure),
        (0x07d8#32, .fifoPop 3 h10), (0x07da#32, .pure), (0x07dc#32, .pure),
        (0x07de#32, .pure), (0x07e0#32, .pure), (0x07e2#32, .pure)]).map Prod.fst =
      ([(0x07c8#32, BioIoOp.fifoPop 3 0#32), (0x07ca#32, .pure), (0x07cc#32, .pure),
        (0x07d0#32, .fifoPop 3 0#32), (0x07d2#32, .pure), (0x07d4#32, .pure),
        (0x07d8#32, .fifoPop 3 0#32), (0x07da#32, .pure), (0x07dc#32, .pure),
        (0x07de#32, .pure), (0x07e0#32, .pure), (0x07e2#32, .pure)]).map Prod.fst :=
    fun _ _ _ => rfl
  match rMid, hm, rHi, hh with
  | [_, _, _, _, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _, _, _, _], _ =>
    dsimp only [c3MulLo2Tr, List.replicate]
    simp only [List.map_append]
    rw [lo2M0Tr_pcs, lo2M1Tr_pcs 0x0624, lo2M1Tr_pcs 0x0660, lo2M2Tr_pcs 0x069c,
      lo2M2Tr_pcs 0x06e4, lo2M2Tr_pcs 0x072c, lo2M2Tr_pcs 0x0748, lo2M2Tr_pcs 0x0764,
      lo2HiTr_pcs 0x0780, lo2HiTr_pcs 0x0798, lo2Tail1Tr_pcs, lo2Tail2Tr_pcs]

end

/-! ## 2. Arithmetic & Address Helpers -/

private theorem bv32_add_ofNat_l2 (a b : Nat) :
    BitVec.ofNat 32 a + BitVec.ofNat 32 b = BitVec.ofNat 32 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add]

private theorem isCoreStackAddr_ofs_l2 (base : BitVec 32) (ofs : Nat)
    (hlo : coreStackBase 3 ≤ base.toNat) (hhi : base.toNat + ofs + 4 ≤ 0x1000)
    (hal : base.toNat % 4 = 0) (hofs : ofs % 4 = 0) :
    isCoreStackAddr 3 (base + BitVec.ofNat 32 ofs) := by
  have htoNat : (base + BitVec.ofNat 32 ofs).toNat = base.toNat + ofs := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have : ofs % 2 ^ 32 = ofs := Nat.mod_eq_of_lt (by omega)
    rw [this]
    exact Nat.mod_eq_of_lt (by omega)
  exact ⟨by omega, by omega, by omega⟩

private theorem isLocalWordAddr_ofs_l2 (base : BitVec 32) (ofs : Nat)
    (hhi : base.toNat + ofs + 4 ≤ 0x1000) (hal : base.toNat % 4 = 0) (hofs : ofs % 4 = 0) :
    isLocalWordAddr (base + BitVec.ofNat 32 ofs) := by
  have htoNat : (base + BitVec.ofNat 32 ofs).toNat = base.toNat + ofs := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have : ofs % 2 ^ 32 = ofs := Nat.mod_eq_of_lt (by omega)
    rw [this]
    exact Nat.mod_eq_of_lt (by omega)
  exact ⟨by omega, by omega⟩

private theorem bv32_idx_ofs_l2 (base : BitVec 32) (k : Nat)
    (hhi : base.toNat + 4 * k + 4 ≤ 0x1000) (hal : base.toNat % 4 = 0) :
    ((base + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10).toNat = base.toNat / 4 + k := by
  have htoNat : (base + BitVec.ofNat 32 (4 * k)).toNat = base.toNat + 4 * k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have : (4 * k) % 2 ^ 32 = 4 * k := Nat.mod_eq_of_lt (by omega)
    rw [this]
    exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.extractLsb'_toNat, htoNat, Nat.shiftRight_eq_div_pow]
  have : (base.toNat + 4 * k) / 4 < 1024 := by omega
  rw [Nat.mod_eq_of_lt this]
  omega

private theorem bv32W2Step_comm (t0 t1 xk w0 w1 : BitVec 32) :
    let out := t0 * xk + w0
    let w1' := w1 + t1 * xk
    let c0 : BitVec 32 := if out.ult w0 then 1#32 else 0#32
    let k1 : BitVec 32 := if w1'.ult (t1 * xk) then 1#32 else 0#32
    let ra := bv32Mulhu t0 xk + c0
    let u0 := w1' + ra
    let k2 : BitVec 32 := if u0.ult ra then 1#32 else 0#32
    let u1 := k2 + bv32Mulhu t1 xk + k1
    bv32W2Step t0 t1 xk w0 w1 = (out, u0, u1) := by
  dsimp only [bv32W2Step]
  have h0 := bv32WmacPP_exact t0 xk 0#32 w0
  rcases hp0 : bv32WmacPP t0 xk 0#32 w0 with ⟨out0, c0v⟩
  rw [hp0] at h0; dsimp only at h0
  have h1 := bv32WmacPP_exact t1 xk w1 c0v
  rcases hp1 : bv32WmacPP t1 xk w1 c0v with ⟨u0v, u1v⟩
  rw [hp1] at h1; dsimp only at h1
  let out := t0 * xk + w0
  let w1' := w1 + t1 * xk
  let c0 : BitVec 32 := if out.ult w0 then 1#32 else 0#32
  let k1 : BitVec 32 := if w1'.ult (t1 * xk) then 1#32 else 0#32
  let ra := bv32Mulhu t0 xk + c0
  let u0 := w1' + ra
  let k2 : BitVec 32 := if u0.ult ra then 1#32 else 0#32
  have hm0 := bv32Mulhu_exact t0 xk
  have hm1 := bv32Mulhu_exact t1 xk
  have ha0 : out.toNat + 2 ^ 32 * (if out.ult w0 then 1 else 0) = (t0 * xk).toNat + w0.toNat :=
    bv32_add_carry_eq (t0 * xk) w0
  have ha1 : w1'.toNat + 2 ^ 32 * (if w1'.ult (t1 * xk) then 1 else 0) = w1.toNat + (t1 *
    xk).toNat :=
    bv32_add_carry_eq w1 (t1 * xk)
  have ha2 : u0.toNat + 2 ^ 32 * (if u0.ult ra then 1 else 0) = w1'.toNat + ra.toNat :=
    bv32_add_carry_eq w1' ra
  have hcb : ∀ b : Bool, (if b then (1#32 : BitVec 32) else 0#32).toNat = if b then 1 else 0 :=
    fun b => by cases b <;> rfl
  have hb0 : c0.toNat = if out.ult w0 then 1 else 0 := hcb _
  have hb1 : k1.toNat = if w1'.ult (t1 * xk) then 1 else 0 := hcb _
  have hb2 : k2.toNat = if u0.ult ra then 1 else 0 := hcb _
  have houtEq : out0 = out := by
    apply BitVec.eq_of_toNat_eq
    have : (0#32 : BitVec 32).toNat = 0 := rfl
    have := out0.isLt; have := out.isLt; omega
  have hc0Eq : c0v = ra := by
    apply BitVec.eq_of_toNat_eq
    have : out0.toNat = out.toNat := congrArg BitVec.toNat houtEq
    have : (0#32 : BitVec 32).toNat = 0 := rfl
    have := c0v.isLt; have := (bv32Mulhu t0 xk).isLt
    have hra : ra.toNat = ((bv32Mulhu t0 xk).toNat + c0.toNat) % 2 ^ 32 := BitVec.toNat_add _ _
    omega
  have hc0Nat : c0v.toNat = ra.toNat := congrArg BitVec.toNat hc0Eq
  have hu0Eq : u0v = u0 := by
    apply BitVec.eq_of_toNat_eq
    have := u0v.isLt; have := u0.isLt; omega
  have hu1Eq : u1v = k2 + bv32Mulhu t1 xk + k1 := by
    apply BitVec.eq_of_toNat_eq
    have : u0v.toNat = u0.toNat := congrArg BitVec.toNat hu0Eq
    have := u1v.isLt; have := (bv32Mulhu t1 xk).isLt
    have hsum : (k2 + bv32Mulhu t1 xk + k1).toNat =
        ((k2.toNat + (bv32Mulhu t1 xk).toNat) % 2 ^ 32 + k1.toNat) % 2 ^ 32 := by
      simp only [BitVec.toNat_add]
    omega
  change (out0, u0v, u1v) = (out, u0, k2 + bv32Mulhu t1 xk + k1)
  rw [houtEq, hu0Eq, hu1Eq]

private theorem bv32W2Step_z0 (t0 t1 x0 : BitVec 32) :
    bv32W2Step t0 t1 x0 0#32 0#32 =
      (t0 * x0, t1 * x0 + bv32Mulhu t0 x0,
       bv32Mulhu t1 x0 + if (t1 * x0 +
         bv32Mulhu t0 x0).ult (bv32Mulhu t0 x0) then 1#32 else 0#32) := by
  have h := bv32W2Step_comm t0 t1 x0 0#32 0#32
  have hz1 : (t0 * x0).ult 0#32 = false := by simp [BitVec.ult]
  have hz2 : (t1 * x0).ult (t1 * x0) = false := by simp [BitVec.ult]
  simp only [BitVec.add_zero, BitVec.zero_add, hz1, hz2, Bool.false_eq_true, ↓reduceIte] at h
  rw [h]; congr 2; exact BitVec.add_comm _ _

private theorem mergeAdd3_z2 (a b : BitVec 32) :
    mergeAdd3 a b 0#32 0#32 = (a + b, if (a + b).ult b then 1#32 else 0#32) := by
  unfold mergeAdd3
  have hz : (a + b).ult 0#32 = false := by simp [BitVec.ult]
  simp only [BitVec.add_zero, hz, Bool.false_eq_true, ↓reduceIte, BitVec.zero_add]

private theorem mergeAdd3_z1 (a b cin : BitVec 32) :
    mergeAdd3 a b 0#32 cin =
      (a + b + cin,
       (if (a + b + cin).ult cin then 1#32 else 0#32) + if (a + b).ult b then 1#32 else 0#32) := by
  unfold mergeAdd3
  have hz : (a + b).ult 0#32 = false := by simp [BitVec.ult]
  simp only [BitVec.add_zero, hz, Bool.false_eq_true, ↓reduceIte]

private theorem mergeAdd3_hi (b c cin : BitVec 32) :
    mergeAdd3 0#32 b c cin =
      (b + c + cin,
       (if (b + c + cin).ult cin then 1#32 else 0#32) + if (b + c).ult c then 1#32 else 0#32) := by
  unfold mergeAdd3
  have hz : b.ult b = false := by simp [BitVec.ult]
  simp only [BitVec.zero_add, hz, Bool.false_eq_true, ↓reduceIte]

private theorem mergeAdd3_hi1 (c cin : BitVec 32) :
    mergeAdd3 0#32 0#32 c cin = (c + cin, if (c + cin).ult cin then 1#32 else 0#32) := by
  unfold mergeAdd3
  have hz0 : (0#32 : BitVec 32).ult 0#32 = false := by simp [BitVec.ult]
  have hzc : c.ult c = false := by simp [BitVec.ult]
  simp only [BitVec.zero_add, hz0, hzc, Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]

/-! ## 3. Straight-Line Building Blocks for `fe_mul_lo2_3way` (`0x0578..0x07e4`) -/

private noncomputable def lo2InitOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0578, .lw .x8 .x10 0, 2), (0x057a, .lw .x9 .x10 4, 2),
   (0x057c, .imm .addi .x11 .x2 120, 2), (0x057e, .lw .x15 .x11 0, 2),
   (0x0580, .bin .mul .x13 .x8 .x15, 4), (0x0584, .bin .mulhu .x1 .x8 .x15, 4),
   (0x0588, .bin .mul .x5 .x9 .x15, 4), (0x058c, .bin .mulhu .x6 .x9 .x15, 4),
   (0x0590, .sw .x13 .x2 0, 2), (0x0592, .bin .add .x5 .x5 .x1, 2),
   (0x0594, .bin .sltu .x15 .x5 .x1, 4), (0x0598, .bin .add .x6 .x6 .x15, 2)]

private noncomputable def w2Ops (pc : Nat) (xOff : Int64) (w0 w1 : Kraken.RISCV.Reg) :
    List (Nat × MiniOp4 × Nat) :=
  [(pc, .lw .x15 .x11 xOff, 2), (pc + 2, .bin .mul .x13 .x8 .x15, 4),
   (pc + 6, .bin .mulhu .x1 .x8 .x15, 4), (pc + 10, .bin .mul .x14 .x9 .x15, 4),
   (pc + 14, .bin .mulhu .x15 .x9 .x15, 4), (pc + 18, .bin .add .x13 .x13 w0, 2),
   (pc + 20, .bin .add w1 w1 .x14, 2), (pc + 22, .bin .sltu w0 .x13 w0, 4),
   (pc + 26, .bin .sltu .x14 w1 .x14, 4), (pc + 30, .bin .add .x1 .x1 w0, 2),
   (pc + 32, .bin .add w1 w1 .x1, 2), (pc + 34, .bin .sltu w0 w1 .x1, 4),
   (pc + 38, .bin .add w0 w0 .x15, 2), (pc + 40, .bin .add w0 w0 .x14, 2)]

private noncomputable def m0Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x05f0, .fifoPop .x14 1, 2), (0x05f2, .bin .add .x13 .x13 .x14, 2),
   (0x05f4, .bin .sltu .x26 .x13 .x14, 4), (0x05f8, .sw .x13 .x2 8, 2)]

private noncomputable def m1Ops (pc : Nat) (spOff : Int64) : List (Nat × MiniOp4 × Nat) :=
  [(pc, .fifoPop .x14 1, 2), (pc + 2, .bin .add .x13 .x13 .x14, 2),
   (pc + 4, .bin .sltu .x3 .x13 .x14, 4), (pc + 8, .bin .add .x13 .x13 .x26, 2),
   (pc + 10, .sw .x13 .x2 spOff, 2), (pc + 12, .bin .sltu .x26 .x13 .x26, 4),
   (pc + 16, .bin .add .x26 .x26 .x3, 2)]

private noncomputable def m2Ops (pc : Nat) (reg : Kraken.RISCV.Reg) (spOff : Int64) (sz9 : Nat) :
    List (Nat × MiniOp4 × Nat) :=
  [(pc, .fifoPop .x14 1, 2), (pc + 2, .bin .add reg reg .x14, 2),
   (pc + 4, .bin .sltu .x3 reg .x14, 4), (pc + 8, .fifoPop .x15 3, 2),
   (pc + 10, .bin .add reg reg .x15, 2), (pc + 12, .bin .sltu .x4 reg .x15, 4),
   (pc + 16, .bin .add reg reg .x26, 2), (pc + 18, .sw reg .x2 spOff, 2),
   (pc + 20, .bin .sltu .x26 reg .x26, 4), (pc + 24, .bin .add .x3 .x3 .x4, sz9),
   (pc + 24 + sz9, .bin .add .x26 .x26 .x3, 2)]

private noncomputable def hiStepOps (pc : Nat) (spOff : Int64) : List (Nat × MiniOp4 × Nat) :=
  [(pc, .fifoPop .x13 1, 2), (pc + 2, .fifoPop .x15 3, 2),
   (pc + 4, .bin .add .x13 .x13 .x15, 4), (pc + 8, .bin .sltu .x3 .x13 .x15, 4),
   (pc + 12, .bin .add .x13 .x13 .x26, 2), (pc + 14, .sw .x13 .x2 spOff, 2),
   (pc + 16, .bin .sltu .x26 .x13 .x26, 4), (pc + 20, .bin .add .x26 .x26 .x3, 4)]

private noncomputable def lo2TailAOps : List (Nat × MiniOp4 × Nat) :=
  [(0x07b0, .fifoPop .x3 1, 2), (0x07b2, .fifoPop .x15 3, 2),
   (0x07b4, .bin .add .x3 .x3 .x15, 4), (0x07b8, .bin .sltu .x14 .x3 .x15, 4),
   (0x07bc, .bin .add .x3 .x3 .x26, 4), (0x07c0, .bin .sltu .x26 .x3 .x26, 4),
   (0x07c4, .bin .add .x26 .x26 .x14, 4)]

private noncomputable def lo2TailBOps : List (Nat × MiniOp4 × Nat) :=
  [(0x07c8, .fifoPop .x27 3, 2), (0x07ca, .bin .add .x27 .x27 .x26, 2),
   (0x07cc, .bin .sltu .x26 .x27 .x26, 4), (0x07d0, .fifoPop .x6 3, 2),
   (0x07d2, .bin .add .x6 .x6 .x26, 2), (0x07d4, .bin .sltu .x26 .x6 .x26, 4),
   (0x07d8, .fifoPop .x13 3, 2), (0x07da, .bin .add .x13 .x13 .x26, 2),
   (0x07dc, .imm .addi .x10 .x2 56, 2), (0x07de, .lw .x1 .x2 48, 2),
   (0x07e0, .imm .addi .x11 .x0 0, 2), (0x07e2, .nop, 2)]

private theorem lo2_dec_1 :
    decodeSLBlock4 3 0x0578 12 = some lo2InitOps ∧
    decodeSLBlock4 3 0x059a 14 = some (w2Ops 0x059a 4 .x5 .x6) ∧
    decodeSLBlock4 3 0x05c4 1 = some [(0x05c4, .sw .x13 .x2 4, 2)] ∧
    decodeSLBlock4 3 0x05c6 14 = some (w2Ops 0x05c6 8 .x6 .x5) ∧
    decodeSLBlock4 3 0x05f0 4 = some m0Ops ∧
    decodeSLBlock4 3 0x05fa 14 = some (w2Ops 0x05fa 12 .x5 .x6) ∧
    decodeSLBlock4 3 0x0624 7 = some (m1Ops 0x0624 12) ∧
    decodeSLBlock4 3 0x0636 14 = some (w2Ops 0x0636 16 .x6 .x5) ∧
    decodeSLBlock4 3 0x0660 7 = some (m1Ops 0x0660 16) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem lo2_dec_2 :
    decodeSLBlock4 3 0x0672 14 = some (w2Ops 0x0672 20 .x5 .x6) ∧
    decodeSLBlock4 3 0x069c 11 = some (m2Ops 0x069c .x13 20 4) ∧
    decodeSLBlock4 3 0x06ba 14 = some (w2Ops 0x06ba 24 .x6 .x5) ∧
    decodeSLBlock4 3 0x06e4 11 = some (m2Ops 0x06e4 .x13 24 4) ∧
    decodeSLBlock4 3 0x0702 14 = some (w2Ops 0x0702 28 .x5 .x6) ∧
    decodeSLBlock4 3 0x072c 11 = some (m2Ops 0x072c .x13 28 2) ∧
    decodeSLBlock4 3 0x0748 11 = some (m2Ops 0x0748 .x6 32 2) ∧
    decodeSLBlock4 3 0x0764 11 = some (m2Ops 0x0764 .x5 36 2) ∧
    decodeSLBlock4 3 0x0780 8 = some (hiStepOps 0x0780 40) ∧
    decodeSLBlock4 3 0x0798 8 = some (hiStepOps 0x0798 44) ∧
    decodeSLBlock4 3 0x07b0 7 = some lo2TailAOps ∧
    decodeSLBlock4 3 0x07c8 12 = some lo2TailBOps :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem lo2Init_exec (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 3 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0578#32)
    (ht0 : isLocalWordAddr c0.regs.X10) (ht1 : isLocalWordAddr (c0.regs.X10 + 4#32))
    (hx0 : isLocalWordAddr (c0.regs.X2 + 120#32)) (hsp0 : isCoreStackAddr 3 c0.regs.X2) :
    let t0 := im0.readWord (c0.regs.X10.extractLsb' 2 10)
    let t1 := im0.readWord ((c0.regs.X10 + 4#32).extractLsb' 2 10)
    let x0 := im0.readWord ((c0.regs.X2 + 120#32).extractLsb' 2 10)
    let st := bv32W2Step t0 t1 x0 0#32 0#32
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 3 (purePcs ([0x0578, 0x057a, 0x057c, 0x057e, 0x0580, 0x0584, 0x0588, 0x058c,
        0x0590, 0x0592, 0x0594, 0x0598].map (BitVec.ofNat 32)))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      im1 = im0.writeWord (c0.regs.X2.extractLsb' 2 10) st.1 ∧
      coreImemLoaded 3 im1 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = 0x059a#32 ∧ c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X11 = c0.regs.X2 + 120#32 ∧
      c1.regs.X8 = t0 ∧ c1.regs.X9 = t1 ∧ c1.regs.X5 = st.2.1 ∧ c1.regs.X6 = st.2.2 := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc ht0 ht1 hx0 hsp0 ⊢
  subst tr; subst pw; subst pc'
  have h0' : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  have h4' : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
  have h120' : (120 : Int64).toBitVec.setWidth 32 = 120#32 := by decide
  let c0' : BioCoreState :=
    ⟨0x0578#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hpre : SLBlock4Pre 3 lo2InitOps c0' im0 [] := by
    dsimp only [SLBlock4Pre, lo2InitOps, Mini4Pre, execMini4, evalImmOp4, evalBinOp4,
      getSReg, setSReg, BioRegs.get, BioRegs.set, c0']
    simp only [h0', h4', h120', BitVec.add_zero]
    exact ⟨ht0, ht1, trivial, hx0, trivial, trivial, trivial, trivial, hsp0, trivial, trivial,
      trivial, trivial⟩
  have h := coreIoExec_of_slBlock4 3 12 0x0578 lo2InitOps c0' im0 [] lo2_dec_1.1 hload rfl rfl rfl
    hpre
  dsimp only [evalSLBlock4, lo2InitOps, execMini4, evalImmOp4, evalBinOp4,
    getSReg, setSReg, BioRegs.get, BioRegs.set, c0'] at h
  rcases h with ⟨hex, hld, _, hnt1, hnp1⟩
  simp only [h0', h4', h120', BitVec.add_zero] at hex hld
  rw [bv32W2Step_z0]
  exact ⟨_, _, hex, rfl, hld, hnt1, hnp1, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem w2Step_exec (pc : Nat) (xOff : Int64) (xOffBv : BitVec 32) (swapped : Bool)
    (c0 : BioCoreState) (im0 : Imem)
    (hofs : xOff.toBitVec.setWidth 32 = xOffBv)
    (hdec : decodeSLBlock4 3 pc 14 =
      some (w2Ops pc xOff (if swapped then .x6 else .x5) (if swapped then .x5 else .x6)))
    (hload : coreImemLoaded 3 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 pc) (hxk : isLocalWordAddr (c0.regs.X11 + xOffBv)) :
    let xk := im0.readWord ((c0.regs.X11 + xOffBv).extractLsb' 2 10)
    let w0 := if swapped then c0.regs.X6 else c0.regs.X5
    let w1 := if swapped then c0.regs.X5 else c0.regs.X6
    let st := bv32W2Step c0.regs.X8 c0.regs.X9 xk w0 w1
    ∃ c1 : BioCoreState,
      CoreIoExec 3 (purePcs ([0, 2, 6, 10, 14, 18, 20, 22, 26, 30, 32, 34, 38, 40].map
        (fun d => BitVec.ofNat 32 (pc + d))))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = BitVec.ofNat 32 (pc + 42) ∧
      c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X11 = c0.regs.X11 ∧ c1.regs.X8 = c0.regs.X8 ∧
      c1.regs.X9 = c0.regs.X9 ∧ c1.gpioMask = c0.gpioMask ∧ c1.regs.X13 = st.1 ∧
      (if swapped then c1.regs.X5 else c1.regs.X6) = st.2.1 ∧
      (if swapped then c1.regs.X6 else c1.regs.X5) = st.2.2 := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hxk ⊢
  subst tr; subst pw; subst pc'
  cases swapped <;> simp only [Bool.false_eq_true, ↓reduceIte] at hdec ⊢
  · let c0' : BioCoreState :=
      ⟨BitVec.ofNat 32 pc, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
       gm, em, false, none⟩
    have hpre : SLBlock4Pre 3 (w2Ops pc xOff .x5 .x6) c0' im0 [] := by
      dsimp only [SLBlock4Pre, w2Ops, Mini4Pre, execMini4, getSReg, BioRegs.get, c0']
      rw [hofs]
      exact ⟨hxk, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
        trivial, trivial, trivial, trivial, trivial⟩
    have h := coreIoExec_of_slBlock4 3 14 pc (w2Ops pc xOff .x5 .x6) c0' im0 [] hdec hload rfl rfl
      rfl hpre
    dsimp only [evalSLBlock4, w2Ops, execMini4, evalBinOp4, getSReg, setSReg, BioRegs.get,
      BioRegs.set, c0'] at h
    rcases h with ⟨hex, _, _, hnt1, hnp1⟩
    simp only [hofs] at hex
    rw [bv32W2Step_comm]
    exact ⟨_, hex, hnt1, hnp1, by simp only [bv32_add_ofNat_l2], rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl⟩
  · let c0' : BioCoreState :=
      ⟨BitVec.ofNat 32 pc, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
       gm, em, false, none⟩
    have hpre : SLBlock4Pre 3 (w2Ops pc xOff .x6 .x5) c0' im0 [] := by
      dsimp only [SLBlock4Pre, w2Ops, Mini4Pre, execMini4, getSReg, BioRegs.get, c0']
      rw [hofs]
      exact ⟨hxk, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
        trivial, trivial, trivial, trivial, trivial⟩
    have h := coreIoExec_of_slBlock4 3 14 pc (w2Ops pc xOff .x6 .x5) c0' im0 [] hdec hload rfl rfl
      rfl hpre
    dsimp only [evalSLBlock4, w2Ops, execMini4, evalBinOp4, getSReg, setSReg, BioRegs.get,
      BioRegs.set, c0'] at h
    rcases h with ⟨hex, _, _, hnt1, hnp1⟩
    simp only [hofs] at hex
    rw [bv32W2Step_comm]
    exact ⟨_, hex, hnt1, hnp1, by simp only [bv32_add_ofNat_l2], rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl⟩

private theorem lo2Sw4_exec (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 3 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x05c4#32) (h4 : isCoreStackAddr 3 (c0.regs.X2 + 4#32)) :
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 3 [(0x05c4#32, .pure)]
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      im1 = im0.writeWord ((c0.regs.X2 + 4#32).extractLsb' 2 10) c0.regs.X13 ∧
      coreImemLoaded 3 im1 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = 0x05c6#32 ∧ c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X11 = c0.regs.X11 ∧
      c1.regs.X8 = c0.regs.X8 ∧ c1.regs.X9 = c0.regs.X9 ∧ c1.regs.X5 = c0.regs.X5 ∧
      c1.regs.X6 = c0.regs.X6 := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc h4 ⊢; subst tr; subst pw; subst pc'
  have h4' : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
  let c0' : BioCoreState :=
    ⟨0x05c4#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hpre : SLBlock4Pre 3 [(0x05c4, .sw .x13 .x2 4, 2)] c0' im0 [] := by
    dsimp only [SLBlock4Pre, Mini4Pre, execMini4, getSReg, BioRegs.get, c0']
    rw [h4']; exact ⟨h4, trivial⟩
  have h := coreIoExec_of_slBlock4 3 1 0x05c4 [(0x05c4, .sw .x13 .x2 4, 2)] c0' im0 []
    lo2_dec_1.2.2.1 hload rfl rfl rfl hpre
  dsimp only [evalSLBlock4, execMini4, getSReg, BioRegs.get, c0'] at h
  rcases h with ⟨hex, hld, _, hnt1, hnp1⟩
  rw [h4'] at hex hld
  exact ⟨_, _, hex, rfl, hld, hnt1, hnp1, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem m0_exec (c0 : BioCoreState) (im0 : Imem) (m0 : BitVec 32)
    (hload : coreImemLoaded 3 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x05f0#32) (h8 : isCoreStackAddr 3 (c0.regs.X2 + 8#32)) :
    let st := mergeAdd3 c0.regs.X13 m0 0#32 0#32
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 3 ([(0x05f0#32, .fifoPop 1 m0)] ++ purePcs [0x05f2#32, 0x05f4#32, 0x05f8#32])
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      im1 = im0.writeWord ((c0.regs.X2 + 8#32).extractLsb' 2 10) st.1 ∧
      coreImemLoaded 3 im1 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = 0x05fa#32 ∧ c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X11 = c0.regs.X11 ∧
      c1.regs.X8 = c0.regs.X8 ∧ c1.regs.X9 = c0.regs.X9 ∧ c1.regs.X5 = c0.regs.X5 ∧
      c1.regs.X6 = c0.regs.X6 ∧ c1.gpioMask = st.2 := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc h8 ⊢; subst tr; subst pw; subst pc'
  have h8' : (8 : Int64).toBitVec.setWidth 32 = 8#32 := by decide
  let c0' : BioCoreState :=
    ⟨0x05f0#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hpre : SLBlock4Pre 3 m0Ops c0' im0 [m0] := by
    dsimp only [SLBlock4Pre, m0Ops, Mini4Pre, execMini4, evalBinOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, List.headD, List.tail, c0']
    rw [h8']; exact ⟨List.cons_ne_nil _ _, trivial, trivial, h8, trivial⟩
  have h := coreIoExec_of_slBlock4 3 4 0x05f0 m0Ops c0' im0 [m0] lo2_dec_1.2.2.2.2.1 hload rfl rfl
    rfl hpre
  dsimp only [evalSLBlock4, m0Ops, execMini4, evalBinOp4, getSReg, setSReg, BioRegs.get,
    BioRegs.set, List.headD, List.tail, c0'] at h
  rcases h with ⟨hex, hld, _, hnt1, hnp1⟩
  rw [h8'] at hex hld
  rw [mergeAdd3_z2]
  exact ⟨_, _, hex, rfl, hld, hnt1, hnp1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem m1_exec (pc : Nat) (spOff : Int64) (spOffBv : BitVec 32)
    (c0 : BioCoreState) (im0 : Imem) (m : BitVec 32)
    (hofs : spOff.toBitVec.setWidth 32 = spOffBv)
    (hdec : decodeSLBlock4 3 pc 7 = some (m1Ops pc spOff))
    (hload : coreImemLoaded 3 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 pc) (hDst : isCoreStackAddr 3 (c0.regs.X2 + spOffBv)) :
    let st := mergeAdd3 c0.regs.X13 m 0#32 c0.gpioMask
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 3 ([(BitVec.ofNat 32 pc, .fifoPop 1 m)] ++
        purePcs ([2, 4, 8, 10, 12, 16].map (fun d => BitVec.ofNat 32 (pc + d))))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      im1 = im0.writeWord ((c0.regs.X2 + spOffBv).extractLsb' 2 10) st.1 ∧
      coreImemLoaded 3 im1 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = BitVec.ofNat 32 (pc + 18) ∧ c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X11 = c0.regs.X11 ∧
      c1.regs.X8 = c0.regs.X8 ∧ c1.regs.X9 = c0.regs.X9 ∧ c1.regs.X5 = c0.regs.X5 ∧
      c1.regs.X6 = c0.regs.X6 ∧ c1.gpioMask = st.2 := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hDst ⊢; subst tr; subst pw; subst pc'
  let c0' : BioCoreState :=
    ⟨BitVec.ofNat 32 pc, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hpre : SLBlock4Pre 3 (m1Ops pc spOff) c0' im0 [m] := by
    dsimp only [SLBlock4Pre, m1Ops, Mini4Pre, execMini4, evalBinOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, List.headD, List.tail, c0']
    rw [hofs]
    exact ⟨List.cons_ne_nil _ _, trivial, trivial, trivial, hDst, trivial, trivial, trivial⟩
  have h := coreIoExec_of_slBlock4 3 7 pc (m1Ops pc spOff) c0' im0 [m] hdec hload rfl rfl rfl hpre
  dsimp only [evalSLBlock4, m1Ops, execMini4, evalBinOp4, getSReg, setSReg, BioRegs.get,
    BioRegs.set, List.headD, List.tail, c0'] at h
  rcases h with ⟨hex, hld, _, hnt1, hnp1⟩
  simp only [hofs] at hex hld
  rw [mergeAdd3_z1]
  exact ⟨_, _, hex, rfl, hld, hnt1, hnp1, by simp only [bv32_add_ofNat_l2], rfl, rfl, rfl, rfl,
    rfl, rfl, rfl⟩

private theorem m2_exec (pc : Nat) (reg : Kraken.RISCV.Reg) (hreg : reg = .x13 ∨ reg = .x6 ∨ reg =
    .x5)
    (spOff : Int64) (spOffBv : BitVec 32) (sz9 : Nat) (hsz : sz9 = 2 ∨ sz9 = 4)
    (c0 : BioCoreState) (im0 : Imem) (m h : BitVec 32)
    (hofs : spOff.toBitVec.setWidth 32 = spOffBv)
    (hdec : decodeSLBlock4 3 pc 11 = some (m2Ops pc reg spOff sz9))
    (hload : coreImemLoaded 3 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 pc) (hDst : isCoreStackAddr 3 (c0.regs.X2 + spOffBv)) :
    let st := mergeAdd3 (getSReg c0 reg) m h c0.gpioMask
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 3 ([(BitVec.ofNat 32 pc, .fifoPop 1 m)] ++
        purePcs ([2, 4].map (fun d => BitVec.ofNat 32 (pc + d))) ++
        [(BitVec.ofNat 32 (pc + 8), .fifoPop 3 h)] ++
        purePcs ([10, 12, 16, 18, 20, 24, 24 + sz9].map (fun d => BitVec.ofNat 32 (pc + d))))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      im1 = im0.writeWord ((c0.regs.X2 + spOffBv).extractLsb' 2 10) st.1 ∧
      coreImemLoaded 3 im1 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = BitVec.ofNat 32 (pc + 26 + sz9) ∧ c1.regs.X2 = c0.regs.X2 ∧
      c1.regs.X11 = c0.regs.X11 ∧ c1.regs.X8 = c0.regs.X8 ∧ c1.regs.X9 = c0.regs.X9 ∧
      (reg ≠ .x5 → c1.regs.X5 = c0.regs.X5) ∧ (reg ≠ .x6 → c1.regs.X6 = c0.regs.X6) ∧
      c1.gpioMask = st.2 := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hDst ⊢; subst tr; subst pw; subst pc'
  rcases hreg with rfl | rfl | rfl <;> rcases hsz with rfl | rfl
  all_goals
    let c0' : BioCoreState :=
      ⟨BitVec.ofNat 32 pc, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
       gm, em, false, none⟩
    have hx := coreIoExec_of_slBlock4 3 11 pc _ c0' im0 [m, h] hdec hload rfl rfl rfl (by
      dsimp only [SLBlock4Pre, m2Ops, Mini4Pre, execMini4, evalBinOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set, List.headD, List.tail, c0']
      rw [hofs]
      exact ⟨List.cons_ne_nil _ _, trivial, trivial, List.cons_ne_nil _ _, trivial, trivial,
        trivial, hDst, trivial, trivial, trivial, trivial⟩)
    dsimp only [evalSLBlock4, m2Ops, execMini4, evalBinOp4, getSReg, setSReg, BioRegs.get,
      BioRegs.set, List.headD, List.tail, c0'] at hx
    rcases hx with ⟨hex, hld, _, hnt1, hnp1⟩
    simp only [hofs] at hex hld
    dsimp only [mergeAdd3, getSReg, BioRegs.get]
    exact ⟨_, _, by simpa only [purePcs, List.map, List.cons_append, List.nil_append,
      Nat.add_assoc] using hex,
      rfl, hld, hnt1, hnp1, by simp only [bv32_add_ofNat_l2, Nat.add_assoc], rfl, rfl, rfl, rfl,
      by intro h; first | exact rfl | exact absurd rfl h,
      by intro h; first | exact rfl | exact absurd rfl h, rfl⟩

private theorem hiStep_exec (pc : Nat) (spOff : Int64) (spOffBv : BitVec 32)
    (c0 : BioCoreState) (im0 : Imem) (m h : BitVec 32)
    (hofs : spOff.toBitVec.setWidth 32 = spOffBv)
    (hdec : decodeSLBlock4 3 pc 8 = some (hiStepOps pc spOff))
    (hload : coreImemLoaded 3 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 pc) (hDst : isCoreStackAddr 3 (c0.regs.X2 + spOffBv)) :
    let st := mergeAdd3 0#32 m h c0.gpioMask
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 3 ([(BitVec.ofNat 32 pc, .fifoPop 1 m), (BitVec.ofNat 32 (pc + 2),
        .fifoPop 3 h)] ++
        purePcs ([4, 8, 12, 14, 16, 20].map (fun d => BitVec.ofNat 32 (pc + d))))
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      im1 = im0.writeWord ((c0.regs.X2 + spOffBv).extractLsb' 2 10) st.1 ∧
      coreImemLoaded 3 im1 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = BitVec.ofNat 32 (pc + 24) ∧ c1.regs.X2 = c0.regs.X2 ∧ c1.gpioMask = st.2 := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hDst ⊢; subst tr; subst pw; subst pc'
  let c0' : BioCoreState :=
    ⟨BitVec.ofNat 32 pc, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hpre : SLBlock4Pre 3 (hiStepOps pc spOff) c0' im0 [m, h] := by
    dsimp only [SLBlock4Pre, hiStepOps, Mini4Pre, execMini4, evalBinOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, List.headD, List.tail, c0']
    rw [hofs]
    exact ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _, trivial, trivial, trivial, hDst, trivial,
      trivial, trivial⟩
  have hx := coreIoExec_of_slBlock4 3 8 pc (hiStepOps pc spOff) c0' im0 [m,
    h] hdec hload rfl rfl rfl hpre
  dsimp only [evalSLBlock4, hiStepOps, execMini4, evalBinOp4, getSReg, setSReg, BioRegs.get,
    BioRegs.set, List.headD, List.tail, c0'] at hx
  rcases hx with ⟨hex, hld, _, hnt1, hnp1⟩
  simp only [hofs] at hex hld
  rw [mergeAdd3_hi]
  exact ⟨_, _, hex, rfl, hld, hnt1, hnp1, by simp only [bv32_add_ofNat_l2], rfl, rfl⟩

private theorem lo2Tail_exec (c0 : BioCoreState) (im0 : Imem) (m10 h7 h8 h9 h10 : BitVec 32)
    (hload : coreImemLoaded 3 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x07b0#32) (h48 : isLocalWordAddr (c0.regs.X2 + 48#32)) :
    let st12 := mergeAdd3 0#32 m10 h7 c0.gpioMask
    let st13 := mergeAdd3 0#32 0#32 h8 st12.2
    let st14 := mergeAdd3 0#32 0#32 h9 st13.2
    let s15 := h10 + st14.2
    ∃ c1 : BioCoreState,
      CoreIoExec 3 ([(0x07b0#32, .fifoPop 1 m10), (0x07b2#32, .fifoPop 3 h7)] ++
        purePcs ([0x07b4, 0x07b8, 0x07bc, 0x07c0, 0x07c4].map (BitVec.ofNat 32)) ++
        [(0x07c8#32, .fifoPop 3 h8), (0x07ca#32, .pure), (0x07cc#32, .pure),
         (0x07d0#32, .fifoPop 3 h9), (0x07d2#32, .pure), (0x07d4#32, .pure),
         (0x07d8#32, .fifoPop 3 h10), (0x07da#32, .pure), (0x07dc#32, .pure),
         (0x07de#32, .pure), (0x07e0#32, .pure), (0x07e2#32, .pure)])
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = 0x07e4#32 ∧
      c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X11 = 0#32 ∧
      c1.regs.X1 = im0.readWord ((c0.regs.X2 + 48#32).extractLsb' 2 10) ∧
      c1.regs.X10 = c0.regs.X2 + 56#32 ∧
      [c1.regs.X3, c1.eventMask, c1.regs.X6, c1.regs.X13] = [st12.1, st13.1, st14.1, s15] := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc h48 ⊢; subst tr; subst pw; subst pc'
  have h48' : (48 : Int64).toBitVec.setWidth 32 = 48#32 := by decide
  have h56' : (56 : Int64).toBitVec.setWidth 32 = 56#32 := by decide
  have h0' : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  let c0' : BioCoreState :=
    ⟨0x07b0#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hpreA : SLBlock4Pre 3 lo2TailAOps c0' im0 [m10, h7] := by
    dsimp only [SLBlock4Pre, lo2TailAOps, Mini4Pre, execMini4, List.headD, List.tail, c0']
    exact ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _, trivial, trivial, trivial, trivial, trivial,
      trivial⟩
  have hA := coreIoExec_of_slBlock4 3 7 0x07b0 lo2TailAOps c0' im0 [m10, h7]
    lo2_dec_2.2.2.2.2.2.2.2.2.2.2.1 hload rfl rfl rfl hpreA
  dsimp only [evalSLBlock4, lo2TailAOps, execMini4, evalBinOp4, getSReg, setSReg, BioRegs.get,
    BioRegs.set, List.headD, List.tail, c0'] at hA
  rcases hA with ⟨hexA, hldA, _, _, _⟩
  simp only [bv32_add_ofNat_l2] at hexA
  let cA : BioCoreState :=
    ⟨0x07c8#32, ⟨x1, x2, m10 + h7 + gm, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13,
      if (m10 + h7).ult h7 then 1#32 else 0#32, h7⟩,
     (if (m10 + h7 + gm).ult gm then 1#32 else 0#32) + (if (m10 + h7).ult h7 then 1#32 else 0#32),
     em, false, none⟩
  have hB := coreIoExec_of_slBlock4 3 12 0x07c8 lo2TailBOps cA im0 [h8, h9, h10]
    lo2_dec_2.2.2.2.2.2.2.2.2.2.2.2 hldA rfl rfl rfl (by
      dsimp only [SLBlock4Pre, lo2TailBOps, Mini4Pre, execMini4, evalImmOp4, evalBinOp4,
        getSReg, setSReg, BioRegs.get, BioRegs.set, List.headD, List.tail, cA]
      rw [h48']
      exact ⟨List.cons_ne_nil _ _, trivial, trivial, List.cons_ne_nil _ _, trivial, trivial,
        List.cons_ne_nil _ _, trivial, trivial, h48, trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, lo2TailBOps, execMini4, evalImmOp4, evalBinOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, List.headD, List.tail, cA] at hB
  rcases hB with ⟨hexB, _, _, _, _⟩
  simp only [h48', h56', h0', BitVec.zero_add] at hexB
  rw [mergeAdd3_hi, mergeAdd3_hi1, mergeAdd3_hi1]
  exact ⟨_, hexA.trans hexB, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem readWord_writeWord_ne_l2 (im : Imem) (i j : BitVec 10) (v : BitVec 32)
    (hne : j ≠ i) : (im.writeWord i v).readWord j = im.readWord j := by
  rw [readWord_writeWord_ite, beq_false_of_ne hne]; rfl

private theorem readWord_writeWord_eq_l2 (im : Imem) (i : BitVec 10) (v : BitVec 32) :
    (im.writeWord i v).readWord i = v := by
  rw [readWord_writeWord_ite, beq_self_eq_true]; rfl

private theorem readWord_write12 (im0 : Imem) (idx : Nat → BitVec 10)
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 : BitVec 32)
    (hinj : ∀ j k, j < 12 → k < 12 → j ≠ k → idx j ≠ idx k)
    (im1 im2 im3 im4 im5 im6 im7 im8 im9 im10 im11 im12 : Imem)
    (h1 : im1 = im0.writeWord (idx 0) v0) (h2 : im2 = im1.writeWord (idx 1) v1)
    (h3 : im3 = im2.writeWord (idx 2) v2) (h4 : im4 = im3.writeWord (idx 3) v3)
    (h5 : im5 = im4.writeWord (idx 4) v4) (h6 : im6 = im5.writeWord (idx 5) v5)
    (h7 : im7 = im6.writeWord (idx 6) v6) (h8 : im8 = im7.writeWord (idx 7) v7)
    (h9 : im9 = im8.writeWord (idx 8) v8) (h10 : im10 = im9.writeWord (idx 9) v9)
    (h11 : im11 = im10.writeWord (idx 10) v10) (h12 : im12 = im11.writeWord (idx 11) v11) :
    [im12.readWord (idx 0), im12.readWord (idx 1), im12.readWord (idx 2), im12.readWord (idx 3),
     im12.readWord (idx 4), im12.readWord (idx 5), im12.readWord (idx 6), im12.readWord (idx 7),
     im12.readWord (idx 8), im12.readWord (idx 9), im12.readWord (idx 10), im12.readWord (idx 11)] =
      [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11] := by
  subst h12; subst h11; subst h10; subst h9; subst h8; subst h7
  subst h6; subst h5; subst h4; subst h3; subst h2; subst h1
  have r0 : ∀ m, m < 12 → ∀ j, j < m → idx j ≠ idx m :=
    fun m hm j hj => hinj j m (by omega) hm (by omega)
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · repeat (rw [readWord_writeWord_ne_l2 _ _ _ _ (r0 _ (by decide) 0 (by decide))])
    exact readWord_writeWord_eq_l2 _ _ _
  · repeat (rw [readWord_writeWord_ne_l2 _ _ _ _ (r0 _ (by decide) 1 (by decide))])
    exact readWord_writeWord_eq_l2 _ _ _
  · repeat (rw [readWord_writeWord_ne_l2 _ _ _ _ (r0 _ (by decide) 2 (by decide))])
    exact readWord_writeWord_eq_l2 _ _ _
  · repeat (rw [readWord_writeWord_ne_l2 _ _ _ _ (r0 _ (by decide) 3 (by decide))])
    exact readWord_writeWord_eq_l2 _ _ _
  · repeat (rw [readWord_writeWord_ne_l2 _ _ _ _ (r0 _ (by decide) 4 (by decide))])
    exact readWord_writeWord_eq_l2 _ _ _
  · repeat (rw [readWord_writeWord_ne_l2 _ _ _ _ (r0 _ (by decide) 5 (by decide))])
    exact readWord_writeWord_eq_l2 _ _ _
  · repeat (rw [readWord_writeWord_ne_l2 _ _ _ _ (r0 _ (by decide) 6 (by decide))])
    exact readWord_writeWord_eq_l2 _ _ _
  · repeat (rw [readWord_writeWord_ne_l2 _ _ _ _ (r0 _ (by decide) 7 (by decide))])
    exact readWord_writeWord_eq_l2 _ _ _
  · repeat (rw [readWord_writeWord_ne_l2 _ _ _ _ (r0 _ (by decide) 8 (by decide))])
    exact readWord_writeWord_eq_l2 _ _ _
  · repeat (rw [readWord_writeWord_ne_l2 _ _ _ _ (r0 _ (by decide) 9 (by decide))])
    exact readWord_writeWord_eq_l2 _ _ _
  · repeat (rw [readWord_writeWord_ne_l2 _ _ _ _ (r0 _ (by decide) 10 (by decide))])
    exact readWord_writeWord_eq_l2 _ _ _
  · exact readWord_writeWord_eq_l2 _ _ _

public section

/-- **Complete Core 3 `fe_mul_lo2_3way` -> `c3_reduce512` -> `ret` (`0x0578 -> ret`,
    Zero-Kraken-TCB).** -/
theorem fe_mul_lo2_3way_exec (c0 : BioCoreState) (im0 : Imem)
    (rMid rHi : List (BitVec 32)) (hm : rMid.length = 11) (hh : rHi.length = 11)
    (hload : coreImemLoaded 3 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0578#32)
    (hspLo : coreStackBase 3 ≤ c0.regs.X2.toNat)
    (hspHi : c0.regs.X2.toNat + 152 ≤ 0x1000) (hspAl : c0.regs.X2.toNat % 4 = 0)
    (ha0 : c0.regs.X10 = c0.regs.X2 + 88#32) :
    let sp := c0.regs.X2
    let callerSp := sp + 56#32
    let t0 := im0.readWord ((sp + 88#32).extractLsb' 2 10)
    let t1 := im0.readWord ((sp + 92#32).extractLsb' 2 10)
    let x1 := readWords im0 (sp + 120#32) 8
    let ra := im0.readWord ((sp + 48#32).extractLsb' 2 10)
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 3 (c3MulLo2Tr rMid rHi)
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      coreImemLoaded 3 im1 ∧
      (∀ idx : BitVec 10,
        (idx.toNat < sp.toNat / 4 ∨ sp.toNat / 4 + 12 ≤ idx.toNat) →
        (idx.toNat < sp.toNat / 4 + 14 ∨ sp.toNat / 4 + 22 ≤ idx.toNat) →
        im1.readWord idx = im0.readWord idx) ∧
      readWords im1 callerSp 8 = reduce512_8 (mulLo2Merge16 x1 t0 t1 rMid rHi) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = (ra &&& ~~~1#32) ∧ c1.regs.X1 = ra ∧ c1.regs.X2 = callerSp := by
  match rMid, hm, rHi, hh with
  | [m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10], _,
    [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10], _ =>
    let sp := c0.regs.X2
    have hspLo' : coreStackBase 3 ≤ sp.toNat := hspLo
    have hspHi' : sp.toNat + 152 ≤ 0x1000 := hspHi
    have hspAl' : sp.toNat % 4 = 0 := hspAl
    have ha0' : c0.regs.X10 = sp + 88#32 := ha0
    have hspS : ∀ k : Nat, k < 12 → isCoreStackAddr 3 (sp + BitVec.ofNat 32 (4 * k)) :=
      fun k hk => isCoreStackAddr_ofs_l2 sp (4 * k) hspLo' (by omega) hspAl' (by omega)
    have hspIdx : ∀ k : Nat, k < 38 →
        ((sp + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10).toNat = sp.toNat / 4 + k :=
      fun k hk => bv32_idx_ofs_l2 sp k (by omega) hspAl'
    have haddK : ∀ a b : Nat, sp + BitVec.ofNat 32 a + BitVec.ofNat 32 b =
        sp + BitVec.ofNat 32 (a + b) := fun a b => by rw [BitVec.add_assoc, bv32_add_ofNat_l2]
    have hX : ∀ k : Nat, k < 8 → isLocalWordAddr (sp + 120#32 + BitVec.ofNat 32 (4 * k)) :=
      fun k hk => by
        rw [haddK]
        exact isLocalWordAddr_ofs_l2 sp (120 + 4 * k) (by omega) hspAl' (by omega)
    have hne : ∀ (j k : Nat), j < 12 → k < 12 → j ≠ k →
        ((sp + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10) ≠
          ((sp + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) := by
      intro j k hj hk hne heq
      have h1 := hspIdx j (by omega); have h2 := hspIdx k (by omega)
      have := congrArg BitVec.toNat heq; omega
    have hneOut : ∀ (j k : Nat), j < 12 → 12 ≤ k → k < 38 →
        ((sp + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) ≠
          ((sp + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10) := by
      intro j k hj hk1 hk2 heq
      have h1 := hspIdx j (by omega); have h2 := hspIdx k hk2
      have := congrArg BitVec.toNat heq; omega
    -- k = 0 (`lo2Init`)
    rcases lo2Init_exec c0 im0 hload hnt hnp hpc
      (by rw [ha0']; exact isLocalWordAddr_ofs_l2 sp 88 (by omega) hspAl' (by decide))
      (by rw [ha0', haddK]; exact isLocalWordAddr_ofs_l2 sp 92 (by omega) hspAl' (by decide))
      (isLocalWordAddr_ofs_l2 sp 120 (by omega) hspAl' (by decide))
      ⟨hspLo', by omega, hspAl'⟩ with
      ⟨c1, im1, hex0, him1, hld1, hnt1, hnp1, hc1_pc, hc1_x2, hc1_x11, hc1_x8, hc1_x9, hc1_x5,
        hc1_x6⟩
    rw [ha0'] at him1 hc1_x8 hc1_x9 hc1_x5 hc1_x6
    rw [haddK] at him1 hc1_x9 hc1_x5 hc1_x6
    have hc1_x2 : c1.regs.X2 = sp := hc1_x2
    have hc1_x11 : c1.regs.X11 = sp + 120#32 := hc1_x11
    have h92eq : sp + BitVec.ofNat 32 (88 + 4) = sp + 92#32 := rfl
    rw [h92eq] at him1 hc1_x9 hc1_x5 hc1_x6
    have hag01 : imemAgreeOutside im0 im1 (sp.toNat / 4) (sp.toNat / 4 + 12) := by
      rw [him1]
      have h0i : (c0.regs.X2.extractLsb' 2 10).toNat = sp.toNat / 4 := by
        rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]; exact Nat.mod_eq_of_lt (by omega)
      exact imemAgreeOutside_writeWord (by omega) (by omega) _
    have hxRd : ∀ imX, imemAgreeOutside im0 imX (sp.toNat / 4) (sp.toNat / 4 + 12) →
        ∀ k : Nat, k < 8 →
          imX.readWord ((sp + 120#32 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) =
          im0.readWord ((sp + 120#32 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) :=
      fun imX hag k hk => hag _ (Or.inr (by
        rw [haddK]
        have h30 := hspIdx (30 + k) (by omega)
        rw [show 4 * (30 + k) = 120 + 4 * k by omega] at h30
        omega))
    -- k = 1 (`w2` + `sw 4`)
    rcases w2Step_exec 0x059a 4 4#32 false c1 im1 (by decide) lo2_dec_1.2.1 hld1 hnt1 hnp1 hc1_pc
      (by rw [hc1_x11]; exact hX 1 (by decide)) with
      ⟨c1w, hex1w, hnt1w, hnp1w, hc1w_pc, hc1w_x2, hc1w_x11, hc1w_x8, hc1w_x9, _, hc1w_x13, hc1w_x6,
        hc1w_x5⟩
    rcases lo2Sw4_exec c1w im1 hld1 hnt1w hnp1w hc1w_pc
      (by rw [hc1w_x2, hc1_x2]; exact hspS 1 (by decide)) with
      ⟨c2, im2, hex1s, him2, hld2, hnt2, hnp2, hc2_pc, hc2_x2, hc2_x11, hc2_x8, hc2_x9, hc2_x5,
        hc2_x6⟩
    have hag12 : imemAgreeOutside im1 im2 (sp.toNat / 4) (sp.toNat / 4 + 12) := by
      rw [him2, hc1w_x2, hc1_x2]
      have h1i : ((sp + 4#32).extractLsb' 2 10).toNat = sp.toNat / 4 + 1 := hspIdx 1 (by decide)
      exact imemAgreeOutside_writeWord (by omega) (by omega) _
    have hag02 := hag01.trans hag12
    -- k = 2 (`w2` + `m0`)
    rcases w2Step_exec 0x05c6 8 8#32 true c2 im2 (by decide) lo2_dec_1.2.2.2.1 hld2 hnt2 hnp2 hc2_pc
      (by rw [hc2_x11, hc1w_x11, hc1_x11]; exact hX 2 (by decide)) with
      ⟨c2w, hex2w, hnt2w, hnp2w, hc2w_pc, hc2w_x2, hc2w_x11, hc2w_x8, hc2w_x9, _, hc2w_x13, hc2w_x5,
        hc2w_x6⟩
    rcases m0_exec c2w im2 m0 hld2 hnt2w hnp2w hc2w_pc
      (by rw [hc2w_x2, hc2_x2, hc1w_x2, hc1_x2]; exact hspS 2 (by decide)) with
      ⟨c3, im3, hex2m, him3, hld3, hnt3, hnp3, hc3_pc, hc3_x2, hc3_x11, hc3_x8, hc3_x9, hc3_x5,
        hc3_x6, hc3_gm⟩
    have hag23 : imemAgreeOutside im2 im3 (sp.toNat / 4) (sp.toNat / 4 + 12) := by
      rw [him3, hc2w_x2, hc2_x2, hc1w_x2, hc1_x2]
      have h2i : ((sp + 8#32).extractLsb' 2 10).toNat = sp.toNat / 4 + 2 := hspIdx 2 (by decide)
      exact imemAgreeOutside_writeWord (by omega) (by omega) _
    have hag03 := hag02.trans hag23
    -- k = 3 (`w2` + `m1`)
    rcases w2Step_exec 0x05fa 12 12#32 false c3 im3 (by decide) lo2_dec_1.2.2.2.2.2.1 hld3 hnt3 hnp3
      hc3_pc
      (by rw [hc3_x11, hc2w_x11, hc2_x11, hc1w_x11, hc1_x11]; exact hX 3 (by decide)) with
      ⟨c3w, hex3w, hnt3w, hnp3w, hc3w_pc, hc3w_x2, hc3w_x11, hc3w_x8, hc3w_x9, hc3w_gm, hc3w_x13,
        hc3w_x6, hc3w_x5⟩
    rcases m1_exec 0x0624 12 12#32 c3w im3 m1 (by decide) lo2_dec_1.2.2.2.2.2.2.1 hld3 hnt3w hnp3w
      hc3w_pc
      (by rw [hc3w_x2, hc3_x2, hc2w_x2, hc2_x2, hc1w_x2, hc1_x2]; exact hspS 3 (by decide)) with
      ⟨c4, im4, hex3m, him4, hld4, hnt4, hnp4, hc4_pc, hc4_x2, hc4_x11, hc4_x8, hc4_x9, hc4_x5,
        hc4_x6, hc4_gm⟩
    have hag34 : imemAgreeOutside im3 im4 (sp.toNat / 4) (sp.toNat / 4 + 12) := by
      rw [him4, hc3w_x2, hc3_x2, hc2w_x2, hc2_x2, hc1w_x2, hc1_x2]
      have h3i : ((sp + 12#32).extractLsb' 2 10).toNat = sp.toNat / 4 + 3 := hspIdx 3 (by decide)
      exact imemAgreeOutside_writeWord (by omega) (by omega) _
    have hag04 := hag03.trans hag34
    -- k = 4 (`w2` + `m1`)
    rcases w2Step_exec 0x0636 16 16#32 true c4 im4 (by decide) lo2_dec_1.2.2.2.2.2.2.2.1 hld4 hnt4
      hnp4 hc4_pc
      (by rw [hc4_x11, hc3w_x11, hc3_x11, hc2w_x11, hc2_x11, hc1w_x11,
        hc1_x11]; exact hX 4 (by decide)) with
      ⟨c4w, hex4w, hnt4w, hnp4w, hc4w_pc, hc4w_x2, hc4w_x11, hc4w_x8, hc4w_x9, hc4w_gm, hc4w_x13,
        hc4w_x5, hc4w_x6⟩
    rcases m1_exec 0x0660 16 16#32 c4w im4 m2 (by decide) lo2_dec_1.2.2.2.2.2.2.2.2 hld4 hnt4w hnp4w
      hc4w_pc
      (by rw [hc4w_x2, hc4_x2, hc3w_x2, hc3_x2, hc2w_x2, hc2_x2, hc1w_x2,
        hc1_x2]; exact hspS 4 (by decide)) with
      ⟨c5, im5, hex4m, him5, hld5, hnt5, hnp5, hc5_pc, hc5_x2, hc5_x11, hc5_x8, hc5_x9, hc5_x5,
        hc5_x6, hc5_gm⟩
    have hag45 : imemAgreeOutside im4 im5 (sp.toNat / 4) (sp.toNat / 4 + 12) := by
      rw [him5, hc4w_x2, hc4_x2, hc3w_x2, hc3_x2, hc2w_x2, hc2_x2, hc1w_x2, hc1_x2]
      have h4i : ((sp + 16#32).extractLsb' 2 10).toNat = sp.toNat / 4 + 4 := hspIdx 4 (by decide)
      exact imemAgreeOutside_writeWord (by omega) (by omega) _
    have hag05 := hag04.trans hag45
    -- k = 5 (`w2` + `m2`)
    rcases w2Step_exec 0x0672 20 20#32 false c5 im5 (by decide) lo2_dec_2.1 hld5 hnt5 hnp5 hc5_pc
      (by rw [hc5_x11, hc4w_x11, hc4_x11, hc3w_x11, hc3_x11, hc2w_x11, hc2_x11, hc1w_x11,
        hc1_x11]; exact hX 5 (by decide)) with
      ⟨c5w, hex5w, hnt5w, hnp5w, hc5w_pc, hc5w_x2, hc5w_x11, hc5w_x8, hc5w_x9, hc5w_gm, hc5w_x13,
        hc5w_x6, hc5w_x5⟩
    rcases m2_exec 0x069c .x13 (Or.inl rfl) 20 20#32 4 (Or.inr rfl) c5w im5 m3 h0 (by decide)
      lo2_dec_2.2.1
      hld5 hnt5w hnp5w hc5w_pc
      (by rw [hc5w_x2, hc5_x2, hc4w_x2, hc4_x2, hc3w_x2, hc3_x2, hc2w_x2, hc2_x2, hc1w_x2,
        hc1_x2]; exact hspS 5 (by decide)) with
      ⟨c6, im6, hex5m, him6, hld6, hnt6, hnp6, hc6_pc, hc6_x2, hc6_x11, hc6_x8, hc6_x9, hc6_x5,
        hc6_x6, hc6_gm⟩
    have hag56 : imemAgreeOutside im5 im6 (sp.toNat / 4) (sp.toNat / 4 + 12) := by
      rw [him6, hc5w_x2, hc5_x2, hc4w_x2, hc4_x2, hc3w_x2, hc3_x2, hc2w_x2, hc2_x2, hc1w_x2, hc1_x2]
      have h5i : ((sp + 20#32).extractLsb' 2 10).toNat = sp.toNat / 4 + 5 := hspIdx 5 (by decide)
      exact imemAgreeOutside_writeWord (by omega) (by omega) _
    have hag06 := hag05.trans hag56
    -- k = 6 (`w2` + `m2`)
    rcases w2Step_exec 0x06ba 24 24#32 true c6 im6 (by decide) lo2_dec_2.2.2.1 hld6 hnt6 hnp6 hc6_pc
      (by rw [hc6_x11, hc5w_x11, hc5_x11, hc4w_x11, hc4_x11, hc3w_x11, hc3_x11, hc2w_x11, hc2_x11,
        hc1w_x11, hc1_x11]; exact hX 6 (by decide)) with
      ⟨c6w, hex6w, hnt6w, hnp6w, hc6w_pc, hc6w_x2, hc6w_x11, hc6w_x8, hc6w_x9, hc6w_gm, hc6w_x13,
        hc6w_x5, hc6w_x6⟩
    rcases m2_exec 0x06e4 .x13 (Or.inl rfl) 24 24#32 4 (Or.inr rfl) c6w im6 m4 h1 (by decide)
      lo2_dec_2.2.2.2.1
      hld6 hnt6w hnp6w hc6w_pc
      (by rw [hc6w_x2, hc6_x2, hc5w_x2, hc5_x2, hc4w_x2, hc4_x2, hc3w_x2, hc3_x2, hc2w_x2, hc2_x2,
        hc1w_x2, hc1_x2]; exact hspS 6 (by decide)) with
      ⟨c7, im7, hex6m, him7, hld7, hnt7, hnp7, hc7_pc, hc7_x2, hc7_x11, hc7_x8, hc7_x9, hc7_x5,
        hc7_x6, hc7_gm⟩
    have hag67 : imemAgreeOutside im6 im7 (sp.toNat / 4) (sp.toNat / 4 + 12) := by
      rw [him7, hc6w_x2, hc6_x2, hc5w_x2, hc5_x2, hc4w_x2, hc4_x2, hc3w_x2, hc3_x2, hc2w_x2, hc2_x2,
        hc1w_x2, hc1_x2]
      have h6i : ((sp + 24#32).extractLsb' 2 10).toNat = sp.toNat / 4 + 6 := hspIdx 6 (by decide)
      exact imemAgreeOutside_writeWord (by omega) (by omega) _
    have hag07 := hag06.trans hag67
    -- k = 7 (`w2` + `m2`)
    rcases w2Step_exec 0x0702 28 28#32 false c7 im7 (by decide) lo2_dec_2.2.2.2.2.1 hld7 hnt7 hnp7
      hc7_pc
      (by rw [hc7_x11, hc6w_x11, hc6_x11, hc5w_x11, hc5_x11, hc4w_x11, hc4_x11, hc3w_x11, hc3_x11,
        hc2w_x11, hc2_x11, hc1w_x11, hc1_x11]; exact hX 7 (by decide)) with
      ⟨c7w, hex7w, hnt7w, hnp7w, hc7w_pc, hc7w_x2, _, _, _, hc7w_gm, hc7w_x13, hc7w_x6, hc7w_x5⟩
    rcases m2_exec 0x072c .x13 (Or.inl rfl) 28 28#32 2 (Or.inl rfl) c7w im7 m5 h2 (by decide)
      lo2_dec_2.2.2.2.2.2.1
      hld7 hnt7w hnp7w hc7w_pc
      (by rw [hc7w_x2, hc7_x2, hc6w_x2, hc6_x2, hc5w_x2, hc5_x2, hc4w_x2, hc4_x2, hc3w_x2, hc3_x2,
        hc2w_x2, hc2_x2, hc1w_x2, hc1_x2]; exact hspS 7 (by decide)) with
      ⟨c8, im8, hex7m, him8, hld8, hnt8, hnp8, hc8_pc, hc8_x2, _, _, _, hc8_x5, hc8_x6, hc8_gm⟩
    have hag78 : imemAgreeOutside im7 im8 (sp.toNat / 4) (sp.toNat / 4 + 12) := by
      rw [him8, hc7w_x2, hc7_x2, hc6w_x2, hc6_x2, hc5w_x2, hc5_x2, hc4w_x2, hc4_x2, hc3w_x2, hc3_x2,
        hc2w_x2, hc2_x2, hc1w_x2, hc1_x2]
      have h7i : ((sp + 28#32).extractLsb' 2 10).toNat = sp.toNat / 4 + 7 := hspIdx 7 (by decide)
      exact imemAgreeOutside_writeWord (by omega) (by omega) _
    have hag08 := hag07.trans hag78
    -- k = 8, 9 (`FUSED_REG_MERGE` on `.x6`, `.x5`), k = 10, 11 (`hiStep`)
    have hc8_sp : c8.regs.X2 = sp := by
      rw [hc8_x2, hc7w_x2, hc7_x2, hc6w_x2, hc6_x2, hc5w_x2, hc5_x2, hc4w_x2, hc4_x2, hc3w_x2,
        hc3_x2, hc2w_x2, hc2_x2, hc1w_x2, hc1_x2]
    rcases m2_exec 0x0748 .x6 (Or.inr (Or.inl rfl)) 32 32#32 2 (Or.inl rfl) c8 im8 m6 h3 (by decide)
      lo2_dec_2.2.2.2.2.2.2.1 hld8 hnt8 hnp8 hc8_pc (by rw [hc8_sp]; exact hspS 8 (by decide)) with
      ⟨c9, im9, hex8m, him9, hld9, hnt9, hnp9, hc9_pc, hc9_x2, _, _, _, hc9_x5, _, hc9_gm⟩
    have hag89 : imemAgreeOutside im8 im9 (sp.toNat / 4) (sp.toNat / 4 + 12) := by
      rw [him9, hc8_sp]
      have h8i : ((sp + 32#32).extractLsb' 2 10).toNat = sp.toNat / 4 + 8 := hspIdx 8 (by decide)
      exact imemAgreeOutside_writeWord (by omega) (by omega) _
    rcases m2_exec 0x0764 .x5 (Or.inr (Or.inr rfl)) 36 36#32 2 (Or.inl rfl) c9 im9 m7 h4 (by decide)
      lo2_dec_2.2.2.2.2.2.2.2.1 hld9 hnt9 hnp9 hc9_pc
      (by rw [hc9_x2, hc8_sp]; exact hspS 9 (by decide)) with
      ⟨c10, im10, hex9m, him10, hld10, hnt10, hnp10, hc10_pc, hc10_x2, _, _, _, _, _, hc10_gm⟩
    have hag9_10 : imemAgreeOutside im9 im10 (sp.toNat / 4) (sp.toNat / 4 + 12) := by
      rw [him10, hc9_x2, hc8_sp]
      have h9i : ((sp + 36#32).extractLsb' 2 10).toNat = sp.toNat / 4 + 9 := hspIdx 9 (by decide)
      exact imemAgreeOutside_writeWord (by omega) (by omega) _
    rcases hiStep_exec 0x0780 40 40#32 c10 im10 m8 h5 (by decide) lo2_dec_2.2.2.2.2.2.2.2.2.1
      hld10 hnt10 hnp10 hc10_pc (by rw [hc10_x2, hc9_x2, hc8_sp]; exact hspS 10 (by decide)) with
      ⟨c11, im11, hex10, him11, hld11, hnt11, hnp11, hc11_pc, hc11_x2, hc11_gm⟩
    have hag10_11 : imemAgreeOutside im10 im11 (sp.toNat / 4) (sp.toNat / 4 + 12) := by
      rw [him11, hc10_x2, hc9_x2, hc8_sp]
      have h10i : ((sp + 40#32).extractLsb' 2 10).toNat = sp.toNat / 4 + 10 := hspIdx 10 (by decide)
      exact imemAgreeOutside_writeWord (by omega) (by omega) _
    rcases hiStep_exec 0x0798 44 44#32 c11 im11 m9 h6 (by decide) lo2_dec_2.2.2.2.2.2.2.2.2.2.1
      hld11 hnt11 hnp11 hc11_pc
      (by rw [hc11_x2, hc10_x2, hc9_x2, hc8_sp]; exact hspS 11 (by decide)) with
      ⟨c12, im12, hex11, him12, hld12, hnt12, hnp12, hc12_pc, hc12_x2, hc12_gm⟩
    have hag11_12 : imemAgreeOutside im11 im12 (sp.toNat / 4) (sp.toNat / 4 + 12) := by
      rw [him12, hc11_x2, hc10_x2, hc9_x2, hc8_sp]
      have h11i : ((sp + 44#32).extractLsb' 2 10).toNat = sp.toNat / 4 + 11 := hspIdx 11 (by decide)
      exact imemAgreeOutside_writeWord (by omega) (by omega) _
    have hag0_12 : imemAgreeOutside im0 im12 (sp.toNat / 4) (sp.toNat / 4 + 12) :=
      (((hag08.trans hag89).trans hag9_10).trans hag10_11).trans hag11_12
    -- k = 12..15 + tail -> `c3_reduce512_exec`
    have hc12_sp : c12.regs.X2 = sp := by rw [hc12_x2, hc11_x2, hc10_x2, hc9_x2, hc8_sp]
    rcases lo2Tail_exec c12 im12 m10 h7 h8 h9 h10 hld12 hnt12 hnp12 hc12_pc
      (by rw [hc12_sp]; exact isLocalWordAddr_ofs_l2 sp 48 (by omega) hspAl' (by decide)) with
      ⟨c13, hex12, hnt13, hnp13, hc13_pc, hc13_x2, hc13_x11, hc13_x1, hc13_x10, hc13_hi⟩
    rw [hc12_sp] at hc13_x2 hc13_x1 hc13_x10
    have hra12 : im12.readWord ((sp + 48#32).extractLsb' 2 10) =
        im0.readWord ((sp + 48#32).extractLsb' 2 10) :=
      hag0_12 _ (Or.inr (by
        have h12 := hspIdx 12 (by decide)
        rw [show BitVec.ofNat 32 (4 * 12) = 48#32 from rfl] at h12; omega))
    rw [hra12] at hc13_x1
    have hcallerNat : (sp + 56#32).toNat = sp.toNat + 56 := by
      rw [BitVec.toNat_add]; have : (56#32 : BitVec 32).toNat = 56 := rfl; omega
    rcases c3_reduce512_exec c13 im12 hld12 hnt13 hnp13 hc13_pc hc13_x11
      (by rw [hc13_x2]; exact hspLo') (by rw [hc13_x2]; omega) (by rw [hc13_x2]; exact hspAl')
      (by rw [hc13_x10, hcallerNat]; omega) (by rw [hc13_x10, hcallerNat]; omega)
      (by rw [hc13_x10, hcallerNat]; omega)
      (Or.inr (by rw [hc13_x2, hc13_x10, hcallerNat]; omega)) with
      ⟨c14, im14, hex13, hld14, hag12_14, hred14, hnt14, hnp14, hc14_pc, hc14_x1, hc14_x2, _, _⟩
    rw [hc13_x10] at hag12_14 hred14
    rw [hc13_x1] at hc14_pc hc14_x1
    rw [hc13_x2] at hred14 hc14_x2
    rw [hc13_hi] at hred14
    -- Assemble all 12 stack words `im12[0..11]` + `c13[x3, em, x6, x13]` = `mulLo2Merge16`
    have hspList : readWords im12 sp 12 =
        [(bv32W2Step (im0.readWord ((sp + 88#32).extractLsb' 2 10))
            (im0.readWord ((sp + 92#32).extractLsb' 2 10))
            (im0.readWord ((sp + 120#32).extractLsb' 2 10)) 0#32 0#32).1,
         c1w.regs.X13,
         (mergeAdd3 c2w.regs.X13 m0 0#32 0#32).1,
         (mergeAdd3 c3w.regs.X13 m1 0#32 c3w.gpioMask).1,
         (mergeAdd3 c4w.regs.X13 m2 0#32 c4w.gpioMask).1,
         (mergeAdd3 c5w.regs.X13 m3 h0 c5w.gpioMask).1,
         (mergeAdd3 c6w.regs.X13 m4 h1 c6w.gpioMask).1,
         (mergeAdd3 c7w.regs.X13 m5 h2 c7w.gpioMask).1,
         (mergeAdd3 c8.regs.X6 m6 h3 c8.gpioMask).1,
         (mergeAdd3 c9.regs.X5 m7 h4 c9.gpioMask).1,
         (mergeAdd3 0#32 m8 h5 c10.gpioMask).1,
         (mergeAdd3 0#32 m9 h6 c11.gpioMask).1] := by
      rw [hc1w_x2, hc1_x2] at him2
      rw [hc2w_x2, hc2_x2, hc1w_x2, hc1_x2] at him3
      rw [hc3w_x2, hc3_x2, hc2w_x2, hc2_x2, hc1w_x2, hc1_x2] at him4
      rw [hc4w_x2, hc4_x2, hc3w_x2, hc3_x2, hc2w_x2, hc2_x2, hc1w_x2, hc1_x2] at him5
      rw [hc5w_x2, hc5_x2, hc4w_x2, hc4_x2, hc3w_x2, hc3_x2, hc2w_x2, hc2_x2, hc1w_x2,
        hc1_x2] at him6
      rw [hc6w_x2, hc6_x2, hc5w_x2, hc5_x2, hc4w_x2, hc4_x2, hc3w_x2, hc3_x2, hc2w_x2, hc2_x2,
        hc1w_x2, hc1_x2] at him7
      rw [hc7w_x2, hc7_x2, hc6w_x2, hc6_x2, hc5w_x2, hc5_x2, hc4w_x2, hc4_x2, hc3w_x2, hc3_x2,
        hc2w_x2, hc2_x2, hc1w_x2, hc1_x2] at him8
      rw [hc8_sp] at him9
      rw [hc9_x2, hc8_sp] at him10
      rw [hc10_x2, hc9_x2, hc8_sp] at him11
      rw [hc11_x2, hc10_x2, hc9_x2, hc8_sp] at him12
      dsimp only [getSReg, BioRegs.get] at him6 him7 him8 him9 him10
      have hr12 : readWords im12 sp 12 =
          [im12.readWord ((sp + BitVec.ofNat 32 (4 * 0)).extractLsb' 2 10),
           im12.readWord ((sp + BitVec.ofNat 32 (4 * 1)).extractLsb' 2 10),
           im12.readWord ((sp + BitVec.ofNat 32 (4 * 2)).extractLsb' 2 10),
           im12.readWord ((sp + BitVec.ofNat 32 (4 * 3)).extractLsb' 2 10),
           im12.readWord ((sp + BitVec.ofNat 32 (4 * 4)).extractLsb' 2 10),
           im12.readWord ((sp + BitVec.ofNat 32 (4 * 5)).extractLsb' 2 10),
           im12.readWord ((sp + BitVec.ofNat 32 (4 * 6)).extractLsb' 2 10),
           im12.readWord ((sp + BitVec.ofNat 32 (4 * 7)).extractLsb' 2 10),
           im12.readWord ((sp + BitVec.ofNat 32 (4 * 8)).extractLsb' 2 10),
           im12.readWord ((sp + BitVec.ofNat 32 (4 * 9)).extractLsb' 2 10),
           im12.readWord ((sp + BitVec.ofNat 32 (4 * 10)).extractLsb' 2 10),
           im12.readWord ((sp + BitVec.ofNat 32 (4 * 11)).extractLsb' 2 10)] := by
        simp only [readWords, BitVec.add_assoc, show BitVec.ofNat 32 (4 * 0) = 0#32 from rfl,
          BitVec.add_zero]; rfl
      rw [hr12]
      have him1' : im1 = im0.writeWord ((sp + BitVec.ofNat 32 (4 * 0)).extractLsb' 2 10)
          (bv32W2Step (im0.readWord ((sp + 88#32).extractLsb' 2 10))
            (im0.readWord ((sp + 92#32).extractLsb' 2 10))
            (im0.readWord ((sp + 120#32).extractLsb' 2 10)) 0#32 0#32).1 := by
        rw [show BitVec.ofNat 32 (4 * 0) = 0#32 from rfl, BitVec.add_zero]; exact him1
      exact readWord_write12 im0 (fun k => (sp + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10)
        _ _ _ _ _ _ _ _ _ _ _ _ hne im1 im2 im3 im4 im5 im6 im7 im8 im9 im10 im11 im12
        him1' him2 him3 him4 him5 him6 him7 him8 him9 him10 him11 him12
    have h16Eq : readWords im12 sp 12 ++
        [(mergeAdd3 0#32 m10 h7 c12.gpioMask).1,
         (mergeAdd3 0#32 0#32 h8 (mergeAdd3 0#32 m10 h7 c12.gpioMask).2).1,
         (mergeAdd3 0#32 0#32 h9 (mergeAdd3 0#32 0#32 h8 (mergeAdd3 0#32 m10 h7
           c12.gpioMask).2).2).1,
         h10 + (mergeAdd3 0#32 0#32 h9 (mergeAdd3 0#32 0#32 h8 (mergeAdd3 0#32 m10 h7
           c12.gpioMask).2).2).2] =
        mulLo2Merge16 (readWords im0 (sp + 120#32) 8)
          (im0.readWord ((sp + 88#32).extractLsb' 2 10))
          (im0.readWord ((sp + 92#32).extractLsb' 2 10))
          [m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10]
          [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10] := by
      have hr8x : readWords im0 (sp + 120#32) 8 =
          [im0.readWord ((sp + 120#32).extractLsb' 2 10),
           im0.readWord ((sp + 120#32 + 4#32).extractLsb' 2 10),
           im0.readWord ((sp + 120#32 + 8#32).extractLsb' 2 10),
           im0.readWord ((sp + 120#32 + 12#32).extractLsb' 2 10),
           im0.readWord ((sp + 120#32 + 16#32).extractLsb' 2 10),
           im0.readWord ((sp + 120#32 + 20#32).extractLsb' 2 10),
           im0.readWord ((sp + 120#32 + 24#32).extractLsb' 2 10),
           im0.readWord ((sp + 120#32 + 28#32).extractLsb' 2 10)] := by
        simp only [readWords, BitVec.add_assoc]; rfl
      simp only [Bool.false_eq_true, ↓reduceIte] at hc1w_x13 hc1w_x5 hc1w_x6
      simp only [↓reduceIte] at hc2w_x13 hc2w_x5 hc2w_x6
      simp only [Bool.false_eq_true, ↓reduceIte] at hc3w_x13 hc3w_x5 hc3w_x6
      simp only [↓reduceIte] at hc4w_x13 hc4w_x5 hc4w_x6
      simp only [Bool.false_eq_true, ↓reduceIte] at hc5w_x13 hc5w_x5 hc5w_x6
      simp only [↓reduceIte] at hc6w_x13 hc6w_x5 hc6w_x6
      simp only [Bool.false_eq_true, ↓reduceIte] at hc7w_x13 hc7w_x5 hc7w_x6
      let t0 := im0.readWord ((sp + 88#32).extractLsb' 2 10)
      let t1 := im0.readWord ((sp + 92#32).extractLsb' 2 10)
      let xw (k : Nat) := im0.readWord ((sp + 120#32 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10)
      have hw1 : c1w.regs.X13 = (bv32W2Step t0 t1 (xw 1) c1.regs.X5 c1.regs.X6).1 ∧
          c1w.regs.X5 = (bv32W2Step t0 t1 (xw 1) c1.regs.X5 c1.regs.X6).2.2 ∧
          c1w.regs.X6 = (bv32W2Step t0 t1 (xw 1) c1.regs.X5 c1.regs.X6).2.1 := by
        simp only [hc1w_x13, hc1w_x5, hc1w_x6, hc1_x11, hc1_x8, hc1_x9,
          hxRd im1 hag01 1 (by decide), and_self, t0, t1, xw]
      have h2r : c2.regs.X11 = sp + 120#32 ∧ c2.regs.X8 = t0 ∧ c2.regs.X9 = t1 :=
        ⟨by rw [hc2_x11, hc1w_x11, hc1_x11], by rw [hc2_x8, hc1w_x8, hc1_x8],
         by rw [hc2_x9, hc1w_x9, hc1_x9]⟩
      have hw2 : c2w.regs.X13 = (bv32W2Step t0 t1 (xw 2) c1w.regs.X6 c1w.regs.X5).1 ∧
          c2w.regs.X5 = (bv32W2Step t0 t1 (xw 2) c1w.regs.X6 c1w.regs.X5).2.1 ∧
          c2w.regs.X6 = (bv32W2Step t0 t1 (xw 2) c1w.regs.X6 c1w.regs.X5).2.2 := by
        simp only [hc2w_x13, hc2w_x5, hc2w_x6, h2r.1, h2r.2.1, h2r.2.2,
          hxRd im2 hag02 2 (by decide), hc2_x6, hc2_x5, and_self, xw]
      have h3r : c3.regs.X11 = sp + 120#32 ∧ c3.regs.X8 = t0 ∧ c3.regs.X9 = t1 :=
        ⟨by rw [hc3_x11, hc2w_x11, h2r.1], by rw [hc3_x8, hc2w_x8, h2r.2.1],
         by rw [hc3_x9, hc2w_x9, h2r.2.2]⟩
      have hw3 : c3w.regs.X13 = (bv32W2Step t0 t1 (xw 3) c2w.regs.X5 c2w.regs.X6).1 ∧
          c3w.regs.X6 = (bv32W2Step t0 t1 (xw 3) c2w.regs.X5 c2w.regs.X6).2.1 ∧
          c3w.regs.X5 = (bv32W2Step t0 t1 (xw 3) c2w.regs.X5 c2w.regs.X6).2.2 := by
        simp only [hc3w_x13, hc3w_x6, hc3w_x5, h3r.1, h3r.2.1, h3r.2.2,
          hxRd im3 hag03 3 (by decide), hc3_x5, hc3_x6, and_self, xw]
      have h4r : c4.regs.X11 = sp + 120#32 ∧ c4.regs.X8 = t0 ∧ c4.regs.X9 = t1 :=
        ⟨by rw [hc4_x11, hc3w_x11, h3r.1], by rw [hc4_x8, hc3w_x8, h3r.2.1],
         by rw [hc4_x9, hc3w_x9, h3r.2.2]⟩
      have hw4 : c4w.regs.X13 = (bv32W2Step t0 t1 (xw 4) c3w.regs.X6 c3w.regs.X5).1 ∧
          c4w.regs.X5 = (bv32W2Step t0 t1 (xw 4) c3w.regs.X6 c3w.regs.X5).2.1 ∧
          c4w.regs.X6 = (bv32W2Step t0 t1 (xw 4) c3w.regs.X6 c3w.regs.X5).2.2 := by
        simp only [hc4w_x13, hc4w_x5, hc4w_x6, h4r.1, h4r.2.1, h4r.2.2,
          hxRd im4 hag04 4 (by decide), hc4_x6, hc4_x5, and_self, xw]
      have h5r : c5.regs.X11 = sp + 120#32 ∧ c5.regs.X8 = t0 ∧ c5.regs.X9 = t1 :=
        ⟨by rw [hc5_x11, hc4w_x11, h4r.1], by rw [hc5_x8, hc4w_x8, h4r.2.1],
         by rw [hc5_x9, hc4w_x9, h4r.2.2]⟩
      have hw5 : c5w.regs.X13 = (bv32W2Step t0 t1 (xw 5) c4w.regs.X5 c4w.regs.X6).1 ∧
          c5w.regs.X6 = (bv32W2Step t0 t1 (xw 5) c4w.regs.X5 c4w.regs.X6).2.1 ∧
          c5w.regs.X5 = (bv32W2Step t0 t1 (xw 5) c4w.regs.X5 c4w.regs.X6).2.2 := by
        simp only [hc5w_x13, hc5w_x6, hc5w_x5, h5r.1, h5r.2.1, h5r.2.2,
          hxRd im5 hag05 5 (by decide), hc5_x5, hc5_x6, and_self, xw]
      have h6r : c6.regs.X11 = sp + 120#32 ∧ c6.regs.X8 = t0 ∧ c6.regs.X9 = t1 :=
        ⟨by rw [hc6_x11, hc5w_x11, h5r.1], by rw [hc6_x8, hc5w_x8, h5r.2.1],
         by rw [hc6_x9, hc5w_x9, h5r.2.2]⟩
      have hw6 : c6w.regs.X13 = (bv32W2Step t0 t1 (xw 6) c5w.regs.X6 c5w.regs.X5).1 ∧
          c6w.regs.X5 = (bv32W2Step t0 t1 (xw 6) c5w.regs.X6 c5w.regs.X5).2.1 ∧
          c6w.regs.X6 = (bv32W2Step t0 t1 (xw 6) c5w.regs.X6 c5w.regs.X5).2.2 := by
        simp only [hc6w_x13, hc6w_x5, hc6w_x6, h6r.1, h6r.2.1, h6r.2.2,
          hxRd im6 hag06 6 (by decide), hc6_x6 (by decide), hc6_x5 (by decide), and_self, xw]
      have h7r : c7.regs.X11 = sp + 120#32 ∧ c7.regs.X8 = t0 ∧ c7.regs.X9 = t1 :=
        ⟨by rw [hc7_x11, hc6w_x11, h6r.1], by rw [hc7_x8, hc6w_x8, h6r.2.1],
         by rw [hc7_x9, hc6w_x9, h6r.2.2]⟩
      have hw7 : c7w.regs.X13 = (bv32W2Step t0 t1 (xw 7) c6w.regs.X5 c6w.regs.X6).1 ∧
          c7w.regs.X6 = (bv32W2Step t0 t1 (xw 7) c6w.regs.X5 c6w.regs.X6).2.1 ∧
          c7w.regs.X5 = (bv32W2Step t0 t1 (xw 7) c6w.regs.X5 c6w.regs.X6).2.2 := by
        simp only [hc7w_x13, hc7w_x6, hc7w_x5, h7r.1, h7r.2.1, h7r.2.2,
          hxRd im7 hag07 7 (by decide), hc7_x5 (by decide), hc7_x6 (by decide), and_self, xw]
      have hgm : c3w.gpioMask = (mergeAdd3 c2w.regs.X13 m0 0#32 0#32).2 ∧
          c4w.gpioMask = (mergeAdd3 c3w.regs.X13 m1 0#32 c3w.gpioMask).2 ∧
          c5w.gpioMask = (mergeAdd3 c4w.regs.X13 m2 0#32 c4w.gpioMask).2 ∧
          c6w.gpioMask = (mergeAdd3 c5w.regs.X13 m3 h0 c5w.gpioMask).2 ∧
          c7w.gpioMask = (mergeAdd3 c6w.regs.X13 m4 h1 c6w.gpioMask).2 ∧
          c8.gpioMask = (mergeAdd3 c7w.regs.X13 m5 h2 c7w.gpioMask).2 ∧
          c9.gpioMask = (mergeAdd3 c8.regs.X6 m6 h3 c8.gpioMask).2 ∧
          c10.gpioMask = (mergeAdd3 c9.regs.X5 m7 h4 c9.gpioMask).2 :=
        ⟨by rw [hc3w_gm, hc3_gm], by rw [hc4w_gm, hc4_gm], by rw [hc5w_gm, hc5_gm],
         by rw [hc6w_gm, hc6_gm]; rfl, by rw [hc7w_gm, hc7_gm]; rfl,
         by rw [hc8_gm]; rfl, by rw [hc9_gm]; rfl, by rw [hc10_gm]; rfl⟩
      have h86 : c8.regs.X6 = c7w.regs.X6 := hc8_x6 (by decide)
      have h95 : c9.regs.X5 = c7w.regs.X5 := by rw [hc9_x5 (by decide), hc8_x5 (by decide)]
      rw [hspList, hr8x]
      dsimp only [mulLo2Merge16, mul2RowsAux]
      simp only [List.cons_append, List.nil_append,
        hc12_gm, hc11_gm, hgm.2.2.2.2.2.2.2, h95, hgm.2.2.2.2.2.2.1, h86,
        hgm.2.2.2.2.2.1, hgm.2.2.2.2.1, hgm.2.2.2.1, hgm.2.2.1, hgm.2.1, hgm.1,
        hw7.1, hw7.2.1, hw7.2.2, hw6.1, hw6.2.1, hw6.2.2, hw5.1, hw5.2.1, hw5.2.2,
        hw4.1, hw4.2.1, hw4.2.2, hw3.1, hw3.2.1, hw3.2.2, hw2.1, hw2.2.1, hw2.2.2,
        hw1.1, hw1.2.1, hw1.2.2, hc1_x5, hc1_x6, t0, t1, xw, sp]
    rw [h16Eq] at hred14
    have hcomp := ((((((((((((((((((((hex0.trans hex1w).trans hex1s).trans hex2w).trans hex2m).trans
      hex3w).trans hex3m).trans hex4w).trans hex4m).trans hex5w).trans hex5m).trans
      hex6w).trans hex6m).trans hex7w).trans hex7m).trans hex8m).trans hex9m).trans
      hex10).trans hex11).trans hex12).trans hex13)
    have hspNatEq : sp.toNat = c0.regs.X2.toNat := rfl
    refine ⟨c14, im14, ?_, hld14,
      fun idx hspOut hdOut => by
        rw [hag12_14 idx (by rw [hcallerNat, hspNatEq]; omega), hag0_12 idx hspOut],
      hred14, hnt14, hnp14, hc14_pc, hc14_x1, hc14_x2⟩
    dsimp only [c3MulLo2Tr, lo2W2Tr, lo2M1Tr, lo2M2Tr, lo2HiTr]
    simpa only [List.append_assoc] using hcomp

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio
