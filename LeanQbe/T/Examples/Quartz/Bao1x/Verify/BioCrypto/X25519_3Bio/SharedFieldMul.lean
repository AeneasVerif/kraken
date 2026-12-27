/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.Common
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.SharedReduce
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.FeMulWin4Math
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.StepEngine

/-!
# Shared 4-Limb Sliding-Window `fe_mul` for All 3 Cores (`X25519_3Bio.SharedFieldMul`)

Unified `CoreExec` machine-code verification (ZERO `Kraken` types in public signatures) for all
5 `MUL_WIN4` entry points across `x25519_3core_c{0,1,2}`:
- Core 0 `fe_mul` (`0x0108`): memory `a`, memory `b`
- Core 1 `fe_mul` (`0x01c4`): FIFO1 `a`, memory `b`
- Core 1 `fe_mul_bfifo` (`0x0008`): FIFO1 `a`, FIFO3 `b` (stored to `a2`)
- Core 2 `fe_mul` (`0x0024`): FIFO2 `a`, memory `b`
- Core 2 `fe_mul_mem` (`0x0008`): memory `a`, memory `b`
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
open LeanQbe.T.Examples.Bignum (p25519)

/-! ## 1. Pure Arithmetic Bridge to `FeMulWin4Math` -/

private theorem addr_add_toNat {a : BitVec 32} {k : Nat} (h : a.toNat + k < 2 ^ 32) :
    (a + BitVec.ofNat 32 k).toNat = a.toNat + k := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem addr_sub_toNat {a : BitVec 32} {k : Nat} (hk0 : 0 < k) (hk : k ≤ a.toNat)
    (hk32 : k < 2 ^ 32) :
    (a + BitVec.ofNat 32 (2 ^ 32 - k)).toNat = a.toNat - k := by
  have ha := a.isLt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 ^ 32 - k < 2 ^ 32)]
  rw [show a.toNat + (2 ^ 32 - k) = (a.toNat - k) + 2 ^ 32 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]

private theorem addr_wordIdx_toNat {a : BitVec 32} (h : a.toNat < 0x1000) :
    (a.extractLsb' 2 10).toNat = a.toNat / 4 := by
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega

private theorem limbs32Val_eq_evalLimbs32 (ws : List (BitVec 32)) :
    limbs32Val ws = evalLimbs32 (ws.map BitVec.toNat) := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [limbs32Val, evalLimbs32, ih]

private theorem limbs32Bounded_map_toNat (ws : List (BitVec 32)) :
    Limbs32Bounded (ws.map BitVec.toNat) := by
  intro x hx
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hx
  exact w.isLt

private theorem ite_bv1_toNat (c : Bool) :
    (if c then (1#32 : BitVec 32) else 0#32).toNat = if c then 1 else 0 := by
  cases c <;> rfl

private theorem wmac_bv_eq_wmacPP (ai bj w cin : BitVec 32) :
    let a3 := ai * bj + cin
    let w' := w + a3
    let cOut := Kraken.RISCV.rvMulhu ai bj +
      (if a3.ult cin then 1#32 else 0#32) + (if w'.ult a3 then 1#32 else 0#32)
    w'.toNat = (wmacPP ai.toNat bj.toNat w.toNat cin.toNat).1 ∧
    cOut.toNat = (wmacPP ai.toNat bj.toNat w.toNat cin.toNat).2 := by
  dsimp only [wmacPP]
  have hmul := bv32_mul_mulhu_eq ai bj
  have hc1 := bv32_add_carry_eq (ai * bj) cin
  have hc2 := bv32_add_carry_eq w (ai * bj + cin)
  have hai := ai.isLt; have hbj := bj.isLt; have hw := w.isLt; have hcin := cin.isLt
  have hlo : (ai * bj).toNat = (ai.toNat * bj.toNat) % 2 ^ 32 := by simp [BitVec.toNat_mul]
  have hhi : (Kraken.RISCV.rvMulhu ai bj).toNat = (ai.toNat * bj.toNat) / 2 ^ 32 := by omega
  have hs1 : (ai * bj + cin).toNat = ((ai.toNat * bj.toNat) % 2 ^ 32 + cin.toNat) % 2 ^ 32 := by
    rw [BitVec.toNat_add, hlo]
  have hs2 : (w + (ai * bj + cin)).toNat =
      (w.toNat + ((ai.toNat * bj.toNat) % 2 ^ 32 + cin.toNat) % 2 ^ 32) % 2 ^ 32 := by
    rw [BitVec.toNat_add, hs1]
  have hu1 : (ai * bj + cin).ult cin = decide ((ai * bj + cin).toNat < cin.toNat) := by
    simp [BitVec.ult]
  have hu2 : (w + (ai * bj + cin)).ult (ai * bj + cin) =
      decide ((w + (ai * bj + cin)).toNat < (ai * bj + cin).toNat) := by
    simp [BitVec.ult]
  have hprod : ai.toNat * bj.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  refine ⟨hs2, ?_⟩
  rw [BitVec.toNat_add, BitVec.toNat_add, ite_bv1_toNat, ite_bv1_toNat, hu1, hu2, hhi, hs1, hs2]
  have hlt1 : (ai.toNat * bj.toNat) / 2 ^ 32 ≤ 2 ^ 32 - 2 := by omega
  split <;> split <;> simp_all <;> omega

private theorem p1_first_bv_eq_wmacPP (a0 bj w0 : BitVec 32) :
    let a3 := a0 * bj + w0
    let cOut := Kraken.RISCV.rvMulhu a0 bj + (if a3.ult w0 then 1#32 else 0#32)
    a3.toNat = (wmacPP a0.toNat bj.toNat 0 w0.toNat).1 ∧
    cOut.toNat = (wmacPP a0.toNat bj.toNat 0 w0.toNat).2 := by
  have h := wmac_bv_eq_wmacPP a0 bj 0#32 w0
  dsimp only at h
  have hz : (0#32 + (a0 * bj + w0)) = a0 * bj + w0 := BitVec.zero_add _
  have hu : (a0 * bj + w0).ult (a0 * bj + w0) = false := by simp [BitVec.ult]
  rw [hz, hu] at h
  simpa using h

private theorem p2_first_bv_eq_wmacPP (a0 bj prev w0 : BitVec 32) :
    let s1 := a0 * bj + prev
    let s2 := s1 + w0
    let cOut := Kraken.RISCV.rvMulhu a0 bj +
      (if s1.ult prev then 1#32 else 0#32) + (if s2.ult w0 then 1#32 else 0#32)
    s2.toNat = (wmacPP a0.toNat bj.toNat prev.toNat w0.toNat).1 ∧
    cOut.toNat = (wmacPP a0.toNat bj.toNat prev.toNat w0.toNat).2 := by
  have h1 := wmac_bv_eq_wmacPP a0 bj prev w0
  have h2 := wmacPP_exact a0.toNat bj.toNat prev.toNat w0.toNat a0.isLt bj.isLt prev.isLt w0.isLt
  have hmul := bv32_mul_mulhu_eq a0 bj
  have hc1 := bv32_add_carry_eq (a0 * bj) prev
  have hc2 := bv32_add_carry_eq (a0 * bj + prev) w0
  have ha0 := a0.isLt; have hbj := bj.isLt; have hp := prev.isLt; have hw := w0.isLt
  have hprod : a0.toNat * bj.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hs2 : (a0 * bj + prev + w0).toNat + 2 ^ 32 *
      ((Kraken.RISCV.rvMulhu a0 bj).toNat +
        (if (a0 * bj + prev).ult prev then (1#32 : BitVec 32) else 0#32).toNat +
        (if (a0 * bj + prev + w0).ult w0 then (1#32 : BitVec 32) else 0#32).toNat) =
      a0.toNat * bj.toNat + prev.toNat + w0.toNat := by
    rw [ite_bv1_toNat, ite_bv1_toNat]; omega
  have hlt : (Kraken.RISCV.rvMulhu a0 bj).toNat +
      (if (a0 * bj + prev).ult prev then (1#32 : BitVec 32) else 0#32).toNat +
      (if (a0 * bj + prev + w0).ult w0 then (1#32 : BitVec 32) else 0#32).toNat < 2 ^ 32 := by
    omega
  have hcN : (Kraken.RISCV.rvMulhu a0 bj +
      (if (a0 * bj + prev).ult prev then 1#32 else 0#32) +
      (if (a0 * bj + prev + w0).ult w0 then 1#32 else 0#32)).toNat =
      (Kraken.RISCV.rvMulhu a0 bj).toNat +
      (if (a0 * bj + prev).ult prev then (1#32 : BitVec 32) else 0#32).toNat +
      (if (a0 * bj + prev + w0).ult w0 then (1#32 : BitVec 32) else 0#32).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add]; omega
  have hltS := (a0 * bj + prev + w0).isLt
  omega

/-! ## 2. Parametric `WMAC_PP`, `P1_STEP`, `P1_STEP_BFIFO`, and `P2_STEP` Executors -/

@[expose] public section

def rot4Regs : Fin 4 → Kraken.RISCV.Reg × Kraken.RISCV.Reg × Kraken.RISCV.Reg × Kraken.RISCV.Reg
  | ⟨0, _⟩ => (.x5, .x6, .x7, .x26)
  | ⟨1, _⟩ => (.x6, .x7, .x26, .x5)
  | ⟨2, _⟩ => (.x7, .x26, .x5, .x6)
  | ⟨3, _⟩ => (.x26, .x5, .x6, .x7)

noncomputable def wmacPpOps (pc : Nat) (ai wdst cin cout : Kraken.RISCV.Reg) :
    List (Nat × MiniOp3 × Nat) :=
  [(pc, .bin .mul .x13 ai .x27, 4), (pc + 4, .bin .mulhu cout ai .x27, 4),
   (pc + 8, .bin .add .x13 .x13 cin, 2), (pc + 10, .bin .add wdst wdst .x13, 2),
   (pc + 12, .bin .sltu .x15 .x13 cin, 4), (pc + 16, .bin .sltu .x13 wdst .x13, 4),
   (pc + 20, .bin .add cout cout .x15, 2), (pc + 22, .bin .add cout cout .x13, 2)]

noncomputable def wmac3Ops (pc : Nat) (rot : Fin 4) : List (Nat × MiniOp3 × Nat) :=
  let (w0, w1, w2, w3) := rot4Regs rot
  wmacPpOps pc .x9 w1 .x1 .x14 ++ wmacPpOps (pc + 24) .x3 w2 .x14 .x1 ++
    wmacPpOps (pc + 48) .x4 w3 .x1 w0

noncomputable def p1PreOps (pc bOff spOff : Nat) (w0 : Kraken.RISCV.Reg) :
    List (Nat × MiniOp3 × Nat) :=
  [(pc, .lw .x27 .x12 (Int64.ofNat bOff), 4), (pc + 4, .bin .mul .x13 .x8 .x27, 4),
   (pc + 8, .bin .mulhu .x1 .x8 .x27, 4), (pc + 12, .bin .add .x13 .x13 w0, 2),
   (pc + 14, .sw .x13 .x11 (Int64.ofNat spOff), 2), (pc + 16, .bin .sltu .x15 .x13 w0, 4),
   (pc + 20, .bin .add .x1 .x1 .x15, 4)]

noncomputable def p1BfifoPreOps (pc bOff spOff : Nat) (w0 : Kraken.RISCV.Reg) :
    List (Nat × MiniOp3 × Nat) :=
  [(pc, .fifoPop .x27 3, 4), (pc + 4, .sw .x27 .x12 (Int64.ofNat bOff), 4),
   (pc + 8, .bin .mul .x13 .x8 .x27, 4), (pc + 12, .bin .mulhu .x1 .x8 .x27, 4),
   (pc + 16, .bin .add .x13 .x13 w0, 2), (pc + 18, .sw .x13 .x11 (Int64.ofNat spOff), 2),
   (pc + 20, .bin .sltu .x15 .x13 w0, 4), (pc + 24, .bin .add .x1 .x1 .x15, 4)]

noncomputable def p2PreOps (pc bOff spOff : Nat) (w0 : Kraken.RISCV.Reg) :
    List (Nat × MiniOp3 × Nat) :=
  [(pc, .lw .x27 .x12 (Int64.ofNat bOff), 4), (pc + 4, .bin .mul .x13 .x8 .x27, 4),
   (pc + 8, .bin .mulhu .x1 .x8 .x27, 4), (pc + 12, .lw .x14 .x11 (Int64.ofNat spOff), 2),
   (pc + 14, .bin .add .x13 .x13 .x14, 2), (pc + 16, .bin .sltu .x15 .x13 .x14, 4),
   (pc + 20, .bin .add .x13 .x13 w0, 2), (pc + 22, .sw .x13 .x11 (Int64.ofNat spOff), 2),
   (pc + 24, .bin .sltu .x14 .x13 w0, 4), (pc + 28, .bin .add .x1 .x1 .x15, 2),
   (pc + 30, .bin .add .x1 .x1 .x14, 2)]

end

@[expose] public section

def wmac3Evs (pc : Nat) : List (BitVec 32 × CommEvent) :=
  let loc (o : Nat) : BitVec 32 × CommEvent := (BitVec.ofNat 32 (pc + o), .local)
  ([0, 4, 8, 10, 12, 16, 20, 22, 24, 28, 32, 34, 36, 40, 44, 46,
    48, 52, 56, 58, 60, 64, 68, 70].map loc)

def p1StepEvs (pc : Nat) : List (BitVec 32 × CommEvent) :=
  ([0, 4, 8, 12, 14, 16, 20].map fun o => (BitVec.ofNat 32 (pc + o), .local)) ++ wmac3Evs (pc + 24)

def p1BfifoStepEvs (pc : Nat) (bj : BitVec 32) : List (BitVec 32 × CommEvent) :=
  (BitVec.ofNat 32 pc, .pop 3 bj) ::
    ([4, 8, 12, 16, 18, 20, 24].map fun o => (BitVec.ofNat 32 (pc + o), .local)) ++
    wmac3Evs (pc + 28)

def p2StepEvs (pc : Nat) : List (BitVec 32 × CommEvent) :=
  ([0, 4, 8, 12, 14, 16, 20, 22, 24, 28, 30].map fun o => (BitVec.ofNat 32 (pc + o), .local)) ++
    wmac3Evs (pc + 32)

end

/-- Rotate 4 values matching `rot4Regs rot`: returns `(w0, w1, w2, w3)`. -/
private def rot4Get (t0 t1 t2 x26 : BitVec 32) : Fin 4 →
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32
  | ⟨0, _⟩ => (t0, t1, t2, x26)
  | ⟨1, _⟩ => (t1, t2, x26, t0)
  | ⟨2, _⟩ => (t2, x26, t0, t1)
  | ⟨3, _⟩ => (x26, t0, t1, t2)

/-- Place rotated outputs `(u0, u1, u2, u3)` back into `(t0, t1, t2, x26)` for next rotation `rot +
1`. -/
private def rot4Put (u0 u1 u2 u3 : BitVec 32) : Fin 4 →
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32
  | ⟨0, _⟩ => (u3, u0, u1, u2)
  | ⟨1, _⟩ => (u2, u3, u0, u1)
  | ⟨2, _⟩ => (u1, u2, u3, u0)
  | ⟨3, _⟩ => (u0, u1, u2, u3)

private theorem decodeSLBlock_append (ci : CoreImg) :
    ∀ (ops1 ops2 : List (Nat × MiniOp3 × Nat)) (n2 pc : Nat),
      ci.decodeSLBlock pc (ops1.length + n2) = some (ops1 ++ ops2) →
      ci.decodeSLBlock pc ops1.length = some ops1 ∧
      ci.decodeSLBlock (pc + (ops1.map (·.2.2)).sum) n2 = some ops2
  | [], ops2, n2, pc, h => by simpa [CoreImg.decodeSLBlock] using h
  | (_, _, _) :: rest, ops2, n2, pc, h => by
    simp only [List.length_cons, Nat.succ_add, List.cons_append] at h
    unfold CoreImg.decodeSLBlock at h
    cases hm : ci.decodeMiniAt pc with
    | none => rw [hm] at h; cases h
    | some q =>
      rcases q with ⟨op', sz'⟩; rw [hm] at h; dsimp only at h
      cases hr : ci.decodeSLBlock (pc + sz') (rest.length + n2) with
      | none => rw [hr] at h; cases h
      | some r =>
        rw [hr] at h; simp only [Option.some.injEq, List.cons.injEq, Prod.mk.injEq] at h
        rcases h with ⟨⟨rfl, rfl, rfl⟩, rfl⟩
        have ⟨h1, h2⟩ := decodeSLBlock_append ci rest ops2 n2 (pc + sz') hr
        exact ⟨by
            simp only [List.length_cons]
            unfold CoreImg.decodeSLBlock
            rw [hm]
            dsimp only
            rw [h1],
          by simpa [Nat.add_assoc] using h2⟩

private theorem getSReg_setSReg_same {c : BioCoreState} {r : Kraken.RISCV.Reg} {v : BitVec 32}
    (hr : isWritableSReg r = true) : getSReg (setSReg c r v) r = v := by
  cases r <;> first | exact absurd hr (by decide) | rfl

private theorem getSReg_setSReg_ne {c : BioCoreState} {r1 r2 : Kraken.RISCV.Reg} {v : BitVec 32}
    (hne : r1 ≠ r2) : getSReg (setSReg c r1 v) r2 = getSReg c r2 := by
  rcases c with ⟨pc, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩, gm, em,
    tr, pw⟩
  cases r1 <;> first | rfl | (cases r2 <;> first | exact absurd rfl hne | rfl)

private theorem setSReg_pc_comm (c : BioCoreState) (r : Kraken.RISCV.Reg) (pc : BitVec 32) :
    getSReg { c with pc := pc } r = getSReg c r := by
  cases r <;> rfl

private def wmacPpEvs (pc : Nat) : List (BitVec 32 × CommEvent) :=
  ([0, 4, 8, 10, 12, 16, 20, 22].map fun o => (BitVec.ofNat 32 (pc + o), .local))

private theorem bin1_exec (ci : CoreImg) (cid : CoreId) {im : Imem} {pc sz : Nat}
    (op : BinOp) (rd rs1 rs2 : Kraken.RISCV.Reg) (c : BioCoreState)
    (hdec : ci.decodeSLBlock pc 1 = some [(pc, .bin op rd rs1 rs2, sz)])
    (hload : ci.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 pc) (hw : isWritableSReg rd = true) :
    ∃ st',
      CoreExec ci cid [(BitVec.ofNat 32 pc, .local)] c im st' im ∧
      st'.trapped = false ∧ st'.pendingWb = none ∧
      st'.pc = BitVec.ofNat 32 (pc + sz) ∧
      getSReg st' rd = evalBinOp op (getSReg c rs1) (getSReg c rs2) ∧
      (∀ r, r ≠ rd → getSReg st' r = getSReg c r) := by
  have hs : (ci.decodeSLBlock pc 1).isSome = true := by rw [hdec]; rfl
  have hg : (ci.decodeSLBlock pc 1).get hs = [(pc, .bin op rd rs1 rs2, sz)] := by
    simp only [hdec, Option.get_some]
  have hp : SLBlockPre3 ci cid ((ci.decodeSLBlock pc 1).get hs) c im [] := by
    rw [hg]; exact ⟨trivial, trivial⟩
  obtain ⟨hex, _, hnt', hnp'⟩ := coreExec_of_sl ci cid pc 1 hload hnt hnp hpc hs hp
  rw [hg] at hex hnt' hnp'
  dsimp only [evalSLBlock3, execMini3] at hex hnt' hnp'
  have hpcN : BitVec.ofNat 32 pc + BitVec.ofNat 32 sz = BitVec.ofNat 32 (pc + sz) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  refine ⟨_, hex, hnt', hnp', by rw [hpc, hpcN], ?_, ?_⟩
  · rw [setSReg_pc_comm, getSReg_setSReg_same hw]
  · intro r hne; rw [setSReg_pc_comm, getSReg_setSReg_ne hne.symm]

private theorem decodeSLBlock_cons (ci : CoreImg) {pc n : Nat}
    {op : MiniOp3} {sz : Nat} {rest : List (Nat × MiniOp3 × Nat)}
    (h : ci.decodeSLBlock pc (n + 1) = some ((pc, op, sz) :: rest)) :
    ci.decodeSLBlock pc 1 = some [(pc, op, sz)] ∧ ci.decodeSLBlock (pc + sz) n = some rest := by
  have ⟨h1, h2⟩ := decodeSLBlock_append ci [(pc, op,
    sz)] rest n pc (by simpa [Nat.add_comm] using h)
  exact ⟨h1, by simpa using h2⟩

private theorem wmacPp_exec (ci : CoreImg) (cid : CoreId) {im : Imem} {pc : Nat}
    (ai wdst cin cout : Kraken.RISCV.Reg) (c : BioCoreState)
    (hdec : ci.decodeSLBlock pc 8 = some (wmacPpOps pc ai wdst cin cout))
    (hload : ci.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 pc)
    (hwW : isWritableSReg wdst = true) (hwCo : isWritableSReg cout = true)
    (h1 : ai ≠ .x13) (h3 : cin ≠ .x13) (h4 : cin ≠ cout)
    (h5 : wdst ≠ .x13) (h6 : wdst ≠ cout) (h7 : wdst ≠ cin)
    (h8 : wdst ≠ .x15) (h9 : cout ≠ .x13) (h10 : cout ≠ .x15) :
    let aiv := getSReg c ai; let bj := c.eventMask
    let wv := getSReg c wdst; let cv := getSReg c cin
    ∃ w' cOut : BitVec 32, ∃ st',
      CoreExec ci cid (wmacPpEvs pc) c im st' im ∧
      st'.trapped = false ∧ st'.pendingWb = none ∧
      st'.pc = BitVec.ofNat 32 (pc + 24) ∧
      getSReg st' wdst = w' ∧ getSReg st' cout = cOut ∧
      (∀ r, r ≠ wdst → r ≠ cout → r ≠ .x13 → r ≠ .x15 → getSReg st' r = getSReg c r) ∧
      w'.toNat = (wmacPP aiv.toNat bj.toNat wv.toNat cv.toNat).1 ∧
      cOut.toNat = (wmacPP aiv.toNat bj.toNat wv.toNat cv.toNat).2 := by
  dsimp only [wmacPpOps] at hdec
  have ⟨d0, r0⟩ := decodeSLBlock_cons ci hdec
  have ⟨d1, r1⟩ := decodeSLBlock_cons ci r0
  rw [Nat.add_assoc] at r1; have ⟨d2, r2⟩ := decodeSLBlock_cons ci r1
  rw [Nat.add_assoc] at r2; have ⟨d3, r3⟩ := decodeSLBlock_cons ci r2
  rw [Nat.add_assoc] at r3; have ⟨d4, r4⟩ := decodeSLBlock_cons ci r3
  rw [Nat.add_assoc] at r4; have ⟨d5, r5⟩ := decodeSLBlock_cons ci r4
  rw [Nat.add_assoc] at r5; have ⟨d6, r6⟩ := decodeSLBlock_cons ci r5
  rw [Nat.add_assoc] at r6; have ⟨d7, _⟩ := decodeSLBlock_cons ci r6
  obtain ⟨s1, e0, nt1, np1, pc1, g1, p1⟩ :=
    bin1_exec ci cid .mul .x13 ai .x27 c d0 hload hnt hnp hpc (by decide)
  obtain ⟨s2, e1, nt2, np2, pc2, g2, p2⟩ :=
    bin1_exec ci cid .mulhu cout ai .x27 s1 d1 hload nt1 np1 pc1 hwCo
  obtain ⟨s3, e2, nt3, np3, pc3, g3, p3⟩ :=
    bin1_exec ci cid .add .x13 .x13 cin s2 d2 hload nt2 np2 (by simpa [Nat.add_assoc] using pc2)
    (by decide)
  obtain ⟨s4, e3, nt4, np4, pc4, g4, p4⟩ :=
    bin1_exec ci cid .add wdst wdst .x13 s3 d3 hload nt3 np3 (by simpa [Nat.add_assoc] using pc3)
    hwW
  obtain ⟨s5, e4, nt5, np5, pc5, g5, p5⟩ :=
    bin1_exec ci cid .sltu .x15 .x13 cin s4 d4 hload nt4 np4 (by simpa [Nat.add_assoc] using pc4)
    (by decide)
  obtain ⟨s6, e5, nt6, np6, pc6, g6, p6⟩ :=
    bin1_exec ci cid .sltu .x13 wdst .x13 s5 d5 hload nt5 np5 (by simpa [Nat.add_assoc] using pc5)
    (by decide)
  obtain ⟨s7, e6, nt7, np7, pc7, g7, p7⟩ :=
    bin1_exec ci cid .add cout cout .x15 s6 d6 hload nt6 np6 (by simpa [Nat.add_assoc] using pc6)
    hwCo
  obtain ⟨s8, e7, nt8, np8, pc8, g8, p8⟩ :=
    bin1_exec ci cid .add cout cout .x13 s7 d7 hload nt7 np7 (by simpa [Nat.add_assoc] using pc7)
    hwCo
  have h27 : getSReg c .x27 = c.eventMask := rfl
  have h1_ai : getSReg s1 ai = getSReg c ai := p1 ai h1
  have h1_27 : getSReg s1 .x27 = c.eventMask := by rw [p1 .x27 (by decide), h27]
  have h2_13 : getSReg s2 .x13 = getSReg c ai * c.eventMask := by
    rw [p2 .x13 h9.symm, g1, h27]; rfl
  have h2_cin : getSReg s2 cin = getSReg c cin := by rw [p2 cin h4, p1 cin h3]
  have h2_co : getSReg s2 cout = Kraken.RISCV.rvMulhu (getSReg c ai) c.eventMask := by
    rw [g2, h1_ai, h1_27]; rfl
  have h3_13 : getSReg s3 .x13 = getSReg c ai * c.eventMask + getSReg c cin := by
    rw [g3, h2_13, h2_cin]; rfl
  have h3_w : getSReg s3 wdst = getSReg c wdst := by
    rw [p3 wdst h5, p2 wdst h6, p1 wdst h5]
  have h4_w : getSReg s4 wdst = getSReg c wdst + (getSReg c ai * c.eventMask + getSReg c cin) := by
    rw [g4, h3_w, h3_13]; rfl
  have h4_13 : getSReg s4 .x13 = getSReg c ai * c.eventMask + getSReg c cin := by
    rw [p4 .x13 h5.symm, h3_13]
  have h4_cin : getSReg s4 cin = getSReg c cin := by
    rw [p4 cin h7.symm, p3 cin h3, h2_cin]
  have h5_15 : getSReg s5 .x15 =
      if (getSReg c ai * c.eventMask + getSReg c cin).ult (getSReg c cin) then 1#32 else 0#32 := by
    rw [g5, h4_13, h4_cin]; rfl
  have h5_w : getSReg s5 wdst = getSReg s4 wdst := p5 wdst h8
  have h5_13 : getSReg s5 .x13 = getSReg s4 .x13 := p5 .x13 (by decide)
  have h6_13 : getSReg s6 .x13 =
      if (getSReg s4 wdst).ult (getSReg c ai * c.eventMask + getSReg c cin) then 1#32 else 0#32 :=
        by
    rw [g6, h5_w, h5_13, h4_13]; rfl
  have h6_co : getSReg s6 cout = Kraken.RISCV.rvMulhu (getSReg c ai) c.eventMask := by
    rw [p6 cout h9, p5 cout h10, p4 cout h6.symm, p3 cout h9, h2_co]
  have h6_15 : getSReg s6 .x15 = getSReg s5 .x15 := p6 .x15 (by decide)
  have h7_co : getSReg s7 cout = getSReg s6 cout + getSReg s5 .x15 := by
    rw [g7, h6_15]; rfl
  have h7_13 : getSReg s7 .x13 = getSReg s6 .x13 := p7 .x13 h9.symm
  have h8_co : getSReg s8 cout =
      Kraken.RISCV.rvMulhu (getSReg c ai) c.eventMask +
      (if (getSReg c ai * c.eventMask + getSReg c cin).ult (getSReg c cin) then 1#32 else 0#32) +
      (if (getSReg c wdst + (getSReg c ai * c.eventMask + getSReg c cin)).ult
        (getSReg c ai * c.eventMask + getSReg c cin) then 1#32 else 0#32) := by
    rw [g8, h7_co, h7_13, h6_co, h5_15, h6_13, h4_w]; rfl
  have h8_w : getSReg s8 wdst = getSReg c wdst + (getSReg c ai * c.eventMask + getSReg c cin) := by
    rw [p8 wdst h6, p7 wdst h6, p6 wdst h5, h5_w, h4_w]
  have hAll := e0.trans (e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans e7))))))
  have hEvs : [(BitVec.ofNat 32 pc, CommEvent.local)] ++
      ([(BitVec.ofNat 32 (pc + 4), .local)] ++ ([(BitVec.ofNat 32 (pc + 8), .local)] ++
      ([(BitVec.ofNat 32 (pc + 10), .local)] ++ ([(BitVec.ofNat 32 (pc + 12), .local)] ++
      ([(BitVec.ofNat 32 (pc + 16), .local)] ++ ([(BitVec.ofNat 32 (pc + 20), .local)] ++
      [(BitVec.ofNat 32 (pc + 22), .local)])))))) = wmacPpEvs pc := by
    simp only [wmacPpEvs, List.map, Nat.add_zero, List.cons_append, List.nil_append]
  rw [hEvs] at hAll
  have hm := wmac_bv_eq_wmacPP (getSReg c ai) c.eventMask (getSReg c wdst) (getSReg c cin)
  dsimp only at hm
  refine ⟨getSReg s8 wdst, getSReg s8 cout, s8, hAll, nt8, np8,
    by simpa [Nat.add_assoc] using pc8, rfl, rfl, ?_, ?_, ?_⟩
  · intro r hrW hrCo hr13 hr15
    rw [p8 r hrCo, p7 r hrCo, p6 r hr13, p5 r hr15, p4 r hrW, p3 r hr13, p2 r hrCo, p1 r hr13]
  · rw [h8_w]; exact hm.1
  · rw [h8_co]; exact hm.2

private theorem wmac3_exec (ci : CoreImg) (cid : CoreId) {im : Imem} {pc : Nat} (rot : Fin 4)
    {c0 sp a2 a3 t0 t1 t2 a0 a1 cnt outP bPtr x13 x14 x15 x26 bj : BitVec 32}
    (hdec : ci.decodeSLBlock pc 24 = some (wmac3Ops pc rot))
    (hload : ci.Loaded im) :
    let (_v0, v1, v2, v3) := rot4Get t0 t1 t2 x26 rot
    ∃ u0 u1 u2 u3 _c' : BitVec 32,
      let (nt0, nt1, nt2, nx26) := rot4Put u0 u1 u2 u3 rot
      ∃ st',
        CoreExec ci cid (wmac3Evs pc)
          ⟨BitVec.ofNat 32 pc,
            ⟨c0, sp, a2, a3, t0, t1, t2, a0, a1, cnt, outP, bPtr, x13, x14, x15⟩,
            x26, bj, false, none⟩ im st' im ∧
        st'.trapped = false ∧ st'.pendingWb = none ∧
        st'.pc = BitVec.ofNat 32 (pc + 72) ∧
        st'.regs.X2 = sp ∧ st'.regs.X3 = a2 ∧ st'.regs.X4 = a3 ∧
        st'.regs.X5 = nt0 ∧ st'.regs.X6 = nt1 ∧ st'.regs.X7 = nt2 ∧
        st'.regs.X8 = a0 ∧ st'.regs.X9 = a1 ∧ st'.regs.X10 = cnt ∧
        st'.regs.X11 = outP ∧ st'.regs.X12 = bPtr ∧ st'.gpioMask = nx26 ∧
        (let p1 := wmacPP a1.toNat bj.toNat v1.toNat c0.toNat
         let p2 := wmacPP a2.toNat bj.toNat v2.toNat p1.2
         let p3 := wmacPP a3.toNat bj.toNat v3.toNat p2.2
         u0.toNat = p1.1 ∧ u1.toNat = p2.1 ∧ u2.toNat = p3.1 ∧ u3.toNat = p3.2) := by
  let cIn : BioCoreState :=
    ⟨BitVec.ofNat 32 pc,
      ⟨c0, sp, a2, a3, t0, t1, t2, a0, a1, cnt, outP, bPtr, x13, x14, x15⟩,
      x26, bj, false, none⟩
  have hdec' : ci.decodeSLBlock pc (8 + (8 + 8)) =
      some (wmacPpOps pc .x9 (rot4Regs rot).2.1 .x1 .x14 ++
        (wmacPpOps (pc + 24) .x3 (rot4Regs rot).2.2.1 .x14 .x1 ++
         wmacPpOps (pc + 48) .x4 (rot4Regs rot).2.2.2 .x1 (rot4Regs rot).1)) := by
    simpa only [wmac3Ops, List.append_assoc] using hdec
  have ⟨hd1, hd23⟩ := decodeSLBlock_append ci
    (wmacPpOps pc .x9 (rot4Regs rot).2.1 .x1 .x14)
    (wmacPpOps (pc + 24) .x3 (rot4Regs rot).2.2.1 .x14 .x1 ++
     wmacPpOps (pc + 48) .x4 (rot4Regs rot).2.2.2 .x1 (rot4Regs rot).1) 16 pc hdec'
  have hsum1 : ((wmacPpOps pc .x9 (rot4Regs rot).2.1 .x1 .x14).map (·.2.2)).sum = 24 := rfl
  rw [hsum1] at hd23
  have ⟨hd2, hd3⟩ := decodeSLBlock_append ci
    (wmacPpOps (pc + 24) .x3 (rot4Regs rot).2.2.1 .x14 .x1)
    (wmacPpOps (pc + 48) .x4 (rot4Regs rot).2.2.2 .x1 (rot4Regs rot).1) 8 (pc + 24) hd23
  have hsum2 : ((wmacPpOps (pc + 24) .x3 (rot4Regs rot).2.2.1 .x14 .x1).map (·.2.2)).sum = 24 := rfl
  rw [hsum2, show pc + 24 + 24 = pc + 48 by omega] at hd3
  rcases rot with ⟨_ | _ | _ | _ | _, hn⟩ <;> try omega
  all_goals (
    dsimp only [rot4Regs, rot4Get, rot4Put] at hd1 hd2 hd3 ⊢
    obtain ⟨u0, c1, s1, he1, hnt1, hnp1, hpc1, hu0, hc1, hpr1, hm1a, hm1b⟩ :=
      wmacPp_exec ci cid _ _ _ _ cIn hd1 hload rfl rfl rfl (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
    obtain ⟨u1, c2, s2, he2, hnt2, hnp2, hpc2, hu1, hc2, hpr2, hm2a, hm2b⟩ :=
      wmacPp_exec ci cid _ _ _ _ s1 hd2 hload hnt1 hnp1 hpc1 (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
    obtain ⟨u2, u3, s3, he3, hnt3, hnp3, hpc3, hu2, hu3, hpr3, hm3a, hm3b⟩ :=
      wmacPp_exec ci cid _ _ _ _ s2 hd3 hload hnt2 hnp2 (by simpa [Nat.add_assoc] using hpc2)
        (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
    have hEqEvs : wmacPpEvs pc ++ (wmacPpEvs (pc + 24) ++ wmacPpEvs (pc + 48)) = wmac3Evs pc := by
      simp only [wmacPpEvs, wmac3Evs, List.map, List.cons_append, List.nil_append, Nat.add_assoc]
    have hex := he1.trans (he2.trans he3)
    rw [hEqEvs] at hex
    have hbj1 : s1.eventMask = bj := hpr1 .x27 (by decide) (by decide) (by decide) (by decide)
    have hbj2 : s2.eventMask = bj := by
      rw [show s2.eventMask = getSReg s2 .x27 from rfl,
          hpr2 .x27 (by decide) (by decide) (by decide) (by decide)]; exact hbj1
    have ha2_1 : getSReg s1 .x3 = a2 := hpr1 .x3 (by decide) (by decide) (by decide) (by decide)
    have ha3_1 : getSReg s1 .x4 = a3 := hpr1 .x4 (by decide) (by decide) (by decide) (by decide)
    have ha3_2 : getSReg s2 .x4 = a3 := by
      rw [hpr2 .x4 (by decide) (by decide) (by decide) (by decide)]; exact ha3_1
    have hw2_1 : getSReg s1 (rot4Regs ⟨_, hn⟩).2.2.1 = (rot4Get t0 t1 t2 x26 ⟨_, hn⟩).2.2.1 := by
      dsimp only [rot4Regs, rot4Get]; exact hpr1 _ (by decide) (by decide) (by decide) (by decide)
    have hw3_1 : getSReg s1 (rot4Regs ⟨_, hn⟩).2.2.2 = (rot4Get t0 t1 t2 x26 ⟨_, hn⟩).2.2.2 := by
      dsimp only [rot4Regs, rot4Get]; exact hpr1 _ (by decide) (by decide) (by decide) (by decide)
    have hw3_2 : getSReg s2 (rot4Regs ⟨_, hn⟩).2.2.2 = (rot4Get t0 t1 t2 x26 ⟨_, hn⟩).2.2.2 := by
      dsimp only [rot4Regs, rot4Get] at hw3_1 ⊢
      rw [hpr2 _ (by decide) (by decide) (by decide) (by decide)]; exact hw3_1
    dsimp only [rot4Regs, rot4Get] at hw2_1 hw3_1 hw3_2
    dsimp only [cIn, getSReg, BioRegs.get] at hm1a hm1b
    rw [hbj1, ha2_1, hc1, hw2_1] at hm2a hm2b
    rw [hbj2, ha3_2, hc2, hw3_2] at hm3a hm3b
    rw [hm1b] at hm2a hm2b
    rw [hm2b] at hm3a hm3b
    have hKeep : ∀ r, r ≠ .x1 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 →
        r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x26 → getSReg s3 r = getSReg cIn r :=
      fun r h1 h13 h14 h15 h5 h6 h7 h26 => by
        rw [hpr3 r (by assumption) (by assumption) h13 h15,
            hpr2 r (by assumption) h1 h13 h15,
            hpr1 r (by assumption) h14 h13 h15]
    have hu0' : getSReg s3 (rot4Regs ⟨_, hn⟩).2.1 = u0 := by
      dsimp only [rot4Regs]
      rw [hpr3 _ (by decide) (by decide) (by decide) (by decide),
          hpr2 _ (by decide) (by decide) (by decide) (by decide)]; exact hu0
    have hu1' : getSReg s3 (rot4Regs ⟨_, hn⟩).2.2.1 = u1 := by
      dsimp only [rot4Regs]
      rw [hpr3 _ (by decide) (by decide) (by decide) (by decide)]; exact hu1
    dsimp only [rot4Regs] at hu0' hu1'
    refine ⟨u0, u1, u2, u3, 0#32, s3, hex, hnt3, hnp3, by simpa [Nat.add_assoc] using hpc3,
      hKeep .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide),
      hKeep .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide),
      hKeep .x4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide),
      ?_, ?_, ?_,
      hKeep .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide),
      hKeep .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide),
      hKeep .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
        decide) (by decide),
      hKeep .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
        decide) (by decide),
      hKeep .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
        decide) (by decide),
      ?_, hm1a, hm2a, hm3a, hm3b⟩
    all_goals first | exact hu0' | exact hu1' | exact hu2 | exact hu3)

private theorem p1Step_exec (ci : CoreImg) (cid : CoreId) {im : Imem} {pc bOff spOff : Nat}
    (rot : Fin 4) {ra sp a2 a3 t0 t1 t2 a0 a1 cnt outP bPtr x13 x14 x15 x26 em : BitVec 32}
    (hpreD : ci.decodeSLBlock pc 7 = some (p1PreOps pc bOff spOff (rot4Regs rot).1))
    (hwmD : ci.decodeSLBlock (pc + 24) 24 = some (wmac3Ops (pc + 24) rot))
    (hbOff : (Int64.ofNat bOff).toBitVec.setWidth 32 = BitVec.ofNat 32 bOff)
    (hspOff : (Int64.ofNat spOff).toBitVec.setWidth 32 = BitVec.ofNat 32 spOff)
    (hload : ci.Loaded im)
    (hbAddr : isLocalWordAddr (bPtr + BitVec.ofNat 32 bOff))
    (hspAddr : ci.isStackAddr (outP + BitVec.ofNat 32 spOff)) :
    let bj := im.readWord ((bPtr + BitVec.ofNat 32 bOff).extractLsb' 2 10)
    let (v0, v1, v2, v3) := rot4Get t0 t1 t2 x26 rot
    ∃ out u0 u1 u2 u3 : BitVec 32,
      let im' := im.writeWord ((outP + BitVec.ofNat 32 spOff).extractLsb' 2 10) out
      let (nt0, nt1, nt2, nx26) := rot4Put u0 u1 u2 u3 rot
      ∃ st',
        CoreExec ci cid (p1StepEvs pc)
          ⟨BitVec.ofNat 32 pc,
            ⟨ra, sp, a2, a3, t0, t1, t2, a0, a1, cnt, outP, bPtr, x13, x14, x15⟩,
            x26, em, false, none⟩ im st' im' ∧
        ci.Loaded im' ∧ st'.trapped = false ∧ st'.pendingWb = none ∧
        st'.pc = BitVec.ofNat 32 (pc + 96) ∧
        st'.regs.X2 = sp ∧ st'.regs.X3 = a2 ∧ st'.regs.X4 = a3 ∧
        st'.regs.X5 = nt0 ∧ st'.regs.X6 = nt1 ∧ st'.regs.X7 = nt2 ∧
        st'.regs.X8 = a0 ∧ st'.regs.X9 = a1 ∧ st'.regs.X10 = cnt ∧
        st'.regs.X11 = outP ∧ st'.regs.X12 = bPtr ∧ st'.gpioMask = nx26 ∧
        (out.toNat, u0.toNat, u1.toNat, u2.toNat, u3.toNat) =
          win4Step a0.toNat a1.toNat a2.toNat a3.toNat bj.toNat 0
            v0.toNat v1.toNat v2.toNat v3.toNat := by
  let cIn : BioCoreState :=
    ⟨BitVec.ofNat 32 pc,
      ⟨ra, sp, a2, a3, t0, t1, t2, a0, a1, cnt, outP, bPtr, x13, x14, x15⟩,
      x26, em, false, none⟩
  have hsP : (ci.decodeSLBlock pc 7).isSome = true := by rw [hpreD]; rfl
  have hgP : (ci.decodeSLBlock pc 7).get hsP = p1PreOps pc bOff spOff (rot4Regs rot).1 := by
    simp [hpreD]
  have hpcP : BitVec.ofNat 32 pc + 4#32 + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 + 4#32 =
      BitVec.ofNat 32 (pc + 24) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  rcases rot with ⟨_ | _ | _ | _ | _, hn⟩ <;> try omega
  all_goals (
    have hpP : SLBlockPre3 ci cid ((ci.decodeSLBlock pc 7).get hsP) cIn im [] := by
      rw [hgP]; dsimp only [p1PreOps, rot4Regs, cIn, SLBlockPre3, MiniPre3, execMini3, setSReg,
        getSReg, evalBinOp, evalImmOp3, BioRegs.get, BioRegs.set]
      rw [hbOff, hspOff]
      exact ⟨hbAddr, trivial, trivial, trivial, hspAddr, trivial, trivial, trivial⟩
    obtain ⟨heP, hldP, _, _⟩ := coreExec_of_sl ci cid pc 7 hload rfl rfl rfl hsP hpP
    rw [hgP] at heP hldP
    dsimp only [p1PreOps, rot4Regs, cIn, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp,
      evalImmOp3, BioRegs.set, BioRegs.get] at heP hldP
    simp only [hbOff, hspOff] at heP hldP
    rw [hpcP] at heP
    obtain ⟨u0, u1, u2, u3, _, st', heW, hnt, hnp, hpcW, h2, h3, h4, h5, h6, h7, h8, h9, h10,
      h11, h12, hgm, hmath⟩ := wmac3_exec ci cid ⟨_, hn⟩
      (c0 := Kraken.RISCV.rvMulhu a0 (im.readWord ((bPtr +
        BitVec.ofNat 32 bOff).extractLsb' 2 10)) +
        if (a0 * im.readWord ((bPtr + BitVec.ofNat 32 bOff).extractLsb' 2 10) +
            (rot4Get t0 t1 t2 x26 ⟨_, hn⟩).1).ult (rot4Get t0 t1 t2 x26 ⟨_, hn⟩).1
        then 1#32 else 0#32)
      (sp := sp) (a2 := a2) (a3 := a3) (t0 := t0) (t1 := t1) (t2 := t2) (a0 := a0) (a1 := a1)
      (cnt := cnt) (outP := outP) (bPtr := bPtr)
      (x13 := a0 * im.readWord ((bPtr + BitVec.ofNat 32 bOff).extractLsb' 2 10) +
        (rot4Get t0 t1 t2 x26 ⟨_, hn⟩).1)
      (x14 := x14)
      (x15 := if (a0 * im.readWord ((bPtr + BitVec.ofNat 32 bOff).extractLsb' 2 10) +
            (rot4Get t0 t1 t2 x26 ⟨_, hn⟩).1).ult (rot4Get t0 t1 t2 x26 ⟨_, hn⟩).1
        then 1#32 else 0#32)
      (x26 := x26) (bj := im.readWord ((bPtr + BitVec.ofNat 32 bOff).extractLsb' 2 10))
      hwmD hldP
    have hp0 := p1_first_bv_eq_wmacPP a0
      (im.readWord ((bPtr + BitVec.ofNat 32 bOff).extractLsb' 2 10)) (rot4Get t0 t1 t2 x26 ⟨_,
        hn⟩).1
    dsimp only [rot4Get] at hp0 hmath
    refine ⟨_, u0, u1, u2, u3, st', ?_, hldP, hnt, hnp, hpcW,
      h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hgm, ?_⟩
    · have := heP.trans heW
      simpa only [p1StepEvs, List.map, Nat.add_zero, List.cons_append, List.nil_append] using this
    · unfold win4Step; dsimp only
      rw [← hp0.1, ← hp0.2]
      exact Prod.ext rfl (Prod.ext hmath.1 (Prod.ext hmath.2.1 (Prod.ext hmath.2.2.1 hmath.2.2.2))))

private theorem p1BfifoStep_exec (ci : CoreImg) (cid : CoreId) {im : Imem} {pc bOff spOff : Nat}
    (rot : Fin 4) {ra sp a2 a3 t0 t1 t2 a0 a1 cnt outP bPtr x13 x14 x15 x26 em bj : BitVec 32}
    (hpreD : ci.decodeSLBlock pc 8 = some (p1BfifoPreOps pc bOff spOff (rot4Regs rot).1))
    (hwmD : ci.decodeSLBlock (pc + 28) 24 = some (wmac3Ops (pc + 28) rot))
    (hbOff : (Int64.ofNat bOff).toBitVec.setWidth 32 = BitVec.ofNat 32 bOff)
    (hspOff : (Int64.ofNat spOff).toBitVec.setWidth 32 = BitVec.ofNat 32 spOff)
    (hload : ci.Loaded im)
    (hbAddr : ci.isStackAddr (bPtr + BitVec.ofNat 32 bOff))
    (hspAddr : ci.isStackAddr (outP + BitVec.ofNat 32 spOff)) :
    let (v0, v1, v2, v3) := rot4Get t0 t1 t2 x26 rot
    ∃ out u0 u1 u2 u3 : BitVec 32,
      let im1 := im.writeWord ((bPtr + BitVec.ofNat 32 bOff).extractLsb' 2 10) bj
      let im' := im1.writeWord ((outP + BitVec.ofNat 32 spOff).extractLsb' 2 10) out
      let (nt0, nt1, nt2, nx26) := rot4Put u0 u1 u2 u3 rot
      ∃ st',
        CoreExec ci cid (p1BfifoStepEvs pc bj)
          ⟨BitVec.ofNat 32 pc,
            ⟨ra, sp, a2, a3, t0, t1, t2, a0, a1, cnt, outP, bPtr, x13, x14, x15⟩,
            x26, em, false, none⟩ im st' im' ∧
        ci.Loaded im' ∧ st'.trapped = false ∧ st'.pendingWb = none ∧
        st'.pc = BitVec.ofNat 32 (pc + 100) ∧
        st'.regs.X2 = sp ∧ st'.regs.X3 = a2 ∧ st'.regs.X4 = a3 ∧
        st'.regs.X5 = nt0 ∧ st'.regs.X6 = nt1 ∧ st'.regs.X7 = nt2 ∧
        st'.regs.X8 = a0 ∧ st'.regs.X9 = a1 ∧ st'.regs.X10 = cnt ∧
        st'.regs.X11 = outP ∧ st'.regs.X12 = bPtr ∧ st'.gpioMask = nx26 ∧
        (out.toNat, u0.toNat, u1.toNat, u2.toNat, u3.toNat) =
          win4Step a0.toNat a1.toNat a2.toNat a3.toNat bj.toNat 0
            v0.toNat v1.toNat v2.toNat v3.toNat := by
  let cIn : BioCoreState :=
    ⟨BitVec.ofNat 32 pc,
      ⟨ra, sp, a2, a3, t0, t1, t2, a0, a1, cnt, outP, bPtr, x13, x14, x15⟩,
      x26, em, false, none⟩
  have hsP : (ci.decodeSLBlock pc 8).isSome = true := by rw [hpreD]; rfl
  have hgP : (ci.decodeSLBlock pc 8).get hsP = p1BfifoPreOps pc bOff spOff (rot4Regs rot).1 := by
    simp [hpreD]
  have hpcP : BitVec.ofNat 32 pc + 4#32 + 4#32 + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 + 4#32 =
      BitVec.ofNat 32 (pc + 28) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  rcases rot with ⟨_ | _ | _ | _ | _, hn⟩ <;> try omega
  all_goals (
    have hpP : SLBlockPre3 ci cid ((ci.decodeSLBlock pc 8).get hsP) cIn im [bj] := by
      rw [hgP]; dsimp only [p1BfifoPreOps, rot4Regs, cIn, SLBlockPre3, MiniPre3, execMini3, setSReg,
        getSReg, evalBinOp, evalImmOp3, BioRegs.get, BioRegs.set]
      rw [hbOff, hspOff]
      exact ⟨by simp, hbAddr, trivial, trivial, trivial, hspAddr, trivial, trivial, trivial⟩
    obtain ⟨heP, hldP, _, _⟩ := coreExec_of_sl ci cid pc 8 hload rfl rfl rfl hsP hpP
    rw [hgP] at heP hldP
    dsimp only [p1BfifoPreOps, rot4Regs, cIn, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp,
      evalImmOp3, BioRegs.set, BioRegs.get, List.headD_cons, List.tail_cons] at heP hldP
    simp only [hbOff, hspOff] at heP hldP
    rw [hpcP] at heP
    obtain ⟨u0, u1, u2, u3, _, st', heW, hnt, hnp, hpcW, h2, h3, h4, h5, h6, h7, h8, h9, h10,
      h11, h12, hgm, hmath⟩ := wmac3_exec ci cid ⟨_, hn⟩
      (c0 := Kraken.RISCV.rvMulhu a0 bj +
        if (a0 * bj + (rot4Get t0 t1 t2 x26 ⟨_, hn⟩).1).ult (rot4Get t0 t1 t2 x26 ⟨_, hn⟩).1
        then 1#32 else 0#32)
      (sp := sp) (a2 := a2) (a3 := a3) (t0 := t0) (t1 := t1) (t2 := t2) (a0 := a0) (a1 := a1)
      (cnt := cnt) (outP := outP) (bPtr := bPtr)
      (x13 := a0 * bj + (rot4Get t0 t1 t2 x26 ⟨_, hn⟩).1)
      (x14 := x14)
      (x15 := if (a0 * bj + (rot4Get t0 t1 t2 x26 ⟨_, hn⟩).1).ult (rot4Get t0 t1 t2 x26 ⟨_, hn⟩).1
        then 1#32 else 0#32)
      (x26 := x26) (bj := bj)
      hwmD hldP
    have hp0 := p1_first_bv_eq_wmacPP a0 bj (rot4Get t0 t1 t2 x26 ⟨_, hn⟩).1
    dsimp only [rot4Get] at hp0 hmath
    refine ⟨_, u0, u1, u2, u3, st', ?_, hldP, hnt, hnp, hpcW,
      h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hgm, ?_⟩
    · have := heP.trans heW
      simpa only [p1BfifoStepEvs, List.map, Nat.add_zero, List.cons_append, List.nil_append] using
        this
    · unfold win4Step; dsimp only
      rw [← hp0.1, ← hp0.2]
      exact Prod.ext rfl (Prod.ext hmath.1 (Prod.ext hmath.2.1 (Prod.ext hmath.2.2.1 hmath.2.2.2))))

private theorem p2Step_exec (ci : CoreImg) (cid : CoreId) {im : Imem} {pc bOff spOff : Nat}
    (rot : Fin 4) {ra sp a2 a3 t0 t1 t2 a0 a1 cnt outP bPtr x13 x14 x15 x26 em : BitVec 32}
    (hpreD : ci.decodeSLBlock pc 11 = some (p2PreOps pc bOff spOff (rot4Regs rot).1))
    (hwmD : ci.decodeSLBlock (pc + 32) 24 = some (wmac3Ops (pc + 32) rot))
    (hbOff : (Int64.ofNat bOff).toBitVec.setWidth 32 = BitVec.ofNat 32 bOff)
    (hspOff : (Int64.ofNat spOff).toBitVec.setWidth 32 = BitVec.ofNat 32 spOff)
    (hload : ci.Loaded im)
    (hbAddr : isLocalWordAddr (bPtr + BitVec.ofNat 32 bOff))
    (hspAddr : ci.isStackAddr (outP + BitVec.ofNat 32 spOff)) :
    let bj := im.readWord ((bPtr + BitVec.ofNat 32 bOff).extractLsb' 2 10)
    let prev := im.readWord ((outP + BitVec.ofNat 32 spOff).extractLsb' 2 10)
    let (v0, v1, v2, v3) := rot4Get t0 t1 t2 x26 rot
    ∃ out u0 u1 u2 u3 : BitVec 32,
      let im' := im.writeWord ((outP + BitVec.ofNat 32 spOff).extractLsb' 2 10) out
      let (nt0, nt1, nt2, nx26) := rot4Put u0 u1 u2 u3 rot
      ∃ st',
        CoreExec ci cid (p2StepEvs pc)
          ⟨BitVec.ofNat 32 pc,
            ⟨ra, sp, a2, a3, t0, t1, t2, a0, a1, cnt, outP, bPtr, x13, x14, x15⟩,
            x26, em, false, none⟩ im st' im' ∧
        ci.Loaded im' ∧ st'.trapped = false ∧ st'.pendingWb = none ∧
        st'.pc = BitVec.ofNat 32 (pc + 104) ∧
        st'.regs.X2 = sp ∧ st'.regs.X3 = a2 ∧ st'.regs.X4 = a3 ∧
        st'.regs.X5 = nt0 ∧ st'.regs.X6 = nt1 ∧ st'.regs.X7 = nt2 ∧
        st'.regs.X8 = a0 ∧ st'.regs.X9 = a1 ∧ st'.regs.X10 = cnt ∧
        st'.regs.X11 = outP ∧ st'.regs.X12 = bPtr ∧ st'.gpioMask = nx26 ∧
        (out.toNat, u0.toNat, u1.toNat, u2.toNat, u3.toNat) =
          win4Step a0.toNat a1.toNat a2.toNat a3.toNat bj.toNat prev.toNat
            v0.toNat v1.toNat v2.toNat v3.toNat := by
  let cIn : BioCoreState :=
    ⟨BitVec.ofNat 32 pc,
      ⟨ra, sp, a2, a3, t0, t1, t2, a0, a1, cnt, outP, bPtr, x13, x14, x15⟩,
      x26, em, false, none⟩
  have hsP : (ci.decodeSLBlock pc 11).isSome = true := by rw [hpreD]; rfl
  have hgP : (ci.decodeSLBlock pc 11).get hsP = p2PreOps pc bOff spOff (rot4Regs rot).1 := by
    simp [hpreD]
  have hpcP : BitVec.ofNat 32 pc + 4#32 + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 +
      4#32 + 2#32 + 2#32 = BitVec.ofNat 32 (pc + 32) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  rcases rot with ⟨_ | _ | _ | _ | _, hn⟩ <;> try omega
  all_goals (
    have hpP : SLBlockPre3 ci cid ((ci.decodeSLBlock pc 11).get hsP) cIn im [] := by
      rw [hgP]; dsimp only [p2PreOps, rot4Regs, cIn, SLBlockPre3, MiniPre3, execMini3, setSReg,
        getSReg, evalBinOp, evalImmOp3, BioRegs.get, BioRegs.set]
      rw [hbOff, hspOff]
      exact ⟨hbAddr, trivial, trivial, ci.isStackAddr_to_local hspAddr, trivial, trivial, trivial,
        hspAddr, trivial, trivial, trivial, trivial⟩
    obtain ⟨heP, hldP, _, _⟩ := coreExec_of_sl ci cid pc 11 hload rfl rfl rfl hsP hpP
    rw [hgP] at heP hldP
    dsimp only [p2PreOps, rot4Regs, cIn, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp,
      evalImmOp3, BioRegs.set, BioRegs.get] at heP hldP
    simp only [hbOff, hspOff] at heP hldP
    rw [hpcP] at heP
    let bj := im.readWord ((bPtr + BitVec.ofNat 32 bOff).extractLsb' 2 10)
    let prev := im.readWord ((outP + BitVec.ofNat 32 spOff).extractLsb' 2 10)
    let v0 := (rot4Get t0 t1 t2 x26 ⟨_, hn⟩).1
    obtain ⟨u0, u1, u2, u3, _, st', heW, hnt, hnp, hpcW, h2, h3, h4, h5, h6, h7, h8, h9, h10,
      h11, h12, hgm, hmath⟩ := wmac3_exec ci cid ⟨_, hn⟩
      (c0 := Kraken.RISCV.rvMulhu a0 bj +
        (if (a0 * bj + prev).ult prev then 1#32 else 0#32) +
        (if (a0 * bj + prev + v0).ult v0 then 1#32 else 0#32))
      (sp := sp) (a2 := a2) (a3 := a3) (t0 := t0) (t1 := t1) (t2 := t2) (a0 := a0) (a1 := a1)
      (cnt := cnt) (outP := outP) (bPtr := bPtr)
      (x13 := a0 * bj + prev + v0)
      (x14 := if (a0 * bj + prev + v0).ult v0 then 1#32 else 0#32)
      (x15 := if (a0 * bj + prev).ult prev then 1#32 else 0#32)
      (x26 := x26) (bj := bj)
      hwmD hldP
    have hp0 := p2_first_bv_eq_wmacPP a0 bj prev v0
    dsimp only [rot4Get, bj, prev, v0] at hp0 hmath
    refine ⟨_, u0, u1, u2, u3, st', ?_, hldP, hnt, hnp, hpcW,
      h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hgm, ?_⟩
    · have := heP.trans heW
      simpa only [p2StepEvs, List.map, Nat.add_zero, List.cons_append, List.nil_append] using this
    · unfold win4Step; dsimp only
      rw [← hp0.1, ← hp0.2]
      exact Prod.ext rfl (Prod.ext hmath.1 (Prod.ext hmath.2.1 (Prod.ext hmath.2.2.1 hmath.2.2.2))))

/-! ## 3. Generic 4-Step Quads & 2-Iteration Pass 1 / Pass 2 Loop Executors -/

@[expose] public section

noncomputable def loopTailOps (pc : Nat) : List (Nat × MiniOp3 × Nat) :=
  [(pc, .imm .addi .x12 .x12 16, 2), (pc + 2, .imm .addi .x11 .x11 16, 2),
   (pc + 4, .imm .addi .x10 .x10 (-1), 4)]

noncomputable def p2EpiOps (pc : Nat) : List (Nat × MiniOp3 × Nat) :=
  [(pc, .bin .add .x3 .x0 .x5, 2), (pc + 2, .bin .add .x27 .x0 .x6, 2),
   (pc + 4, .bin .add .x6 .x0 .x7, 2), (pc + 6, .bin .add .x5 .x0 .x26, 2),
   (pc + 8, .lw .x10 .x2 52, 2), (pc + 10, .lw .x1 .x2 48, 2)]

def P1LoopDecOk (ci : CoreImg) (pc : Nat) : Prop :=
  ci.decodeSLBlock pc 7 = some (p1PreOps pc 0 0 .x5) ∧
  ci.decodeSLBlock (pc + 24) 24 = some (wmac3Ops (pc + 24) 0) ∧
  ci.decodeSLBlock (pc + 96) 7 = some (p1PreOps (pc + 96) 4 4 .x6) ∧
  ci.decodeSLBlock (pc + 120) 24 = some (wmac3Ops (pc + 120) 1) ∧
  ci.decodeSLBlock (pc + 192) 7 = some (p1PreOps (pc + 192) 8 8 .x7) ∧
  ci.decodeSLBlock (pc + 216) 24 = some (wmac3Ops (pc + 216) 2) ∧
  ci.decodeSLBlock (pc + 288) 7 = some (p1PreOps (pc + 288) 12 12 .x26) ∧
  ci.decodeSLBlock (pc + 312) 24 = some (wmac3Ops (pc + 312) 3) ∧
  ci.decodeSLBlock (pc + 384) 3 = some (loopTailOps (pc + 384)) ∧
  ci.checkBranchAt (pc + 392) 1 .x10 .x0 (-392) 4 = true

def P1BfifoLoopDecOk (ci : CoreImg) (pc : Nat) : Prop :=
  ci.decodeSLBlock pc 8 = some (p1BfifoPreOps pc 0 0 .x5) ∧
  ci.decodeSLBlock (pc + 28) 24 = some (wmac3Ops (pc + 28) 0) ∧
  ci.decodeSLBlock (pc + 100) 8 = some (p1BfifoPreOps (pc + 100) 4 4 .x6) ∧
  ci.decodeSLBlock (pc + 128) 24 = some (wmac3Ops (pc + 128) 1) ∧
  ci.decodeSLBlock (pc + 200) 8 = some (p1BfifoPreOps (pc + 200) 8 8 .x7) ∧
  ci.decodeSLBlock (pc + 228) 24 = some (wmac3Ops (pc + 228) 2) ∧
  ci.decodeSLBlock (pc + 300) 8 = some (p1BfifoPreOps (pc + 300) 12 12 .x26) ∧
  ci.decodeSLBlock (pc + 328) 24 = some (wmac3Ops (pc + 328) 3) ∧
  ci.decodeSLBlock (pc + 400) 3 = some (loopTailOps (pc + 400)) ∧
  ci.checkBranchAt (pc + 408) 1 .x10 .x0 (-408) 4 = true

def P2LoopDecOk (ci : CoreImg) (pc : Nat) : Prop :=
  ci.decodeSLBlock pc 11 = some (p2PreOps pc 0 0 .x5) ∧
  ci.decodeSLBlock (pc + 32) 24 = some (wmac3Ops (pc + 32) 0) ∧
  ci.decodeSLBlock (pc + 104) 11 = some (p2PreOps (pc + 104) 4 4 .x6) ∧
  ci.decodeSLBlock (pc + 136) 24 = some (wmac3Ops (pc + 136) 1) ∧
  ci.decodeSLBlock (pc + 208) 11 = some (p2PreOps (pc + 208) 8 8 .x7) ∧
  ci.decodeSLBlock (pc + 240) 24 = some (wmac3Ops (pc + 240) 2) ∧
  ci.decodeSLBlock (pc + 312) 11 = some (p2PreOps (pc + 312) 12 12 .x26) ∧
  ci.decodeSLBlock (pc + 344) 24 = some (wmac3Ops (pc + 344) 3) ∧
  ci.decodeSLBlock (pc + 416) 3 = some (loopTailOps (pc + 416)) ∧
  ci.checkBranchAt (pc + 424) 1 .x10 .x0 (-424) 4 = true ∧
  ci.decodeSLBlock (pc + 428) 6 = some (p2EpiOps (pc + 428))

def p1QuadEvs (pc : Nat) : List (BitVec 32 × CommEvent) :=
  p1StepEvs pc ++ p1StepEvs (pc + 96) ++ p1StepEvs (pc + 192) ++ p1StepEvs (pc + 288) ++
  [(BitVec.ofNat 32 (pc + 384), .local), (BitVec.ofNat 32 (pc + 386), .local),
   (BitVec.ofNat 32 (pc + 388), .local), (BitVec.ofNat 32 (pc + 392), .local)]

def p1LoopEvs (pc : Nat) : List (BitVec 32 × CommEvent) :=
  p1QuadEvs pc ++ p1QuadEvs pc

def p1BfifoQuadEvs (pc : Nat) (b0 b1 b2 b3 : BitVec 32) : List (BitVec 32 × CommEvent) :=
  p1BfifoStepEvs pc b0 ++ p1BfifoStepEvs (pc + 100) b1 ++
  p1BfifoStepEvs (pc + 200) b2 ++ p1BfifoStepEvs (pc + 300) b3 ++
  [(BitVec.ofNat 32 (pc + 400), .local), (BitVec.ofNat 32 (pc + 402), .local),
   (BitVec.ofNat 32 (pc + 404), .local), (BitVec.ofNat 32 (pc + 408), .local)]

def p1BfifoLoopEvs (pc : Nat) (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 32) :
    List (BitVec 32 × CommEvent) :=
  p1BfifoQuadEvs pc b0 b1 b2 b3 ++ p1BfifoQuadEvs pc b4 b5 b6 b7

def p2QuadEvs (pc : Nat) : List (BitVec 32 × CommEvent) :=
  p2StepEvs pc ++ p2StepEvs (pc + 104) ++ p2StepEvs (pc + 208) ++ p2StepEvs (pc + 312) ++
  [(BitVec.ofNat 32 (pc + 416), .local), (BitVec.ofNat 32 (pc + 418), .local),
   (BitVec.ofNat 32 (pc + 420), .local), (BitVec.ofNat 32 (pc + 424), .local)]

def p2LoopEpiEvs (pc : Nat) : List (BitVec 32 × CommEvent) :=
  p2QuadEvs pc ++ p2QuadEvs pc ++
  ([0, 2, 4, 6, 8, 10].map fun o => (BitVec.ofNat 32 (pc + 428 + o), .local))

end

private theorem coreExec_castEvs {ci : CoreImg} {cid : CoreId}
    {evs1 : List (BitVec 32 × CommEvent)} (evs2 : List (BitVec 32 × CommEvent))
    {c1 c2 : BioCoreState} {im1 im2 : Imem}
    (h : CoreExec ci cid evs1 c1 im1 c2 im2) (heq : evs1 = evs2) :
    CoreExec ci cid evs2 c1 im1 c2 im2 := heq ▸ h

private theorem win4Pass_cons (a0 a1 a2 a3 b : Nat) (bs : List Nat) (p : Nat) (ps : List Nat)
    (c0 c1 c2 c3 : Nat) :
    win4Pass a0 a1 a2 a3 (b :: bs) (p :: ps) c0 c1 c2 c3 =
      let r := win4Step a0 a1 a2 a3 b p c0 c1 c2 c3
      r.1 :: win4Pass a0 a1 a2 a3 bs ps r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 := rfl

private theorem win4Pass_nil (a0 a1 a2 a3 : Nat) (ps : List Nat) (c0 c1 c2 c3 : Nat) :
    win4Pass a0 a1 a2 a3 [] ps c0 c1 c2 c3 = [c0, c1, c2, c3] := rfl

private theorem win4Pass_quad4 (a0 a1 a2 a3 b0 b1 b2 b3 p0 p1 p2 p3 c0 c1 c2 c3 : Nat)
    {o0 o1 o2 o3 s0 s1 s2 s3 t0 t1 t2 t3 u0 u1 u2 u3 v0 v1 v2 v3 : Nat}
    (h0 : (o0, s0, s1, s2, s3) = win4Step a0 a1 a2 a3 b0 p0 c0 c1 c2 c3)
    (h1 : (o1, t0, t1, t2, t3) = win4Step a0 a1 a2 a3 b1 p1 s0 s1 s2 s3)
    (h2 : (o2, u0, u1, u2, u3) = win4Step a0 a1 a2 a3 b2 p2 t0 t1 t2 t3)
    (h3 : (o3, v0, v1, v2, v3) = win4Step a0 a1 a2 a3 b3 p3 u0 u1 u2 u3) :
    [o0, o1, o2, o3, v0, v1, v2, v3] =
      win4Pass a0 a1 a2 a3 [b0, b1, b2, b3] [p0, p1, p2, p3] c0 c1 c2 c3 := by
  rw [win4Pass_cons, ← h0]; dsimp only
  rw [win4Pass_cons, ← h1]; dsimp only
  rw [win4Pass_cons, ← h2]; dsimp only
  rw [win4Pass_cons, ← h3]; dsimp only
  rw [win4Pass_nil]

private theorem win4Pass_split4 (a0 a1 a2 a3 b0 b1 b2 b3 : Nat) (bs : List Nat)
    (p0 p1 p2 p3 : Nat) (ps : List Nat) (c0 c1 c2 c3 : Nat) :
    let r1 := win4Pass a0 a1 a2 a3 [b0, b1, b2, b3] [p0, p1, p2, p3] c0 c1 c2 c3
    win4Pass a0 a1 a2 a3 (b0 :: b1 :: b2 :: b3 :: bs) (p0 :: p1 :: p2 :: p3 :: ps) c0 c1 c2 c3 =
      r1.take 4 ++ win4Pass a0 a1 a2 a3 bs ps
        (r1.getD 4 0) (r1.getD 5 0) (r1.getD 6 0) (r1.getD 7 0) := by
  dsimp only
  rw [win4Pass_cons, win4Pass_cons]
  rcases win4Step a0 a1 a2 a3 b0 p0 c0 c1 c2 c3 with ⟨q0, s0, s1, s2, s3⟩; dsimp only
  rw [win4Pass_cons, win4Pass_cons]
  rcases win4Step a0 a1 a2 a3 b1 p1 s0 s1 s2 s3 with ⟨q1, t0, t1, t2, t3⟩; dsimp only
  rw [win4Pass_cons, win4Pass_cons]
  rcases win4Step a0 a1 a2 a3 b2 p2 t0 t1 t2 t3 with ⟨q2, u0, u1, u2, u3⟩; dsimp only
  rw [win4Pass_cons, win4Pass_cons]
  rcases win4Step a0 a1 a2 a3 b3 p3 u0 u1 u2 u3 with ⟨q3, v0, v1, v2, v3⟩; dsimp only
  rw [win4Pass_nil]; rfl

private theorem bv32_add_assoc_const (a b c : BitVec 32) : a + b + c = a + (b + c) := by grind

private theorem addr_idx_ne {a b : BitVec 32} (ha : a.toNat < 0x1000) (hb : b.toNat < 0x1000)
    (hne : a.toNat / 4 ≠ b.toNat / 4) : a.extractLsb' 2 10 ≠ b.extractLsb' 2 10 := by
  intro heq
  have := congrArg BitVec.toNat heq
  rw [addr_wordIdx_toNat ha, addr_wordIdx_toNat hb] at this
  exact hne this

public theorem rw_writeWord_ne_sameBase {base : BitVec 32} {lim : Nat}
    (hHi : base.toNat + lim ≤ 0x1000) (hAl : base.toNat % 4 = 0)
    {m : Imem} {k1 k2 v : BitVec 32}
    (h : k1.toNat + 4 ≤ lim ∧ k1.toNat % 4 = 0 ∧ k2.toNat + 4 ≤ lim ∧ k2.toNat % 4 = 0 ∧ k1 ≠ k2) :
    (m.writeWord ((base + k2).extractLsb' 2 10) v).readWord ((base + k1).extractLsb' 2 10) =
      m.readWord ((base + k1).extractLsb' 2 10) := by
  apply WordMem.readWord_writeWord_ne
  apply addr_idx_ne
  · simp only [BitVec.toNat_add]; omega
  · simp only [BitVec.toNat_add]; omega
  · intro heq; apply h.2.2.2.2; apply BitVec.eq_of_toNat_eq
    have h1 : (base + k2).toNat = base.toNat + k2.toNat := by simp only [BitVec.toNat_add]; omega
    have h2 : (base + k1).toNat = base.toNat + k1.toNat := by simp only [BitVec.toNat_add]; omega
    omega

public theorem rw_writeWord_ne_disjBase {b1 b2 : BitVec 32} {lim1 lim2 : Nat}
    (hHi1 : b1.toNat + lim1 ≤ 0x1000) (hAl1 : b1.toNat % 4 = 0)
    (hHi2 : b2.toNat + lim2 ≤ 0x1000) (hAl2 : b2.toNat % 4 = 0)
    (hDisj : b1.toNat + lim1 ≤ b2.toNat ∨ b2.toNat + lim2 ≤ b1.toNat)
    {m : Imem} {k1 k2 v : BitVec 32}
    (h : k1.toNat + 4 ≤ lim1 ∧ k1.toNat % 4 = 0 ∧ k2.toNat + 4 ≤ lim2 ∧ k2.toNat % 4 = 0) :
    (m.writeWord ((b2 + k2).extractLsb' 2 10) v).readWord ((b1 + k1).extractLsb' 2 10) =
      m.readWord ((b1 + k1).extractLsb' 2 10) := by
  apply WordMem.readWord_writeWord_ne
  apply addr_idx_ne
  · simp only [BitVec.toNat_add]; omega
  · simp only [BitVec.toNat_add]; omega
  · have h1 : (b2 + k2).toNat = b2.toNat + k2.toNat := by simp only [BitVec.toNat_add]; omega
    have h2 : (b1 + k1).toNat = b1.toNat + k1.toNat := by simp only [BitVec.toNat_add]; omega
    omega

private theorem bv32_add_neg1 (x : BitVec 32) : x + 0xffffffff#32 = x - 1#32 := by grind

private theorem checkBranchAt_bounds {ci : CoreImg} {pc kind : Nat} {r1 r2 : Kraken.RISCV.Reg}
    {ofs : Int64} {sz : Nat} (h : ci.checkBranchAt pc kind r1 r2 ofs sz = true) :
    pc % 2 = 0 ∧ pc + 2 < ci.textBytes := by
  unfold CoreImg.checkBranchAt at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact h.1.1.1

private theorem branchBack_tgt (ci : CoreImg) (pc k : Nat) (negK : Int64)
    (hneg : negK.toBitVec.setWidth 32 = BitVec.ofNat 32 (2 ^ 32 - k))
    (hk : k % 2 = 0 ∧ k < 2 ^ 32)
    (hd : ci.checkBranchAt (pc + k) 1 .x10 .x0 negK 4 = true) :
    (BitVec.ofNat 32 (pc + k) + negK.toBitVec.setWidth 32) &&& ~~~1#32 = BitVec.ofNat 32 pc := by
  have hTB := ci.hTextBytes; have hSG := ci.hStackGe; have hSL := ci.hStackLe; have hW := ci.hWords
  have ⟨hev, hlt⟩ := checkBranchAt_bounds hd
  have hsub : BitVec.ofNat 32 (pc + k) + negK.toBitVec.setWidth 32 = BitVec.ofNat 32 pc := by
    rw [hneg]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [hsub]
  exact bv32_even_and_not1 (by omega) (by omega)

private theorem p1Quad_exec (ci : CoreImg) (cid : CoreId) {im : Imem} {pc : Nat}
    (hdec : P1LoopDecOk ci pc)
    {ra sp a2 a3 t0 t1 t2 a0 a1 cnt outP bPtr x13 x14 x15 x26 em : BitVec 32}
    (hload : ci.Loaded im)
    (hbHi : bPtr.toNat + 16 ≤ 0x1000) (hbAl : bPtr.toNat % 4 = 0)
    (hoLo : 4 * ci.stackBaseWord ≤ outP.toNat) (hoHi : outP.toNat + 16 ≤ 0x1000)
    (hoAl : outP.toNat % 4 = 0)
    (hdisj : outP.toNat + 16 ≤ bPtr.toNat ∨ bPtr.toNat + 16 ≤ outP.toNat)
    (hcnt : cnt = 2#32 ∨ cnt = 1#32) :
    let b0 := im.readWord (bPtr.extractLsb' 2 10)
    let b1 := im.readWord ((bPtr + 4#32).extractLsb' 2 10)
    let b2 := im.readWord ((bPtr + 8#32).extractLsb' 2 10)
    let b3 := im.readWord ((bPtr + 12#32).extractLsb' 2 10)
    ∃ o0 o1 o2 o3 nt0 nt1 nt2 nx26 : BitVec 32,
      let im' := (((im.writeWord (outP.extractLsb' 2 10) o0).writeWord
        ((outP + 4#32).extractLsb' 2 10) o1).writeWord
        ((outP + 8#32).extractLsb' 2 10) o2).writeWord
        ((outP + 12#32).extractLsb' 2 10) o3
      ∃ st',
        CoreExec ci cid (p1QuadEvs pc)
          ⟨BitVec.ofNat 32 pc,
            ⟨ra, sp, a2, a3, t0, t1, t2, a0, a1, cnt, outP, bPtr, x13, x14, x15⟩,
            x26, em, false, none⟩ im st' im' ∧
        ci.Loaded im' ∧ st'.trapped = false ∧ st'.pendingWb = none ∧
        st'.pc = (if cnt = 2#32 then BitVec.ofNat 32 pc else BitVec.ofNat 32 (pc + 396)) ∧
        st'.regs.X2 = sp ∧ st'.regs.X3 = a2 ∧ st'.regs.X4 = a3 ∧
        st'.regs.X5 = nt0 ∧ st'.regs.X6 = nt1 ∧ st'.regs.X7 = nt2 ∧
        st'.regs.X8 = a0 ∧ st'.regs.X9 = a1 ∧ st'.regs.X10 = cnt - 1#32 ∧
        st'.regs.X11 = outP + 16#32 ∧ st'.regs.X12 = bPtr + 16#32 ∧ st'.gpioMask = nx26 ∧
        ([o0, o1, o2, o3, nt0, nt1, nt2, nx26].map BitVec.toNat) =
          win4Pass a0.toNat a1.toNat a2.toNat a3.toNat
            [b0.toNat, b1.toNat, b2.toNat, b3.toNat] [0, 0, 0, 0]
            t0.toNat t1.toNat t2.toNat x26.toNat := by
  rcases hdec with ⟨hd0a, hd0b, hd1a, hd1b, hd2a, hd2b, hd3a, hd3b, hdTail, hdBr⟩
  have hbOff : ∀ k, k ≤ 12 → k % 4 = 0 → isLocalWordAddr (bPtr + BitVec.ofNat 32 k) :=
    fun k hk hm =>
    ⟨by rw [addr_add_toNat (by omega)]; omega, by rw [addr_add_toNat (by omega)]; omega⟩
  have hoOff : ∀ k, k ≤ 12 → k % 4 = 0 → ci.isStackAddr (outP + BitVec.ofNat 32 k) := fun k hk hm =>
    ⟨by rw [addr_add_toNat (by omega)]; omega, by rw [addr_add_toNat (by omega)]; omega,
     by rw [addr_add_toNat (by omega)]; omega⟩
  obtain ⟨o0, u0a, u1a, u2a, u3a, s1, he0, hld0, htr0, hpw0, hpc0, h2_0, h3_0, h4_0, h5_0, h6_0,
    h7_0, h8_0, h9_0, h10_0, h11_0, h12_0, hgm_0, hm0⟩ :=
    p1Step_exec ci cid 0 (ra := ra) (sp := sp) (a2 := a2) (a3 := a3) (t0 := t0) (t1 := t1)
      (t2 := t2) (a0 := a0) (a1 := a1) (cnt := cnt) (outP := outP) (bPtr := bPtr) (x13 := x13)
      (x14 := x14) (x15 := x15) (x26 := x26) (em := em)
      hd0a hd0b rfl rfl hload (hbOff 0 (by omega) rfl) (hoOff 0 (by omega) rfl)
  rcases s1 with ⟨_, ⟨ra1, _, _, _, _, _, _, _, _, _, _, _, x13_1, x14_1, x15_1⟩, _, em1, _, _⟩
  dsimp only [rot4Put,
    rot4Get] at htr0 hpw0 hpc0 h2_0 h3_0 h4_0 h5_0 h6_0 h7_0 h8_0 h9_0 h10_0 h11_0 h12_0 hgm_0 hm0
  rcases htr0 with rfl; rcases hpw0 with rfl; rcases hpc0 with rfl; rcases h2_0.symm with rfl
  rcases h3_0.symm with rfl; rcases h4_0.symm with rfl; rcases h5_0.symm with rfl
  rcases h6_0.symm with rfl; rcases h7_0.symm with rfl; rcases h8_0.symm with rfl
  rcases h9_0.symm with rfl; rcases h10_0.symm with rfl; rcases h11_0.symm with rfl
  rcases h12_0.symm with rfl; rcases hgm_0.symm with rfl
  obtain ⟨o1, u0b, u1b, u2b, u3b, s2, he1, hld1, htr1, hpw1, hpc1, h2_1, h3_1, h4_1, h5_1, h6_1,
    h7_1, h8_1, h9_1, h10_1, h11_1, h12_1, hgm_1, hm1⟩ :=
    p1Step_exec ci cid 1 (ra := ra1) (sp := sp) (a2 := a2) (a3 := a3) (t0 := u3a) (t1 := u0a)
      (t2 := u1a) (a0 := a0) (a1 := a1) (cnt := cnt) (outP := outP) (bPtr := bPtr) (x13 := x13_1)
      (x14 := x14_1) (x15 := x15_1) (x26 := u2a) (em := em1)
      hd1a hd1b rfl rfl hld0 (hbOff 4 (by omega) rfl) (hoOff 4 (by omega) rfl)
  rcases s2 with ⟨_, ⟨ra2, _, _, _, _, _, _, _, _, _, _, _, x13_2, x14_2, x15_2⟩, _, em2, _, _⟩
  dsimp only [rot4Put,
    rot4Get] at htr1 hpw1 hpc1 h2_1 h3_1 h4_1 h5_1 h6_1 h7_1 h8_1 h9_1 h10_1 h11_1 h12_1 hgm_1 hm1
  rcases htr1 with rfl; rcases hpw1 with rfl; rcases hpc1 with rfl; rcases h2_1.symm with rfl
  rcases h3_1.symm with rfl; rcases h4_1.symm with rfl; rcases h5_1.symm with rfl
  rcases h6_1.symm with rfl; rcases h7_1.symm with rfl; rcases h8_1.symm with rfl
  rcases h9_1.symm with rfl; rcases h10_1.symm with rfl; rcases h11_1.symm with rfl
  rcases h12_1.symm with rfl; rcases hgm_1.symm with rfl
  obtain ⟨o2, u0c, u1c, u2c, u3c, s3, he2, hld2, htr2, hpw2, hpc2, h2_2, h3_2, h4_2, h5_2, h6_2,
    h7_2, h8_2, h9_2, h10_2, h11_2, h12_2, hgm_2, hm2⟩ :=
    p1Step_exec ci cid 2 (ra := ra2) (sp := sp) (a2 := a2) (a3 := a3) (t0 := u2b) (t1 := u3b)
      (t2 := u0b) (a0 := a0) (a1 := a1) (cnt := cnt) (outP := outP) (bPtr := bPtr) (x13 := x13_2)
      (x14 := x14_2) (x15 := x15_2) (x26 := u1b) (em := em2)
      hd2a hd2b rfl rfl hld1 (hbOff 8 (by omega) rfl) (hoOff 8 (by omega) rfl)
  rcases s3 with ⟨_, ⟨ra3, _, _, _, _, _, _, _, _, _, _, _, x13_3, x14_3, x15_3⟩, _, em3, _, _⟩
  dsimp only [rot4Put,
    rot4Get] at htr2 hpw2 hpc2 h2_2 h3_2 h4_2 h5_2 h6_2 h7_2 h8_2 h9_2 h10_2 h11_2 h12_2 hgm_2 hm2
  rcases htr2 with rfl; rcases hpw2 with rfl; rcases hpc2 with rfl; rcases h2_2.symm with rfl
  rcases h3_2.symm with rfl; rcases h4_2.symm with rfl; rcases h5_2.symm with rfl
  rcases h6_2.symm with rfl; rcases h7_2.symm with rfl; rcases h8_2.symm with rfl
  rcases h9_2.symm with rfl; rcases h10_2.symm with rfl; rcases h11_2.symm with rfl
  rcases h12_2.symm with rfl; rcases hgm_2.symm with rfl
  obtain ⟨o3, u0d, u1d, u2d, u3d, s4, he3, hld3, htr3, hpw3, hpc3, h2_3, h3_3, h4_3, h5_3, h6_3,
    h7_3, h8_3, h9_3, h10_3, h11_3, h12_3, hgm_3, hm3⟩ :=
    p1Step_exec ci cid 3 (ra := ra3) (sp := sp) (a2 := a2) (a3 := a3) (t0 := u1c) (t1 := u2c)
      (t2 := u3c) (a0 := a0) (a1 := a1) (cnt := cnt) (outP := outP) (bPtr := bPtr) (x13 := x13_3)
      (x14 := x14_3) (x15 := x15_3) (x26 := u0c) (em := em3)
      hd3a hd3b rfl rfl hld2 (hbOff 12 (by omega) rfl) (hoOff 12 (by omega) rfl)
  rcases s4 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _⟩
  dsimp only [rot4Put,
    rot4Get] at htr3 hpw3 hpc3 h2_3 h3_3 h4_3 h5_3 h6_3 h7_3 h8_3 h9_3 h10_3 h11_3 h12_3 hgm_3 hm3
  rcases htr3 with rfl; rcases hpw3 with rfl; rcases hpc3 with rfl; rcases h2_3.symm with rfl
  rcases h3_3.symm with rfl; rcases h4_3.symm with rfl; rcases h5_3.symm with rfl
  rcases h6_3.symm with rfl; rcases h7_3.symm with rfl; rcases h8_3.symm with rfl
  rcases h9_3.symm with rfl; rcases h10_3.symm with rfl; rcases h11_3.symm with rfl
  rcases h12_3.symm with rfl; rcases hgm_3.symm with rfl
  -- Tail: addi x12, x12, 16; addi x11, x11, 16; addi x10, x10, -1; bnez x10, -392
  have hsT : (ci.decodeSLBlock (pc + 384) 3).isSome = true := by rw [hdTail]; rfl
  have hgT : (ci.decodeSLBlock (pc + 384) 3).get hsT = loopTailOps (pc + 384) := by simp [hdTail]
  have hpT : ∀ cT imT, SLBlockPre3 ci cid ((ci.decodeSLBlock (pc + 384) 3).get hsT) cT imT [] := by
    intro cT imT; rw [hgT]
    dsimp only [loopTailOps, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg, evalBinOp,
      evalImmOp3, BioRegs.get, BioRegs.set]
    exact ⟨trivial, trivial, trivial, trivial⟩
  have hRunT : ∀ {evs0 cA imA cT imT}, CoreExec ci cid evs0 cA imA cT imT →
      ci.Loaded imT → cT.trapped = false → cT.pendingWb = none →
      cT.pc = BitVec.ofNat 32 (pc + 384) → _ :=
    fun {_ _ _ cT imT} _ hldT hntT hnpT hpcT =>
      coreExec_of_sl ci cid (pc + 384) 3 hldT hntT hnpT hpcT hsT (hpT cT imT)
  obtain ⟨heT, hldT, _, _⟩ := hRunT he3 hld3 rfl rfl (by simp only [Nat.add_assoc])
  rw [hgT] at heT hldT
  dsimp only [loopTailOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heT hldT
  rw [show (16 : Int64).toBitVec.setWidth 32 = 16#32 from rfl,
      show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 from rfl,
      bv32_add_neg1 cnt] at heT
  have hpcT : BitVec.ofNat 32 (pc + 384) + 2#32 + 2#32 + 4#32 = BitVec.ofNat 32 (pc + 392) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  rw [hpcT] at heT
  have hTgt := branchBack_tgt ci pc 392 (-392) rfl ⟨rfl, by decide⟩ hdBr
  have hFall : BitVec.ofNat 32 (pc + 392) + 4#32 = BitVec.ofNat 32 (pc + 396) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  have hRunBr : ∀ {evs0 cA imA cB imB}, CoreExec ci cid evs0 cA imA cB imB →
      ci.Loaded imB → cB.trapped = false → cB.pendingWb = none →
      cB.pc = BitVec.ofNat 32 (pc + 392) →
      CoreExec ci cid [(BitVec.ofNat 32 (pc + 392), .local)] cB imB
        { cB with pc := if branchTaken 1 (getSReg cB .x10) (getSReg cB .x0)
            then BitVec.ofNat 32 pc else BitVec.ofNat 32 (pc + 396) } imB :=
    fun _ hldB hntB hnpB hpcB =>
      coreExec_branch_tgt ci cid (pc + 392) 1 .x10 .x0 (-392) 4
        (BitVec.ofNat 32 pc) (BitVec.ofNat 32 (pc + 396)) hdBr hTgt hFall hldB hntB hnpB hpcB
  have heBr := hRunBr heT hldT rfl rfl rfl
  have hBrCond : (if branchTaken 1 (cnt - 1#32) 0#32 then BitVec.ofNat 32 pc
      else BitVec.ofNat 32 (pc + 396)) =
      (if cnt = 2#32 then BitVec.ofNat 32 pc else BitVec.ofNat 32 (pc + 396)) := by
    rcases hcnt with rfl | rfl <;> simp [branchTaken]
  have heAll := he0.trans (he1.trans (he2.trans (he3.trans (heT.trans heBr))))
  -- Simplify reads of bPtr through disjoint writes to outP
  have hDisjBO : bPtr.toNat + 16 ≤ outP.toNat ∨ outP.toNat + 16 ≤ bPtr.toNat := by omega
  simp (disch := decide) only [rw_writeWord_ne_disjBase hbHi hbAl hoHi hoAl hDisjBO] at hm1 hm2 hm3
  simp only [BitVec.add_zero] at heAll hldT hm0 hm1 hm2 hm3
  have heFinal := coreExec_castEvs (p1QuadEvs pc) heAll (by
    simp only [p1QuadEvs, List.cons_append, List.nil_append, List.append_assoc, Nat.add_assoc])
  refine ⟨o0, o1, o2, o3, u0d, u1d, u2d, u3d, _, heFinal, hldT, rfl, rfl, hBrCond,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  simp only [List.map]
  exact win4Pass_quad4 _ _ _ _ _ _ _ _ 0 0 0 0 _ _ _ _ hm0 hm1 hm2 hm3

public theorem p1Loop_exec (ci : CoreImg) (cid : CoreId) {im : Imem} {pc : Nat}
    (hdec : P1LoopDecOk ci pc)
    {ra sp a2 a3 a0 a1 bPtr x13 x14 x15 em : BitVec 32}
    (hload : ci.Loaded im)
    (hbHi : bPtr.toNat + 32 ≤ 0x1000) (hbAl : bPtr.toNat % 4 = 0)
    (hspLo : 4 * ci.stackBaseWord ≤ sp.toNat) (hspHi : sp.toNat + 32 ≤ 0x1000)
    (hspAl : sp.toNat % 4 = 0)
    (hdisj : sp.toNat + 32 ≤ bPtr.toNat ∨ bPtr.toNat + 32 ≤ sp.toNat) :
    let bs := readWords im bPtr 8
    ∃ o0 o1 o2 o3 o4 o5 o6 o7 w0 w1 w2 w3 : BitVec 32,
      let im' := (((((((im.writeWord (sp.extractLsb' 2 10) o0).writeWord
        ((sp + 4#32).extractLsb' 2 10) o1).writeWord
        ((sp + 8#32).extractLsb' 2 10) o2).writeWord
        ((sp + 12#32).extractLsb' 2 10) o3).writeWord
        ((sp + 16#32).extractLsb' 2 10) o4).writeWord
        ((sp + 20#32).extractLsb' 2 10) o5).writeWord
        ((sp + 24#32).extractLsb' 2 10) o6).writeWord
        ((sp + 28#32).extractLsb' 2 10) o7
      ∃ st',
        CoreExec ci cid (p1LoopEvs pc)
          ⟨BitVec.ofNat 32 pc,
            ⟨ra, sp, a2, a3, 0#32, 0#32, 0#32, a0, a1, 2#32, sp, bPtr, x13, x14, x15⟩,
            0#32, em, false, none⟩ im st' im' ∧
        ci.Loaded im' ∧ st'.trapped = false ∧ st'.pendingWb = none ∧
        st'.pc = BitVec.ofNat 32 (pc + 396) ∧
        st'.regs.X2 = sp ∧ st'.regs.X5 = w0 ∧ st'.regs.X6 = w1 ∧ st'.regs.X7 = w2 ∧
        st'.regs.X12 = bPtr + 32#32 ∧ st'.gpioMask = w3 ∧
        ([o0, o1, o2, o3, o4, o5, o6, o7, w0, w1, w2, w3].map BitVec.toNat) =
          win4Pass a0.toNat a1.toNat a2.toNat a3.toNat (bs.map BitVec.toNat)
            (List.replicate 8 0) 0 0 0 0 := by
  obtain ⟨o0, o1, o2, o3, w0a, w1a, w2a, w3a, s1, he1, hld1, htr1, hpw1, hpc1, h2_1, h3_1, h4_1,
    h5_1, h6_1, h7_1, h8_1, h9_1, h10_1, h11_1, h12_1, hgm_1, hm1⟩ :=
    p1Quad_exec ci cid hdec (ra := ra) (sp := sp) (a2 := a2) (a3 := a3) (t0 := 0#32) (t1 := 0#32)
      (t2 := 0#32) (a0 := a0) (a1 := a1) (cnt := 2#32) (outP := sp) (bPtr := bPtr) (x13 := x13)
      (x14 := x14) (x15 := x15) (x26 := 0#32) (em := em)
      hload (by omega) hbAl hspLo (by omega) hspAl (by omega) (Or.inl rfl)
  simp only [↓reduceIte, show (2#32 : BitVec 32) - 1#32 = 1#32 from rfl] at hpc1 h10_1
  rcases s1 with ⟨_, ⟨ra1, _, _, _, _, _, _, _, _, _, _, _, x13_1, x14_1, x15_1⟩, _, em1, _, _⟩
  dsimp only at htr1 hpw1 hpc1 h2_1 h3_1 h4_1 h5_1 h6_1 h7_1 h8_1 h9_1 h10_1 h11_1 h12_1 hgm_1
  rcases htr1 with rfl; rcases hpw1 with rfl; rcases hpc1 with rfl; rcases h2_1.symm with rfl
  rcases h3_1.symm with rfl; rcases h4_1.symm with rfl; rcases h5_1.symm with rfl
  rcases h6_1.symm with rfl; rcases h7_1.symm with rfl; rcases h8_1.symm with rfl
  rcases h9_1.symm with rfl; rcases h10_1 with rfl; rcases h11_1 with rfl; rcases h12_1 with rfl
  rcases hgm_1.symm with rfl
  have hb16 : (bPtr + 16#32).toNat = bPtr.toNat + 16 := addr_add_toNat (by omega)
  have hsp16 : (sp + 16#32).toNat = sp.toNat + 16 := addr_add_toNat (by omega)
  obtain ⟨o4, o5, o6, o7, w0b, w1b, w2b, w3b, s2, he2, hld2, htr2, hpw2, hpc2, h2_2, _, _,
    h5_2, h6_2, h7_2, _, _, _, _, h12_2, hgm_2, hm2⟩ :=
    p1Quad_exec ci cid hdec (ra := ra1) (sp := sp) (a2 := a2) (a3 := a3) (t0 := w0a) (t1 := w1a)
      (t2 := w2a) (a0 := a0) (a1 := a1) (cnt := 1#32) (outP := sp + 16#32) (bPtr := bPtr + 16#32)
      (x13 := x13_1) (x14 := x14_1) (x15 := x15_1) (x26 := w3a) (em := em1)
      hld1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inr rfl)
  simp only [show ¬((1#32 : BitVec 32) = 2#32) by decide, ↓reduceIte,
    bv32_add_assoc_const] at he2 hld2 hpc2 h12_2 hm2
  simp only [show (16#32 : BitVec 32) + 4#32 = 20#32 from rfl,
    show (16#32 : BitVec 32) + 8#32 = 24#32 from rfl,
    show (16#32 : BitVec 32) + 12#32 = 28#32 from rfl,
    show (16#32 : BitVec 32) + 16#32 = 32#32 from rfl] at he2 hld2 h12_2 hm2
  have hDisjBS : bPtr.toNat + 32 ≤ sp.toNat ∨ sp.toNat + 32 ≤ bPtr.toNat := by omega
  have hSp0 : sp.extractLsb' 2 10 = (sp + 0#32).extractLsb' 2 10 := by rw [BitVec.add_zero]
  have hB4 : ((im.writeWord (sp.extractLsb' 2 10) o0).writeWord ((sp + 4#32).extractLsb' 2 10)
      o1 |>.writeWord ((sp + 8#32).extractLsb' 2 10) o2 |>.writeWord ((sp + 12#32).extractLsb' 2 10)
      o3).readWord ((bPtr + 16#32).extractLsb' 2 10) = im.readWord ((bPtr +
        16#32).extractLsb' 2 10) := by
    rw [hSp0]; simp (disch := decide) only [rw_writeWord_ne_disjBase hbHi hbAl hspHi hspAl hDisjBS]
  have hB5 : ((im.writeWord (sp.extractLsb' 2 10) o0).writeWord ((sp + 4#32).extractLsb' 2 10)
      o1 |>.writeWord ((sp + 8#32).extractLsb' 2 10) o2 |>.writeWord ((sp + 12#32).extractLsb' 2 10)
      o3).readWord ((bPtr + 20#32).extractLsb' 2 10) = im.readWord ((bPtr +
        20#32).extractLsb' 2 10) := by
    rw [hSp0]; simp (disch := decide) only [rw_writeWord_ne_disjBase hbHi hbAl hspHi hspAl hDisjBS]
  have hB6 : ((im.writeWord (sp.extractLsb' 2 10) o0).writeWord ((sp + 4#32).extractLsb' 2 10)
      o1 |>.writeWord ((sp + 8#32).extractLsb' 2 10) o2 |>.writeWord ((sp + 12#32).extractLsb' 2 10)
      o3).readWord ((bPtr + 24#32).extractLsb' 2 10) = im.readWord ((bPtr +
        24#32).extractLsb' 2 10) := by
    rw [hSp0]; simp (disch := decide) only [rw_writeWord_ne_disjBase hbHi hbAl hspHi hspAl hDisjBS]
  have hB7 : ((im.writeWord (sp.extractLsb' 2 10) o0).writeWord ((sp + 4#32).extractLsb' 2 10)
      o1 |>.writeWord ((sp + 8#32).extractLsb' 2 10) o2 |>.writeWord ((sp + 12#32).extractLsb' 2 10)
      o3).readWord ((bPtr + 28#32).extractLsb' 2 10) = im.readWord ((bPtr +
        28#32).extractLsb' 2 10) := by
    rw [hSp0]; simp (disch := decide) only [rw_writeWord_ne_disjBase hbHi hbAl hspHi hspAl hDisjBS]
  rw [hB4, hB5, hB6, hB7] at hm2
  refine ⟨o0, o1, o2, o3, o4, o5, o6, o7, w0b, w1b, w2b, w3b, s2, he1.trans he2, hld2, htr2, hpw2,
    hpc2, h2_2, h5_2, h6_2, h7_2, h12_2, hgm_2, ?_⟩
  have hbsEq : readWords im bPtr 8 =
      [im.readWord (bPtr.extractLsb' 2 10), im.readWord ((bPtr + 4#32).extractLsb' 2 10),
       im.readWord ((bPtr + 8#32).extractLsb' 2 10), im.readWord ((bPtr + 12#32).extractLsb' 2 10),
       im.readWord ((bPtr + 16#32).extractLsb' 2 10), im.readWord ((bPtr + 20#32).extractLsb' 2 10),
       im.readWord ((bPtr + 24#32).extractLsb' 2 10), im.readWord ((bPtr +
         28#32).extractLsb' 2 10)] := by
    simp only [readWords, bv32_add_assoc_const]; rfl
  rw [hbsEq]
  simp only [List.map, List.replicate]
  rw [win4Pass_split4]
  simp only [show (0#32 : BitVec 32).toNat = 0 from rfl] at hm1
  simp only [List.map] at hm1 hm2
  rw [← hm1]
  simp only [List.take, List.getD_cons_zero, List.getD_cons_succ, ← hm2]
  rfl

private theorem p1BfifoQuad_exec (ci : CoreImg) (cid : CoreId) {im : Imem} {pc : Nat}
    (hdec : P1BfifoLoopDecOk ci pc)
    {ra sp a2 a3 t0 t1 t2 a0 a1 cnt outP bPtr x13 x14 x15 x26 em b0 b1 b2 b3 : BitVec 32}
    (hload : ci.Loaded im)
    (hbLo : 4 * ci.stackBaseWord ≤ bPtr.toNat) (hbHi : bPtr.toNat + 16 ≤ 0x1000)
    (hbAl : bPtr.toNat % 4 = 0)
    (hoLo : 4 * ci.stackBaseWord ≤ outP.toNat) (hoHi : outP.toNat + 16 ≤ 0x1000)
    (hoAl : outP.toNat % 4 = 0)
    (hcnt : cnt = 2#32 ∨ cnt = 1#32) :
    ∃ o0 o1 o2 o3 nt0 nt1 nt2 nx26 : BitVec 32,
      let im1 := (im.writeWord (bPtr.extractLsb' 2 10) b0).writeWord (outP.extractLsb' 2 10) o0
      let im2 := (im1.writeWord ((bPtr + 4#32).extractLsb' 2 10) b1).writeWord
        ((outP + 4#32).extractLsb' 2 10) o1
      let im3 := (im2.writeWord ((bPtr + 8#32).extractLsb' 2 10) b2).writeWord
        ((outP + 8#32).extractLsb' 2 10) o2
      let im' := (im3.writeWord ((bPtr + 12#32).extractLsb' 2 10) b3).writeWord
        ((outP + 12#32).extractLsb' 2 10) o3
      ∃ st',
        CoreExec ci cid (p1BfifoQuadEvs pc b0 b1 b2 b3)
          ⟨BitVec.ofNat 32 pc,
            ⟨ra, sp, a2, a3, t0, t1, t2, a0, a1, cnt, outP, bPtr, x13, x14, x15⟩,
            x26, em, false, none⟩ im st' im' ∧
        ci.Loaded im' ∧ st'.trapped = false ∧ st'.pendingWb = none ∧
        st'.pc = (if cnt = 2#32 then BitVec.ofNat 32 pc else BitVec.ofNat 32 (pc + 412)) ∧
        st'.regs.X2 = sp ∧ st'.regs.X3 = a2 ∧ st'.regs.X4 = a3 ∧
        st'.regs.X5 = nt0 ∧ st'.regs.X6 = nt1 ∧ st'.regs.X7 = nt2 ∧
        st'.regs.X8 = a0 ∧ st'.regs.X9 = a1 ∧ st'.regs.X10 = cnt - 1#32 ∧
        st'.regs.X11 = outP + 16#32 ∧ st'.regs.X12 = bPtr + 16#32 ∧ st'.gpioMask = nx26 ∧
        ([o0, o1, o2, o3, nt0, nt1, nt2, nx26].map BitVec.toNat) =
          win4Pass a0.toNat a1.toNat a2.toNat a3.toNat
            [b0.toNat, b1.toNat, b2.toNat, b3.toNat] [0, 0, 0, 0]
            t0.toNat t1.toNat t2.toNat x26.toNat := by
  rcases hdec with ⟨hd0a, hd0b, hd1a, hd1b, hd2a, hd2b, hd3a, hd3b, hdTail, hdBr⟩
  have hbOff : ∀ k, k ≤ 12 → k % 4 = 0 → ci.isStackAddr (bPtr + BitVec.ofNat 32 k) := fun k hk hm =>
    ⟨by rw [addr_add_toNat (by omega)]; omega, by rw [addr_add_toNat (by omega)]; omega,
     by rw [addr_add_toNat (by omega)]; omega⟩
  have hoOff : ∀ k, k ≤ 12 → k % 4 = 0 → ci.isStackAddr (outP + BitVec.ofNat 32 k) := fun k hk hm =>
    ⟨by rw [addr_add_toNat (by omega)]; omega, by rw [addr_add_toNat (by omega)]; omega,
     by rw [addr_add_toNat (by omega)]; omega⟩
  obtain ⟨o0, u0a, u1a, u2a, u3a, s1, he0, hld0, htr0, hpw0, hpc0, h2_0, h3_0, h4_0, h5_0, h6_0,
    h7_0, h8_0, h9_0, h10_0, h11_0, h12_0, hgm_0, hm0⟩ :=
    p1BfifoStep_exec ci cid 0 (ra := ra) (sp := sp) (a2 := a2) (a3 := a3) (t0 := t0) (t1 := t1)
      (t2 := t2) (a0 := a0) (a1 := a1) (cnt := cnt) (outP := outP) (bPtr := bPtr) (x13 := x13)
      (x14 := x14) (x15 := x15) (x26 := x26) (em := em) (bj := b0)
      hd0a hd0b rfl rfl hload (hbOff 0 (by omega) rfl) (hoOff 0 (by omega) rfl)
  rcases s1 with ⟨_, ⟨ra1, _, _, _, _, _, _, _, _, _, _, _, x13_1, x14_1, x15_1⟩, _, em1, _, _⟩
  dsimp only [rot4Put,
    rot4Get] at htr0 hpw0 hpc0 h2_0 h3_0 h4_0 h5_0 h6_0 h7_0 h8_0 h9_0 h10_0 h11_0 h12_0 hgm_0 hm0
  rcases htr0 with rfl; rcases hpw0 with rfl; rcases hpc0 with rfl; rcases h2_0.symm with rfl
  rcases h3_0.symm with rfl; rcases h4_0.symm with rfl; rcases h5_0.symm with rfl
  rcases h6_0.symm with rfl; rcases h7_0.symm with rfl; rcases h8_0.symm with rfl
  rcases h9_0.symm with rfl; rcases h10_0.symm with rfl; rcases h11_0.symm with rfl
  rcases h12_0.symm with rfl; rcases hgm_0.symm with rfl
  obtain ⟨o1, u0b, u1b, u2b, u3b, s2, he1, hld1, htr1, hpw1, hpc1, h2_1, h3_1, h4_1, h5_1, h6_1,
    h7_1, h8_1, h9_1, h10_1, h11_1, h12_1, hgm_1, hm1⟩ :=
    p1BfifoStep_exec ci cid 1 (ra := ra1) (sp := sp) (a2 := a2) (a3 := a3) (t0 := u3a) (t1 := u0a)
      (t2 := u1a) (a0 := a0) (a1 := a1) (cnt := cnt) (outP := outP) (bPtr := bPtr) (x13 := x13_1)
      (x14 := x14_1) (x15 := x15_1) (x26 := u2a) (em := em1) (bj := b1)
      hd1a hd1b rfl rfl hld0 (hbOff 4 (by omega) rfl) (hoOff 4 (by omega) rfl)
  rcases s2 with ⟨_, ⟨ra2, _, _, _, _, _, _, _, _, _, _, _, x13_2, x14_2, x15_2⟩, _, em2, _, _⟩
  dsimp only [rot4Put,
    rot4Get] at htr1 hpw1 hpc1 h2_1 h3_1 h4_1 h5_1 h6_1 h7_1 h8_1 h9_1 h10_1 h11_1 h12_1 hgm_1 hm1
  rcases htr1 with rfl; rcases hpw1 with rfl; rcases hpc1 with rfl; rcases h2_1.symm with rfl
  rcases h3_1.symm with rfl; rcases h4_1.symm with rfl; rcases h5_1.symm with rfl
  rcases h6_1.symm with rfl; rcases h7_1.symm with rfl; rcases h8_1.symm with rfl
  rcases h9_1.symm with rfl; rcases h10_1.symm with rfl; rcases h11_1.symm with rfl
  rcases h12_1.symm with rfl; rcases hgm_1.symm with rfl
  obtain ⟨o2, u0c, u1c, u2c, u3c, s3, he2, hld2, htr2, hpw2, hpc2, h2_2, h3_2, h4_2, h5_2, h6_2,
    h7_2, h8_2, h9_2, h10_2, h11_2, h12_2, hgm_2, hm2⟩ :=
    p1BfifoStep_exec ci cid 2 (ra := ra2) (sp := sp) (a2 := a2) (a3 := a3) (t0 := u2b) (t1 := u3b)
      (t2 := u0b) (a0 := a0) (a1 := a1) (cnt := cnt) (outP := outP) (bPtr := bPtr) (x13 := x13_2)
      (x14 := x14_2) (x15 := x15_2) (x26 := u1b) (em := em2) (bj := b2)
      hd2a hd2b rfl rfl hld1 (hbOff 8 (by omega) rfl) (hoOff 8 (by omega) rfl)
  rcases s3 with ⟨_, ⟨ra3, _, _, _, _, _, _, _, _, _, _, _, x13_3, x14_3, x15_3⟩, _, em3, _, _⟩
  dsimp only [rot4Put,
    rot4Get] at htr2 hpw2 hpc2 h2_2 h3_2 h4_2 h5_2 h6_2 h7_2 h8_2 h9_2 h10_2 h11_2 h12_2 hgm_2 hm2
  rcases htr2 with rfl; rcases hpw2 with rfl; rcases hpc2 with rfl; rcases h2_2.symm with rfl
  rcases h3_2.symm with rfl; rcases h4_2.symm with rfl; rcases h5_2.symm with rfl
  rcases h6_2.symm with rfl; rcases h7_2.symm with rfl; rcases h8_2.symm with rfl
  rcases h9_2.symm with rfl; rcases h10_2.symm with rfl; rcases h11_2.symm with rfl
  rcases h12_2.symm with rfl; rcases hgm_2.symm with rfl
  obtain ⟨o3, u0d, u1d, u2d, u3d, s4, he3, hld3, htr3, hpw3, hpc3, h2_3, h3_3, h4_3, h5_3, h6_3,
    h7_3, h8_3, h9_3, h10_3, h11_3, h12_3, hgm_3, hm3⟩ :=
    p1BfifoStep_exec ci cid 3 (ra := ra3) (sp := sp) (a2 := a2) (a3 := a3) (t0 := u1c) (t1 := u2c)
      (t2 := u3c) (a0 := a0) (a1 := a1) (cnt := cnt) (outP := outP) (bPtr := bPtr) (x13 := x13_3)
      (x14 := x14_3) (x15 := x15_3) (x26 := u0c) (em := em3) (bj := b3)
      hd3a hd3b rfl rfl hld2 (hbOff 12 (by omega) rfl) (hoOff 12 (by omega) rfl)
  rcases s4 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _⟩
  dsimp only [rot4Put,
    rot4Get] at htr3 hpw3 hpc3 h2_3 h3_3 h4_3 h5_3 h6_3 h7_3 h8_3 h9_3 h10_3 h11_3 h12_3 hgm_3 hm3
  rcases htr3 with rfl; rcases hpw3 with rfl; rcases hpc3 with rfl; rcases h2_3.symm with rfl
  rcases h3_3.symm with rfl; rcases h4_3.symm with rfl; rcases h5_3.symm with rfl
  rcases h6_3.symm with rfl; rcases h7_3.symm with rfl; rcases h8_3.symm with rfl
  rcases h9_3.symm with rfl; rcases h10_3.symm with rfl; rcases h11_3.symm with rfl
  rcases h12_3.symm with rfl; rcases hgm_3.symm with rfl
  have hsT : (ci.decodeSLBlock (pc + 400) 3).isSome = true := by rw [hdTail]; rfl
  have hgT : (ci.decodeSLBlock (pc + 400) 3).get hsT = loopTailOps (pc + 400) := by simp [hdTail]
  have hpT : ∀ cT imT, SLBlockPre3 ci cid ((ci.decodeSLBlock (pc + 400) 3).get hsT) cT imT [] := by
    intro cT imT; rw [hgT]
    dsimp only [loopTailOps, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg, evalBinOp,
      evalImmOp3, BioRegs.get, BioRegs.set]
    exact ⟨trivial, trivial, trivial, trivial⟩
  have hRunT : ∀ {evs0 cA imA cT imT}, CoreExec ci cid evs0 cA imA cT imT →
      ci.Loaded imT → cT.trapped = false → cT.pendingWb = none →
      cT.pc = BitVec.ofNat 32 (pc + 400) → _ :=
    fun {_ _ _ cT imT} _ hldT hntT hnpT hpcT =>
      coreExec_of_sl ci cid (pc + 400) 3 hldT hntT hnpT hpcT hsT (hpT cT imT)
  obtain ⟨heT, hldT, _, _⟩ := hRunT he3 hld3 rfl rfl (by simp only [Nat.add_assoc])
  rw [hgT] at heT hldT
  dsimp only [loopTailOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heT hldT
  rw [show (16 : Int64).toBitVec.setWidth 32 = 16#32 from rfl,
      show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 from rfl,
      bv32_add_neg1 cnt] at heT
  have hpcT : BitVec.ofNat 32 (pc + 400) + 2#32 + 2#32 + 4#32 = BitVec.ofNat 32 (pc + 408) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  rw [hpcT] at heT
  have hTgt := branchBack_tgt ci pc 408 (-408) rfl ⟨rfl, by decide⟩ hdBr
  have hFall : BitVec.ofNat 32 (pc + 408) + 4#32 = BitVec.ofNat 32 (pc + 412) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  have hRunBr : ∀ {evs0 cA imA cB imB}, CoreExec ci cid evs0 cA imA cB imB →
      ci.Loaded imB → cB.trapped = false → cB.pendingWb = none →
      cB.pc = BitVec.ofNat 32 (pc + 408) →
      CoreExec ci cid [(BitVec.ofNat 32 (pc + 408), .local)] cB imB
        { cB with pc := if branchTaken 1 (getSReg cB .x10) (getSReg cB .x0)
            then BitVec.ofNat 32 pc else BitVec.ofNat 32 (pc + 412) } imB :=
    fun _ hldB hntB hnpB hpcB =>
      coreExec_branch_tgt ci cid (pc + 408) 1 .x10 .x0 (-408) 4
        (BitVec.ofNat 32 pc) (BitVec.ofNat 32 (pc + 412)) hdBr hTgt hFall hldB hntB hnpB hpcB
  have heBr := hRunBr heT hldT rfl rfl rfl
  have hBrCond : (if branchTaken 1 (cnt - 1#32) 0#32 then BitVec.ofNat 32 pc
      else BitVec.ofNat 32 (pc + 412)) =
      (if cnt = 2#32 then BitVec.ofNat 32 pc else BitVec.ofNat 32 (pc + 412)) := by
    rcases hcnt with rfl | rfl <;> simp [branchTaken]
  have heAll := he0.trans (he1.trans (he2.trans (he3.trans (heT.trans heBr))))
  simp only [BitVec.add_zero] at heAll hldT
  have heFinal := coreExec_castEvs (p1BfifoQuadEvs pc b0 b1 b2 b3) heAll (by
    simp only [p1BfifoQuadEvs, List.cons_append, List.nil_append, List.append_assoc, Nat.add_assoc])
  refine ⟨o0, o1, o2, o3, u0d, u1d, u2d, u3d, _, heFinal, hldT, rfl, rfl, hBrCond,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  simp only [List.map]
  exact win4Pass_quad4 _ _ _ _ _ _ _ _ 0 0 0 0 _ _ _ _ hm0 hm1 hm2 hm3

private theorem p2Quad_exec (ci : CoreImg) (cid : CoreId) {im : Imem} {pc : Nat}
    (hdec : P2LoopDecOk ci pc)
    {ra sp a2 a3 t0 t1 t2 a0 a1 cnt outP bPtr x13 x14 x15 x26 em : BitVec 32}
    (hload : ci.Loaded im)
    (hbHi : bPtr.toNat + 16 ≤ 0x1000) (hbAl : bPtr.toNat % 4 = 0)
    (hoLo : 4 * ci.stackBaseWord ≤ outP.toNat) (hoHi : outP.toNat + 16 ≤ 0x1000)
    (hoAl : outP.toNat % 4 = 0)
    (hdisj : outP.toNat + 16 ≤ bPtr.toNat ∨ bPtr.toNat + 16 ≤ outP.toNat)
    (hcnt : cnt = 2#32 ∨ cnt = 1#32) :
    let b0 := im.readWord (bPtr.extractLsb' 2 10)
    let b1 := im.readWord ((bPtr + 4#32).extractLsb' 2 10)
    let b2 := im.readWord ((bPtr + 8#32).extractLsb' 2 10)
    let b3 := im.readWord ((bPtr + 12#32).extractLsb' 2 10)
    let p0 := im.readWord (outP.extractLsb' 2 10)
    let p1 := im.readWord ((outP + 4#32).extractLsb' 2 10)
    let p2 := im.readWord ((outP + 8#32).extractLsb' 2 10)
    let p3 := im.readWord ((outP + 12#32).extractLsb' 2 10)
    ∃ o0 o1 o2 o3 nt0 nt1 nt2 nx26 : BitVec 32,
      let im' := (((im.writeWord (outP.extractLsb' 2 10) o0).writeWord
        ((outP + 4#32).extractLsb' 2 10) o1).writeWord
        ((outP + 8#32).extractLsb' 2 10) o2).writeWord
        ((outP + 12#32).extractLsb' 2 10) o3
      ∃ st',
        CoreExec ci cid (p2QuadEvs pc)
          ⟨BitVec.ofNat 32 pc,
            ⟨ra, sp, a2, a3, t0, t1, t2, a0, a1, cnt, outP, bPtr, x13, x14, x15⟩,
            x26, em, false, none⟩ im st' im' ∧
        ci.Loaded im' ∧ st'.trapped = false ∧ st'.pendingWb = none ∧
        st'.pc = (if cnt = 2#32 then BitVec.ofNat 32 pc else BitVec.ofNat 32 (pc + 428)) ∧
        st'.regs.X2 = sp ∧ st'.regs.X3 = a2 ∧ st'.regs.X4 = a3 ∧
        st'.regs.X5 = nt0 ∧ st'.regs.X6 = nt1 ∧ st'.regs.X7 = nt2 ∧
        st'.regs.X8 = a0 ∧ st'.regs.X9 = a1 ∧ st'.regs.X10 = cnt - 1#32 ∧
        st'.regs.X11 = outP + 16#32 ∧ st'.regs.X12 = bPtr + 16#32 ∧ st'.gpioMask = nx26 ∧
        ([o0, o1, o2, o3, nt0, nt1, nt2, nx26].map BitVec.toNat) =
          win4Pass a0.toNat a1.toNat a2.toNat a3.toNat
            [b0.toNat, b1.toNat, b2.toNat, b3.toNat]
            [p0.toNat, p1.toNat, p2.toNat, p3.toNat]
            t0.toNat t1.toNat t2.toNat x26.toNat := by
  rcases hdec with ⟨hd0a, hd0b, hd1a, hd1b, hd2a, hd2b, hd3a, hd3b, hdTail, hdBr, _⟩
  have hbOff : ∀ k, k ≤ 12 → k % 4 = 0 → isLocalWordAddr (bPtr + BitVec.ofNat 32 k) :=
    fun k hk hm =>
    ⟨by rw [addr_add_toNat (by omega)]; omega, by rw [addr_add_toNat (by omega)]; omega⟩
  have hoOff : ∀ k, k ≤ 12 → k % 4 = 0 → ci.isStackAddr (outP + BitVec.ofNat 32 k) := fun k hk hm =>
    ⟨by rw [addr_add_toNat (by omega)]; omega, by rw [addr_add_toNat (by omega)]; omega,
     by rw [addr_add_toNat (by omega)]; omega⟩
  obtain ⟨o0, u0a, u1a, u2a, u3a, s1, he0, hld0, htr0, hpw0, hpc0, h2_0, h3_0, h4_0, h5_0, h6_0,
    h7_0, h8_0, h9_0, h10_0, h11_0, h12_0, hgm_0, hm0⟩ :=
    p2Step_exec ci cid 0 (ra := ra) (sp := sp) (a2 := a2) (a3 := a3) (t0 := t0) (t1 := t1)
      (t2 := t2) (a0 := a0) (a1 := a1) (cnt := cnt) (outP := outP) (bPtr := bPtr) (x13 := x13)
      (x14 := x14) (x15 := x15) (x26 := x26) (em := em)
      hd0a hd0b rfl rfl hload (hbOff 0 (by omega) rfl) (hoOff 0 (by omega) rfl)
  rcases s1 with ⟨_, ⟨ra1, _, _, _, _, _, _, _, _, _, _, _, x13_1, x14_1, x15_1⟩, _, em1, _, _⟩
  dsimp only [rot4Put,
    rot4Get] at htr0 hpw0 hpc0 h2_0 h3_0 h4_0 h5_0 h6_0 h7_0 h8_0 h9_0 h10_0 h11_0 h12_0 hgm_0 hm0
  rcases htr0 with rfl; rcases hpw0 with rfl; rcases hpc0 with rfl; rcases h2_0.symm with rfl
  rcases h3_0.symm with rfl; rcases h4_0.symm with rfl; rcases h5_0.symm with rfl
  rcases h6_0.symm with rfl; rcases h7_0.symm with rfl; rcases h8_0.symm with rfl
  rcases h9_0.symm with rfl; rcases h10_0.symm with rfl; rcases h11_0.symm with rfl
  rcases h12_0.symm with rfl; rcases hgm_0.symm with rfl
  obtain ⟨o1, u0b, u1b, u2b, u3b, s2, he1, hld1, htr1, hpw1, hpc1, h2_1, h3_1, h4_1, h5_1, h6_1,
    h7_1, h8_1, h9_1, h10_1, h11_1, h12_1, hgm_1, hm1⟩ :=
    p2Step_exec ci cid 1 (ra := ra1) (sp := sp) (a2 := a2) (a3 := a3) (t0 := u3a) (t1 := u0a)
      (t2 := u1a) (a0 := a0) (a1 := a1) (cnt := cnt) (outP := outP) (bPtr := bPtr) (x13 := x13_1)
      (x14 := x14_1) (x15 := x15_1) (x26 := u2a) (em := em1)
      hd1a hd1b rfl rfl hld0 (hbOff 4 (by omega) rfl) (hoOff 4 (by omega) rfl)
  rcases s2 with ⟨_, ⟨ra2, _, _, _, _, _, _, _, _, _, _, _, x13_2, x14_2, x15_2⟩, _, em2, _, _⟩
  dsimp only [rot4Put,
    rot4Get] at htr1 hpw1 hpc1 h2_1 h3_1 h4_1 h5_1 h6_1 h7_1 h8_1 h9_1 h10_1 h11_1 h12_1 hgm_1 hm1
  rcases htr1 with rfl; rcases hpw1 with rfl; rcases hpc1 with rfl; rcases h2_1.symm with rfl
  rcases h3_1.symm with rfl; rcases h4_1.symm with rfl; rcases h5_1.symm with rfl
  rcases h6_1.symm with rfl; rcases h7_1.symm with rfl; rcases h8_1.symm with rfl
  rcases h9_1.symm with rfl; rcases h10_1.symm with rfl; rcases h11_1.symm with rfl
  rcases h12_1.symm with rfl; rcases hgm_1.symm with rfl
  obtain ⟨o2, u0c, u1c, u2c, u3c, s3, he2, hld2, htr2, hpw2, hpc2, h2_2, h3_2, h4_2, h5_2, h6_2,
    h7_2, h8_2, h9_2, h10_2, h11_2, h12_2, hgm_2, hm2⟩ :=
    p2Step_exec ci cid 2 (ra := ra2) (sp := sp) (a2 := a2) (a3 := a3) (t0 := u2b) (t1 := u3b)
      (t2 := u0b) (a0 := a0) (a1 := a1) (cnt := cnt) (outP := outP) (bPtr := bPtr) (x13 := x13_2)
      (x14 := x14_2) (x15 := x15_2) (x26 := u1b) (em := em2)
      hd2a hd2b rfl rfl hld1 (hbOff 8 (by omega) rfl) (hoOff 8 (by omega) rfl)
  rcases s3 with ⟨_, ⟨ra3, _, _, _, _, _, _, _, _, _, _, _, x13_3, x14_3, x15_3⟩, _, em3, _, _⟩
  dsimp only [rot4Put,
    rot4Get] at htr2 hpw2 hpc2 h2_2 h3_2 h4_2 h5_2 h6_2 h7_2 h8_2 h9_2 h10_2 h11_2 h12_2 hgm_2 hm2
  rcases htr2 with rfl; rcases hpw2 with rfl; rcases hpc2 with rfl; rcases h2_2.symm with rfl
  rcases h3_2.symm with rfl; rcases h4_2.symm with rfl; rcases h5_2.symm with rfl
  rcases h6_2.symm with rfl; rcases h7_2.symm with rfl; rcases h8_2.symm with rfl
  rcases h9_2.symm with rfl; rcases h10_2.symm with rfl; rcases h11_2.symm with rfl
  rcases h12_2.symm with rfl; rcases hgm_2.symm with rfl
  obtain ⟨o3, u0d, u1d, u2d, u3d, s4, he3, hld3, htr3, hpw3, hpc3, h2_3, h3_3, h4_3, h5_3, h6_3,
    h7_3, h8_3, h9_3, h10_3, h11_3, h12_3, hgm_3, hm3⟩ :=
    p2Step_exec ci cid 3 (ra := ra3) (sp := sp) (a2 := a2) (a3 := a3) (t0 := u1c) (t1 := u2c)
      (t2 := u3c) (a0 := a0) (a1 := a1) (cnt := cnt) (outP := outP) (bPtr := bPtr) (x13 := x13_3)
      (x14 := x14_3) (x15 := x15_3) (x26 := u0c) (em := em3)
      hd3a hd3b rfl rfl hld2 (hbOff 12 (by omega) rfl) (hoOff 12 (by omega) rfl)
  rcases s4 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _⟩
  dsimp only [rot4Put,
    rot4Get] at htr3 hpw3 hpc3 h2_3 h3_3 h4_3 h5_3 h6_3 h7_3 h8_3 h9_3 h10_3 h11_3 h12_3 hgm_3 hm3
  rcases htr3 with rfl; rcases hpw3 with rfl; rcases hpc3 with rfl; rcases h2_3.symm with rfl
  rcases h3_3.symm with rfl; rcases h4_3.symm with rfl; rcases h5_3.symm with rfl
  rcases h6_3.symm with rfl; rcases h7_3.symm with rfl; rcases h8_3.symm with rfl
  rcases h9_3.symm with rfl; rcases h10_3.symm with rfl; rcases h11_3.symm with rfl
  rcases h12_3.symm with rfl; rcases hgm_3.symm with rfl
  have hsT : (ci.decodeSLBlock (pc + 416) 3).isSome = true := by rw [hdTail]; rfl
  have hgT : (ci.decodeSLBlock (pc + 416) 3).get hsT = loopTailOps (pc + 416) := by simp [hdTail]
  have hpT : ∀ cT imT, SLBlockPre3 ci cid ((ci.decodeSLBlock (pc + 416) 3).get hsT) cT imT [] := by
    intro cT imT; rw [hgT]
    dsimp only [loopTailOps, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg, evalBinOp,
      evalImmOp3, BioRegs.get, BioRegs.set]
    exact ⟨trivial, trivial, trivial, trivial⟩
  have hRunT : ∀ {evs0 cA imA cT imT}, CoreExec ci cid evs0 cA imA cT imT →
      ci.Loaded imT → cT.trapped = false → cT.pendingWb = none →
      cT.pc = BitVec.ofNat 32 (pc + 416) → _ :=
    fun {_ _ _ cT imT} _ hldT hntT hnpT hpcT =>
      coreExec_of_sl ci cid (pc + 416) 3 hldT hntT hnpT hpcT hsT (hpT cT imT)
  obtain ⟨heT, hldT, _, _⟩ := hRunT he3 hld3 rfl rfl (by simp only [Nat.add_assoc])
  rw [hgT] at heT hldT
  dsimp only [loopTailOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heT hldT
  rw [show (16 : Int64).toBitVec.setWidth 32 = 16#32 from rfl,
      show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 from rfl,
      bv32_add_neg1 cnt] at heT
  have hpcT : BitVec.ofNat 32 (pc + 416) + 2#32 + 2#32 + 4#32 = BitVec.ofNat 32 (pc + 424) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  rw [hpcT] at heT
  have hTgt := branchBack_tgt ci pc 424 (-424) rfl ⟨rfl, by decide⟩ hdBr
  have hFall : BitVec.ofNat 32 (pc + 424) + 4#32 = BitVec.ofNat 32 (pc + 428) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  have hRunBr : ∀ {evs0 cA imA cB imB}, CoreExec ci cid evs0 cA imA cB imB →
      ci.Loaded imB → cB.trapped = false → cB.pendingWb = none →
      cB.pc = BitVec.ofNat 32 (pc + 424) →
      CoreExec ci cid [(BitVec.ofNat 32 (pc + 424), .local)] cB imB
        { cB with pc := if branchTaken 1 (getSReg cB .x10) (getSReg cB .x0)
            then BitVec.ofNat 32 pc else BitVec.ofNat 32 (pc + 428) } imB :=
    fun _ hldB hntB hnpB hpcB =>
      coreExec_branch_tgt ci cid (pc + 424) 1 .x10 .x0 (-424) 4
        (BitVec.ofNat 32 pc) (BitVec.ofNat 32 (pc + 428)) hdBr hTgt hFall hldB hntB hnpB hpcB
  have heBr := hRunBr heT hldT rfl rfl rfl
  have hBrCond : (if branchTaken 1 (cnt - 1#32) 0#32 then BitVec.ofNat 32 pc
      else BitVec.ofNat 32 (pc + 428)) =
      (if cnt = 2#32 then BitVec.ofNat 32 pc else BitVec.ofNat 32 (pc + 428)) := by
    rcases hcnt with rfl | rfl <;> simp [branchTaken]
  have heAll := he0.trans (he1.trans (he2.trans (he3.trans (heT.trans heBr))))
  have hDisjBO : bPtr.toNat + 16 ≤ outP.toNat ∨ outP.toNat + 16 ≤ bPtr.toNat := by omega
  simp (disch := decide) only [rw_writeWord_ne_disjBase hbHi hbAl hoHi hoAl hDisjBO,
    rw_writeWord_ne_sameBase hoHi hoAl] at hm1 hm2 hm3
  simp only [BitVec.add_zero] at heAll hldT hm0 hm1 hm2 hm3
  have heFinal := coreExec_castEvs (p2QuadEvs pc) heAll (by
    simp only [p2QuadEvs, List.cons_append, List.nil_append, List.append_assoc, Nat.add_assoc])
  refine ⟨o0, o1, o2, o3, u0d, u1d, u2d, u3d, _, heFinal, hldT, rfl, rfl, hBrCond,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  simp only [List.map]
  exact win4Pass_quad4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm0 hm1 hm2 hm3

public theorem p1BfifoLoop_exec (ci : CoreImg) (cid : CoreId) {im : Imem} {pc : Nat}
    (hdec : P1BfifoLoopDecOk ci pc)
    {ra sp a2 a3 a0 a1 bPtr x13 x14 x15 em b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 32}
    (hload : ci.Loaded im)
    (hbLo : 4 * ci.stackBaseWord ≤ bPtr.toNat) (hbHi : bPtr.toNat + 32 ≤ 0x1000)
    (hbAl : bPtr.toNat % 4 = 0)
    (hspLo : 4 * ci.stackBaseWord ≤ sp.toNat) (hspHi : sp.toNat + 32 ≤ 0x1000)
    (hspAl : sp.toNat % 4 = 0)
    (hdisj : sp.toNat + 32 ≤ bPtr.toNat ∨ bPtr.toNat + 32 ≤ sp.toNat) :
    ∃ o0 o1 o2 o3 o4 o5 o6 o7 w0 w1 w2 w3 : BitVec 32,
      ∃ im' st',
        CoreExec ci cid (p1BfifoLoopEvs pc b0 b1 b2 b3 b4 b5 b6 b7)
          ⟨BitVec.ofNat 32 pc,
            ⟨ra, sp, a2, a3, 0#32, 0#32, 0#32, a0, a1, 2#32, sp, bPtr, x13, x14, x15⟩,
            0#32, em, false, none⟩ im st' im' ∧
        ci.Loaded im' ∧ st'.trapped = false ∧ st'.pendingWb = none ∧
        st'.pc = BitVec.ofNat 32 (pc + 412) ∧
        st'.regs.X2 = sp ∧ st'.regs.X5 = w0 ∧ st'.regs.X6 = w1 ∧ st'.regs.X7 = w2 ∧
        st'.regs.X12 = bPtr + 32#32 ∧ st'.gpioMask = w3 ∧
        readWords im' bPtr 8 = [b0, b1, b2, b3, b4, b5, b6, b7] ∧
        readWords im' sp 8 = [o0, o1, o2, o3, o4, o5, o6, o7] ∧
        (∀ idx : BitVec 10,
          (idx.toNat < sp.toNat / 4 ∨ sp.toNat / 4 + 8 ≤ idx.toNat) →
          (idx.toNat < bPtr.toNat / 4 ∨ bPtr.toNat / 4 + 8 ≤ idx.toNat) →
          im'.readWord idx = im.readWord idx) ∧
        ([o0, o1, o2, o3, o4, o5, o6, o7, w0, w1, w2, w3].map BitVec.toNat) =
          win4Pass a0.toNat a1.toNat a2.toNat a3.toNat
            ([b0, b1, b2, b3, b4, b5, b6, b7].map BitVec.toNat)
            (List.replicate 8 0) 0 0 0 0 := by
  obtain ⟨o0, o1, o2, o3, w0a, w1a, w2a, w3a, s1, he1, hld1, htr1, hpw1, hpc1, h2_1, h3_1, h4_1,
    h5_1, h6_1, h7_1, h8_1, h9_1, h10_1, h11_1, h12_1, hgm_1, hm1⟩ :=
    p1BfifoQuad_exec ci cid hdec (ra := ra) (sp := sp) (a2 := a2) (a3 := a3) (t0 := 0#32)
      (t1 := 0#32) (t2 := 0#32) (a0 := a0) (a1 := a1) (cnt := 2#32) (outP := sp) (bPtr := bPtr)
      (x13 := x13) (x14 := x14) (x15 := x15) (x26 := 0#32) (em := em)
      (b0 := b0) (b1 := b1) (b2 := b2) (b3 := b3)
      hload hbLo (by omega) hbAl hspLo (by omega) hspAl (Or.inl rfl)
  simp only [↓reduceIte, show (2#32 : BitVec 32) - 1#32 = 1#32 from rfl] at hpc1 h10_1
  rcases s1 with ⟨_, ⟨ra1, _, _, _, _, _, _, _, _, _, _, _, x13_1, x14_1, x15_1⟩, _, em1, _, _⟩
  dsimp only at htr1 hpw1 hpc1 h2_1 h3_1 h4_1 h5_1 h6_1 h7_1 h8_1 h9_1 h10_1 h11_1 h12_1 hgm_1
  rcases htr1 with rfl; rcases hpw1 with rfl; rcases hpc1 with rfl; rcases h2_1.symm with rfl
  rcases h3_1.symm with rfl; rcases h4_1.symm with rfl; rcases h5_1.symm with rfl
  rcases h6_1.symm with rfl; rcases h7_1.symm with rfl; rcases h8_1.symm with rfl
  rcases h9_1.symm with rfl; rcases h10_1 with rfl; rcases h11_1 with rfl; rcases h12_1 with rfl
  rcases hgm_1.symm with rfl
  have hb16 : (bPtr + 16#32).toNat = bPtr.toNat + 16 := addr_add_toNat (by omega)
  have hsp16 : (sp + 16#32).toNat = sp.toNat + 16 := addr_add_toNat (by omega)
  obtain ⟨o4, o5, o6, o7, w0b, w1b, w2b, w3b, s2, he2, hld2, htr2, hpw2, hpc2, h2_2, _, _,
    h5_2, h6_2, h7_2, _, _, _, _, h12_2, hgm_2, hm2⟩ :=
    p1BfifoQuad_exec ci cid hdec (ra := ra1) (sp := sp) (a2 := a2) (a3 := a3) (t0 := w0a)
      (t1 := w1a) (t2 := w2a) (a0 := a0) (a1 := a1) (cnt := 1#32) (outP := sp + 16#32)
      (bPtr := bPtr + 16#32) (x13 := x13_1) (x14 := x14_1) (x15 := x15_1) (x26 := w3a) (em := em1)
      (b0 := b4) (b1 := b5) (b2 := b6) (b3 := b7)
      hld1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inr rfl)
  simp only [show ¬((1#32 : BitVec 32) = 2#32) by decide, ↓reduceIte,
    bv32_add_assoc_const] at he2 hld2 hpc2 h12_2
  simp only [show (16#32 : BitVec 32) + 4#32 = 20#32 from rfl,
    show (16#32 : BitVec 32) + 8#32 = 24#32 from rfl,
    show (16#32 : BitVec 32) + 12#32 = 28#32 from rfl,
    show (16#32 : BitVec 32) + 16#32 = 32#32 from rfl] at he2 hld2 h12_2
  have hDisjBS : bPtr.toNat + 32 ≤ sp.toNat ∨ sp.toNat + 32 ≤ bPtr.toNat := by omega
  have hB0 : bPtr.extractLsb' 2 10 = (bPtr + 0#32).extractLsb' 2 10 := by rw [BitVec.add_zero]
  have hS0 : sp.extractLsb' 2 10 = (sp + 0#32).extractLsb' 2 10 := by rw [BitVec.add_zero]
  refine ⟨o0, o1, o2, o3, o4, o5, o6, o7, w0b, w1b, w2b, w3b, _, s2, he1.trans he2, hld2,
    htr2, hpw2, hpc2, h2_2, h5_2, h6_2, h7_2, h12_2, hgm_2, ?_, ?_, ?_, ?_⟩
  · simp only [readWords, bv32_add_assoc_const]
    simp only [show (4#32 : BitVec 32) + 4#32 = 8#32 from rfl,
      show (4#32 : BitVec 32) + 8#32 = 12#32 from rfl,
      show (4#32 : BitVec 32) + 12#32 = 16#32 from rfl,
      show (4#32 : BitVec 32) + 16#32 = 20#32 from rfl,
      show (4#32 : BitVec 32) + 20#32 = 24#32 from rfl,
      show (4#32 : BitVec 32) + 24#32 = 28#32 from rfl, hB0, hS0]
    simp (disch := decide) only [WordMem.readWord_writeWord_same,
      rw_writeWord_ne_disjBase hbHi hbAl hspHi hspAl hDisjBS,
      rw_writeWord_ne_sameBase hbHi hbAl]
  · simp only [readWords, bv32_add_assoc_const]
    simp only [show (4#32 : BitVec 32) + 4#32 = 8#32 from rfl,
      show (4#32 : BitVec 32) + 8#32 = 12#32 from rfl,
      show (4#32 : BitVec 32) + 12#32 = 16#32 from rfl,
      show (4#32 : BitVec 32) + 16#32 = 20#32 from rfl,
      show (4#32 : BitVec 32) + 20#32 = 24#32 from rfl,
      show (4#32 : BitVec 32) + 24#32 = 28#32 from rfl, hB0, hS0]
    simp (disch := decide) only [WordMem.readWord_writeWord_same,
      rw_writeWord_ne_disjBase hspHi hspAl hbHi hbAl hdisj,
      rw_writeWord_ne_sameBase hspHi hspAl]
  · intro idx hSp hB
    have hNeS : ∀ (m : Imem) (k v : BitVec 32), (k.toNat ≤ 28 ∧ k.toNat % 4 = 0) →
        (m.writeWord ((sp + k).extractLsb' 2 10) v).readWord idx = m.readWord idx := by
      intro m k v ⟨hk, hm⟩
      apply WordMem.readWord_writeWord_ne; intro heq
      have := congrArg BitVec.toNat heq
      have hadd : (sp + k).toNat = sp.toNat + k.toNat := by simp only [BitVec.toNat_add]; omega
      rw [addr_wordIdx_toNat (by omega), hadd] at this; omega
    have hNeB : ∀ (m : Imem) (k v : BitVec 32), (k.toNat ≤ 28 ∧ k.toNat % 4 = 0) →
        (m.writeWord ((bPtr + k).extractLsb' 2 10) v).readWord idx = m.readWord idx := by
      intro m k v ⟨hk, hm⟩
      apply WordMem.readWord_writeWord_ne; intro heq
      have := congrArg BitVec.toNat heq
      have hadd : (bPtr + k).toNat = bPtr.toNat + k.toNat := by simp only [BitVec.toNat_add]; omega
      rw [addr_wordIdx_toNat (by omega), hadd] at this; omega
    simp only [hB0, hS0]
    simp (disch := decide) only [hNeS, hNeB]
  · simp only [List.map, List.replicate]
    rw [win4Pass_split4]
    simp only [show (0#32 : BitVec 32).toNat = 0 from rfl] at hm1
    simp only [List.map] at hm1 hm2
    rw [← hm1]
    simp only [List.take, List.getD_cons_zero, List.getD_cons_succ, ← hm2]
    rfl

public theorem p2LoopEpi_exec (ci : CoreImg) (cid : CoreId) {im : Imem} {pc : Nat}
    (hdec : P2LoopDecOk ci pc)
    {ra sp a6 a7 a4 a5 bPtr x13 x14 x15 em : BitVec 32}
    (hload : ci.Loaded im)
    (hbHi : bPtr.toNat + 32 ≤ 0x1000) (hbAl : bPtr.toNat % 4 = 0)
    (hspLo : 4 * ci.stackBaseWord ≤ sp.toNat) (hspHi : sp.toNat + 56 ≤ 0x1000)
    (hspAl : sp.toNat % 4 = 0)
    (hdisj : sp.toNat + 48 ≤ bPtr.toNat ∨ bPtr.toNat + 32 ≤ sp.toNat + 16) :
    let bs := readWords im bPtr 8
    let hi8 := readWords im (sp + 16#32) 8
    let outPtr := im.readWord ((sp + 52#32).extractLsb' 2 10)
    let savedRa := im.readWord ((sp + 48#32).extractLsb' 2 10)
    ∃ o4 o5 o6 o7 o8 o9 o10 o11 t12 t13 t14 t15 : BitVec 32,
      ∃ im' st',
        CoreExec ci cid (p2LoopEpiEvs pc)
          ⟨BitVec.ofNat 32 pc,
            ⟨ra, sp, a6, a7, 0#32, 0#32, 0#32, a4, a5, 2#32, sp + 16#32, bPtr, x13, x14, x15⟩,
            0#32, em, false, none⟩ im st' im' ∧
        ci.Loaded im' ∧ st'.trapped = false ∧ st'.pendingWb = none ∧
        st'.pc = BitVec.ofNat 32 (pc + 440) ∧
        st'.regs.X1 = savedRa ∧ st'.regs.X2 = sp ∧ st'.regs.X3 = t12 ∧
        st'.regs.X5 = t15 ∧ st'.regs.X6 = t14 ∧ st'.regs.X10 = outPtr ∧
        st'.eventMask = t13 ∧
        imemAgreeOutside im im' (sp.toNat / 4 + 4) (sp.toNat / 4 + 12) ∧
        readWords im' (sp + 16#32) 8 = [o4, o5, o6, o7, o8, o9, o10, o11] ∧
        ([o4, o5, o6, o7, o8, o9, o10, o11, t12, t13, t14, t15].map BitVec.toNat) =
          win4Pass a4.toNat a5.toNat a6.toNat a7.toNat (bs.map BitVec.toNat)
            (hi8.map BitVec.toNat) 0 0 0 0 := by
  have hdEpi := hdec.2.2.2.2.2.2.2.2.2.2
  have hsp16 : (sp + 16#32).toNat = sp.toNat + 16 := addr_add_toNat (by omega)
  have hsp32 : (sp + 32#32).toNat = sp.toNat + 32 := addr_add_toNat (by omega)
  have hb16 : (bPtr + 16#32).toNat = bPtr.toNat + 16 := addr_add_toNat (by omega)
  obtain ⟨o4, o5, o6, o7, w0a, w1a, w2a, w3a, s1, he1, hld1, htr1, hpw1, hpc1, h2_1, h3_1, h4_1,
    h5_1, h6_1, h7_1, h8_1, h9_1, h10_1, h11_1, h12_1, hgm_1, hm1⟩ :=
    p2Quad_exec ci cid hdec (ra := ra) (sp := sp) (a2 := a6) (a3 := a7) (t0 := 0#32) (t1 := 0#32)
      (t2 := 0#32) (a0 := a4) (a1 := a5) (cnt := 2#32) (outP := sp + 16#32) (bPtr := bPtr)
      (x13 := x13) (x14 := x14) (x15 := x15) (x26 := 0#32) (em := em)
      hload (by omega) hbAl (by omega) (by omega) (by omega) (by omega) (Or.inl rfl)
  simp only [↓reduceIte, show (2#32 : BitVec 32) - 1#32 = 1#32 from rfl, bv32_add_assoc_const,
    show (16#32 : BitVec 32) + 4#32 = 20#32 from rfl,
    show (16#32 : BitVec 32) + 8#32 = 24#32 from rfl,
    show (16#32 : BitVec 32) + 12#32 = 28#32 from rfl,
    show (16#32 : BitVec 32) + 16#32 = 32#32 from rfl] at he1 hld1 hpc1 h10_1 h11_1 hm1
  rcases s1 with ⟨_, ⟨ra1, _, _, _, _, _, _, _, _, _, _, _, x13_1, x14_1, x15_1⟩, _, em1, _, _⟩
  dsimp only at htr1 hpw1 hpc1 h2_1 h3_1 h4_1 h5_1 h6_1 h7_1 h8_1 h9_1 h10_1 h11_1 h12_1 hgm_1
  rcases htr1 with rfl; rcases hpw1 with rfl; rcases hpc1 with rfl; rcases h2_1.symm with rfl
  rcases h3_1.symm with rfl; rcases h4_1.symm with rfl; rcases h5_1.symm with rfl
  rcases h6_1.symm with rfl; rcases h7_1.symm with rfl; rcases h8_1.symm with rfl
  rcases h9_1.symm with rfl; rcases h10_1 with rfl; rcases h11_1 with rfl; rcases h12_1 with rfl
  rcases hgm_1.symm with rfl
  obtain ⟨o8, o9, o10, o11, t12, t13, t14, t15, s2, he2, hld2, htr2, hpw2, hpc2, h2_2, _, _,
    h5_2, h6_2, h7_2, _, _, _, _, _, hgm_2, hm2⟩ :=
    p2Quad_exec ci cid hdec (ra := ra1) (sp := sp) (a2 := a6) (a3 := a7) (t0 := w0a) (t1 := w1a)
      (t2 := w2a) (a0 := a4) (a1 := a5) (cnt := 1#32) (outP := sp + 32#32) (bPtr := bPtr + 16#32)
      (x13 := x13_1) (x14 := x14_1) (x15 := x15_1) (x26 := w3a) (em := em1)
      hld1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inr rfl)
  simp only [show ¬((1#32 : BitVec 32) = 2#32) by decide, ↓reduceIte, bv32_add_assoc_const,
    show (16#32 : BitVec 32) + 4#32 = 20#32 from rfl,
    show (16#32 : BitVec 32) + 8#32 = 24#32 from rfl,
    show (16#32 : BitVec 32) + 12#32 = 28#32 from rfl,
    show (32#32 : BitVec 32) + 4#32 = 36#32 from rfl,
    show (32#32 : BitVec 32) + 8#32 = 40#32 from rfl,
    show (32#32 : BitVec 32) + 12#32 = 44#32 from rfl] at he2 hld2 hpc2 hm2
  -- Epilogue: 6 instructions at pc + 428
  rcases s2 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _⟩
  dsimp only at htr2 hpw2 hpc2 h2_2 h5_2 h6_2 h7_2 hgm_2
  rcases htr2 with rfl; rcases hpw2 with rfl; rcases hpc2 with rfl; rcases h2_2.symm with rfl
  rcases h5_2.symm with rfl; rcases h6_2.symm with rfl; rcases h7_2.symm with rfl
  rcases hgm_2.symm with rfl
  have hsE : (ci.decodeSLBlock (pc + 428) 6).isSome = true := by rw [hdEpi]; rfl
  have hgE : (ci.decodeSLBlock (pc + 428) 6).get hsE = p2EpiOps (pc + 428) := by simp [hdEpi]
  have hpE : ∀ cE imE, cE.regs.X2 = sp →
      SLBlockPre3 ci cid ((ci.decodeSLBlock (pc + 428) 6).get hsE) cE imE [] := by
    intro cE imE hx2E; rw [hgE]
    dsimp only [p2EpiOps, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg, evalBinOp,
      evalImmOp3, BioRegs.get, BioRegs.set]
    rw [hx2E, show (52 : Int64).toBitVec.setWidth 32 = 52#32 from rfl,
        show (48 : Int64).toBitVec.setWidth 32 = 48#32 from rfl]
    exact ⟨trivial, trivial, trivial, trivial,
      ⟨by rw [addr_add_toNat (by omega)]; omega, by rw [addr_add_toNat (by omega)]; omega⟩,
      ⟨by rw [addr_add_toNat (by omega)]; omega, by rw [addr_add_toNat (by omega)]; omega⟩, trivial⟩
  have hRunE : ∀ {evs0 cA imA cE imE}, CoreExec ci cid evs0 cA imA cE imE →
      ci.Loaded imE → cE.trapped = false → cE.pendingWb = none →
      cE.pc = BitVec.ofNat 32 (pc + 428) → cE.regs.X2 = sp → _ :=
    fun {_ _ _ cE imE} _ hldE hntE hnpE hpcE hx2E =>
      coreExec_of_sl ci cid (pc + 428) 6 hldE hntE hnpE hpcE hsE (hpE cE imE hx2E)
  obtain ⟨heE, hldE, _, _⟩ := hRunE he2 hld2 rfl rfl rfl rfl
  rw [hgE] at heE hldE
  dsimp only [p2EpiOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heE hldE
  rw [show (52 : Int64).toBitVec.setWidth 32 = 52#32 from rfl,
      show (48 : Int64).toBitVec.setWidth 32 = 48#32 from rfl,
      show BitVec.ofNat 32 (pc + 428) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 =
        BitVec.ofNat 32 (pc + 440) by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]] at heE
  simp only [BitVec.zero_add] at heE
  have hSpRng : ∀ k, 16 ≤ k → k ≤ 44 → k % 4 = 0 →
      sp.toNat / 4 + 4 ≤ ((sp + BitVec.ofNat 32 k).extractLsb' 2 10).toNat ∧
      ((sp + BitVec.ofNat 32 k).extractLsb' 2 10).toNat < sp.toNat / 4 + 12 := by
    intro k h1 h2 hm
    rw [addr_wordIdx_toNat (by rw [addr_add_toNat (by omega)]; omega), addr_add_toNat (by omega)]
    omega
  have hSave : ∀ k : BitVec 32, (k = 48#32 ∨ k = 52#32) →
      ((((((((im.writeWord ((sp + 16#32).extractLsb' 2 10) o4).writeWord
        ((sp + 20#32).extractLsb' 2 10) o5).writeWord
        ((sp + 24#32).extractLsb' 2 10) o6).writeWord
        ((sp + 28#32).extractLsb' 2 10) o7).writeWord
        ((sp + 32#32).extractLsb' 2 10) o8).writeWord
        ((sp + 36#32).extractLsb' 2 10) o9).writeWord
        ((sp + 40#32).extractLsb' 2 10) o10).writeWord
        ((sp + 44#32).extractLsb' 2 10) o11).readWord ((sp + k).extractLsb' 2 10) =
      im.readWord ((sp + k).extractLsb' 2 10) := by
    intro k hk
    rcases hk with rfl | rfl <;>
      simp (disch := decide) only [rw_writeWord_ne_sameBase hspHi hspAl]
  have h52 := hSave 52#32 (Or.inr rfl)
  have h48 := hSave 48#32 (Or.inl rfl)
  rw [h52, h48] at heE
  have heAll := (he1.trans he2).trans heE
  have hCast : ∀ {es c1 c2 im1 im2}, CoreExec ci cid es c1 im1 c2 im2 → es = p2LoopEpiEvs pc →
      CoreExec ci cid (p2LoopEpiEvs pc) c1 im1 c2 im2 := fun h heq => heq ▸ h
  have heFinal := hCast heAll (by
    simp only [p2LoopEpiEvs, List.map, Nat.add_zero, Nat.add_assoc, List.append_assoc])
  refine ⟨o4, o5, o6, o7, o8, o9, o10, o11, t12, t13, t14, t15, _, _, heFinal,
    hld2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · exact
      (imemAgreeOutside_writeWord (hSpRng 16 (by omega) (by omega) rfl).1 (hSpRng 16 (by omega) (by
        omega) rfl).2 o4).trans <|
      (imemAgreeOutside_writeWord (hSpRng 20 (by omega) (by omega) rfl).1 (hSpRng 20 (by omega) (by
        omega) rfl).2 o5).trans <|
      (imemAgreeOutside_writeWord (hSpRng 24 (by omega) (by omega) rfl).1 (hSpRng 24 (by omega) (by
        omega) rfl).2 o6).trans <|
      (imemAgreeOutside_writeWord (hSpRng 28 (by omega) (by omega) rfl).1 (hSpRng 28 (by omega) (by
        omega) rfl).2 o7).trans <|
      (imemAgreeOutside_writeWord (hSpRng 32 (by omega) (by omega) rfl).1 (hSpRng 32 (by omega) (by
        omega) rfl).2 o8).trans <|
      (imemAgreeOutside_writeWord (hSpRng 36 (by omega) (by omega) rfl).1 (hSpRng 36 (by omega) (by
        omega) rfl).2 o9).trans <|
      (imemAgreeOutside_writeWord (hSpRng 40 (by omega) (by omega) rfl).1 (hSpRng 40 (by omega) (by
        omega) rfl).2 o10).trans <|
      imemAgreeOutside_writeWord (hSpRng 44 (by omega) (by omega) rfl).1 (hSpRng 44 (by omega) (by
        omega) rfl).2 o11
  · simp only [readWords, bv32_add_assoc_const,
      show (16#32 : BitVec 32) + 4#32 = 20#32 from rfl,
      show (20#32 : BitVec 32) + 4#32 = 24#32 from rfl,
      show (24#32 : BitVec 32) + 4#32 = 28#32 from rfl,
      show (28#32 : BitVec 32) + 4#32 = 32#32 from rfl,
      show (32#32 : BitVec 32) + 4#32 = 36#32 from rfl,
      show (36#32 : BitVec 32) + 4#32 = 40#32 from rfl,
      show (40#32 : BitVec 32) + 4#32 = 44#32 from rfl]
    simp (disch := decide) only [WordMem.readWord_writeWord_same,
      rw_writeWord_ne_sameBase hspHi hspAl]
  · have hSpOff16 : ∀ (m : Imem) (kb ks v : BitVec 32),
        (kb.toNat + 4 ≤ 32 ∧ kb.toNat % 4 = 0 ∧ 16 ≤ ks.toNat ∧ ks.toNat ≤ 44 ∧ ks.toNat % 4 = 0) →
        (m.writeWord ((sp + ks).extractLsb' 2 10) v).readWord ((bPtr + kb).extractLsb' 2 10) =
          m.readWord ((bPtr + kb).extractLsb' 2 10) := by
      intro m kb ks v ⟨h1, m1, h2a, h2b, m2⟩
      apply WordMem.readWord_writeWord_ne; apply addr_idx_ne
      · simp only [BitVec.toNat_add]; omega
      · simp only [BitVec.toNat_add]; omega
      · have hA : (sp + ks).toNat = sp.toNat + ks.toNat := by simp only [BitVec.toNat_add]; omega
        have hB : (bPtr + kb).toNat = bPtr.toNat + kb.toNat := by
          simp only [BitVec.toNat_add]; omega
        omega
    simp (disch := decide) only [hSpOff16, rw_writeWord_ne_sameBase hspHi hspAl] at hm2
    have hbsEq : readWords im bPtr 8 =
        [im.readWord (bPtr.extractLsb' 2 10), im.readWord ((bPtr + 4#32).extractLsb' 2 10),
         im.readWord ((bPtr + 8#32).extractLsb' 2 10), im.readWord ((bPtr +
           12#32).extractLsb' 2 10),
         im.readWord ((bPtr + 16#32).extractLsb' 2 10), im.readWord ((bPtr +
           20#32).extractLsb' 2 10),
         im.readWord ((bPtr + 24#32).extractLsb' 2 10), im.readWord ((bPtr +
           28#32).extractLsb' 2 10)] := by
      simp only [readWords, bv32_add_assoc_const]; rfl
    have hhiEq : readWords im (sp + 16#32) 8 =
        [im.readWord ((sp + 16#32).extractLsb' 2 10), im.readWord ((sp + 20#32).extractLsb' 2 10),
         im.readWord ((sp + 24#32).extractLsb' 2 10), im.readWord ((sp + 28#32).extractLsb' 2 10),
         im.readWord ((sp + 32#32).extractLsb' 2 10), im.readWord ((sp + 36#32).extractLsb' 2 10),
         im.readWord ((sp + 40#32).extractLsb' 2 10), im.readWord ((sp +
           44#32).extractLsb' 2 10)] := by
      simp only [readWords, bv32_add_assoc_const,
        show (16#32 : BitVec 32) + 4#32 = 20#32 from rfl,
        show (20#32 : BitVec 32) + 4#32 = 24#32 from rfl,
        show (24#32 : BitVec 32) + 4#32 = 28#32 from rfl,
        show (28#32 : BitVec 32) + 4#32 = 32#32 from rfl,
        show (32#32 : BitVec 32) + 4#32 = 36#32 from rfl,
        show (36#32 : BitVec 32) + 4#32 = 40#32 from rfl,
        show (40#32 : BitVec 32) + 4#32 = 44#32 from rfl]
    rw [hbsEq, hhiEq]
    simp only [List.map]
    rw [win4Pass_split4]
    simp only [show (0#32 : BitVec 32).toNat = 0 from rfl] at hm1
    simp only [List.map] at hm1 hm2
    rw [← hm1]
    simp only [List.take, List.getD_cons_zero, List.getD_cons_succ, ← hm2]
    rfl

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio
