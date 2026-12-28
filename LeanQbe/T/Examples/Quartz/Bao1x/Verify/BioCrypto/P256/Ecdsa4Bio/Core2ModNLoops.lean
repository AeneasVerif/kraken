/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core2ModNMul
import Kraken.RISCV.Regs
import LeanQbe.T.OpsLemmas

/-!
# Core 2 `fe_mul_mod_n` Loop Proofs (`Ecdsa4Bio.Core2ModNLoops`)

CIOS limb-arithmetic bridge (`cios_word_step_eq`) and loop CT specs (`mn2ZeroLoop_ct`,
`mn2CopyLoop_ct`, `mn2OuterLoop_ct`) for `fe_mul_mod_n` (`0x06fc`) in `c2ModNImg`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

local macro "rget_simp" : tactic =>
  `(tactic| simp only [RegFile.get_set_same, RegFile.get_set_of_ne, RegFile.get_x0,
    ne_eq, reduceCtorEq, not_false_eq_true, BitVec.zero_add])

private theorem sl_lw_at {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {base : BitVec 32} {off n : Nat} {tr : LeakTrace 32} {rd rs : Reg} {imm : Int64}
    {rest : List (Nat × Instr)} {Q : MachineStateCT 32 → Prop}
    {addr v : BitVec 32} {R : Mem 32 → Prop}
    (haddr : rf.get rs + imm.toBitVec.setWidth 32 = addr)
    (hmem : dm =⋆ Eq ((UInt32.ofBitVec v).At addr) ⋆ R) (hal : isAligned .W32 addr = true)
    (hcont : ∀ rf', rf' = rf.set rd v →
      execStraightLineCT Config.rv32imc CtProfile.bao1x
        ⟨⟨⟨rf', dm, csrs⟩, pcAt base (off + n)⟩,
          tr ++ [.fetch (base + BitVec.ofNat 32 off) n, .load addr .W32]⟩ rest Q) :
    execStraightLineCT Config.rv32imc CtProfile.bao1x
      ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩ ((n, ⟨.LW rd ⟨rs, imm⟩⟩) :: rest) Q := by
  refine sl_lw (v := v) (haddr ▸ hmem) (haddr ▸ hal) fun r hr => ?_
  rw [haddr]
  exact hcont r hr

private theorem sl_sw_at {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {base : BitVec 32} {off n : Nat} {tr : LeakTrace 32} {rs1 rs2 : Reg} {imm : Int64}
    {rest : List (Nat × Instr)} {Q : MachineStateCT 32 → Prop}
    {addr old v : BitVec 32} {R : Mem 32 → Prop}
    (haddr : rf.get rs1 + imm.toBitVec.setWidth 32 = addr) (hv : rf.get rs2 = v)
    (hmem : dm =⋆ Eq ((UInt32.ofBitVec old).At addr) ⋆ R) (hal : isAligned .W32 addr = true)
    (hcont : ∀ dm', (dm' =⋆ Eq ((UInt32.ofBitVec v).At addr) ⋆ R) →
      execStraightLineCT Config.rv32imc CtProfile.bao1x
        ⟨⟨⟨rf, dm', csrs⟩, pcAt base (off + n)⟩,
          tr ++ [.fetch (base + BitVec.ofNat 32 off) n, .store addr .W32]⟩ rest Q) :
    execStraightLineCT Config.rv32imc CtProfile.bao1x
      ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩ ((n, ⟨.SW rs2 ⟨rs1, imm⟩⟩) :: rest) Q := by
  refine sl_sw (old := UInt32.ofBitVec old) (R := R) (haddr ▸ hmem) (haddr ▸ hal) fun d hd => ?_
  rw [haddr, hv] at hd
  rw [haddr]
  exact hcont d hd

/-! ## 1. Pure Arithmetic & Empty-At Helpers -/

theorem wordsAt_singleton (a w : BitVec 32) :
    WordsAt a [w] = Eq ((UInt32.ofBitVec w).At a) := by
  simp only [WordsAt]
  have happ := Mem.At_append_sep (UInt32.ofBitVec w).toBytes ([] : List UInt8) a (by
    rw [UInt32.toBytes_length]; decide)
  rw [List.append_nil, UInt32.toBytes_length] at happ
  exact happ.symm

theorem wordsAt_append_singleton (a : BitVec 32) (xs : List (BitVec 32)) (w : BitVec 32)
    (hfit : 4 * (xs.length + 1) ≤ 2 ^ 32) :
    WordsAt a (xs ++ [w]) =
      WordsAt a xs ⋆ Eq ((UInt32.ofBitVec w).At (a + BitVec.ofNat 32 (4 * xs.length))) := by
  rw [wordsAt_append a xs [w] hfit, wordsAt_singleton]

private theorem bv32_add_neg1_succ' (k : Nat) :
    BitVec.ofNat 32 (k + 1) + (-1 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 k := by
  rw [BitVec.ofNat_add, show (-1 : Int64).toBitVec.setWidth 32 = -1#32 from rfl,
    BitVec.add_assoc, show (1#32 : BitVec 32) + -1#32 = 0#32 from rfl, BitVec.add_zero]

private theorem bv32_ofNat_ne_zero' {k : Nat} (hk1 : 1 ≤ k) (hk2 : k < 2 ^ 32) :
    BitVec.ofNat 32 k ≠ 0#32 := fun h => by
  have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk2] at this
  omega

private theorem evalWords32_append_singleton (xs : List (BitVec 32)) (w : BitVec 32) :
    evalWords32 (xs ++ [w]) = evalWords32 xs + 2 ^ (32 * xs.length) * w.toNat := by
  induction xs with
  | nil => simp [evalWords32, LimbGrind.evalRadix]
  | cons hd tl ih =>
    simp only [List.cons_append, evalWords32_cons, List.length_cons, ih]
    rw [show 2 ^ (32 * (tl.length + 1)) = 2 ^ 32 * 2 ^ (32 * tl.length) by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm], Nat.mul_assoc]; omega

theorem evalWords32_zero8 : evalWords32 (List.replicate 8 0#32) = 0 := by decide

private theorem evalWords32_cons_mod (w : BitVec 32) (ws : List (BitVec 32)) :
    evalWords32 (w :: ws) % 2 ^ 32 = w.toNat := by
  rw [evalWords32_cons, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt w.isLt]

private theorem evalWords32_cons_div (w : BitVec 32) (ws : List (BitVec 32)) :
    evalWords32 (w :: ws) / 2 ^ 32 = evalWords32 ws := by
  rw [evalWords32_cons, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt w.isLt, Nat.zero_add]

private theorem cios_word_step_eq
    {ts bs : List (BitVec 32)} {t8 ai : BitVec 32}
    (htL : ts.length = 8) (hbL : bs.length = 8)
    (hTlt : evalWords32 ts + 2 ^ 256 * t8.toNat < 2 * n256) (hBlt : evalWords32 bs < n256) :
    let (ts1, c1) := macWords ai ts bs 0#32
    let gp1 := t8 + c1; let t2 : BitVec 32 := if gp1.ult c1 then 1#32 else 0#32
    let t1_0 := ts1.headD 0#32; let m := t1_0 * 0xee00bc4f#32
    let n0 := (0xfc632551#32 : BitVec 32); let lo0 := m * n0; let hi0 := rvMulhu m n0
    let gp0 := t1_0 + lo0; let tp0 : BitVec 32 := if gp0.ult lo0 then 1#32 else 0#32
    let c0 := hi0 + tp0
    let (ts2, c2) := macWords m ts1.tail constNWords.tail c0
    let w7 := gp1 + c2; let a3 : BitVec 32 := if w7.ult c2 then 1#32 else 0#32
    let t8' := t2 + a3
    (ts2 ++ [w7]).length = 8 ∧
    evalWords32 (ts2 ++ [w7]) + 2 ^ 256 * t8'.toNat =
      ciosStep32N (evalWords32 ts + 2 ^ 256 * t8.toNat) ai.toNat (evalWords32 bs) ∧
    evalWords32 (ts2 ++ [w7]) + 2 ^ 256 * t8'.toNat < 2 * n256 := by
  dsimp only
  have ⟨h1L, h1E⟩ := macWords_spec ai 8 ts bs 0#32 htL hbL
  simp only [show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.add_zero] at h1E
  let ts1 := (macWords ai ts bs 0#32).1
  let c1 := (macWords ai ts bs 0#32).2
  cases hts1 : ts1 with
  | nil => have : ts1.length = 8 := h1L; rw [hts1] at this; cases this
  | cons u0 ur =>
    have hurL : ur.length = 7 := by
      have : ts1.length = 8 := h1L
      rw [hts1] at this
      simpa using this
    have h1E' : u0.toNat + 2 ^ 32 * evalWords32 ur + 2 ^ 256 * c1.toNat =
        evalWords32 ts + ai.toNat * evalWords32 bs := by
      have : evalWords32 ts1 + 2 ^ 256 * c1.toNat = evalWords32 ts + ai.toNat * evalWords32 bs :=
        h1E
      rw [hts1, evalWords32_cons] at this
      simpa using this
    have ⟨hgp1, ht2_le⟩ := u32_add_carry_spec c1 t8
    rw [BitVec.add_comm] at hgp1 ht2_le
    let gp1 := t8 + c1
    let t2 : BitVec 32 := if gp1.ult c1 then 1#32 else 0#32
    change gp1.toNat + 2 ^ 32 * t2.toNat = c1.toNat + t8.toNat at hgp1
    change t2.toNat ≤ 1 at ht2_le
    have hS : u0.toNat + 2 ^ 32 * evalWords32 ur +
        2 ^ 256 * (gp1.toNat + 2 ^ 32 * t2.toNat) =
        evalWords32 ts + 2 ^ 256 * t8.toNat + ai.toNat * evalWords32 bs := by
      have : 2 ^ 256 * (gp1.toNat + 2 ^ 32 * t2.toNat) =
          2 ^ 256 * t8.toNat + 2 ^ 256 * c1.toNat := by
        rw [show gp1.toNat + 2 ^ 32 * t2.toNat = t8.toNat + c1.toNat by omega, Nat.mul_add]
      omega
    let m := u0 * 0xee00bc4f#32
    have hm_eq : m.toNat = ((evalWords32 ts + 2 ^ 256 * t8.toNat +
        ai.toNat * evalWords32 bs) % 2 ^ 32 * n256MontN0_32) % 2 ^ 32 := by
      have hu0_mod : (evalWords32 ts + 2 ^ 256 * t8.toNat +
          ai.toNat * evalWords32 bs) % 2 ^ 32 = u0.toNat := by
        rw [← hS, Nat.add_assoc, show 2 ^ 32 * evalWords32 ur +
          2 ^ 256 * (gp1.toNat + 2 ^ 32 * t2.toNat) =
          2 ^ 32 * (evalWords32 ur + 2 ^ 224 * (gp1.toNat + 2 ^ 32 * t2.toNat)) by
            rw [Nat.mul_add (2 ^ 32), ← Nat.mul_assoc, ← Nat.pow_add],
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt u0.isLt]
      rw [hu0_mod]
      change (u0 * 0xee00bc4f#32).toNat = _
      rw [BitVec.toNat_mul]
      rfl
    let n0 : BitVec 32 := 0xfc632551#32
    let gp0 := u0 + m * n0
    let tp0 : BitVec 32 := if gp0.ult (m * n0) then 1#32 else 0#32
    have hstep0_raw : gp0.toNat + 2 ^ 32 * (rvMulhu m n0 + tp0).toNat =
        u0.toNat + m.toNat * n0.toNat := by
      have h0 : ∀ a b c : BitVec 32,
          (c + a * b).toNat +
            2 ^ 32 * (rvMulhu a b + if (c + a * b).ult (a * b) then 1#32 else 0#32).toNat =
            c.toNat + a.toNat * b.toNat := fun a b c => by
        have hm0 := macLimb_spec a b c 0#32
        dsimp only [macLimb] at hm0
        rw [BitVec.add_zero, show (c + a * b).ult 0#32 = false by simp [BitVec.ult]] at hm0
        simpa only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero,
          show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.add_zero] using hm0
      exact h0 m n0 u0
    have hstep0 : u0.toNat + m.toNat * n0.toNat = 2 ^ 32 * (rvMulhu m n0 + tp0).toNat := by
      have h1 : (u0.toNat + m.toNat * n0.toNat) % 2 ^ 32 = 0 := by
        have hinv : (n256MontN0_32 * n0.toNat + 1) % 2 ^ 32 = 0 := by decide
        have hm_nat : m.toNat = (u0.toNat * n256MontN0_32) % 2 ^ 32 := by
          change (u0 * 0xee00bc4f#32).toNat = _
          rw [BitVec.toNat_mul]
          rfl
        rw [hm_nat, Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc,
          ← Nat.add_mod, show u0.toNat + u0.toNat * (n256MontN0_32 * n0.toNat) =
            u0.toNat *
              (n256MontN0_32 * n0.toNat + 1) by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm],
          Nat.mul_mod, hinv, Nat.mul_zero, Nat.zero_mod]
      have hgp0 : gp0.toNat = 0 := by
        rw [show gp0.toNat = (u0.toNat + m.toNat * n0.toNat) % 2 ^ 32 by
          rw [← hstep0_raw, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt gp0.isLt], h1]
      omega
    have ⟨h2L, h2E⟩ := macWords_spec m 7 ur constNWords.tail (rvMulhu m n0 + tp0) hurL rfl
    let ts2 := (macWords m ur constNWords.tail (rvMulhu m n0 + tp0)).1
    let c2 := (macWords m ur constNWords.tail (rvMulhu m n0 + tp0)).2
    have hNsplit : n256 = n0.toNat + 2 ^ 32 * evalWords32 constNWords.tail := by decide
    have ⟨hw7, ha3_le⟩ := u32_add_carry_spec c2 gp1
    rw [BitVec.add_comm] at hw7 ha3_le
    let w7 := gp1 + c2
    let a3 : BitVec 32 := if w7.ult c2 then 1#32 else 0#32
    change w7.toNat + 2 ^ 32 * a3.toNat = c2.toNat + gp1.toNat at hw7
    change a3.toNat ≤ 1 at ha3_le
    have ht8_add : (t2 + a3).toNat = t2.toNat + a3.toNat := by
      rw [BitVec.toNat_add]
      omega
    have htot : 2 ^ 32 * (evalWords32 (ts2 ++ [w7]) + 2 ^ 256 * (t2 + a3).toNat) =
        evalWords32 ts + 2 ^ 256 * t8.toNat + ai.toNat * evalWords32 bs + m.toNat * n256 := by
      rw [evalWords32_append_singleton, h2L, ht8_add, hNsplit, ← hS]
      have h2E' : evalWords32 ts2 + 2 ^ 224 * c2.toNat =
          evalWords32 ur + m.toNat * evalWords32 constNWords.tail +
            (rvMulhu m n0 + tp0).toNat := h2E
      have h3 : 2 ^ 32 * (evalWords32 ts2 + 2 ^ 224 * c2.toNat) =
          u0.toNat + 2 ^ 32 * evalWords32 ur +
            m.toNat * (n0.toNat + 2 ^ 32 * evalWords32 constNWords.tail) := by
        rw [h2E', Nat.mul_add, Nat.mul_add, Nat.mul_left_comm (2 ^ 32) m.toNat, ← hstep0,
          Nat.mul_add]
        omega
      have h4 : 2 ^ 32 * (2 ^ 224 * w7.toNat + 2 ^ 256 * (t2.toNat + a3.toNat)) =
          2 ^ 256 * (gp1.toNat + 2 ^ 32 * t2.toNat) + 2 ^ 32 * (2 ^ 224 * c2.toNat) := by
        have hpow : 2 ^ 32 * 2 ^ 224 = 2 ^ 256 := (Nat.pow_add 2 32 224).symm
        rw [Nat.mul_add, ← Nat.mul_assoc, hpow, Nat.mul_add (2 ^ 256) t2.toNat,
          Nat.mul_add (2 ^ 32), Nat.mul_left_comm (2 ^ 32) (2 ^ 256) t2.toNat,
          Nat.mul_left_comm (2 ^ 32) (2 ^ 256) a3.toNat, Nat.mul_add (2 ^ 256) gp1.toNat,
          ← Nat.mul_assoc (2 ^ 32) (2 ^ 224), hpow]
        have : 2 ^ 256 * w7.toNat + 2 ^ 256 * (2 ^ 32 * a3.toNat) =
            2 ^ 256 * gp1.toNat + 2 ^ 256 * c2.toNat := by
          rw [← Nat.mul_add, ← Nat.mul_add, hw7, Nat.add_comm]
        omega
      rw [Nat.mul_add, Nat.mul_add]
      omega
    have hcios : evalWords32 (ts2 ++ [w7]) + 2 ^ 256 * (t2 + a3).toNat =
        ciosStep32N (evalWords32 ts + 2 ^ 256 * t8.toNat) ai.toNat (evalWords32 bs) := by
      unfold ciosStep32N
      dsimp only
      rw [← hm_eq, ← htot, Nat.mul_div_right _ (by decide)]
    have ⟨hspecLt, _⟩ := ciosStep32N_spec hTlt ai.isLt hBlt
    have hts1_eq : (macWords ai ts bs 0#32).1 = u0 :: ur := hts1
    simp only [hts1_eq, List.headD_cons, List.tail_cons]
    exact ⟨by rw [List.length_append, List.length_singleton]; exact congrArg (· + 1) h2L,
      hcios, hcios ▸ hspecLt⟩

/-! ## 2. Constant PC Trace Definitions for `fe_mul_mod_n` (`0x06fc`) -/

noncomputable def mn2ZeroPcs : Nat → List (BitVec 32)
  | 0 => []
  | k + 1 => [0x0708#32, 0x070c#32, 0x070e#32, 0x0710#32] ++ mn2ZeroPcs k

noncomputable def mn2OuterIterPcs : List (BitVec 32) :=
  [ 0x0714#32, 0x0716#32, 0x0718#32, 0x071a#32, 0x071c#32, 0x071e#32, 0x0720#32 ] ++
  mn2MacPcs 8 ++
  [ 0x0722#32, 0x0724#32, 0x0726#32, 0x072a#32, 0x072c#32, 0x072e#32, 0x0732#32
  , 0x0736#32, 0x073a#32, 0x073c#32, 0x0740#32, 0x0742#32, 0x0746#32, 0x074a#32
  , 0x074c#32, 0x074e#32, 0x0752#32, 0x0754#32, 0x0756#32, 0x0758#32, 0x075a#32
  , 0x075c#32 ] ++
  mn2MacPcs 7 ++
  [ 0x075e#32, 0x0760#32, 0x0762#32, 0x0766#32, 0x0768#32, 0x076a#32, 0x076c#32
  , 0x076e#32, 0x0770#32 ]

noncomputable def mn2OuterLoopPcs : Nat → List (BitVec 32)
  | 0 => []
  | k + 1 => mn2OuterIterPcs ++ mn2OuterLoopPcs k

noncomputable def mn2CopyPcs : Nat → List (BitVec 32)
  | 0 => []
  | k + 1 =>
    [0x077a#32, 0x077c#32, 0x077e#32, 0x0780#32, 0x0782#32, 0x0784#32] ++ mn2CopyPcs k

noncomputable def feMulModNPcs : List (BitVec 32) :=
  [0x06fc#32, 0x06fe#32, 0x0700#32, 0x0702#32, 0x0704#32, 0x0706#32] ++
  mn2ZeroPcs 9 ++ [0x0712#32] ++ mn2OuterLoopPcs 8 ++
  [0x0774#32, 0x0776#32, 0x0778#32] ++ mn2CopyPcs 8 ++
  [0x0786#32, 0x0788#32, 0x078a#32, 0x078c#32, 0x078e#32] ++ csubNPcs

/-! ## 3. Zero, Copy, and CIOS Outer Loop CT Specs -/

theorem mn2ZeroLoop_ct
    (hZeroChk : checkStraightLineBlock Config.rv32imc c2ModNImg 0x05e4#32
      (pcAt 0x05e4#32 0x124) mn2ZeroBody = true)
    (hBneFd : fetchDecode Config.rv32imc c2ModNImg 0x05e4#32 (pcAt 0x05e4#32 0x12c) =
      some (2, ⟨.BNE .a5 .x0 (.int64 (-8))⟩))
    (n : Nat) (hn1 : 1 ≤ n) (hn9 : n ≤ 9) :
    ∀ (p : BitVec 32) (oldWs : List (BitVec 32)) (R : Mem 32 → Prop),
      isAligned .W32 p = true → oldWs.length = n →
      ∀ (rf : RegFile 32) (dm : Mem 32) (cs : CsrFile 32) (tr : LeakTrace 32),
        rf.get .a0 = p → rf.get .a5 = BitVec.ofNat 32 n →
        (dm =⋆ WordsAt p oldWs ⋆ R) →
        Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c2ModNImg 0x05e4#32)
          (fun st =>
            st.ms.pc = pcAt 0x05e4#32 0x12e ∧
            (st.ms.data.dmem =⋆ WordsAt p (List.replicate n 0#32) ⋆ R) ∧
            st.ms.data.regs.get .sp = rf.get .sp ∧
            st.ms.data.regs.get .a1 = rf.get .a1 ∧
            st.ms.data.regs.get .ra = rf.get .ra ∧
            fetchPcsOfLeak st.leak = fetchPcsOfLeak tr ++ mn2ZeroPcs n)
          ⟨⟨⟨rf, dm, cs⟩, pcAt 0x05e4#32 0x124⟩, tr⟩ := by
  induction n with
  | zero => omega
  | succ k ih =>
    intro p oldWs R hpAl hoL rf dm cs tr ha0 ha5 hmem
    cases oldWs with | nil => simp at hoL | cons w rest =>
    have hrL : rest.length = k := by
      simp at hoL
      omega
    refine eventually_trans _ _ _ _ (straightLineBlock_sound (cfg := Config.rv32imc) hZeroChk
      (Q := fun st =>
        st.ms.pc = pcAt 0x05e4#32 0x12c ∧
        (st.ms.data.dmem =⋆ Eq ((UInt32.ofBitVec 0#32).At p) ⋆ WordsAt (p + 4#32) rest ⋆ R) ∧
        st.ms.data.regs.get .a0 = p + 4#32 ∧ st.ms.data.regs.get .a5 = BitVec.ofNat 32 k ∧
        st.ms.data.regs.get .sp = rf.get .sp ∧ st.ms.data.regs.get .a1 = rf.get .a1 ∧
        st.ms.data.regs.get .ra = rf.get .ra ∧
        fetchPcsOfLeak st.leak = fetchPcsOfLeak tr ++ [0x0708#32, 0x070c#32, 0x070e#32]) ?_) ?_
    · unfold mn2ZeroBody
      simp only [WordsAt] at hmem
      refine sl_sw_at (old := w) (v := 0#32) (R := WordsAt (p + 4#32) rest ⋆ R)
        (by rw [ha0]; exact BitVec.add_zero _) (RegFile.get_x0 rf)
        ((congrFun (by ac_rfl) dm).mp hmem) hpAl fun d1 hd1 => ?_
      refine sl_addi (v := p + 4#32) (by rw [ha0]; rfl) fun r1 hr1 => ?_
      refine sl_addi (v := BitVec.ofNat 32 k)
        (by rw [hr1]; rget_simp; rw [ha5]; exact bv32_add_neg1_succ' k) fun r2 hr2 => ?_
      exact execStraightLineCT_nil ⟨rfl, (congrFun (by ac_rfl) d1).mp hd1,
        (by rw [hr2, hr1]; rget_simp), (by rw [hr2]; rget_simp),
        (by rw [hr2, hr1]; rget_simp), (by rw [hr2, hr1]; rget_simp), (by rw [hr2, hr1]; rget_simp),
        by repeat rw [fetchPcsOfLeak_append]
           simp only [fetchPcsOfLeak, List.append_assoc, List.cons_append, List.nil_append]; rfl⟩
    · rintro ⟨⟨⟨rf1, dm1, cs1⟩, pc1⟩, tr1⟩ ⟨rfl, hd1, ha0_1, ha5_1, hsp_1, ha1_1, hra_1, htr1⟩
      refine byteStepCT_bne_step hBneFd (tgtOff := 0x124) (by decide) (by decide) ?_
      cases k with
      | zero =>
        cases rest with | cons _ _ => simp at hrL | nil =>
        simp only [show (rf1.get .a5 != rf1.get .x0) = false by rw [ha5_1, RegFile.get_x0]; rfl,
          Bool.false_eq_true, ↓reduceIte]
        exact .done _ ⟨rfl,
          (by simp only [List.replicate,
            WordsAt] at hd1 ⊢; exact (congrFun (by ac_rfl) dm1).mp hd1),
          hsp_1, ha1_1, hra_1,
          by rw [fetchPcsOfLeak_append, htr1]
             simp only [fetchPcsOfLeak, mn2ZeroPcs, List.append_assoc, List.cons_append,
               List.nil_append]; rfl⟩
      | succ k' =>
        simp only [show (rf1.get .a5 != rf1.get .x0) = true by
          rw [ha5_1, RegFile.get_x0, bne_iff_ne]; exact bv32_ofNat_ne_zero' (by omega) (by omega),
          ↓reduceIte]
        refine eventually_trans _ _ _ _
          (ih (by omega) (by omega) (p + 4#32) rest (Eq ((UInt32.ofBitVec 0#32).At p) ⋆ R)
            (isAligned_w32_add hpAl 4 (by decide)) hrL rf1 dm1 cs1 _ ha0_1 ha5_1
            ((congrFun (by ac_rfl) dm1).mp hd1)) ?_
        rintro ⟨⟨dF, pcF⟩, trF⟩ ⟨rfl, hdF, hspF, ha1F, hraF, htrF⟩
        exact .done _ ⟨rfl,
          (by rw [List.replicate_succ, WordsAt]; exact (congrFun (by ac_rfl) dF.dmem).mp hdF),
          hspF.trans hsp_1, ha1F.trans ha1_1, hraF.trans hra_1,
          by rw [htrF, fetchPcsOfLeak_append, htr1]
             simp only [fetchPcsOfLeak, mn2ZeroPcs, List.append_assoc, List.cons_append,
               List.nil_append]; rfl⟩

theorem mn2CopyLoop_ct
    (hCopyChk : checkStraightLineBlock Config.rv32imc c2ModNImg 0x05e4#32
      (pcAt 0x05e4#32 0x196) mn2CopyBody = true)
    (hBneFd : fetchDecode Config.rv32imc c2ModNImg 0x05e4#32 (pcAt 0x05e4#32 0x1a0) =
      some (2, ⟨.BNE .a5 .x0 (.int64 (-10))⟩))
    (n : Nat) (hn1 : 1 ≤ n) (hn8 : n ≤ 8) :
    ∀ (dst src : BitVec 32) (oldWs xs : List (BitVec 32)) (R : Mem 32 → Prop),
      isAligned .W32 dst = true → isAligned .W32 src = true →
      oldWs.length = n → xs.length = n →
      ∀ (rf : RegFile 32) (dm : Mem 32) (cs : CsrFile 32) (tr : LeakTrace 32),
        rf.get .a0 = dst → rf.get .a1 = src → rf.get .a5 = BitVec.ofNat 32 n →
        (dm =⋆ WordsAt dst oldWs ⋆ WordsAt src xs ⋆ R) →
        Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c2ModNImg 0x05e4#32)
          (fun st =>
            st.ms.pc = pcAt 0x05e4#32 0x1a2 ∧
            (st.ms.data.dmem =⋆ WordsAt dst xs ⋆ WordsAt src xs ⋆ R) ∧
            st.ms.data.regs.get .sp = rf.get .sp ∧
            fetchPcsOfLeak st.leak = fetchPcsOfLeak tr ++ mn2CopyPcs n)
          ⟨⟨⟨rf, dm, cs⟩, pcAt 0x05e4#32 0x196⟩, tr⟩ := by
  induction n with
  | zero => omega
  | succ k ih =>
    intro dst src oldWs xs R hdAl hsAl hoL hxL rf dm cs tr ha0 ha1 ha5 hmem
    cases oldWs with | nil => simp at hoL | cons ow orest =>
    cases xs with | nil => simp at hxL | cons x xrest =>
    have horL : orest.length = k := by
      simp at hoL
      omega
    have hxrL : xrest.length = k := by
      simp at hxL
      omega
    refine eventually_trans _ _ _ _ (straightLineBlock_sound (cfg := Config.rv32imc) hCopyChk
      (Q := fun st =>
        st.ms.pc = pcAt 0x05e4#32 0x1a0 ∧
        (st.ms.data.dmem =⋆ Eq ((UInt32.ofBitVec x).At dst) ⋆ WordsAt (dst + 4#32) orest ⋆
          Eq ((UInt32.ofBitVec x).At src) ⋆ WordsAt (src + 4#32) xrest ⋆ R) ∧
        st.ms.data.regs.get .a0 = dst + 4#32 ∧ st.ms.data.regs.get .a1 = src + 4#32 ∧
        st.ms.data.regs.get .a5 = BitVec.ofNat 32 k ∧ st.ms.data.regs.get .sp = rf.get .sp ∧
        fetchPcsOfLeak st.leak = fetchPcsOfLeak tr ++
          [0x077a#32, 0x077c#32, 0x077e#32, 0x0780#32, 0x0782#32]) ?_) ?_
    · unfold mn2CopyBody
      simp only [WordsAt] at hmem
      refine sl_lw_at (v := x) (by rw [ha1]; exact BitVec.add_zero _)
        (R := Eq ((UInt32.ofBitVec ow).At dst) ⋆ WordsAt (dst + 4#32) orest ⋆
          WordsAt (src + 4#32) xrest ⋆ R)
        ((congrFun (by ac_rfl) dm).mp hmem) hsAl fun r1 hr1 => ?_
      refine sl_sw_at (old := ow) (v := x)
        (by rw [hr1]; rget_simp; rw [ha0]; exact BitVec.add_zero _) (by rw [hr1]; rget_simp)
        (R := WordsAt (dst + 4#32) orest ⋆ Eq ((UInt32.ofBitVec x).At src) ⋆
          WordsAt (src + 4#32) xrest ⋆ R)
        ((congrFun (by ac_rfl) dm).mp hmem) hdAl fun d1 hd1 => ?_
      refine sl_addi (v := dst + 4#32) (by rw [hr1]; rget_simp; rw [ha0]; rfl) fun r2 hr2 => ?_
      refine sl_addi (v := src + 4#32) (by rw [hr2, hr1]; rget_simp; rw [ha1]; rfl) fun r3 hr3 => ?_
      refine sl_addi (v := BitVec.ofNat 32 k)
        (by rw [hr3, hr2, hr1]; rget_simp; rw [ha5]; exact bv32_add_neg1_succ' k) fun r4 hr4 => ?_
      exact execStraightLineCT_nil ⟨rfl, (congrFun (by ac_rfl) d1).mp hd1,
        (by rw [hr4, hr3, hr2]; rget_simp), (by rw [hr4, hr3]; rget_simp),
        (by rw [hr4]; rget_simp), (by rw [hr4, hr3, hr2, hr1]; rget_simp),
        by repeat rw [fetchPcsOfLeak_append]
           simp only [fetchPcsOfLeak, List.append_assoc, List.cons_append, List.nil_append]; rfl⟩
    · rintro ⟨⟨⟨rf1, dm1, cs1⟩, pc1⟩, tr1⟩ ⟨rfl, hd1, ha0_1, ha1_1, ha5_1, hsp_1, htr1⟩
      refine byteStepCT_bne_step hBneFd (tgtOff := 0x196) (by decide) (by decide) ?_
      cases k with
      | zero =>
        cases orest with | cons _ _ => simp at horL | nil =>
        cases xrest with | cons _ _ => simp at hxrL | nil =>
        simp only [show (rf1.get .a5 != rf1.get .x0) = false by rw [ha5_1, RegFile.get_x0]; rfl,
          Bool.false_eq_true, ↓reduceIte]
        exact .done _ ⟨rfl,
          by simp only [WordsAt] at hd1 ⊢; exact (congrFun (by ac_rfl) dm1).mp hd1,
          hsp_1, by rw [fetchPcsOfLeak_append, htr1]
                    simp only [fetchPcsOfLeak, mn2CopyPcs, List.append_assoc, List.cons_append,
                      List.nil_append]; rfl⟩
      | succ k' =>
        simp only [show (rf1.get .a5 != rf1.get .x0) = true by
          rw [ha5_1, RegFile.get_x0, bne_iff_ne]; exact bv32_ofNat_ne_zero' (by omega) (by omega),
          ↓reduceIte]
        refine eventually_trans _ _ _ _
          (ih (by omega) (by omega) (dst + 4#32) (src + 4#32) orest xrest
            (Eq ((UInt32.ofBitVec x).At dst) ⋆ Eq ((UInt32.ofBitVec x).At src) ⋆ R)
            (isAligned_w32_add hdAl 4 (by decide)) (isAligned_w32_add hsAl 4 (by decide))
            horL hxrL rf1 dm1 cs1 _ ha0_1 ha1_1 ha5_1 ((congrFun (by ac_rfl) dm1).mp hd1)) ?_
        rintro ⟨⟨dF, pcF⟩, trF⟩ ⟨rfl, hdF, hspF, htrF⟩
        exact .done _ ⟨rfl, by simp only [WordsAt]; exact (congrFun (by ac_rfl) dF.dmem).mp hdF,
          hspF.trans hsp_1, by rw [htrF, fetchPcsOfLeak_append, htr1]
                               simp only [fetchPcsOfLeak, mn2CopyPcs, List.append_assoc,
                                 List.cons_append, List.nil_append]; rfl⟩

private theorem mn2OuterIter_ct
    (hO1Chk : checkStraightLineBlock Config.rv32imc c2ModNImg 0x05e4#32
      (pcAt 0x05e4#32 0x130) mn2Outer1Body = true)
    (hJal1 : fetchDecode Config.rv32imc c2ModNImg 0x05e4#32 (pcAt 0x05e4#32 0x13c) =
      some (2, ⟨.JAL .ra (.int64 (-128))⟩))
    (hO2Chk : checkStraightLineBlock Config.rv32imc c2ModNImg 0x05e4#32
      (pcAt 0x05e4#32 0x13e) mn2Outer2Body = true)
    (hJal2 : fetchDecode Config.rv32imc c2ModNImg 0x05e4#32 (pcAt 0x05e4#32 0x178) =
      some (2, ⟨.JAL .ra (.int64 (-188))⟩))
    (hO3Chk : checkStraightLineBlock Config.rv32imc c2ModNImg 0x05e4#32
      (pcAt 0x05e4#32 0x17a) mn2Outer3Body = true)
    (hBneFd : fetchDecode Config.rv32imc c2ModNImg 0x05e4#32 (pcAt 0x05e4#32 0x18c) =
      some (4, ⟨.BNE .x26 .x0 (.int64 (-92))⟩))
    {sp' bPtr raS outS aPtr ai t8 : BitVec 32} {arest ts bs : List (BitVec 32)} {R : Mem 32 → Prop}
    (hspAl : isAligned .W32 sp' = true) (hbAl : isAligned .W32 bPtr = true)
    (haAl : isAligned .W32 aPtr = true) (hbL : bs.length = 8) (hBlt : evalWords32 bs < n256)
    (htL : ts.length = 8) (hTlt : evalWords32 ts + 2 ^ 256 * t8.toNat < 2 * n256)
    (k : Nat) (hk8 : k < 8) (rf : RegFile 32) (dm : Mem 32) (cs : CsrFile 32) (tr : LeakTrace 32)
    (hsp : rf.get .sp = sp') (ha1 : rf.get .a1 = aPtr)
    (hx26 : rf.get .x26 = BitVec.ofNat 32 (k + 1))
    (hmem : dm =⋆ WordsAt sp' ts ⋆ Eq ((UInt32.ofBitVec t8).At (sp' + 32#32)) ⋆
      Eq ((UInt32.ofBitVec raS).At (sp' + 36#32)) ⋆ Eq ((UInt32.ofBitVec outS).At (sp' + 40#32)) ⋆
      Eq ((UInt32.ofBitVec bPtr).At (sp' + 44#32)) ⋆
      WordsAt aPtr (ai :: arest) ⋆ WordsAt bPtr bs ⋆ WordsAt 0x0a90#32 constNWords ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c2ModNImg 0x05e4#32)
      (fun st =>
        st.ms.pc = (if k = 0 then pcAt 0x05e4#32 0x190 else pcAt 0x05e4#32 0x130) ∧
        (∃ (tsN : List (BitVec 32)) (t8N : BitVec 32), tsN.length = 8 ∧
          evalWords32 tsN + 2 ^ 256 * t8N.toNat =
            ciosStep32N (evalWords32 ts + 2 ^ 256 * t8.toNat) ai.toNat (evalWords32 bs) ∧
          evalWords32 tsN + 2 ^ 256 * t8N.toNat < 2 * n256 ∧
          (st.ms.data.dmem =⋆ WordsAt sp' tsN ⋆ Eq ((UInt32.ofBitVec t8N).At (sp' + 32#32)) ⋆
            Eq ((UInt32.ofBitVec raS).At (sp' + 36#32)) ⋆
            Eq ((UInt32.ofBitVec outS).At (sp' + 40#32)) ⋆
            Eq ((UInt32.ofBitVec bPtr).At (sp' + 44#32)) ⋆
            WordsAt aPtr (ai :: arest) ⋆ WordsAt bPtr bs ⋆ WordsAt 0x0a90#32 constNWords ⋆ R)) ∧
        st.ms.data.regs.get .a1 = aPtr + 4#32 ∧ st.ms.data.regs.get .x26 = BitVec.ofNat 32 k ∧
        st.ms.data.regs.get .sp = sp' ∧ fetchPcsOfLeak st.leak = fetchPcsOfLeak tr ++
          mn2OuterIterPcs)
      ⟨⟨⟨rf, dm, cs⟩, pcAt 0x05e4#32 0x130⟩, tr⟩ := by
  let Rfixed := Eq ((UInt32.ofBitVec raS).At (sp' + 36#32)) ⋆
    Eq ((UInt32.ofBitVec outS).At (sp' + 40#32)) ⋆ Eq ((UInt32.ofBitVec bPtr).At (sp' + 44#32)) ⋆
    WordsAt aPtr (ai :: arest) ⋆ WordsAt 0x0a90#32 constNWords ⋆ R
  refine eventually_trans _ _ _ _ (straightLineBlock_sound (cfg := Config.rv32imc) hO1Chk
    (Q := fun st =>
      st.ms.pc = pcAt 0x05e4#32 0x13c ∧ st.ms.data.dmem = dm ∧
      st.ms.data.regs.get .s0 = ai ∧ st.ms.data.regs.get .a2 = bPtr ∧
      st.ms.data.regs.get .a0 = sp' ∧ st.ms.data.regs.get .s1 = sp' ∧
      st.ms.data.regs.get .t0 = 0#32 ∧ st.ms.data.regs.get .x27 = 8#32 ∧
      st.ms.data.regs.get .x26 = BitVec.ofNat 32 (k + 1) ∧
      st.ms.data.regs.get .a1 = aPtr ∧ st.ms.data.regs.get .sp = sp' ∧
      fetchPcsOfLeak st.leak = fetchPcsOfLeak tr ++
        [0x0714#32, 0x0716#32, 0x0718#32, 0x071a#32, 0x071c#32, 0x071e#32]) ?_) ?_
  · unfold mn2Outer1Body
    refine sl_lw_at (v := ai) (by rw [ha1]; exact BitVec.add_zero _)
      (R := WordsAt (aPtr + 4#32) arest ⋆ WordsAt sp' ts ⋆
        Eq ((UInt32.ofBitVec t8).At (sp' + 32#32)) ⋆ Eq ((UInt32.ofBitVec raS).At (sp' + 36#32)) ⋆
        Eq ((UInt32.ofBitVec outS).At (sp' + 40#32)) ⋆
          Eq ((UInt32.ofBitVec bPtr).At (sp' + 44#32)) ⋆
        WordsAt bPtr bs ⋆ WordsAt 0x0a90#32 constNWords ⋆ R)
      (by simp only [WordsAt] at hmem; exact (congrFun (by ac_rfl) dm).mp hmem) haAl fun r1 hr1 =>
        ?_
    refine sl_lw_at (v := bPtr) (by rw [hr1]; rget_simp; rw [hsp]; rfl)
      (R := WordsAt sp' ts ⋆ Eq ((UInt32.ofBitVec t8).At (sp' + 32#32)) ⋆
        Eq ((UInt32.ofBitVec raS).At (sp' + 36#32)) ⋆ Eq ((UInt32.ofBitVec outS).At (sp' + 40#32)) ⋆
        WordsAt aPtr (ai :: arest) ⋆ WordsAt bPtr bs ⋆ WordsAt 0x0a90#32 constNWords ⋆ R)
      ((congrFun (by ac_rfl) dm).mp hmem) (isAligned_w32_add hspAl 44 (by decide)) fun r2 hr2 => ?_
    refine sl_add (v := sp') (by rw [hr2, hr1]; rget_simp; exact hsp) fun r3 hr3 => ?_
    refine sl_add (v := sp') (by rw [hr3, hr2, hr1]; rget_simp; exact hsp) fun r4 hr4 => ?_
    refine sl_addi (v := 0#32) (by rw [hr4, hr3, hr2, hr1]; rget_simp; rfl) fun r5 hr5 => ?_
    refine sl_addi (v := 8#32) (by rw [hr5, hr4, hr3, hr2, hr1]; rget_simp; rfl) fun r6 hr6 => ?_
    exact execStraightLineCT_nil ⟨rfl, rfl,
      (by rw [hr6, hr5, hr4, hr3, hr2, hr1]; rget_simp),
      (by rw [hr6, hr5, hr4, hr3, hr2]; rget_simp), (by rw [hr6, hr5, hr4, hr3]; rget_simp),
      (by rw [hr6, hr5, hr4]; rget_simp), (by rw [hr6, hr5]; rget_simp), (by rw [hr6]; rget_simp),
      (by rw [hr6, hr5, hr4, hr3, hr2, hr1]; rget_simp; exact hx26),
      (by rw [hr6, hr5, hr4, hr3, hr2, hr1]; rget_simp; exact ha1),
      (by rw [hr6, hr5, hr4, hr3, hr2, hr1]; rget_simp; exact hsp),
      by repeat rw [fetchPcsOfLeak_append]
         simp only [fetchPcsOfLeak, List.append_assoc, List.cons_append, List.nil_append]; rfl⟩
  · rintro ⟨⟨⟨rf1, dm1, cs1⟩, pc1⟩, tr1⟩
      ⟨rfl, rfl, hs0_1, ha2_1, ha0_1, hs1_1, ht0_1, hx27_1, hx26_1, ha1_1, hsp_1, htr1⟩
    refine byteStepCT_jal_step hJal1 (tgtOff := 0xbc) (by decide) (by decide) ?_
    refine eventually_trans _ _ _ _
      (mn2MacLoop_inplace8_ct (ra := 0x0722#32)
        (R := Eq ((UInt32.ofBitVec t8).At (sp' + 32#32)) ⋆ Rfixed)
        hspAl hbAl (by decide) htL hbL _ dm1 cs1 _
        (by rget_simp; exact ha0_1) (by rget_simp; exact hs1_1) (by rget_simp; exact ha2_1)
        (by rget_simp; exact hs0_1) (by rget_simp; exact ht0_1) (by rget_simp; exact hx27_1)
        (by rget_simp; decide) (by dsimp only [Rfixed]; exact (congrFun (by ac_rfl) dm1).mp hmem))
      ?_
    rintro ⟨⟨⟨rf2, dm2, cs2⟩, pc2⟩, tr2⟩ ⟨hpc2, hd2, ht0_2, hx26_2, ha1_2, hsp_2, _, htr2⟩
    rw [show Int64.ofBitVec ((0x0722#32 : BitVec 32).zeroExtend 64) =
      pcAt 0x05e4#32 0x13e by decide]
      at hpc2
    subst hpc2
    dsimp only at hd2 ht0_2 hx26_2 ha1_2 hsp_2 htr2
    simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
      at hx26_2 ha1_2 hsp_2
    rw [hx26_1] at hx26_2
    rw [ha1_1] at ha1_2
    rw [hsp_1] at hsp_2
    let ts1 := (macWords ai ts bs 0#32).1
    let c1 := (macWords ai ts bs 0#32).2
    have hts1L : ts1.length = 8 := (macWords_spec ai 8 ts bs 0#32 htL hbL).1
    cases hts1 : ts1 with
    | nil => rw [hts1] at hts1L; cases hts1L
    | cons u0 ur =>
      have hurL : ur.length = 7 := by
        rw [hts1] at hts1L
        simpa using hts1L
      have hd2' : dm2 =⋆ WordsAt sp' (u0 :: ur) ⋆ WordsAt bPtr bs ⋆
          (Eq ((UInt32.ofBitVec t8).At (sp' + 32#32)) ⋆ Rfixed) := by
        have : (macWords ai ts bs 0#32).1 = u0 :: ur := hts1
        rwa [this] at hd2
      let gp1 := t8 + c1
      let t2v : BitVec 32 := if gp1.ult c1 then 1#32 else 0#32
      let m := u0 * 0xee00bc4f#32
      let n0 : BitVec 32 := 0xfc632551#32
      let lo0 := m * n0
      let hi0 := rvMulhu m n0
      let gp0 := u0 + lo0
      let tp0 : BitVec 32 := if gp0.ult lo0 then 1#32 else 0#32
      let c0 := hi0 + tp0
      have hNW : WordsAt 0x0a90#32 constNWords =
          Eq ((UInt32.ofBitVec n0).At 0x0a90#32) ⋆ WordsAt 0x0a94#32 constNWords.tail := by
        simp only [constNWords, WordsAt]
        rfl
      refine eventually_trans _ _ _ _ (straightLineBlock_sound (cfg := Config.rv32imc) hO2Chk
        (Q := fun st =>
          st.ms.pc = pcAt 0x05e4#32 0x178 ∧
          (st.ms.data.dmem =⋆ Eq ((UInt32.ofBitVec u0).At sp') ⋆ WordsAt (sp' + 4#32) ur ⋆
            Eq ((UInt32.ofBitVec gp1).At (sp' + 32#32)) ⋆ WordsAt bPtr bs ⋆ Rfixed) ∧
          st.ms.data.regs.get .a0 = sp' ∧ st.ms.data.regs.get .s1 = sp' + 4#32 ∧
          st.ms.data.regs.get .a2 = 0x0a94#32 ∧ st.ms.data.regs.get .s0 = m ∧
          st.ms.data.regs.get .t0 = c0 ∧ st.ms.data.regs.get .x27 = 7#32 ∧
          st.ms.data.regs.get .t2 = t2v ∧ st.ms.data.regs.get .x26 = BitVec.ofNat 32 (k + 1) ∧
          st.ms.data.regs.get .a1 = aPtr ∧ st.ms.data.regs.get .sp = sp' ∧
          fetchPcsOfLeak st.leak = fetchPcsOfLeak tr2 ++
            [ 0x0722#32, 0x0724#32, 0x0726#32, 0x072a#32, 0x072c#32, 0x072e#32, 0x0732#32
            , 0x0736#32, 0x073a#32, 0x073c#32, 0x0740#32, 0x0742#32, 0x0746#32, 0x074a#32
            , 0x074c#32, 0x074e#32, 0x0752#32, 0x0754#32, 0x0756#32, 0x0758#32, 0x075a#32 ])
        ?_) ?_
      · unfold mn2Outer2Body
        simp only [WordsAt] at hd2'
        refine sl_lw_at (v := t8) (by rw [hsp_2]; rfl)
          (R := Eq ((UInt32.ofBitVec u0).At sp') ⋆ WordsAt (sp' + 4#32) ur ⋆ WordsAt bPtr bs ⋆
            Rfixed)
          ((congrFun (by ac_rfl) dm2).mp hd2') (isAligned_w32_add hspAl 32 (by decide))
          fun r1 hr1 => ?_
        refine sl_add (v := gp1) (by rw [hr1]; rget_simp; rw [ht0_2]) fun r2 hr2 => ?_
        refine sl_sltu (v := t2v) (by rw [hr2, hr1]; rget_simp; rw [ht0_2]) fun r3 hr3 => ?_
        refine sl_sw_at (old := t8) (v := gp1) (by rw [hr3, hr2, hr1]; rget_simp; rw [hsp_2]; rfl)
          (by rw [hr3, hr2]; rget_simp)
          (R := Eq ((UInt32.ofBitVec u0).At sp') ⋆ WordsAt (sp' + 4#32) ur ⋆ WordsAt bPtr bs ⋆
            Rfixed)
          ((congrFun (by ac_rfl) dm2).mp hd2') (isAligned_w32_add hspAl 32 (by decide))
          fun d3 hd3 => ?_
        refine sl_lw_at (v :=
          u0) (by rw [hr3, hr2, hr1]; rget_simp; rw [hsp_2]; exact BitVec.add_zero _)
          (R := WordsAt (sp' + 4#32) ur ⋆ Eq ((UInt32.ofBitVec gp1).At (sp' + 32#32)) ⋆
            WordsAt bPtr bs ⋆ Rfixed)
          ((congrFun (by ac_rfl) d3).mp hd3) hspAl fun r4 hr4 => ?_
        refine sl_lui (v := (974860 : Int64).toBitVec.setWidth 32 <<< 12) rfl fun r5 hr5 => ?_
        refine sl_addi (v := 0xee00bc4f#32) (by rw [hr5]; rget_simp; decide) fun r6 hr6 => ?_
        refine sl_mul (v := m) (by rw [hr6, hr5, hr4]; rget_simp; rfl) fun r7 hr7 => ?_
        refine sl_lui (v := (1 : Int64).toBitVec.setWidth 32 <<< 12) rfl fun r8 hr8 => ?_
        refine sl_addi (v := 0x0a90#32) (by rw [hr8]; rget_simp; decide) fun r9 hr9 => ?_
        refine sl_lw_at (addr := 0x0a90#32) (v := n0) (by rw [hr9]; rget_simp; rfl)
          (R := WordsAt 0x0a94#32 constNWords.tail ⋆ Eq ((UInt32.ofBitVec gp1).At (sp' + 32#32)) ⋆
            Eq ((UInt32.ofBitVec u0).At sp') ⋆ WordsAt (sp' + 4#32) ur ⋆ WordsAt bPtr bs ⋆
            Eq ((UInt32.ofBitVec raS).At (sp' + 36#32)) ⋆
            Eq ((UInt32.ofBitVec outS).At (sp' + 40#32)) ⋆
            Eq ((UInt32.ofBitVec bPtr).At (sp' + 44#32)) ⋆ WordsAt aPtr (ai :: arest) ⋆ R)
          (by dsimp only [Rfixed] at hd3; rw [hNW] at hd3; exact (congrFun (by ac_rfl) d3).mp hd3)
          (by decide) fun r10 hr10 => ?_
        refine sl_mul (v := lo0) (by rw [hr10, hr9, hr8, hr7]; rget_simp; rfl) fun r11 hr11 => ?_
        refine sl_mulhu (v := hi0) (by rw [hr11, hr10, hr9, hr8, hr7]; rget_simp; rfl)
          fun r12 hr12 => ?_
        refine sl_lw_at (v := u0) (by
            rw [hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]; rget_simp
            rw [hsp_2]; exact BitVec.add_zero _)
          (R := WordsAt (sp' + 4#32) ur ⋆ Eq ((UInt32.ofBitVec gp1).At (sp' + 32#32)) ⋆
            WordsAt bPtr bs ⋆ Rfixed)
          ((congrFun (by ac_rfl) d3).mp hd3) hspAl fun r13 hr13 => ?_
        refine sl_add (v := gp0) (by rw [hr13, hr12, hr11]; rget_simp; rfl) fun r14 hr14 => ?_
        refine sl_sltu (v :=
          tp0) (by rw [hr14, hr13, hr12, hr11]; rget_simp; rfl) fun r15 hr15 => ?_
        refine sl_add (v := c0) (by rw [hr15, hr14, hr13, hr12]; rget_simp; rfl) fun r16 hr16 => ?_
        refine sl_add (v := sp') (by
          rw [hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]
          rget_simp; exact hsp_2) fun r17 hr17 => ?_
        refine sl_addi (v := sp' + 4#32) (by
          rw [hr17, hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3,
            hr2, hr1]; rget_simp; rw [hsp_2]; rfl) fun r18 hr18 => ?_
        refine sl_addi (v := 0x0a94#32) (by
          rw [hr18, hr17, hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9]; rget_simp; rfl)
          fun r19 hr19 => ?_
        refine sl_addi (v := 7#32) (by
          rw [hr19, hr18, hr17, hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5,
            hr4, hr3, hr2, hr1]; rget_simp; rfl) fun r20 hr20 => ?_
        exact execStraightLineCT_nil ⟨rfl, (congrFun (by ac_rfl) d3).mp hd3,
          (by rw [hr20, hr19, hr18, hr17]; rget_simp), (by rw [hr20, hr19, hr18]; rget_simp),
          (by rw [hr20, hr19]; rget_simp),
          (by rw [hr20, hr19, hr18, hr17, hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7]
              rget_simp),
          (by rw [hr20, hr19, hr18, hr17, hr16]; rget_simp), (by rw [hr20]; rget_simp),
          (by rw [hr20, hr19, hr18, hr17, hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7,
              hr6, hr5, hr4, hr3]; rget_simp),
          (by rw [hr20, hr19, hr18, hr17, hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7,
              hr6, hr5, hr4, hr3, hr2, hr1]; rget_simp; exact hx26_2),
          (by rw [hr20, hr19, hr18, hr17, hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7,
              hr6, hr5, hr4, hr3, hr2, hr1]; rget_simp; exact ha1_2),
          (by rw [hr20, hr19, hr18, hr17, hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7,
              hr6, hr5, hr4, hr3, hr2, hr1]; rget_simp; exact hsp_2),
          by repeat rw [fetchPcsOfLeak_append]
             simp only [fetchPcsOfLeak, List.append_assoc, List.cons_append, List.nil_append]; rfl⟩
      · rintro ⟨⟨⟨rf3, dm3, cs3⟩, pc3⟩, tr3⟩
          ⟨rfl, hd3, ha0_3, hs1_3, ha2_3, hs0_3, ht0_3, hx27_3, ht2_3, hx26_3, ha1_3, hsp_3, htr3⟩
        refine byteStepCT_jal_step hJal2 (tgtOff := 0xbc) (by decide) (by decide) ?_
        let Rrest := Eq ((UInt32.ofBitVec gp1).At (sp' + 32#32)) ⋆
          Eq ((UInt32.ofBitVec raS).At (sp' + 36#32)) ⋆
          Eq ((UInt32.ofBitVec outS).At (sp' + 40#32)) ⋆
          Eq ((UInt32.ofBitVec bPtr).At (sp' + 44#32)) ⋆
          WordsAt aPtr (ai :: arest) ⋆ WordsAt bPtr bs ⋆ Eq ((UInt32.ofBitVec n0).At 0x0a90#32) ⋆ R
        refine eventually_trans _ _ _ _
          (mn2MacLoop_shift7_ct (bPtr := 0x0a94#32) (old0 := u0) (bs := constNWords.tail)
            (ra := 0x075e#32) (R := Rrest) hspAl (by decide) (by decide) hurL rfl _ dm3 cs3 _
            (by rget_simp; exact ha0_3) (by rget_simp; exact hs1_3) (by rget_simp; exact ha2_3)
            (by rget_simp; exact hs0_3) (by rget_simp; exact ht0_3) (by rget_simp; exact hx27_3)
            (by rget_simp; decide)
            (by dsimp only [Rfixed, Rrest] at hd3 ⊢; rw [hNW] at hd3
                exact (congrFun (by ac_rfl) dm3).mp hd3)) ?_
        rintro ⟨⟨⟨rf4, dm4, cs4⟩, pc4⟩, tr4⟩
          ⟨hpc4, hd4, ht0_4, ht2_4, hx26_4, ha1_4, hsp_4, _, htr4⟩
        rw [show Int64.ofBitVec ((0x075e#32 : BitVec 32).zeroExtend 64) = pcAt 0x05e4#32 0x17a by
          decide] at hpc4; subst hpc4
        dsimp only at hd4 ht0_4 ht2_4 hx26_4 ha1_4 hsp_4 htr4
        simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
          at ht2_4 hx26_4 ha1_4 hsp_4
        rw [ht2_3] at ht2_4
        rw [hx26_3] at hx26_4
        rw [ha1_3] at ha1_4
        rw [hsp_3] at hsp_4
        let ts2 := (macWords m ur constNWords.tail c0).1
        let c2 := (macWords m ur constNWords.tail c0).2
        have hts2L : ts2.length = 7 := (macWords_spec m 7 ur constNWords.tail c0 hurL rfl).1
        let w7 := gp1 + c2
        let a3v : BitVec 32 := if w7.ult c2 then 1#32 else 0#32
        let t8' := t2v + a3v
        refine eventually_trans _ _ _ _ (straightLineBlock_sound (cfg := Config.rv32imc) hO3Chk
          (Q := fun st =>
            st.ms.pc = pcAt 0x05e4#32 0x18c ∧
            (st.ms.data.dmem =⋆ WordsAt sp' (ts2 ++ [w7]) ⋆
              Eq ((UInt32.ofBitVec t8').At (sp' + 32#32)) ⋆
              Eq ((UInt32.ofBitVec raS).At (sp' + 36#32)) ⋆
              Eq ((UInt32.ofBitVec outS).At (sp' + 40#32)) ⋆
              Eq ((UInt32.ofBitVec bPtr).At (sp' + 44#32)) ⋆
              WordsAt aPtr (ai :: arest) ⋆ WordsAt bPtr bs ⋆ WordsAt 0x0a90#32 constNWords ⋆ R) ∧
            st.ms.data.regs.get .a1 = aPtr + 4#32 ∧ st.ms.data.regs.get .x26 = BitVec.ofNat 32 k ∧
            st.ms.data.regs.get .sp = sp' ∧
            fetchPcsOfLeak st.leak = fetchPcsOfLeak tr4 ++
              [ 0x075e#32, 0x0760#32, 0x0762#32, 0x0766#32, 0x0768#32, 0x076a#32
              , 0x076c#32, 0x076e#32 ]) ?_) ?_
        · unfold mn2Outer3Body
          have hdm4_re : dm4 =⋆ Eq ((UInt32.ofBitVec gp1).At (sp' + 32#32)) ⋆
              Eq ((UInt32.ofBitVec (ur.getD 6 0#32)).At (sp' + 28#32)) ⋆
              WordsAt sp' ts2 ⋆ WordsAt 0x0a90#32 constNWords ⋆
              Eq ((UInt32.ofBitVec raS).At (sp' + 36#32)) ⋆
              Eq ((UInt32.ofBitVec outS).At (sp' + 40#32)) ⋆
              Eq ((UInt32.ofBitVec bPtr).At (sp' + 44#32)) ⋆
              WordsAt aPtr (ai :: arest) ⋆ WordsAt bPtr bs ⋆ R := by
            dsimp only [Rrest] at hd4
            rw [hNW]
            exact (congrFun (by ac_rfl) dm4).mp hd4
          refine sl_lw_at (v := gp1) (by rw [hsp_4]; rfl)
            (R := Eq ((UInt32.ofBitVec (ur.getD 6 0#32)).At (sp' + 28#32)) ⋆
              WordsAt sp' ts2 ⋆ WordsAt 0x0a90#32 constNWords ⋆
              Eq ((UInt32.ofBitVec raS).At (sp' + 36#32)) ⋆
              Eq ((UInt32.ofBitVec outS).At (sp' + 40#32)) ⋆
              Eq ((UInt32.ofBitVec bPtr).At (sp' + 44#32)) ⋆
              WordsAt aPtr (ai :: arest) ⋆ WordsAt bPtr bs ⋆ R)
            ((congrFun (by ac_rfl) dm4).mp hdm4_re) (isAligned_w32_add hspAl 32 (by decide))
            fun r1 hr1 => ?_
          refine sl_add (v := w7) (by rw [hr1]; rget_simp; rw [ht0_4]) fun r2 hr2 => ?_
          refine sl_sltu (v := a3v) (by rw [hr2, hr1]; rget_simp; rw [ht0_4]) fun r3 hr3 => ?_
          refine sl_sw_at (old := ur.getD 6 0#32) (v := w7)
            (by rw [hr3, hr2, hr1]; rget_simp; rw [hsp_4]; rfl) (by rw [hr3, hr2]; rget_simp)
            (R := Eq ((UInt32.ofBitVec gp1).At (sp' + 32#32)) ⋆
              WordsAt sp' ts2 ⋆ WordsAt 0x0a90#32 constNWords ⋆
              Eq ((UInt32.ofBitVec raS).At (sp' + 36#32)) ⋆
              Eq ((UInt32.ofBitVec outS).At (sp' + 40#32)) ⋆
              Eq ((UInt32.ofBitVec bPtr).At (sp' + 44#32)) ⋆
              WordsAt aPtr (ai :: arest) ⋆ WordsAt bPtr bs ⋆ R)
            ((congrFun (by ac_rfl) dm4).mp hdm4_re) (isAligned_w32_add hspAl 28 (by decide))
            fun d5 hd5 => ?_
          refine sl_add (v := t8') (by rw [hr3, hr2, hr1]; rget_simp; rw [ht2_4]) fun r4 hr4 => ?_
          refine sl_sw_at (old := gp1) (v := t8')
            (by rw [hr4, hr3, hr2, hr1]; rget_simp; rw [hsp_4]; rfl) (by rw [hr4]; rget_simp)
            (R := Eq ((UInt32.ofBitVec w7).At (sp' + 28#32)) ⋆
              WordsAt sp' ts2 ⋆ WordsAt 0x0a90#32 constNWords ⋆
              Eq ((UInt32.ofBitVec raS).At (sp' + 36#32)) ⋆
              Eq ((UInt32.ofBitVec outS).At (sp' + 40#32)) ⋆
              Eq ((UInt32.ofBitVec bPtr).At (sp' + 44#32)) ⋆
              WordsAt aPtr (ai :: arest) ⋆ WordsAt bPtr bs ⋆ R)
            ((congrFun (by ac_rfl) d5).mp hd5) (isAligned_w32_add hspAl 32 (by decide))
            fun d6 hd6 => ?_
          refine sl_addi (v := aPtr + 4#32)
            (by rw [hr4, hr3, hr2, hr1]; rget_simp; rw [ha1_4]; rfl) fun r5 hr5 => ?_
          refine sl_addi (v := BitVec.ofNat 32 k)
            (by rw [hr5, hr4, hr3, hr2, hr1]; rget_simp; rw [hx26_4]; exact bv32_add_neg1_succ' k)
            fun r6 hr6 => ?_
          refine execStraightLineCT_nil ⟨rfl, ?_,
            (by rw [hr6, hr5]; rget_simp), (by rw [hr6]; rget_simp),
            (by rw [hr6, hr5, hr4, hr3, hr2, hr1]; rget_simp; exact hsp_4),
            by repeat rw [fetchPcsOfLeak_append]
               simp only [fetchPcsOfLeak, List.append_assoc, List.cons_append, List.nil_append]
               rfl⟩
          rw [wordsAt_append_singleton sp' ts2 w7 (by simp [hts2L]), hts2L]
          exact (congrFun (by ac_rfl) d6).mp hd6
        · rintro ⟨⟨⟨rf5, dm5, cs5⟩, pc5⟩, tr5⟩ ⟨rfl, hd5, ha1_5, hx26_5, hsp_5, htr5⟩
          have ⟨hnextL, hnextE, hnextLt⟩ := cios_word_step_eq (ai := ai) htL hbL hTlt hBlt
          have hts1' : (macWords ai ts bs 0#32).1 = u0 :: ur := hts1
          simp only [hts1', List.headD_cons, List.tail_cons] at hnextL hnextE hnextLt
          refine byteStepCT_bne_step hBneFd (tgtOff := 0x130) (by decide) (by decide) ?_
          have htrIter : fetchPcsOfLeak
              (tr5 ++ [.fetch (0x05e4#32 + BitVec.ofNat 32 0x18c) 4, .branch (k ≠ 0)]) =
              fetchPcsOfLeak tr ++ mn2OuterIterPcs := by
            dsimp only at htr5 htr4 htr3 htr2 htr1
            rw [fetchPcsOfLeak_append, htr5, htr4, fetchPcsOfLeak_append, htr3, htr2,
              fetchPcsOfLeak_append, htr1]
            simp only [fetchPcsOfLeak, mn2OuterIterPcs, List.append_assoc, List.cons_append,
              List.nil_append]; rfl
          cases k with
          | zero =>
            simp only [show (rf5.get .x26 != rf5.get .x0) =
              false by rw [hx26_5, RegFile.get_x0]; rfl,
              Bool.false_eq_true, ↓reduceIte]
            exact .done _ ⟨rfl, ⟨ts2 ++ [w7], t8', hnextL, hnextE, hnextLt, hd5⟩,
              ha1_5, hx26_5, hsp_5, htrIter⟩
          | succ k' =>
            simp only [show (rf5.get .x26 != rf5.get .x0) = true by
              rw [hx26_5, RegFile.get_x0, bne_iff_ne]
              exact bv32_ofNat_ne_zero' (by omega) (by omega), ↓reduceIte, Nat.succ_ne_zero]
            exact .done _ ⟨rfl, ⟨ts2 ++ [w7], t8', hnextL, hnextE, hnextLt, hd5⟩,
              ha1_5, hx26_5, hsp_5, by simpa using htrIter⟩

theorem mn2OuterLoop_ct
    (hO1Chk : checkStraightLineBlock Config.rv32imc c2ModNImg 0x05e4#32
      (pcAt 0x05e4#32 0x130) mn2Outer1Body = true)
    (hJal1 : fetchDecode Config.rv32imc c2ModNImg 0x05e4#32 (pcAt 0x05e4#32 0x13c) =
      some (2, ⟨.JAL .ra (.int64 (-128))⟩))
    (hO2Chk : checkStraightLineBlock Config.rv32imc c2ModNImg 0x05e4#32
      (pcAt 0x05e4#32 0x13e) mn2Outer2Body = true)
    (hJal2 : fetchDecode Config.rv32imc c2ModNImg 0x05e4#32 (pcAt 0x05e4#32 0x178) =
      some (2, ⟨.JAL .ra (.int64 (-188))⟩))
    (hO3Chk : checkStraightLineBlock Config.rv32imc c2ModNImg 0x05e4#32
      (pcAt 0x05e4#32 0x17a) mn2Outer3Body = true)
    (hBneFd : fetchDecode Config.rv32imc c2ModNImg 0x05e4#32 (pcAt 0x05e4#32 0x18c) =
      some (4, ⟨.BNE .x26 .x0 (.int64 (-92))⟩))
    {sp' bPtr raS outS : BitVec 32} {bs : List (BitVec 32)}
    (hspAl : isAligned .W32 sp' = true) (hbAl : isAligned .W32 bPtr = true)
    (hbL : bs.length = 8) (hBlt : evalWords32 bs < n256)
    (n : Nat) (hn1 : 1 ≤ n) (hn8 : n ≤ 8) :
    ∀ (aPtr : BitVec 32) (as_ ts : List (BitVec 32)) (t8 : BitVec 32) (R : Mem 32 → Prop),
      isAligned .W32 aPtr = true → as_.length = n → ts.length = 8 →
      evalWords32 ts + 2 ^ 256 * t8.toNat < 2 * n256 →
      ∀ (rf : RegFile 32) (dm : Mem 32) (cs : CsrFile 32) (tr : LeakTrace 32),
        rf.get .sp = sp' → rf.get .a1 = aPtr → rf.get .x26 = BitVec.ofNat 32 n →
        (dm =⋆ WordsAt sp' ts ⋆ Eq ((UInt32.ofBitVec t8).At (sp' + 32#32)) ⋆
          Eq ((UInt32.ofBitVec raS).At (sp' + 36#32)) ⋆
          Eq ((UInt32.ofBitVec outS).At (sp' + 40#32)) ⋆
          Eq ((UInt32.ofBitVec bPtr).At (sp' + 44#32)) ⋆
          WordsAt aPtr as_ ⋆ WordsAt bPtr bs ⋆ WordsAt 0x0a90#32 constNWords ⋆ R) →
        Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c2ModNImg 0x05e4#32)
          (fun st =>
            st.ms.pc = pcAt 0x05e4#32 0x190 ∧
            (∃ (tsF : List (BitVec 32)) (t8F : BitVec 32),
              tsF.length = 8 ∧
              evalWords32 tsF + 2 ^ 256 * t8F.toNat =
                ciosLoop32N n (evalWords32 ts + 2 ^ 256 * t8.toNat)
                  (evalWords32 as_) (evalWords32 bs) ∧
              evalWords32 tsF + 2 ^ 256 * t8F.toNat < 2 * n256 ∧
              (st.ms.data.dmem =⋆ WordsAt sp' tsF ⋆ Eq ((UInt32.ofBitVec t8F).At (sp' + 32#32)) ⋆
                Eq ((UInt32.ofBitVec raS).At (sp' + 36#32)) ⋆
                Eq ((UInt32.ofBitVec outS).At (sp' + 40#32)) ⋆
                Eq ((UInt32.ofBitVec bPtr).At (sp' + 44#32)) ⋆
                WordsAt aPtr as_ ⋆ WordsAt bPtr bs ⋆ WordsAt 0x0a90#32 constNWords ⋆ R)) ∧
            st.ms.data.regs.get .sp = sp' ∧
            fetchPcsOfLeak st.leak = fetchPcsOfLeak tr ++ mn2OuterLoopPcs n)
          ⟨⟨⟨rf, dm, cs⟩, pcAt 0x05e4#32 0x130⟩, tr⟩ := by
  induction n with
  | zero => omega
  | succ k ih =>
    intro aPtr as_ ts t8 R haAl haL htL hTlt rf dm cs tr hsp ha1 hx26 hmem
    cases as_ with | nil => simp at haL | cons ai arest =>
    have harL : arest.length = k := by
      simp at haL
      omega
    refine eventually_trans _ _ _ _
      (mn2OuterIter_ct hO1Chk hJal1 hO2Chk hJal2 hO3Chk hBneFd hspAl hbAl haAl hbL hBlt htL hTlt
        k (by omega) rf dm cs tr hsp ha1 hx26 hmem) ?_
    rintro ⟨⟨⟨rf5, dm5, cs5⟩, pc5⟩, tr5⟩ ⟨hpc5, ⟨tsN, t8N, hnextL, hnextE, hnextLt, hd5⟩,
      ha1_5, hx26_5, hsp_5, htr5⟩
    cases k with
    | zero =>
      simp only [↓reduceIte] at hpc5
      subst hpc5
      cases arest with | cons _ _ => simp at harL | nil =>
      exact .done _ ⟨rfl, ⟨tsN, t8N, hnextL,
        by simp only [ciosLoop32N, evalWords32_cons_mod]; exact hnextE,
        hnextLt, hd5⟩, hsp_5, by rw [htr5]; simp [mn2OuterLoopPcs]⟩
    | succ k' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte] at hpc5
      subst hpc5
      refine eventually_trans _ _ _ _
        (ih (by omega) (by omega) (aPtr + 4#32) arest tsN t8N (Eq
          ((UInt32.ofBitVec ai).At aPtr) ⋆ R)
          (isAligned_w32_add haAl 4 (by decide)) harL hnextL hnextLt rf5 dm5 cs5 tr5 hsp_5 ha1_5
          hx26_5 (by simp only [WordsAt] at hd5; exact (congrFun (by ac_rfl) dm5).mp hd5)) ?_
      rintro ⟨⟨dF, pcF⟩, trF⟩ ⟨rfl, ⟨tsF, t8F, hFL, hFE, hFLt, hdF⟩, hspF, htrF⟩
      exact .done _ ⟨rfl, ⟨tsF, t8F, hFL,
        by simp only [ciosLoop32N, evalWords32_cons_mod,
          evalWords32_cons_div]; rw [← hnextE]; exact hFE,
        hFLt, by simp only [WordsAt]; exact (congrFun (by ac_rfl) dF.dmem).mp hdF⟩, hspF,
        by rw [htrF, htr5]; simp only [mn2OuterLoopPcs, List.append_assoc]⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23
