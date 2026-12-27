/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.Core2SubrNtt
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Core 2 Forward NTT (`do_ntt`, `.Lcmd_ntt`) & `poly_op` (`Core2DoNtt`)

Kraken `CTByteSem` (`CtProfile.bao1x`, nested `c2Reach_loop` / `Kraken.tailrec_loop`) functional
correctness and constant-time proofs for:
1. `do_ntt` (`0x194..0x222`): `+7q` first-half pre-bias + 7-layer SWAR Plantard CT NTT matching
   `BoringSsl.Ref.MlKem768.ntt` mod `3329` with exact output range `[7, 49931]`.
2. `.Lcmd_ntt` (`0x17c..0x190` + `.Lpost_canon_chk` `0x588..0x594` → `0x070`).
3. `.Lcmd_poly_op` (`0x708..0x74c` → `0x070`, `arg ∈ {0,
  1}`): SWAR `polyAdd`/`polySub` + `scale_poly`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math

@[expose] public section

/-! ## 1. SWAR 16-bit Lane Arithmetic Helpers on `BitVec 32` -/

theorem swar_bv32_add_lanes (a b : BitVec 32)
    (hlo : swarLo16 a.toNat + swarLo16 b.toNat < 2 ^ 16)
    (hhi : swarHi16 a.toNat + swarHi16 b.toNat < 2 ^ 16) :
    swarLo16 (a + b).toNat = swarLo16 a.toNat + swarLo16 b.toNat ∧
    swarHi16 (a + b).toNat = swarHi16 a.toNat + swarHi16 b.toNat := by
  have ha : a.toNat = packSwar16 (swarLo16 a.toNat) (swarHi16 a.toNat) := by
    unfold packSwar16 swarLo16 swarHi16; omega
  have hb : b.toNat = packSwar16 (swarLo16 b.toNat) (swarHi16 b.toNat) := by
    unfold packSwar16 swarLo16 swarHi16; omega
  have hsum := swar16_add_exact _ _ _ _ hlo hhi
  have hval : (a + b).toNat = packSwar16 (swarLo16 a.toNat + swarLo16 b.toNat)
      (swarHi16 a.toNat + swarHi16 b.toNat) := by
    conv => lhs; rw [BitVec.toNat_add, ha, hb, hsum.1, Nat.mod_eq_of_lt hsum.2]
  rw [hval]
  exact swar16_unpack_pack _ _ hlo

theorem swar_bv32_sub_lanes (a b : BitVec 32)
    (hlo : swarLo16 b.toNat ≤ swarLo16 a.toNat)
    (hhi : swarHi16 b.toNat ≤ swarHi16 a.toNat) :
    swarLo16 (a - b).toNat = swarLo16 a.toNat - swarLo16 b.toNat ∧
    swarHi16 (a - b).toNat = swarHi16 a.toNat - swarHi16 b.toNat := by
  have ha0 : swarLo16 a.toNat < 2 ^ 16 := by unfold swarLo16; omega
  have ha1 : swarHi16 a.toNat < 2 ^ 16 := by have := a.isLt; unfold swarHi16; omega
  have ha : a.toNat = packSwar16 (swarLo16 a.toNat) (swarHi16 a.toNat) := by
    unfold packSwar16 swarLo16 swarHi16; omega
  have hb : b.toNat = packSwar16 (swarLo16 b.toNat) (swarHi16 b.toNat) := by
    unfold packSwar16 swarLo16 swarHi16; omega
  have hsub := swar16_sub_exact _ _ _ _ ha0 ha1 hlo hhi
  have hle : b.toNat ≤ a.toNat := by rw [ha, hb]; unfold packSwar16; omega
  have hval : (a - b).toNat = packSwar16 (swarLo16 a.toNat - swarLo16 b.toNat)
      (swarHi16 a.toNat - swarHi16 b.toNat) := by
    conv => lhs; rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle), ha, hb, hsub.1]
  rw [hval]
  exact swar16_unpack_pack _ _ (by omega)

/-- Exact `ntt` state after applying the first `L` (`0 ≤ L ≤ 7`) Cooley-Tukey layers. -/
noncomputable def nttPrefix : Nat → Poly → Poly
  | 0, f => f.map (· % mlkemQ)
  | L + 1, f => nttLayer (nttPrefix L f) (2 ^ L) (128 / 2 ^ L)

theorem nttPrefix_seven (f : Poly) : nttPrefix 7 f = ntt f := by
  unfold ntt
  simp only [List.foldl_cons, List.foldl_nil, nttPrefix]

theorem nttPrefix_length (L : Nat) (f : Poly) (hf : f.length = mlkemN) :
    (nttPrefix L f).length = mlkemN := by
  cases L with
  | zero => simp [nttPrefix, hf]
  | succ k => simp [nttPrefix, nttLayer]

/-! ## 2. `do_ntt` (`0x194 → ra`) Leakage & Step Lemmas -/

noncomputable def c2NttBiasIterLeak (buf : Bool) (k : Nat) : LeakTrace 32 :=
  let addr := 0x09e0#32 + BitVec.ofNat 32 (4 * (polyBufWordOff buf + k))
  [ .fetch 0x1a0#32 2, .load addr .W32, .fetch 0x1a2#32 2, .fetch 0x1a4#32 2, .store addr .W32
  , .fetch 0x1a6#32 2, .fetch 0x1a8#32 4, .branch (decide (k + 1 ≠ 64)) ]

noncomputable def c2NttJIterLeak (buf : Bool) (lenW blk j : Nat) : LeakTrace 32 :=
  let a0 := 0x09e0#32 + BitVec.ofNat 32 (4 * (polyBufWordOff buf + blk * (2 * lenW) + j))
  let a1 := 0x09e0#32 + BitVec.ofNat 32 (4 * (polyBufWordOff buf + blk * (2 * lenW) + lenW + j))
  [ .fetch 0x1d8#32 2, .load a0 .W32, .fetch 0x1da#32 2, .load a1 .W32
  , .fetch 0x1dc#32 4, .fetch 0x1e0#32 4, .fetch 0x1e4#32 4, .fetch 0x1e8#32 4
  , .fetch 0x1ec#32 4, .fetch 0x1f0#32 4, .fetch 0x1f4#32 2, .fetch 0x1f6#32 2
  , .fetch 0x1f8#32 4, .fetch 0x1fc#32 4, .fetch 0x200#32 2, .store a0 .W32
  , .fetch 0x202#32 2, .store a1 .W32, .fetch 0x204#32 2, .fetch 0x206#32 2
  , .fetch 0x208#32 4, .branch (decide (j + 1 ≠ lenW)) ]

noncomputable def c2NttStartIterLeak (buf : Bool) (L blk : Nat) : LeakTrace 32 :=
  let step := 2 ^ L
  let lenW := 64 / step
  let zAddr := 0x0758#32 + BitVec.ofNat 32 (2 * (52 + step + blk))
  [ .fetch 0x1c4#32 4, .load zAddr .W16, .fetch 0x1c8#32 4, .fetch 0x1cc#32 4
  , .fetch 0x1d0#32 4, .fetch 0x1d4#32 4 ] ++
  ((List.range lenW).map (c2NttJIterLeak buf lenW blk)).flatten ++
  [ .fetch 0x20c#32 4, .fetch 0x210#32 4, .branch (decide (blk + 1 ≠ step)) ]

noncomputable def c2NttLayerLeak (buf : Bool) (L : Nat) : LeakTrace 32 :=
  [ .fetch 0x1bc#32 4, .load 0x09f8#32 .W32, .fetch 0x1c0#32 4 ] ++
  ((List.range (2 ^ L)).map (c2NttStartIterLeak buf L)).flatten ++
  [ .fetch 0x214#32 4, .fetch 0x218#32 4, .fetch 0x21c#32 4, .branch (decide (L + 1 < 7)) ]

/-- Exact total secret-independent leakage trace of `do_ntt` (`0x194 → ra`). -/
noncomputable def c2DoNttLeak (buf : Bool) (ra : BitVec 32) : LeakTrace 32 :=
  [ .fetch 0x194#32 2, .store 0x09e4#32 .W32, .fetch 0x196#32 2, .store 0x09f8#32 .W32
  , .fetch 0x198#32 2, .load 0x09f0#32 .W32, .fetch 0x19a#32 2, .load 0x0768#32 .W32
  , .fetch 0x19c#32 4 ] ++
  ((List.range 64).map (c2NttBiasIterLeak buf)).flatten ++
  [ .fetch 0x1ac#32 4, .fetch 0x1b0#32 4, .load 0x0758#32 .W32
  , .fetch 0x1b4#32 2, .fetch 0x1b6#32 2, .fetch 0x1b8#32 4 ] ++
  ((List.range 7).map (c2NttLayerLeak buf)).flatten ++
  [ .fetch 0x220#32 2, .load 0x09e4#32 .W32, .fetch 0x222#32 2, .jalr ra ]

theorem c2DoNttLeak_safe (buf : Bool) (ra : BitVec 32) : C2LeakSafe (c2DoNttLeak buf ra) := by
  have hStackOff : ∀ w < 392, 0x09e0 ≤ (0x09e0#32 + BitVec.ofNat 32 (4 * w)).toNat ∧
      (0x09e0#32 + BitVec.ofNat 32 (4 * w)).toNat < 0x1000 := fun w hw => by
    constructor <;> wnf_omega
  have hBias : ∀ k < 64, C2LeakSafe (c2NttBiasIterLeak buf k) := fun k hk => by
    have ha := hStackOff (polyBufWordOff buf + k) (by cases buf <;> simp [polyBufWordOff] <;> omega)
    exact c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
      (c2LeakSafe_cons trivial
        (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
          (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
            (c2LeakSafe_cons ha
              (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
                (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
                  (c2LeakSafe_cons trivial c2LeakSafe_nil)))))))
  have hJ : ∀ L < 7, ∀ blk < 2 ^ L, ∀ j < 64 / 2 ^ L,
      C2LeakSafe (c2NttJIterLeak buf (64 / 2 ^ L) blk j) := fun L hL blk hblk j hj => by
    have hpow : 2 ^ L * (2 * (64 / 2 ^ L)) = 128 := by
      have : L = 0 ∨ L = 1 ∨ L = 2 ∨ L = 3 ∨ L = 4 ∨ L = 5 ∨ L = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hlt128 : blk * (2 * (64 / 2 ^ L)) + (64 / 2 ^ L) + j < 128 := by
      have h1 : (blk + 1) * (2 * (64 / 2 ^ L)) ≤ 2 ^ L * (2 * (64 / 2 ^ L)) :=
        Nat.mul_le_mul_right _ hblk
      rw [hpow, Nat.add_mul, Nat.one_mul] at h1; omega
    have ha0 := hStackOff (polyBufWordOff buf + blk * (2 * (64 / 2 ^ L)) + j)
      (by cases buf <;> simp [polyBufWordOff] <;> omega)
    have ha1 := hStackOff (polyBufWordOff buf + blk * (2 * (64 / 2 ^ L)) + (64 / 2 ^ L) + j)
      (by cases buf <;> simp [polyBufWordOff] <;> omega)
    exact c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
      (c2LeakSafe_cons trivial
        (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
          (c2LeakSafe_cons trivial
            (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
              (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
                (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
                  (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
                    (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
                      (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
                        (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
                          (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
                            (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
                              (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
                                (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
                                  (c2LeakSafe_cons ha0
                                    (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
                                      (c2LeakSafe_cons ha1
                                        (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
                                          (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
                                            (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
                                              (c2LeakSafe_cons trivial
                                                c2LeakSafe_nil)))))))))))))))))))))
  have hStart : ∀ L < 7, ∀ blk < 2 ^ L,
    C2LeakSafe (c2NttStartIterLeak buf L blk) := fun L hL blk hblk =>
    c2LeakSafe_append (c2LeakSafe_append
      (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
        (c2LeakSafe_cons trivial
          (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
            (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
              (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
                (c2LeakSafe_cons (isCore2PurePc_of_check (by decide)) c2LeakSafe_nil))))))
      (c2LeakSafe_flatten fun l hl => by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hl; exact hJ L hL blk hblk j (List.mem_range.mp hj)))
      (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
        (c2LeakSafe_cons (isCore2PurePc_of_check (by
                                                    decide)) (c2LeakSafe_cons trivial
                                                      c2LeakSafe_nil)))
  have hLayer : ∀ L < 7, C2LeakSafe (c2NttLayerLeak buf L) := fun L hL =>
    c2LeakSafe_append (c2LeakSafe_append (c2LeakSafe_check_events _ (by decide))
      (c2LeakSafe_flatten fun l hl => by
        obtain ⟨blk, hblk, rfl⟩ := List.mem_map.mp hl
        exact hStart L hL blk (List.mem_range.mp hblk)))
      (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
        (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
          (c2LeakSafe_cons (isCore2PurePc_of_check (by
                                                      decide)) (c2LeakSafe_cons trivial
                                                        c2LeakSafe_nil))))
  refine c2LeakSafe_append (c2LeakSafe_append (c2LeakSafe_append (c2LeakSafe_append
    (c2LeakSafe_check_events _ (by decide)) ?_) (c2LeakSafe_check_events _ (by decide))) ?_)
    (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
      (c2LeakSafe_cons trivial
        (c2LeakSafe_cons (isCore2PurePc_of_check (by
                                                    decide)) (c2LeakSafe_cons trivial
                                                      c2LeakSafe_nil))))
  · refine c2LeakSafe_flatten fun l hl => ?_
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hl; exact hBias k (List.mem_range.mp hk)
  · refine c2LeakSafe_flatten fun l hl => ?_
    obtain ⟨L, hL, rfl⟩ := List.mem_map.mp hl; exact hLayer L (List.mem_range.mp hL)

/-- Pure functional SWAR update of one CT NTT block `(blk, lenW)` with Plantard multiplier `zu`. -/
noncomputable def swarNttBlockUpdate (base lenW blk : Nat) (zu : BitVec 32)
    (st : Fin 392 → BitVec 32) : Fin 392 → BitVec 32 := fun i =>
  if base + blk * (2 * lenW) ≤ i.val ∧ i.val < base + blk * (2 * lenW) + lenW then
    let j := i.val - (base + blk * (2 * lenW))
    if hj : base + blk * (2 * lenW) + lenW + j < 392 then
      st i + swarPlantardWord (st ⟨base + blk * (2 * lenW) + lenW + j, hj⟩) zu
    else st i
  else if base + blk * (2 * lenW) + lenW ≤ i.val ∧ i.val < base + blk * (2 * lenW) + 2 * lenW then
    let j := i.val - (base + blk * (2 * lenW) + lenW)
    if hj : base + blk * (2 * lenW) + j < 392 then
      st ⟨base + blk * (2 * lenW) + j, hj⟩ - swarPlantardWord (st i) zu
    else st i
  else st i

/-- Inner `.Lntt_j` loop (`0x1d8 → 0x20c`) via `c2Reach_loop` (`Kraken.tailrec_loop`). -/
theorem c2_ntt_j_loop {regs : RegFile 32} {st : Fin 392 → BitVec 32} {csrs : CsrFile 32}
    {buf : Bool} {lenW blk : Nat} {zu : BitVec 32}
    (hlenPos : 0 < lenW) (hblkFit : blk * (2 * lenW) + 2 * lenW ≤ 128)
    (hx3 : regs.get .x3 = 3329#32) (hx26 : regs.get .x26 = 0xFFFF#32) (hx27 : regs.get .x27 = zu)
    (hx10 : regs.get .x10 = 0x09e0#32 + BitVec.ofNat 32 (4 * (polyBufWordOff buf +
      blk * (2 * lenW))))
    (hx11 : regs.get .x11 = 0x09e0#32 + BitVec.ofNat 32 (4 * (polyBufWordOff buf +
      blk * (2 * lenW) + lenW)))
    (hx7 : regs.get .x7 = 0x09e0#32 + BitVec.ofNat 32 (4 * (polyBufWordOff buf + blk * (2 * lenW) +
      lenW))) :
    let base := polyBufWordOff buf
    ∃ regs',
      C2Reach ⟨⟨regs, mkCore2Mem st, csrs⟩, Int64.ofNat 0x1d8⟩
        ⟨⟨regs', mkCore2Mem (swarNttBlockUpdate base lenW blk zu st), csrs⟩, Int64.ofNat 0x20c⟩
        (((List.range lenW).map (c2NttJIterLeak buf lenW blk)).flatten) ∧
      regs'.get .x11 = 0x09e0#32 + BitVec.ofNat 32 (4 * (base + blk * (2 * lenW) + 2 * lenW)) ∧
      (∀ r : Reg, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 →
        regs'.get r = regs.get r) := by
  let base := polyBufWordOff buf
  have hBaseLe : base + 128 ≤ 392 := by cases buf <;> decide
  let Inv : Nat → MachineState 32 → Prop := fun j ms =>
    ∃ (rf : RegFile 32) (stJ : Fin 392 → BitVec 32),
      ms = ⟨⟨rf, mkCore2Mem stJ, csrs⟩, Int64.ofNat (if j = lenW then 0x20c else 0x1d8)⟩ ∧
      rf.get .x10 = 0x09e0#32 + BitVec.ofNat 32 (4 * (base + blk * (2 * lenW) + j)) ∧
      rf.get .x11 = 0x09e0#32 + BitVec.ofNat 32 (4 * (base + blk * (2 * lenW) + lenW + j)) ∧
      (∀ r : Reg, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 →
        rf.get r = regs.get r) ∧
      (∀ i : Fin 392, stJ i =
        if base + blk * (2 * lenW) ≤ i.val ∧ i.val < base + blk * (2 * lenW) + j then
          swarNttBlockUpdate base lenW blk zu st i
        else if base + blk * (2 * lenW) + lenW ≤ i.val ∧
          i.val < base + blk * (2 * lenW) + lenW + j then
          swarNttBlockUpdate base lenW blk zu st i
        else st i)
  have hInit : Inv 0 ⟨⟨regs, mkCore2Mem st, csrs⟩, Int64.ofNat 0x1d8⟩ := by
    refine ⟨regs, st, by simp [show (0 : Nat) ≠ lenW by omega], by simpa using hx10,
      by simpa using hx11, fun _ _ _ _ _ _ _ => rfl, fun i => by
      simp only [Nat.add_zero, show ¬ (base + blk * (2 * lenW) ≤ i.val ∧
          i.val < base + blk * (2 * lenW)) by omega,
          show ¬ (base + blk * (2 * lenW) + lenW ≤ i.val ∧
          i.val < base + blk * (2 * lenW) + lenW) by omega, ↓reduceIte]⟩
  obtain ⟨sF, hInvF, hLoop⟩ := c2Reach_loop (n := lenW) (Inv := Inv)
    (Δf := c2NttJIterLeak buf lenW blk) hInit fun j hj s hs => by
      rcases hs with ⟨rf, stJ, rfl, h10, h11, hPres, hStJ⟩
      simp only [show j ≠ lenW by omega, ↓reduceIte]
      have h3 : rf.get .x3 = 3329#32 := (hPres .x3 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans hx3
      have h7 : rf.get .x7 = 0x09e0#32 + BitVec.ofNat 32 (4 * (base + blk * (2 * lenW) + lenW)) :=
        (hPres .x7 (by decide) (by decide) (by decide) (by
                                                          decide) (by decide) (by decide)).trans hx7
      have h26 : rf.get .x26 = 0xFFFF#32 := (hPres .x26 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).trans hx26
      have h27 : rf.get .x27 = zu := (hPres .x27 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans hx27
      let i0 : Fin 392 := ⟨base + blk * (2 * lenW) + j, by omega⟩
      let i1 : Fin 392 := ⟨base + blk * (2 * lenW) + lenW + j, by omega⟩
      have hne01 : i0 ≠ i1 := fun h => by
        have := congrArg Fin.val h; dsimp only [i0, i1] at this; omega
      have hst0 : stJ i0 = st i0 := by
        rw [hStJ i0]; dsimp only [i0]
        simp only [show ¬ (base + blk * (2 * lenW) ≤ base + blk * (2 * lenW) + j ∧
          base + blk * (2 * lenW) + j < base + blk * (2 * lenW) + j) by omega,
          show ¬ (base + blk * (2 * lenW) + lenW ≤ base + blk * (2 * lenW) + j ∧
          base + blk * (2 * lenW) + j < base + blk * (2 * lenW) + lenW + j) by omega, ↓reduceIte]
      have hst1 : stJ i1 = st i1 := by
        rw [hStJ i1]; dsimp only [i1]
        simp only [show ¬ (base + blk * (2 * lenW) ≤ base + blk * (2 * lenW) + lenW + j ∧
          base + blk * (2 * lenW) + lenW + j < base + blk * (2 * lenW) + j) by omega,
          show ¬ (base + blk * (2 * lenW) + lenW ≤ base + blk * (2 * lenW) + lenW + j ∧
          base + blk * (2 * lenW) + lenW + j <
            base + blk * (2 * lenW) + lenW + j) by omega, ↓reduceIte]
      let va := st i0; let vb := st i1
      let hi0 := vb.ushiftRight 16; let lo0 := vb &&& 0xFFFF#32
      let vt := swarPlantardWord vb zu
      have a0 := c2_step_lw_stack (regs := rf) (st := stJ) (csrs := csrs) (idx := i0) (by decide)
        (c2_fd 0x1d8 2 ⟨.LW .x12 { base := .x10, offset := .int64 0 }⟩ (by decide))
        (by rw [h10]; simp [i0])
      rw [hst0] at a0; let rf1 := rf.set .x12 va
      have a1 := c2_step_lw_stack (regs := rf1) (st := stJ) (csrs := csrs) (idx := i1) (by decide)
        (c2_fd 0x1da 2 ⟨.LW .x13 { base := .x11, offset := .int64 0 }⟩ (by decide))
        (by rw [RegFile.get_set_of_ne _ (by decide), h11]; simp [i1])
      rw [hst1] at a1; let rf2 := rf1.set .x13 vb
      have a2 := c2_step_imm (d := ⟨rf2, mkCore2Mem stJ, csrs⟩) (rd := .x14) (v := hi0) (by decide)
        (c2_fd 0x1dc 4 ⟨.SRLI .x14 .x13 16⟩ (by decide))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨.x13, 16, rfl, by decide, by
          rw [RegFile.get_set_same _ (by decide)]⟩))))))
      let rf3 := rf2.set .x14 hi0
      have a3 := c2_step_alu3 (d := ⟨rf3, mkCore2Mem stJ, csrs⟩) (rd := .x15) (v := lo0) (by decide)
        (c2_fd 0x1e0 4 ⟨.AND .x15 .x13 .x26⟩ (by decide))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x13, .x26, rfl, by
          dsimp only [rf3, rf2, rf1]
          rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
            RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_of_ne _ (by decide), h26]⟩))))))
      let rf4 := rf3.set .x15 lo0
      have a4 := c2_step_alu3 (d := ⟨rf4, mkCore2Mem stJ,
        csrs⟩) (rd := .x14) (v := hi0 * zu) (by decide)
        (c2_fd 0x1e4 4 ⟨.MUL .x14 .x14 .x27⟩ (by decide))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x14, .x27, rfl, by
          dsimp only [rf4, rf3, rf2, rf1]
          rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
            RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), h27]⟩)))))))))
      let rf5 := rf4.set .x14 (hi0 * zu)
      have a5 := c2_step_alu3 (d := ⟨rf5, mkCore2Mem stJ,
        csrs⟩) (rd := .x15) (v := lo0 * zu) (by decide)
        (c2_fd 0x1e8 4 ⟨.MUL .x15 .x15 .x27⟩ (by decide))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x15, .x27, rfl, by
          dsimp only [rf5, rf4, rf3, rf2, rf1]
          rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
            RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_of_ne _ (by decide), h27]⟩)))))))))
      let rf6 := rf5.set .x15 (lo0 * zu)
      have a6 := c2_step_alu3 (d := ⟨rf6, mkCore2Mem stJ, csrs⟩) (rd := .x14)
        (v := u32Mulhu (hi0 * zu) 3329#32) (by decide)
        (c2_fd 0x1ec 4 ⟨.MULHU .x14 .x14 .x3⟩ (by decide))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨.x14, .x3, rfl, by
          dsimp only [rf6, rf5, rf4, rf3, rf2, rf1]
          rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
            RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), h3]⟩)))))))))
      let rf7 := rf6.set .x14 (u32Mulhu (hi0 * zu) 3329#32)
      have a7 := c2_step_alu3 (d := ⟨rf7, mkCore2Mem stJ, csrs⟩) (rd := .x15)
        (v := u32Mulhu (lo0 * zu) 3329#32) (by decide)
        (c2_fd 0x1f0 4 ⟨.MULHU .x15 .x15 .x3⟩ (by decide))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨.x15, .x3, rfl, by
          dsimp only [rf7, rf6, rf5, rf4, rf3, rf2, rf1]
          rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
            RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_of_ne _ (by decide), h3]⟩)))))))))
      let rf8 := rf7.set .x15 (u32Mulhu (lo0 * zu) 3329#32)
      have a8 := c2_step_imm (d := ⟨rf8, mkCore2Mem stJ, csrs⟩) (rd := .x14)
        (v := u32Mulhu (hi0 * zu) 3329#32 <<< 16) (by decide)
        (c2_fd 0x1f4 2 ⟨.SLLI .x14 .x14 16⟩ (by decide))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x14, 16, rfl, by decide, by
          dsimp only [rf8, rf7]
          rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]⟩))))))
      let rf9 := rf8.set .x14 (u32Mulhu (hi0 * zu) 3329#32 <<< 16)
      have a9 := c2_step_alu3 (d := ⟨rf9, mkCore2Mem stJ, csrs⟩) (rd := .x14) (v := vt) (by decide)
        (c2_fd 0x1f6 2 ⟨.OR .x14 .x14 .x15⟩ (by decide))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x14, .x15, rfl, by
          dsimp only [rf9, rf8, vt, swarPlantardWord, hi0, lo0]
          rw [RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_same _ (by decide)]⟩)))))
      let rf10 := rf9.set .x14 vt
      have hrf10_12 : rf10.get .x12 = va := by
        dsimp only [rf10, rf9, rf8, rf7, rf6, rf5, rf4, rf3, rf2, rf1]
        repeat rw [RegFile.get_set_of_ne _ (by decide)]
        exact RegFile.get_set_same _ (by decide) _
      have a10 := c2_step_alu3 (d := ⟨rf10, mkCore2Mem stJ, csrs⟩) (rd := .x13) (v := va - vt)
        (by decide) (c2_fd 0x1f8 4 ⟨.SUB .x13 .x12 .x14⟩ (by decide))
        (Or.inr (Or.inl ⟨.x12, .x14, rfl, by rw [hrf10_12, RegFile.get_set_same _ (by decide)]⟩))
      let rf11 := rf10.set .x13 (va - vt)
      have a11 := c2_step_alu3 (d := ⟨rf11, mkCore2Mem stJ, csrs⟩) (rd := .x12) (v := va + vt)
        (by decide) (c2_fd 0x1fc 4 ⟨.ADD .x12 .x12 .x14⟩ (by decide))
        (Or.inl ⟨.x12, .x14, rfl, by
          rw [RegFile.get_set_of_ne _ (by decide), hrf10_12,
            RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]⟩)
      let rf12 := rf11.set .x12 (va + vt)
      have hrf12_10 : rf12.get .x10 = 0x09e0#32 + BitVec.ofNat 32 (4 * i0.val) := by
        dsimp only [rf12, rf11, rf10, rf9, rf8, rf7, rf6, rf5, rf4, rf3, rf2, rf1, i0]
        repeat rw [RegFile.get_set_of_ne _ (by decide)]
        exact h10
      have hrf12_11 : rf12.get .x11 = 0x09e0#32 + BitVec.ofNat 32 (4 * i1.val) := by
        dsimp only [rf12, rf11, rf10, rf9, rf8, rf7, rf6, rf5, rf4, rf3, rf2, rf1, i1]
        repeat rw [RegFile.get_set_of_ne _ (by decide)]
        exact h11
      have a12 := c2_step_sw_stack (regs := rf12) (st := stJ) (csrs := csrs) (idx := i0) (by decide)
        (c2_fd 0x200 2 ⟨.SW .x12 { base := .x10, offset := .int64 0 }⟩ (by decide))
        (by rw [hrf12_10]; simp)
      rw [RegFile.get_set_same _ (by decide)] at a12
      let stJ1 := c2StackSet stJ i0 (va + vt)
      have a13 := c2_step_sw_stack (regs := rf12) (st := stJ1) (csrs := csrs) (idx :=
        i1) (by decide)
        (c2_fd 0x202 2 ⟨.SW .x13 { base := .x11, offset := .int64 0 }⟩ (by decide))
        (by rw [hrf12_11]; simp)
      rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)] at a13
      let stJ2 := c2StackSet stJ1 i1 (va - vt)
      let n10 : BitVec 32 := 0x09e0#32 + BitVec.ofNat 32 (4 * (base + blk * (2 * lenW) + (j + 1)))
      let n11 : BitVec 32 := 0x09e0#32 + BitVec.ofNat 32 (4 * (base + blk * (2 * lenW) + lenW +
        (j + 1)))
      have a14 := c2_step_imm (d := ⟨rf12, mkCore2Mem stJ2,
        csrs⟩) (rd := .x10) (v := n10) (by decide)
        (c2_fd 0x204 2 ⟨.ADDI .x10 .x10 (.int64 4)⟩ (by decide))
        (Or.inl ⟨.x10, 4, rfl, by rw [hrf12_10]; dsimp only [i0, n10]; wnf_omega⟩)
      let rf13 := rf12.set .x10 n10
      have a15 := c2_step_imm (d := ⟨rf13, mkCore2Mem stJ2,
        csrs⟩) (rd := .x11) (v := n11) (by decide)
        (c2_fd 0x206 2 ⟨.ADDI .x11 .x11 (.int64 4)⟩ (by decide))
        (Or.inl ⟨.x11, 4, rfl, by
          rw [RegFile.get_set_of_ne _ (by decide), hrf12_11]; dsimp only [i1, n11]; wnf_omega⟩)
      let rf14 := rf13.set .x11 n11
      have hrf14_7 : rf14.get .x7 = 0x09e0#32 + BitVec.ofNat 32 (4 * (base + blk * (2 * lenW) +
        lenW)) := by
        dsimp only [rf14, rf13, rf12, rf11, rf10, rf9, rf8, rf7, rf6, rf5, rf4, rf3, rf2, rf1]
        repeat rw [RegFile.get_set_of_ne _ (by decide)]
        exact h7
      have hbne : (rf14.get .x10 != rf14.get .x7) = decide (j + 1 ≠ lenW) := by
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide), hrf14_7]
        dsimp only [n10]
        by_cases he : j + 1 = lenW
        · rw [he]; simp only [ne_eq, not_true_eq_false, decide_false, bne_self_eq_false]
        · have hne : (0x09e0#32 + BitVec.ofNat 32 (4 * (base + blk * (2 * lenW) + (j + 1)))) ≠
              0x09e0#32 + BitVec.ofNat 32 (4 * (base + blk * (2 * lenW) + lenW)) := by
            intro heq; have h1 := congrArg BitVec.toNat heq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1; omega
          simp [hne, he]
      have a16 := c2_step_branch (d := ⟨rf14, mkCore2Mem stJ2, csrs⟩) (tgt := 0x1d8)
        (taken := decide (j + 1 ≠ lenW)) (by decide) (by decide) (by decide)
        (c2_fd 0x208 4 ⟨.BNE .x10 .x7 (.int64 (-48))⟩ (by decide))
        (Or.inr (Or.inl ⟨.x10, .x7, rfl, hbne⟩)) (by decide)
      have hPcIf : (if decide (j + 1 ≠ lenW) = true then 0x1d8 else 0x208 + 4) =
          if j + 1 = lenW then 0x20c else 0x1d8 := by by_cases h : j + 1 = lenW <;> simp [h]
      rw [hPcIf] at a16
      refine ⟨_, ⟨rf14, stJ2, rfl, by rw [RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_same _ (by decide)], RegFile.get_set_same _ (by decide) _, ?_, ?_⟩, ?_⟩
      · intro r h10r h11r h12r h13r h14r h15r
        dsimp only [rf14, rf13, rf12, rf11, rf10, rf9, rf8, rf7, rf6, rf5, rf4, rf3, rf2, rf1]
        rw [RegFile.get_set_of_ne _ h11r.symm, RegFile.get_set_of_ne _ h10r.symm,
          RegFile.get_set_of_ne _ h12r.symm, RegFile.get_set_of_ne _ h13r.symm,
          RegFile.get_set_of_ne _ h14r.symm, RegFile.get_set_of_ne _ h14r.symm,
          RegFile.get_set_of_ne _ h15r.symm, RegFile.get_set_of_ne _ h14r.symm,
          RegFile.get_set_of_ne _ h15r.symm, RegFile.get_set_of_ne _ h14r.symm,
          RegFile.get_set_of_ne _ h15r.symm, RegFile.get_set_of_ne _ h14r.symm,
          RegFile.get_set_of_ne _ h13r.symm, RegFile.get_set_of_ne _ h12r.symm]
        exact hPres r h10r h11r h12r h13r h14r h15r
      · intro i; dsimp only [stJ2, stJ1]
        by_cases hi1 : i = i1
        · subst hi1; rw [c2StackSet_same]
          simp only [i1, show ¬ (base + blk * (2 * lenW) ≤ base + blk * (2 * lenW) + lenW + j ∧
            base + blk * (2 * lenW) + lenW + j < base + blk * (2 * lenW) + (j + 1)) by omega,
            show base + blk * (2 * lenW) + lenW ≤ base + blk * (2 * lenW) + lenW + j ∧
            base + blk * (2 * lenW) + lenW + j < base + blk * (2 * lenW) + lenW + (j + 1) by omega,
            ↓reduceIte, swarNttBlockUpdate,
            show ¬ (base + blk * (2 * lenW) ≤ base + blk * (2 * lenW) + lenW + j ∧
            base + blk * (2 * lenW) + lenW + j < base + blk * (2 * lenW) + lenW) by omega,
            show base + blk * (2 * lenW) + lenW ≤ base + blk * (2 * lenW) + lenW + j ∧
            base + blk * (2 * lenW) + lenW + j < base + blk * (2 * lenW) + 2 * lenW by omega]
          have hsub : base + blk * (2 * lenW) + lenW + j - (base + blk * (2 * lenW) + lenW) = j :=
            by omega
          simp only [hsub, show base + blk * (2 * lenW) + j < 392 by omega, ↓reduceDIte]; rfl
        · rw [c2StackSet_ne _ hi1]
          by_cases hi0 : i = i0
          · subst hi0; rw [c2StackSet_same]
            simp only [i0, show base + blk * (2 * lenW) ≤ base + blk * (2 * lenW) + j ∧
              base + blk * (2 * lenW) + j < base + blk * (2 * lenW) + (j + 1) by omega,
              swarNttBlockUpdate,
              show base + blk * (2 * lenW) ≤ base + blk * (2 * lenW) + j ∧
              base + blk * (2 * lenW) + j < base + blk * (2 * lenW) + lenW by omega]
            have hsub : base + blk * (2 * lenW) + j - (base + blk * (2 * lenW)) = j := by omega
            simp only [hsub, show base + blk * (2 * lenW) + lenW + j <
              392 by omega, ↓reduceDIte]; rfl
          · rw [c2StackSet_ne _ hi0, hStJ i]
            have hne0 : i.val ≠ base + blk * (2 * lenW) + j := fun h => hi0 (Fin.ext h)
            have hne1 : i.val ≠ base + blk * (2 * lenW) + lenW + j := fun h => hi1 (Fin.ext h)
            by_cases hc1 : base + blk * (2 * lenW) ≤ i.val ∧ i.val < base + blk * (2 * lenW) + j
            · simp [hc1, show i.val < base + blk * (2 * lenW) + (j + 1) by omega]
            · by_cases hc2 : base + blk * (2 * lenW) + lenW ≤ i.val ∧
                i.val < base + blk * (2 * lenW) + lenW + j
              · simp [hc1, hc2, show ¬ (base + blk * (2 * lenW) ≤ i.val ∧
                  i.val < base + blk * (2 * lenW) + (j + 1)) by omega,
                  show i.val < base + blk * (2 * lenW) + lenW + (j + 1) by omega]
              · simp [hc1, hc2, show ¬ (base + blk * (2 * lenW) ≤ i.val ∧
                  i.val < base + blk * (2 * lenW) + (j + 1)) by omega,
                  show ¬ (base + blk * (2 * lenW) + lenW ≤ i.val ∧
                    i.val < base + blk * (2 * lenW) + lenW + (j + 1)) by omega]
      · simpa [c2NttJIterLeak, i0, i1, List.append_assoc] using
          (((((((((((((((a0.trans a1).trans a2).trans a3).trans a4).trans a5).trans a6).trans
            a7).trans a8).trans a9).trans a10).trans a11).trans a12).trans a13).trans
            a14).trans a15).trans a16
  rcases hInvF with ⟨rfF, stF, rfl, _, h11F, hPresF, hStF⟩
  simp only [↓reduceIte] at hLoop
  have hstEq : stF = swarNttBlockUpdate base lenW blk zu st := by
    funext i; rw [hStF i]
    by_cases h1 : base + blk * (2 * lenW) ≤ i.val ∧ i.val < base + blk * (2 * lenW) + lenW
    · simp [h1]
    · by_cases h2 : base + blk * (2 * lenW) + lenW ≤ i.val ∧
        i.val < base + blk * (2 * lenW) + lenW + lenW
      · simp [h1, h2]
      · simp only [h1, h2, ↓reduceIte, swarNttBlockUpdate,
          show ¬ (base + blk * (2 * lenW) + lenW ≤ i.val ∧
            i.val < base + blk * (2 * lenW) + 2 * lenW) by omega]
  subst hstEq
  refine ⟨rfF, hLoop, by simpa [show lenW + lenW = 2 * lenW by omega, Nat.add_assoc] using h11F,
                           hPresF⟩

/-- Functional SWAR update of an entire CT NTT layer `L < 7` (`step = 2^L`, `lenW = 64 / 2^L`)
on buffer `buf`. -/
noncomputable def swarNttLayerUpdate (buf : Bool) (L : Nat) (st : Fin 392 → BitVec 32) :
    Fin 392 → BitVec 32 :=
  let base := polyBufWordOff buf
  let step := 2 ^ L
  let lenW := 64 / step
  (List.range step).foldl (fun acc blk =>
    let zu := BitVec.ofNat 32 ((core2ZetaU16 (step + blk) * mlkemQInv32) % 2 ^ 32)
    swarNttBlockUpdate base lenW blk zu acc) st

/-- Algebraic soundness of one SWAR CT NTT layer `L < 7`: preserves bounds
`[7q - (L+1)*(q-1), 7q + 3332 + (L+1)*(q-1)]` and matches `nttLayer` mod `3329`. -/
theorem swarNttLayerUpdate_sound (buf : Bool) (L : Nat) (hL : L < 7)
    (st : Fin 392 → BitVec 32)
    (hBndA : ∀ (i : Nat) (hi : i < 128),
      let w := st ⟨polyBufWordOff buf + i, by cases buf <;> simp only [polyBufWordOff,
                                                Bool.false_eq_true, ↓reduceIte] <;> omega⟩
      (L = 0 → i < 64 → 7 * mlkemQ ≤ swarLo16 w.toNat ∧ swarLo16 w.toNat ≤ 7 * mlkemQ + 3332 ∧
        7 * mlkemQ ≤ swarHi16 w.toNat ∧ swarHi16 w.toNat ≤ 7 * mlkemQ + 3332) ∧
      (0 < L → 7 * mlkemQ - L * (mlkemQ - 1) ≤ swarLo16 w.toNat ∧
        swarLo16 w.toNat ≤ 7 * mlkemQ + 3332 + L * (mlkemQ - 1) ∧
        7 * mlkemQ - L * (mlkemQ - 1) ≤ swarHi16 w.toNat ∧
        swarHi16 w.toNat ≤ 7 * mlkemQ + 3332 + L * (mlkemQ - 1))) :
    let st' := swarNttLayerUpdate buf L st
    (∀ i : Fin 392, ¬ (polyBufWordOff buf ≤ i.val ∧ i.val < polyBufWordOff buf + 128) →
      st' i = st i) ∧
    (∀ (i : Nat) (hi : i < 128),
      let w := st' ⟨polyBufWordOff buf + i, by cases buf <;> simp only [polyBufWordOff,
                                                 Bool.false_eq_true, ↓reduceIte] <;> omega⟩
      7 * mlkemQ - (L + 1) * (mlkemQ - 1) ≤ swarLo16 w.toNat ∧
      swarLo16 w.toNat ≤ 7 * mlkemQ + 3332 + (L + 1) * (mlkemQ - 1) ∧
      7 * mlkemQ - (L + 1) * (mlkemQ - 1) ≤ swarHi16 w.toNat ∧
      swarHi16 w.toNat ≤ 7 * mlkemQ + 3332 + (L + 1) * (mlkemQ - 1)) ∧
    PolyModEq (c2Poly st' buf) (nttLayer (c2Poly st buf) (2 ^ L) (128 / 2 ^ L)) := by
  let base := polyBufWordOff buf
  let step := 2 ^ L
  let lenW := 64 / step
  have hLcases : L = 0 ∨ L = 1 ∨ L = 2 ∨ L = 3 ∨ L = 4 ∨ L = 5 ∨ L = 6 := by omega
  have hStepLen : step * (2 * lenW) = 128 ∧ 0 < lenW ∧ 128 / step = 2 * lenW := by
    dsimp only [step, lenW]; rcases hLcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hBaseLe : base + 128 ≤ 392 := by cases buf <;> decide
  have hBlkBound : ∀ blk < step, blk * (2 * lenW) + 2 * lenW ≤ 128 := fun blk hblk => by
    have h1 : (blk + 1) * (2 * lenW) ≤ step * (2 * lenW) := Nat.mul_le_mul_right _ hblk
    rw [hStepLen.1, Nat.add_mul, Nat.one_mul] at h1; exact h1
  let foldM : Nat → Fin 392 → BitVec 32 := fun m =>
    (List.range m).foldl (fun acc blk =>
      let zu := BitVec.ofNat 32 ((core2ZetaU16 (step + blk) * mlkemQInv32) % 2 ^ 32)
      swarNttBlockUpdate base lenW blk zu acc) st
  have hFold : ∀ (m : Nat) (hm : m ≤ step),
      (∀ i : Fin 392, ¬ (base ≤ i.val ∧ i.val < base + m * (2 * lenW)) → foldM m i = st i) ∧
      (∀ (blk : Nat) (hblk : blk < m) (j : Nat) (hj : j < lenW),
        let i0 : Fin 392 := ⟨base + blk * (2 * lenW) + j, by have := hBlkBound blk (by omega)
                                                             omega⟩
        let i1 : Fin 392 := ⟨base + blk * (2 * lenW) + lenW + j,
          by have := hBlkBound blk (by omega); omega⟩
        let zu := BitVec.ofNat 32 ((core2ZetaU16 (step + blk) * mlkemQInv32) % 2 ^ 32)
        foldM m i0 = st i0 + swarPlantardWord (st i1) zu ∧
        foldM m i1 = st i0 - swarPlantardWord (st i1) zu) := by
    intro m hm
    induction m with
    | zero => exact ⟨fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ r ih =>
      obtain ⟨hOut, hIn⟩ := ih (by omega)
      have hStepEq : foldM (r + 1) =
          swarNttBlockUpdate base lenW r
            (BitVec.ofNat 32 ((core2ZetaU16 (step + r) * mlkemQInv32) % 2 ^ 32)) (foldM r) := by
        dsimp only [foldM]; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hStepEq]
      refine ⟨fun i hi => ?_, fun blk hblk j hj => ?_⟩
      · have hnotR : ¬ (base + r * (2 * lenW) ≤ i.val ∧ i.val < base + r * (2 * lenW) + lenW) ∧
            ¬ (base + r * (2 * lenW) + lenW ≤ i.val ∧ i.val < base + r * (2 * lenW) + 2 * lenW) :=
              by
          rw [Nat.add_mul, Nat.one_mul] at hi; omega
        simp only [swarNttBlockUpdate, hnotR.1, hnotR.2, ↓reduceIte]
        exact hOut i (by rw [Nat.add_mul, Nat.one_mul] at hi; omega)
      · by_cases hlt : blk < r
        · have hnotR0 : ¬ (base + r * (2 * lenW) ≤ base + blk * (2 * lenW) + j ∧
              base + blk * (2 * lenW) + j < base + r * (2 * lenW) + lenW) ∧
              ¬ (base + r * (2 * lenW) + lenW ≤ base + blk * (2 * lenW) + j ∧
              base + blk * (2 * lenW) + j < base + r * (2 * lenW) + 2 * lenW) := by
            have : (blk + 1) * (2 * lenW) ≤ r * (2 * lenW) := Nat.mul_le_mul_right _ hlt
            rw [Nat.add_mul, Nat.one_mul] at this; omega
          have hnotR1 : ¬ (base + r * (2 * lenW) ≤ base + blk * (2 * lenW) + lenW + j ∧
              base + blk * (2 * lenW) + lenW + j < base + r * (2 * lenW) + lenW) ∧
              ¬ (base + r * (2 * lenW) + lenW ≤ base + blk * (2 * lenW) + lenW + j ∧
              base + blk * (2 * lenW) + lenW + j < base + r * (2 * lenW) + 2 * lenW) := by
            have : (blk + 1) * (2 * lenW) ≤ r * (2 * lenW) := Nat.mul_le_mul_right _ hlt
            rw [Nat.add_mul, Nat.one_mul] at this; omega
          dsimp only
          simp only [swarNttBlockUpdate, hnotR0.1, hnotR0.2, hnotR1.1, hnotR1.2, ↓reduceIte]
          exact hIn blk hlt j hj
        · have hreq : blk = r := by omega
          subst hreq; dsimp only
          have hfit : base + blk * (2 * lenW) + 2 * lenW ≤ 392 := by
            have := hBlkBound blk (by omega); omega
          have h0st : foldM blk ⟨base + blk * (2 * lenW) + j, by omega⟩ =
              st ⟨base + blk * (2 * lenW) + j, by omega⟩ :=
            hOut ⟨base + blk * (2 * lenW) + j, by omega⟩ (by dsimp only; omega)
          have h1st : foldM blk ⟨base + blk * (2 * lenW) + lenW + j, by omega⟩ =
              st ⟨base + blk * (2 * lenW) + lenW + j, by omega⟩ :=
            hOut ⟨base + blk * (2 * lenW) + lenW + j, by omega⟩ (by dsimp only; omega)
          refine ⟨?_, ?_⟩
          · unfold swarNttBlockUpdate
            rw [ite_eq_left (by show base + blk * (2 * lenW) ≤ base + blk * (2 * lenW) + j ∧
                base + blk * (2 * lenW) + j < base + blk * (2 * lenW) + lenW; omega)]
            dsimp only
            rw [dite_eq_left (by omega)]
            have h1eq : (⟨base + blk * (2 * lenW) + lenW +
                (base + blk * (2 * lenW) + j - (base + blk * (2 * lenW))), by omega⟩ : Fin 392) =
                ⟨base + blk * (2 * lenW) + lenW + j, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [h1eq, h0st, h1st]
          · unfold swarNttBlockUpdate
            rw [ite_eq_right (by show ¬ (base + blk * (2 * lenW) ≤
                                   base + blk * (2 * lenW) + lenW + j ∧
                base + blk * (2 * lenW) + lenW + j < base + blk * (2 * lenW) + lenW); omega),
              ite_eq_left (by show base + blk * (2 * lenW) + lenW ≤
                                base + blk * (2 * lenW) + lenW + j ∧
                base + blk * (2 * lenW) + lenW + j < base + blk * (2 * lenW) + 2 * lenW; omega)]
            dsimp only
            rw [dite_eq_left (by omega)]
            have h0eq : (⟨base + blk * (2 * lenW) +
                (base + blk * (2 * lenW) + lenW + j - (base + blk * (2 * lenW) + lenW)),
                  by omega⟩ : Fin 392) =
                ⟨base + blk * (2 * lenW) + j, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [h0eq, h0st, h1st]
  obtain ⟨hOutF, hInF⟩ := hFold step (Nat.le_refl step)
  have hSwarEq : swarNttLayerUpdate buf L st = foldM step := rfl
  rw [hSwarEq]
  have hBndStep : ∀ (blk : Nat) (hblk : blk < step) (j : Nat) (hj : j < lenW),
      let i0 : Fin 392 := ⟨base + blk * (2 * lenW) + j, by have := hBlkBound blk hblk; omega⟩
      let i1 : Fin 392 := ⟨base + blk * (2 * lenW) + lenW + j, by have := hBlkBound blk hblk; omega⟩
      let w0 := st i0; let w1 := st i1
      let r := nttRoot (step + blk)
      let p0 := foldM step i0; let p1 := foldM step i1
      (7 * mlkemQ - (L + 1) * (mlkemQ - 1) ≤ swarLo16 p0.toNat ∧
       swarLo16 p0.toNat ≤ 7 * mlkemQ + 3332 + (L + 1) * (mlkemQ - 1) ∧
       7 * mlkemQ - (L + 1) * (mlkemQ - 1) ≤ swarHi16 p0.toNat ∧
       swarHi16 p0.toNat ≤ 7 * mlkemQ + 3332 + (L + 1) * (mlkemQ - 1) ∧
       7 * mlkemQ - (L + 1) * (mlkemQ - 1) ≤ swarLo16 p1.toNat ∧
       swarLo16 p1.toNat ≤ 7 * mlkemQ + 3332 + (L + 1) * (mlkemQ - 1) ∧
       7 * mlkemQ - (L + 1) * (mlkemQ - 1) ≤ swarHi16 p1.toNat ∧
       swarHi16 p1.toNat ≤ 7 * mlkemQ + 3332 + (L + 1) * (mlkemQ - 1)) ∧
      (swarLo16 p0.toNat % mlkemQ = (swarLo16 w0.toNat + r * swarLo16 w1.toNat) % mlkemQ ∧
       swarHi16 p0.toNat % mlkemQ = (swarHi16 w0.toNat + r * swarHi16 w1.toNat) % mlkemQ ∧
       swarLo16 p1.toNat % mlkemQ = (swarLo16 w0.toNat + mlkemQ -
         (r * swarLo16 w1.toNat) % mlkemQ) % mlkemQ ∧
       swarHi16 p1.toNat % mlkemQ = (swarHi16 w0.toNat + mlkemQ -
         (r * swarHi16 w1.toNat) % mlkemQ) % mlkemQ) := by
    intro blk hblk j hj
    dsimp only
    have hbb := hBlkBound blk hblk
    have ⟨hp0, hp1⟩ := hInF blk hblk j hj
    have hkLt : step + blk < 128 := by
      dsimp only [step]; rcases hLcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hzu : (core2ZetaU16 (step + blk) * mlkemQInv32) % 2 ^ 32 =
        makePlantardZu mlkemQ mlkemQInv32 (nttRoot (step + blk)) :=
      core2Zeta_mul_qInv32 ⟨step + blk, hkLt⟩
    have hpt := swarPlantardWord_exact
      (st ⟨base + blk * (2 * lenW) + lenW + j, by omega⟩) (nttRoot (step + blk))
    rw [hzu] at hp0 hp1
    have hidx0Lt : blk * (2 * lenW) + j < 128 := by omega
    have haBnd : 7 * mlkemQ - L * (mlkemQ - 1) ≤ swarLo16 (st ⟨base + blk * (2 * lenW) + j,
      by omega⟩).toNat ∧
        swarLo16 (st ⟨base + blk * (2 * lenW) + j,
          by omega⟩).toNat ≤ 7 * mlkemQ + 3332 + L * (mlkemQ - 1) ∧
        7 * mlkemQ - L * (mlkemQ - 1) ≤ swarHi16 (st ⟨base + blk * (2 * lenW) + j,
          by omega⟩).toNat ∧
        swarHi16 (st ⟨base + blk * (2 * lenW) + j,
          by omega⟩).toNat ≤ 7 * mlkemQ + 3332 + L * (mlkemQ - 1) := by
      have hb := hBndA (blk * (2 * lenW) + j) hidx0Lt
      by_cases hL0 : L = 0
      · subst hL0; have hblk0 : blk = 0 := by dsimp only [step] at hblk; omega
        subst hblk0; have h64 : 0 * (2 * lenW) + j < 64 := by dsimp only [lenW, step] at hj ⊢; omega
        simpa [Nat.zero_mul, Nat.sub_zero, Nat.add_zero] using hb.1 rfl h64
      · simpa [base, Nat.add_assoc] using hb.2 (by omega)
    have h7b := swar16_ct_ntt_7layer_bounds mlkemQ 3332 L (by decide) (by omega) (by decide)
    have hStepLo := swar16_ct_step_bounds mlkemQ (7 * mlkemQ - L * (mlkemQ - 1))
      (7 * mlkemQ + 3332 + L * (mlkemQ - 1)) _ _ (h7b.2.2 hL) haBnd.1 haBnd.2.1 hpt.2.2.1
    have hStepHi := swar16_ct_step_bounds mlkemQ (7 * mlkemQ - L * (mlkemQ - 1))
      (7 * mlkemQ + 3332 + L * (mlkemQ - 1)) _ _ (h7b.2.2 hL) haBnd.2.2.1 haBnd.2.2.2 hpt.2.2.2
    have hAdd := swar_bv32_add_lanes (st ⟨base + blk * (2 * lenW) + j, by omega⟩)
      (swarPlantardWord (st ⟨base + blk * (2 * lenW) + lenW + j, by omega⟩)
        (BitVec.ofNat 32 (makePlantardZu mlkemQ mlkemQInv32 (nttRoot (step + blk)))))
      (by have h7n := swar16_ct_ntt_7layer_bounds mlkemQ 3332 (L +
            1) (by decide) (by omega) (by decide)
          have hmul : (L + 1) * (mlkemQ - 1) = L * (mlkemQ - 1) + (mlkemQ - 1) := by
            rw [Nat.add_mul, Nat.one_mul]
          dsimp only [mlkemQ] at *; omega)
      (by have h7n := swar16_ct_ntt_7layer_bounds mlkemQ 3332 (L +
            1) (by decide) (by omega) (by decide)
          have hmul : (L + 1) * (mlkemQ - 1) = L * (mlkemQ - 1) + (mlkemQ - 1) := by
            rw [Nat.add_mul, Nat.one_mul]
          dsimp only [mlkemQ] at *; omega)
    have hSub := swar_bv32_sub_lanes (st ⟨base + blk * (2 * lenW) + j, by omega⟩)
      (swarPlantardWord (st ⟨base + blk * (2 * lenW) + lenW + j, by omega⟩)
        (BitVec.ofNat 32 (makePlantardZu mlkemQ mlkemQInv32 (nttRoot (step + blk)))))
      hStepLo.2.2.2.2 hStepHi.2.2.2.2
    have hStepLo' := hStepLo; have hStepHi' := hStepHi
    rw [hp0, hp1, hAdd.1, hAdd.2, hSub.1, hSub.2]
    have hmul : (L + 1) * (mlkemQ - 1) = L * (mlkemQ - 1) + (mlkemQ - 1) := by
      rw [Nat.add_mul, Nat.one_mul]
    refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
      ⟨?_, ?_, ?_, ?_⟩⟩
    · rw [hpt.1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.mul_comm (nttRoot _)]
    · rw [hpt.2.1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.mul_comm (nttRoot _)]
    · rw [hpt.1, Nat.mul_comm _ (nttRoot _)]
      exact ct_butterfly_sub_mod_eq _ _ _ (by rw [Nat.mul_comm, ← hpt.1]; exact hStepLo'.2.2.2.2)
    · rw [hpt.2.1, Nat.mul_comm _ (nttRoot _)]
      exact ct_butterfly_sub_mod_eq _ _ _ (by rw [Nat.mul_comm, ← hpt.2.1]; exact hStepHi'.2.2.2.2)
  refine ⟨fun i hi => hOutF i (by rw [hStepLen.1]; exact hi), fun i hi => ?_, fun idx hidx => ?_⟩
  · have hblk : i / (2 * lenW) < step := by
      apply Nat.div_lt_of_lt_mul; rw [Nat.mul_comm, hStepLen.1]; exact hi
    have hdm : i / (2 * lenW) * (2 * lenW) + i % (2 * lenW) = i := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod i (2 * lenW)
    by_cases hlo : i % (2 * lenW) < lenW
    · have hb := (hBndStep (i / (2 * lenW)) hblk (i % (2 * lenW)) hlo).1
      have hidxEq : (⟨base + i / (2 * lenW) * (2 * lenW) + i % (2 * lenW),
          by have := hBlkBound (i / (2 * lenW)) hblk; omega⟩ : Fin 392) =
          ⟨polyBufWordOff buf + i, by cases buf <;> simp only [polyBufWordOff, Bool.false_eq_true,
                                        ↓reduceIte] <;> omega⟩ :=
        Fin.ext (by dsimp only [base]; omega)
      dsimp only at hb ⊢
      rw [hidxEq] at hb
      exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1⟩
    · have hj : i % (2 * lenW) - lenW < lenW := by
        have := Nat.mod_lt i (show 0 < 2 * lenW by omega); omega
      have hb := (hBndStep (i / (2 * lenW)) hblk (i % (2 * lenW) - lenW) hj).1
      have hidxEq : (⟨base + i / (2 * lenW) * (2 * lenW) + lenW + (i % (2 * lenW) - lenW),
          by have := hBlkBound (i / (2 * lenW)) hblk; omega⟩ : Fin 392) =
          ⟨polyBufWordOff buf + i, by cases buf <;> simp only [polyBufWordOff, Bool.false_eq_true,
                                        ↓reduceIte] <;> omega⟩ :=
        Fin.ext (by dsimp only [base]; omega)
      dsimp only at hb ⊢
      rw [hidxEq] at hb
      exact hb.2.2.2.2
  · have hwIdx : idx / 2 < 128 := by dsimp only [mlkemN] at hidx; omega
    have hblk : (idx / 2) / (2 * lenW) < step := by
      apply Nat.div_lt_of_lt_mul; rw [Nat.mul_comm, hStepLen.1]; exact hwIdx
    have hblkEq : idx / (2 * (128 / step)) = (idx / 2) / (2 * lenW) := by
      rw [hStepLen.2.2, Nat.div_div_eq_div_mul]
    have hposEq : idx % (2 * (128 / step)) = 2 * ((idx / 2) % (2 * lenW)) + idx % 2 := by
      rw [hStepLen.2.2]
      have h1 := Nat.div_add_mod idx 2
      have h2 := Nat.div_add_mod (idx / 2) (2 * lenW)
      have h3 : idx = 2 * (2 * lenW) * ((idx / 2) / (2 * lenW)) +
          (2 * ((idx / 2) % (2 * lenW)) + idx % 2) := by
        rw [Nat.mul_assoc]; omega
      have hlt4 : 2 * ((idx / 2) % (2 * lenW)) + idx % 2 < 2 * (2 * lenW) := by
        have := Nat.mod_lt (idx / 2) (show 0 < 2 * lenW by omega); omega
      conv => lhs; rw [h3]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt4]
    have hdm : (idx / 2) / (2 * lenW) * (2 * lenW) + (idx / 2) % (2 * lenW) = idx / 2 := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod (idx / 2) (2 * lenW)
    unfold nttLayer
    conv => rhs; rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidx]
    dsimp only [Option.map_some, Option.getD_some, c2Poly]
    rw [polyOfWords128_getD _ hidx, c2PolyWords_getD _ buf hwIdx, hblkEq, hposEq, hStepLen.2.2]
    by_cases hlo : (idx / 2) % (2 * lenW) < lenW
    · have hposLt : 2 * ((idx / 2) % (2 * lenW)) + idx % 2 < 2 * lenW := by omega
      simp only [hposLt, ↓reduceIte]
      have hm := (hBndStep ((idx / 2) / (2 * lenW)) hblk ((idx / 2) % (2 * lenW)) hlo).2
      have hidx2 : idx + 2 * lenW < mlkemN := by
        have := hBlkBound ((idx / 2) / (2 * lenW)) hblk; dsimp only [mlkemN]; omega
      rw [polyOfWords128_getD _ hidx, polyOfWords128_getD _ hidx2,
        c2PolyWords_getD _ buf hwIdx,
        c2PolyWords_getD _ buf (show (idx + 2 * lenW) / 2 < 128 by dsimp only [mlkemN] at hidx2
                                                                   omega)]
      dsimp only
      have hmod2 : (idx + 2 * lenW) % 2 = idx % 2 := by omega
      have heq0 : base + (idx / 2) / (2 * lenW) * (2 * lenW) + (idx / 2) % (2 * lenW) =
          polyBufWordOff buf + idx / 2 := by omega
      have heq1 : base + (idx / 2) / (2 * lenW) * (2 * lenW) + lenW + (idx / 2) % (2 * lenW) =
          polyBufWordOff buf + (idx + 2 * lenW) / 2 := by
        rw [show (idx + 2 * lenW) / 2 = idx / 2 + lenW by omega]; omega
      rw [hmod2, Nat.mod_mod]
      by_cases he : idx % 2 = 0
      · simp only [he, ↓reduceIte]; simpa [heq0, heq1] using hm.1
      · simp only [he, ↓reduceIte]; simpa [heq0, heq1] using hm.2.1
    · have hposGe : ¬ (2 * ((idx / 2) % (2 * lenW)) + idx % 2 < 2 * lenW) := by omega
      simp only [hposGe, ↓reduceIte]
      have hj : (idx / 2) % (2 * lenW) - lenW < lenW := by
        have := Nat.mod_lt (idx / 2) (show 0 < 2 * lenW by omega); omega
      have hm := (hBndStep ((idx / 2) / (2 * lenW)) hblk ((idx / 2) % (2 * lenW) - lenW) hj).2
      have hidx2 : idx - 2 * lenW < mlkemN := by dsimp only [mlkemN] at hidx ⊢; omega
      rw [polyOfWords128_getD _ hidx, polyOfWords128_getD _ hidx2,
        c2PolyWords_getD _ buf hwIdx, c2PolyWords_getD _ buf (show (idx - 2 * lenW) / 2 <
          128 by omega)]
      dsimp only
      have hmod2 : (idx - 2 * lenW) % 2 = idx % 2 := by omega
      have heq0 : base + (idx / 2) / (2 * lenW) * (2 * lenW) + ((idx / 2) % (2 * lenW) - lenW) =
          polyBufWordOff buf + (idx - 2 * lenW) / 2 := by omega
      have heq1 : base + (idx / 2) / (2 * lenW) * (2 * lenW) + lenW + ((idx / 2) % (2 * lenW) -
        lenW) =
          polyBufWordOff buf + idx / 2 := by omega
      rw [hmod2, Nat.mod_mod]
      by_cases he : idx % 2 = 0
      · simp only [he, ↓reduceIte]; simpa [heq0, heq1] using hm.2.2.1
      · simp only [he, ↓reduceIte]; simpa [heq0, heq1] using hm.2.2.2

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p
