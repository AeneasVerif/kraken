/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0ProofKit
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0CryptoSymV2
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519Tier1MemProof
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519CombohashBase
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519DecompressHelpers
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519VerifyRawPrepMath

/-!
# Bao1x Boot0 `verify_raw` Memory, Layout, & M0 MMIO Primitives
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519VerifyRawPrepMemBase`)

Strictly `<= std3` (`[propext, Classical.choice, Quot.sound]`), zero-`sorry`, zero-`native_decide`,
zero-`bv_decide` building blocks for `VerifyingKey::verify_raw` Segment A
(`0x6001_2cfe..0x6001_311a`):
1. `Bao1xMmioMemLayout`-preserving `CryptoSymV2` stepper (`cryptoSymTraceV2W_sound`,
   `symV2W_ckpt`, `symV2W_alu`) with write-mask SRAM safety (allowing read-only `.rodata` /
   flash / arbitrary-alignment `src` regions without requiring `InSramSpan src`).
2. Single-step M0 MMIO `.SW` (`boot0Step_m0_sw`) and `.SH` (`boot0Step_sh_3f72`),
   plus `rfl`-identical `COMBOHASH` SHA-512 MMIO spec predicates.
3. **Zero-assumption `bao1xBoot0_memset_zero_any`** (`0x6001_3dfc`, all 35 insns, any `dst`
   alignment and any `n < 2 ^ 32` in SRAM, preserving `Bao1xMmioMemLayout` & `rvCalleeSaved`).
4. **Zero-assumption `bao1xBoot0_memcpy_m0_to_sram_64`** (`0x6001_3df4`, 64-byte M0 MMIO
   `0x4002_0600 → dst` digest copy, emitting 16 ordered M0 `.read` events into `mmioLog`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV
open Std.ExtHashMap (sep_assoc sep_comm sep_comm_l)

public section

/-! ## 1. `InSramSpan`, Alignment, & `COMBOHASH` Spec Definitions -/

private theorem sram_top_lt_pow32_vr : SRAM_TOP.toNat < 2 ^ 32 := by decide

theorem inSramSpan_noWrap {p : BitVec 32} {n : Nat} (h : InSramSpan p n) :
    p.toNat + n < 2 ^ 32 := Nat.lt_of_le_of_lt h.2 sram_top_lt_pow32_vr

theorem inSramSpan_sub_vr {p : BitVec 32} {n off len : Nat} (h : InSramSpan p n)
    (hBnd : off + len ≤ n) : InSramSpan (p + BitVec.ofNat 32 off) len := by
  have hNW := inSramSpan_noWrap h
  have hOffLe : off ≤ n := Nat.le_trans (Nat.le_add_right off len) hBnd
  have hSum : p.toNat + off < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.add_le_add_left hOffLe p.toNat) hNW
  have hOffLt : off < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_add_left off p.toNat) hSum
  have hAdd : (p + BitVec.ofNat 32 off).toNat = p.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hOffLt, Nat.mod_eq_of_lt hSum]
  exact ⟨by rw [hAdd]; exact Nat.le_trans h.1 (Nat.le_add_right p.toNat off),
    by rw [hAdd, Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left hBnd p.toNat) h.2⟩

abbrev bv32_add_ofNat_toNat_vr {p : BitVec 32} {k : Nat} := @bv32_add_ofNat_toNat p k

private theorem isAligned_w16_of_mod2 {a : BitVec 32} (h : a.toNat % 2 = 0) :
    isAligned .W16 a = true := by
  unfold isAligned; dsimp only; rw [BitVec.getLsbD, Nat.testBit_zero, h]; rfl

private theorem nat_mod2_of_mod4 {n : Nat} (h4 : n % 4 = 0) : n % 2 = 0 := by
  rw [← Nat.mod_mod_of_dvd n (by decide : 2 ∣ 4), h4]

private theorem nat_div2_mod2_of_mod4 {n : Nat} (h4 : n % 4 = 0) : (n / 2) % 2 = 0 := by
  have h1 := Nat.div_add_mod n 4
  rw [h4, Nat.add_zero] at h1
  rw [← h1, show 4 * (n / 4) = 2 * (2 * (n / 4)) from Nat.mul_assoc 2 2 (n / 4),
      Nat.mul_div_cancel_left (2 * (n / 4)) (by decide), Nat.mul_mod_right]

theorem aligned4_or_lt4 {b c : BitVec 32}
    (h4 : b.toNat % 4 = 0) (hc : c.toNat < 4) : (b ||| c) = b + c := by
  have hAnd : b &&& c = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i _
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases h2 : i < 2
    · have hB : b.getLsbD i = false := by
        rw [BitVec.getLsbD]
        cases i with
        | zero => rw [Nat.testBit_zero, nat_mod2_of_mod4 h4]; rfl
        | succ j =>
          cases j with
          | zero => rw [Nat.testBit_succ, Nat.testBit_zero, nat_div2_mod2_of_mod4 h4]; rfl
          | succ k => exact absurd h2 (Nat.not_lt.mpr (Nat.add_le_add_right (Nat.zero_le k) 2))
      rw [hB, Bool.false_and]
    · have hC : c.getLsbD i = false := by
        rw [BitVec.getLsbD]
        have hPow : 2 ^ 2 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt h2)
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hc hPow)
      rw [hC, Bool.and_false]
  exact (BitVec.add_eq_or_of_and_eq_zero b c hAnd).symm

theorem toBytes2_signExt_ofBytes (b0 b1 : UInt8) :
    Int.toBytes 2 ((((BitVec.ofInt 16 (Int.ofBytes [b0, b1])).signExtend 32).setWidth 16).toInt) =
      [b0, b1] := by
  have hW : ((BitVec.ofInt 16 (Int.ofBytes [b0, b1])).signExtend 32).setWidth 16 =
      BitVec.ofInt 16 (Int.ofBytes [b0, b1]) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
    simp only [hi, Nat.lt_trans hi (by decide : 16 < 32), decide_true, Bool.true_and, ↓reduceIte]
  rw [hW, BitVec.toInt_ofInt]
  exact Int.toBytes_bmod_ofBytes 2 [b0, b1] rfl

theorem byte4_split_2_2 (base : BitVec 32) (bs : Nat → UInt8) :
    (CryptoRegionV2.byte base 4 bs).asSep =
      (Eq ([bs 0, bs 1].At base)) ⋆ (Eq ([bs 2, bs 3].At (base + 2#32))) := by
  unfold CryptoRegionV2.asSep CryptoRegionV2.toBytes CryptoRegionV2.base; dsimp only
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  simp only [List.map_cons, List.map_nil]
  exact Mem.At_append_sep [bs 0, bs 1] [bs 2, bs 3] base
    (by dsimp only [List.length_cons, List.length_nil]; decide)

/-- `rfl`-identical aliases to `CombohashDriver` specifications in `Boot0Ed25519CombohashBase`. -/
abbrev vrBytesU32LEAt := CombohashDriver.bytesU32LEAt
abbrev vrCombohashPrefixWrites := CombohashDriver.combohashPrefixWrites
abbrev vrCombohashDoneLiveness := CombohashDriver.CombohashDoneLiveness

@[expose] def PC_COMBOHASH_SHA512_COMPRESS_BLOCKS : BitVec 32 := 0x6001_3d22#32

theorem get_eq_of_rf {s1 s2 : MmioState 32} {r : Reg} {v : BitVec 32}
    (hR : s2.mach.data.regs = s1.mach.data.regs) (h : s1.mach.data.regs.get r = v) :
    s2.mach.data.regs.get r = v := by rw [hR]; exact h

theorem cal_eq_of_rf {s1 s2 : MmioState 32} {c : CalleeRegs}
    (hR : s2.mach.data.regs = s1.mach.data.regs) (h : rfCalleeRegs s1.mach.data.regs = c) :
    rfCalleeRegs s2.mach.data.regs = c := by rw [hR]; exact h

abbrev hasOrderedMmio_join_vr := @hasOrderedMmio_join

theorem hasOrderedMmio_singleton_vr (e : MmioEvent 32) : HasOrderedMmio [e] [e] :=
  List.Mem.head []

theorem hasOrderedMmio_nil_vr (p : List (MmioEvent 32)) : HasOrderedMmio p [] := trivial

/-! ## 2. Write-Masked `Bao1xMmioMemLayout`-Preserving `CryptoSymV2` Helpers -/

private theorem inSramMask_empty :
    (CryptoMemV2.mk .empty .empty .empty .empty .empty .empty).InSramMask (fun _ => false) :=
  ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h,
   fun h => Bool.noConfusion h, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩

theorem inSramMask_mk0 {r0 : CryptoRegionV2} (h0 : r0.InSramW) :
    (CryptoMemV2.mk r0 .empty .empty .empty .empty .empty).InSramMask (fun t => t == 0) :=
  ⟨fun _ => h0, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h,
   fun h => Bool.noConfusion h, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩

theorem symV2W_ckpt {α : Type} (env : MmioEnv 32) (wmask : Nat → Bool)
    (tr : List (BitVec 32 × Nat × Operation)) (hChk : boot0CheckTrace tr)
    {cs0 : CryptoSymStateV2} {frame : Mem 32 → Prop} {st0 : MmioState 32}
    (summary : CryptoSymStateV2 → α) (exp : α)
    (hMatch : cs0.Matches frame st0) (hSr : cs0.mem.InSramMask wmask)
    (hLay : Bao1xMmioMemLayout st0.mach.data.dmem)
    (hRun : (cryptoSymTraceV2W wmask tr cs0).map summary = some exp) :
    ∃ (cs1 : CryptoSymStateV2) (st1 : MmioState 32),
      Boot0Steps env tr.length st0 st1 ∧ st1.mmioLog = st0.mmioLog ∧
      cs1.Matches frame st1 ∧ cs1.mem.InSramMask wmask ∧ Bao1xMmioMemLayout st1.mach.data.dmem ∧
      (trNoStoreB tr = true → st1.mach.data.dmem = st0.mach.data.dmem) ∧ summary cs1 = exp := by
  cases hTr : cryptoSymTraceV2W wmask tr cs0 with
  | none => rw [hTr] at hRun; cases hRun
  | some cs1 =>
    rw [hTr] at hRun; injection hRun with hEq
    rcases cryptoSymTraceV2W_sound env wmask tr (cs := cs0) (frame := frame) (st := st0)
      hChk hMatch hSr hLay hTr with ⟨st1, hB, hL, hM, hS, hLa, hD⟩
    exact ⟨cs1, st1, hB, hL, hM, hS, hLa, hD, hEq⟩

/-- Run a pure-ALU (zero-memory-access) trace, preserving `dmem` & `Bao1xMmioMemLayout`. -/
theorem symV2W_alu {α : Type} (env : MmioEnv 32)
    (tr : List (BitVec 32 × Nat × Operation)) (hChk : boot0CheckTrace tr)
    (hNoSt : trNoStoreB tr = true) {pc0 : BitVec 32} {cr0 : CryptoRegsV2} {st0 : MmioState 32}
    (summary : CryptoSymStateV2 → α) (exp : α)
    (hPc : st0.mach.pc = pc64 pc0)
    (hAg : cr0.agrees ⟨.empty, .empty, .empty, .empty, .empty, .empty⟩ st0.mach.data.regs)
    (hLay : Bao1xMmioMemLayout st0.mach.data.dmem)
    (hRun : (cryptoSymTraceV2W (fun _ => false) tr
      ⟨pc0, cr0, ⟨.empty, .empty, .empty, .empty, .empty, .empty⟩⟩).map summary = some exp) :
    ∃ (cs1 : CryptoSymStateV2) (st1 : MmioState 32),
      Boot0Steps env tr.length st0 st1 ∧ st1.mmioLog = st0.mmioLog ∧
      st1.mach.pc = pc64 cs1.pc ∧ cs1.regs.agrees cs1.mem st1.mach.data.regs ∧
      st1.mach.data.dmem = st0.mach.data.dmem ∧ Bao1xMmioMemLayout st1.mach.data.dmem ∧
      summary cs1 = exp := by
  let mE : CryptoMemV2 := ⟨.empty, .empty, .empty, .empty, .empty, .empty⟩
  have hME : mE.Matches (Eq st0.mach.data.dmem) st0.mach.data.dmem := by
    refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
    dsimp only [mE, CryptoMemV2.asSep, CryptoRegionV2.asSep]
    simp only [Std.ExtHashMap.emp_sep, Std.ExtHashMap.sep_emp]
  have hSrE : mE.InSramMask (fun _ => false) := inSramMask_empty
  rcases symV2W_ckpt env (fun _ => false) tr hChk (cs0 := ⟨pc0, cr0, mE⟩)
    (frame := Eq st0.mach.data.dmem) (st0 := st0) summary exp ⟨hPc, hAg, hME⟩ hSrE hLay hRun
    with ⟨cs1, st1, hB, hL, ⟨hP, hR, _⟩, _, hLy, hD, hEq⟩
  exact ⟨cs1, st1, hB, hL, hP, hR, hD hNoSt, hLy, hEq⟩

/-- Flat register snapshot returned by `symV2W_alu_snap` / `symV2W_mk1_snap`. -/
structure AluSnap where
  a0 : BitVec 32
  a1 : BitVec 32
  a2 : BitVec 32
  a3 : BitVec 32
  a4 : BitVec 32
  a5 : BitVec 32
  a6 : BitVec 32
  a7 : BitVec 32
  t6 : BitVec 32
  ra : BitVec 32
  sp : BitVec 32
  cal : CalleeRegs

@[expose] def aluSnapOf (cs : CryptoSymStateV2) : AluSnap :=
  { a0 := (cs.regs.get .a0).eval, a1 := (cs.regs.get .a1).eval,
    a2 := (cs.regs.get .a2).eval, a3 := (cs.regs.get .a3).eval, a4 := (cs.regs.get .a4).eval,
    a5 := (cs.regs.get .a5).eval, a6 := (cs.regs.get .a6).eval, a7 := (cs.regs.get .a7).eval,
    t6 := (cs.regs.get .t6).eval, ra := (cs.regs.get .ra).eval, sp := (cs.regs.get .sp).eval,
    cal := getCalleeRegs cs.regs }

@[expose] def rfAluSnap (rf : RegFile 32) : AluSnap :=
  { a0 := rf.X10, a1 := rf.X11, a2 := rf.X12, a3 := rf.X13, a4 := rf.X14,
    a5 := rf.X15, a6 := rf.X16, a7 := rf.X17, t6 := rf.X31, ra := rf.X1, sp := rf.X2,
    cal := rfCalleeRegs rf }

private theorem aluSnap_eq_of_agrees {m : CryptoMemV2} {cr : CryptoRegsV2} {rf : RegFile 32}
    {exp : AluSnap} (hR : cr.agrees m rf) (hEq : aluSnapOf ⟨0#32, cr, m⟩ = exp) :
    rfAluSnap rf = exp := by
  cases exp; unfold rfAluSnap
  have hC := calleeRegs_rf_eq hR (congrArg AluSnap.cal hEq)
  have h0 := (hR .a0).1.trans (congrArg AluSnap.a0 hEq)
  have h1 := (hR .a1).1.trans (congrArg AluSnap.a1 hEq)
  have h2 := (hR .a2).1.trans (congrArg AluSnap.a2 hEq)
  have h3 := (hR .a3).1.trans (congrArg AluSnap.a3 hEq)
  have h4 := (hR .a4).1.trans (congrArg AluSnap.a4 hEq)
  have h5 := (hR .a5).1.trans (congrArg AluSnap.a5 hEq)
  have h6 := (hR .a6).1.trans (congrArg AluSnap.a6 hEq)
  have h7 := (hR .a7).1.trans (congrArg AluSnap.a7 hEq)
  have ht6 := (hR .t6).1.trans (congrArg AluSnap.t6 hEq)
  have hra := (hR .ra).1.trans (congrArg AluSnap.ra hEq)
  have hsp := (hR .sp).1.trans (congrArg AluSnap.sp hEq)
  dsimp only at h0 h1 h2 h3 h4 h5 h6 h7 ht6 hra hsp
  change AluSnap.mk (rf.get .a0) (rf.get .a1) (rf.get .a2) (rf.get .a3) (rf.get .a4) (rf.get .a5)
    (rf.get .a6) (rf.get .a7) (rf.get .t6) (rf.get .ra) (rf.get .sp) (rfCalleeRegs rf) = _
  rw [h0, h1, h2, h3, h4, h5, h6, h7, ht6, hra, hsp, hC]

private theorem symV2W_alu_s1 (env : MmioEnv 32)
    (tr : List (BitVec 32 × Nat × Operation)) (hChk : boot0CheckTrace tr)
    (hNoSt : trNoStoreB tr = true) {pc0 : BitVec 32} {st0 : MmioState 32}
    (pc1 : BitVec 32) (exp : AluSnap) (hPc : st0.mach.pc = pc64 pc0)
    (hLay : Bao1xMmioMemLayout st0.mach.data.dmem)
    (hRun : (cryptoSymTraceV2W (fun _ => false) tr
      ⟨pc0, mkCryptoRegsV2 st0.mach.data.regs [],
       ⟨.empty, .empty, .empty, .empty, .empty, .empty⟩⟩).map (fun cs => (cs.pc, aluSnapOf cs)) =
      some (pc1, exp)) :
    ∃ s1, Boot0Steps env tr.length st0 s1 ∧ s1.mmioLog = st0.mmioLog ∧
      s1.mach.pc = pc64 pc1 ∧ s1.mach.data.dmem = st0.mach.data.dmem ∧
      Bao1xMmioMemLayout s1.mach.data.dmem ∧ rfAluSnap s1.mach.data.regs = exp := by
  rcases symV2W_alu env tr hChk hNoSt (pc0 := pc0)
    (cr0 := mkCryptoRegsV2 st0.mach.data.regs []) (st0 := st0)
    (fun cs => (cs.pc, aluSnapOf cs)) (pc1, exp) hPc
    (mkCryptoRegsV2_agrees _ _ _ (fun _ h => by cases h)) hLay hRun
    with ⟨cs1, s1, hB, hL, hP, hR, hD, hLy, hEq⟩
  simp only [Prod.mk.injEq] at hEq
  exact ⟨s1, hB, hL, hP.trans (congrArg pc64 hEq.1), hD, hLy, aluSnap_eq_of_agrees hR hEq.2⟩

private theorem symV2W_mk1_s1 (env : MmioEnv 32)
    (tr : List (BitVec 32 × Nat × Operation)) (hChk : boot0CheckTrace tr)
    {pc0 : BitVec 32} {cr0 : CryptoRegsV2} {r0 r1 : CryptoRegionV2}
    {frame : Mem 32 → Prop} {st0 : MmioState 32} (pc1 : BitVec 32) (exp : AluSnap)
    (hPc : st0.mach.pc = pc64 pc0)
    (hAg : cr0.agrees ⟨r0, .empty, .empty, .empty, .empty, .empty⟩ st0.mach.data.regs)
    (hV : r0.Valid) (hM : st0.mach.data.dmem =⋆ r0.asSep ⋆ frame)
    (hSr : r0.InSramW) (hLay : Bao1xMmioMemLayout st0.mach.data.dmem)
    (hRun : (cryptoSymTraceV2W (fun t => t == 0) tr
      ⟨pc0, cr0, ⟨r0, .empty, .empty, .empty, .empty, .empty⟩⟩).map
        (fun cs => (cs.pc, cs.mem, aluSnapOf cs)) =
      some (pc1, ⟨r1, .empty, .empty, .empty, .empty, .empty⟩, exp)) :
    ∃ s1, Boot0Steps env tr.length st0 s1 ∧ s1.mmioLog = st0.mmioLog ∧
      s1.mach.pc = pc64 pc1 ∧ (s1.mach.data.dmem =⋆ r1.asSep ⋆ frame) ∧
      Bao1xMmioMemLayout s1.mach.data.dmem ∧ rfAluSnap s1.mach.data.regs = exp := by
  rcases symV2W_ckpt env (fun t => t == 0) tr hChk
      (cs0 := ⟨pc0, cr0, ⟨r0, .empty, .empty, .empty, .empty, .empty⟩⟩)
      (frame := frame) (st0 := st0)
      (fun cs => (cs.pc, cs.mem, aluSnapOf cs))
      (pc1, ⟨r1, .empty, .empty, .empty, .empty, .empty⟩, exp)
      ⟨hPc, hAg, cryptoMemV2_mk1_matches hV hM⟩ (inSramMask_mk0 hSr) hLay hRun
    with ⟨cs1, s1, hB, hL, ⟨hP, hR, hMe⟩, _, hLy, _, hEq⟩
  simp only [Prod.mk.injEq] at hEq
  exact ⟨s1, hB, hL, hP.trans (congrArg pc64 hEq.1),
    (cryptoMemV2_mk1_unmatch (hEq.2.1 ▸ hMe)).2, hLy, aluSnap_eq_of_agrees hR hEq.2.2⟩

private theorem aSn0 {rf e} (h : rfAluSnap rf = e) : rf.get .a0 = e.a0 := congrArg AluSnap.a0 h
private theorem aSn1 {rf e} (h : rfAluSnap rf = e) : rf.get .a1 = e.a1 := congrArg AluSnap.a1 h
private theorem aSn2 {rf e} (h : rfAluSnap rf = e) : rf.get .a2 = e.a2 := congrArg AluSnap.a2 h
private theorem aSn3 {rf e} (h : rfAluSnap rf = e) : rf.get .a3 = e.a3 := congrArg AluSnap.a3 h
private theorem aSn4 {rf e} (h : rfAluSnap rf = e) : rf.get .a4 = e.a4 := congrArg AluSnap.a4 h
private theorem aSn5 {rf e} (h : rfAluSnap rf = e) : rf.get .a5 = e.a5 := congrArg AluSnap.a5 h
private theorem aSn6 {rf e} (h : rfAluSnap rf = e) : rf.get .a6 = e.a6 := congrArg AluSnap.a6 h
private theorem aSn7 {rf e} (h : rfAluSnap rf = e) : rf.get .a7 = e.a7 := congrArg AluSnap.a7 h
private theorem aSnt6 {rf e} (h : rfAluSnap rf = e) : rf.get .t6 = e.t6 := congrArg AluSnap.t6 h
private theorem aSnRa {rf e} (h : rfAluSnap rf = e) : rf.get .ra = e.ra := congrArg AluSnap.ra h
private theorem aSnSp {rf e} (h : rfAluSnap rf = e) : rf.get .sp = e.sp := congrArg AluSnap.sp h
private theorem aSnCal {rf e} (h : rfAluSnap rf = e) : rfCalleeRegs rf = e.cal :=
  congrArg AluSnap.cal h

private theorem cryptoSymTraceV2W_sb0_run {sz : Nat} {rs2 breg : Reg} {pc base off : BitVec 32}
    {rs0 : CryptoRegsV2} {ms0 : CryptoMemV2} {cs' : CryptoSymStateV2}
    (hG : rs0.get breg = .ptr 0 base off)
    (hOp : cryptoSymOpV2 sz (.SB rs2 ⟨breg, .int64 0⟩) ⟨pc, rs0, ms0⟩ = some cs') :
    cryptoSymTraceV2W (fun t => t == 0) [(pc, sz, .SB rs2 ⟨breg, .int64 0⟩)] ⟨pc, rs0, ms0⟩ =
      some cs' := by
  unfold cryptoSymTraceV2W opStoreMaskOk
  simp only [beq_self_eq_true, Bool.true_and, hG, hOp, ↓reduceIte]; rfl

private theorem cryptoSymTraceV2W_sw0_run {sz : Nat} {rs2 breg : Reg} {pc base off : BitVec 32}
    {rs0 : CryptoRegsV2} {ms0 : CryptoMemV2} {cs' : CryptoSymStateV2}
    (hG : rs0.get breg = .ptr 0 base off)
    (hOp : cryptoSymOpV2 sz (.SW rs2 ⟨breg, .int64 0⟩) ⟨pc, rs0, ms0⟩ = some cs') :
    cryptoSymTraceV2W (fun t => t == 0) [(pc, sz, .SW rs2 ⟨breg, .int64 0⟩)] ⟨pc, rs0, ms0⟩ =
      some cs' := by
  unfold cryptoSymTraceV2W opStoreMaskOk
  simp only [beq_self_eq_true, Bool.true_and, hG, hOp, ↓reduceIte]; rfl

/-- Pure-ALU stepper returning ALL caller/callee regs directly via `AluSnap` and concrete `pc1`. -/
theorem symV2W_alu_snap (env : MmioEnv 32)
    (tr : List (BitVec 32 × Nat × Operation)) (hChk : boot0CheckTrace tr)
    (hNoSt : trNoStoreB tr = true) {pc0 : BitVec 32} {st0 : MmioState 32}
    (pc1 : BitVec 32) (exp : AluSnap) (hPc : st0.mach.pc = pc64 pc0)
    (hLay : Bao1xMmioMemLayout st0.mach.data.dmem)
    (hRun : (cryptoSymTraceV2W (fun _ => false) tr
      ⟨pc0, mkCryptoRegsV2 st0.mach.data.regs [],
       ⟨.empty, .empty, .empty, .empty, .empty, .empty⟩⟩).map (fun cs => (cs.pc, aluSnapOf cs)) =
      some (pc1, exp)) :
    ∃ s1, Boot0Steps env tr.length st0 s1 ∧ s1.mmioLog = st0.mmioLog ∧
      s1.mach.pc = pc64 pc1 ∧ s1.mach.data.dmem = st0.mach.data.dmem ∧
      Bao1xMmioMemLayout s1.mach.data.dmem ∧
      s1.mach.data.regs.get .a0 = exp.a0 ∧ s1.mach.data.regs.get .a1 = exp.a1 ∧
      s1.mach.data.regs.get .a2 = exp.a2 ∧ s1.mach.data.regs.get .a3 = exp.a3 ∧
      s1.mach.data.regs.get .a4 = exp.a4 ∧ s1.mach.data.regs.get .a5 = exp.a5 ∧
      s1.mach.data.regs.get .a6 = exp.a6 ∧ s1.mach.data.regs.get .a7 = exp.a7 ∧
      s1.mach.data.regs.get .t6 = exp.t6 ∧ s1.mach.data.regs.get .ra = exp.ra ∧
      s1.mach.data.regs.get .sp = exp.sp ∧ rfCalleeRegs s1.mach.data.regs = exp.cal := by
  rcases symV2W_alu env tr hChk hNoSt (pc0 := pc0)
    (cr0 := mkCryptoRegsV2 st0.mach.data.regs []) (st0 := st0)
    (fun cs => (cs.pc, aluSnapOf cs)) (pc1, exp) hPc
    (mkCryptoRegsV2_agrees _ _ _ (fun _ h => by cases h)) hLay hRun
    with ⟨cs1, s1, hB, hL, hP, hR, hD, hLy, hEq⟩
  simp only [Prod.mk.injEq] at hEq
  exact ⟨s1, hB, hL, hP.trans (congrArg pc64 hEq.1), hD, hLy,
    (hR .a0).1.trans (congrArg AluSnap.a0 hEq.2), (hR .a1).1.trans (congrArg AluSnap.a1 hEq.2),
    (hR .a2).1.trans (congrArg AluSnap.a2 hEq.2), (hR .a3).1.trans (congrArg AluSnap.a3 hEq.2),
    (hR .a4).1.trans (congrArg AluSnap.a4 hEq.2), (hR .a5).1.trans (congrArg AluSnap.a5 hEq.2),
    (hR .a6).1.trans (congrArg AluSnap.a6 hEq.2), (hR .a7).1.trans (congrArg AluSnap.a7 hEq.2),
    (hR .t6).1.trans (congrArg AluSnap.t6 hEq.2), (hR .ra).1.trans (congrArg AluSnap.ra hEq.2),
    (hR .sp).1.trans (congrArg AluSnap.sp hEq.2), calleeRegs_rf_eq hR (congrArg AluSnap.cal hEq.2)⟩

/-- 1-region SRAM stepper returning ALL caller/callee regs via `AluSnap` + concrete `pc1`. -/
theorem symV2W_mk1_snap (env : MmioEnv 32)
    (tr : List (BitVec 32 × Nat × Operation)) (hChk : boot0CheckTrace tr)
    {pc0 : BitVec 32} {cr0 : CryptoRegsV2} {r0 r1 : CryptoRegionV2}
    {frame : Mem 32 → Prop} {st0 : MmioState 32} (pc1 : BitVec 32) (exp : AluSnap)
    (hPc : st0.mach.pc = pc64 pc0)
    (hAg : cr0.agrees ⟨r0, .empty, .empty, .empty, .empty, .empty⟩ st0.mach.data.regs)
    (hV : r0.Valid) (hM : st0.mach.data.dmem =⋆ r0.asSep ⋆ frame)
    (hSr : r0.InSramW) (hLay : Bao1xMmioMemLayout st0.mach.data.dmem)
    (hRun : (cryptoSymTraceV2W (fun t => t == 0) tr
      ⟨pc0, cr0, ⟨r0, .empty, .empty, .empty, .empty, .empty⟩⟩).map
        (fun cs => (cs.pc, cs.mem, aluSnapOf cs)) =
      some (pc1, ⟨r1, .empty, .empty, .empty, .empty, .empty⟩, exp)) :
    ∃ s1, Boot0Steps env tr.length st0 s1 ∧ s1.mmioLog = st0.mmioLog ∧
      s1.mach.pc = pc64 pc1 ∧ (s1.mach.data.dmem =⋆ r1.asSep ⋆ frame) ∧
      Bao1xMmioMemLayout s1.mach.data.dmem ∧
      s1.mach.data.regs.get .a0 = exp.a0 ∧ s1.mach.data.regs.get .a1 = exp.a1 ∧
      s1.mach.data.regs.get .a2 = exp.a2 ∧ s1.mach.data.regs.get .a3 = exp.a3 ∧
      s1.mach.data.regs.get .a4 = exp.a4 ∧ s1.mach.data.regs.get .a5 = exp.a5 ∧
      s1.mach.data.regs.get .a6 = exp.a6 ∧ s1.mach.data.regs.get .a7 = exp.a7 ∧
      s1.mach.data.regs.get .t6 = exp.t6 ∧ s1.mach.data.regs.get .ra = exp.ra ∧
      s1.mach.data.regs.get .sp = exp.sp ∧ rfCalleeRegs s1.mach.data.regs = exp.cal := by
  rcases symV2W_ckpt env (fun t => t == 0) tr hChk
      (cs0 := ⟨pc0, cr0, ⟨r0, .empty, .empty, .empty, .empty, .empty⟩⟩)
      (frame := frame) (st0 := st0)
      (fun cs => (cs.pc, cs.mem, aluSnapOf cs))
      (pc1, ⟨r1, .empty, .empty, .empty, .empty, .empty⟩, exp)
      ⟨hPc, hAg, cryptoMemV2_mk1_matches hV hM⟩ (inSramMask_mk0 hSr) hLay hRun
    with ⟨cs1, s1, hB, hL, ⟨hP, hR, hMe⟩, _, hLy, _, hEq⟩
  simp only [Prod.mk.injEq] at hEq
  exact ⟨s1, hB, hL, hP.trans (congrArg pc64 hEq.1),
    (cryptoMemV2_mk1_unmatch (hEq.2.1 ▸ hMe)).2, hLy,
    (hR .a0).1.trans (congrArg AluSnap.a0 hEq.2.2), (hR .a1).1.trans (congrArg AluSnap.a1 hEq.2.2),
    (hR .a2).1.trans (congrArg AluSnap.a2 hEq.2.2), (hR .a3).1.trans (congrArg AluSnap.a3 hEq.2.2),
    (hR .a4).1.trans (congrArg AluSnap.a4 hEq.2.2), (hR .a5).1.trans (congrArg AluSnap.a5 hEq.2.2),
    (hR .a6).1.trans (congrArg AluSnap.a6 hEq.2.2), (hR .a7).1.trans (congrArg AluSnap.a7 hEq.2.2),
    (hR .t6).1.trans (congrArg AluSnap.t6 hEq.2.2), (hR .ra).1.trans (congrArg AluSnap.ra hEq.2.2),
    (hR .sp).1.trans (congrArg AluSnap.sp hEq.2.2),
    calleeRegs_rf_eq hR (congrArg AluSnap.cal hEq.2.2)⟩

private abbrev symV2_sb0_byte_vr := @symV2_sb0_byte

/-! ## 3. Single-Step M0 MMIO `.SW` & `.SH` (`0x6001_3f72`) -/

/-- Single-step M0/M1 MMIO word store (emits `.write addr val 32`, leaves `dmem` intact). -/
theorem boot0Step_m0_sw {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32} {sz : Nat}
    {rs2 breg : Reg} {imm : Int64} {addr val : BitVec 32}
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem) (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.SW rs2 { base := breg, offset := .int64 imm }⟩))
    (hAddr : st.mach.data.regs.get breg + imm.toBitVec.setWidth 32 = addr)
    (hVal : st.mach.data.regs.get rs2 = val) (hAl : isAligned .W32 addr = true)
    (hAp : boot0Aperture addr = .m0 ∨ boot0Aperture addr = .m1) :
    Boot0Step env st (mkNextState env st st.mach.data.regs st.mach.data.dmem
      (pc + BitVec.ofNat 32 sz) (.write addr val 32 :: st.mmioLog)) := by
  apply boot0Step_of_eval hPc hDec; intro uCause
  have hNone := hLayout.1 addr hAp 4 (by decide)
  unfold execDecoded Instr.interp Operation.interp MachineData.store MemExpr.eval
  dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg, MemWidth.bytes]
  simp only [hAddr, hAl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [require_access_evalMmio _ _ _ _ _ .require_write_access (fun _ _ => rfl), hNone, hVal]
  dsimp only [evalEffectsMmio, BitVec.ofBytes, BitVec.toBytes]
  rw [pc64_add_nat, BitVec.setWidth_eq, Int.toBytes_length, BitVec.ofInt_ofBytes_toBytes 32 4 rfl]

private theorem dec_mc_lh_3f6c_vr :
    boot0FetchDecode 0x60013f6c#32 = some (4, ⟨.LH .a5 ⟨.a5, .int64 0⟩⟩) := by decide

private theorem dec_mc_sh_3f72_vr :
    boot0FetchDecode 0x60013f72#32 = some (4, ⟨.SH .a5 ⟨.a6, .int64 0⟩⟩) := by decide

/-- Pure-M2 single-step `.LH a5, 0(a5)` at `0x6001_3f6c`. -/
theorem boot0Step_lh_3f6c (env : MmioEnv 32) {st : MmioState 32}
    {addr : BitVec 32} {b0 b1 : UInt8} {rest : Mem 32 → Prop}
    (hPc : st.mach.pc = pc64 0x60013f6c#32)
    (hA5 : st.mach.data.regs.get .a5 = addr) (hAl : addr.toNat % 2 = 0)
    (hMem : st.mach.data.dmem =⋆ (Eq ([b0, b1].At addr)) ⋆ rest) :
    ∃ st', Boot0Step env st st' ∧ st'.mmioLog = st.mmioLog ∧
      st'.mach.pc = pc64 0x60013f70#32 ∧ st'.mach.data.dmem = st.mach.data.dmem ∧
      st'.mach.data.regs = st.mach.data.regs.set .a5
        ((BitVec.ofInt 16 (Int.ofBytes [b0, b1])).signExtend 32) := by
  let v32 : BitVec 32 := (BitVec.ofInt 16 (Int.ofBytes [b0, b1])).signExtend 32
  have hLoad := Mem.loadInt_sep [b0, b1] addr 2 rest st.mach.data.dmem hMem rfl (by decide)
  have hStep : Boot0Step env st (mkNextState env st (st.mach.data.regs.set .a5 v32)
      st.mach.data.dmem 0x60013f70#32 st.mmioLog) := by
    apply boot0Step_of_eval hPc dec_mc_lh_3f6c_vr; intro uCause
    unfold execDecoded Instr.interp Operation.interp MemExpr.eval
      MachineData.load MachineData.setReg
    dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits,
      MemWidth.bytes, MemWidth.bits, bao1xCfg]
    have hAd : st.mach.data.regs.get .a5 + (0 : Int64).toBitVec.setWidth 32 = addr := by
      rw [hA5]; exact BitVec.add_zero addr
    simp only [hAd, isAligned_w16_of_mod2 hAl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [require_access_evalMmio _ _ _ _ _ .require_read_access (fun _ _ => rfl), hLoad]
    dsimp only [evalEffectsMmio]; rw [pc64_add_nat]; rfl
  exact ⟨_, hStep, rfl, rfl, rfl, rfl⟩

/-- Pure-M2 single-step `.SH a5, 0(a6)` at `0x6001_3f72`. -/
theorem boot0Step_sh_3f72 (env : MmioEnv 32) {st : MmioState 32}
    {addr val : BitVec 32} {o0 o1 : UInt8} {rest : Mem 32 → Prop}
    (hPc : st.mach.pc = pc64 0x60013f72#32)
    (hA6 : st.mach.data.regs.get .a6 = addr) (hA5 : st.mach.data.regs.get .a5 = val)
    (hAl : addr.toNat % 2 = 0)
    (hMem : st.mach.data.dmem =⋆ (Eq ([o0, o1].At addr)) ⋆ rest) :
    ∃ st', Boot0Step env st st' ∧ st'.mmioLog = st.mmioLog ∧
      st'.mach.pc = pc64 0x60013f76#32 ∧ st'.mach.data.regs = st.mach.data.regs ∧
      (st'.mach.data.dmem =⋆ (Eq ((Int.toBytes 2 (val.setWidth 16).toInt).At addr)) ⋆ rest) := by
  have hLoad := Mem.loadInt_sep [o0, o1] addr 2 rest st.mach.data.dmem hMem rfl (by decide)
  have hSt := Mem.storeInt_sep addr 2 [o0, o1] rest st.mach.data.dmem ⟨hMem, rfl⟩
    (val.setWidth 16).toInt
  have hStep : Boot0Step env st (mkNextState env st st.mach.data.regs
      (Mem.storeInt st.mach.data.dmem addr 2 (val.setWidth 16).toInt)
      0x60013f76#32 st.mmioLog) := by
    apply boot0Step_of_eval hPc dec_mc_sh_3f72_vr; intro uCause
    unfold execDecoded Instr.interp Operation.interp MachineData.store MemExpr.eval
    dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits,
      bao1xCfg, MemWidth.bytes]
    have hAd : st.mach.data.regs.get .a6 + (0 : Int64).toBitVec.setWidth 32 = addr := by
      rw [hA6]; exact BitVec.add_zero addr
    simp only [hAd, isAligned_w16_of_mod2 hAl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [require_access_evalMmio _ _ _ _ _ .require_write_access (fun _ _ => rfl), hLoad, hA5]
    dsimp only [evalEffectsMmio]; rw [pc64_add_nat]; rfl
  exact ⟨_, hStep, rfl, rfl, rfl, hSt⟩

theorem boot0Loop_iter_vr {env : MmioEnv 32} {n : Nat} {Inv : Nat → MmioState 32 → Prop}
    (hStep : ∀ i s, Inv i s → i < n → ∃ k s', Boot0Steps env k s s' ∧ Inv (i + 1) s') :
    ∀ m i s, i + m ≤ n → Inv i s → ∃ k s', Boot0Steps env k s s' ∧ Inv (i + m) s'
  | 0, _, s, _, hi => ⟨0, s, .refl _, hi⟩
  | m + 1, i, s, hm, hi => by
      have hiN : i < n := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos m)) hm
      have hAssoc : i + 1 + m = i + (m + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 m]
      rcases hStep i s hi hiN with ⟨k1, s1, h1, hI1⟩
      rcases boot0Loop_iter_vr hStep m (i + 1) s1 (hAssoc.symm ▸ hm) hI1 with ⟨k2, s2, h2, hI2⟩
      rw [hAssoc] at hI2; exact ⟨k1 + k2, s2, h1.trans h2, hI2⟩

/-! ## 4. Zero-Assumption General `memset(_, 0, n)` (`0x6001_3dfc`, ALL Alignments & Lengths) -/

private theorem nat_sub_eq_succ_mb {m i : Nat} (hi : i < m) : m - i = m - (i + 1) + 1 := by
  rw [← Nat.sub_sub, Nat.sub_add_cancel (Nat.sub_pos_of_lt hi)]

private theorem bv32_bne_zero_of_pos_mb {k : Nat} (hp : 0 < k) (hlt : k < 2 ^ 32) :
    (BitVec.ofNat 32 k != 0#32) = true := by
  simp only [bne_iff_ne, ne_eq]; intro heq
  have h0 := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.mod_eq_of_lt hlt] at h0
  exact Nat.ne_of_gt hp h0

private theorem nat_lt_succ_of_ne_mb {j i : Nat} (hne : j ≠ i) : j < i + 1 ↔ j < i :=
  ⟨fun h => Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) hne,
   fun h => Nat.lt_trans h (Nat.lt_succ_self i)⟩

private theorem nat_mul4_add4_le_mb {i n : Nat} (h : i < n) : 4 * i + 4 ≤ 4 * n := by
  rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 4 h

private theorem nat_add_mul4_lt_mb {a i n : Nat} (h : a + 4 * n < 2 ^ 32) (hi : i ≤ n) :
    a + 4 * i < 2 ^ 32 :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hi) a) h

private theorem nat_add_mul4_lt_iff_mb {a x y : Nat} : a + 4 * x < a + 4 * y ↔ x < y :=
  ⟨fun h => Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_left h),
   fun h => Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left h (by decide)) a⟩

private theorem nat_head_mod4_mb (x : Nat) : (x + (4 - x % 4) % 4) % 4 = 0 := by
  rw [Nat.add_mod, Nat.mod_mod]
  match hm : x % 4 with
  | 0 | 1 | 2 | 3 => rfl
  | k + 4 =>
    have h4 := Nat.mod_lt x (by decide : 0 < 4)
    rw [hm] at h4; exact absurd h4 (Nat.not_lt.mpr (Nat.le_add_left 4 k))

private theorem sep_abc_to_a_bc {a b c fr : Mem 32 → Prop} {m : Mem 32}
    (h : m =⋆ (a ⋆ b ⋆ c) ⋆ fr) : m =⋆ a ⋆ (b ⋆ c ⋆ fr) := by
  rw [sep_assoc (a ⋆ b) c fr, sep_assoc a b (c ⋆ fr), ← sep_assoc b c fr] at h; exact h

private theorem sep_a_bc_to_b_ac {a b c fr : Mem 32 → Prop} {m : Mem 32}
    (h : m =⋆ a ⋆ (b ⋆ c ⋆ fr)) : m =⋆ b ⋆ (a ⋆ c ⋆ fr) := by
  rw [sep_assoc b c fr, sep_comm_l a b (c ⋆ fr), ← sep_assoc a c fr] at h; exact h

private theorem sep_b_ac_to_abc {a b c fr : Mem 32 → Prop} {m : Mem 32}
    (h : m =⋆ b ⋆ (a ⋆ c ⋆ fr)) : m =⋆ (a ⋆ b ⋆ c) ⋆ fr := by
  rw [sep_assoc a c fr, sep_comm_l b a (c ⋆ fr), ← sep_assoc b c fr,
      ← sep_assoc a (b ⋆ c) fr, ← sep_assoc a b c] at h
  exact h

private theorem sep_b_ac_to_c_ab {a b c fr : Mem 32 → Prop} {m : Mem 32}
    (h : m =⋆ b ⋆ (a ⋆ c ⋆ fr)) : m =⋆ c ⋆ (a ⋆ b ⋆ fr) := by
  rw [sep_assoc a c fr, sep_comm_l a c fr, sep_comm_l b c (a ⋆ fr), sep_comm_l b a fr,
      ← sep_assoc a b fr] at h
  exact h

private theorem sep_c_ab_to_abc {a b c fr : Mem 32 → Prop} {m : Mem 32}
    (h : m =⋆ c ⋆ (a ⋆ b ⋆ fr)) : m =⋆ (a ⋆ b ⋆ c) ⋆ fr := by
  rw [sep_comm c (a ⋆ b ⋆ fr), sep_assoc (a ⋆ b) fr c, sep_comm fr c,
      ← sep_assoc (a ⋆ b) c fr] at h
  exact h

private abbrev MbTrace := List (BitVec 32 × Nat × Operation)

private noncomputable def tr_ms_p1 : MbTrace := [(0x60013dfc#32, 2, .ADDI .a3 .x0 (.int64 16))]
private noncomputable def tr_ms_p2 : MbTrace := [
  (0x60013e02#32, 4, .SUB .a3 .x0 .a0), (0x60013e06#32, 4, .ANDI .a6 .a3 (.int64 3)),
  (0x60013e0a#32, 4, .ADD .a4 .a0 .a6)]
private noncomputable def tr_ms_hpre : MbTrace := [
  (0x60013e12#32, 2, .ADD .a5 .x0 .a6), (0x60013e14#32, 2, .ADD .a3 .x0 .a0)]
private noncomputable def tr_ms_hsb : MbTrace := [(0x60013e16#32, 4, .SB .a1 ⟨.a3, .int64 0⟩)]
private noncomputable def tr_ms_hinc : MbTrace := [
  (0x60013e1a#32, 2, .ADDI .a5 .a5 (.int64 (-1))), (0x60013e1c#32, 2, .ADDI .a3 .a3 (.int64 1))]
private noncomputable def tr_ms_p3 : MbTrace := [
  (0x60013e20#32, 4, .SUB .a2 .a2 .a6), (0x60013e24#32, 4, .ANDI .a3 .a2 (.int64 (-4))),
  (0x60013e28#32, 2, .ADD .a3 .a3 .a4)]
private noncomputable def tr_ms_p4 : MbTrace := [
  (0x60013e2e#32, 4, .ANDI .a6 .a1 (.int64 255)), (0x60013e32#32, 4, .LUI .a5 (.int64 4112)),
  (0x60013e36#32, 4, .ADDI .a5 .a5 (.int64 257)), (0x60013e3a#32, 4, .MUL .a5 .a6 .a5)]
private noncomputable def tr_ms_wsw : MbTrace := [(0x60013e3e#32, 2, .SW .a5 ⟨.a4, .int64 0⟩)]
private noncomputable def tr_ms_winc : MbTrace := [(0x60013e40#32, 2, .ADDI .a4 .a4 (.int64 4))]
private noncomputable def tr_ms_ep : MbTrace := [
  (0x60013e46#32, 2, .ANDI .a2 .a2 (.int64 3)), (0x60013e48#32, 4, .ADD .a4 .a3 .a2)]
private noncomputable def tr_ms_tsb : MbTrace := [(0x60013e50#32, 4, .SB .a1 ⟨.a3, .int64 0⟩)]
private noncomputable def tr_ms_tinc : MbTrace := [
  (0x60013e54#32, 2, .ADDI .a2 .a2 (.int64 (-1))), (0x60013e56#32, 2, .ADDI .a3 .a3 (.int64 1))]
private noncomputable def tr_ms_lt16 : MbTrace := [
  (0x60013e5c#32, 2, .ADD .a3 .x0 .a0), (0x60013e5e#32, 4, .ADD .a4 .a0 .a2)]
private noncomputable def tr_ms_jmp : MbTrace := [(0x60013e66#32, 2, .JAL .x0 (.int64 (-12)))]

private theorem chk_ms_tr1 :
    boot0CheckTrace tr_ms_p1 ∧ boot0CheckTrace tr_ms_p2 ∧ boot0CheckTrace tr_ms_hpre ∧
    boot0CheckTrace tr_ms_hsb ∧ boot0CheckTrace tr_ms_hinc ∧ boot0CheckTrace tr_ms_p3 ∧
    boot0CheckTrace tr_ms_p4 := by decide

private theorem chk_ms_tr2 :
    boot0CheckTrace tr_ms_wsw ∧ boot0CheckTrace tr_ms_winc ∧ boot0CheckTrace tr_ms_ep ∧
    boot0CheckTrace tr_ms_tsb ∧ boot0CheckTrace tr_ms_tinc ∧ boot0CheckTrace tr_ms_lt16 ∧
    boot0CheckTrace tr_ms_jmp := by decide

private theorem chk_ms_br :
    boot0FetchDecode 0x60013dfe#32 = some (4, ⟨.BLTU .a2 .a3 (.int64 94)⟩) ∧
    boot0FetchDecode 0x60013e0e#32 = some (4, ⟨.BGEU .a0 .a4 (.int64 18)⟩) ∧
    boot0FetchDecode 0x60013e1e#32 = some (2, ⟨.BNE .a5 .x0 (.int64 (-8))⟩) ∧
    boot0FetchDecode 0x60013e2a#32 = some (4, ⟨.BGEU .a4 .a3 (.int64 28)⟩) ∧
    boot0FetchDecode 0x60013e42#32 = some (4, ⟨.BLTU .a4 .a3 (.int64 (-4))⟩) ∧
    boot0FetchDecode 0x60013e4c#32 = some (4, ⟨.BGEU .a3 .a4 (.int64 14)⟩) ∧
    boot0FetchDecode 0x60013e58#32 = some (2, ⟨.BNE .a2 .x0 (.int64 (-8))⟩) ∧
    boot0FetchDecode 0x60013e5a#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) ∧
    boot0FetchDecode 0x60013e62#32 = some (4, ⟨.BLTU .a0 .a4 (.int64 (-18))⟩) := by decide

private theorem ms_head_loop (env : MmioEnv 32) {base : BitVec 32} {m : Nat}
    {b0 : Nat → UInt8} {fr : Mem 32 → Prop} {cal : CalleeRegs} {ra a2v a4v a6v : BitVec 32}
    {st : MmioState 32} (hPos : 0 < m) (hSr : InSramSpan base m)
    (hLay : Bao1xMmioMemLayout st.mach.data.dmem)
    (hPc : st.mach.pc = pc64 0x60013e16#32)
    (hA1 : st.mach.data.regs.get .a1 = 0#32) (hA2 : st.mach.data.regs.get .a2 = a2v)
    (hA3 : st.mach.data.regs.get .a3 = base) (hA4 : st.mach.data.regs.get .a4 = a4v)
    (hA5 : st.mach.data.regs.get .a5 = BitVec.ofNat 32 m)
    (hA6 : st.mach.data.regs.get .a6 = a6v) (hRa : st.mach.data.regs.get .ra = ra)
    (hCal : rfCalleeRegs st.mach.data.regs = cal)
    (hMem : st.mach.data.dmem =⋆ (CryptoRegionV2.byte base m b0).asSep ⋆ fr) :
    ∃ k st', Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧
      st'.mach.pc = pc64 0x60013e20#32 ∧ st'.mach.data.regs.get .a1 = 0#32 ∧
      st'.mach.data.regs.get .a2 = a2v ∧ st'.mach.data.regs.get .a4 = a4v ∧
      st'.mach.data.regs.get .a6 = a6v ∧ st'.mach.data.regs.get .ra = ra ∧
      st'.mach.data.regs.get .sp = st.mach.data.regs.get .sp ∧
      rfCalleeRegs st'.mach.data.regs = cal ∧ Bao1xMmioMemLayout st'.mach.data.dmem ∧
      (st'.mach.data.dmem =⋆ (CryptoRegionV2.byte base m (fun _ => 0)).asSep ⋆ fr) := by
  have hT1 := chk_ms_tr1; have hBr := chk_ms_br
  have hNW := inSramSpan_noWrap hSr; let sp0 := st.mach.data.regs.get .sp
  have hmLt : m < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_add_left m base.toNat) hNW
  let curB (i : Nat) : Nat → UInt8 := fun j => if j < i then 0 else b0 j
  let Inv (i : Nat) (s : MmioState 32) : Prop :=
    i ≤ m ∧ s.mmioLog = st.mmioLog ∧
    s.mach.pc = pc64 (if i < m then 0x60013e16#32 else 0x60013e20#32) ∧
    s.mach.data.regs.get .a1 = 0#32 ∧ s.mach.data.regs.get .a2 = a2v ∧
    s.mach.data.regs.get .a3 = base + BitVec.ofNat 32 i ∧ s.mach.data.regs.get .a4 = a4v ∧
    s.mach.data.regs.get .a5 = BitVec.ofNat 32 (m - i) ∧ s.mach.data.regs.get .a6 = a6v ∧
    s.mach.data.regs.get .ra = ra ∧ s.mach.data.regs.get .sp = sp0 ∧
    rfCalleeRegs s.mach.data.regs = cal ∧ Bao1xMmioMemLayout s.mach.data.dmem ∧
    (s.mach.data.dmem =⋆ (CryptoRegionV2.byte base m (curB i)).asSep ⋆ fr)
  have hStep : ∀ i s, Inv i s → i < m → ∃ k s', Boot0Steps env k s s' ∧ Inv (i + 1) s' := by
    intro i s ⟨_, hL, hP, h1, h2, h3, h4, h5, h6, hR, hSpI, hC, hLy, hM⟩ hi
    simp only [hi, ↓reduceIte] at hP
    let ms0 : CryptoMemV2 := ⟨.byte base m (curB i), .empty, .empty, .empty, .empty, .empty⟩
    let rs0 := mkCryptoRegsV2 s.mach.data.regs
      [(.a1, .val 0#32), (.a3, .ptr 0 base (BitVec.ofNat 32 i))]
    have hAg0 : rs0.agrees ms0 s.mach.data.regs := by
      apply mkCryptoRegsV2_agrees; intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨(fun h => by cases h), h1, trivial⟩
      · exact ⟨(fun h => by cases h), h3, rfl⟩
    have hOffNat : (BitVec.ofNat 32 i).toNat = i := Nat.mod_eq_of_lt (Nat.lt_trans hi hmLt)
    have hSb := symV2_sb0_byte_vr 4 .a1 .a3 0x60013e16#32 base 0#32 0 m (curB i)
      (BitVec.ofNat 32 i) rs0 ms0 rfl rfl rfl (by rw [hOffNat]; exact hi)
    have hRun1 : cryptoSymTraceV2W (fun t => t == 0) tr_ms_hsb ⟨0x60013e16#32, rs0, ms0⟩ =
        some ⟨0x60013e1a#32, rs0,
          ms0.set 0 (.byte base m (fun j => if j == i then 0 else curB i j))⟩ := by
      have h := cryptoSymTraceV2W_sb0_run (rs2 := .a1) (breg := .a3) (pc := 0x60013e16#32)
        (sz := 4) (rs0 := rs0) (ms0 := ms0) rfl hSb
      rw [hOffNat] at h; exact h
    have hM0 : ms0.Matches fr s.mach.data.dmem := cryptoMemV2_mk1_matches (Nat.le_of_lt hNW) hM
    have hSr0 : ms0.InSramMask (fun t => t == 0) := inSramMask_mk0 hSr
    rcases cryptoSymTraceV2W_sound env (fun t => t == 0) tr_ms_hsb
      (cs := ⟨0x60013e16#32, rs0, ms0⟩) (frame := fr) (st := s) hT1.2.2.2.1
      ⟨hP, hAg0, hM0⟩ hSr0 hLy hRun1 with ⟨sa, hBa, hLa, ⟨hPa, hRa', hMa⟩, _, hLya, _⟩
    let rfa := sa.mach.data.regs
    rcases symV2W_alu_s1 env tr_ms_hinc hT1.2.2.2.2.1 rfl 0x60013e1e#32
      { rfAluSnap rfa with
        a3 := rfa.X13 + 1#32, a5 := rfa.X15 + (-1 : Int64).toBitVec.setWidth 32 } hPa hLya rfl
      with ⟨s1, hB1, hL1, hP1, hD1, hLy1, hSn1⟩
    have hSub : BitVec.ofNat 32 (m - i) + (-1 : Int64).toBitVec.setWidth 32 =
        BitVec.ofNat 32 (m - (i + 1)) := by
      rw [nat_sub_eq_succ_mb hi]; exact bv32_add_neg1_succ (m - (i + 1))
    rcases boot0Step_bne env hP1 hBr.2.2.1 (by decide) with ⟨s2, hS2, hL2, hP2, hR2, hD2⟩
    have hSa5 : sa.mach.data.regs.get .a5 = s.mach.data.regs.get .a5 := (hRa' .a5).1
    have hSa3 : sa.mach.data.regs.get .a3 = base + BitVec.ofNat 32 i := (hRa' .a3).1
    have hA5_1 : s1.mach.data.regs.get .a5 = BitVec.ofNat 32 (m - (i + 1)) := by
      rw [aSn5 hSn1]; change sa.mach.data.regs.get .a5 + _ = _; rw [hSa5, h5]; exact hSub
    have hA3_1 : s1.mach.data.regs.get .a3 = base + BitVec.ofNat 32 (i + 1) := by
      rw [aSn3 hSn1]; change sa.mach.data.regs.get .a3 + 1#32 = _
      rw [hSa3, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hZero : s1.mach.data.regs.get .x0 = 0#32 := rfl
    have hP2' : s2.mach.pc = pc64 (if i + 1 < m then 0x60013e16#32 else 0x60013e20#32) := by
      rw [hP2, hA5_1, hZero]
      by_cases hlt : i + 1 < m
      · have hNe := bv32_bne_zero_of_pos_mb (Nat.sub_pos_of_lt hlt)
          (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hmLt)
        simp only [hNe, hlt, ↓reduceIte]; rfl
      · have hEq0 : m - (i + 1) = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_lt hlt)
        simp only [hEq0, hlt, ↓reduceIte]; rfl
    have hM2 : s2.mach.data.dmem =⋆ (CryptoRegionV2.byte base m (curB (i + 1))).asSep ⋆ fr := by
      rw [hD2, hD1]
      have hU := (cryptoMemV2_mk1_unmatch hMa).2
      rw [byteRegionV2_congr base m (fun j => if j == i then 0 else curB i j) (curB (i + 1))
        (fun j _ => by
          dsimp only [curB]
          by_cases hj : j = i
          · subst hj; simp only [beq_self_eq_true, Nat.lt_succ_self, ↓reduceIte]
          · simp only [beq_iff_eq, hj, nat_lt_succ_of_ne_mb hj, ↓reduceIte])] at hU
      exact hU
    have hCal2 : rfCalleeRegs s2.mach.data.regs = cal := by
      rw [hR2]; exact (aSnCal hSn1).trans ((calleeRegs_rf_eq hRa' rfl).trans hC)
    refine ⟨_, s2, (hBa.trans hB1).trans (boot0Steps_one hS2), hi,
      hL2.trans (hL1.trans (hLa.trans hL)), hP2',
      by rw [hR2]; exact (aSn1 hSn1).trans (hRa' .a1).1,
      by rw [hR2]; exact (aSn2 hSn1).trans ((hRa' .a2).1.trans h2),
      by rw [hR2]; exact hA3_1,
      by rw [hR2]; exact (aSn4 hSn1).trans ((hRa' .a4).1.trans h4),
      by rw [hR2]; exact hA5_1,
      by rw [hR2]; exact (aSn6 hSn1).trans ((hRa' .a6).1.trans h6),
      by rw [hR2]; exact (aSnRa hSn1).trans ((hRa' .ra).1.trans hR),
      by rw [hR2]; exact (aSnSp hSn1).trans ((hRa' .sp).1.trans hSpI), hCal2, hD2 ▸ hLy1, hM2⟩
  rcases boot0Loop_iter_vr hStep m 0 st (by rw [Nat.zero_add]; exact Nat.le_refl m)
      ⟨Nat.zero_le m, rfl, by simp only [hPos, ↓reduceIte, hPc], hA1, hA2,
       by rw [hA3]; exact (BitVec.add_zero _).symm, hA4, hA5, hA6, hRa, rfl, hCal, hLay, by
         rw [byteRegionV2_congr base m (curB 0) b0 (fun j _ => by
           dsimp only [curB]; simp only [Nat.not_lt_zero, ↓reduceIte])]
         exact hMem⟩ with ⟨k, sEnd, hB, _, hL, hP, h1, h2, _, h4, _, h6, hR, hSpE, hC, hLyE, hME⟩
  simp only [Nat.zero_add, Nat.lt_irrefl, ↓reduceIte] at hP hME
  rw [byteRegionV2_congr base m (curB m) (fun _ => 0)
    (fun j hj => by dsimp only [curB]; simp only [hj, ↓reduceIte])] at hME
  exact ⟨k, sEnd, hB, hL, hP, h1, h2, h4, h6, hR, hSpE, hC, hLyE, hME⟩

private theorem ms_tail_loop (env : MmioEnv 32) {base : BitVec 32} {m : Nat}
    {b0 : Nat → UInt8} {fr : Mem 32 → Prop} {cal : CalleeRegs} {ra : BitVec 32}
    {st : MmioState 32} (hPos : 0 < m) (hSr : InSramSpan base m)
    (hLay : Bao1xMmioMemLayout st.mach.data.dmem)
    (hPc : st.mach.pc = pc64 0x60013e50#32)
    (hA1 : st.mach.data.regs.get .a1 = 0#32)
    (hA2 : st.mach.data.regs.get .a2 = BitVec.ofNat 32 m)
    (hA3 : st.mach.data.regs.get .a3 = base) (hRa : st.mach.data.regs.get .ra = ra)
    (hCal : rfCalleeRegs st.mach.data.regs = cal)
    (hMem : st.mach.data.dmem =⋆ (CryptoRegionV2.byte base m b0).asSep ⋆ fr) :
    ∃ k st', Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧
      st'.mach.pc = pc64 0x60013e5a#32 ∧ st'.mach.data.regs.get .ra = ra ∧
      st'.mach.data.regs.get .sp = st.mach.data.regs.get .sp ∧
      rfCalleeRegs st'.mach.data.regs = cal ∧ Bao1xMmioMemLayout st'.mach.data.dmem ∧
      (st'.mach.data.dmem =⋆ (CryptoRegionV2.byte base m (fun _ => 0)).asSep ⋆ fr) := by
  have hT2 := chk_ms_tr2; have hBr := chk_ms_br
  have hNW := inSramSpan_noWrap hSr; let sp0 := st.mach.data.regs.get .sp
  have hmLt : m < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_add_left m base.toNat) hNW
  let curB (i : Nat) : Nat → UInt8 := fun j => if j < i then 0 else b0 j
  let Inv (i : Nat) (s : MmioState 32) : Prop :=
    i ≤ m ∧ s.mmioLog = st.mmioLog ∧
    s.mach.pc = pc64 (if i < m then 0x60013e50#32 else 0x60013e5a#32) ∧
    s.mach.data.regs.get .a1 = 0#32 ∧ s.mach.data.regs.get .a2 = BitVec.ofNat 32 (m - i) ∧
    s.mach.data.regs.get .a3 = base + BitVec.ofNat 32 i ∧ s.mach.data.regs.get .ra = ra ∧
    s.mach.data.regs.get .sp = sp0 ∧ rfCalleeRegs s.mach.data.regs = cal ∧
    Bao1xMmioMemLayout s.mach.data.dmem ∧
    (s.mach.data.dmem =⋆ (CryptoRegionV2.byte base m (curB i)).asSep ⋆ fr)
  have hStep : ∀ i s, Inv i s → i < m → ∃ k s', Boot0Steps env k s s' ∧ Inv (i + 1) s' := by
    intro i s ⟨_, hL, hP, h1, h2, h3, hR, hSpI, hC, hLy, hM⟩ hi
    simp only [hi, ↓reduceIte] at hP
    let ms0 : CryptoMemV2 := ⟨.byte base m (curB i), .empty, .empty, .empty, .empty, .empty⟩
    let rs0 := mkCryptoRegsV2 s.mach.data.regs
      [(.a1, .val 0#32), (.a3, .ptr 0 base (BitVec.ofNat 32 i))]
    have hAg0 : rs0.agrees ms0 s.mach.data.regs := by
      apply mkCryptoRegsV2_agrees; intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨(fun h => by cases h), h1, trivial⟩
      · exact ⟨(fun h => by cases h), h3, rfl⟩
    have hOffNat : (BitVec.ofNat 32 i).toNat = i := Nat.mod_eq_of_lt (Nat.lt_trans hi hmLt)
    have hSb := symV2_sb0_byte_vr 4 .a1 .a3 0x60013e50#32 base 0#32 0 m (curB i)
      (BitVec.ofNat 32 i) rs0 ms0 rfl rfl rfl (by rw [hOffNat]; exact hi)
    have hRun1 : cryptoSymTraceV2W (fun t => t == 0) tr_ms_tsb ⟨0x60013e50#32, rs0, ms0⟩ =
        some ⟨0x60013e54#32, rs0,
          ms0.set 0 (.byte base m (fun j => if j == i then 0 else curB i j))⟩ := by
      have h := cryptoSymTraceV2W_sb0_run (rs2 := .a1) (breg := .a3) (pc := 0x60013e50#32)
        (sz := 4) (rs0 := rs0) (ms0 := ms0) rfl hSb
      rw [hOffNat] at h; exact h
    have hM0 : ms0.Matches fr s.mach.data.dmem := cryptoMemV2_mk1_matches (Nat.le_of_lt hNW) hM
    have hSr0 : ms0.InSramMask (fun t => t == 0) := inSramMask_mk0 hSr
    rcases cryptoSymTraceV2W_sound env (fun t => t == 0) tr_ms_tsb
      (cs := ⟨0x60013e50#32, rs0, ms0⟩) (frame := fr) (st := s) hT2.2.2.2.1
      ⟨hP, hAg0, hM0⟩ hSr0 hLy hRun1 with ⟨sa, hBa, hLa, ⟨hPa, hRa', hMa⟩, _, hLya, _⟩
    let rfa := sa.mach.data.regs
    rcases symV2W_alu_s1 env tr_ms_tinc hT2.2.2.2.2.1 rfl 0x60013e58#32
      { rfAluSnap rfa with
        a2 := rfa.X12 + (-1 : Int64).toBitVec.setWidth 32, a3 := rfa.X13 + 1#32 } hPa hLya rfl
      with ⟨s1, hB1, hL1, hP1, hD1, hLy1, hSn1⟩
    have hSub : BitVec.ofNat 32 (m - i) + (-1 : Int64).toBitVec.setWidth 32 =
        BitVec.ofNat 32 (m - (i + 1)) := by
      rw [nat_sub_eq_succ_mb hi]; exact bv32_add_neg1_succ (m - (i + 1))
    rcases boot0Step_bne env hP1 hBr.2.2.2.2.2.2.1 (by decide) with ⟨s2, hS2, hL2, hP2, hR2, hD2⟩
    have hSa2 : sa.mach.data.regs.get .a2 = s.mach.data.regs.get .a2 := (hRa' .a2).1
    have hSa3 : sa.mach.data.regs.get .a3 = base + BitVec.ofNat 32 i := (hRa' .a3).1
    have hA2_1 : s1.mach.data.regs.get .a2 = BitVec.ofNat 32 (m - (i + 1)) := by
      rw [aSn2 hSn1]; change sa.mach.data.regs.get .a2 + _ = _; rw [hSa2, h2]; exact hSub
    have hA3_1 : s1.mach.data.regs.get .a3 = base + BitVec.ofNat 32 (i + 1) := by
      rw [aSn3 hSn1]; change sa.mach.data.regs.get .a3 + 1#32 = _
      rw [hSa3, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hZero : s1.mach.data.regs.get .x0 = 0#32 := rfl
    have hP2' : s2.mach.pc = pc64 (if i + 1 < m then 0x60013e50#32 else 0x60013e5a#32) := by
      rw [hP2, hA2_1, hZero]
      by_cases hlt : i + 1 < m
      · have hNe := bv32_bne_zero_of_pos_mb (Nat.sub_pos_of_lt hlt)
          (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hmLt)
        simp only [hNe, hlt, ↓reduceIte]; rfl
      · have hEq0 : m - (i + 1) = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_lt hlt)
        simp only [hEq0, hlt, ↓reduceIte]; rfl
    have hM2 : s2.mach.data.dmem =⋆ (CryptoRegionV2.byte base m (curB (i + 1))).asSep ⋆ fr := by
      rw [hD2, hD1]; have hU := (cryptoMemV2_mk1_unmatch hMa).2
      rw [byteRegionV2_congr base m (fun j => if j == i then 0 else curB i j) (curB (i + 1))
        (fun j _ => by
          dsimp only [curB]
          by_cases hj : j = i
          · subst hj; simp only [beq_self_eq_true, Nat.lt_succ_self, ↓reduceIte]
          · simp only [beq_iff_eq, hj, nat_lt_succ_of_ne_mb hj, ↓reduceIte])] at hU
      exact hU
    refine ⟨_, s2, (hBa.trans hB1).trans (boot0Steps_one hS2), hi,
      hL2.trans (hL1.trans (hLa.trans hL)), hP2',
      by rw [hR2]; exact (aSn1 hSn1).trans (hRa' .a1).1, by rw [hR2]; exact hA2_1,
      by rw [hR2]; exact hA3_1,
      by rw [hR2]; exact (aSnRa hSn1).trans ((hRa' .ra).1.trans hR),
      by rw [hR2]; exact (aSnSp hSn1).trans ((hRa' .sp).1.trans hSpI),
      by rw [hR2]; exact (aSnCal hSn1).trans ((calleeRegs_rf_eq hRa' rfl).trans hC),
      hD2 ▸ hLy1, hM2⟩
  rcases boot0Loop_iter_vr hStep m 0 st (by rw [Nat.zero_add]; exact Nat.le_refl m)
      ⟨Nat.zero_le m, rfl, by simp only [hPos, ↓reduceIte, hPc], hA1, hA2,
       by rw [hA3]; exact (BitVec.add_zero _).symm, hRa, rfl, hCal, hLay, by
         rw [byteRegionV2_congr base m (curB 0) b0 (fun j _ => by
           dsimp only [curB]; simp only [Nat.not_lt_zero, ↓reduceIte])]
         exact hMem⟩ with ⟨k, sEnd, hB, _, hL, hP, _, _, _, hR, hSpE, hC, hLyE, hME⟩
  simp only [Nat.zero_add, Nat.lt_irrefl, ↓reduceIte] at hP hME
  rw [byteRegionV2_congr base m (curB m) (fun _ => 0)
    (fun j hj => by dsimp only [curB]; simp only [hj, ↓reduceIte])] at hME
  exact ⟨k, sEnd, hB, hL, hP, hR, hSpE, hC, hLyE, hME⟩

private theorem ms_word_loop (env : MmioEnv 32) {base : BitVec 32} {nW : Nat}
    {w0 : Nat → BitVec 32} {fr : Mem 32 → Prop} {cal : CalleeRegs} {ra a2v : BitVec 32}
    {st : MmioState 32} (hPos : 0 < nW) (hAl : base.toNat % 4 = 0)
    (hSr : InSramSpan base (4 * nW)) (hLay : Bao1xMmioMemLayout st.mach.data.dmem)
    (hPc : st.mach.pc = pc64 0x60013e3e#32)
    (hA1 : st.mach.data.regs.get .a1 = 0#32) (hA2 : st.mach.data.regs.get .a2 = a2v)
    (hA3 : st.mach.data.regs.get .a3 = base + BitVec.ofNat 32 (4 * nW))
    (hA4 : st.mach.data.regs.get .a4 = base) (hA5 : st.mach.data.regs.get .a5 = 0#32)
    (hRa : st.mach.data.regs.get .ra = ra) (hCal : rfCalleeRegs st.mach.data.regs = cal)
    (hMem : st.mach.data.dmem =⋆ (CryptoRegionV2.word base nW w0).asSep ⋆ fr) :
    ∃ k st', Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧
      st'.mach.pc = pc64 0x60013e46#32 ∧ st'.mach.data.regs.get .a1 = 0#32 ∧
      st'.mach.data.regs.get .a2 = a2v ∧
      st'.mach.data.regs.get .a3 = base + BitVec.ofNat 32 (4 * nW) ∧
      st'.mach.data.regs.get .ra = ra ∧ st'.mach.data.regs.get .sp = st.mach.data.regs.get .sp ∧
      rfCalleeRegs st'.mach.data.regs = cal ∧ Bao1xMmioMemLayout st'.mach.data.dmem ∧
      (st'.mach.data.dmem =⋆ (CryptoRegionV2.word base nW (fun _ => 0#32)).asSep ⋆ fr) := by
  have hT2 := chk_ms_tr2; have hBr := chk_ms_br
  have hNW := inSramSpan_noWrap hSr; let sp0 := st.mach.data.regs.get .sp
  have h4nLt : 4 * nW < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_add_left _ base.toNat) hNW
  let endP := base + BitVec.ofNat 32 (4 * nW)
  let curW (i : Nat) : Nat → BitVec 32 := fun j => if j < i then 0#32 else w0 j
  let Inv (i : Nat) (s : MmioState 32) : Prop :=
    i ≤ nW ∧ s.mmioLog = st.mmioLog ∧
    s.mach.pc = pc64 (if i < nW then 0x60013e3e#32 else 0x60013e46#32) ∧
    s.mach.data.regs.get .a1 = 0#32 ∧ s.mach.data.regs.get .a2 = a2v ∧
    s.mach.data.regs.get .a3 = endP ∧ s.mach.data.regs.get .a4 = base + BitVec.ofNat 32 (4 * i) ∧
    s.mach.data.regs.get .a5 = 0#32 ∧ s.mach.data.regs.get .ra = ra ∧
    s.mach.data.regs.get .sp = sp0 ∧ rfCalleeRegs s.mach.data.regs = cal ∧
    Bao1xMmioMemLayout s.mach.data.dmem ∧
    (s.mach.data.dmem =⋆ (CryptoRegionV2.word base nW (curW i)).asSep ⋆ fr)
  have hStep : ∀ i s, Inv i s → i < nW → ∃ k s', Boot0Steps env k s s' ∧ Inv (i + 1) s' := by
    intro i s ⟨_, hL, hP, h1, h2, h3, h4, h5, hR, hSpI, hC, hLy, hM⟩ hi
    simp only [hi, ↓reduceIte] at hP
    let ms0 : CryptoMemV2 := ⟨.word base nW (curW i), .empty, .empty, .empty, .empty, .empty⟩
    let rs0 := mkCryptoRegsV2 s.mach.data.regs
      [(.a4, .ptr 0 base (BitVec.ofNat 32 (4 * i))), (.a5, .val 0#32)]
    have hAg0 : rs0.agrees ms0 s.mach.data.regs := by
      apply mkCryptoRegsV2_agrees; intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨(fun h => by cases h), h4, rfl⟩
      · exact ⟨(fun h => by cases h), h5, trivial⟩
    have hOffNat : (BitVec.ofNat 32 (4 * i)).toNat = 4 * i :=
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hi (by decide)) h4nLt)
    have hSw := symV2_sw0_word 2 .a5 .a4 0x60013e3e#32 base 0#32 0 nW (curW i)
      (BitVec.ofNat 32 (4 * i)) rs0 ms0 rfl rfl rfl
      (by rw [hOffNat]; exact Nat.mul_mod_right 4 i)
      (by rw [hOffNat]; exact nat_mul4_add4_le_mb hi)
    have hRun1 : cryptoSymTraceV2W (fun t => t == 0) tr_ms_wsw ⟨0x60013e3e#32, rs0, ms0⟩ =
        some ⟨0x60013e40#32, rs0,
          ms0.set 0 (.word base nW (fun j => if j == i then 0#32 else curW i j))⟩ := by
      have h := cryptoSymTraceV2W_sw0_run (rs2 := .a5) (breg := .a4) (pc := 0x60013e3e#32)
        (sz := 2) (rs0 := rs0) (ms0 := ms0) rfl hSw
      rw [hOffNat, Nat.mul_div_right i (by decide)] at h; exact h
    have hM0 : ms0.Matches fr s.mach.data.dmem :=
      cryptoMemV2_mk1_matches ⟨hAl, Nat.le_of_lt hNW⟩ hM
    have hSr0 : ms0.InSramMask (fun t => t == 0) := inSramMask_mk0 hSr
    rcases cryptoSymTraceV2W_sound env (fun t => t == 0) tr_ms_wsw
      (cs := ⟨0x60013e3e#32, rs0, ms0⟩) (frame := fr) (st := s) hT2.1
      ⟨hP, hAg0, hM0⟩ hSr0 hLy hRun1 with ⟨sa, hBa, hLa, ⟨hPa, hRa', hMa⟩, _, hLya, _⟩
    let rfa := sa.mach.data.regs
    rcases symV2W_alu_s1 env tr_ms_winc hT2.2.1 rfl 0x60013e42#32
      { rfAluSnap rfa with a4 := rfa.X14 + 4#32 } hPa hLya rfl
      with ⟨s1, hB1, hL1, hP1, hD1, hLy1, hSn1⟩
    have hSa4 : sa.mach.data.regs.get .a4 = base + BitVec.ofNat 32 (4 * i) := (hRa' .a4).1
    have hA4_1 : s1.mach.data.regs.get .a4 = base + BitVec.ofNat 32 (4 * (i + 1)) := by
      rw [aSn4 hSn1]; change sa.mach.data.regs.get .a4 + 4#32 = _
      rw [hSa4, BitVec.add_assoc, show BitVec.ofNat 32 (4 * i) + 4#32 =
        BitVec.ofNat 32 (4 * (i + 1)) by rw [Nat.mul_add, BitVec.ofNat_add]]
    have hA3_1 : s1.mach.data.regs.get .a3 = endP := (aSn3 hSn1).trans ((hRa' .a3).1.trans h3)
    rcases boot0Step_bltu env hP1 hBr.2.2.2.2.1 (by decide) with ⟨s2, hS2, hL2, hP2, hR2, hD2⟩
    have hUlt : (s1.mach.data.regs.get .a4).ult (s1.mach.data.regs.get .a3) =
        decide (i + 1 < nW) := by
      rw [hA4_1, hA3_1, BitVec.ult_eq_decide,
          bv32_add_ofNat_toNat_vr (nat_add_mul4_lt_mb hNW hi),
          bv32_add_ofNat_toNat_vr hNW]
      by_cases hlt : i + 1 < nW
      · rw [decide_eq_true (nat_add_mul4_lt_iff_mb.mpr hlt), decide_eq_true hlt]
      · rw [decide_eq_false (fun h => hlt (nat_add_mul4_lt_iff_mb.mp h)), decide_eq_false hlt]
    have hP2' : s2.mach.pc = pc64 (if i + 1 < nW then 0x60013e3e#32 else 0x60013e46#32) := by
      rw [hP2, hUlt]
      by_cases hlt : i + 1 < nW <;>
        simp only [hlt, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] <;> rfl
    have hM2 : s2.mach.data.dmem =⋆ (CryptoRegionV2.word base nW (curW (i + 1))).asSep ⋆ fr := by
      rw [hD2, hD1]; have hU := (cryptoMemV2_mk1_unmatch hMa).2
      rw [wordRegionV2_congr base nW (fun j => if j == i then 0#32 else curW i j) (curW (i + 1))
        (fun j _ => by
          dsimp only [curW]
          by_cases hj : j = i
          · subst hj; simp only [beq_self_eq_true, Nat.lt_succ_self, ↓reduceIte]
          · simp only [beq_iff_eq, hj, nat_lt_succ_of_ne_mb hj, ↓reduceIte])] at hU
      exact hU
    refine ⟨_, s2, (hBa.trans hB1).trans (boot0Steps_one hS2), hi,
      hL2.trans (hL1.trans (hLa.trans hL)), hP2',
      by rw [hR2]; exact (aSn1 hSn1).trans ((hRa' .a1).1.trans h1),
      by rw [hR2]; exact (aSn2 hSn1).trans ((hRa' .a2).1.trans h2),
      by rw [hR2]; exact hA3_1, by rw [hR2]; exact hA4_1,
      by rw [hR2]; exact (aSn5 hSn1).trans (hRa' .a5).1,
      by rw [hR2]; exact (aSnRa hSn1).trans ((hRa' .ra).1.trans hR),
      by rw [hR2]; exact (aSnSp hSn1).trans ((hRa' .sp).1.trans hSpI),
      by rw [hR2]; exact (aSnCal hSn1).trans ((calleeRegs_rf_eq hRa' rfl).trans hC),
      hD2 ▸ hLy1, hM2⟩
  rcases boot0Loop_iter_vr hStep nW 0 st (by rw [Nat.zero_add]; exact Nat.le_refl nW)
      ⟨Nat.zero_le nW, rfl, by simp only [hPos, ↓reduceIte, hPc], hA1, hA2, hA3,
       by rw [hA4]; exact (BitVec.add_zero _).symm, hA5, hRa, rfl, hCal, hLay, by
         rw [wordRegionV2_congr base nW (curW 0) w0 (fun j _ => by
           dsimp only [curW]; simp only [Nat.not_lt_zero, ↓reduceIte])]
         exact hMem⟩ with ⟨k, sEnd, hB, _, hL, hP, h1, h2, h3, _, _, hR, hSpE, hC, hLyE, hME⟩
  simp only [Nat.zero_add, Nat.lt_irrefl, ↓reduceIte] at hP hME
  rw [wordRegionV2_congr base nW (curW nW) (fun _ => 0#32)
    (fun j hj => by dsimp only [curW]; simp only [hj, ↓reduceIte])] at hME
  exact ⟨k, sEnd, hB, hL, hP, h1, h2, h3, hR, hSpE, hC, hLyE, hME⟩

/-- `BitVec.ofNat 32 x &&& (-4) = BitVec.ofNat 32 (4 * (x / 4))` for `x < 2 ^ 32`. -/
theorem bv32_and_neg4_eq {x : Nat} (hx : x < 2 ^ 32) :
    BitVec.ofNat 32 x &&& (-4 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * (x / 4)) := by
  have h4qLt : 4 * (x / 4) < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.mul_div_le x 4) hx
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt h4qLt]
  have hM : ((-4 : Int64).toBitVec.setWidth 32).toNat = 2 ^ 32 - 4 := by decide
  rw [hM]; apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_and]
  by_cases hk2 : k < 2
  · cases k with
    | zero =>
      rw [show (2 ^ 32 - 4 : Nat).testBit 0 = false by decide, Bool.and_false,
          Nat.testBit_zero, nat_mod2_of_mod4 (Nat.mul_mod_right 4 (x / 4))]; rfl
    | succ j =>
      cases j with
      | zero =>
        rw [show (2 ^ 32 - 4 : Nat).testBit 1 = false by decide, Bool.and_false,
            Nat.testBit_succ, Nat.testBit_zero,
            nat_div2_mod2_of_mod4 (Nat.mul_mod_right 4 (x / 4))]; rfl
      | succ m => exact absurd hk2 (Nat.not_lt.mpr (Nat.add_le_add_right (Nat.zero_le m) 2))
  · by_cases hk32 : k < 32
    · have hkGe2 : 2 ≤ k := Nat.le_of_not_lt hk2
      have hk' : k = 2 + (k - 2) := (Nat.add_sub_of_le hkGe2).symm
      have hbit : (2 ^ 32 - 4).testBit k = true := by
        rw [show (2 ^ 32 - 4 : Nat) = 4 * (2 ^ 30 - 1) by decide,
            Nat.testBit, Nat.shiftRight_eq_div_pow, hk', Nat.pow_add, ← Nat.div_div_eq_div_mul,
            show 2 ^ 2 = 4 from rfl, Nat.mul_div_cancel_left _ (by decide)]
        have h1 := Nat.testBit_two_pow_sub_one (n := 30) (i := k - 2)
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow] at h1
        rw [h1]; exact decide_eq_true (Nat.sub_lt_left_of_lt_add hkGe2 hk32)
      rw [hbit, Bool.and_true, Nat.testBit, Nat.testBit,
          Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hk', Nat.pow_add,
          ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
          show 2 ^ 2 = 4 from rfl, Nat.mul_div_cancel_left _ (by decide)]
    · have hPow : 2 ^ 32 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hk32)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx hPow),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h4qLt hPow), Bool.false_and]

/-- `(0#32 - dst) &&& 3#32 = BitVec.ofNat 32 ((4 - dst.toNat % 4) % 4)`. -/
theorem bv32_neg_and3_eq (dst : BitVec 32) :
    (0#32 - dst) &&& 3#32 = BitVec.ofNat 32 ((4 - dst.toNat % 4) % 4) := by
  have hModLt : (4 - dst.toNat % 4) % 4 < 4 := Nat.mod_lt _ (by decide)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_sub, show (0#32 : BitVec 32).toNat = 0 from rfl,
      show (3#32 : BitVec 32).toNat = 3 from rfl, BitVec.toNat_ofNat,
      show (3 : Nat) = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (Nat.lt_trans hModLt (by decide)), Nat.add_zero]
  cases hd : dst.toNat with
  | zero => decide
  | succ m =>
    have hPos : 0 < m + 1 := Nat.succ_pos m
    have hLt : m + 1 < 2 ^ 32 := hd ▸ dst.isLt
    rw [Nat.mod_eq_of_lt (Nat.sub_lt (by decide : 0 < 2 ^ 32) hPos)]
    have hq : (m + 1) / 4 < 2 ^ 30 := Nat.div_lt_of_lt_mul (show m + 1 < 2 ^ 30 * 4 from hLt)
    have hr : (m + 1) % 4 < 4 := Nat.mod_lt _ (by decide)
    have hq1 : (m + 1) / 4 + 1 ≤ 2 ^ 30 := hq
    have hSub : 2 ^ 32 - (m + 1) = 4 * (2 ^ 30 - ((m + 1) / 4 + 1)) + (4 - (m + 1) % 4) := by
      have h1 : 4 * (2 ^ 30 - ((m + 1) / 4 + 1)) + (4 - (m + 1) % 4) + (m + 1) = 2 ^ 32 := by
        calc 4 * (2 ^ 30 - ((m + 1) / 4 + 1)) + (4 - (m + 1) % 4) + (m + 1)
          _ = 4 * (2 ^ 30 - ((m + 1) / 4 + 1)) + (4 - (m + 1) % 4) +
                (4 * ((m + 1) / 4) + (m + 1) % 4) := by rw [Nat.div_add_mod]
          _ = 4 * (2 ^ 30 - ((m + 1) / 4 + 1)) + 4 * ((m + 1) / 4) +
                (4 - (m + 1) % 4 + (m + 1) % 4) := by ac_rfl
          _ = 4 * (2 ^ 30 - ((m + 1) / 4 + 1) + ((m + 1) / 4) + 1) := by
                rw [Nat.sub_add_cancel (Nat.le_of_lt hr), ← Nat.mul_add, ← Nat.mul_succ]
          _ = 4 * 2 ^ 30 := by
                rw [Nat.add_assoc, Nat.sub_add_cancel hq1]
          _ = 2 ^ 32 := rfl
      exact (Nat.eq_sub_of_add_eq h1).symm
    rw [hSub, Nat.mul_add_mod]

/-- `wordBytes (fun _ => 0#32) i = 0`. -/
theorem wordBytes_zero_eq (i : Nat) : wordBytes (fun _ => 0#32) i = 0 := by
  unfold wordBytes; simp only [BitVec.toInt_zero]
  change ([0, 0, 0, 0] : List UInt8).getD (i % 4) 0 = 0
  match h : i % 4 with
  | 0 | 1 | 2 | 3 => rfl
  | k + 4 =>
    have hm := Nat.mod_lt i (by decide : 0 < 4)
    rw [h] at hm; exact absurd hm (Nat.not_lt.mpr (Nat.le_add_left 4 k))

/-- **Zero-Assumption General `memset(dst, 0, n)` (`0x6001_3dfc`, all 35 insns, `<= std3`):**
Works for **ANY** `dst` alignment and **ANY** `n < 2 ^ 32` in SRAM, preserving `mmioLog`,
`rvCalleeSaved`, `sp`, and `Bao1xMmioMemLayout`. -/
theorem bao1xBoot0_memset_zero_any (env : MmioEnv 32) (st : MmioState 32) (frame : Mem 32 → Prop)
    (dst ra : BitVec 32) (n : Nat) (dstInit : Nat → UInt8)
    (hLay : Bao1xMmioMemLayout st.mach.data.dmem)
    (hPc : st.mach.pc = pc64 PC_MEMSET)
    (hA0 : st.mach.data.regs.get .a0 = dst) (hA1 : st.mach.data.regs.get .a1 = 0#32)
    (hA2 : st.mach.data.regs.get .a2 = BitVec.ofNat 32 n)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSr : InSramSpan dst n)
    (hMem : st.mach.data.dmem =⋆ (CryptoRegionV2.byte dst n dstInit).asSep ⋆ frame) :
    ∃ (k : Nat) (st' : MmioState 32),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = st.mach.data.regs.get .sp ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      Bao1xMmioMemLayout st'.mach.data.dmem ∧
      (st'.mach.data.dmem =⋆ (CryptoRegionV2.byte dst n (fun _ => 0)).asSep ⋆ frame) := by
  have hT1 := chk_ms_tr1; have hT2 := chk_ms_tr2; have hBr := chk_ms_br
  have hNW := inSramSpan_noWrap hSr
  have hnLt : n < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_add_left n dst.toNat) hNW
  let rf0 := st.mach.data.regs; let cal0 := rfCalleeRegs rf0; let sp0 := rf0.get .sp
  have hRet : ∀ (s : MmioState 32), s.mach.pc = pc64 0x60013e5a#32 →
      s.mmioLog = st.mmioLog → s.mach.data.regs.get .ra = ra →
      s.mach.data.regs.get .sp = sp0 → rfCalleeRegs s.mach.data.regs = cal0 →
      Bao1xMmioMemLayout s.mach.data.dmem →
      (s.mach.data.dmem =⋆ (CryptoRegionV2.byte dst n (fun _ => 0)).asSep ⋆ frame) →
      ∃ k st', Boot0Steps env k s st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
        st'.mach.data.regs.get .sp = sp0 ∧
        (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = rf0.get r) ∧
        Bao1xMmioMemLayout st'.mach.data.dmem ∧
        (st'.mach.data.dmem =⋆ (CryptoRegionV2.byte dst n (fun _ => 0)).asSep ⋆ frame) := by
    intro s hP hL hR hSp hC hLy hM
    rcases boot0Step_ret env hP hR hRaAl hBr.2.2.2.2.2.2.2.1 with ⟨s', hS, hL', hP', hR', hD'⟩
    exact ⟨1, s', boot0Steps_one hS, hL'.trans hL, hP', by rw [hR']; exact hSp,
      calleeRegs_to_forall (by rw [hR']; exact hC), hD' ▸ hLy, hD' ▸ hM⟩
  -- Step 1: `a3 := 16`, `BLTU a2, a3, 94`
  rcases symV2W_alu_s1 env tr_ms_p1 hT1.1 rfl 0x60013dfe#32
    { rfAluSnap rf0 with a3 := 16#32 } hPc hLay rfl
    with ⟨s1, hB1, hL1, hP1, hD1, hLy1, hSn1⟩
  rcases boot0Step_bltu env hP1 hBr.1 (by decide) with ⟨s2, hS2, hL2, hP2, hR2, hD2⟩
  have hUlt16 : (s1.mach.data.regs.get .a2).ult (s1.mach.data.regs.get .a3) = decide (n < 16) := by
    rw [(aSn2 hSn1).trans hA2, aSn3 hSn1, BitVec.ult_eq_decide, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hnLt]; rfl
  have hB12 : Boot0Steps env (tr_ms_p1.length + 1) st s2 := hB1.trans (boot0Steps_one hS2)
  have hL12 : s2.mmioLog = st.mmioLog := hL2.trans hL1
  have hD12 : s2.mach.data.dmem = st.mach.data.dmem := hD2.trans hD1
  have hCal2 : rfCalleeRegs s2.mach.data.regs = cal0 := by rw [hR2]; exact aSnCal hSn1
  have hRa2 : s2.mach.data.regs.get .ra = ra := by rw [hR2]; exact (aSnRa hSn1).trans hRa
  have hSp2 : s2.mach.data.regs.get .sp = sp0 := by rw [hR2]; exact aSnSp hSn1
  have hA0_2 : s2.mach.data.regs.get .a0 = dst := by rw [hR2]; exact (aSn0 hSn1).trans hA0
  have hA1_2 : s2.mach.data.regs.get .a1 = 0#32 := by rw [hR2]; exact (aSn1 hSn1).trans hA1
  have hA2_2 : s2.mach.data.regs.get .a2 = BitVec.ofNat 32 n := by
    rw [hR2]; exact (aSn2 hSn1).trans hA2
  by_cases hLt16 : n < 16
  · -- Branch 1: `n < 16` (`0x60013e5c`)
    simp only [hUlt16, decide_eq_true hLt16, ↓reduceIte] at hP2
    let rf2 := s2.mach.data.regs
    rcases symV2W_alu_s1 env tr_ms_lt16 hT2.2.2.2.2.2.1 rfl 0x60013e62#32
      { rfAluSnap rf2 with a3 := 0#32 + rf2.X10, a4 := rf2.X10 + rf2.X12 } hP2 (hD12 ▸ hLay) rfl
      with ⟨s3, hB3, hL3, hP3, hD3, hLy3, hSn3⟩
    rcases boot0Step_bltu env hP3 hBr.2.2.2.2.2.2.2.2 (by decide)
      with ⟨s4, hS4, hL4, hP4, hR4, hD4⟩
    have hA0_3 : s3.mach.data.regs.get .a0 = dst := (aSn0 hSn3).trans hA0_2
    have hA4_3 : s3.mach.data.regs.get .a4 = dst + BitVec.ofNat 32 n := by
      rw [aSn4 hSn3]; change rf2.get .a0 + rf2.get .a2 = _; rw [hA0_2, hA2_2]
    have hUltN : (s3.mach.data.regs.get .a0).ult (s3.mach.data.regs.get .a4) = decide (0 < n) := by
      rw [hA0_3, hA4_3, BitVec.ult_eq_decide, bv32_add_ofNat_toNat_vr hNW]
      cases n with
      | zero =>
        rw [Nat.add_zero, decide_eq_false (Nat.lt_irrefl _), decide_eq_false (Nat.lt_irrefl _)]
      | succ m =>
        rw [decide_eq_true (Nat.lt_add_of_pos_right (Nat.succ_pos m)),
            decide_eq_true (Nat.succ_pos m)]
    have hD34 : s4.mach.data.dmem = st.mach.data.dmem := hD4.trans (hD3.trans hD12)
    have hCal4 : rfCalleeRegs s4.mach.data.regs = cal0 := by
      rw [hR4]; exact (aSnCal hSn3).trans hCal2
    have hRa4 : s4.mach.data.regs.get .ra = ra := by rw [hR4]; exact (aSnRa hSn3).trans hRa2
    have hSp4 : s4.mach.data.regs.get .sp = sp0 := by rw [hR4]; exact (aSnSp hSn3).trans hSp2
    by_cases hPos : 0 < n
    · simp only [hUltN, decide_eq_true hPos, ↓reduceIte] at hP4
      rcases ms_tail_loop env hPos hSr (hD34 ▸ hLay) hP4
          (by rw [hR4]; exact (aSn1 hSn3).trans hA1_2) (by rw [hR4]; exact (aSn2 hSn3).trans hA2_2)
          (by rw [hR4, aSn3 hSn3]; change 0#32 + rf2.get .a0 = dst; rw [hA0_2, BitVec.zero_add])
          hRa4 hCal4 (hD34 ▸ hMem) with ⟨k5, s5, hB5, hL5, hP5, hR5, hSp5, hC5, hLy5, hM5⟩
      rcases hRet s5 hP5 (hL5.trans (hL4.trans (hL3.trans hL12))) hR5 (hSp5.trans hSp4) hC5 hLy5 hM5
        with ⟨k6, s6, hB6, hL6, hP6, hSp6, hC6, hLy6, hM6⟩
      exact ⟨_, s6, ((hB12.trans hB3).trans (boot0Steps_one hS4)).trans (hB5.trans hB6),
        hL6, hP6, hSp6, hC6, hLy6, hM6⟩
    · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hPos
      subst hn0; simp only [hUltN, decide_eq_false hPos, Bool.false_eq_true, ↓reduceIte] at hP4
      rcases symV2W_alu_s1 env tr_ms_jmp hT2.2.2.2.2.2.2 rfl 0x60013e5a#32
          (rfAluSnap s4.mach.data.regs) hP4 (hD34 ▸ hLay) rfl
        with ⟨s5, hB5, hL5, hP5, hD5, hLy5, hSn5⟩
      have hM5 : s5.mach.data.dmem =⋆ (CryptoRegionV2.byte dst 0 (fun _ => 0)).asSep ⋆ frame := by
        rw [hD5, hD34]
        rw [byteRegionV2_congr dst 0 dstInit (fun _ => 0) (fun _ h => absurd h (Nat.not_lt_zero _))]
          at hMem
        exact hMem
      rcases hRet s5 hP5 (hL5.trans (hL4.trans (hL3.trans hL12)))
          ((aSnRa hSn5).trans hRa4) ((aSnSp hSn5).trans hSp4) ((aSnCal hSn5).trans hCal4) hLy5 hM5
        with ⟨k6, s6, hB6, hL6, hP6, hSp6, hC6, hLy6, hM6⟩
      exact ⟨_, s6, (((hB12.trans hB3).trans (boot0Steps_one hS4)).trans hB5).trans hB6,
        hL6, hP6, hSp6, hC6, hLy6, hM6⟩
  · -- Branch 2: `16 ≤ n` (`0x60013e02`): head (0..3 B) + words (`nW ≥ 3`) + tail (0..3 B)
    simp only [hUlt16, decide_eq_false hLt16, Bool.false_eq_true, ↓reduceIte] at hP2
    have hGe16 : 16 ≤ n := Nat.le_of_not_lt hLt16
    let head : Nat := (4 - dst.toNat % 4) % 4
    have hHeadLt : head < 4 := Nat.mod_lt _ (by decide)
    have hHeadLeN : head ≤ n := Nat.le_trans (Nat.le_of_lt_succ hHeadLt)
      (Nat.le_trans (by decide : 3 ≤ 16) hGe16)
    have hRemGe : 13 ≤ n - head := Nat.le_sub_of_add_le
      (Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt_succ hHeadLt) 13) hGe16)
    let nW : Nat := (n - head) / 4
    let tail : Nat := (n - head) % 4
    have hNWPos : 0 < nW :=
      Nat.div_pos (Nat.le_trans (by decide : 4 ≤ 13) hRemGe) (by decide)
    have hPart : head + (4 * nW + tail) = n := by
      dsimp only [nW, tail]; rw [Nat.div_add_mod, Nat.add_comm, Nat.sub_add_cancel hHeadLeN]
    have hRemLt : n - head < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.sub_le n head) hnLt
    have hHeadNW : dst.toNat + head < 2 ^ 32 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_left hHeadLeN dst.toNat) hNW
    let baseAl : BitVec 32 := dst + BitVec.ofNat 32 head
    have hHeadBV : (0#32 - dst) &&& 3#32 = BitVec.ofNat 32 head := bv32_neg_and3_eq dst
    have hBaseAlToNat : baseAl.toNat = dst.toNat + head := bv32_add_ofNat_toNat_vr hHeadNW
    have hBaseAlMod : baseAl.toNat % 4 = 0 := by rw [hBaseAlToNat]; exact nat_head_mod4_mb dst.toNat
    have hRemNW : baseAl.toNat + (4 * nW + tail) ≤ 2 ^ 32 := by
      rw [hBaseAlToNat, Nat.add_assoc, hPart]; exact Nat.le_of_lt hNW
    let bRem : Nat → UInt8 := fun i => dstInit (head + i)
    let bTail0 : Nat → UInt8 := fun i => dstInit (head + 4 * nW + i)
    let pTailAddr : BitVec 32 := baseAl + BitVec.ofNat 32 (4 * nW)
    have hSpMem : (CryptoRegionV2.byte dst n dstInit).asSep =
        (CryptoRegionV2.byte dst head dstInit).asSep ⋆
        (CryptoRegionV2.word baseAl nW (leBytesToWord bRem)).asSep ⋆
        (CryptoRegionV2.byte pTailAddr tail bTail0).asSep := by
      have h1 := byteRegionV2_split_at dst head (4 * nW + tail) dstInit
        (by rw [hPart]; exact Nat.le_of_lt hnLt)
      rw [hPart] at h1
      have h2 := byteRegionV2_split_at baseAl (4 * nW) tail bRem
        (Nat.le_trans (Nat.le_add_left _ baseAl.toNat) hRemNW)
      rw [h1, show dst + BitVec.ofNat 32 head = baseAl from rfl, h2,
          wordRegionV2_leBytesToWord_eq_byte baseAl nW bRem,
          byteRegionV2_congr pTailAddr tail (fun i => bRem (4 * nW + i)) bTail0
            (fun i _ => by dsimp only [bRem, bTail0]; rw [Nat.add_assoc])]
      exact (sep_assoc _ _ _).symm
    have hGlueMem : (CryptoRegionV2.byte dst head (fun _ => 0)).asSep ⋆
        (CryptoRegionV2.word baseAl nW (fun _ => 0#32)).asSep ⋆
        (CryptoRegionV2.byte pTailAddr tail (fun _ => 0)).asSep =
        (CryptoRegionV2.byte dst n (fun _ => 0)).asSep := by
      have h1 := byteRegionV2_split_at dst head (4 * nW + tail) (fun _ => 0)
        (by rw [hPart]; exact Nat.le_of_lt hnLt)
      rw [hPart] at h1
      have h2 := byteRegionV2_split_at baseAl (4 * nW) tail (fun _ => 0)
        (Nat.le_trans (Nat.le_add_left _ baseAl.toNat) hRemNW)
      rw [h1, show dst + BitVec.ofNat 32 head = baseAl from rfl, h2,
          wordRegionV2_eq_byteRegionV2 baseAl nW (fun _ => 0#32),
          byteRegionV2_congr baseAl (4 * nW) (wordBytes (fun _ => 0#32)) (fun _ => 0)
            (fun i _ => wordBytes_zero_eq i)]
      exact sep_assoc _ _ _
    let rf2 := s2.mach.data.regs
    rcases symV2W_alu_s1 env tr_ms_p2 hT1.2.1 rfl 0x60013e0e#32
      { rfAluSnap rf2 with
        a3 := 0#32 - rf2.X10, a6 := (0#32 - rf2.X10) &&& 3#32,
        a4 := rf2.X10 + ((0#32 - rf2.X10) &&& 3#32) } hP2 (hD12 ▸ hLay) rfl
      with ⟨s3, hB3, hL3, hP3, hD3, hLy3, hSn3⟩
    rcases boot0Step_bgeu env hP3 hBr.2.1 (by decide) with ⟨s4, hS4, hL4, hP4, hR4, hD4⟩
    have hA0_3 : s3.mach.data.regs.get .a0 = dst := (aSn0 hSn3).trans hA0_2
    have hA1_3 : s3.mach.data.regs.get .a1 = 0#32 := (aSn1 hSn3).trans hA1_2
    have hA2_3 : s3.mach.data.regs.get .a2 = BitVec.ofNat 32 n := (aSn2 hSn3).trans hA2_2
    have hA6_3 : s3.mach.data.regs.get .a6 = BitVec.ofNat 32 head := by
      rw [aSn6 hSn3]; change (0#32 - rf2.get .a0) &&& 3#32 = _; rw [hA0_2]; exact hHeadBV
    have hA4_3 : s3.mach.data.regs.get .a4 = baseAl := by
      rw [aSn4 hSn3]; change rf2.get .a0 + ((0#32 - rf2.get .a0) &&& 3#32) = _
      rw [hA0_2, hHeadBV]
    have hGeHead : (!(s3.mach.data.regs.get .a0).ult (s3.mach.data.regs.get .a4)) =
        decide (head = 0) := by
      rw [hA0_3, hA4_3, BitVec.ult_eq_decide, hBaseAlToNat]
      by_cases hh : head = 0
      · rw [hh, Nat.add_zero, decide_eq_false (Nat.lt_irrefl _), decide_eq_true rfl]; rfl
      · rw [decide_eq_true (Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero hh)),
            decide_eq_false hh]; rfl
    have hD34 : s4.mach.data.dmem = st.mach.data.dmem := hD4.trans (hD3.trans hD12)
    have hCal4 : rfCalleeRegs s4.mach.data.regs = cal0 := by
      rw [hR4]; exact (aSnCal hSn3).trans hCal2
    have hRa4 : s4.mach.data.regs.get .ra = ra := by rw [hR4]; exact (aSnRa hSn3).trans hRa2
    have hSp4 : s4.mach.data.regs.get .sp = sp0 := by rw [hR4]; exact (aSnSp hSn3).trans hSp2
    -- Head bytes (`head = 0` skip vs `head > 0` `ms_head_loop`) → converge at `0x60013e20`
    let frH := (CryptoRegionV2.word baseAl nW (leBytesToWord bRem)).asSep ⋆
      (CryptoRegionV2.byte pTailAddr tail bTail0).asSep ⋆ frame
    have hAfterHead : ∃ kH sH, Boot0Steps env kH s4 sH ∧ sH.mmioLog = st.mmioLog ∧
        sH.mach.pc = pc64 0x60013e20#32 ∧ sH.mach.data.regs.get .a1 = 0#32 ∧
        sH.mach.data.regs.get .a2 = BitVec.ofNat 32 n ∧ sH.mach.data.regs.get .a4 = baseAl ∧
        sH.mach.data.regs.get .a6 = BitVec.ofNat 32 head ∧ sH.mach.data.regs.get .ra = ra ∧
        sH.mach.data.regs.get .sp = sp0 ∧ rfCalleeRegs sH.mach.data.regs = cal0 ∧
        Bao1xMmioMemLayout sH.mach.data.dmem ∧
        (sH.mach.data.dmem =⋆ (CryptoRegionV2.byte dst head (fun _ => 0)).asSep ⋆ frH) := by
      by_cases hh : head = 0
      · simp only [hGeHead, decide_eq_true hh, ↓reduceIte] at hP4
        refine ⟨0, s4, .refl _, hL4.trans (hL3.trans hL12), hP4,
          by rw [hR4]; exact hA1_3, by rw [hR4]; exact hA2_3,
          by rw [hR4]; exact hA4_3, by rw [hR4]; exact hA6_3, hRa4, hSp4, hCal4, hD34 ▸ hLay, ?_⟩
        rw [hD34]; rw [hSpMem] at hMem
        have hZ0 : (CryptoRegionV2.byte dst head dstInit).asSep =
            (CryptoRegionV2.byte dst head (fun _ => 0)).asSep :=
          byteRegionV2_congr dst head dstInit (fun _ => 0)
            (fun j hj => absurd (hh ▸ hj) (Nat.not_lt_zero j))
        rw [hZ0] at hMem; exact sep_abc_to_a_bc hMem
      · simp only [hGeHead, decide_eq_false hh, Bool.false_eq_true, ↓reduceIte] at hP4
        let rf4 := s4.mach.data.regs
        rcases symV2W_alu_s1 env tr_ms_hpre hT1.2.2.1 rfl 0x60013e16#32
          { rfAluSnap rf4 with a5 := 0#32 + rf4.X16, a3 := 0#32 + rf4.X10 } hP4 (hD34 ▸ hLay) rfl
          with ⟨s5, hB5, hL5, hP5, hD5, hLy5, hSn5⟩
        rcases ms_head_loop env (b0 := dstInit) (fr := frH) (Nat.pos_of_ne_zero hh)
          ⟨hSr.1, Nat.le_trans (Nat.add_le_add_left hHeadLeN dst.toNat) hSr.2⟩ hLy5 hP5
          ((aSn1 hSn5).trans (get_eq_of_rf hR4 hA1_3))
          ((aSn2 hSn5).trans (get_eq_of_rf hR4 hA2_3))
          (by rw [aSn3 hSn5]; change 0#32 + s4.mach.data.regs.get .a0 = dst
              rw [hR4, hA0_3, BitVec.zero_add])
          ((aSn4 hSn5).trans (get_eq_of_rf hR4 hA4_3))
          (by rw [aSn5 hSn5]; change 0#32 + s4.mach.data.regs.get .a6 = _
              rw [hR4, hA6_3, BitVec.zero_add])
          ((aSn6 hSn5).trans (get_eq_of_rf hR4 hA6_3))
          ((aSnRa hSn5).trans hRa4) ((aSnCal hSn5).trans hCal4)
          (by rw [hD5, hD34]; rw [hSpMem] at hMem; exact sep_abc_to_a_bc hMem)
          with ⟨k6, s6, hB6, hL6, hP6, h1_6, h2_6, h4_6, h6_6, hR6, hSp6, hC6, hLy6, hM6⟩
        exact ⟨_, s6, hB5.trans hB6, hL6.trans (hL5.trans (hL4.trans (hL3.trans hL12))),
          hP6, h1_6, h2_6, h4_6, h6_6, hR6, hSp6.trans ((aSnSp hSn5).trans hSp4), hC6, hLy6, hM6⟩
    rcases hAfterHead with ⟨kH, sH, hBH, hLH, hPH, h1H, h2H, h4H, h6H, hRH, hSpH, hCH, hLyH, hMH⟩
    -- `p3` + `BGEU a4, a3` (not taken since `nW ≥ 3`) + `p4` (`a5 := 0`)
    have hSubN : BitVec.ofNat 32 n - BitVec.ofNat 32 head = BitVec.ofNat 32 (n - head) := by
      have h := Nat.sub_add_cancel hHeadLeN
      conv => lhs; rw [← h]
      rw [BitVec.ofNat_add, BitVec.add_sub_cancel]
    have hAndM4 : BitVec.ofNat 32 (n - head) &&& (-4 : Int64).toBitVec.setWidth 32 =
        BitVec.ofNat 32 (4 * nW) := bv32_and_neg4_eq hRemLt
    let m4bv := (-4 : Int64).toBitVec.setWidth 32
    let rfH := sH.mach.data.regs
    rcases symV2W_alu_s1 env tr_ms_p3 hT1.2.2.2.2.2.1 rfl 0x60013e2a#32
      { rfAluSnap rfH with
        a2 := rfH.X12 - rfH.X16, a3 := ((rfH.X12 - rfH.X16) &&& m4bv) + rfH.X14 } hPH hLyH rfl
      with ⟨s7, hB7, hL7, hP7, hD7, hLy7, hSn7⟩
    have hA2_7 : s7.mach.data.regs.get .a2 = BitVec.ofNat 32 (n - head) := by
      rw [aSn2 hSn7]; change rfH.get .a2 - rfH.get .a6 = _; rw [h2H, h6H]; exact hSubN
    have hA3_7 : s7.mach.data.regs.get .a3 = pTailAddr := by
      rw [aSn3 hSn7]; change ((rfH.get .a2 - rfH.get .a6) &&& m4bv) + rfH.get .a4 = _
      rw [h2H, h6H, h4H, hSubN]; dsimp only [m4bv]; rw [hAndM4, BitVec.add_comm]
    have hA4_7 : s7.mach.data.regs.get .a4 = baseAl := (aSn4 hSn7).trans h4H
    rcases boot0Step_bgeu env hP7 hBr.2.2.2.1 (by decide) with ⟨s8, hS8, hL8, hP8, hR8, hD8⟩
    have hBaseNW : baseAl.toNat + 4 * nW < 2 ^ 32 := by
      rw [hBaseAlToNat, Nat.add_assoc]
      exact Nat.lt_of_le_of_lt
        (Nat.add_le_add_left (hPart ▸ Nat.add_le_add_left (Nat.le_add_right _ tail) head) dst.toNat)
        hNW
    have hGeW : (!(s7.mach.data.regs.get .a4).ult (s7.mach.data.regs.get .a3)) = false := by
      rw [hA4_7, hA3_7, BitVec.ult_eq_decide]
      dsimp only [pTailAddr]; rw [bv32_add_ofNat_toNat_vr hBaseNW,
        decide_eq_true (Nat.lt_add_of_pos_right (Nat.mul_pos (by decide) hNWPos))]; rfl
    simp only [hGeW, Bool.false_eq_true, ↓reduceIte] at hP8
    let rf8 := s8.mach.data.regs
    rcases symV2W_alu_s1 env tr_ms_p4 hT1.2.2.2.2.2.2 rfl 0x60013e3e#32
      { rfAluSnap rf8 with
        a6 := rf8.X11 &&& 255#32, a5 := (rf8.X11 &&& 255#32) * 0x01010101#32 }
      hP8 (hD8 ▸ hLy7) rfl
      with ⟨s9, hB9, hL9, hP9, hD9, hLy9, hSn9⟩
    have hA1_8 : s8.mach.data.regs.get .a1 = 0#32 := get_eq_of_rf hR8 ((aSn1 hSn7).trans h1H)
    have hA5_9 : s9.mach.data.regs.get .a5 = 0#32 := by
      rw [aSn5 hSn9]; change (s8.mach.data.regs.get .a1 &&& 255#32) * 0x01010101#32 = 0#32
      rw [hA1_8]; rfl
    have hCal9 : rfCalleeRegs s9.mach.data.regs = cal0 :=
      (aSnCal hSn9).trans (cal_eq_of_rf hR8 ((aSnCal hSn7).trans hCH))
    have hRa9 : s9.mach.data.regs.get .ra = ra :=
      (aSnRa hSn9).trans (get_eq_of_rf hR8 ((aSnRa hSn7).trans hRH))
    have hSp9 : s9.mach.data.regs.get .sp = sp0 :=
      (aSnSp hSn9).trans (get_eq_of_rf hR8 ((aSnSp hSn7).trans hSpH))
    have hD79 : s9.mach.data.dmem = sH.mach.data.dmem := hD9.trans (hD8.trans hD7)
    -- Word loop (`ms_word_loop`)
    let frW := (CryptoRegionV2.byte dst head (fun _ => 0)).asSep ⋆
      (CryptoRegionV2.byte pTailAddr tail bTail0).asSep ⋆ frame
    rcases ms_word_loop env (w0 := leBytesToWord bRem) (fr := frW) hNWPos hBaseAlMod
      (inSramSpan_sub_vr hSr
        (by rw [← hPart]; exact Nat.add_le_add_left (Nat.le_add_right _ tail) _))
      hLy9 hP9 ((aSn1 hSn9).trans hA1_8) ((aSn2 hSn9).trans (get_eq_of_rf hR8 hA2_7))
      ((aSn3 hSn9).trans (get_eq_of_rf hR8 hA3_7)) ((aSn4 hSn9).trans (get_eq_of_rf hR8 hA4_7))
      hA5_9 hRa9 hCal9 (by rw [hD79]; exact sep_a_bc_to_b_ac hMH)
      with ⟨k10, s10, hB10, hL10, hP10, h1_10, h2_10, h3_10, hR10, hSp10, hC10, hLy10, hM10⟩
    -- Epilogue (`tr_ms_ep` + `BGEU a3, a4` + optional `ms_tail_loop`)
    have hAnd3 : BitVec.ofNat 32 (n - head) &&& 3#32 = BitVec.ofNat 32 tail := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, show (3#32 : BitVec 32).toNat = 3 from rfl,
          BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          show (3 : Nat) = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
          Nat.mod_eq_of_lt hRemLt,
          Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide : 0 < 4)) (by decide))]
    let rf10 := s10.mach.data.regs
    rcases symV2W_alu_s1 env tr_ms_ep hT2.2.2.1 rfl 0x60013e4c#32
      { rfAluSnap rf10 with
        a2 := rf10.X12 &&& 3#32, a4 := rf10.X13 + (rf10.X12 &&& 3#32) } hP10 hLy10 rfl
      with ⟨s11, hB11, hL11, hP11, hD11, hLy11, hSn11⟩
    rcases boot0Step_bgeu env hP11 hBr.2.2.2.2.2.1 (by decide)
      with ⟨s12, hS12, hL12, hP12, hR12, hD12'⟩
    have hA2_11 : s11.mach.data.regs.get .a2 = BitVec.ofNat 32 tail := by
      rw [aSn2 hSn11]; change rf10.get .a2 &&& 3#32 = _; rw [h2_10]; exact hAnd3
    have hA3_11 : s11.mach.data.regs.get .a3 = pTailAddr := (aSn3 hSn11).trans h3_10
    have hA4_11 : s11.mach.data.regs.get .a4 = pTailAddr + BitVec.ofNat 32 tail := by
      rw [aSn4 hSn11]; change rf10.get .a3 + (rf10.get .a2 &&& 3#32) = _
      rw [h3_10, h2_10, hAnd3]
    have hSrTail : InSramSpan pTailAddr tail := by
      have hSrRem := inSramSpan_sub_vr hSr (off := head) (len := 4 * nW + tail) (Nat.le_of_eq hPart)
      exact inSramSpan_sub_vr hSrRem (off := 4 * nW) (len := tail) (Nat.le_refl _)
    have hTailNW : pTailAddr.toNat + tail < 2 ^ 32 := inSramSpan_noWrap hSrTail
    have hGeT : (!(s11.mach.data.regs.get .a3).ult (s11.mach.data.regs.get .a4)) =
        decide (tail = 0) := by
      rw [hA3_11, hA4_11, BitVec.ult_eq_decide, bv32_add_ofNat_toNat_vr hTailNW]
      by_cases ht : tail = 0
      · rw [ht, Nat.add_zero, decide_eq_false (Nat.lt_irrefl _), decide_eq_true rfl]; rfl
      · rw [decide_eq_true (Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero ht)),
            decide_eq_false ht]; rfl
    have hPref := ((((((hB12.trans hB3).trans (boot0Steps_one hS4)).trans hBH).trans
      hB7).trans (boot0Steps_one hS8)).trans hB9).trans
      ((hB10.trans hB11).trans (boot0Steps_one hS12))
    have hLog12 : s12.mmioLog = st.mmioLog :=
      hL12.trans (hL11.trans (hL10.trans (hL9.trans (hL8.trans (hL7.trans hLH)))))
    have hCal12 : rfCalleeRegs s12.mach.data.regs = cal0 := by
      rw [hR12]; exact (aSnCal hSn11).trans hC10
    have hRa12 : s12.mach.data.regs.get .ra = ra := by rw [hR12]; exact (aSnRa hSn11).trans hR10
    have hSp12 : s12.mach.data.regs.get .sp = sp0 := by
      rw [hR12]; exact (aSnSp hSn11).trans (hSp10.trans hSp9)
    have hD1012 : s12.mach.data.dmem = s10.mach.data.dmem := hD12'.trans hD11
    by_cases ht : tail = 0
    · simp only [hGeT, decide_eq_true ht, ↓reduceIte] at hP12
      have hM12 : s12.mach.data.dmem =⋆
          (CryptoRegionV2.byte dst n (fun _ => 0)).asSep ⋆ frame := by
        dsimp only [frW] at hM10
        rw [hD1012, ← hGlueMem]
        rw [byteRegionV2_congr pTailAddr tail bTail0 (fun _ => 0)
          (fun j hj => absurd (ht ▸ hj) (Nat.not_lt_zero j))] at hM10
        exact sep_b_ac_to_abc hM10
      rcases hRet s12 hP12 hLog12 hRa12 hSp12 hCal12 (hD1012 ▸ hLy10) hM12
        with ⟨kF, sF, hBF, hLF, hPF, hSpF, hCF, hLyF, hMF⟩
      exact ⟨_, sF, hPref.trans hBF, hLF, hPF, hSpF, hCF, hLyF, hMF⟩
    · simp only [hGeT, decide_eq_false ht, Bool.false_eq_true, ↓reduceIte] at hP12
      let frT := (CryptoRegionV2.byte dst head (fun _ => 0)).asSep ⋆
        (CryptoRegionV2.word baseAl nW (fun _ => 0#32)).asSep ⋆ frame
      rcases ms_tail_loop env (b0 := bTail0) (fr := frT) (Nat.pos_of_ne_zero ht) hSrTail
          (hD1012 ▸ hLy10) hP12
          (by rw [hR12]; exact (aSn1 hSn11).trans h1_10) (by rw [hR12]; exact hA2_11)
          (by rw [hR12]; exact hA3_11) hRa12 hCal12
          (by rw [hD1012]; exact sep_b_ac_to_c_ab hM10)
        with ⟨k13, s13, hB13, hL13, hP13, hR13, hSp13, hC13, hLy13, hM13⟩
      have hM13' : s13.mach.data.dmem =⋆
          (CryptoRegionV2.byte dst n (fun _ => 0)).asSep ⋆ frame := by
        rw [← hGlueMem]; exact sep_c_ab_to_abc hM13
      rcases hRet s13 hP13 (hL13.trans hLog12) hR13 (hSp13.trans hSp12) hC13 hLy13 hM13'
        with ⟨kF, sF, hBF, hLF, hPF, hSpF, hCF, hLyF, hMF⟩
      exact ⟨_, sF, (hPref.trans hB13).trans hBF, hLF, hPF, hSpF, hCF, hLyF, hMF⟩

/-! ## 5. Zero-Assumption M0-MMIO-to-SRAM 64-Byte `memcpy` (`0x6001_3df4`) -/

private noncomputable def tr_m0_pre : MbTrace := [
  (0x60013df4#32, 4, .AUIPC .t1 (.int64 0)), (0x60013df8#32, 4, .JALR .x0 .t1 (.int64 116)),
  (0x60013e68#32, 2, .ADDI .sp .sp (.int64 (-16))), (0x60013e6a#32, 2, .SW .s0 ⟨.sp, .int64 12⟩),
  (0x60013e6c#32, 2, .ADDI .a3 .x0 (.int64 16))]
private noncomputable def tr_m0_al : MbTrace := [
  (0x60013e72#32, 4, .SUB .a3 .x0 .a0), (0x60013e76#32, 4, .ANDI .a6 .a3 (.int64 3)),
  (0x60013e7a#32, 4, .ADD .t6 .a0 .a6)]
private noncomputable def tr_m0_mid : MbTrace := [
  (0x60013e98#32, 4, .ADD .s0 .a1 .a6), (0x60013e9c#32, 4, .SUB .a7 .a2 .a6),
  (0x60013ea0#32, 4, .ANDI .a4 .a7 (.int64 (-4))), (0x60013ea4#32, 4, .ANDI .a2 .s0 (.int64 3)),
  (0x60013ea8#32, 4, .ADD .a3 .t6 .a4)]
private noncomputable def tr_m0_lp0 : MbTrace := [(0x60013eb2#32, 2, .ADD .a2 .x0 .s0)]
private noncomputable def tr_m0_sw1 : MbTrace := [(0x60013eb6#32, 4, .SW .a5 ⟨.t6, .int64 0⟩)]
private noncomputable def tr_m0_inc : MbTrace := [
  (0x60013eba#32, 2, .ADDI .t6 .t6 (.int64 4)), (0x60013ebc#32, 2, .ADDI .a2 .a2 (.int64 4))]
private noncomputable def tr_m0_ep1 : MbTrace := [
  (0x60013ec2#32, 4, .ADD .a1 .s0 .a4), (0x60013ec6#32, 4, .ANDI .a2 .a7 (.int64 3)),
  (0x60013eca#32, 4, .ADD .a4 .a3 .a2)]
private noncomputable def tr_m0_ep2 : MbTrace := [
  (0x60013ed2#32, 2, .JAL .x0 (.int64 28)), (0x60013eee#32, 2, .LW .s0 ⟨.sp, .int64 12⟩),
  (0x60013ef0#32, 2, .ADDI .sp .sp (.int64 16))]

private theorem chk_m0_tr :
    boot0CheckTrace tr_m0_pre ∧ boot0CheckTrace tr_m0_al ∧ boot0CheckTrace tr_m0_mid ∧
    boot0CheckTrace tr_m0_lp0 ∧ boot0CheckTrace tr_m0_sw1 ∧ boot0CheckTrace tr_m0_inc ∧
    boot0CheckTrace tr_m0_ep1 ∧ boot0CheckTrace tr_m0_ep2 := by decide

private theorem chk_m0_br :
    boot0FetchDecode 0x60013e6e#32 = some (4, ⟨.BLTU .a2 .a3 (.int64 102)⟩) ∧
    boot0FetchDecode 0x60013e7e#32 = some (4, ⟨.BGEU .a0 .t6 (.int64 26)⟩) ∧
    boot0FetchDecode 0x60013eac#32 = some (2, ⟨.BNE .a2 .x0 (.int64 72)⟩) ∧
    boot0FetchDecode 0x60013eae#32 = some (4, ⟨.BGEU .t6 .a3 (.int64 20)⟩) ∧
    boot0FetchDecode 0x60013eb4#32 = some (2, ⟨.LW .a5 ⟨.a2, .int64 0⟩⟩) ∧
    boot0FetchDecode 0x60013ebe#32 = some (4, ⟨.BLTU .t6 .a3 (.int64 (-10))⟩) ∧
    boot0FetchDecode 0x60013ece#32 = some (4, ⟨.BLTU .a3 .a4 (.int64 16)⟩) ∧
    boot0FetchDecode 0x60013ef2#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide

private theorem lkey600_toNat (j : Nat) (hj : j < 16) :
    (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (4 * j)).toNat =
      (HW_SEG_LKEY_MEM + 0x600#32).toNat + 4 * j :=
  bv32_add_ofNat_toNat_vr
    (Nat.lt_trans (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hj (by decide)) _) (by decide))

private theorem lkey600_ap_m0 (j : Nat) (hj : j < 16) :
    boot0Aperture (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (4 * j)) = .m0 := by
  have hTo := lkey600_toNat j hj
  have hTop4 : (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (4 * j)).extractLsb' 28 4 = 0x4#4 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
        Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (Nat.mul_comm 16 (2 ^ 28) ▸ BitVec.isLt _)), hTo]
    change ((HW_SEG_LKEY_MEM + 0x600#32).toNat + 4 * j) / 2 ^ 28 = 4
    have hGe : 4 ≤ ((HW_SEG_LKEY_MEM + 0x600#32).toNat + 4 * j) / 2 ^ 28 :=
      (Nat.le_div_iff_mul_le (by decide : 0 < 2 ^ 28)).mpr
        (Nat.le_trans (by decide : 4 * 2 ^ 28 ≤ (HW_SEG_LKEY_MEM + 0x600#32).toNat)
          (Nat.le_add_right _ _))
    have hLt : ((HW_SEG_LKEY_MEM + 0x600#32).toNat + 4 * j) / 2 ^ 28 < 5 :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 28)).mpr
        (Nat.lt_trans
          (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hj (by decide)) _) (by decide))
    exact Nat.le_antisymm (Nat.le_of_lt_succ hLt) hGe
  unfold boot0Aperture; rw [hTop4]; rfl

private theorem lkey600_al (j : Nat) (hj : j < 16) :
    isAligned .W32 (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (4 * j)) = true := by
  have h4 : (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (4 * j)).toNat % 4 = 0 := by
    rw [lkey600_toNat j hj, Nat.add_mod, show (HW_SEG_LKEY_MEM + 0x600#32).toNat % 4 = 0 by decide,
        Nat.mul_mod_right]
  unfold isAligned; dsimp only
  rw [beq_iff_eq]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, h4]; rfl

/-- **Zero-Assumption 64-Byte M0-MMIO-to-SRAM `memcpy(dst, 0x4002_0600, 64)` (`0x6001_3df4`):**
Reads 16 32-bit digest words from `HW_SEG_LKEY_MEM + 0x600#32` (`0x4002_0600..0x4002_0640`),
recording 16 sequential M0 `.read` events in `mmioLog` and writing the exact 64 digest bytes
`wordBytes w` to `dst`, preserving `Bao1xMmioMemLayout` and `rvCalleeSaved`. -/
theorem bao1xBoot0_memcpy_m0_to_sram_64 (env : MmioEnv 32) (st : MmioState 32)
    (frame : Mem 32 → Prop) (spBase dst ra : BitVec 32)
    (stackW dstInit : Nat → BitVec 32)
    (hLay : Bao1xMmioMemLayout st.mach.data.dmem)
    (hPc : st.mach.pc = pc64 PC_MEMCPY)
    (hSp : st.mach.data.regs.get .sp = spBase + 16#32)
    (hA0 : st.mach.data.regs.get .a0 = dst)
    (hA1 : st.mach.data.regs.get .a1 = HW_SEG_LKEY_MEM + 0x600#32)
    (hA2 : st.mach.data.regs.get .a2 = 64#32)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSpAl : spBase.toNat % 4 = 0) (hSpSr : InSramSpan spBase 16)
    (hDstAl : dst.toNat % 4 = 0) (hDstSr : InSramSpan dst 64)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 4 stackW).asSep ⋆
      (CryptoRegionV2.word dst 16 dstInit).asSep ⋆ frame) :
    ∃ (k : Nat) (st' : MmioState 32) (stackW' w : Nat → BitVec 32) (evs : List (MmioEvent 32)),
      Boot0Steps env k st st' ∧ st'.mmioLog = evs ++ st.mmioLog ∧
      evs = ((List.range 16).map fun j =>
        .read (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (4 * j)) (w j) 32).reverse ∧
      HasOrderedMmio evs ((List.range 16).map fun j =>
        .read (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (4 * j)) (w j) 32) ∧
      st'.mach.pc = pc64 ra ∧ st'.mach.data.regs.get .sp = spBase + 16#32 ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      Bao1xMmioMemLayout st'.mach.data.dmem ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 4 stackW').asSep ⋆
        (CryptoRegionV2.word dst 16 w).asSep ⋆ frame) := by
  have hT := chk_m0_tr; have hBr := chk_m0_br
  have hSpNW := inSramSpan_noWrap hSpSr; have hDstNW := inSramSpan_noWrap hDstSr
  let rf0 := st.mach.data.regs; let cal0 := rfCalleeRegs rf0
  let src0 : BitVec 32 := HW_SEG_LKEY_MEM + 0x600#32
  -- Prologue (`tr_m0_pre`)
  let stW1 : Nat → BitVec 32 := fun j => if j == 3 then rf0.get .s0 else stackW j
  let r0 := mkCryptoRegsV2 rf0 [(.sp, .ptr 0 spBase 16#32)]
  have hAg0 : r0.agrees ⟨.word spBase 4 stackW, .empty, .empty, .empty, .empty, .empty⟩ rf0 := by
    apply mkCryptoRegsV2_agrees; intro p hp; simp only [List.mem_singleton] at hp; subst hp
    exact ⟨(fun h => by cases h), hSp, rfl⟩
  let frSp := (CryptoRegionV2.word dst 16 dstInit).asSep ⋆ frame
  rcases symV2W_mk1_s1 env tr_m0_pre hT.1
    (r0 := .word spBase 4 stackW) (r1 := .word spBase 4 stW1)
    (frame := frSp) 0x60013e6e#32
    { rfAluSnap rf0 with a3 := 16#32, sp := spBase + (16#32 + (-16#32)) }
    hPc hAg0 ⟨hSpAl, Nat.le_of_lt hSpNW⟩ (by dsimp only [frSp]; rw [← sep_assoc]; exact hMem)
    hSpSr hLay rfl
    with ⟨s1, hB1, hL1, hP1, hM1s, hLy1, hSn1⟩
  rcases boot0Step_bltu env hP1 hBr.1 (by decide) with ⟨s2, hS2, hL2, hP2, hR2, hD2⟩
  have hBr2 : (s1.mach.data.regs.get .a2).ult (s1.mach.data.regs.get .a3) = false := by
    rw [(aSn2 hSn1).trans hA2, aSn3 hSn1]; rfl
  simp only [hBr2, Bool.false_eq_true, ↓reduceIte] at hP2
  have hSp2 : s2.mach.data.regs.get .sp = spBase := by
    rw [hR2, aSnSp hSn1, show (16#32 : BitVec 32) + (-16#32) = 0#32 from rfl, BitVec.add_zero]
  have hRa2 : s2.mach.data.regs.get .ra = ra := by rw [hR2]; exact (aSnRa hSn1).trans hRa
  have hCal2 : rfCalleeRegs s2.mach.data.regs = cal0 := by rw [hR2]; exact aSnCal hSn1
  have hA0_2 : s2.mach.data.regs.get .a0 = dst := by rw [hR2]; exact (aSn0 hSn1).trans hA0
  have hA1_2 : s2.mach.data.regs.get .a1 = src0 := by rw [hR2]; exact (aSn1 hSn1).trans hA1
  have hA2_2 : s2.mach.data.regs.get .a2 = 64#32 := by rw [hR2]; exact (aSn2 hSn1).trans hA2
  -- `tr_m0_al` + `BGEU a0, t6` (taken since `dst % 4 = 0`)
  let rf2 := s2.mach.data.regs
  rcases symV2W_alu_s1 env tr_m0_al hT.2.1 rfl 0x60013e7e#32
    { rfAluSnap rf2 with
      a3 := 0#32 - rf2.X10, a6 := (0#32 - rf2.X10) &&& 3#32,
      t6 := rf2.X10 + ((0#32 - rf2.X10) &&& 3#32) } hP2 (hD2 ▸ hLy1) rfl
    with ⟨s3, hB3, hL3, hP3, hD3, hLy3, hSn3⟩
  have hA6Z : (0#32 - dst) &&& 3#32 = 0#32 := bv32_neg_and3_of_mod4 _ hDstAl
  have hA6_3 : s3.mach.data.regs.get .a6 = 0#32 := by
    rw [aSn6 hSn3]; change (0#32 - rf2.get .a0) &&& 3#32 = 0#32; rw [hA0_2]; exact hA6Z
  have hT6_3 : s3.mach.data.regs.get .t6 = dst := by
    rw [aSnt6 hSn3]; change rf2.get .a0 + ((0#32 - rf2.get .a0) &&& 3#32) = dst
    rw [hA0_2, hA6Z, BitVec.add_zero]
  rcases boot0Step_bgeu env hP3 hBr.2.1 (by decide) with ⟨s4, hS4, hL4, hP4, hR4, hD4⟩
  have hBr4 : (!(s3.mach.data.regs.get .a0).ult (s3.mach.data.regs.get .t6)) = true := by
    rw [(aSn0 hSn3).trans hA0_2, hT6_3, BitVec.ult_eq_decide,
        decide_eq_false (Nat.lt_irrefl _)]; rfl
  simp only [hBr4, ↓reduceIte] at hP4
  -- `tr_m0_mid` + `BNE a2, 0` (not taken) + `BGEU t6, a3` (not taken) + `tr_m0_lp0`
  let rf4 := s4.mach.data.regs
  let m4bv := (-4 : Int64).toBitVec.setWidth 32
  rcases symV2W_alu_s1 env tr_m0_mid hT.2.2.1 rfl 0x60013eac#32
    { rfAluSnap rf4 with
      a7 := rf4.X12 - rf4.X16, a4 := (rf4.X12 - rf4.X16) &&& m4bv,
      a2 := (rf4.X11 + rf4.X16) &&& 3#32,
      a3 := rf4.X31 + ((rf4.X12 - rf4.X16) &&& m4bv),
      cal := { rfCalleeRegs rf4 with s0 := rf4.X11 + rf4.X16 } } hP4 (hD4 ▸ hLy3) rfl
    with ⟨s5, hB5, hL5, hP5, hD5, hLy5, hSn5⟩
  have hA1_4 : rf4.get .a1 = src0 := by dsimp only [rf4]; rw [hR4]; exact (aSn1 hSn3).trans hA1_2
  have hA2_4 : rf4.get .a2 = 64#32 := by dsimp only [rf4]; rw [hR4]; exact (aSn2 hSn3).trans hA2_2
  have hA6_4 : rf4.get .a6 = 0#32 := by dsimp only [rf4]; rw [hR4]; exact hA6_3
  have hT6_4 : rf4.get .t6 = dst := by dsimp only [rf4]; rw [hR4]; exact hT6_3
  have hA2_5 : s5.mach.data.regs.get .a2 = 0#32 := by
    rw [aSn2 hSn5]; change (rf4.get .a1 + rf4.get .a6) &&& 3#32 = 0#32; rw [hA1_4, hA6_4]; decide
  have hA3_5 : s5.mach.data.regs.get .a3 = dst + 64#32 := by
    rw [aSn3 hSn5]; change rf4.get .t6 + ((rf4.get .a2 - rf4.get .a6) &&& m4bv) = dst + 64#32
    rw [hT6_4, hA2_4, hA6_4, show (64#32 - 0#32) &&& m4bv = 64#32 by dsimp only [m4bv]; decide]
  have hA4_5 : s5.mach.data.regs.get .a4 = 64#32 := by
    rw [aSn4 hSn5]; change (rf4.get .a2 - rf4.get .a6) &&& m4bv = 64#32
    rw [hA2_4, hA6_4]; dsimp only [m4bv]; decide
  have hA7_5 : s5.mach.data.regs.get .a7 = 64#32 := by
    rw [aSn7 hSn5]; change rf4.get .a2 - rf4.get .a6 = 64#32; rw [hA2_4, hA6_4]; rfl
  have hT6_5 : s5.mach.data.regs.get .t6 = dst := (aSnt6 hSn5).trans hT6_4
  have hCal4 : rfCalleeRegs rf4 = cal0 := by
    dsimp only [rf4]; rw [hR4]; exact (aSnCal hSn3).trans hCal2
  have hCal5 : rfCalleeRegs s5.mach.data.regs = { cal0 with s0 := src0 } := by
    rw [aSnCal hSn5]; have hAdd : rf4.X11 + rf4.X16 = src0 := by
      change rf4.get .a1 + rf4.get .a6 = src0; rw [hA1_4, hA6_4, BitVec.add_zero]
    rw [hAdd, hCal4]
  rcases boot0Step_bne env hP5 hBr.2.2.1 (by decide) with ⟨s6, hS6, hL6, hP6, hR6, hD6⟩
  have hBr6 : (s5.mach.data.regs.get .a2 != s5.mach.data.regs.get .x0) = false := by rw [hA2_5]; rfl
  simp only [hBr6, Bool.false_eq_true, ↓reduceIte] at hP6
  rcases boot0Step_bgeu env hP6 hBr.2.2.2.1 (by decide) with ⟨s7, hS7, hL7, hP7, hR7, hD7⟩
  have hBr7 : (!(s6.mach.data.regs.get .t6).ult (s6.mach.data.regs.get .a3)) = false := by
    rw [hR6, hT6_5, hA3_5, BitVec.ult_eq_decide, bv32_add_ofNat_toNat_vr (k := 64) hDstNW,
        decide_eq_true (Nat.lt_add_of_pos_right (by decide : 0 < 64))]; rfl
  simp only [hBr7, Bool.false_eq_true, ↓reduceIte] at hP7
  let rf7 := s7.mach.data.regs
  rcases symV2W_alu_s1 env tr_m0_lp0 hT.2.2.2.1 rfl 0x60013eb4#32
    { rfAluSnap rf7 with a2 := 0#32 + rf7.X8 } hP7 (hD7 ▸ hD6 ▸ hLy5) rfl
    with ⟨s8, hB8, hL8, hP8, hD8, hLy8, hSn8⟩
  have hCal7 : rfCalleeRegs rf7 = { cal0 with s0 := src0 } := by
    dsimp only [rf7]; rw [hR7, hR6]; exact hCal5
  have hCal8 : rfCalleeRegs s8.mach.data.regs = { cal0 with s0 := src0 } :=
    (aSnCal hSn8).trans hCal7
  have hA2_8 : s8.mach.data.regs.get .a2 = src0 := by
    rw [aSn2 hSn8]; have hs0 : rf7.X8 = src0 := congrArg CalleeRegs.s0 hCal7
    rw [hs0, BitVec.zero_add]
  have hD18 : s8.mach.data.dmem = s1.mach.data.dmem :=
    hD8.trans (hD7.trans (hD6.trans (hD5.trans (hD4.trans (hD3.trans hD2)))))
  have hL18 : s8.mmioLog = st.mmioLog :=
    hL8.trans (hL7.trans (hL6.trans (hL5.trans (hL4.trans (hL3.trans (hL2.trans hL1))))))
  have hSp8 : s8.mach.data.regs.get .sp = spBase :=
    (aSnSp hSn8).trans (get_eq_of_rf hR7 (get_eq_of_rf hR6 ((aSnSp hSn5).trans
      (get_eq_of_rf hR4 ((aSnSp hSn3).trans hSp2)))))
  have hRa8 : s8.mach.data.regs.get .ra = ra :=
    (aSnRa hSn8).trans (get_eq_of_rf hR7 (get_eq_of_rf hR6 ((aSnRa hSn5).trans
      (get_eq_of_rf hR4 ((aSnRa hSn3).trans hRa2)))))
  have hA3_8 : s8.mach.data.regs.get .a3 = dst + 64#32 :=
    (aSn3 hSn8).trans (get_eq_of_rf hR7 (get_eq_of_rf hR6 hA3_5))
  have hA4_8 : s8.mach.data.regs.get .a4 = 64#32 :=
    (aSn4 hSn8).trans (get_eq_of_rf hR7 (get_eq_of_rf hR6 hA4_5))
  have hA7_8 : s8.mach.data.regs.get .a7 = 64#32 :=
    (aSn7 hSn8).trans (get_eq_of_rf hR7 (get_eq_of_rf hR6 hA7_5))
  have hT6_8 : s8.mach.data.regs.get .t6 = dst :=
    (aSnt6 hSn8).trans (get_eq_of_rf hR7 (get_eq_of_rf hR6 hT6_5))
  -- 16-iteration M0 MMIO word-read + SRAM word-write loop
  let frDst := (CryptoRegionV2.word spBase 4 stW1).asSep ⋆ frame
  let Inv (i : Nat) (s : MmioState 32) : Prop :=
    ∃ (w : Nat → BitVec 32) (evs : List (MmioEvent 32)),
      i ≤ 16 ∧ s.mmioLog = evs ++ st.mmioLog ∧
      evs = ((List.range i).map fun j =>
        .read (src0 + BitVec.ofNat 32 (4 * j)) (w j) 32).reverse ∧
      HasOrderedMmio evs ((List.range i).map fun j =>
        .read (src0 + BitVec.ofNat 32 (4 * j)) (w j) 32) ∧
      s.mach.pc = pc64 (if i < 16 then 0x60013eb4#32 else 0x60013ec2#32) ∧
      s.mach.data.regs.get .a2 = src0 + BitVec.ofNat 32 (4 * i) ∧
      s.mach.data.regs.get .a3 = dst + 64#32 ∧ s.mach.data.regs.get .a4 = 64#32 ∧
      s.mach.data.regs.get .a7 = 64#32 ∧ s.mach.data.regs.get .t6 = dst + BitVec.ofNat 32 (4 * i) ∧
      s.mach.data.regs.get .sp = spBase ∧ s.mach.data.regs.get .ra = ra ∧
      rfCalleeRegs s.mach.data.regs = { cal0 with s0 := src0 } ∧
      Bao1xMmioMemLayout s.mach.data.dmem ∧
      (s.mach.data.dmem =⋆
        (CryptoRegionV2.word dst 16 (fun j => if j < i then w j else dstInit j)).asSep ⋆ frDst)
  have hStep : ∀ i s, Inv i s → i < 16 → ∃ k s', Boot0Steps env k s s' ∧ Inv (i + 1) s' := by
    intro i s ⟨w, evs, _, hL, hEvsEq, hOrd, hP, h2, h3, h4, h7, ht6, hSpI, hRaI, hCI, hLyI, hMI⟩ hi
    simp only [hi, ↓reduceIte] at hP
    let addrI := src0 + BitVec.ofNat 32 (4 * i)
    let wi := env.mmioRead s.tick addrI 32
    have hLw := boot0Step_mmio_lw (env := env) (st := s) (addr := addrI) hLyI hP
      hBr.2.2.2.2.1 (by rw [h2]; exact BitVec.add_zero _)
      (lkey600_al i hi) (Or.inl (lkey600_ap_m0 i hi))
    let sa := mkNextState env s (s.mach.data.regs.set .a5 wi) s.mach.data.dmem 0x60013eb6#32
      (.read addrI wi 32 :: s.mmioLog)
    have hSaNe : ∀ {r : Reg}, r ≠ .a5 → sa.mach.data.regs.get r = s.mach.data.regs.get r :=
      fun hne => by dsimp only [sa, mkNextState]; exact RegFile.get_set_of_ne _ hne.symm _
    have hSaA5 : sa.mach.data.regs.get .a5 = wi := by
      dsimp only [sa, mkNextState]; exact RegFile.get_set_same _ (by decide) _
    let curW : Nat → BitVec 32 := fun j => if j < i then w j else dstInit j
    let ms0 : CryptoMemV2 := ⟨.word dst 16 curW, .empty, .empty, .empty, .empty, .empty⟩
    let rs0 := mkCryptoRegsV2 sa.mach.data.regs
      [(.a5, .val wi), (.t6, .ptr 0 dst (BitVec.ofNat 32 (4 * i)))]
    have hAgA : rs0.agrees ms0 sa.mach.data.regs := by
      apply mkCryptoRegsV2_agrees; intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨(fun h => by cases h), hSaA5, trivial⟩
      · exact ⟨(fun h => by cases h), (hSaNe (r := .t6) (by decide)).trans ht6, rfl⟩
    have hOffN : (BitVec.ofNat 32 (4 * i)).toNat = 4 * i :=
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hi (by decide)) (by decide))
    have hSw := symV2_sw0_word 4 .a5 .t6 0x60013eb6#32 dst wi 0 16 curW
      (BitVec.ofNat 32 (4 * i)) rs0 ms0 rfl rfl rfl
      (by rw [hOffN]; exact Nat.mul_mod_right 4 i)
      (by rw [hOffN]; exact nat_mul4_add4_le_mb hi)
    have hRun1 : cryptoSymTraceV2W (fun t => t == 0) tr_m0_sw1 ⟨0x60013eb6#32, rs0, ms0⟩ =
        some ⟨0x60013eba#32, rs0,
          ms0.set 0 (.word dst 16 (fun j => if j == i then wi else curW j))⟩ := by
      have h := cryptoSymTraceV2W_sw0_run (rs2 := .a5) (breg := .t6) (pc := 0x60013eb6#32)
        (sz := 4) (rs0 := rs0) (ms0 := ms0) rfl hSw
      rw [hOffN, Nat.mul_div_right i (by decide)] at h; exact h
    have hM0 : ms0.Matches frDst sa.mach.data.dmem :=
      cryptoMemV2_mk1_matches ⟨hDstAl, Nat.le_of_lt hDstNW⟩ hMI
    have hSr0 : ms0.InSramMask (fun t => t == 0) := inSramMask_mk0 hDstSr
    rcases cryptoSymTraceV2W_sound env (fun t => t == 0) tr_m0_sw1
      (cs := ⟨0x60013eb6#32, rs0, ms0⟩) (frame := frDst) (st := sa) hT.2.2.2.2.1
      ⟨rfl, hAgA, hM0⟩ hSr0 hLyI hRun1 with ⟨sa1, hBa1, hLa1, ⟨hPa1, hRa1, hMa1⟩, _, hLya1, _⟩
    let rfa1 := sa1.mach.data.regs
    rcases symV2W_alu_s1 env tr_m0_inc hT.2.2.2.2.2.1 rfl 0x60013ebe#32
      { rfAluSnap rfa1 with t6 := rfa1.X31 + 4#32, a2 := rfa1.X12 + 4#32 } hPa1 hLya1 rfl
      with ⟨sb, hBb, hLb, hPb, hDb, hLyb, hSnb⟩
    have hSa1T6 : sa1.mach.data.regs.get .t6 = dst + BitVec.ofNat 32 (4 * i) := (hRa1 .t6).1
    have hSa1A2 : sa1.mach.data.regs.get .a2 = sa.mach.data.regs.get .a2 := (hRa1 .a2).1
    have hT6b : sb.mach.data.regs.get .t6 = dst + BitVec.ofNat 32 (4 * (i + 1)) := by
      rw [aSnt6 hSnb]; change sa1.mach.data.regs.get .t6 + 4#32 = _
      rw [hSa1T6, BitVec.add_assoc, show BitVec.ofNat 32 (4 * i) + 4#32 =
        BitVec.ofNat 32 (4 * (i + 1)) by rw [Nat.mul_add, BitVec.ofNat_add]]
    have hA2b : sb.mach.data.regs.get .a2 = src0 + BitVec.ofNat 32 (4 * (i + 1)) := by
      rw [aSn2 hSnb]; change sa1.mach.data.regs.get .a2 + 4#32 = _
      rw [hSa1A2, hSaNe (by decide), h2, BitVec.add_assoc, show BitVec.ofNat 32 (4 * i) + 4#32 =
        BitVec.ofNat 32 (4 * (i + 1)) by rw [Nat.mul_add, BitVec.ofNat_add]]
    have hA3b : sb.mach.data.regs.get .a3 = dst + 64#32 :=
      (aSn3 hSnb).trans ((hRa1 .a3).1.trans ((hSaNe (by decide)).trans h3))
    rcases boot0Step_bltu env hPb hBr.2.2.2.2.2.1 (by decide)
      with ⟨sc, hSc, hLc, hPc', hRc, hDc⟩
    have hUlt : (sb.mach.data.regs.get .t6).ult (sb.mach.data.regs.get .a3) =
        decide (i + 1 < 16) := by
      rw [hT6b, hA3b, BitVec.ult_eq_decide,
          bv32_add_ofNat_toNat_vr (nat_add_mul4_lt_mb (n := 16) hDstNW hi),
          bv32_add_ofNat_toNat_vr (k := 64) hDstNW]
      by_cases hlt : i + 1 < 16
      · rw [decide_eq_true (nat_add_mul4_lt_iff_mb.mpr hlt), decide_eq_true hlt]
      · rw [decide_eq_false (fun h => hlt (nat_add_mul4_lt_iff_mb.mp h)), decide_eq_false hlt]
    let w' : Nat → BitVec 32 := fun j => if j = i then wi else w j
    have hEvsEq' : .read addrI wi 32 :: evs =
        ((List.range (i + 1)).map fun j =>
          .read (src0 + BitVec.ofNat 32 (4 * j)) (w' j) 32).reverse := by
      rw [List.range_succ, List.map_append, List.map_singleton, List.reverse_append,
          List.reverse_singleton, List.singleton_append, hEvsEq]
      congr 1
      · dsimp only [w', addrI]; simp only [↓reduceIte]
      · congr 1; apply List.map_congr_left; intro j hj; rw [List.mem_range] at hj
        dsimp only [w']; simp only [Nat.ne_of_lt hj, ↓reduceIte]
    have hOrd' : HasOrderedMmio (.read addrI wi 32 :: evs)
        ((List.range (i + 1)).map fun j => .read (src0 + BitVec.ofNat 32 (4 * j)) (w' j) 32) := by
      rw [List.range_succ, List.map_append, List.map_singleton]
      have hMapEq :
          (List.range i).map (fun j =>
            MmioEvent.read (src0 + BitVec.ofNat 32 (4 * j)) (w' j) 32) =
          (List.range i).map (fun j =>
            MmioEvent.read (src0 + BitVec.ofNat 32 (4 * j)) (w j) 32) := by
        apply List.map_congr_left; intro j hj; rw [List.mem_range] at hj
        dsimp only [w']; simp only [Nat.ne_of_lt hj, ↓reduceIte]
      rw [hMapEq]; dsimp only [w']; simp only [↓reduceIte]
      exact hasOrderedMmio_join_vr hOrd (hasOrderedMmio_singleton_vr _)
    let nxtW : Nat → BitVec 32 := fun j => if j < i + 1 then w' j else dstInit j
    have hMc : sc.mach.data.dmem =⋆ (CryptoRegionV2.word dst 16 nxtW).asSep ⋆ frDst := by
      rw [hDc, hDb]; have hU := (cryptoMemV2_mk1_unmatch hMa1).2
      rw [wordRegionV2_congr dst 16 (fun j => if j == i then wi else curW j) nxtW (fun j _ => by
        dsimp only [curW, w', nxtW]
        by_cases hj : j = i
        · subst hj; simp only [beq_self_eq_true, Nat.lt_succ_self, ↓reduceIte]
        · simp only [beq_iff_eq, hj, nat_lt_succ_of_ne_mb hj, ↓reduceIte])] at hU
      exact hU
    have hCalA : rfCalleeRegs sa.mach.data.regs = { cal0 with s0 := src0 } := by
      have hEq : rfCalleeRegs (s.mach.data.regs.set .a5 wi) = rfCalleeRegs s.mach.data.regs := rfl
      exact hEq.trans hCI
    have hLogC : sc.mmioLog = (.read addrI wi 32 :: evs) ++ st.mmioLog := by
      rw [hLc, hLb, hLa1]; dsimp only [sa, mkNextState]; rw [hL]; rfl
    refine ⟨_, sc, ((boot0Steps_one hLw).trans (hBa1.trans hBb)).trans (boot0Steps_one hSc), w',
      .read addrI wi 32 :: evs, hi, hLogC, hEvsEq', hOrd',
      by rw [hPc', hUlt]
         by_cases hlt : i + 1 < 16 <;>
           simp only [hlt, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] <;> rfl,
      by rw [hRc]; exact hA2b, by rw [hRc]; exact hA3b,
      by rw [hRc]; exact (aSn4 hSnb).trans ((hRa1 .a4).1.trans ((hSaNe (by decide)).trans h4)),
      by rw [hRc]; exact (aSn7 hSnb).trans ((hRa1 .a7).1.trans ((hSaNe (by decide)).trans h7)),
      by rw [hRc]; exact hT6b,
      by rw [hRc]; exact (aSnSp hSnb).trans ((hRa1 .sp).1.trans ((hSaNe (by decide)).trans hSpI)),
      by rw [hRc]; exact (aSnRa hSnb).trans ((hRa1 .ra).1.trans ((hSaNe (by decide)).trans hRaI)),
      by rw [hRc]; exact (aSnCal hSnb).trans ((calleeRegs_rf_eq hRa1 rfl).trans hCalA),
      hDc ▸ hLyb, hMc⟩
  rcases boot0Loop_iter_vr hStep 16 0 s8 (by decide)
      ⟨dstInit, [], Nat.zero_le 16, hL18, rfl, trivial, by rw [hP8]; rfl,
       by rw [hA2_8]; exact (BitVec.add_zero _).symm,
       hA3_8, hA4_8, hA7_8, by rw [hT6_8]; exact (BitVec.add_zero _).symm,
       hSp8, hRa8, hCal8, hLy8, by
         rw [hD18, wordRegionV2_congr dst 16 _ dstInit (fun j _ => by
           simp only [Nat.not_lt_zero, ↓reduceIte])]
         dsimp only [frSp, frDst] at hM1s ⊢; rw [sep_comm_l] at hM1s; exact hM1s⟩
    with ⟨kLp, s9, hBLp, w, evs, _, hL9, hEvsEq9, hOrd9, hP9, _, hA3_9, hA4_9, hA7_9, _, hSp9, hRa9,
      hCal9, hLy9, hM9⟩
  simp only [Nat.zero_add, Nat.lt_irrefl, ↓reduceIte] at hP9
  -- Epilogue (`tr_m0_ep1` + `BLTU a3, a4` not taken + `tr_m0_ep2` + `ret`)
  let rf9 := s9.mach.data.regs
  rcases symV2W_alu_s1 env tr_m0_ep1 hT.2.2.2.2.2.2.1 rfl 0x60013ece#32
    { rfAluSnap rf9 with
      a1 := rf9.X8 + rf9.X14, a2 := rf9.X17 &&& 3#32, a4 := rf9.X13 + (rf9.X17 &&& 3#32) }
    hP9 hLy9 rfl
    with ⟨s10, hB10, hL10, hP10, hD10, hLy10, hSn10⟩
  rcases boot0Step_bltu env hP10 hBr.2.2.2.2.2.2.1 (by decide)
    with ⟨s11, hS11, hL11, hP11, hR11, hD11⟩
  have hBr11 : (s10.mach.data.regs.get .a3).ult (s10.mach.data.regs.get .a4) = false := by
    rw [(aSn3 hSn10).trans hA3_9, aSn4 hSn10]
    change (dst + 64#32).ult (rf9.get .a3 + (rf9.get .a7 &&& 3#32)) = false
    rw [hA3_9, hA7_9, show (64#32 : BitVec 32) &&& 3#32 = 0#32 from rfl, BitVec.add_zero,
        BitVec.ult_eq_decide, decide_eq_false (Nat.lt_irrefl _)]
  simp only [hBr11, Bool.false_eq_true, ↓reduceIte] at hP11
  let rf11 := s11.mach.data.regs
  let r11 := mkCryptoRegsV2 rf11 [(.sp, .ptr 0 spBase 0#32)]
  have hAg11 : r11.agrees ⟨.word spBase 4 stW1, .empty, .empty, .empty, .empty, .empty⟩ rf11 := by
    apply mkCryptoRegsV2_agrees; intro p hp; simp only [List.mem_singleton] at hp; subst hp
    exact ⟨(fun h => by cases h),
      (by dsimp only [rf11]; rw [hR11]
          exact (aSnSp hSn10).trans (hSp9.trans (BitVec.add_zero _).symm)),
      rfl⟩
  let frW := (CryptoRegionV2.word dst 16 w).asSep ⋆ frame
  have hM11 : s11.mach.data.dmem =⋆ (CryptoRegionV2.word spBase 4 stW1).asSep ⋆ frW := by
    rw [hD11, hD10]
    rw [wordRegionV2_congr dst 16 (fun j => if j < 16 then w j else dstInit j) w
      (fun j hj => by simp only [hj, ↓reduceIte])] at hM9
    dsimp only [frDst, frW] at hM9 ⊢; rw [sep_comm_l] at hM9; exact hM9
  rcases symV2W_mk1_s1 env tr_m0_ep2 hT.2.2.2.2.2.2.2
    (r0 := .word spBase 4 stW1) (r1 := .word spBase 4 stW1) (frame := frW) 0x60013ef2#32
    { rfAluSnap rf11 with
      sp := spBase + (0#32 + 16#32), cal := { rfCalleeRegs rf11 with s0 := rf0.get .s0 } }
    hP11 hAg11 ⟨hSpAl, Nat.le_of_lt hSpNW⟩ hM11 hSpSr (hD11 ▸ hLy10) rfl
    with ⟨s12, hB12, hL12, hP12, hM12, hLy12, hSn12⟩
  have hRa12 : s12.mach.data.regs.get .ra = ra :=
    (aSnRa hSn12).trans (get_eq_of_rf hR11 ((aSnRa hSn10).trans hRa9))
  have hCal12 : rfCalleeRegs s12.mach.data.regs = cal0 := by
    rw [aSnCal hSn12]; have h11 : rfCalleeRegs rf11 = { cal0 with s0 := src0 } :=
      cal_eq_of_rf hR11 ((aSnCal hSn10).trans hCal9)
    rw [h11]; rfl
  rcases boot0Step_ret env hP12 hRa12 hRaAl hBr.2.2.2.2.2.2.2
    with ⟨s13, hS13, hL13, hP13, hR13, hD13⟩
  have hAllB := (((((((hB1.trans (boot0Steps_one hS2)).trans hB3).trans (boot0Steps_one hS4)).trans
    hB5).trans (boot0Steps_one hS6)).trans (boot0Steps_one hS7)).trans hB8).trans
    (((hBLp.trans hB10).trans (boot0Steps_one hS11)).trans (hB12.trans (boot0Steps_one hS13)))
  exact ⟨_, s13, stW1, w, evs, hAllB, hL13.trans (hL12.trans (hL11.trans (hL10.trans hL9))),
    hEvsEq9, hOrd9, hP13,
    by rw [hR13, aSnSp hSn12, show (0#32 : BitVec 32) + 16#32 = 16#32 from rfl],
    calleeRegs_to_forall (cal_eq_of_rf hR13 hCal12), hD13 ▸ hLy12,
    by rw [hD13]; dsimp only [frW] at hM12; rw [← sep_assoc] at hM12; exact hM12⟩

end -- public section

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_memset_zero_any'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_memset_zero_any

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_memcpy_m0_to_sram_64'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_memcpy_m0_to_sram_64

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
