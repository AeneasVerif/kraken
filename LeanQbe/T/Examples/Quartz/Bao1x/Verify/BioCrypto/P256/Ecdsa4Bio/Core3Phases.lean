/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core23RodataInit
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core23CombRun
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core23FifoLoops
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core3SafeGcdLoop
import Kraken.RISCV.Regs

/-!
# Core 3 (`p256_4core_c3`) Resumable Kahn Waves (`Ecdsa4Bio.Core3Phases`)

Kraken-backed `CoreIoExec 3` wave theorems covering `p256_4core_c3.S` from `_start` (`0x0000`)
through Boot, Phase 1 (`COMB_RUN_4C`), Phase 2 (Master mod-`N` SafeGCD), Phase 3 (Worker mod-`P`
SafeGCD), to `.Lc3_done` park (`0x0a48`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23

open Kraken Kraken.RISCV Kraken.RISCV.CT
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

local notation:max "bv32 " n:arg => BitVec.ofNat 32 n
local notation:max "pc2 " h:arg => pcAt 0#32 (2 * h)

local macro "rget_simp" : tactic =>
  `(tactic| simp only [RegFile.get_set_same, RegFile.get_set_of_ne, RegFile.get_x0,
    ne_eq, reduceCtorEq, not_false_eq_true, BitVec.zero_add])

local macro "sl_pcs" : tactic =>
  `(tactic| simp only [fetchPcsOfLeak_append, fetchPcsOfLeak, blockPcs,
    List.cons_append, List.nil_append])

local macro "ec_m " m:term : tactic =>
  `(tactic| (change (_ ⋆ _) $m; ecancel))

private abbrev chkS (h : Nat) (b : List (Nat × Instr)) : Prop :=
  checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop h) b = true

private abbrev chkB (h sz : Nat) (op : Operation) : Prop :=
  checkBioInsnAt (c23TextWords 3) h sz op = true

private theorem sl_lw_at {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {base off sz tr rd bReg imm v a} {R : Mem 32 → Prop} {rest Q}
    (ha : rf.get bReg + imm.toBitVec.setWidth 32 = a)
    (hmem : dm =⋆ Eq ((UInt32.ofBitVec v).At a) ⋆ R) (hal : isAligned .W32 a = true)
    (hk : ∀ rf' : RegFile 32, rf' = rf.set rd v →
      execStraightLineCT Config.rv32imc CtProfile.bao1x
        ⟨⟨⟨rf', dm, csrs⟩, pcAt base (off + sz)⟩,
          tr ++ [.fetch (base + bv32 off) sz,
                 .load (rf.get bReg + imm.toBitVec.setWidth 32) .W32]⟩ rest Q) :
    execStraightLineCT Config.rv32imc CtProfile.bao1x ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩
      ((sz, ⟨.LW rd ⟨bReg, .int64 imm⟩⟩) :: rest) Q :=
  sl_lw (by rw [ha]; exact hmem) (by rw [ha]; exact hal) hk

private theorem sl_sw_at {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {base off sz tr rs2 bReg imm old v a} {R : Mem 32 → Prop} {rest Q}
    (ha : rf.get bReg + imm.toBitVec.setWidth 32 = a) (hv : rf.get rs2 = v)
    (hmem : dm =⋆ Eq ((UInt32.ofBitVec old).At a) ⋆ R) (hal : isAligned .W32 a = true)
    (hk : ∀ dm' : Mem 32, (dm' =⋆ Eq ((UInt32.ofBitVec v).At a) ⋆ R) →
      execStraightLineCT Config.rv32imc CtProfile.bao1x
        ⟨⟨⟨rf, dm', csrs⟩, pcAt base (off + sz)⟩,
          tr ++ [.fetch (base + bv32 off) sz,
                 .store (rf.get bReg + imm.toBitVec.setWidth 32) .W32]⟩ rest Q) :
    execStraightLineCT Config.rv32imc CtProfile.bao1x ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩
      ((sz, ⟨.SW rs2 ⟨bReg, .int64 imm⟩⟩) :: rest) Q :=
  sl_sw (old := UInt32.ofBitVec old) (by rw [ha]; exact hmem) (by rw [ha]; exact hal)
    fun dm' h => hk dm' (by rw [ha, hv] at h; exact h)

private theorem bioOff_eq {dm₀ dm₁ : Mem 32} {sh₀ sh₁ sh₂ : BioSharedState}
    (hd : dm₁ = dm₀) (hf : sh₁.filter = sh₀.filter)
    (h1 : bioOffDmemPreserved 3 dm₀ sh₀ sh₁) (h2 : bioOffDmemPreserved 3 dm₁ sh₁ sh₂) :
    bioOffDmemPreserved 3 dm₀ sh₀ sh₂ :=
  bioOffDmemPreserved_trans'' (fun _ => by rw [hd]) hf h1 h2

/-- Canonical Core 3 stack pointer `sp = 0x1000 - 304 = 0x0ed0`. -/
abbrev c3Sp : BitVec 32 := 0x0ed0#32

theorem c3Sp_aligned : isAligned .W32 c3Sp = true := by decide

theorem c3SlotNe0 : ∀ i : Fin 8, slotAddr c3Sp i ≠ 0#32 := by
  intro ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
    simp only [slotAddr]
    decide

/-! ## 1. 2-Byte `C.LWSP x(16+fid), imm(base)` & 8-Word SRAM Copy Loop Helpers -/

private theorem pc_next_even2 {pc : BitVec 32} (hev : pc.getLsbD 0 = false) :
    ((pc &&& ~~~1#32) + bv32 2) &&& ~~~1#32 = pc + bv32 2 ∧
    (pc + bv32 2).getLsbD 0 = false := by
  have h1 : pc &&& ~~~1#32 = pc := and_not_one_eq_self_of_even' hev
  have hmod : pc.toNat % 2 = 0 := by
    simp only [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not] at hev
    omega
  have h2 : (pc + bv32 2).getLsbD 0 = false := by
    simp only [BitVec.getLsbD, Nat.testBit_zero, BitVec.toNat_add, BitVec.toNat_ofNat,
      decide_eq_false_iff_not]; omega
  exact ⟨by rw [h1, and_not_one_eq_self_of_even' h2], h2⟩

private theorem bioReadWord32_of_sep_u32_c3 {cid : CoreId} {sh : BioSharedState}
    {dmem : Mem 32} {a v : BitVec 32} {R : Mem 32 → Prop}
    (hag : bioMemAgrees cid sh dmem)
    (hmem : dmem =⋆ Eq ((UInt32.ofBitVec v).At a) ⋆ R)
    (hal : isAligned .W32 a = true) (haFit : a.toNat + 4 ≤ 0x1000) :
    bioReadWord32 cid sh a = v := by
  have h1 : dmem =⋆ Eq ((words32ToBytes [v]).At a) ⋆ R := by
    rwa [show words32ToBytes [v] = (UInt32.ofBitVec v).toBytes by
      simp only [words32ToBytes, List.append_nil, u32ToLEBytes_eq_toBytes]]
  have hal4 : a.toNat % 4 = 0 := by
    have h2 : a.extractLsb' 0 2 = 0#2 := by
      unfold isAligned at hal
      exact beq_iff_eq.mp hal
    have := congrArg BitVec.toNat h2
    simp [BitVec.extractLsb'] at this
    exact this
  have hr := bioMemAgrees_readBioWords_sep hal4 (by simpa using haFit) hag h1
  have hg := congrArg (fun l => l[0]?) hr
  rw [List.getElem?_eq_getElem (by rw [readBioWords_length]; simp),
    readBioWords_getElem cid sh a (by simp)] at hg
  simpa only [Nat.mul_zero, BitVec.add_zero, List.getElem?_cons_zero, Option.some.injEq] using hg

private theorem vec4_get_set_ne_c3 {α : Type} (v : Vec4 α) (i j : Fin 4) (x : α) (hne : j ≠ i) :
    (v.set i x).get j = v.get j := by
  rcases i with ⟨a, ha⟩
  rcases j with ⟨b, hb⟩
  match a, ha, b, hb with
  | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ | 3, _, 3, _ => exact absurd rfl hne
  | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 1, _, 0, _ | 1, _, 2, _ | 1, _, 3, _
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 3, _ | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ => rfl

private theorem step_lwPushFifo2_ex {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {ks : MachineState 32} {h0 : Nat} {fid : FifoId} {base : Reg} {imm : Int64}
    {v : BitVec 32} {es : List (BitVec 32)} {R : Mem 32 → Prop}
    (hrel : BioKrakenRelScratch cid (c23TextBytes cid) 0#32 c sh ks)
    (hpc : ks.pc = pc2 h0)
    (hchk : checkBioInsnAt (c23TextWords cid) h0 2 (.LW (fifoReg fid) ⟨base, .int64 imm⟩) = true)
    (hbase : base.toNat < 16)
    (hmem : ks.data.dmem =⋆ Eq ((UInt32.ofBitVec v).At (ks.data.regs.get base +
      imm.toBitVec.setWidth 32)) ⋆ R)
    (hal : isAligned .W32 (ks.data.regs.get base + imm.toBitVec.setWidth 32) = true)
    (haFit : (ks.data.regs.get base + imm.toBitVec.setWidth 32).toNat + 4 ≤ 0x1000)
    (hent : (sh.fifos.get fid).entries = es) (hlen : es.length < 8) :
    ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = [bv32 (2 * h0)].length →
        CoreIoExec cid c sh clks c' sh' [.fifoPush fid v] [bv32 (2 * h0)]) ∧
      BioKrakenRelScratch cid (c23TextBytes cid) 0#32 c' sh' ks' ∧
      ks'.pc = pcAt 0#32 (2 * h0 + 2) ∧ ks'.data = ks.data ∧
      (sh'.fifos.get fid).entries = es ++ [v] ∧
      (∀ f : FifoId, f ≠ fid → sh'.fifos.get f = sh.fifos.get f) ∧
      sh'.eventBits = sh.eventBits ∧ sh'.filter = sh.filter ∧
      bioOffDmemPreserved cid ks.data.dmem sh sh' := by
  have hpcC := corePc_of_rel_pcAt hrel hpc
  obtain ⟨d, hdec, hwf, hdsz, hdop⟩ := bioDecode_of_checkBioInsnAt hrel hpcC hchk
  have ⟨hnext, hev⟩ := pc_next_even2 hrel.pcEven
  have hnextEq : ((c.pc &&& ~~~1#32) + bv32 d.size) &&& ~~~1#32 = bv32 (2 * h0 + 2) := by
    rw [hdsz, hnext, hpcC, ← BitVec.ofNat_add]
  have hev' : (bv32 (2 * h0 + 2)).getLsbD 0 = false := by
    rw [hpcC, ← BitVec.ofNat_add] at hev
    exact hev
  have hbEq : c.regs.get base = ks.data.regs.get base := (hrel.regsEq base hbase).symm
  have hw := bioFifo_writable_of_len_lt8 (by rw [hent]; exact hlen)
  have hvEq : bioReadWord32 cid sh (c.regs.get base + imm.toBitVec.setWidth 32) = v := by
    rw [hbEq]
    exact bioReadWord32_of_sep_u32_c3 hrel.memEq hmem hal haFit
  have hE : ∀ clk : BitVec 30, CoreIoExec cid c sh [clk]
      { c with pc := bv32 (2 * h0 + 2) }
      { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push v) }
      [.fifoPush fid v] [bv32 (2 * h0)] := fun clk => by
    have h := coreIoExec_lw_pushFifo clk hrel.notTrapped hrel.noPending hdec hwf hdop hbase hw
      (by rw [hbEq]; exact hal)
    dsimp only at h
    rwa [hnextEq, hvEq, hpcC] at h
  have hR := bioKrakenRelScratch_update_fifo_pc (fid := fid)
    (f' := (sh.fifos.get fid).push v) hrel hev'
  have hpcAt : pcAt 0#32 (2 * h0 + 2) = Int64.ofBitVec ((bv32 (2 * h0 + 2)).zeroExtend 64) := by
    simp [pcAt]
  rw [← hpcAt] at hR
  refine ⟨_, _, _, coreIoExec_single_of_forall hE, hR, rfl, rfl,
    ?_, fun f hf => vec4_get_set_ne_c3 _ _ _ _ hf, rfl, rfl,
    ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩⟩
  simp only [BioFifo.push, hw, ↓reduceIte, hent]
  rcases fid with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl

/-! ## 2. Stack Splitting & `Slots8` ↔ `WordsAt` Conversions -/

private theorem wordsAt_singleton_c3 (a w : BitVec 32) :
    WordsAt a [w] = Eq ((UInt32.ofBitVec w).At a) := by
  rw [wordsAt_eq_words32ToBytes a [w] (by simp)]
  simp only [words32ToBytes, List.append_nil, u32ToLEBytes_eq_toBytes]
  rfl

theorem wordsAt_split_c3 (addr : BitVec 32) (n : Nat) (ws : List (BitVec 32))
    (hle : n ≤ ws.length) (hfit : 4 * ws.length ≤ 2 ^ 32) :
    WordsAt addr ws = WordsAt addr (ws.take n) ⋆
      WordsAt (addr + bv32 (4 * n)) (ws.drop n) := by
  have hlen : (ws.take n).length = n := by
    rw [List.length_take]
    omega
  have h := wordsAt_append addr (ws.take n) (ws.drop n) (by simp; omega)
  rwa [List.take_append_drop, hlen] at h

theorem wordsAt_slots8_eq (base : BitVec 32) (s : Fin 8 → List (BitVec 32))
    (hLen : ∀ i : Fin 8, (s i).length = 8) :
    Slots8 base s =
      WordsAt base (s 0 ++ s 1 ++ s 2 ++ s 3) ⋆
      WordsAt (base + 128#32) (s 4 ++ s 5 ++ s 6 ++ s 7) := by
  have hL0 := hLen 0
  have hL1 := hLen 1
  have hL2 := hLen 2
  have hL3 := hLen 3
  have hL4 := hLen 4
  have hL5 := hLen 5
  have hL6 := hLen 6
  have hL7 := hLen 7
  rw [wordsAt_append base (s 0 ++ s 1 ++ s 2) (s 3) (by simp [hL0, hL1, hL2, hL3]),
    wordsAt_append base (s 0 ++ s 1) (s 2) (by simp [hL0, hL1, hL2]),
    wordsAt_append base (s 0) (s 1) (by simp [hL0, hL1]),
    wordsAt_append (base + 128#32) (s 4 ++ s 5 ++ s 6) (s 7) (by simp [hL4, hL5, hL6, hL7]),
    wordsAt_append (base + 128#32) (s 4 ++ s 5) (s 6) (by simp [hL4, hL5, hL6]),
    wordsAt_append (base + 128#32) (s 4) (s 5) (by simp [hL4, hL5])]
  simp only [List.length_append, hL0, hL1, hL2, hL4, hL5, hL6, Nat.reduceAdd, Nat.reduceMul]
  rw [show base + 128#32 + 32#32 = base + 160#32 by rw [BitVec.add_assoc]; rfl,
    show base + 128#32 + 64#32 = base + 192#32 by rw [BitVec.add_assoc]; rfl,
    show base + 128#32 + 96#32 = base + 224#32 by rw [BitVec.add_assoc]; rfl]
  unfold Slots8
  ac_rfl

/-- Decompose the initial 84-word stack `[0x0eb0, 0x1000)` into scratch words (`m0..r1`),
`Slots8 c3Sp s`, `kBuf` (`256(sp)`), `w0, w1, j` (`288..296(sp)`), and top pad (`300(sp)`). -/
theorem c3_stack84_to_slots8 (stk : List (BitVec 32)) (hL : stk.length = 84) :
    ∃ (pad3 : List (BitVec 32)) (m0 m1 m2 r0 r1 w0 w1 j top : BitVec 32)
      (s : Fin 8 → List (BitVec 32)) (kBuf : List (BitVec 32)),
      pad3.length = 3 ∧ (∀ i : Fin 8, (s i).length = 8) ∧ kBuf.length = 8 ∧
      WordsAt 0x0eb0#32 stk =
        WordsAt 0x0eb0#32 pad3 ⋆
        Eq ((UInt32.ofBitVec m0).At (c3Sp - 20#32)) ⋆
        Eq ((UInt32.ofBitVec m1).At (c3Sp - 16#32)) ⋆
        Eq ((UInt32.ofBitVec m2).At (c3Sp - 12#32)) ⋆
        Eq ((UInt32.ofBitVec r0).At (c3Sp - 8#32)) ⋆
        Eq ((UInt32.ofBitVec r1).At (c3Sp - 4#32)) ⋆
        Slots8 c3Sp s ⋆
        WordsAt (c3Sp + 256#32) kBuf ⋆
        Eq ((UInt32.ofBitVec w0).At (c3Sp + 288#32)) ⋆
        Eq ((UInt32.ofBitVec w1).At (c3Sp + 292#32)) ⋆
        Eq ((UInt32.ofBitVec j).At (c3Sp + 296#32)) ⋆
        Eq ((UInt32.ofBitVec top).At (c3Sp + 300#32)) := by
  let pad3 := stk.take 3
  let scr := (stk.drop 3).take 5
  let body := (stk.drop 8).take 64
  let kBuf := (stk.drop 72).take 8
  let tail4 := stk.drop 80
  match hscr : scr, (by simp [scr, hL] : scr.length = 5),
        htail : tail4, (by simp [tail4, hL] : tail4.length = 4) with
  | [m0, m1, m2, r0, r1], _, [w0, w1, j, top], _ =>
    let s : Fin 8 → List (BitVec 32) := fun i => (body.drop (8 * i.val)).take 8
    have hbodyL : body.length = 64 := by simp [body, hL]
    have hsL : ∀ i : Fin 8, (s i).length = 8 := fun i => by
      have := i.isLt
      simp only [s, List.length_take, List.length_drop, hbodyL]
      omega
    have hEqBody : WordsAt c3Sp body = Slots8 c3Sp s := by
      have hsl : ∀ k m, (body.drop k).take (8 + m) =
          (body.drop k).take 8 ++ (body.drop (k + 8)).take m := fun k m => by
        rw [List.take_add, List.drop_drop]
      have hb : body = (s 0 ++ s 1 ++ s 2 ++ s 3) ++ (s 4 ++ s 5 ++ s 6 ++ s 7) := by
        have h0 : body = (body.drop 0).take 64 := by
          rw [List.drop_zero, List.take_of_length_le (by omega)]
        rw [h0, hsl 0 56, hsl 8 48, hsl 16 40, hsl 24 32, hsl 32 24, hsl 40 16, hsl 48 8]
        simp only [s, List.append_assoc]
        rfl
      have hA := wordsAt_append c3Sp (s 0 ++ s 1 ++ s 2 ++ s 3) (s 4 ++ s 5 ++ s 6 ++ s 7)
        (by simp [hsL 0, hsL 1, hsL 2, hsL 3, hsL 4, hsL 5, hsL 6, hsL 7])
      rw [hb, wordsAt_slots8_eq c3Sp s hsL]
      simpa only [List.length_append, hsL 0, hsL 1, hsL 2, hsL 3] using hA
    refine ⟨pad3, m0, m1, m2, r0, r1, w0, w1, j, top, s, kBuf,
      by simp [pad3, hL], hsL, by simp [kBuf, hL], ?_⟩
    rw [wordsAt_split_c3 0x0eb0#32 3 stk (by omega) (by omega),
      wordsAt_split_c3 (0x0eb0#32 + bv32 (4 * 3)) 5 (stk.drop 3) (by simp [hL]) (by simp [hL]),
      wordsAt_split_c3 (0x0eb0#32 + bv32 (4 * 3) + bv32 (4 * 5)) 64
        ((stk.drop 3).drop 5) (by simp [hL]) (by simp [hL]),
      wordsAt_split_c3 (0x0eb0#32 + bv32 (4 * 3) + bv32 (4 * 5) + bv32 (4 * 64)) 8
        (((stk.drop 3).drop 5).drop 64) (by simp [hL]) (by simp [hL])]
    simp only [List.drop_drop, Nat.reduceAdd]
    rw [show stk.take 3 = pad3 from rfl, show (stk.drop 3).take 5 = [m0, m1, m2, r0, r1] from hscr,
      show (stk.drop 8).take 64 = body from rfl, show (stk.drop 72).take 8 = kBuf from rfl,
      show stk.drop 80 = [w0, w1, j, top] from htail,
      show (0x0eb0#32 : BitVec 32) + bv32 (4 * 3) = c3Sp - 20#32 by decide,
      show c3Sp - 20#32 + bv32 (4 * 5) = c3Sp by decide,
      show c3Sp + bv32 (4 * 64) = c3Sp + 256#32 by decide,
      show c3Sp + 256#32 + bv32 (4 * 8) = c3Sp + 288#32 by decide, hEqBody]
    have hS : WordsAt (c3Sp - 20#32) [m0, m1, m2, r0, r1] =
        Eq ((UInt32.ofBitVec m0).At (c3Sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m1).At (c3Sp - 16#32)) ⋆
        Eq ((UInt32.ofBitVec m2).At (c3Sp - 12#32)) ⋆ Eq ((UInt32.ofBitVec r0).At (c3Sp - 8#32)) ⋆
        Eq ((UInt32.ofBitVec r1).At (c3Sp - 4#32)) := by
      change Eq ((UInt32.ofBitVec m0).At _) ⋆ (Eq ((UInt32.ofBitVec m1).At _) ⋆
        (Eq ((UInt32.ofBitVec m2).At _) ⋆ (Eq ((UInt32.ofBitVec r0).At _) ⋆
        WordsAt _ [r1]))) = _
      rw [wordsAt_singleton_c3,
        show c3Sp - 20#32 + 4#32 = c3Sp - 16#32 by decide,
        show c3Sp - 16#32 + 4#32 = c3Sp - 12#32 by decide,
        show c3Sp - 12#32 + 4#32 = c3Sp - 8#32 by decide,
        show c3Sp - 8#32 + 4#32 = c3Sp - 4#32 by decide]; simp only [Std.ExtHashMap.sep_assoc]
    have hT : WordsAt (c3Sp + 288#32) [w0, w1, j, top] =
        Eq ((UInt32.ofBitVec w0).At (c3Sp + 288#32)) ⋆
        Eq ((UInt32.ofBitVec w1).At (c3Sp + 292#32)) ⋆
        Eq ((UInt32.ofBitVec j).At (c3Sp + 296#32)) ⋆
        Eq ((UInt32.ofBitVec top).At (c3Sp + 300#32)) := by
      change Eq ((UInt32.ofBitVec w0).At _) ⋆ (Eq ((UInt32.ofBitVec w1).At _) ⋆
        (Eq ((UInt32.ofBitVec j).At _) ⋆ WordsAt _ [top])) = _
      rw [wordsAt_singleton_c3,
        show c3Sp + 288#32 + 4#32 = c3Sp + 292#32 by decide,
        show c3Sp + 292#32 + 4#32 = c3Sp + 296#32 by decide,
        show c3Sp + 296#32 + 4#32 = c3Sp + 300#32 by decide]; simp only [Std.ExtHashMap.sep_assoc]
    rw [hS, hT]
    ac_rfl

/-- Repartition `Slots8 c3Sp s` (`64` words) into raw `9+9+9+9+28` SafeGCD frame regions. -/
theorem c3_slots8_to_rawFg (s : Fin 8 → List (BitVec 32)) (hLen : ∀ i : Fin 8, (s i).length = 8) :
    ∃ (a9 g9 b9 : List (BitVec 32)) (u0 v0 q0 r0 rem0 ra0 mode0 d0 ping0 : BitVec 32)
      (tail28 : List (BitVec 32)),
      a9.length = 9 ∧ g9.length = 9 ∧ b9.length = 9 ∧ tail28.length = 28 ∧
      Slots8 c3Sp s =
        WordsAt c3Sp a9 ⋆ WordsAt (c3Sp + 36#32) g9 ⋆ WordsAt (c3Sp + 72#32) b9 ⋆
        Eq ((UInt32.ofBitVec u0).At (c3Sp + 108#32)) ⋆
        Eq ((UInt32.ofBitVec v0).At (c3Sp + 112#32)) ⋆
        Eq ((UInt32.ofBitVec q0).At (c3Sp + 116#32)) ⋆
        Eq ((UInt32.ofBitVec r0).At (c3Sp + 120#32)) ⋆
        Eq ((UInt32.ofBitVec rem0).At (c3Sp + 124#32)) ⋆
        Eq ((UInt32.ofBitVec ra0).At (c3Sp + 128#32)) ⋆
        Eq ((UInt32.ofBitVec mode0).At (c3Sp + 132#32)) ⋆
        Eq ((UInt32.ofBitVec d0).At (c3Sp + 136#32)) ⋆
        Eq ((UInt32.ofBitVec ping0).At (c3Sp + 140#32)) ⋆ WordsAt (c3Sp + 144#32) tail28 := by
  let ws64 := (s 0 ++ s 1 ++ s 2 ++ s 3) ++ (s 4 ++ s 5 ++ s 6 ++ s 7)
  have h64 : ws64.length = 64 := by
    simp [ws64, hLen 0, hLen 1, hLen 2, hLen 3, hLen 4, hLen 5, hLen 6, hLen 7]
  have hW64 : Slots8 c3Sp s = WordsAt c3Sp ws64 := by
    have hA := wordsAt_append c3Sp (s 0 ++ s 1 ++ s 2 ++ s 3) (s 4 ++ s 5 ++ s 6 ++ s 7)
      (by simp [hLen 0, hLen 1, hLen 2, hLen 3, hLen 4, hLen 5, hLen 6, hLen 7])
    rw [wordsAt_slots8_eq c3Sp s hLen]
    simpa only [List.length_append, hLen 0, hLen 1, hLen 2, hLen 3] using hA.symm
  let a9 := ws64.take 9
  let g9 := (ws64.drop 9).take 9
  let b9 := (ws64.drop 18).take 9
  let sc9 := (ws64.drop 27).take 9
  let t28 := ws64.drop 36
  match hsc : sc9, (by simp [sc9, h64] : sc9.length = 9) with
  | [u0, v0, q0, r0, rem0, ra0, mode0, d0, ping0], _ =>
    refine ⟨a9, g9, b9, u0, v0, q0, r0, rem0, ra0, mode0, d0, ping0, t28,
      by simp [a9, h64], by simp [g9, h64], by simp [b9, h64], by simp [t28, h64], ?_⟩
    rw [hW64, wordsAt_split_c3 c3Sp 9 ws64 (by omega) (by omega),
      wordsAt_split_c3 (c3Sp + bv32 (4 * 9)) 9 (ws64.drop 9) (by simp [h64]) (by simp [h64]),
      wordsAt_split_c3 (c3Sp + bv32 (4 * 9) + bv32 (4 * 9)) 9
        ((ws64.drop 9).drop 9) (by simp [h64]) (by simp [h64]),
      wordsAt_split_c3 (c3Sp + bv32 (4 * 9) + bv32 (4 * 9) + bv32 (4 * 9)) 9
        (((ws64.drop 9).drop 9).drop 9) (by simp [h64]) (by simp [h64])]
    simp only [List.drop_drop, Nat.reduceAdd]
    rw [show ws64.take 9 = a9 from rfl, show (ws64.drop 9).take 9 = g9 from rfl,
      show (ws64.drop 18).take 9 = b9 from rfl,
      show (ws64.drop 27).take 9 = [u0, v0, q0, r0, rem0, ra0, mode0, d0, ping0] from hsc,
      show ws64.drop 36 = t28 from rfl,
      show c3Sp + bv32 (4 * 9) = c3Sp + 36#32 by decide,
      show c3Sp + 36#32 + bv32 (4 * 9) = c3Sp + 72#32 by decide,
      show c3Sp + 72#32 + bv32 (4 * 9) = c3Sp + 108#32 by decide,
      show c3Sp + 108#32 + bv32 (4 * 9) = c3Sp + 144#32 by decide]
    have hSc : WordsAt (c3Sp + 108#32) [u0, v0, q0, r0, rem0, ra0, mode0, d0, ping0] =
        Eq ((UInt32.ofBitVec u0).At (c3Sp + 108#32)) ⋆
        Eq ((UInt32.ofBitVec v0).At (c3Sp + 112#32)) ⋆
        Eq ((UInt32.ofBitVec q0).At (c3Sp + 116#32)) ⋆
        Eq ((UInt32.ofBitVec r0).At (c3Sp + 120#32)) ⋆
        Eq ((UInt32.ofBitVec rem0).At (c3Sp + 124#32)) ⋆
        Eq ((UInt32.ofBitVec ra0).At (c3Sp + 128#32)) ⋆
        Eq ((UInt32.ofBitVec mode0).At (c3Sp + 132#32)) ⋆
        Eq ((UInt32.ofBitVec d0).At (c3Sp + 136#32)) ⋆
        Eq ((UInt32.ofBitVec ping0).At (c3Sp + 140#32)) := by
      change Eq ((UInt32.ofBitVec u0).At _) ⋆ (Eq ((UInt32.ofBitVec v0).At _) ⋆
        (Eq ((UInt32.ofBitVec q0).At _) ⋆ (Eq ((UInt32.ofBitVec r0).At _) ⋆
        (Eq ((UInt32.ofBitVec rem0).At _) ⋆ (Eq ((UInt32.ofBitVec ra0).At _) ⋆
        (Eq ((UInt32.ofBitVec mode0).At _) ⋆ (Eq ((UInt32.ofBitVec d0).At _) ⋆
        WordsAt _ [ping0]))))))) = _
      rw [wordsAt_singleton_c3,
        show c3Sp + 108#32 + 4#32 = c3Sp + 112#32 by decide,
        show c3Sp + 112#32 + 4#32 = c3Sp + 116#32 by decide,
        show c3Sp + 116#32 + 4#32 = c3Sp + 120#32 by decide,
        show c3Sp + 120#32 + 4#32 = c3Sp + 124#32 by decide,
        show c3Sp + 124#32 + 4#32 = c3Sp + 128#32 by decide,
        show c3Sp + 128#32 + 4#32 = c3Sp + 132#32 by decide,
        show c3Sp + 132#32 + 4#32 = c3Sp + 136#32 by decide,
        show c3Sp + 136#32 + 4#32 = c3Sp + 140#32 by decide]; simp only [Std.ExtHashMap.sep_assoc]
    rw [hSc]
    ac_rfl

/-! ## 3. Exact Core 3 Main Instruction Streams & `decide +kernel` Checks -/

noncomputable def c3BootSetupBody : List (Nat × Instr) :=
  [ (2, ⟨.ADDI .sp .sp (.int64 (-304))⟩)
  , (2, ⟨.LUI .a0 (.int64 1)⟩), (4, ⟨.ADDI .a0 .a0 (.int64 (-1392))⟩)
  , (2, ⟨.ADDI .a2 .x0 (.int64 8)⟩) ]

noncomputable def c3CopyLoopBody : List (Nat × Instr) :=
  [ (2, ⟨.LW .a3 ⟨.a0, .int64 0⟩⟩), (2, ⟨.SW .a3 ⟨.a1, .int64 0⟩⟩)
  , (2, ⟨.ADDI .a0 .a0 (.int64 4)⟩), (2, ⟨.ADDI .a1 .a1 (.int64 4)⟩)
  , (2, ⟨.ADDI .a2 .a2 (.int64 (-1))⟩) ]

noncomputable def c3CopyIterPcs : List (BitVec 32) :=
  blockPcs 0#32 (2 * 1292) c3CopyLoopBody ++ [bv32 (2 * 1297)]

noncomputable def c3Copy8Pcs : List (BitVec 32) :=
  (List.replicate 8 c3CopyIterPcs).flatten

private theorem c3_main_chks :
    chkS 0 [(4, ⟨.LUI .sp (.int64 1)⟩)] ∧
    chkS 2 [(4, ⟨.JAL .x0 (.int64 2396)⟩)] ∧
    chkS 1200 c3BootSetupBody ∧
    chkB 1205 4 (.LW (fifoReg 3) ⟨.a0, .int64 0⟩) ∧
    chkS 1207 fifoLoopStepBody ∧
    chkS 1209 [(2, ⟨.BNE .a2 .x0 (.int64 (-8))⟩)] ∧
    chkS 1210 [(4, ⟨.ADDI .a0 .x0 (.int64 32)⟩)] ∧
    chkS 1212 [(2, ⟨.JAL .ra (.int64 (-216))⟩)] ∧
    chkB 1213 4 (.SW (fifoReg 3) ⟨.sp, .int64 288⟩) ∧
    chkB 1215 4 (.SW (fifoReg 3) ⟨.sp, .int64 292⟩) ∧
    chkS 1217 [(2, ⟨.ADDI .a0 .sp (.int64 256)⟩), (2, ⟨.ADDI .a2 .x0 (.int64 8)⟩)] ∧
    chkB 1219 4 (.SW (fifoReg 3) ⟨.a0, .int64 0⟩) ∧
    chkS 1221 fifoLoopStepBody ∧
    chkS 1223 [(2, ⟨.BNE .a2 .x0 (.int64 (-8))⟩)] ∧
    chkS 1277 [(2, ⟨.ADDI .a0 .x0 (.int64 4)⟩)] ∧
    chkS 1278 [(2, ⟨.JAL .ra (.int64 (-348))⟩)] ∧
    chkS 1279 [(2, ⟨.ADD .a0 .x0 .sp⟩), (4, ⟨.ADDI .a2 .x0 (.int64 32)⟩)] ∧
    chkB 1282 4 (.LW (fifoReg 2) ⟨.a0, .int64 0⟩) ∧
    chkS 1284 fifoLoopStepBody ∧
    chkS 1286 [(2, ⟨.BNE .a2 .x0 (.int64 (-8))⟩)] ∧
    chkS 1287 [(2, ⟨.ADD .a0 .x0 .sp⟩)] ∧
    chkS 1288 [(2, ⟨.JAL .ra (.int64 (-596))⟩)] ∧
    chkS 1289 [(2, ⟨.ADDI .a0 .sp (.int64 256)⟩), (2, ⟨.ADDI .a1 .sp (.int64 36)⟩),
      (2, ⟨.ADDI .a2 .x0 (.int64 8)⟩)] ∧
    chkS 1292 c3CopyLoopBody ∧
    chkS 1297 [(2, ⟨.BNE .a2 .x0 (.int64 (-10))⟩)] ∧
    chkS 1298 [(2, ⟨.SW .x0 ⟨.sp, .int64 68⟩⟩), (2, ⟨.ADDI .a0 .x0 (.int64 1)⟩)] ∧
    chkS 1300 [(2, ⟨.JAL .ra (.int64 (-384))⟩)] ∧
    chkS 1301 [(2, ⟨.ADD .a0 .x0 .sp⟩)] ∧
    chkS 1302 [(2, ⟨.JAL .ra (.int64 (-656))⟩)] ∧
    chkS 1303 [(2, ⟨.ADDI .a0 .x0 (.int64 8)⟩)] ∧
    chkS 1304 [(2, ⟨.JAL .ra (.int64 (-400))⟩)] ∧
    chkS 1305 [(2, ⟨.ADDI .a0 .sp (.int64 36)⟩), (2, ⟨.ADDI .a2 .x0 (.int64 8)⟩)] ∧
    chkB 1307 4 (.SW (fifoReg 0) ⟨.a0, .int64 0⟩) ∧
    chkS 1309 fifoLoopStepBody ∧
    chkS 1311 [(2, ⟨.BNE .a2 .x0 (.int64 (-8))⟩)] ∧
    chkS 1312 [(2, ⟨.SW .x0 ⟨.sp, .int64 68⟩⟩)] ∧
    chkB 1313 2 (.LW (fifoReg 1) ⟨.sp, .int64 36⟩) ∧
    chkS 1314 [(2, ⟨.ADDI .a0 .x0 (.int64 0)⟩)] ∧
    chkS 1315 [(2, ⟨.JAL .ra (.int64 (-414))⟩)] ∧
    chkS 1316 [(2, ⟨.JAL .x0 (.int64 0)⟩)] := by
  repeat' (first | apply And.intro | decide +kernel)

/-! ## 4. Raw `fg_worker` Prologue, Wait-Event Call, & 8-Word SRAM Copy Loop -/

private theorem fgWorkerProl_raw_io {sp ra : BitVec 32} {mode : Bool}
    {a9 g9 b9 : List (BitVec 32)} {u0 v0 q0 r0 rem0 ra0 mode0 d0 ping0 dsRa : BitVec 32}
    {R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem) (hpc₀ : ks₀.pc = pc2 1108)
    (hspAl : isAligned .W32 sp = true)
    (hsp : ks₀.data.regs.get .sp = sp) (hra : ks₀.data.regs.get .ra = ra)
    (ha0 : ks₀.data.regs.get .a0 = if mode then 1#32 else 0#32)
    (hmem : ks₀.data.dmem =⋆ WordsAt sp a9 ⋆ WordsAt (sp + 36#32) g9 ⋆ WordsAt (sp + 72#32) b9 ⋆
      Eq ((UInt32.ofBitVec u0).At (sp + 108#32)) ⋆ Eq ((UInt32.ofBitVec v0).At (sp + 112#32)) ⋆
      Eq ((UInt32.ofBitVec q0).At (sp + 116#32)) ⋆ Eq ((UInt32.ofBitVec r0).At (sp + 120#32)) ⋆
      Eq ((UInt32.ofBitVec rem0).At (sp + 124#32)) ⋆ Eq ((UInt32.ofBitVec ra0).At (sp + 128#32)) ⋆
      Eq ((UInt32.ofBitVec mode0).At (sp + 132#32)) ⋆ Eq ((UInt32.ofBitVec d0).At (sp + 136#32)) ⋆
      Eq ((UInt32.ofBitVec ping0).At (sp + 140#32)) ⋆ Eq ((UInt32.ofBitVec dsRa).At (sp - 16#32)) ⋆
      R) :
    let st₁ : FgState :=
      { bufA := a9, bufG := g9, bufB := b9, u := u0, v := v0, q := q0, r := r0,
        rem := 20, ra := ra, mode := mode, delta := 0xffffffff#32, ping := false, dsRa := dsRa }
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = fgProlPcs.length →
        CoreIoExec 3 core₀ shared₀ clks core' shared' [] fgProlPcs) ∧
      BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core' shared' ks' ∧
      ks'.pc = pc2 1116 ∧ (ks'.data.dmem =⋆ FgFrame sp st₁ ⋆ R) ∧
      ks'.data.regs.get .sp = sp ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 3 ks₀.data.dmem shared₀ shared' := by
  intro st₁
  have cProl : chkS 1108 fgProlBody := by decide +kernel
  obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, hsp1⟩, hdom1, hoff1⟩ :=
    step_pureSL hrel₀ hlocal₀ hpc₀ cProl (P := fun ms =>
      ms.pc = pc2 1116 ∧ (ms.data.dmem =⋆ FgFrame sp st₁ ⋆ R) ∧ ms.data.regs.get .sp = sp) (by
      unfold fgProlBody
      refine sl_sw_at (old := ra0) (v := ra) (a := sp + 128#32) (by rw [hsp]; rfl) hra
        (by ec_m ks₀.data.dmem) (isAligned_w32_add hspAl 128 (by decide)) ?_; intro d1 hd1
      refine sl_sw_at (old := mode0) (v := if mode then 1#32 else 0#32) (a := sp + 132#32)
        (by rw [hsp]; rfl) ha0 (by ecancel) (isAligned_w32_add hspAl 132 (by decide)) ?_
      intro d2 hd2
      refine sl_sw_at (old := ping0) (v := 0#32) (a := sp + 140#32) (by rw [hsp]; rfl)
        (RegFile.get_x0 _) (by ecancel) (isAligned_w32_add hspAl 140 (by decide)) ?_; intro d3 hd3
      refine sl_addi (v := 0xffffffff#32) (by rget_simp; decide) ?_
      rintro _ rfl
      refine sl_sw_at (old := d0) (v := 0xffffffff#32) (a := sp + 136#32)
        (by rget_simp; rw [hsp]; rfl) (by rget_simp) (by ecancel)
        (isAligned_w32_add hspAl 136 (by decide)) ?_; intro d4 hd4
      refine sl_addi (v := 20#32) (by rget_simp; rfl) ?_
      rintro _ rfl
      refine sl_sw_at (old := rem0) (v := 20#32) (a := sp + 124#32)
        (by rget_simp; rw [hsp]; rfl) (by rget_simp) (by ecancel)
        (isAligned_w32_add hspAl 124 (by decide)) ?_; intro d5 hd5
      refine sl_addi (v := 0#32) (by rget_simp; rfl) ?_
      rintro _ rfl
      exact execStraightLineCT_nil ⟨⟨rfl,
        by unfold FgFrame; dsimp only [st₁, FgState.modeWord, FgState.pingWord]
           simp only [Bool.false_eq_true, ↓reduceIte]; exact (congrFun (by ac_rfl) _).mp hd5,
        by rget_simp; exact hsp⟩, by sl_pcs⟩)
  exact ⟨c1, sh1, ks1, hE1, hR1, hpc1, hdm1, hsp1, hdom1, hoff1⟩

private theorem c3_call_waitEv {h0 sz : Nat} {mask : BitVec 32} {immM immJ : Int64}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem) (hpc₀ : ks₀.pc = pc2 h0)
    (hsp : ks₀.data.regs.get .sp = c3Sp)
    (hsz : sz = 2 ∨ sz = 4) (hmask : immM.toBitVec.setWidth 32 = mask)
    (cM : chkS h0 [(sz, ⟨.ADDI .a0 .x0 (.int64 immM)⟩)])
    (cJ : chkS (h0 + sz / 2) [(2, ⟨.JAL .ra (.int64 immJ)⟩)])
    (htgt : (0#32 + bv32 (2 * (h0 + sz / 2))) + immJ.toBitVec.setWidth 32 =
      0#32 + bv32 (2 * 1104))
    (hraEv : (bv32 (2 * (h0 + sz / 2)) + 2#32).getLsbD 0 = false)
    (hret : Int64.ofBitVec ((bv32 (2 * (h0 + sz / 2)) + 2#32).zeroExtend 64) =
      pc2 (h0 + sz / 2 + 1))
    (hready : (mask &&& shared₀.aggregatedEvents) ≠ 0#32) :
    let pcs := [bv32 (2 * h0), bv32 (2 * (h0 + sz / 2))] ++ c3WaitEvPcs
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = pcs.length →
        CoreIoExec 3 core₀ shared₀ clks core' shared'
          [.evWait mask shared₀.aggregatedEvents, .evClr (mask.extractLsb' 0 24)] pcs) ∧
      BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core' shared' ks' ∧
      ks'.pc = pc2 (h0 + sz / 2 + 1) ∧ ks'.data.dmem = ks₀.data.dmem ∧
      ks'.data.regs.get .sp = c3Sp ∧ shared'.fifos = shared₀.fifos ∧
      shared'.eventBits = shared₀.eventBits &&& ~~~(mask.extractLsb' 0 24) ∧
      shared'.filter = shared₀.filter ∧ bioOffDmemPreserved 3 ks₀.data.dmem shared₀ shared' := by
  intro pcs
  have hpcS : 2 * h0 + sz = 2 * (h0 + sz / 2) := by omega
  obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, ha0_1, hsp1⟩, _, hoff1⟩ :=
    step_pureSL hrel₀ hlocal₀ hpc₀ cM (P := fun ms =>
      ms.pc = pc2 (h0 + sz / 2) ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs.get .a0 = mask ∧ ms.data.regs.get .sp = c3Sp) (by
      refine sl_addi (v := mask) (by rget_simp; exact hmask) ?_
      rintro _ rfl
      exact execStraightLineCT_nil ⟨⟨by rw [hpcS], rfl, by rget_simp,
        by rget_simp; exact hsp⟩, by sl_pcs⟩)
  have ⟨hsh1f, hsh1e, hsh1fl⟩ := coreIoExec_comm_nil hE1
  have hloc1 : BioLocalSramDom ks1.data.dmem := hdm1 ▸ hlocal₀
  obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hr2, hdm2, _, hoff2⟩ :=
    step_pureJal hR1 hloc1 hpc1 cJ (tgtOff := 2 * 1104) htgt (by decide)
  have ⟨hsh2f, hsh2e, hsh2fl⟩ := coreIoExec_comm_nil hE2
  have hAgg2 : sh2.aggregatedEvents = shared₀.aggregatedEvents := by
    have h1 := (hE1 [0#30] (by simp [blockPcs])).comm_eq
    have h2 := (hE2 [0#30] rfl).comm_eq
    simp only [applyBioIoOps, List.foldl_nil] at h1 h2
    unfold BioSharedState.aggregatedEvents
    rw [h2.1, h2.2.1, h2.2.2.1, h1.1, h1.2.1, h1.2.2.1]
  obtain ⟨c3, sh3, ks3, hE3, hR3, hpc3, hdm3, hsp3, _, hf3, hev3, hfl3, hoff3⟩ :=
    c3WaitEv_io (mask := mask) (sp := c3Sp) (ra := bv32 (2 * (h0 + sz / 2)) + 2#32)
      hR2 (hdm2 ▸ hloc1) hpc2 hraEv (by rw [hr2]; rget_simp; exact ha0_1)
      (by rw [hr2]; rget_simp; exact hsp1) (by rw [hr2]; rget_simp)
      (Or.inr (by rw [hAgg2]; exact hready))
  have hEall := coreIoExec_chain_nilL (coreIoExec_chain_nilR hE1 hE2) hE3
  have hPcs : (blockPcs 0#32 (2 * h0) [(sz, ⟨.ADDI .a0 .x0 (.int64 immM)⟩)] ++
      [bv32 (2 * (h0 + sz / 2))]) ++ c3WaitEvPcs = pcs := by
    simp only [pcs, blockPcs, BitVec.zero_add, List.cons_append, List.nil_append]
  exact ⟨c3, sh3, ks3, fun clks hlen => by
      have h := coreIoExec_castPcs (hEall clks (by rw [hPcs]; exact hlen)) hPcs
      rwa [hAgg2] at h,
    hR3, hpc3.trans hret, hdm3.trans (hdm2.trans hdm1), hsp3,
    by rw [hf3, hsh2f, hsh1f], by rw [hev3, hsh2e, hsh1e], by rw [hfl3, hsh2fl, hsh1fl],
    bioOff_eq (hdm2.trans hdm1) (by rw [hsh2fl, hsh1fl]) (bioOff_eq hdm1 hsh1fl hoff1 hoff2) hoff3⟩

private theorem c3_copyLoop_io {src dst sp : BitVec 32} {ws olds : List (BitVec 32)}
    {R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem) (hpc₀ : ks₀.pc = pc2 1292)
    (hsAl : isAligned .W32 src = true) (hdAl : isAligned .W32 dst = true)
    (hne : ws ≠ []) (hEq : olds.length = ws.length) (hLt : ws.length ≤ 8)
    (ha0 : ks₀.data.regs.get .a0 = src) (ha1 : ks₀.data.regs.get .a1 = dst)
    (ha2 : ks₀.data.regs.get .a2 = bv32 ws.length) (hsp : ks₀.data.regs.get .sp = sp)
    (hmem : ks₀.data.dmem =⋆ WordsAt src ws ⋆ WordsAt dst olds ⋆ R) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30),
        clks.length = ((List.replicate ws.length c3CopyIterPcs).flatten).length →
        CoreIoExec 3 core₀ shared₀ clks core' shared' []
          (List.replicate ws.length c3CopyIterPcs).flatten) ∧
      BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core' shared' ks' ∧
      ks'.pc = pc2 1298 ∧ (ks'.data.dmem =⋆ WordsAt src ws ⋆ WordsAt dst ws ⋆ R) ∧
      ks'.data.regs.get .sp = sp ∧ (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 3 ks₀.data.dmem shared₀ shared' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, cBody, cBne, _⟩ :=
    c3_main_chks
  induction ws generalizing src dst olds R core₀ shared₀ ks₀ with
  | nil => exact absurd rfl hne
  | cons w rest ih =>
    match olds, hEq with
    | o :: os, hEq' =>
      have hDec : bv32 (rest.length + 1) + (-1 : Int64).toBitVec.setWidth 32 = bv32 rest.length :=
        by
        rw [show (-1 : Int64).toBitVec.setWidth 32 = -1#32 from rfl, BitVec.ofNat_add,
          BitVec.add_assoc, show (1#32 : BitVec 32) + -1#32 = 0#32 from rfl, BitVec.add_zero]
      obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, ha0_1, ha1_1, ha2_1, hsp1⟩, hdom1, hoff1⟩ :=
        step_pureSL hrel₀ hlocal₀ hpc₀ cBody (P := fun ms =>
          ms.pc = pc2 1297 ∧
          (ms.data.dmem =⋆ Eq ((UInt32.ofBitVec w).At src) ⋆ WordsAt (src + 4#32) rest ⋆
            Eq ((UInt32.ofBitVec w).At dst) ⋆ WordsAt (dst + 4#32) os ⋆ R) ∧
          ms.data.regs.get .a0 = src + 4#32 ∧ ms.data.regs.get .a1 = dst + 4#32 ∧
          ms.data.regs.get .a2 = bv32 rest.length ∧ ms.data.regs.get .sp = sp) (by
          unfold c3CopyLoopBody; dsimp only [WordsAt] at hmem
          refine sl_lw_at (v := w) (a := src) (by rw [ha0]; exact BitVec.add_zero src)
            (by ec_m ks₀.data.dmem) hsAl ?_
          rintro _ rfl
          refine sl_sw_at (old := o) (v := w) (a := dst)
            (by rget_simp; rw [ha1]; exact BitVec.add_zero dst) (by rget_simp)
            (by ec_m ks₀.data.dmem) hdAl ?_; intro d1 hd1
          refine sl_addi (v := src + 4#32) (by rget_simp; rw [ha0]; rfl) ?_
          rintro _ rfl
          refine sl_addi (v := dst + 4#32) (by rget_simp; rw [ha1]; rfl) ?_
          rintro _ rfl
          refine sl_addi (v := bv32 rest.length) (by rget_simp; rw [ha2]; exact hDec) ?_
          rintro _ rfl
          exact execStraightLineCT_nil ⟨⟨rfl, (congrFun (by ac_rfl) _).mp hd1,
            by rget_simp, by rget_simp, by rget_simp, by rget_simp; exact hsp⟩, by sl_pcs⟩)
      have ⟨_, _, hsh1fl⟩ := coreIoExec_comm_nil hE1
      have hloc1 := bioLocalSramDom_of_iff hlocal₀ hdom1
      obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hd2, _, hoff2⟩ :=
        step_pureBne hR1 hloc1 hpc1 cBne (tgtOff := 2 * 1292) (by decide) (by decide)
      have ⟨_, _, hsh2fl⟩ := coreIoExec_comm_nil hE2
      have hE12 := coreIoExec_chain_nilR hE1 hE2
      cases rest with
      | nil =>
        cases os with
        | cons _ _ => simp at hEq'
        | nil =>
          simp only [List.length_nil] at ha2_1
          have hpc2' : ks2.pc = pc2 1298 := by
            rw [hpc2, ha2_1, RegFile.get_x0]
            rfl
          have hP : blockPcs 0#32 (2 * 1292) c3CopyLoopBody ++ [bv32 (2 * 1297)] =
              (List.replicate 1 c3CopyIterPcs).flatten := by simp [c3CopyIterPcs]
          exact ⟨c2, sh2, ks2, fun clks hlen =>
              coreIoExec_castPcs (hE12 clks (by rw [hP]; exact hlen)) hP,
            hR2, hpc2', by rw [congrArg MachineData.dmem hd2]
                           change ks1.data.dmem =⋆ (Eq ((UInt32.ofBitVec w).At src) ⋆
                             WordsAt (src + 4#32) []) ⋆ (Eq ((UInt32.ofBitVec w).At dst) ⋆
                             WordsAt (dst + 4#32) []) ⋆ R
                           ecancel,
            by rw [congrArg MachineData.regs hd2]; exact hsp1,
            fun a => by rw [congrArg MachineData.dmem hd2, hdom1 a],
            bioOffDmemPreserved_trans'' hdom1 hsh1fl hoff1 hoff2⟩
      | cons w' rest' =>
        simp only [List.length_cons] at ha2_1
        have hne0 : bv32 (rest'.length + 1) ≠ 0#32 := by
          intro h
          have h1 := congrArg BitVec.toNat h
          have hLt' : rest'.length + 1 < 2 ^ 32 := by
            simp at hLt
            omega
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt'] at h1
          omega
        have hpc2' : ks2.pc = pc2 1292 := by
          rw [hpc2, ha2_1, RegFile.get_x0,
            show (bv32 (rest'.length + 1) != 0#32) = true from bne_iff_ne.mpr hne0,
            ite_eq_left rfl]
        have hdm2 : ks2.data.dmem = ks1.data.dmem := congrArg MachineData.dmem hd2
        obtain ⟨cF, shF, ksF, hEF, hRF, hpcF, hdmF, hspF, hdomF, hoffF⟩ :=
          ih (R := Eq ((UInt32.ofBitVec w).At src) ⋆ Eq ((UInt32.ofBitVec w).At dst) ⋆ R)
            hR2 (hdm2 ▸ hloc1) hpc2'
            (isAligned_w32_add hsAl 4 (by decide)) (isAligned_w32_add hdAl 4 (by decide))
            (List.cons_ne_nil _ _) (by simp at hEq'; exact hEq') (by simp at hLt ⊢; omega)
            (by rw [congrArg MachineData.regs hd2]; exact ha0_1)
            (by rw [congrArg MachineData.regs hd2]; exact ha1_1)
            (by rw [congrArg MachineData.regs hd2]; exact ha2_1)
            (by rw [congrArg MachineData.regs hd2]; exact hsp1)
            (by rw [hdm2]; ecancel)
        have hEall := coreIoExec_chain_nilR hE12 hEF
        have hP : (blockPcs 0#32 (2 * 1292) c3CopyLoopBody ++ [bv32 (2 * 1297)]) ++
            (List.replicate (w' :: rest').length c3CopyIterPcs).flatten =
            (List.replicate (w :: w' :: rest').length c3CopyIterPcs).flatten := by
          simp only [List.length_cons, List.replicate_succ, List.flatten_cons, c3CopyIterPcs]
        exact ⟨cF, shF, ksF, fun clks hlen =>
            coreIoExec_castPcs (hEall clks (by rw [hP]; exact hlen)) hP,
          hRF, hpcF, by change ksF.data.dmem =⋆
                          (Eq ((UInt32.ofBitVec w).At src) ⋆ WordsAt (src + 4#32) (w' :: rest')) ⋆
                          (Eq ((UInt32.ofBitVec w).At dst) ⋆ WordsAt (dst + 4#32) (w' :: rest')) ⋆ R
                        ecancel, hspF,
          fun a => by rw [hdomF a, hdm2, hdom1 a],
          bioOffDmemPreserved_trans'' (fun a => by rw [hdm2, hdom1 a]) (by rw [hsh2fl, hsh1fl])
            (bioOffDmemPreserved_trans'' hdom1 hsh1fl hoff1 hoff2) hoffF⟩

/-! ## 5. Core 3 Resumable Wave PC Traces -/

noncomputable def c3Wave0Pcs : List (BitVec 32) :=
  [bv32 0, bv32 4] ++ blockPcs 0#32 (2 * 1200) c3BootSetupBody ++ fifoLoopPcs 1205 8

noncomputable def c3Wave1Pcs : List (BitVec 32) :=
  [bv32 (2 * 1210), bv32 (2 * 1212)] ++ c3WaitEvPcs

noncomputable def c3Wave2Pcs : List (BitVec 32) :=
  [bv32 (2 * 1213), bv32 (2 * 1215), bv32 (2 * 1217), bv32 (2 * 1218)]

noncomputable def c3Wave5Pcs : List (BitVec 32) :=
  [bv32 (2 * 1277), bv32 (2 * 1278)] ++ c3WaitEvPcs ++ [bv32 (2 * 1279), bv32 (2 * 1280)]

noncomputable def c3Wave7Pcs : List (BitVec 32) :=
  [bv32 (2 * 1287), bv32 (2 * 1288)] ++ initN9Pcs ++
  [bv32 (2 * 1289), bv32 (2 * 1290), bv32 (2 * 1291)] ++ c3Copy8Pcs ++
  [bv32 (2 * 1298), bv32 (2 * 1299), bv32 (2 * 1300)] ++ fgProlPcs

noncomputable def c3Wave9Pcs : List (BitVec 32) :=
  [bv32 (2 * 1301), bv32 (2 * 1302)] ++ initP9Pcs ++
  [bv32 (2 * 1303), bv32 (2 * 1304)] ++ c3WaitEvPcs ++ [bv32 (2 * 1305), bv32 (2 * 1306)]

noncomputable def c3Wave11Pcs : List (BitVec 32) :=
  [bv32 (2 * 1312), bv32 (2 * 1313), bv32 (2 * 1314), bv32 (2 * 1315)] ++ fgProlPcs

/-! ## 6. Core 3 Resumable Wave Theorems (`Wave 0 .. Wave 13`) -/

/-- **Core 3 Wave 0 (`0x0000 .. 0x0974`, pure `BioIsa` boot!):**
from reset `pc = 0#32` and `ImemMatchesImage`, sets `sp := 0x0ed0`, pushes 8w `constNWords`
to `x19` (`FIFO3`), and establishes `Core3Rodata` + full 84-word stack frame. -/
theorem c3Wave0_bootPushN_io {core₀ : BioCoreState} {shared₀ : BioSharedState}
    (hnt : core₀.trapped = false) (hnp : core₀.pendingWb = none) (hpc : core₀.pc = 0#32)
    (him : ImemMatchesImage (shared₀.imems.get 3) p256_4core_c3)
    (hf3 : (shared₀.fifos.get 3).entries = []) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32)
      (pad3 : List (BitVec 32)) (m0 m1 m2 r0 r1 w0 w1 j top : BitVec 32)
      (s : Fin 8 → List (BitVec 32)) (kBuf : List (BitVec 32)),
      (∀ clks : List (BitVec 30), clks.length = c3Wave0Pcs.length →
        CoreIoExec 3 core₀ shared₀ clks core' shared' (constNWords.map (.fifoPush 3)) c3Wave0Pcs) ∧
      BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core' shared' ks' ∧
      BioLocalSramDom ks'.data.dmem ∧
      ks'.pc = pc2 1210 ∧ ks'.data.regs.get .sp = c3Sp ∧
      pad3.length = 3 ∧ (∀ i : Fin 8, (s i).length = 8) ∧ kBuf.length = 8 ∧
      (ks'.data.dmem =⋆ Core3Rodata ⋆ WordsAt 0x0eb0#32 pad3 ⋆
        Eq ((UInt32.ofBitVec m0).At (c3Sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m1).At (c3Sp - 16#32)) ⋆
        Eq ((UInt32.ofBitVec m2).At (c3Sp - 12#32)) ⋆ Eq ((UInt32.ofBitVec r0).At (c3Sp - 8#32)) ⋆
        Eq ((UInt32.ofBitVec r1).At (c3Sp - 4#32)) ⋆ Slots8 c3Sp s ⋆
        WordsAt (c3Sp + 256#32) kBuf ⋆
        Eq ((UInt32.ofBitVec w0).At (c3Sp + 288#32)) ⋆
        Eq ((UInt32.ofBitVec w1).At (c3Sp + 292#32)) ⋆
        Eq ((UInt32.ofBitVec j).At (c3Sp + 296#32)) ⋆
        Eq ((UInt32.ofBitVec top).At (c3Sp + 300#32))) ∧
      (shared'.fifos.get 3).entries = constNWords ∧
      (∀ f : FifoId, f ≠ 3 → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧ shared'.filter = shared₀.filter ∧
      ImemMatchesImage (shared'.imems.get 3) p256_4core_c3 := by
  obtain ⟨cLui, cJal, cSetup, cLw, cStep, cBne, _⟩ := c3_main_chks
  obtain ⟨ks₀, hrel₀, hloc₀, hpc₀, hstkL, hmem₀⟩ :=
    c23_boot_init (cid := 3) (Or.inr rfl) hnt hnp hpc him
  simp only [show ((3 : CoreId) = 2) = False by decide, ↓reduceIte] at hmem₀
  obtain ⟨pad3, m0, m1, m2, r0, r1, w0, w1, j, top, s, kBuf, hp3L, hsL, hkL, hstkEq⟩ :=
    c3_stack84_to_slots8 _ hstkL
  rw [hstkEq] at hmem₀
  obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, hsp1⟩, _, _⟩ :=
    step_pureSL hrel₀ hloc₀ hpc₀ cLui (P := fun ms =>
      ms.pc = pcAt 0#32 4 ∧ ms.data.dmem = ks₀.data.dmem ∧ ms.data.regs.get .sp = 0x1000#32) (by
      refine sl_lui (v := 0x1000#32) rfl ?_
      rintro _ rfl
      exact execStraightLineCT_nil ⟨⟨rfl, rfl, by rget_simp⟩, by sl_pcs⟩)
  have ⟨hsh1f, hsh1e, hsh1fl⟩ := coreIoExec_comm_nil hE1
  obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hr2, hdm2, _, _⟩ :=
    step_pureJal hR1 (hdm1 ▸ hloc₀) hpc1 cJal (tgtOff := 2 * 1200) (by decide) (by decide)
  have ⟨hsh2f, hsh2e, hsh2fl⟩ := coreIoExec_comm_nil hE2
  rw [RegFile.set_x0] at hr2
  obtain ⟨c3, sh3, ks3, hE3, hR3, ⟨hpc3, hdm3, hsp3, ha0_3, ha2_3⟩, _, _⟩ :=
    step_pureSL hR2 (hdm2 ▸ hdm1 ▸ hloc₀) hpc2 cSetup (P := fun ms =>
      ms.pc = pc2 1205 ∧ ms.data.dmem = ks₀.data.dmem ∧ ms.data.regs.get .sp = c3Sp ∧
      ms.data.regs.get .a0 = 0x0a90#32 ∧ ms.data.regs.get .a2 = 8#32) (by
      unfold c3BootSetupBody
      refine sl_addi (v := c3Sp) (by rw [hr2, hsp1]; decide) ?_
      rintro _ rfl
      refine sl_lui (v := 0x1000#32) rfl ?_
      rintro _ rfl
      refine sl_addi (v := 0x0a90#32) (by rget_simp; decide) ?_
      rintro _ rfl
      refine sl_addi (v := 8#32) (by rget_simp; rfl) ?_
      rintro _ rfl
      exact execStraightLineCT_nil ⟨⟨rfl, hdm2.trans hdm1, by rget_simp, by rget_simp,
        by rget_simp⟩, by sl_pcs⟩)
  have ⟨hsh3f, hsh3e, hsh3fl⟩ := coreIoExec_comm_nil hE3
  have hRoFocus : Core3Rodata = WordsAt 0x0a90#32 constNWords ⋆
      (HalfwordsAt 0x0a4c#32 (encodeBc bcDblProg) ⋆ HalfwordsAt 0x0a72#32 (encodeBc bcMmaddProg) ⋆
       HalfwordsAt 0x0a8e#32 c3RodataPadHalfwords ⋆ CombTableAt 0x0ab0#32 (c23TblLo 3) ⋆
       CombTableAt 0x0cb0#32 (c23TblHi 3)) := by
    unfold Core3Rodata
    generalize HalfwordsAt 0x0a8e#32 c3RodataPadHalfwords = P
    ac_rfl
  have hmem3 : ∃ Rro, ks3.data.dmem =⋆ WordsAt 0x0a90#32 constNWords ⋆ Rro := by
    rw [hdm3]
    rw [hRoFocus] at hmem₀
    simp only [Std.ExtHashMap.sep_assoc] at hmem₀
    exact ⟨_, hmem₀⟩
  obtain ⟨Rro, hmem3⟩ := hmem3
  obtain ⟨c4, sh4, ks4, hE4, hR4, hpc4, hdm4, _, _, hsp4, _, hf4, hf4o, hev4, hfl4, _⟩ :=
    bioFifoPushChunk_io (cid := 3) (fid := 3) (h0 := 1205) (rem := 8) (ptr := 0x0a90#32)
      (sp := c3Sp) (ra := ks3.data.regs.get .ra) (ws := constNWords) (es := [])
      hR3 (hdm3 ▸ hloc₀) hpc3 (by decide) cLw cStep cBne (by decide) (by decide) (by decide)
      (by decide) (by decide) ha0_3 ha2_3 hsp3 rfl hmem3 (by rw [hsh3f, hsh2f, hsh1f]; exact hf3)
  have hEall :=
    coreIoExec_chain_nilL (coreIoExec_chain_nilR (coreIoExec_chain_nilR hE1 hE2) hE3) hE4
  have hPcs : ((blockPcs 0#32 0 [(4, ⟨.LUI .sp (.int64 1)⟩)] ++ [bv32 4]) ++
      blockPcs 0#32 (2 * 1200) c3BootSetupBody) ++
      fifoLoopPcs 1205 constNWords.length = c3Wave0Pcs := by
    have h0b : blockPcs 0#32 0 [(4, ⟨.LUI .sp (.int64 1)⟩)] = [bv32 0] := by
      simp only [blockPcs, BitVec.zero_add]
    rw [h0b, show constNWords.length = 8 from rfl]
    rfl
  have hIm4 : ImemMatchesImage (sh4.imems.get 3) p256_4core_c3 :=
    imemMatchesImage_of_rel_rodata (cid := 3) (Or.inr rfl) hR4 (by
      simp only [show ((3 : CoreId) = 2) = False by decide, ↓reduceIte]; rw [hdm4, hdm3]; ecancel)
  exact ⟨c4, sh4, ks4, pad3, m0, m1, m2, r0, r1, w0, w1, j, top, s, kBuf,
    fun clks hlen => coreIoExec_castPcs (hEall clks (by rw [hPcs]; exact hlen)) hPcs,
    hR4, hdm4 ▸ hdm3 ▸ hloc₀,
    by rw [hpc4, show ((8 == constNWords.length) : Bool) = true from rfl, ite_eq_left rfl],
    hsp4, hp3L, hsL, hkL, by rw [hdm4, hdm3]; ecancel,
    by simpa using hf4, fun f hf => by rw [hf4o f hf, hsh3f, hsh2f, hsh1f],
    by rw [hev4, hsh3e, hsh2e, hsh1e], by rw [hfl4, hsh3fl, hsh2fl, hsh1fl], hIm4⟩

/-- **Core 3 Wave 1 (`0x0974 .. 0x097a`):** waits & clears `ev5` (`mask = 32#32`). -/
theorem c3Wave1_waitEv5_io {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem) (hpc₀ : ks₀.pc = pc2 1210)
    (hsp : ks₀.data.regs.get .sp = c3Sp)
    (hready : (32#32 &&& shared₀.aggregatedEvents) ≠ 0#32) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = c3Wave1Pcs.length →
        CoreIoExec 3 core₀ shared₀ clks core' shared'
          [.evWait 32#32 shared₀.aggregatedEvents, .evClr ((32#32).extractLsb' 0 24)] c3Wave1Pcs) ∧
      BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core' shared' ks' ∧
      ks'.pc = pc2 1213 ∧ ks'.data.dmem = ks₀.data.dmem ∧ ks'.data.regs.get .sp = c3Sp ∧
      shared'.fifos = shared₀.fifos ∧
      shared'.eventBits = shared₀.eventBits &&& ~~~((32#32).extractLsb' 0 24) ∧
      shared'.filter = shared₀.filter ∧ bioOffDmemPreserved 3 ks₀.data.dmem shared₀ shared' := by
  obtain ⟨_, _, _, _, _, _, cMask, cJal, _⟩ := c3_main_chks
  exact c3_call_waitEv hrel₀ hlocal₀ hpc₀ hsp (Or.inr rfl) rfl cMask cJal
    (by decide) (by decide) (by decide) hready

/-- **Core 3 Wave 2 (`0x097a .. 0x0986`):** pops `[w0, w1]` from `x19` (`FIFO3`) into
`288(sp)`/`292(sp)` and sets `a0 := sp + 256, a2 := 8` for `rawK` pop loop. -/
theorem c3Wave2_popW01_io {w0Old w1Old w0 w1 : BitVec 32} {rest3 : List (BitVec 32)}
    {R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem) (hpc₀ : ks₀.pc = pc2 1213)
    (hsp : ks₀.data.regs.get .sp = c3Sp)
    (hmem : ks₀.data.dmem =⋆ Eq ((UInt32.ofBitVec w0Old).At (c3Sp + 288#32)) ⋆
      Eq ((UInt32.ofBitVec w1Old).At (c3Sp + 292#32)) ⋆ R)
    (hf3 : (shared₀.fifos.get 3).entries = w0 :: w1 :: rest3) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = c3Wave2Pcs.length →
        CoreIoExec 3 core₀ shared₀ clks core' shared' [.fifoPop 3 w0, .fifoPop 3 w1] c3Wave2Pcs) ∧
      BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core' shared' ks' ∧
      ks'.pc = pc2 1219 ∧
      (ks'.data.dmem =⋆ Eq ((UInt32.ofBitVec w0).At (c3Sp + 288#32)) ⋆
        Eq ((UInt32.ofBitVec w1).At (c3Sp + 292#32)) ⋆ R) ∧
      ks'.data.regs.get .sp = c3Sp ∧ ks'.data.regs.get .a0 = c3Sp + 256#32 ∧
      ks'.data.regs.get .a2 = 8#32 ∧ (shared'.fifos.get 3).entries = rest3 ∧
      (∀ f : FifoId, f ≠ 3 → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧ shared'.filter = shared₀.filter ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 3 ks₀.data.dmem shared₀ shared' := by
  obtain ⟨_, _, _, _, _, _, _, _, cSw0, cSw1, cSetup, _⟩ := c3_main_chks
  obtain ⟨c1, sh1, ks1, hE1, hR1, hpc1, hr1, hdm1, hf1, _, hf1o, hev1, hfl1, hdom1, hoff1⟩ :=
    step_swPopFifo_ex (old := w0Old) hrel₀ hlocal₀ hpc₀ (Or.inr rfl) cSw0 (by decide)
      (R := Eq ((UInt32.ofBitVec w1Old).At (c3Sp + 292#32)) ⋆ R)
      (by rw [hsp, show (288 : Int64).toBitVec.setWidth 32 = 288#32 from rfl]
          exact (congrFun (by ac_rfl) _).mp hmem)
      (by rw [hsp]; exact isAligned_w32_add c3Sp_aligned 288 (by decide)) hf3
  rw [show ks₀.data.regs.get .sp + (288 : Int64).toBitVec.setWidth 32 =
    c3Sp + 288#32 by rw [hsp]; rfl] at hdm1
  have hloc1 := bioLocalSramDom_of_iff hlocal₀ hdom1
  have hsp1 : ks1.data.regs.get .sp = c3Sp := by
    rw [hr1]
    exact hsp
  obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hr2, hdm2, hf2, _, hf2o, hev2, hfl2, hdom2, hoff2⟩ :=
    step_swPopFifo_ex (old := w1Old) hR1 hloc1 (hpc1.trans (congrArg (pcAt 0#32) rfl))
      (Or.inr rfl) cSw1 (by decide)
      (R := Eq ((UInt32.ofBitVec w0).At (c3Sp + 288#32)) ⋆ R)
      (by rw [hsp1, show (292 : Int64).toBitVec.setWidth 32 = 292#32 from rfl]
          exact (congrFun (by ac_rfl) _).mp hdm1)
      (by rw [hsp1]; exact isAligned_w32_add c3Sp_aligned 292 (by decide)) hf1
  rw [show ks1.data.regs.get .sp + (292 : Int64).toBitVec.setWidth 32 =
    c3Sp + 292#32 by rw [hsp1]; rfl] at hdm2
  have hsp2 : ks2.data.regs.get .sp = c3Sp := by
    rw [hr2]
    exact hsp1
  obtain ⟨c3, sh3, ks3, hE3, hR3, ⟨hpc3, hdm3, ha0_3, ha2_3, hsp3⟩, _, hoff3⟩ :=
    step_pureSL hR2 (bioLocalSramDom_of_iff hloc1 hdom2)
      (hpc2.trans (congrArg (pcAt 0#32) rfl)) cSetup (P := fun ms =>
      ms.pc = pc2 1219 ∧ ms.data.dmem = ks2.data.dmem ∧ ms.data.regs.get .a0 = c3Sp + 256#32 ∧
      ms.data.regs.get .a2 = 8#32 ∧ ms.data.regs.get .sp = c3Sp) (by
      refine sl_addi (v := c3Sp + 256#32) (by rw [hsp2]; rfl) ?_
      rintro _ rfl
      refine sl_addi (v := 8#32) (by rget_simp; rfl) ?_
      rintro _ rfl
      exact execStraightLineCT_nil ⟨⟨rfl, rfl, by rget_simp, by rget_simp,
        by rget_simp; exact hsp2⟩, by sl_pcs⟩)
  have ⟨hsh3f, hsh3e, hsh3fl⟩ := coreIoExec_comm_nil hE3
  have hEall := coreIoExec_chain_nilR (coreIoExec_chain hE1 hE2) hE3
  have hPcs : ([bv32 (2 * 1213)] ++ [bv32 (2 * 1215)]) ++
      blockPcs 0#32 (2 * 1217) [(2, ⟨.ADDI .a0 .sp (.int64 256)⟩),
        (2, ⟨.ADDI .a2 .x0 (.int64 8)⟩)] = c3Wave2Pcs := by
    simp only [c3Wave2Pcs, blockPcs, BitVec.zero_add, List.cons_append, List.nil_append]
  exact ⟨c3, sh3, ks3, fun clks hlen => by
      simpa only [List.cons_append, List.nil_append] using
        coreIoExec_castPcs (hEall clks (by rw [hPcs]; exact hlen)) hPcs,
    hR3, hpc3, by rw [hdm3]; ecancel, hsp3, ha0_3, ha2_3,
    by rw [hsh3f]; exact hf2, fun f hf => by rw [hsh3f, hf2o f hf, hf1o f hf],
    by rw [hsh3e, hev2, hev1], by rw [hsh3fl, hfl2, hfl1],
    fun a => by rw [hdm3, hdom2 a, hdom1 a],
    bioOffDmemPreserved_trans'' (fun a => (hdom2 a).trans (hdom1 a)) (by rw [hfl2, hfl1])
      (bioOffDmemPreserved_trans'' hdom1 hfl1 hoff1 hoff2) hoff3⟩

/-- **Core 3 Wave 3 (`0x0986`, resumable `1 ≤ k ≤ rem ≤ 8`):** pops `k` words of `rawK` from `x19`.
-/
theorem c3Wave3_popRawKChunk_io {rem : Nat} {ptr : BitVec 32} {olds vs rest3 : List (BitVec 32)}
    {R : Mem 32 → Prop} {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem) (hpc₀ : ks₀.pc = pc2 1219)
    (hAl : isAligned .W32 ptr = true)
    (hne : vs ≠ []) (hEq : olds.length = vs.length) (hrem : vs.length ≤ rem) (hremLt : rem ≤ 8)
    (ha0 : ks₀.data.regs.get .a0 = ptr) (ha2 : ks₀.data.regs.get .a2 = bv32 rem)
    (hsp : ks₀.data.regs.get .sp = c3Sp) (hmem : ks₀.data.dmem =⋆ WordsAt ptr olds ⋆ R)
    (hf3 : (shared₀.fifos.get 3).entries = vs ++ rest3) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = (fifoLoopPcs 1219 vs.length).length →
        CoreIoExec 3 core₀ shared₀ clks core' shared' (vs.map (.fifoPop 3))
          (fifoLoopPcs 1219 vs.length)) ∧
      BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core' shared' ks' ∧
      ks'.pc = pcAt 0#32 (if rem == vs.length then 2 * 1224 else 2 * 1219) ∧
      (ks'.data.dmem =⋆ WordsAt ptr vs ⋆ R) ∧
      ks'.data.regs.get .a0 = ptr + bv32 (4 * vs.length) ∧
      ks'.data.regs.get .a2 = bv32 (rem - vs.length) ∧ ks'.data.regs.get .sp = c3Sp ∧
      (shared'.fifos.get 3).entries = rest3 ∧
      (∀ f : FifoId, f ≠ 3 → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧ shared'.filter = shared₀.filter ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 3 ks₀.data.dmem shared₀ shared' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, cSw, cStep, cBne, _⟩ := c3_main_chks
  obtain ⟨c', sh', ks', hE, hR, hpc', hdm', ha0', ha2', hsp', _, hf', hfo', hev', hfl', hdom',
    hoff'⟩ := bioFifoPopChunk_io (cid := 3) (fid := 3) (h0 := 1219) (rem := rem) (ptr := ptr)
      (sp := c3Sp) (ra := ks₀.data.regs.get .ra) hrel₀ hlocal₀ hpc₀ (by decide) cSw cStep cBne
      hAl hne hEq hrem (by omega) ha0 ha2 hsp rfl hmem hf3
  exact ⟨c', sh', ks', hE, hR, hpc', hdm', ha0', ha2', hsp', hf', hfo', hev', hfl', hdom', hoff'⟩

/-- **Core 3 Wave 5 (`0x09fa .. 0x0a04`):** waits & clears `ev2` (`mask = 4#32`) and sets
`a0 := sp, a2 := 32` for the 32-word `Q3 → x18` push loop. -/
theorem c3Wave5_waitEv2SetupQ3_io {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem) (hpc₀ : ks₀.pc = pc2 1277)
    (hsp : ks₀.data.regs.get .sp = c3Sp)
    (hready : (4#32 &&& shared₀.aggregatedEvents) ≠ 0#32) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = c3Wave5Pcs.length →
        CoreIoExec 3 core₀ shared₀ clks core' shared'
          [.evWait 4#32 shared₀.aggregatedEvents, .evClr ((4#32).extractLsb' 0 24)] c3Wave5Pcs) ∧
      BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core' shared' ks' ∧
      ks'.pc = pc2 1282 ∧ ks'.data.dmem = ks₀.data.dmem ∧
      ks'.data.regs.get .sp = c3Sp ∧ ks'.data.regs.get .a0 = c3Sp ∧
      ks'.data.regs.get .a2 = 32#32 ∧ shared'.fifos = shared₀.fifos ∧
      shared'.eventBits = shared₀.eventBits &&& ~~~((4#32).extractLsb' 0 24) ∧
      shared'.filter = shared₀.filter ∧ bioOffDmemPreserved 3 ks₀.data.dmem shared₀ shared' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, cMask, cJal, cSetup, _⟩ := c3_main_chks
  obtain ⟨c3, sh3, ks3, hE3, hR3, hpc3, hdm3, hsp3, hf3, hev3, hfl3, hoff3⟩ :=
    c3_call_waitEv (mask := 4#32) hrel₀ hlocal₀ hpc₀ hsp (Or.inl rfl) rfl cMask cJal
      (by decide) (by decide) (by decide) hready
  obtain ⟨c4, sh4, ks4, hE4, hR4, ⟨hpc4, hdm4, ha0_4, ha2_4, hsp4⟩, _, hoff4⟩ :=
    step_pureSL hR3 (hdm3 ▸ hlocal₀) hpc3 cSetup (P := fun ms =>
      ms.pc = pc2 1282 ∧ ms.data.dmem = ks₀.data.dmem ∧ ms.data.regs.get .a0 = c3Sp ∧
      ms.data.regs.get .a2 = 32#32 ∧ ms.data.regs.get .sp = c3Sp) (by
      refine sl_add (v := c3Sp) (by rget_simp; exact hsp3) ?_
      rintro _ rfl
      refine sl_addi (v := 32#32) (by rget_simp; rfl) ?_
      rintro _ rfl
      exact execStraightLineCT_nil ⟨⟨rfl, hdm3, by rget_simp, by rget_simp,
        by rget_simp; exact hsp3⟩, by sl_pcs⟩)
  have ⟨hsh4f, hsh4e, hsh4fl⟩ := coreIoExec_comm_nil hE4
  have hPcs : ([bv32 (2 * 1277), bv32 (2 * 1278)] ++ c3WaitEvPcs) ++
      blockPcs 0#32 (2 * 1279) [(2, ⟨.ADD .a0 .x0 .sp⟩), (4, ⟨.ADDI .a2 .x0 (.int64 32)⟩)] =
      c3Wave5Pcs := by
    simp only [c3Wave5Pcs, blockPcs, BitVec.zero_add, List.append_assoc, List.cons_append]
  exact ⟨c4, sh4, ks4, fun clks hlen =>
      coreIoExec_castPcs (coreIoExec_chain_nilR hE3 hE4 clks (by rw [hPcs]; exact hlen)) hPcs,
    hR4, hpc4, hdm4, hsp4, ha0_4, ha2_4, by rw [hsh4f, hf3], by rw [hsh4e, hev3],
    by rw [hsh4fl, hfl3], bioOff_eq hdm3 hfl3 hoff3 hoff4⟩

/-- **Core 3 Wave 6 (`0x0a04`, resumable `1 ≤ k ≤ rem ≤ 32`, depth-8 FIFO safe!):**
pushes `k` words of `Q3` to `x18` (`FIFO2`). Call 4× with `k = 8` for bounded depth-8 streaming. -/
theorem c3Wave6_pushQ3Chunk_io {rem : Nat} {ptr : BitVec 32} {ws es2 : List (BitVec 32)}
    {R : Mem 32 → Prop} {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem) (hpc₀ : ks₀.pc = pc2 1282)
    (hAl : isAligned .W32 ptr = true)
    (hne : ws ≠ []) (hrem : ws.length ≤ rem) (hremLt : rem ≤ 32)
    (hcap : es2.length + ws.length ≤ 8)
    (ha0 : ks₀.data.regs.get .a0 = ptr) (ha2 : ks₀.data.regs.get .a2 = bv32 rem)
    (hsp : ks₀.data.regs.get .sp = c3Sp) (hmem : ks₀.data.dmem =⋆ WordsAt ptr ws ⋆ R)
    (hf2 : (shared₀.fifos.get 2).entries = es2) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = (fifoLoopPcs 1282 ws.length).length →
        CoreIoExec 3 core₀ shared₀ clks core' shared' (ws.map (.fifoPush 2))
          (fifoLoopPcs 1282 ws.length)) ∧
      BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core' shared' ks' ∧
      ks'.pc = pcAt 0#32 (if rem == ws.length then 2 * 1287 else 2 * 1282) ∧
      ks'.data.dmem = ks₀.data.dmem ∧
      ks'.data.regs.get .a0 = ptr + bv32 (4 * ws.length) ∧
      ks'.data.regs.get .a2 = bv32 (rem - ws.length) ∧ ks'.data.regs.get .sp = c3Sp ∧
      (shared'.fifos.get 2).entries = es2 ++ ws ∧
      (∀ f : FifoId, f ≠ 2 → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧ shared'.filter = shared₀.filter ∧
      bioOffDmemPreserved 3 ks₀.data.dmem shared₀ shared' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, cLw, cStep, cBne, _⟩ := c3_main_chks
  obtain ⟨c', sh', ks', hE, hR, hpc', hdm', ha0', ha2', hsp', _, hf', hfo', hev', hfl', hoff'⟩ :=
    bioFifoPushChunk_io (cid := 3) (fid := 2) (h0 := 1282) (rem := rem) (ptr := ptr)
      (sp := c3Sp) (ra := ks₀.data.regs.get .ra) hrel₀ hlocal₀ hpc₀ (by decide) cLw cStep cBne
      hAl hne hrem (by omega) hcap ha0 ha2 hsp rfl hmem hf2
  exact ⟨c', sh', ks', hE, hR, hpc', hdm', ha0', ha2', hsp', hf', hfo', hev', hfl', hoff'⟩

/-- **Core 3 Wave 7 (`0x0a0e .. 0x0a28 → 0x08b8`, Phase 2 SafeGCD Mod-`N` init):**
runs `init_n9`, copies 8w `rawK` (`256(sp) → 36(sp)`), zeros `68(sp)`, and runs master `fg_worker`
prologue (`mode = true`, `ra = 2 * 1301`), landing at `h = 1116` (`0x08b8`) ready for 20 rounds. -/
theorem c3Wave7_phase2Init_io {rawK : List (BitVec 32)} {s : Fin 8 → List (BitVec 32)}
    {dsRa : BitVec 32} {R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem) (hpc₀ : ks₀.pc = pc2 1287)
    (hsp : ks₀.data.regs.get .sp = c3Sp)
    (hkL : rawK.length = 8) (hsL : ∀ i : Fin 8, (s i).length = 8)
    (hmem : ks₀.data.dmem =⋆ Slots8 c3Sp s ⋆ WordsAt (c3Sp + 256#32) rawK ⋆
      Eq ((UInt32.ofBitVec dsRa).At (c3Sp - 16#32)) ⋆ WordsAt 0x0a90#32 constNWords ⋆ R) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32)
      (stN0 : FgState) (tail28 : List (BitVec 32)),
      (∀ clks : List (BitVec 30), clks.length = c3Wave7Pcs.length →
        CoreIoExec 3 core₀ shared₀ clks core' shared' [] c3Wave7Pcs) ∧
      BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core' shared' ks' ∧
      ks'.pc = pc2 1116 ∧
      stN0.wf ∧ stN0.bufA = n256Words9 ∧ stN0.bufG = rawK ++ [0#32] ∧
      stN0.rem = 20 ∧ stN0.ra = bv32 (2 * 1301) ∧ stN0.mode = true ∧
      stN0.delta = 0xffffffff#32 ∧ stN0.ping = false ∧ tail28.length = 28 ∧
      (ks'.data.dmem =⋆ FgFrame c3Sp stN0 ⋆ WordsAt (c3Sp + 144#32) tail28 ⋆
        WordsAt (c3Sp + 256#32) rawK ⋆ WordsAt 0x0a90#32 constNWords ⋆ R) ∧
      ks'.data.regs.get .sp = c3Sp ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 3 ks₀.data.dmem shared₀ shared' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    cMv0, cJalN, cCpPre, _, _, cSw0M, cJalFg, _⟩ := c3_main_chks
  obtain ⟨a9, g9, b9, u0, v0, q0, r0, rem0, ra0, mode0, d0, ping0, tail28, ha9L, hg9L, hb9L, ht28L,
    hSl⟩ := c3_slots8_to_rawFg s hsL
  rw [hSl] at hmem
  let Rsc := WordsAt (c3Sp + 72#32) b9 ⋆ Eq ((UInt32.ofBitVec u0).At (c3Sp + 108#32)) ⋆
    Eq ((UInt32.ofBitVec v0).At (c3Sp + 112#32)) ⋆ Eq ((UInt32.ofBitVec q0).At (c3Sp + 116#32)) ⋆
    Eq ((UInt32.ofBitVec r0).At (c3Sp + 120#32)) ⋆ Eq ((UInt32.ofBitVec rem0).At (c3Sp + 124#32)) ⋆
    Eq ((UInt32.ofBitVec ra0).At (c3Sp + 128#32)) ⋆
    Eq ((UInt32.ofBitVec mode0).At (c3Sp + 132#32)) ⋆
    Eq ((UInt32.ofBitVec d0).At (c3Sp + 136#32)) ⋆ Eq ((UInt32.ofBitVec ping0).At (c3Sp + 140#32)) ⋆
    Eq ((UInt32.ofBitVec dsRa).At (c3Sp - 16#32)) ⋆ WordsAt (c3Sp + 144#32) tail28 ⋆ R
  obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, ha0_1, hsp1⟩, _, hoff1⟩ :=
    step_pureSL hrel₀ hlocal₀ hpc₀ cMv0 (P := fun ms =>
      ms.pc = pc2 1288 ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs.get .a0 = c3Sp ∧ ms.data.regs.get .sp = c3Sp) (by
      refine sl_add (v := c3Sp) (by rget_simp; exact hsp) ?_
      rintro _ rfl
      exact execStraightLineCT_nil ⟨⟨rfl, rfl, by rget_simp, by rget_simp; exact hsp⟩, by sl_pcs⟩)
  have ⟨_, _, hsh1fl⟩ := coreIoExec_comm_nil hE1
  obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hr2, hdm2, _, hoff2⟩ :=
    step_pureJal hR1 (hdm1 ▸ hlocal₀) hpc1 cJalN (tgtOff := 2 * 990) (by decide) (by decide)
  have ⟨_, _, hsh2fl⟩ := coreIoExec_comm_nil hE2
  have hloc2 : BioLocalSramDom ks2.data.dmem := hdm2 ▸ hdm1 ▸ hlocal₀
  obtain ⟨c3, sh3, ks3, hE3, hR3, hpc3, hdm3, hsp3, _, hdom3, hoff3⟩ :=
    initN9_io (dst := c3Sp) (sp := c3Sp) (ra := bv32 (2 * 1288) + 2#32) (oldWs := a9)
      (R := WordsAt (c3Sp + 36#32) g9 ⋆ WordsAt (c3Sp + 256#32) rawK ⋆ Rsc)
      hR2 hloc2 hpc2 c3Sp_aligned (by decide) ha9L
      (by rw [hr2]; rget_simp; exact ha0_1) (by rw [hr2]; rget_simp; exact hsp1)
      (by rw [hr2]; rget_simp) (by rw [hdm2, hdm1]; dsimp only [Rsc]; ecancel)
  have ⟨_, _, hsh3fl⟩ := coreIoExec_comm_nil hE3
  have hloc3 := bioLocalSramDom_of_iff hloc2 hdom3
  obtain ⟨c4, sh4, ks4, hE4, hR4, ⟨hpc4, hdm4, ha0_4, ha1_4, ha2_4, hsp4⟩, _, hoff4⟩ :=
    step_pureSL hR3 hloc3 (by rw [hpc3]; decide) cCpPre (P := fun ms =>
      ms.pc = pc2 1292 ∧ ms.data.dmem = ks3.data.dmem ∧
      ms.data.regs.get .a0 = c3Sp + 256#32 ∧ ms.data.regs.get .a1 = c3Sp + 36#32 ∧
      ms.data.regs.get .a2 = 8#32 ∧ ms.data.regs.get .sp = c3Sp) (by
      refine sl_addi (v := c3Sp + 256#32) (by rw [hsp3]; rfl) ?_
      rintro _ rfl
      refine sl_addi (v := c3Sp + 36#32) (by rget_simp; rw [hsp3]; rfl) ?_
      rintro _ rfl
      refine sl_addi (v := 8#32) (by rget_simp; rfl) ?_
      rintro _ rfl
      exact execStraightLineCT_nil ⟨⟨rfl, rfl, by rget_simp, by rget_simp, by rget_simp,
        by rget_simp; exact hsp3⟩, by sl_pcs⟩)
  have ⟨_, _, hsh4fl⟩ := coreIoExec_comm_nil hE4
  have hloc4 : BioLocalSramDom ks4.data.dmem := hdm4 ▸ hloc3
  have hgSplit : WordsAt (c3Sp + 36#32) g9 = WordsAt (c3Sp + 36#32) (g9.take 8) ⋆
      Eq ((UInt32.ofBitVec (g9.getD 8 0#32)).At (c3Sp + 68#32)) := by
    rw [wordsAt_split_c3 (c3Sp + 36#32) 8 g9 (by omega) (by omega)]
    have hdrop : g9.drop 8 = [g9.getD 8 0#32] := by
      match hd : g9.drop 8, (by simp [hg9L] : (g9.drop 8).length = 1) with
      | [x], _ =>
        have hget : g9[8]'(by omega) = x := by
          have := congrArg (fun l => l[0]?) hd
          simp [List.getElem?_drop, List.getElem?_eq_getElem (by omega : 8 < g9.length)] at this
          exact this
        simp [List.getD, List.getElem?_eq_getElem (by omega : 8 < g9.length), hget]
    rw [hdrop, show c3Sp + 36#32 + bv32 (4 * 8) = c3Sp + 68#32 by decide, wordsAt_singleton_c3]
  obtain ⟨c5, sh5, ks5, hE5, hR5, hpc5, hdm5, hsp5, hdom5, hoff5⟩ :=
    c3_copyLoop_io (src := c3Sp + 256#32) (dst := c3Sp + 36#32) (sp := c3Sp) (ws := rawK)
      (olds := g9.take 8)
      (R := WordsAt c3Sp n256Words9 ⋆ Eq ((UInt32.ofBitVec (g9.getD 8 0#32)).At (c3Sp + 68#32)) ⋆
        WordsAt 0x0a90#32 constNWords ⋆ Rsc)
      hR4 hloc4 hpc4
      (isAligned_w32_add c3Sp_aligned 256 (by decide))
      (isAligned_w32_add c3Sp_aligned 36 (by decide))
      (by intro h; rw [h] at hkL; simp at hkL) (by simp [hg9L, hkL]) (by omega)
      ha0_4 ha1_4 (by rw [hkL]; exact ha2_4) hsp4
      (by rw [hdm4]; rw [hgSplit] at hdm3; ecancel)
  have ⟨_, _, hsh5fl⟩ := coreIoExec_comm_nil hE5
  have hloc5 := bioLocalSramDom_of_iff hloc4 hdom5
  have hJoinG : WordsAt (c3Sp + 36#32) (rawK ++ [0#32]) =
      WordsAt (c3Sp + 36#32) rawK ⋆ Eq ((UInt32.ofBitVec 0#32).At (c3Sp + 68#32)) := by
    rw [wordsAt_append (c3Sp + 36#32) rawK [0#32] (by simp [hkL]), hkL,
      show c3Sp + 36#32 + bv32 (4 * 8) = c3Sp + 68#32 by decide, wordsAt_singleton_c3]
  obtain ⟨c6, sh6, ks6, hE6, hR6, ⟨hpc6, hdm6, ha0_6, hsp6⟩, hdom6, hoff6⟩ :=
    step_pureSL hR5 hloc5 hpc5 cSw0M (P := fun ms =>
      ms.pc = pc2 1300 ∧
      (ms.data.dmem =⋆ WordsAt c3Sp n256Words9 ⋆ WordsAt (c3Sp + 36#32) (rawK ++ [0#32]) ⋆
        WordsAt (c3Sp + 256#32) rawK ⋆ WordsAt 0x0a90#32 constNWords ⋆ Rsc) ∧
      ms.data.regs.get .a0 = 1#32 ∧ ms.data.regs.get .sp = c3Sp) (by
      refine sl_sw_at (old := g9.getD 8 0#32) (v := 0#32) (a := c3Sp + 68#32)
        (by rw [hsp5]; rfl) (RegFile.get_x0 _) (by ec_m ks5.data.dmem)
        (isAligned_w32_add c3Sp_aligned 68 (by decide)) ?_; intro d1 hd1
      refine sl_addi (v := 1#32) (by rget_simp; rfl) ?_
      rintro _ rfl
      exact execStraightLineCT_nil ⟨⟨rfl, by rw [hJoinG]; exact (congrFun (by ac_rfl) _).mp hd1,
        by rget_simp, by rget_simp; exact hsp5⟩, by sl_pcs⟩)
  have ⟨_, _, hsh6fl⟩ := coreIoExec_comm_nil hE6
  have hloc6 := bioLocalSramDom_of_iff hloc5 hdom6
  obtain ⟨c7, sh7, ks7, hE7, hR7, hpc7, hr7, hdm7, _, hoff7⟩ :=
    step_pureJal hR6 hloc6 hpc6 cJalFg (tgtOff := 2 * 1108) (by decide) (by decide)
  have ⟨_, _, hsh7fl⟩ := coreIoExec_comm_nil hE7
  obtain ⟨c8, sh8, ks8, hE8, hR8, hpc8, hdm8, hsp8, hdom8, hoff8⟩ :=
    fgWorkerProl_raw_io (sp := c3Sp) (ra := bv32 (2 * 1301)) (mode := true)
      (a9 := n256Words9) (g9 := rawK ++ [0#32]) (b9 := b9)
      (u0 := u0) (v0 := v0) (q0 := q0) (r0 := r0) (rem0 := rem0) (ra0 := ra0) (mode0 := mode0)
      (d0 := d0) (ping0 := ping0) (dsRa := dsRa)
      (R := WordsAt (c3Sp + 144#32) tail28 ⋆ WordsAt (c3Sp + 256#32) rawK ⋆
        WordsAt 0x0a90#32 constNWords ⋆ R)
      hR7 (hdm7 ▸ hloc6) hpc7 c3Sp_aligned (by rw [hr7]; rget_simp; exact hsp6)
      (by rw [hr7]; rget_simp; decide) (by rw [hr7]; rget_simp; exact ha0_6)
      (by rw [hdm7]; dsimp only [Rsc] at hdm6; ecancel)
  have hEall := coreIoExec_chain_nilR (coreIoExec_chain_nilR (coreIoExec_chain_nilR
    (coreIoExec_chain_nilR (coreIoExec_chain_nilR (coreIoExec_chain_nilR
      (coreIoExec_chain_nilR hE1 hE2) hE3) hE4) hE5) hE6) hE7) hE8
  have hPcs : (((((((blockPcs 0#32 (2 * 1287) [(2, ⟨.ADD .a0 .x0 .sp⟩)] ++
      [bv32 (2 * 1288)]) ++ initN9Pcs) ++ blockPcs 0#32 (2 * 1289)
        [(2, ⟨.ADDI .a0 .sp (.int64 256)⟩), (2, ⟨.ADDI .a1 .sp (.int64 36)⟩),
         (2, ⟨.ADDI .a2 .x0 (.int64 8)⟩)]) ++
      (List.replicate rawK.length c3CopyIterPcs).flatten) ++
      blockPcs 0#32 (2 * 1298) [(2, ⟨.SW .x0 ⟨.sp, .int64 68⟩⟩),
        (2, ⟨.ADDI .a0 .x0 (.int64 1)⟩)]) ++ [bv32 (2 * 1300)]) ++ fgProlPcs) = c3Wave7Pcs := by
    rw [hkL]; simp only [c3Wave7Pcs, c3Copy8Pcs, blockPcs, BitVec.zero_add,
      List.append_assoc, List.cons_append, List.nil_append]
  have d3 : ∀ a, a ∈ ks3.data.dmem ↔ a ∈ ks₀.data.dmem := fun a => by rw [hdom3 a, hdm2, hdm1]
  have d5 : ∀ a, a ∈ ks5.data.dmem ↔ a ∈ ks₀.data.dmem := fun a => by rw [hdom5 a, hdm4, d3 a]
  have d6 : ∀ a, a ∈ ks6.data.dmem ↔ a ∈ ks₀.data.dmem := fun a => by rw [hdom6 a, d5 a]
  have f3 : sh3.filter = shared₀.filter := by rw [hsh3fl, hsh2fl, hsh1fl]
  have f5 : sh5.filter = shared₀.filter := by rw [hsh5fl, hsh4fl, f3]
  have hoffAll : bioOffDmemPreserved 3 ks₀.data.dmem shared₀ sh8 :=
    bioOffDmemPreserved_trans'' (fun a => by rw [hdm7, d6 a]) (by rw [hsh7fl, hsh6fl, f5])
      (bioOffDmemPreserved_trans'' d6 (by rw [hsh6fl, f5])
        (bioOffDmemPreserved_trans'' d5 f5
          (bioOffDmemPreserved_trans'' (fun a => by rw [hdm4, d3 a]) (by rw [hsh4fl, f3])
            (bioOffDmemPreserved_trans'' d3 f3
              (bioOff_eq (hdm2.trans hdm1) (by rw [hsh2fl, hsh1fl])
                (bioOff_eq hdm1 hsh1fl hoff1 hoff2) hoff3) hoff4) hoff5) hoff6) hoff7) hoff8
  exact ⟨c8, sh8, ks8,
    { bufA := n256Words9, bufG := rawK ++ [0#32], bufB := b9, u := u0, v := v0, q := q0, r := r0,
      rem := 20, ra := bv32 (2 * 1301), mode := true, delta := 0xffffffff#32,
      ping := false, dsRa := dsRa },
    tail28, fun clks hlen => coreIoExec_castPcs (hEall clks (by rw [hPcs]; exact hlen)) hPcs,
    hR8, hpc8, ⟨rfl, by simp [hkL], hb9L⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ht28L,
    by ecancel, hsp8, fun a => by rw [hdom8 a, hdm7, d6 a], hoffAll⟩

/-- **Core 3 Wave 9 (`0x0a2a .. 0x0a36`, Phase 3 Mod-`P` init + `ev3` wait):**
runs `init_p9`, waits & clears `ev3` (`mask = 8#32`), and sets `a0 := sp + 36, a2 := 8`. -/
theorem c3Wave9_phase3InitWaitEv3_io {st : FgState} {R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem) (hpc₀ : ks₀.pc = pc2 1301)
    (hsp : ks₀.data.regs.get .sp = c3Sp) (hstWf : st.wf)
    (hmem : ks₀.data.dmem =⋆ FgFrame c3Sp st ⋆ R)
    (hready : (8#32 &&& shared₀.aggregatedEvents) ≠ 0#32) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = c3Wave9Pcs.length →
        CoreIoExec 3 core₀ shared₀ clks core' shared'
          [.evWait 8#32 shared₀.aggregatedEvents, .evClr ((8#32).extractLsb' 0 24)] c3Wave9Pcs) ∧
      BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core' shared' ks' ∧
      ks'.pc = pc2 1307 ∧ (ks'.data.dmem =⋆ FgFrame c3Sp { st with bufA := p256Words9 } ⋆ R) ∧
      ks'.data.regs.get .sp = c3Sp ∧ ks'.data.regs.get .a0 = c3Sp + 36#32 ∧
      ks'.data.regs.get .a2 = 8#32 ∧ shared'.fifos = shared₀.fifos ∧
      shared'.eventBits = shared₀.eventBits &&& ~~~((8#32).extractLsb' 0 24) ∧
      shared'.filter = shared₀.filter ∧ (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 3 ks₀.data.dmem shared₀ shared' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, cMv0, cJalP, cMask, cJalW, cSetup, _⟩ := c3_main_chks
  obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, ha0_1, hsp1⟩, _, hoff1⟩ :=
    step_pureSL hrel₀ hlocal₀ hpc₀ cMv0 (P := fun ms =>
      ms.pc = pc2 1302 ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs.get .a0 = c3Sp ∧ ms.data.regs.get .sp = c3Sp) (by
      refine sl_add (v := c3Sp) (by rget_simp; exact hsp) ?_
      rintro _ rfl
      exact execStraightLineCT_nil ⟨⟨rfl, rfl, by rget_simp, by rget_simp; exact hsp⟩, by sl_pcs⟩)
  have ⟨hsh1f, hsh1e, hsh1fl⟩ := coreIoExec_comm_nil hE1
  obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hr2, hdm2, _, hoff2⟩ :=
    step_pureJal hR1 (hdm1 ▸ hlocal₀) hpc1 cJalP (tgtOff := 2 * 974) (by decide) (by decide)
  have ⟨hsh2f, hsh2e, hsh2fl⟩ := coreIoExec_comm_nil hE2
  have hloc2 : BioLocalSramDom ks2.data.dmem := hdm2 ▸ hdm1 ▸ hlocal₀
  let Rrest := WordsAt (c3Sp + 36#32) st.bufG ⋆ WordsAt (c3Sp + 72#32) st.bufB ⋆
    Eq ((UInt32.ofBitVec st.u).At (c3Sp + 108#32)) ⋆
    Eq ((UInt32.ofBitVec st.v).At (c3Sp + 112#32)) ⋆
    Eq ((UInt32.ofBitVec st.q).At (c3Sp + 116#32)) ⋆
    Eq ((UInt32.ofBitVec st.r).At (c3Sp + 120#32)) ⋆
    Eq ((UInt32.ofBitVec (bv32 st.rem)).At (c3Sp + 124#32)) ⋆
    Eq ((UInt32.ofBitVec st.ra).At (c3Sp + 128#32)) ⋆
    Eq ((UInt32.ofBitVec st.modeWord).At (c3Sp + 132#32)) ⋆
    Eq ((UInt32.ofBitVec st.delta).At (c3Sp + 136#32)) ⋆
    Eq ((UInt32.ofBitVec st.pingWord).At (c3Sp + 140#32)) ⋆
    Eq ((UInt32.ofBitVec st.dsRa).At (c3Sp - 16#32)) ⋆ R
  obtain ⟨c3, sh3, ks3, hE3, hR3, hpc3, hdm3, hsp3, _, hdom3, hoff3⟩ :=
    initP9_io (dst := c3Sp) (sp := c3Sp) (ra := bv32 (2 * 1302) + 2#32) (oldWs := st.bufA)
      (R := Rrest) hR2 hloc2 hpc2 c3Sp_aligned (by decide) hstWf.1
      (by rw [hr2]; rget_simp; exact ha0_1) (by rw [hr2]; rget_simp; exact hsp1)
      (by rw [hr2]; rget_simp)
      (by rw [hdm2, hdm1]; unfold FgFrame at hmem; dsimp only [Rrest]; ecancel)
  have ⟨hsh3f, hsh3e, hsh3fl⟩ := coreIoExec_comm_nil hE3
  have hloc3 := bioLocalSramDom_of_iff hloc2 hdom3
  have hE13 := coreIoExec_chain_nilR (coreIoExec_chain_nilR hE1 hE2) hE3
  have hAgg3 : sh3.aggregatedEvents = shared₀.aggregatedEvents := by
    have h := (hE13 (List.replicate _ 0#30) List.length_replicate).comm_eq
    simp only [applyBioIoOps, List.foldl_nil] at h
    unfold BioSharedState.aggregatedEvents
    rw [h.1, h.2.1, h.2.2.1]
  obtain ⟨c6, sh6, ks6, hE6, hR6, hpc6, hdm6, hsp6, hf6, hev6, hfl6, hoff6⟩ :=
    c3_call_waitEv (mask := 8#32) hR3 hloc3 (by rw [hpc3]; decide) hsp3 (Or.inl rfl) rfl cMask cJalW
      (by decide) (by decide) (by decide) (by rw [hAgg3]; exact hready)
  obtain ⟨c7, sh7, ks7, hE7, hR7, ⟨hpc7, hdm7, ha0_7, ha2_7, hsp7⟩, _, hoff7⟩ :=
    step_pureSL hR6 (hdm6 ▸ hloc3) hpc6 cSetup (P := fun ms =>
      ms.pc = pc2 1307 ∧ ms.data.dmem = ks3.data.dmem ∧
      ms.data.regs.get .a0 = c3Sp + 36#32 ∧ ms.data.regs.get .a2 = 8#32 ∧
      ms.data.regs.get .sp = c3Sp) (by
      refine sl_addi (v := c3Sp + 36#32) (by rw [hsp6]; rfl) ?_
      rintro _ rfl
      refine sl_addi (v := 8#32) (by rget_simp; rfl) ?_
      rintro _ rfl
      exact execStraightLineCT_nil ⟨⟨rfl, hdm6, by rget_simp, by rget_simp,
        by rget_simp; exact hsp6⟩, by sl_pcs⟩)
  have ⟨hsh7f, hsh7e, hsh7fl⟩ := coreIoExec_comm_nil hE7
  have hEall := coreIoExec_chain_nilR (coreIoExec_chain_nilL hE13 hE6) hE7
  have hPcs : ((((blockPcs 0#32 (2 * 1301) [(2, ⟨.ADD .a0 .x0 .sp⟩)] ++ [bv32 (2 * 1302)]) ++
      initP9Pcs) ++ ([bv32 (2 * 1303), bv32 (2 * 1304)] ++ c3WaitEvPcs)) ++
      blockPcs 0#32 (2 * 1305) [(2, ⟨.ADDI .a0 .sp (.int64 36)⟩),
        (2, ⟨.ADDI .a2 .x0 (.int64 8)⟩)]) = c3Wave9Pcs := by
    simp only [c3Wave9Pcs, blockPcs, BitVec.zero_add,
      List.append_assoc, List.cons_append, List.nil_append]
  have d3 : ∀ a, a ∈ ks3.data.dmem ↔ a ∈ ks₀.data.dmem := fun a => by rw [hdom3 a, hdm2, hdm1]
  have f3 : sh3.filter = shared₀.filter := by rw [hsh3fl, hsh2fl, hsh1fl]
  have hoffAll : bioOffDmemPreserved 3 ks₀.data.dmem shared₀ sh7 :=
    bioOffDmemPreserved_trans'' (fun a => by rw [hdm6, d3 a]) (by rw [hfl6, f3])
      (bioOffDmemPreserved_trans'' d3 f3
        (bioOff_eq (hdm2.trans hdm1) (by rw [hsh2fl, hsh1fl])
          (bioOff_eq hdm1 hsh1fl hoff1 hoff2) hoff3) hoff6) hoff7
  exact ⟨c7, sh7, ks7, fun clks hlen => by
      have h := coreIoExec_castPcs (hEall clks (by rw [hPcs]; exact hlen)) hPcs
      rwa [hAgg3] at h,
    hR7, hpc7,
    by rw [hdm7]; unfold FgFrame
       have hmEq : ({ st with bufA := p256Words9 } : FgState).modeWord = st.modeWord := rfl
       have hpEq : ({ st with bufA := p256Words9 } : FgState).pingWord = st.pingWord := rfl
       rw [hmEq, hpEq]; dsimp only [Rrest] at hdm3 ⊢
       exact (congrFun (by ac_rfl) _).mp hdm3,
    hsp7, ha0_7, ha2_7, by rw [hsh7f, hf6, hsh3f, hsh2f, hsh1f],
    by rw [hsh7e, hev6, hsh3e, hsh2e, hsh1e], by rw [hsh7fl, hfl6, f3],
    fun a => by rw [hdm7, d3 a], hoffAll⟩

/-- **Core 3 Wave 10 (`0x0a36`, resumable `1 ≤ k ≤ rem ≤ 8`):** pops `k` words of `ZZ` from `x16`.
-/
theorem c3Wave10_popZZChunk_io {rem : Nat} {ptr : BitVec 32} {olds vs rest0 : List (BitVec 32)}
    {R : Mem 32 → Prop} {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem) (hpc₀ : ks₀.pc = pc2 1307)
    (hAl : isAligned .W32 ptr = true)
    (hne : vs ≠ []) (hEq : olds.length = vs.length) (hrem : vs.length ≤ rem) (hremLt : rem ≤ 8)
    (ha0 : ks₀.data.regs.get .a0 = ptr) (ha2 : ks₀.data.regs.get .a2 = bv32 rem)
    (hsp : ks₀.data.regs.get .sp = c3Sp) (hmem : ks₀.data.dmem =⋆ WordsAt ptr olds ⋆ R)
    (hf0 : (shared₀.fifos.get 0).entries = vs ++ rest0) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = (fifoLoopPcs 1307 vs.length).length →
        CoreIoExec 3 core₀ shared₀ clks core' shared' (vs.map (.fifoPop 0))
          (fifoLoopPcs 1307 vs.length)) ∧
      BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core' shared' ks' ∧
      ks'.pc = pcAt 0#32 (if rem == vs.length then 2 * 1312 else 2 * 1307) ∧
      (ks'.data.dmem =⋆ WordsAt ptr vs ⋆ R) ∧
      ks'.data.regs.get .a0 = ptr + bv32 (4 * vs.length) ∧
      ks'.data.regs.get .a2 = bv32 (rem - vs.length) ∧ ks'.data.regs.get .sp = c3Sp ∧
      (shared'.fifos.get 0).entries = rest0 ∧
      (∀ f : FifoId, f ≠ 0 → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧ shared'.filter = shared₀.filter ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 3 ks₀.data.dmem shared₀ shared' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, cSw, cStep, cBne, _⟩ := c3_main_chks
  obtain ⟨c', sh', ks', hE, hR, hpc', hdm', ha0', ha2', hsp', _, hf', hfo', hev', hfl', hdom',
    hoff'⟩ := bioFifoPopChunk_io (cid := 3) (fid := 0) (h0 := 1307) (rem := rem) (ptr := ptr)
      (sp := c3Sp) (ra := ks₀.data.regs.get .ra) hrel₀ hlocal₀ hpc₀ (by decide) cSw cStep cBne
      hAl hne hEq hrem (by omega) ha0 ha2 hsp rfl hmem hf0
  exact ⟨c', sh', ks', hE, hR, hpc', hdm', ha0', ha2', hsp', hf', hfo', hev', hfl', hdom', hoff'⟩

/-- **Core 3 Wave 11 (`0x0a40 .. 0x0a46 → 0x08b8`, Phase 3 Worker `fg_worker` entry):**
zeros `68(sp)`, pushes `zz.headD 0` to `x17` (`FIFO1`), and runs worker `fg_worker` prologue
(`mode = false`, `ra = 2 * 1316`), landing at `h = 1116` (`0x08b8`). -/
theorem c3Wave11_phase3Prol_io {st : FgState} {zz es1 : List (BitVec 32)} {g8Old : BitVec 32}
    {R : Mem 32 → Prop} {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem) (hpc₀ : ks₀.pc = pc2 1312)
    (hsp : ks₀.data.regs.get .sp = c3Sp)
    (hzzL : zz.length = 8) (hf1 : (shared₀.fifos.get 1).entries = es1) (hcap1 : es1.length < 8)
    (hmem : ks₀.data.dmem =⋆ WordsAt c3Sp st.bufA ⋆ WordsAt (c3Sp + 36#32) zz ⋆
      Eq ((UInt32.ofBitVec g8Old).At (c3Sp + 68#32)) ⋆ WordsAt (c3Sp + 72#32) st.bufB ⋆
      Eq ((UInt32.ofBitVec st.u).At (c3Sp + 108#32)) ⋆
      Eq ((UInt32.ofBitVec st.v).At (c3Sp + 112#32)) ⋆
      Eq ((UInt32.ofBitVec st.q).At (c3Sp + 116#32)) ⋆
      Eq ((UInt32.ofBitVec st.r).At (c3Sp + 120#32)) ⋆
      Eq ((UInt32.ofBitVec (bv32 st.rem)).At (c3Sp + 124#32)) ⋆
      Eq ((UInt32.ofBitVec st.ra).At (c3Sp + 128#32)) ⋆
      Eq ((UInt32.ofBitVec st.modeWord).At (c3Sp + 132#32)) ⋆
      Eq ((UInt32.ofBitVec st.delta).At (c3Sp + 136#32)) ⋆
      Eq ((UInt32.ofBitVec st.pingWord).At (c3Sp + 140#32)) ⋆
      Eq ((UInt32.ofBitVec st.dsRa).At (c3Sp - 16#32)) ⋆ R) :
    let stP0 : FgState :=
      { st with bufG := zz ++ [0#32], rem := 20, ra := bv32 (2 * 1316),
                mode := false, delta := 0xffffffff#32, ping := false }
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = c3Wave11Pcs.length →
        CoreIoExec 3 core₀ shared₀ clks core' shared' [.fifoPush 1 (zz.headD 0#32)] c3Wave11Pcs) ∧
      BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core' shared' ks' ∧
      ks'.pc = pc2 1116 ∧ (ks'.data.dmem =⋆ FgFrame c3Sp stP0 ⋆ R) ∧
      ks'.data.regs.get .sp = c3Sp ∧ (shared'.fifos.get 1).entries = es1 ++ [zz.headD 0#32] ∧
      (∀ f : FifoId, f ≠ 1 → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧ shared'.filter = shared₀.filter ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 3 ks₀.data.dmem shared₀ shared' := by
  intro stP0
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, cSw0, cLw17, cMode0, cJalFg, _⟩ := c3_main_chks
  let stG : FgState := { st with bufG := zz ++ [0#32] }
  have hJoinG : WordsAt (c3Sp + 36#32) (zz ++ [0#32]) =
      WordsAt (c3Sp + 36#32) zz ⋆ Eq ((UInt32.ofBitVec 0#32).At (c3Sp + 68#32)) := by
    rw [wordsAt_append (c3Sp + 36#32) zz [0#32] (by simp [hzzL]), hzzL,
      show c3Sp + 36#32 + bv32 (4 * 8) = c3Sp + 68#32 by decide, wordsAt_singleton_c3]
  obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, hsp1⟩, hdom1, hoff1⟩ :=
    step_pureSL hrel₀ hlocal₀ hpc₀ cSw0 (P := fun ms =>
      ms.pc = pc2 1313 ∧ (ms.data.dmem =⋆ FgFrame c3Sp stG ⋆ R) ∧
      ms.data.regs.get .sp = c3Sp) (by
      refine sl_sw_at (old := g8Old) (v := 0#32) (a := c3Sp + 68#32) (by rw [hsp]; rfl)
        (RegFile.get_x0 _) (by ec_m ks₀.data.dmem) (isAligned_w32_add c3Sp_aligned 68
          (by decide)) ?_
      intro d1 hd1
      exact execStraightLineCT_nil ⟨⟨rfl,
        by unfold FgFrame; have hmEq : stG.modeWord = st.modeWord := rfl
           have hpEq : stG.pingWord = st.pingWord := rfl
           rw [hmEq, hpEq]; dsimp only [stG]; rw [hJoinG]; exact (congrFun (by ac_rfl) _).mp hd1,
        hsp⟩, by sl_pcs⟩)
  have ⟨hsh1f, hsh1e, hsh1fl⟩ := coreIoExec_comm_nil hE1
  have hloc1 := bioLocalSramDom_of_iff hlocal₀ hdom1
  have hMzz : ∃ Rz, ks1.data.dmem =⋆ Eq ((UInt32.ofBitVec (zz.headD 0#32)).At
      (ks1.data.regs.get .sp + (36 : Int64).toBitVec.setWidth 32)) ⋆ Rz := by
    match hzz : zz, hzzL with
    | z0 :: zR, _ =>
      rw [hsp1]
      change ∃ Rz, ks1.data.dmem =⋆ Eq ((UInt32.ofBitVec z0).At (c3Sp + 36#32)) ⋆ Rz
      unfold FgFrame at hdm1
      dsimp only [stG] at hdm1
      rw [hzz, List.cons_append] at hdm1
      dsimp only [WordsAt] at hdm1
      exact ⟨_, by ecancel⟩
  obtain ⟨Rz, hMzz'⟩ := hMzz
  obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hd2, hf2, hf2o, hev2, hfl2, hoff2⟩ :=
    step_lwPushFifo2_ex (v := zz.headD 0#32) hR1 hpc1 cLw17 (by decide) hMzz'
      (by rw [hsp1]; exact isAligned_w32_add c3Sp_aligned 36 (by decide))
      (by rw [hsp1]; decide) (by rw [hsh1f]; exact hf1) hcap1
  have hdm2 : ks2.data.dmem = ks1.data.dmem := congrArg MachineData.dmem hd2
  have hr2 : ks2.data.regs = ks1.data.regs := congrArg MachineData.regs hd2
  obtain ⟨c3, sh3, ks3, hE3, hR3, ⟨hpc3, hdm3, ha0_3, hsp3⟩, _, hoff3⟩ :=
    step_pureSL hR2 (hdm2 ▸ hloc1) hpc2 cMode0 (P := fun ms =>
      ms.pc = pc2 1315 ∧ ms.data.dmem = ks1.data.dmem ∧
      ms.data.regs.get .a0 = 0#32 ∧ ms.data.regs.get .sp = c3Sp) (by
      refine sl_addi (v := 0#32) (by rget_simp; rfl) ?_
      rintro _ rfl
      exact execStraightLineCT_nil ⟨⟨rfl, hdm2, by rget_simp,
        by rget_simp; rw [hr2]; exact hsp1⟩, by sl_pcs⟩)
  have ⟨hsh3f, hsh3e, hsh3fl⟩ := coreIoExec_comm_nil hE3
  obtain ⟨c4, sh4, ks4, hE4, hR4, hpc4, hr4, hdm4, _, hoff4⟩ :=
    step_pureJal hR3 (hdm3 ▸ hloc1) hpc3 cJalFg (tgtOff := 2 * 1108) (by decide) (by decide)
  have ⟨hsh4f, hsh4e, hsh4fl⟩ := coreIoExec_comm_nil hE4
  obtain ⟨c5, sh5, ks5, hE5, hR5, hpc5, hdm5, hsp5, hdom5, hoff5⟩ :=
    fgWorkerProl_io (sp := c3Sp) (ra := bv32 (2 * 1316)) (mode := false) (st₀ := stG) (R := R)
      hR4 (hdm4 ▸ hdm3 ▸ hloc1) hpc4 c3Sp_aligned (by rw [hr4]; rget_simp; exact hsp3)
      (by rw [hr4]; rget_simp; decide) (by rw [hr4]; rget_simp; exact ha0_3)
      (by rw [hdm4, hdm3]; exact hdm1)
  have ⟨hsh5f, hsh5e, hsh5fl⟩ := coreIoExec_comm_nil hE5
  have hEall := coreIoExec_chain_nilR (coreIoExec_chain_nilR (coreIoExec_chain_nilR
    (coreIoExec_chain_nilL hE1 hE2) hE3) hE4) hE5
  have hPcs : ((((blockPcs 0#32 (2 * 1312) [(2, ⟨.SW .x0 ⟨.sp, .int64 68⟩⟩)] ++
      [bv32 (2 * 1313)]) ++ blockPcs 0#32 (2 * 1314) [(2, ⟨.ADDI .a0 .x0 (.int64 0)⟩)]) ++
      [bv32 (2 * 1315)]) ++ fgProlPcs) = c3Wave11Pcs := by
    simp only [c3Wave11Pcs, blockPcs, BitVec.zero_add, List.cons_append, List.nil_append]
  have hoffAll := bioOffDmemPreserved_trans'' (fun a => by rw [hdm4, hdm3, hdom1 a])
    (by rw [hsh4fl, hsh3fl, hfl2, hsh1fl])
    (bioOffDmemPreserved_trans'' (fun a => by rw [hdm3, hdom1 a]) (by rw [hsh3fl, hfl2, hsh1fl])
      (bioOffDmemPreserved_trans'' (fun a => by rw [hdm2, hdom1 a]) (by rw [hfl2, hsh1fl])
        (bioOffDmemPreserved_trans'' hdom1 hsh1fl hoff1 hoff2) hoff3) hoff4) hoff5
  exact ⟨c5, sh5, ks5, fun clks hlen =>
    coreIoExec_castPcs (hEall clks (by rw [hPcs]; exact hlen)) hPcs,
    hR5, hpc5, hdm5, hsp5, by rw [hsh5f, hsh4f, hsh3f]; exact hf2,
    fun f hf => by rw [hsh5f, hsh4f, hsh3f, hf2o f hf, hsh1f],
    by rw [hsh5e, hsh4e, hsh3e, hev2, hsh1e], by rw [hsh5fl, hsh4fl, hsh3fl, hfl2, hsh1fl],
    fun a => by rw [hdom5 a, hdm4, hdm3, hdom1 a], hoffAll⟩

/-- **Core 3 Wave 13 (`0x0a48`, `.Lc3_done`):** infinite park loop (`JAL x0, 0`) for any `n` cycles.
-/
theorem c3Wave13_park_io {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem) (hpc₀ : ks₀.pc = pc2 1316) (n : Nat) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = n →
        CoreIoExec 3 core₀ shared₀ clks core' shared' [] (List.replicate n (bv32 (2 * 1316)))) ∧
      BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core' shared' ks' ∧
      ks'.pc = pc2 1316 ∧ ks'.data.regs = ks₀.data.regs ∧ ks'.data.dmem = ks₀.data.dmem ∧
      shared'.fifos = shared₀.fifos ∧ shared'.eventBits = shared₀.eventBits ∧
      shared'.filter = shared₀.filter := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, cPark⟩ := c3_main_chks
  exact bioPark_io n hrel₀ hlocal₀ hpc₀ cPark

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23
