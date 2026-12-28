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

Kraken-backed `CoreIoExec 3` wave theorems covering every instruction of `p256_4core_c3.S`
from `_start` (`0x0000`) through Boot (`const_N → x19`, `ev5`, pop `w0, w1, rawK`), Phase 1
(`COMB_RUN_4C` → `Q3`, `ev2`, 32-word `Q3 → x18` in Kahn chunks), Phase 2 (Master mod-`N`
SafeGCD `fg_worker` 20 rounds), Phase 3 (`init_p9`, `ev3`, pop `ZZ ← x16`, push `ZZ[0] → x17`,
Worker mod-`P` SafeGCD `fg_worker` 20 rounds), to `.Lc3_done` park (`0x0a48`).

Imported privately by `Core3Driver.lean` to expose ZERO-Kraken-TCB top-level contracts.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

local macro "rget_simp" : tactic =>
  `(tactic| simp only [RegFile.get_set_same, RegFile.get_set_of_ne, RegFile.get_x0,
    ne_eq, reduceCtorEq, not_false_eq_true, BitVec.zero_add])

private theorem pcAt_eq_c3 {a b : Nat} (h : a = b) : pcAt 0#32 a = pcAt 0#32 b :=
  congrArg (pcAt 0#32) h

/-- Canonical Core 3 stack pointer `sp = 0x1000 - 304 = 0x0ed0`. -/
abbrev c3Sp : BitVec 32 := 0x0ed0#32

theorem c3Sp_aligned : isAligned .W32 c3Sp = true := by decide

theorem c3SlotNe0 : ∀ i : Fin 8, slotAddr c3Sp i ≠ 0#32 := by
  intro i; rcases i with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
    simp only [slotAddr]; decide

/-! ## 1. 2-Byte `C.LWSP x(16+fid), imm(base)` & 8-Word SRAM Copy Loop Helpers -/

private theorem pc_next_even2 {pc : BitVec 32} (hev : pc.getLsbD 0 = false) :
    ((pc &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32 = pc + BitVec.ofNat 32 2 ∧
    (pc + BitVec.ofNat 32 2).getLsbD 0 = false := by
  have h1 : pc &&& ~~~1#32 = pc := and_not_one_eq_self_of_even' hev
  have hmod : pc.toNat % 2 = 0 := by
    simp only [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not] at hev; omega
  have h2 : (pc + BitVec.ofNat 32 2).getLsbD 0 = false := by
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
    have h2 : a.extractLsb' 0 2 = 0#2 := by unfold isAligned at hal; exact beq_iff_eq.mp hal
    have := congrArg BitVec.toNat h2; simp [BitVec.extractLsb'] at this; exact this
  have hr := bioMemAgrees_readBioWords_sep hal4 (by simpa using haFit) hag h1
  have hg := congrArg (fun l => l[0]?) hr
  have hlen1 : 0 < (readBioWords cid sh a ([v] : List (BitVec 32)).length).length := by
    rw [readBioWords_length]; simp
  rw [List.getElem?_eq_getElem hlen1, readBioWords_getElem cid sh a (by simp)] at hg
  simpa only [Nat.mul_zero, BitVec.add_zero, List.getElem?_cons_zero, Option.some.injEq] using hg

private theorem vec4_get_set_ne_c3 {α : Type} (v : Vec4 α) (i j : Fin 4) (x : α) (hne : j ≠ i) :
    (v.set i x).get j = v.get j := by
  rcases i with ⟨a, ha⟩; rcases j with ⟨b, hb⟩
  match a, ha, b, hb with
  | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ | 3, _, 3, _ => exact absurd rfl hne
  | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _
  | 1, _, 0, _ | 1, _, 2, _ | 1, _, 3, _
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 3, _
  | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ => rfl

private theorem step_lwPushFifo2_ex {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {ks : MachineState 32} {h0 : Nat} {fid : FifoId} {base : Reg} {imm : Int64}
    {v : BitVec 32} {es : List (BitVec 32)} {R : Mem 32 → Prop}
    (hrel : BioKrakenRelScratch cid (c23TextBytes cid) 0#32 c sh ks)
    (hpc : ks.pc = pcAt 0#32 (2 * h0))
    (hchk : checkBioInsnAt (c23TextWords cid) h0 2 (.LW (fifoReg fid) ⟨base, .int64 imm⟩) = true)
    (hbase : base.toNat < 16)
    (hmem : ks.data.dmem =⋆ Eq ((UInt32.ofBitVec v).At (ks.data.regs.get base +
      imm.toBitVec.setWidth 32)) ⋆ R)
    (hal : isAligned .W32 (ks.data.regs.get base + imm.toBitVec.setWidth 32) = true)
    (haFit : (ks.data.regs.get base + imm.toBitVec.setWidth 32).toNat + 4 ≤ 0x1000)
    (hent : (sh.fifos.get fid).entries = es) (hlen : es.length < 8) :
    ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = [BitVec.ofNat 32 (2 * h0)].length →
        CoreIoExec cid c sh clks c' sh' [.fifoPush fid v] [BitVec.ofNat 32 (2 * h0)]) ∧
      BioKrakenRelScratch cid (c23TextBytes cid) 0#32 c' sh' ks' ∧
      ks'.pc = pcAt 0#32 (2 * h0 + 2) ∧
      ks'.data = ks.data ∧
      (sh'.fifos.get fid).entries = es ++ [v] ∧
      (∀ f : FifoId, f ≠ fid → sh'.fifos.get f = sh.fifos.get f) ∧
      sh'.eventBits = sh.eventBits ∧
      sh'.filter = sh.filter ∧
      bioOffDmemPreserved cid ks.data.dmem sh sh' := by
  have hpcC := corePc_of_rel_pcAt hrel hpc
  obtain ⟨d, hdec, hwf, hdsz, hdop⟩ := bioDecode_of_checkBioInsnAt hrel hpcC hchk
  have ⟨hnext, hev⟩ := pc_next_even2 hrel.pcEven
  have hnextEq : ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 =
      BitVec.ofNat 32 (2 * h0 + 2) := by rw [hdsz, hnext, hpcC, ← BitVec.ofNat_add]
  have hev' : (BitVec.ofNat 32 (2 * h0 + 2)).getLsbD 0 = false := by
    rw [hpcC, ← BitVec.ofNat_add] at hev; exact hev
  have hbEq : c.regs.get base = ks.data.regs.get base := (hrel.regsEq base hbase).symm
  have hw := bioFifo_writable_of_len_lt8 (by rw [hent]; exact hlen)
  have hvEq : bioReadWord32 cid sh (c.regs.get base + imm.toBitVec.setWidth 32) = v := by
    rw [hbEq]; exact bioReadWord32_of_sep_u32_c3 hrel.memEq hmem hal haFit
  have hE : ∀ clk : BitVec 30, CoreIoExec cid c sh [clk]
      { c with pc := BitVec.ofNat 32 (2 * h0 + 2) }
      { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push v) }
      [.fifoPush fid v] [BitVec.ofNat 32 (2 * h0)] := by
    intro clk
    have h := coreIoExec_lw_pushFifo clk hrel.notTrapped hrel.noPending hdec hwf hdop hbase hw
      (by rw [hbEq]; exact hal)
    dsimp only at h; rwa [hnextEq, hvEq, hpcC] at h
  have hR := bioKrakenRelScratch_update_fifo_pc (fid := fid)
    (f' := (sh.fifos.get fid).push v) hrel hev'
  have hpcAt : pcAt 0#32 (2 * h0 + 2) =
      Int64.ofBitVec ((BitVec.ofNat 32 (2 * h0 + 2)).zeroExtend 64) := by simp [pcAt]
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

private theorem wordsAt_cons_c3 (a w : BitVec 32) (ws : List (BitVec 32)) :
    WordsAt a (w :: ws) = Eq ((UInt32.ofBitVec w).At a) ⋆ WordsAt (a + 4#32) ws := rfl

theorem wordsAt_split_c3 (addr : BitVec 32) (n : Nat) (ws : List (BitVec 32))
    (hle : n ≤ ws.length) (hfit : 4 * ws.length ≤ 2 ^ 32) :
    WordsAt addr ws = WordsAt addr (ws.take n) ⋆
      WordsAt (addr + BitVec.ofNat 32 (4 * n)) (ws.drop n) := by
  have h1 : ws = ws.take n ++ ws.drop n := (List.take_append_drop n ws).symm
  have hlen : (ws.take n).length = n := by rw [List.length_take]; omega
  calc WordsAt addr ws = WordsAt addr (ws.take n ++ ws.drop n) := congrArg (WordsAt addr) h1
    _ = WordsAt addr (ws.take n) ⋆
      WordsAt (addr + BitVec.ofNat 32 (4 * (ws.take n).length)) (ws.drop n) :=
      wordsAt_append addr _ _ (by simp only [List.length_take, List.length_drop]; omega)
    _ = WordsAt addr (ws.take n) ⋆ WordsAt (addr + BitVec.ofNat 32 (4 * n)) (ws.drop n) := by
      rw [hlen]

theorem wordsAt_slots8_eq (base : BitVec 32) (s : Fin 8 → List (BitVec 32))
    (hLen : ∀ i : Fin 8, (s i).length = 8) :
    Slots8 base s =
      WordsAt base (s 0 ++ s 1 ++ s 2 ++ s 3) ⋆
      WordsAt (base + 128#32) (s 4 ++ s 5 ++ s 6 ++ s 7) := by
  have hL0 := hLen 0; have hL1 := hLen 1; have hL2 := hLen 2; have hL3 := hLen 3
  have hL4 := hLen 4; have hL5 := hLen 5; have hL6 := hLen 6; have hL7 := hLen 7
  have h03 : WordsAt base (s 0 ++ s 1 ++ s 2 ++ s 3) =
      WordsAt base (s 0) ⋆ WordsAt (base + 32#32) (s 1) ⋆
      WordsAt (base + 64#32) (s 2) ⋆ WordsAt (base + 96#32) (s 3) := by
    rw [wordsAt_append base (s 0 ++ s 1 ++ s 2) (s 3) (by simp [hL0, hL1, hL2, hL3])]
    rw [wordsAt_append base (s 0 ++ s 1) (s 2) (by simp [hL0, hL1, hL2])]
    rw [wordsAt_append base (s 0) (s 1) (by simp [hL0, hL1])]
    simp only [List.length_append, hL0, hL1, hL2]
  have h47 : WordsAt (base + 128#32) (s 4 ++ s 5 ++ s 6 ++ s 7) =
      WordsAt (base + 128#32) (s 4) ⋆ WordsAt (base + 160#32) (s 5) ⋆
      WordsAt (base + 192#32) (s 6) ⋆ WordsAt (base + 224#32) (s 7) := by
    rw [wordsAt_append (base + 128#32) (s 4 ++ s 5 ++ s 6) (s 7) (by simp [hL4, hL5, hL6, hL7])]
    rw [wordsAt_append (base + 128#32) (s 4 ++ s 5) (s 6) (by simp [hL4, hL5, hL6])]
    rw [wordsAt_append (base + 128#32) (s 4) (s 5) (by simp [hL4, hL5])]
    simp only [List.length_append, hL4, hL5, hL6]
    have ha5 : base + 128#32 + 32#32 = base + 160#32 := by rw [BitVec.add_assoc]; rfl
    have ha6 : base + 128#32 + 64#32 = base + 192#32 := by rw [BitVec.add_assoc]; rfl
    have ha7 : base + 128#32 + 96#32 = base + 224#32 := by rw [BitVec.add_assoc]; rfl
    rw [ha5, ha6, ha7]
  rw [h03, h47]
  unfold Slots8; ac_rfl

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
  have hscrL : scr.length = 5 := by simp [scr, hL]
  have htailL : tail4.length = 4 := by simp [tail4, hL]
  match hscr : scr, hscrL, htail : tail4, htailL with
  | [m0, m1, m2, r0, r1], _, [w0, w1, j, top], _ =>
    let s : Fin 8 → List (BitVec 32) := fun i => (body.drop (8 * i.val)).take 8
    have hbodyL : body.length = 64 := by simp [body, hL]
    have hsL : ∀ i : Fin 8, (s i).length = 8 := by
      intro i; have := i.isLt; simp only [s, List.length_take, List.length_drop, hbodyL]; omega
    have hEqBody : WordsAt c3Sp body = Slots8 c3Sp s := by
      have hbody_split : body = (s 0 ++ s 1 ++ s 2 ++ s 3) ++ (s 4 ++ s 5 ++ s 6 ++ s 7) := by
        have hslice : ∀ k m, (body.drop k).take (8 + m) =
            (body.drop k).take 8 ++ (body.drop (k + 8)).take m := fun k m => by
          rw [List.take_add, List.drop_drop]
        have hb64 : body = (body.drop 0).take 64 := by
          rw [List.drop_zero, List.take_of_length_le
          (by omega)]
        have hs0 : s 0 = (body.drop 0).take 8 := rfl
        have hs1 : s 1 = (body.drop 8).take 8 := rfl
        have hs2 : s 2 = (body.drop 16).take 8 := rfl
        have hs3 : s 3 = (body.drop 24).take 8 := rfl
        have hs4 : s 4 = (body.drop 32).take 8 := rfl
        have hs5 : s 5 = (body.drop 40).take 8 := rfl
        have hs6 : s 6 = (body.drop 48).take 8 := rfl
        have hs7 : s 7 = (body.drop 56).take 8 := rfl
        rw [hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7]
        have h1 : body =
            (body.drop 0).take 8 ++ ((body.drop 8).take 8 ++ ((body.drop 16).take 8 ++
              ((body.drop 24).take 8 ++ ((body.drop 32).take 8 ++ ((body.drop 40).take 8 ++
                ((body.drop 48).take 8 ++ (body.drop 56).take 8)))))) := by
          calc body = (body.drop 0).take 64 := hb64
            _ = (body.drop 0).take 8 ++ (body.drop 8).take 56 := hslice 0 56
            _ = (body.drop 0).take 8 ++ ((body.drop 8).take 8 ++ (body.drop 16).take 48) := by
              rw [hslice 8 48]
            _ = (body.drop 0).take 8 ++ ((body.drop 8).take 8 ++ ((body.drop 16).take 8 ++
              (body.drop 24).take 40)) := by rw [hslice 16 40]
            _ = (body.drop 0).take 8 ++ ((body.drop 8).take 8 ++ ((body.drop 16).take 8 ++
              ((body.drop 24).take 8 ++ (body.drop 32).take 32))) := by rw [hslice 24 32]
            _ = (body.drop 0).take 8 ++ ((body.drop 8).take 8 ++ ((body.drop 16).take 8 ++
              ((body.drop 24).take 8 ++ ((body.drop 32).take 8 ++ (body.drop 40).take 24)))) := by
              rw [hslice 32 24]
            _ = (body.drop 0).take 8 ++ ((body.drop 8).take 8 ++ ((body.drop 16).take 8 ++
              ((body.drop 24).take 8 ++ ((body.drop 32).take 8 ++ ((body.drop 40).take 8 ++
              (body.drop 48).take 16))))) := by rw [hslice 40 16]
            _ = (body.drop 0).take 8 ++ ((body.drop 8).take 8 ++ ((body.drop 16).take 8 ++
              ((body.drop 24).take 8 ++ ((body.drop 32).take 8 ++ ((body.drop 40).take 8 ++
              ((body.drop 48).take 8 ++ (body.drop 56).take 8)))))) := by rw [hslice 48 8]
        exact h1.trans (by simp only [List.append_assoc])
      have h32 : BitVec.ofNat 32 (4 * (s 0 ++ s 1 ++ s 2 ++ s 3).length) = 128#32 := by
        simp only [List.length_append, hsL 0, hsL 1, hsL 2, hsL 3]
      have hA := wordsAt_append c3Sp (s 0 ++ s 1 ++ s 2 ++ s 3) (s 4 ++ s 5 ++ s 6 ++ s 7)
        (by simp [hsL 0, hsL 1, hsL 2, hsL 3, hsL 4, hsL 5, hsL 6, hsL 7])
      rw [hbody_split, wordsAt_slots8_eq c3Sp s hsL, ← h32]; exact hA
    refine ⟨pad3, m0, m1, m2, r0, r1, w0, w1, j, top, s, kBuf,
      by simp [pad3, hL], hsL, by simp [kBuf, hL], ?_⟩
    rw [wordsAt_split_c3 0x0eb0#32 3 stk (by omega) (by omega),
        wordsAt_split_c3 (0x0eb0#32 + BitVec.ofNat 32 (4 * 3)) 5 (stk.drop 3) (by simp [hL])
          (by simp [hL]),
        wordsAt_split_c3 (0x0eb0#32 + BitVec.ofNat 32 (4 * 3) + BitVec.ofNat 32 (4 * 5)) 64
          ((stk.drop 3).drop 5) (by simp [hL]) (by simp [hL]),
        wordsAt_split_c3 (0x0eb0#32 + BitVec.ofNat 32 (4 * 3) + BitVec.ofNat 32 (4 * 5) +
          BitVec.ofNat 32 (4 * 64))
          8 (((stk.drop 3).drop 5).drop 64) (by simp [hL]) (by simp [hL])]
    have hd1 : (stk.drop 3).drop 5 = stk.drop 8 := by rw [List.drop_drop]
    have hd2 : ((stk.drop 3).drop 5).drop 64 = stk.drop 72 := by rw [hd1, List.drop_drop]
    have hd3 : (((stk.drop 3).drop 5).drop 64).drop 8 = stk.drop 80 := by rw [hd2, List.drop_drop]
    rw [hd3, hd2, hd1]
    have hPadEq : stk.take 3 = pad3 := rfl
    have hScrEq : (stk.drop 3).take 5 = [m0, m1, m2, r0, r1] := hscr
    have hBodyEq : (stk.drop 8).take 64 = body := rfl
    have hKEq : (stk.drop 72).take 8 = kBuf := rfl
    have hTailEq : stk.drop 80 = [w0, w1, j, top] := htail
    rw [hPadEq, hScrEq, hBodyEq, hKEq, hTailEq]
    have ha1 : (0x0eb0#32 : BitVec 32) + BitVec.ofNat 32 (4 * 3) = c3Sp - 20#32 := by decide
    have ha2 : (0x0eb0#32 : BitVec 32) + BitVec.ofNat 32 (4 * 3) + BitVec.ofNat 32 (4 * 5) =
      c3Sp := by decide
    have ha3 : (0x0eb0#32 : BitVec 32) + BitVec.ofNat 32 (4 * 3) + BitVec.ofNat 32 (4 * 5) +
        BitVec.ofNat 32 (4 * 64) = c3Sp + 256#32 := by decide
    have ha4 : (0x0eb0#32 : BitVec 32) + BitVec.ofNat 32 (4 * 3) + BitVec.ofNat 32 (4 * 5) +
        BitVec.ofNat 32 (4 * 64) + BitVec.ofNat 32 (4 * 8) = c3Sp + 288#32 := by decide
    rw [ha4, ha3, ha2, ha1, hEqBody]
    have hS : WordsAt (c3Sp - 20#32) [m0, m1, m2, r0, r1] =
        Eq ((UInt32.ofBitVec m0).At (c3Sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m1).At (c3Sp - 16#32)) ⋆
        Eq ((UInt32.ofBitVec m2).At (c3Sp - 12#32)) ⋆ Eq ((UInt32.ofBitVec r0).At (c3Sp - 8#32)) ⋆
        Eq ((UInt32.ofBitVec r1).At (c3Sp - 4#32)) := by
      rw [wordsAt_cons_c3, wordsAt_cons_c3, wordsAt_cons_c3, wordsAt_cons_c3, wordsAt_singleton_c3]
      have hb1 : c3Sp - 20#32 + 4#32 = c3Sp - 16#32 := by decide
      have hb2 : c3Sp - 16#32 + 4#32 = c3Sp - 12#32 := by decide
      have hb3 : c3Sp - 12#32 + 4#32 = c3Sp - 8#32 := by decide
      have hb4 : c3Sp - 8#32 + 4#32 = c3Sp - 4#32 := by decide
      rw [hb1, hb2, hb3, hb4]; simp only [Std.ExtHashMap.sep_assoc]
    have hT : WordsAt (c3Sp + 288#32) [w0, w1, j, top] =
        Eq ((UInt32.ofBitVec w0).At (c3Sp + 288#32)) ⋆
          Eq ((UInt32.ofBitVec w1).At (c3Sp + 292#32)) ⋆
        Eq ((UInt32.ofBitVec j).At (c3Sp + 296#32)) ⋆
          Eq ((UInt32.ofBitVec top).At (c3Sp + 300#32)) := by
      rw [wordsAt_cons_c3, wordsAt_cons_c3, wordsAt_cons_c3, wordsAt_singleton_c3]
      have hb1 : c3Sp + 288#32 + 4#32 = c3Sp + 292#32 := by decide
      have hb2 : c3Sp + 292#32 + 4#32 = c3Sp + 296#32 := by decide
      have hb3 : c3Sp + 296#32 + 4#32 = c3Sp + 300#32 := by decide
      rw [hb1, hb2, hb3]; simp only [Std.ExtHashMap.sep_assoc]
    rw [hS, hT]; ac_rfl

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
    have h32 : BitVec.ofNat 32 (4 * (s 0 ++ s 1 ++ s 2 ++ s 3).length) = 128#32 := by
      simp only [List.length_append, hLen 0, hLen 1, hLen 2, hLen 3]
    have hA := wordsAt_append c3Sp (s 0 ++ s 1 ++ s 2 ++ s 3) (s 4 ++ s 5 ++ s 6 ++ s 7)
      (by simp [hLen 0, hLen 1, hLen 2, hLen 3, hLen 4, hLen 5, hLen 6, hLen 7])
    rw [wordsAt_slots8_eq c3Sp s hLen, ← h32]; exact hA.symm
  let a9 := ws64.take 9
  let g9 := (ws64.drop 9).take 9
  let b9 := (ws64.drop 18).take 9
  let sc9 := (ws64.drop 27).take 9
  let t28 := ws64.drop 36
  have hscL : sc9.length = 9 := by simp [sc9, h64]
  match hsc : sc9, hscL with
  | [u0, v0, q0, r0, rem0, ra0, mode0, d0, ping0], _ =>
    refine ⟨a9, g9, b9, u0, v0, q0, r0, rem0, ra0, mode0, d0, ping0, t28,
      by simp [a9, h64], by simp [g9, h64], by simp [b9, h64], by simp [t28, h64], ?_⟩
    rw [hW64, wordsAt_split_c3 c3Sp 9 ws64 (by omega) (by omega),
        wordsAt_split_c3 (c3Sp + BitVec.ofNat 32 (4 * 9)) 9 (ws64.drop 9) (by simp [h64])
          (by simp [h64]),
        wordsAt_split_c3 (c3Sp + BitVec.ofNat 32 (4 * 9) + BitVec.ofNat 32 (4 * 9)) 9
          ((ws64.drop 9).drop 9) (by simp [h64]) (by simp [h64]),
        wordsAt_split_c3 (c3Sp + BitVec.ofNat 32 (4 * 9) + BitVec.ofNat 32 (4 * 9) +
          BitVec.ofNat 32 (4 * 9)) 9
          (((ws64.drop 9).drop 9).drop 9) (by simp [h64]) (by simp [h64])]
    have hd1 : (ws64.drop 9).drop 9 = ws64.drop 18 := by rw [List.drop_drop]
    have hd2 : ((ws64.drop 9).drop 9).drop 9 = ws64.drop 27 := by rw [hd1, List.drop_drop]
    have hd3 : (((ws64.drop 9).drop 9).drop 9).drop 9 = ws64.drop 36 := by rw [hd2, List.drop_drop]
    rw [hd3, hd2, hd1]
    have h1 : ws64.take 9 = a9 := rfl
    have h2 : (ws64.drop 9).take 9 = g9 := rfl
    have h3 : (ws64.drop 18).take 9 = b9 := rfl
    have h4 : (ws64.drop 27).take 9 = [u0, v0, q0, r0, rem0, ra0, mode0, d0, ping0] := hsc
    have h5 : ws64.drop 36 = t28 := rfl
    rw [h1, h2, h3, h4, h5]
    have ha1 : c3Sp + BitVec.ofNat 32 (4 * 9) = c3Sp + 36#32 := by decide
    have ha2 : c3Sp + BitVec.ofNat 32 (4 * 9) + BitVec.ofNat 32 (4 * 9) = c3Sp + 72#32 := by decide
    have ha3 : c3Sp + BitVec.ofNat 32 (4 * 9) + BitVec.ofNat 32 (4 * 9) + BitVec.ofNat 32 (4 * 9) =
        c3Sp + 108#32 := by decide
    have ha4 : c3Sp + BitVec.ofNat 32 (4 * 9) + BitVec.ofNat 32 (4 * 9) + BitVec.ofNat 32 (4 * 9) +
        BitVec.ofNat 32 (4 * 9) = c3Sp + 144#32 := by decide
    rw [ha4, ha3, ha2, ha1]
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
      rw [wordsAt_cons_c3, wordsAt_cons_c3, wordsAt_cons_c3, wordsAt_cons_c3, wordsAt_cons_c3,
          wordsAt_cons_c3, wordsAt_cons_c3, wordsAt_cons_c3, wordsAt_singleton_c3]
      have hb1 : c3Sp + 108#32 + 4#32 = c3Sp + 112#32 := by decide
      have hb2 : c3Sp + 112#32 + 4#32 = c3Sp + 116#32 := by decide
      have hb3 : c3Sp + 116#32 + 4#32 = c3Sp + 120#32 := by decide
      have hb4 : c3Sp + 120#32 + 4#32 = c3Sp + 124#32 := by decide
      have hb5 : c3Sp + 124#32 + 4#32 = c3Sp + 128#32 := by decide
      have hb6 : c3Sp + 128#32 + 4#32 = c3Sp + 132#32 := by decide
      have hb7 : c3Sp + 132#32 + 4#32 = c3Sp + 136#32 := by decide
      have hb8 : c3Sp + 136#32 + 4#32 = c3Sp + 140#32 := by decide
      rw [hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8]; simp only [Std.ExtHashMap.sep_assoc]
    rw [hSc]; ac_rfl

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
  blockPcs 0#32 (2 * 1292) c3CopyLoopBody ++ [BitVec.ofNat 32 (2 * 1297)]

noncomputable def c3Copy8Pcs : List (BitVec 32) :=
  (List.replicate 8 c3CopyIterPcs).flatten

private theorem c3_main_chks :
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 0) [(4,
      ⟨.LUI .sp (.int64 1)⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 2) [(4,
      ⟨.JAL .x0 (.int64 2396)⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1200) c3BootSetupBody = true ∧
    checkBioInsnAt (c23TextWords 3) 1205 4 (.LW (fifoReg 3) ⟨.a0, .int64 0⟩) = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1207) fifoLoopStepBody = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1209) [(2,
      ⟨.BNE .a2 .x0 (.int64 (-8))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1210) [(4,
      ⟨.ADDI .a0 .x0 (.int64 32)⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1212) [(2,
      ⟨.JAL .ra (.int64 (-216))⟩)] = true ∧
    checkBioInsnAt (c23TextWords 3) 1213 4 (.SW (fifoReg 3) ⟨.sp, .int64 288⟩) = true ∧
    checkBioInsnAt (c23TextWords 3) 1215 4 (.SW (fifoReg 3) ⟨.sp, .int64 292⟩) = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1217)
      [(2, ⟨.ADDI .a0 .sp (.int64 256)⟩), (2, ⟨.ADDI .a2 .x0 (.int64 8)⟩)] = true ∧
    checkBioInsnAt (c23TextWords 3) 1219 4 (.SW (fifoReg 3) ⟨.a0, .int64 0⟩) = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1221) fifoLoopStepBody = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1223) [(2,
      ⟨.BNE .a2 .x0 (.int64 (-8))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1277) [(2,
      ⟨.ADDI .a0 .x0 (.int64 4)⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1278) [(2,
      ⟨.JAL .ra (.int64 (-348))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1279)
      [(2, ⟨.ADD .a0 .x0 .sp⟩), (4, ⟨.ADDI .a2 .x0 (.int64 32)⟩)] = true ∧
    checkBioInsnAt (c23TextWords 3) 1282 4 (.LW (fifoReg 2) ⟨.a0, .int64 0⟩) = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1284) fifoLoopStepBody = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1286) [(2,
      ⟨.BNE .a2 .x0 (.int64 (-8))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1287) [(2,
      ⟨.ADD .a0 .x0 .sp⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1288) [(2,
      ⟨.JAL .ra (.int64 (-596))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1289)
      [(2, ⟨.ADDI .a0 .sp (.int64 256)⟩), (2, ⟨.ADDI .a1 .sp (.int64 36)⟩), (2,
        ⟨.ADDI .a2 .x0 (.int64 8)⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1292) c3CopyLoopBody = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1297) [(2,
      ⟨.BNE .a2 .x0 (.int64 (-10))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1298)
      [(2, ⟨.SW .x0 ⟨.sp, .int64 68⟩⟩), (2, ⟨.ADDI .a0 .x0 (.int64 1)⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1300) [(2,
      ⟨.JAL .ra (.int64 (-384))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1301) [(2,
      ⟨.ADD .a0 .x0 .sp⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1302) [(2,
      ⟨.JAL .ra (.int64 (-656))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1303) [(2,
      ⟨.ADDI .a0 .x0 (.int64 8)⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1304) [(2,
      ⟨.JAL .ra (.int64 (-400))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1305)
      [(2, ⟨.ADDI .a0 .sp (.int64 36)⟩), (2, ⟨.ADDI .a2 .x0 (.int64 8)⟩)] = true ∧
    checkBioInsnAt (c23TextWords 3) 1307 4 (.SW (fifoReg 0) ⟨.a0, .int64 0⟩) = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1309) fifoLoopStepBody = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1311) [(2,
      ⟨.BNE .a2 .x0 (.int64 (-8))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1312) [(2, ⟨.SW .x0 ⟨.sp,
      .int64 68⟩⟩)] = true ∧
    checkBioInsnAt (c23TextWords 3) 1313 2 (.LW (fifoReg 1) ⟨.sp, .int64 36⟩) = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1314) [(2,
      ⟨.ADDI .a0 .x0 (.int64 0)⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1315) [(2,
      ⟨.JAL .ra (.int64 (-414))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1316) [(2,
      ⟨.JAL .x0 (.int64 0)⟩)] = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## 4. Raw `fg_worker` Prologue & 8-Word SRAM Copy Loop -/

private theorem fgWorkerProl_raw_io {sp ra : BitVec 32} {mode : Bool}
    {a9 g9 b9 : List (BitVec 32)} {u0 v0 q0 r0 rem0 ra0 mode0 d0 ping0 dsRa : BitVec 32}
    {R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * 1108))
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
      ks'.pc = pcAt 0#32 (2 * 1116) ∧
      (ks'.data.dmem =⋆ FgFrame sp st₁ ⋆ R) ∧
      ks'.data.regs.get .sp = sp ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 3 ks₀.data.dmem shared₀ shared' := by
  intro st₁
  have cProl : checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1108) fgProlBody =
    true := by
    decide +kernel
  obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, hsp1⟩, hdom1, hoff1⟩ :=
    step_pureSL hrel₀ hlocal₀ hpc₀ cProl (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 1116) ∧ (ms.data.dmem =⋆ FgFrame sp st₁ ⋆ R) ∧
      ms.data.regs.get .sp = sp) (by
      unfold fgProlBody
      refine sl_sw (old := UInt32.ofBitVec ra0)
        (R := WordsAt sp a9 ⋆ WordsAt (sp + 36#32) g9 ⋆ WordsAt (sp + 72#32) b9 ⋆
          Eq ((UInt32.ofBitVec u0).At (sp + 108#32)) ⋆ Eq ((UInt32.ofBitVec v0).At (sp + 112#32)) ⋆
          Eq ((UInt32.ofBitVec q0).At (sp + 116#32)) ⋆ Eq ((UInt32.ofBitVec r0).At (sp + 120#32)) ⋆
          Eq ((UInt32.ofBitVec rem0).At (sp + 124#32)) ⋆
            Eq ((UInt32.ofBitVec mode0).At (sp + 132#32)) ⋆
          Eq ((UInt32.ofBitVec d0).At (sp + 136#32)) ⋆
            Eq ((UInt32.ofBitVec ping0).At (sp + 140#32)) ⋆
          Eq ((UInt32.ofBitVec dsRa).At (sp - 16#32)) ⋆ R)
        (by rw [hsp]; exact (congrFun (by ac_rfl) _).mp hmem)
        (by rw [hsp]; exact isAligned_w32_add hspAl 128 (by decide)) fun d1 hd1 => ?_
      rw [show ks₀.data.regs.get .sp + (128 : Int64).toBitVec.setWidth 32 =
        sp + 128#32 by rw [hsp]; rfl, hra] at hd1
      refine sl_sw (old := UInt32.ofBitVec mode0)
        (R := WordsAt sp a9 ⋆ WordsAt (sp + 36#32) g9 ⋆ WordsAt (sp + 72#32) b9 ⋆
          Eq ((UInt32.ofBitVec u0).At (sp + 108#32)) ⋆ Eq ((UInt32.ofBitVec v0).At (sp + 112#32)) ⋆
          Eq ((UInt32.ofBitVec q0).At (sp + 116#32)) ⋆ Eq ((UInt32.ofBitVec r0).At (sp + 120#32)) ⋆
          Eq ((UInt32.ofBitVec rem0).At (sp + 124#32)) ⋆
            Eq ((UInt32.ofBitVec ra).At (sp + 128#32)) ⋆
          Eq ((UInt32.ofBitVec d0).At (sp + 136#32)) ⋆
            Eq ((UInt32.ofBitVec ping0).At (sp + 140#32)) ⋆
          Eq ((UInt32.ofBitVec dsRa).At (sp - 16#32)) ⋆ R)
        (by rw [hsp]; exact (congrFun (by ac_rfl) _).mp hd1)
        (by rw [hsp]; exact isAligned_w32_add hspAl 132 (by decide)) fun d2 hd2 => ?_
      rw [show ks₀.data.regs.get .sp + (132 : Int64).toBitVec.setWidth 32 =
        sp + 132#32 by rw [hsp]; rfl, ha0] at hd2
      refine sl_sw (old := UInt32.ofBitVec ping0)
        (R := WordsAt sp a9 ⋆ WordsAt (sp + 36#32) g9 ⋆ WordsAt (sp + 72#32) b9 ⋆
          Eq ((UInt32.ofBitVec u0).At (sp + 108#32)) ⋆ Eq ((UInt32.ofBitVec v0).At (sp + 112#32)) ⋆
          Eq ((UInt32.ofBitVec q0).At (sp + 116#32)) ⋆ Eq ((UInt32.ofBitVec r0).At (sp + 120#32)) ⋆
          Eq ((UInt32.ofBitVec rem0).At (sp + 124#32)) ⋆
            Eq ((UInt32.ofBitVec ra).At (sp + 128#32)) ⋆
          Eq ((UInt32.ofBitVec (if mode then 1#32 else 0#32)).At (sp + 132#32)) ⋆
          Eq ((UInt32.ofBitVec d0).At (sp + 136#32)) ⋆
            Eq ((UInt32.ofBitVec dsRa).At (sp - 16#32)) ⋆ R)
        (by rw [hsp]; exact (congrFun (by ac_rfl) _).mp hd2)
        (by rw [hsp]; exact isAligned_w32_add hspAl 140 (by decide)) fun d3 hd3 => ?_
      rw [show ks₀.data.regs.get .sp + (140 : Int64).toBitVec.setWidth 32 =
        sp + 140#32 by rw [hsp]; rfl, RegFile.get_x0] at hd3
      refine sl_addi (v := 0xffffffff#32) (by rget_simp; decide) fun q1 hq1 => ?_
      refine sl_sw (old := UInt32.ofBitVec d0)
        (R := WordsAt sp a9 ⋆ WordsAt (sp + 36#32) g9 ⋆ WordsAt (sp + 72#32) b9 ⋆
          Eq ((UInt32.ofBitVec u0).At (sp + 108#32)) ⋆ Eq ((UInt32.ofBitVec v0).At (sp + 112#32)) ⋆
          Eq ((UInt32.ofBitVec q0).At (sp + 116#32)) ⋆ Eq ((UInt32.ofBitVec r0).At (sp + 120#32)) ⋆
          Eq ((UInt32.ofBitVec rem0).At (sp + 124#32)) ⋆
            Eq ((UInt32.ofBitVec ra).At (sp + 128#32)) ⋆
          Eq ((UInt32.ofBitVec (if mode then 1#32 else 0#32)).At (sp + 132#32)) ⋆
          Eq ((UInt32.ofBitVec 0#32).At (sp + 140#32)) ⋆
            Eq ((UInt32.ofBitVec dsRa).At (sp - 16#32)) ⋆ R)
        (by rw [hq1]; rget_simp; rw [hsp]; exact (congrFun (by ac_rfl) _).mp hd3)
        (by
          rw [hq1]; rget_simp; rw [hsp]; exact isAligned_w32_add hspAl 136
            (by decide)) fun d4 hd4 => ?_
      rw [show q1.get .sp + (136 : Int64).toBitVec.setWidth 32 =
        sp + 136#32 by rw [hq1]; rget_simp; rw [hsp]; rfl,
          show q1.get .a3 = 0xffffffff#32 by rw [hq1]; rget_simp] at hd4
      refine sl_addi (v := 20#32) (by rget_simp; rfl) fun q2 hq2 => ?_
      refine sl_sw (old := UInt32.ofBitVec rem0)
        (R := WordsAt sp a9 ⋆ WordsAt (sp + 36#32) g9 ⋆ WordsAt (sp + 72#32) b9 ⋆
          Eq ((UInt32.ofBitVec u0).At (sp + 108#32)) ⋆ Eq ((UInt32.ofBitVec v0).At (sp + 112#32)) ⋆
          Eq ((UInt32.ofBitVec q0).At (sp + 116#32)) ⋆ Eq ((UInt32.ofBitVec r0).At (sp + 120#32)) ⋆
          Eq ((UInt32.ofBitVec ra).At (sp + 128#32)) ⋆
          Eq ((UInt32.ofBitVec (if mode then 1#32 else 0#32)).At (sp + 132#32)) ⋆
          Eq ((UInt32.ofBitVec 0xffffffff#32).At (sp + 136#32)) ⋆
          Eq ((UInt32.ofBitVec 0#32).At (sp + 140#32)) ⋆
            Eq ((UInt32.ofBitVec dsRa).At (sp - 16#32)) ⋆ R)
        (by rw [hq2, hq1]; rget_simp; rw [hsp]; exact (congrFun (by ac_rfl) _).mp hd4)
        (by
          rw [hq2, hq1]; rget_simp; rw [hsp]; exact isAligned_w32_add hspAl 124
            (by decide)) fun d5 hd5 => ?_
      rw [show q2.get .sp + (124 : Int64).toBitVec.setWidth 32 =
        sp + 124#32 by rw [hq2, hq1]; rget_simp; rw [hsp]; rfl,
          show q2.get .a3 = 20#32 by rw [hq2]; rget_simp] at hd5
      refine sl_addi (v := 0#32) (by rget_simp; rfl) fun q3 hq3 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_c3 rfl,
        by unfold FgFrame; dsimp only [st₁, FgState.modeWord, FgState.pingWord]
           simp only [Bool.false_eq_true, ↓reduceIte]
           exact (congrFun (by ac_rfl) _).mp hd5,
        by rw [hq3, hq2, hq1]; rget_simp; exact hsp⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  exact ⟨c1, sh1, ks1, hE1, hR1, hpc1, hdm1, hsp1, hdom1, hoff1⟩

private theorem c3_copyLoop_io {src dst sp : BitVec 32} {ws olds : List (BitVec 32)} {R : Mem 32 →
  Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * 1292))
    (hsAl : isAligned .W32 src = true) (hdAl : isAligned .W32 dst = true)
    (hne : ws ≠ []) (hEq : olds.length = ws.length) (hLt : ws.length ≤ 8)
    (ha0 : ks₀.data.regs.get .a0 = src) (ha1 : ks₀.data.regs.get .a1 = dst)
    (ha2 : ks₀.data.regs.get .a2 = BitVec.ofNat 32 ws.length)
    (hsp : ks₀.data.regs.get .sp = sp)
    (hmem : ks₀.data.dmem =⋆ WordsAt src ws ⋆ WordsAt dst olds ⋆ R) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30),
        clks.length = ((List.replicate ws.length c3CopyIterPcs).flatten).length →
        CoreIoExec 3 core₀ shared₀ clks core' shared' []
          (List.replicate ws.length c3CopyIterPcs).flatten) ∧
      BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core' shared' ks' ∧
      ks'.pc = pcAt 0#32 (2 * 1298) ∧
      (ks'.data.dmem =⋆ WordsAt src ws ⋆ WordsAt dst ws ⋆ R) ∧
      ks'.data.regs.get .sp = sp ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 3 ks₀.data.dmem shared₀ shared' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, cBody, cBne,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := c3_main_chks
  induction ws generalizing src dst olds R core₀ shared₀ ks₀ with
  | nil => exact absurd rfl hne
  | cons w rest ih =>
    cases olds with
    | nil => simp at hEq
    | cons o os =>
      have h0Eq : ∀ x : BitVec 32, x + (0 : Int64).toBitVec.setWidth 32 = x := fun x =>
        BitVec.add_zero x
      have hDec : BitVec.ofNat 32 (rest.length + 1) + (-1 : Int64).toBitVec.setWidth 32 =
          BitVec.ofNat 32 rest.length := by
        rw [show (-1 : Int64).toBitVec.setWidth 32 = -1#32 from rfl, BitVec.ofNat_add,
          BitVec.add_assoc, show (1#32 : BitVec 32) + -1#32 = 0#32 from rfl, BitVec.add_zero]
      obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, ha0_1, ha1_1, ha2_1, hsp1⟩, hdom1, hoff1⟩ :=
        step_pureSL hrel₀ hlocal₀ hpc₀ cBody (P := fun ms =>
          ms.pc = pcAt 0#32 (2 * 1297) ∧
          (ms.data.dmem =⋆ Eq ((UInt32.ofBitVec w).At src) ⋆ WordsAt (src + 4#32) rest ⋆
            Eq ((UInt32.ofBitVec w).At dst) ⋆ WordsAt (dst + 4#32) os ⋆ R) ∧
          ms.data.regs.get .a0 = src + 4#32 ∧ ms.data.regs.get .a1 = dst + 4#32 ∧
          ms.data.regs.get .a2 = BitVec.ofNat 32 rest.length ∧ ms.data.regs.get .sp = sp) (by
          unfold c3CopyLoopBody
          refine sl_lw (v := w)
            (R := WordsAt (src + 4#32) rest ⋆ Eq ((UInt32.ofBitVec o).At dst) ⋆
              WordsAt (dst + 4#32) os ⋆ R)
            (by rw [ha0, h0Eq]; simp only [WordsAt] at hmem; exact (congrFun (by ac_rfl) _).mp hmem)
            (by rw [ha0, h0Eq]; exact hsAl) fun q1 hq1 => ?_
          refine sl_sw (old := UInt32.ofBitVec o)
            (R := Eq ((UInt32.ofBitVec w).At src) ⋆ WordsAt (src + 4#32) rest ⋆
              WordsAt (dst + 4#32) os ⋆ R)
            (by
              rw [hq1]; rget_simp; rw [ha1, h0Eq]; simp only [WordsAt] at hmem; exact (congrFun
                (by ac_rfl) _).mp hmem)
            (by rw [hq1]; rget_simp; rw [ha1, h0Eq]; exact hdAl) fun d1 hd1 => ?_
          rw [show q1.get .a1 + (0 : Int64).toBitVec.setWidth 32 =
            dst by rw [hq1]; rget_simp; rw [ha1, h0Eq],
              show q1.get .a3 = w by rw [hq1]; rget_simp] at hd1
          refine sl_addi (v := src + 4#32) (by rw [hq1]; rget_simp; rw [ha0]; rfl) fun q2 hq2 => ?_
          refine sl_addi (v := dst + 4#32)
            (by rw [hq2, hq1]; rget_simp; rw [ha1]; rfl) fun q3 hq3 => ?_
          refine sl_addi (v := BitVec.ofNat 32 rest.length)
            (by rw [hq3, hq2, hq1]; rget_simp; rw [ha2]; exact hDec) fun q4 hq4 => ?_
          refine execStraightLineCT_nil ⟨⟨pcAt_eq_c3 rfl, (congrFun (by ac_rfl) _).mp hd1,
            by rw [hq4, hq3, hq2]; rget_simp, by rw [hq4, hq3]; rget_simp,
            by rw [hq4]; rget_simp, by rw [hq4, hq3, hq2, hq1]; rget_simp; exact hsp⟩, ?_⟩
          repeat rw [fetchPcsOfLeak_append]
          simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
      have ⟨_, _, hsh1fl⟩ := coreIoExec_comm_nil hE1
      have hloc1 := bioLocalSramDom_of_iff hlocal₀ hdom1
      obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hd2, _, hoff2⟩ :=
        step_pureBne hR1 hloc1 hpc1 cBne (tgtOff := 2 * 1292) (by decide) (by decide)
      have ⟨_, _, hsh2fl⟩ := coreIoExec_comm_nil hE2
      have hE12 := coreIoExec_chain_nilR hE1 hE2
      cases rest with
      | nil =>
        cases os with
        | cons _ _ => simp at hEq
        | nil =>
          simp only [List.length_nil] at ha2_1
          have hpc2' : ks2.pc = pcAt 0#32 (2 * 1298) := by
            rewrite [hpc2, ha2_1, RegFile.get_x0,
              show ((0#32 : BitVec 32) != 0#32) = false from rfl,
              ite_eq_right Bool.false_ne_true]
            exact pcAt_eq_c3 rfl
          refine ⟨c2, sh2, ks2, fun clks hlen => ?_, hR2, hpc2',
            by rw [congrArg MachineData.dmem hd2]
               rw [wordsAt_cons_c3 src, wordsAt_cons_c3 dst]
               exact (congrFun (by ac_rfl) _).mp hdm1,
            by rw [congrArg MachineData.regs hd2]; exact hsp1,
            fun a => by rw [congrArg MachineData.dmem hd2, hdom1 a],
            bioOffDmemPreserved_trans'' hdom1 hsh1fl hoff1 hoff2⟩
          have hP : blockPcs 0#32 (2 * 1292) c3CopyLoopBody ++ [BitVec.ofNat 32 (2 * 1297)] =
              (List.replicate 1 c3CopyIterPcs).flatten := by simp [c3CopyIterPcs]
          exact coreIoExec_castPcs (hE12 clks (by rw [hP]; exact hlen)) hP
      | cons w' rest' =>
        simp only [List.length_cons] at ha2_1
        have hne0 : BitVec.ofNat 32 (rest'.length + 1) ≠ 0#32 := by
          intro h; have h1 := congrArg BitVec.toNat h
          have hLt' : rest'.length + 1 < 2 ^ 32 := by simp only [List.length_cons] at hLt; omega
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt'] at h1
          omega
        have hpc2' : ks2.pc = pcAt 0#32 (2 * 1292) := by
          rw [hpc2, ha2_1, RegFile.get_x0,
            show (BitVec.ofNat 32 (rest'.length + 1) != 0#32) = true from
            bne_iff_ne.mpr hne0, ite_eq_left rfl]
        have hloc2 : BioLocalSramDom ks2.data.dmem :=
          bioLocalSramDom_of_iff hloc1 (by intro a; rw [congrArg MachineData.dmem hd2])
        obtain ⟨cF, shF, ksF, hEF, hRF, hpcF, hdmF, hspF, hdomF, hoffF⟩ :=
          ih (R := Eq ((UInt32.ofBitVec w).At src) ⋆ Eq ((UInt32.ofBitVec w).At dst) ⋆ R)
            hR2 hloc2 hpc2' (isAligned_w32_add hsAl 4 (by decide)) (isAligned_w32_add hdAl 4
              (by decide))
            (List.cons_ne_nil _ _) (by simp at hEq; exact hEq)
              (by simp only [List.length_cons] at hLt ⊢; omega)
            (by rw [congrArg MachineData.regs hd2]; exact ha0_1)
            (by rw [congrArg MachineData.regs hd2]; exact ha1_1)
            (by rw [congrArg MachineData.regs hd2]; exact ha2_1)
            (by rw [congrArg MachineData.regs hd2]; exact hsp1)
            (by rw [congrArg MachineData.dmem hd2]; exact (congrFun (by ac_rfl) _).mp hdm1)
        have hEall := coreIoExec_chain_nilR hE12 hEF
        have hP : (blockPcs 0#32 (2 * 1292) c3CopyLoopBody ++ [BitVec.ofNat 32 (2 * 1297)]) ++
            (List.replicate (w' :: rest').length c3CopyIterPcs).flatten =
            (List.replicate (w :: w' :: rest').length c3CopyIterPcs).flatten := by
          simp only [List.length_cons, List.replicate_succ, List.flatten_cons, c3CopyIterPcs]
        exact ⟨cF, shF, ksF, fun clks hlen =>
          coreIoExec_castPcs (hEall clks (by rw [hP]; exact hlen)) hP,
          hRF, hpcF,
            by rw [wordsAt_cons_c3 src, wordsAt_cons_c3 dst]; exact (congrFun
                (by ac_rfl) _).mp hdmF, hspF,
          fun a => by rw [hdomF a, congrArg MachineData.dmem hd2, hdom1 a],
          bioOffDmemPreserved_trans'' (fun a => by rw [congrArg MachineData.dmem hd2, hdom1 a])
            (by rw [hsh2fl, hsh1fl]) (bioOffDmemPreserved_trans'' hdom1 hsh1fl hoff1 hoff2) hoffF⟩

/-! ## 5. Core 3 Resumable Wave PC Traces -/

noncomputable def c3Wave0Pcs : List (BitVec 32) :=
  [BitVec.ofNat 32 0, BitVec.ofNat 32 4] ++ blockPcs 0#32 (2 * 1200) c3BootSetupBody ++
    fifoLoopPcs 1205 8

noncomputable def c3Wave1Pcs : List (BitVec 32) :=
  [BitVec.ofNat 32 (2 * 1210), BitVec.ofNat 32 (2 * 1212)] ++ c3WaitEvPcs

noncomputable def c3Wave2Pcs : List (BitVec 32) :=
  [BitVec.ofNat 32 (2 * 1213), BitVec.ofNat 32 (2 * 1215),
   BitVec.ofNat 32 (2 * 1217), BitVec.ofNat 32 (2 * 1218)]

noncomputable def c3Wave5Pcs : List (BitVec 32) :=
  [BitVec.ofNat 32 (2 * 1277), BitVec.ofNat 32 (2 * 1278)] ++ c3WaitEvPcs ++
  [BitVec.ofNat 32 (2 * 1279), BitVec.ofNat 32 (2 * 1280)]

noncomputable def c3Wave7Pcs : List (BitVec 32) :=
  [BitVec.ofNat 32 (2 * 1287), BitVec.ofNat 32 (2 * 1288)] ++ initN9Pcs ++
  [BitVec.ofNat 32 (2 * 1289), BitVec.ofNat 32 (2 * 1290), BitVec.ofNat 32 (2 * 1291)] ++
  c3Copy8Pcs ++
  [BitVec.ofNat 32 (2 * 1298), BitVec.ofNat 32 (2 * 1299), BitVec.ofNat 32 (2 * 1300)] ++ fgProlPcs

noncomputable def c3Wave9Pcs : List (BitVec 32) :=
  [BitVec.ofNat 32 (2 * 1301), BitVec.ofNat 32 (2 * 1302)] ++ initP9Pcs ++
  [BitVec.ofNat 32 (2 * 1303), BitVec.ofNat 32 (2 * 1304)] ++ c3WaitEvPcs ++
  [BitVec.ofNat 32 (2 * 1305), BitVec.ofNat 32 (2 * 1306)]

noncomputable def c3Wave11Pcs : List (BitVec 32) :=
  [BitVec.ofNat 32 (2 * 1312), BitVec.ofNat 32 (2 * 1313),
   BitVec.ofNat 32 (2 * 1314), BitVec.ofNat 32 (2 * 1315)] ++ fgProlPcs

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
      ks'.pc = pcAt 0#32 (2 * 1210) ∧
      ks'.data.regs.get .sp = c3Sp ∧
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
      shared'.eventBits = shared₀.eventBits ∧
      shared'.filter = shared₀.filter ∧
      ImemMatchesImage (shared'.imems.get 3) p256_4core_c3 := by
  obtain ⟨cLui, cJal, cSetup, cLw, cStep, cBne, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := c3_main_chks
  obtain ⟨ks₀, hrel₀, hloc₀, hpc₀, hstkL, hmem₀⟩ := c23_boot_init (cid :=
    3) (Or.inr rfl) hnt hnp hpc him
  simp only [show ((3 : CoreId) = 2) = False by decide, ↓reduceIte] at hmem₀
  obtain ⟨pad3, m0, m1, m2, r0, r1, w0, w1, j, top, s, kBuf, hp3L, hsL, hkL, hstkEq⟩ :=
    c3_stack84_to_slots8 _ hstkL
  rw [hstkEq] at hmem₀
  obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, hsp1⟩, _, hoff1⟩ :=
    step_pureSL hrel₀ hloc₀ hpc₀ cLui (P := fun ms =>
      ms.pc = pcAt 0#32 4 ∧ ms.data.dmem = ks₀.data.dmem ∧ ms.data.regs.get .sp = 0x1000#32) (by
      refine sl_lui (v := 0x1000#32) rfl fun q1 hq1 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_c3 rfl, rfl, by rw [hq1]; rget_simp⟩, ?_⟩
      simp only [fetchPcsOfLeak, blockPcs, List.nil_append])
  have ⟨hsh1f, hsh1e, hsh1fl⟩ := coreIoExec_comm_nil hE1
  have hloc1 : BioLocalSramDom ks1.data.dmem := bioLocalSramDom_of_iff hloc₀ (by intro a; rw [hdm1])
  obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hr2, hdm2, _, hoff2⟩ :=
    step_pureJal hR1 hloc1 hpc1 cJal (tgtOff := 2 * 1200) (by decide) (by decide)
  have ⟨hsh2f, hsh2e, hsh2fl⟩ := coreIoExec_comm_nil hE2
  rw [RegFile.set_x0] at hr2
  have hloc2 : BioLocalSramDom ks2.data.dmem := bioLocalSramDom_of_iff hloc₀
    (by intro a; rw [hdm2, hdm1])
  obtain ⟨c3, sh3, ks3, hE3, hR3, ⟨hpc3, hdm3, hsp3, ha0_3, ha2_3⟩, _, hoff3⟩ :=
    step_pureSL hR2 hloc2 hpc2 cSetup (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 1205) ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs.get .sp = c3Sp ∧ ms.data.regs.get .a0 = 0x0a90#32 ∧
        ms.data.regs.get .a2 = 8#32) (by
      unfold c3BootSetupBody
      refine sl_addi (v := c3Sp) (by rw [hr2, hsp1]; decide) fun q1 hq1 => ?_
      refine sl_lui (v := 0x1000#32) rfl fun q2 hq2 => ?_
      refine sl_addi (v := 0x0a90#32) (by rw [hq2]; rget_simp; decide) fun q3 hq3 => ?_
      refine sl_addi (v := 8#32) (by rget_simp; rfl) fun q4 hq4 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_c3 rfl, hdm2.trans hdm1,
        by rw [hq4, hq3, hq2, hq1]; rget_simp, by rw [hq4, hq3]; rget_simp,
                                                   by rw [hq4]; rget_simp⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨hsh3f, hsh3e, hsh3fl⟩ := coreIoExec_comm_nil hE3
  have hloc3 : BioLocalSramDom ks3.data.dmem := bioLocalSramDom_of_iff hloc₀ (by intro a; rw [hdm3])
  have hRoFocus : Core3Rodata = WordsAt 0x0a90#32 constNWords ⋆
      (HalfwordsAt 0x0a4c#32 (encodeBc bcDblProg) ⋆ HalfwordsAt 0x0a72#32 (encodeBc bcMmaddProg) ⋆
       HalfwordsAt 0x0a8e#32 c3RodataPadHalfwords ⋆ CombTableAt 0x0ab0#32 (c23TblLo 3) ⋆
       CombTableAt 0x0cb0#32 (c23TblHi 3)) := by
    unfold Core3Rodata
    generalize HalfwordsAt 0x0a8e#32 c3RodataPadHalfwords = Ppad
    ac_rfl
  have hmem3 : ks3.data.dmem =⋆ WordsAt 0x0a90#32 constNWords ⋆
      ((HalfwordsAt 0x0a4c#32 (encodeBc bcDblProg) ⋆ HalfwordsAt 0x0a72#32 (encodeBc bcMmaddProg) ⋆
       HalfwordsAt 0x0a8e#32 c3RodataPadHalfwords ⋆ CombTableAt 0x0ab0#32 (c23TblLo 3) ⋆
       CombTableAt 0x0cb0#32 (c23TblHi 3)) ⋆ WordsAt 0x0eb0#32 pad3 ⋆
       Eq ((UInt32.ofBitVec m0).At (c3Sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m1).At (c3Sp - 16#32)) ⋆
       Eq ((UInt32.ofBitVec m2).At (c3Sp - 12#32)) ⋆ Eq ((UInt32.ofBitVec r0).At (c3Sp - 8#32)) ⋆
       Eq ((UInt32.ofBitVec r1).At (c3Sp - 4#32)) ⋆ Slots8 c3Sp s ⋆ WordsAt (c3Sp + 256#32) kBuf ⋆
       Eq ((UInt32.ofBitVec w0).At (c3Sp + 288#32)) ⋆ Eq ((UInt32.ofBitVec w1).At (c3Sp + 292#32)) ⋆
       Eq ((UInt32.ofBitVec j).At (c3Sp + 296#32)) ⋆
         Eq ((UInt32.ofBitVec top).At (c3Sp + 300#32))) := by
    rw [hdm3]; have h := hmem₀; rw [hRoFocus] at h
    simp only [Std.ExtHashMap.sep_assoc] at h ⊢; exact h
  obtain ⟨c4, sh4, ks4, hE4, hR4, hpc4, hdm4, _, _, hsp4, _, hf4, hf4o, hev4, hfl4, hoff4⟩ :=
    bioFifoPushChunk_io (cid := 3) (fid := 3) (h0 := 1205) (rem := 8) (ptr := 0x0a90#32)
      (sp := c3Sp) (ra := ks3.data.regs.get .ra) (ws := constNWords) (es := [])
      hR3 hloc3 hpc3 (by decide) cLw cStep cBne (by decide) (by decide) (by decide) (by decide)
      (by decide) ha0_3 ha2_3 hsp3 rfl hmem3 (by rw [hsh3f, hsh2f, hsh1f]; exact hf3)
  have hEall :=
    coreIoExec_chain_nilL (coreIoExec_chain_nilR (coreIoExec_chain_nilR hE1 hE2) hE3) hE4
  have h0b : blockPcs 0#32 0 [(4, ⟨.LUI .sp (.int64 1)⟩)] = [BitVec.ofNat 32 0] := by
    simp only [blockPcs, BitVec.zero_add]
  have hPcs : ((blockPcs 0#32 0 [(4, ⟨.LUI .sp (.int64 1)⟩)] ++ [BitVec.ofNat 32 4]) ++
      blockPcs 0#32 (2 * 1200) c3BootSetupBody) ++
        fifoLoopPcs 1205 constNWords.length = c3Wave0Pcs := by
    rw [h0b]; simp only [c3Wave0Pcs, show constNWords.length = 8 from rfl, List.cons_append,
      List.nil_append]
  have hIm4 : ImemMatchesImage (sh4.imems.get 3) p256_4core_c3 :=
    imemMatchesImage_of_rel_rodata (cid := 3) (Or.inr rfl) hR4 (by
      simp only [show ((3 : CoreId) = 2) = False by decide, ↓reduceIte]
      rw [hdm4, hdm3]
      have h := hmem₀; simp only [Std.ExtHashMap.sep_assoc] at h; exact h)
  exact ⟨c4, sh4, ks4, pad3, m0, m1, m2, r0, r1, w0, w1, j, top, s, kBuf,
    fun clks hlen => coreIoExec_castPcs (hEall clks (by rw [hPcs]; exact hlen)) hPcs,
    hR4, bioLocalSramDom_of_iff hloc3 (by intro a; rw [hdm4]),
    by rw [hpc4, show ((8 == constNWords.length) : Bool) = true from rfl, ite_eq_left rfl],
    hsp4, hp3L, hsL, hkL, by rw [hdm4, hdm3]; simpa only [Std.ExtHashMap.sep_assoc] using hmem₀,
    by simpa using hf4, fun f hf => by rw [hf4o f hf, hsh3f, hsh2f, hsh1f],
    by rw [hev4, hsh3e, hsh2e, hsh1e], by rw [hfl4, hsh3fl, hsh2fl, hsh1fl], hIm4⟩

/-- **Core 3 Wave 1 (`0x0974 .. 0x097a`):** waits & clears `ev5` (`mask = 32#32`). -/
theorem c3Wave1_waitEv5_io {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * 1210))
    (hsp : ks₀.data.regs.get .sp = c3Sp)
    (hready : (32#32 &&& shared₀.aggregatedEvents) ≠ 0#32) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = c3Wave1Pcs.length →
        CoreIoExec 3 core₀ shared₀ clks core' shared'
          [.evWait 32#32 shared₀.aggregatedEvents, .evClr ((32#32).extractLsb' 0 24)] c3Wave1Pcs) ∧
      BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core' shared' ks' ∧
      ks'.pc = pcAt 0#32 (2 * 1213) ∧
      ks'.data.dmem = ks₀.data.dmem ∧
      ks'.data.regs.get .sp = c3Sp ∧
      shared'.fifos = shared₀.fifos ∧
      shared'.eventBits = shared₀.eventBits &&& ~~~((32#32).extractLsb' 0 24) ∧
      shared'.filter = shared₀.filter ∧
      bioOffDmemPreserved 3 ks₀.data.dmem shared₀ shared' := by
  obtain ⟨_, _, _, _, _, _, cMask, cJal, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := c3_main_chks
  obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, ha0_1, hsp1⟩, _, hoff1⟩ :=
    step_pureSL hrel₀ hlocal₀ hpc₀ cMask (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 1212) ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs.get .a0 = 32#32 ∧ ms.data.regs.get .sp = c3Sp) (by
      refine sl_addi (v := 32#32) (by rget_simp; rfl) fun q1 hq1 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_c3 rfl, rfl, by rw [hq1]; rget_simp,
        by rw [hq1]; rget_simp; exact hsp⟩, ?_⟩
      simp only [fetchPcsOfLeak, blockPcs, List.nil_append])
  have ⟨hsh1f, hsh1e, hsh1fl⟩ := coreIoExec_comm_nil hE1
  have hloc1 : BioLocalSramDom ks1.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdm1])
  obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hr2, hdm2, _, hoff2⟩ :=
    step_pureJal hR1 hloc1 hpc1 cJal (tgtOff := 2 * 1104) (by decide) (by decide)
  have ⟨hsh2f, hsh2e, hsh2fl⟩ := coreIoExec_comm_nil hE2
  have hloc2 : BioLocalSramDom ks2.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdm2, hdm1])
  have hAgg2 : sh2.aggregatedEvents = shared₀.aggregatedEvents := by
    have h1 := (hE1 [0#30] (by simp [blockPcs])).comm_eq
    have h2 := (hE2 [0#30] rfl).comm_eq
    simp only [applyBioIoOps, List.foldl_nil] at h1 h2
    unfold BioSharedState.aggregatedEvents; rw [h2.1, h2.2.1, h2.2.2.1, h1.1, h1.2.1, h1.2.2.1]
  obtain ⟨c3, sh3, ks3, hE3, hR3, hpc3, hdm3, hsp3, _, hf3, hev3, hfl3, hoff3⟩ :=
    c3WaitEv_io (mask := 32#32) (sp := c3Sp) (ra := BitVec.ofNat 32 (2 * 1212) + 2#32)
      hR2 hloc2 hpc2 (by decide) (by rw [hr2]; rget_simp; exact ha0_1)
      (by
        rw [hr2]; rget_simp; exact hsp1) (by rw [hr2]; rget_simp) (Or.inr
          (by rw [hAgg2]; exact hready))
  have hEall := coreIoExec_chain_nilL (coreIoExec_chain_nilR hE1 hE2) hE3
  have h1210 : blockPcs 0#32 (2 * 1210) [(4,
    ⟨.ADDI .a0 .x0 (.int64 32)⟩)] = [BitVec.ofNat 32 (2 * 1210)] := by
    simp only [blockPcs, BitVec.zero_add]
  have hPcs : (blockPcs 0#32 (2 * 1210) [(4, ⟨.ADDI .a0 .x0 (.int64 32)⟩)] ++
      [BitVec.ofNat 32 (2 * 1212)]) ++ c3WaitEvPcs = c3Wave1Pcs := by
    rw [h1210]; simp only [c3Wave1Pcs, List.cons_append, List.nil_append]
  have hoffAll := bioOffDmemPreserved_trans'' (by intro a; rw [hdm2, hdm1]) (by rw [hsh2fl, hsh1fl])
    (bioOffDmemPreserved_trans'' (by intro a; rw [hdm1]) hsh1fl hoff1 hoff2) hoff3
  exact ⟨c3, sh3, ks3, fun clks hlen => by
      have h := coreIoExec_castPcs (hEall clks (by rw [hPcs]; exact hlen)) hPcs
      rwa [hAgg2] at h,
    hR3, by rw [hpc3]; decide, hdm3.trans (hdm2.trans hdm1), hsp3,
    by rw [hf3, hsh2f, hsh1f], by rw [hev3, hsh2e, hsh1e], by rw [hfl3, hsh2fl, hsh1fl], hoffAll⟩

/-- **Core 3 Wave 2 (`0x097a .. 0x0986`):** pops `[w0, w1]` from `x19` (`FIFO3`) into
`288(sp)`/`292(sp)` and sets `a0 := sp + 256, a2 := 8` for `rawK` pop loop. -/
theorem c3Wave2_popW01_io {w0Old w1Old w0 w1 : BitVec 32} {rest3 : List (BitVec 32)} {R : Mem 32 →
  Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * 1213))
    (hsp : ks₀.data.regs.get .sp = c3Sp)
    (hmem : ks₀.data.dmem =⋆ Eq ((UInt32.ofBitVec w0Old).At (c3Sp + 288#32)) ⋆
      Eq ((UInt32.ofBitVec w1Old).At (c3Sp + 292#32)) ⋆ R)
    (hf3 : (shared₀.fifos.get 3).entries = w0 :: w1 :: rest3) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = c3Wave2Pcs.length →
        CoreIoExec 3 core₀ shared₀ clks core' shared' [.fifoPop 3 w0, .fifoPop 3 w1] c3Wave2Pcs) ∧
      BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core' shared' ks' ∧
      ks'.pc = pcAt 0#32 (2 * 1219) ∧
      (ks'.data.dmem =⋆ Eq ((UInt32.ofBitVec w0).At (c3Sp + 288#32)) ⋆
        Eq ((UInt32.ofBitVec w1).At (c3Sp + 292#32)) ⋆ R) ∧
      ks'.data.regs.get .sp = c3Sp ∧
      ks'.data.regs.get .a0 = c3Sp + 256#32 ∧
      ks'.data.regs.get .a2 = 8#32 ∧
      (shared'.fifos.get 3).entries = rest3 ∧
      (∀ f : FifoId, f ≠ 3 → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧
      shared'.filter = shared₀.filter ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 3 ks₀.data.dmem shared₀ shared' := by
  obtain ⟨_, _, _, _, _, _, _, _, cSw0, cSw1, cSetup, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := c3_main_chks
  obtain ⟨c1, sh1, ks1, hE1, hR1, hpc1, hr1, hdm1, hf1, _, hf1o, hev1, hfl1, hdom1, hoff1⟩ :=
    step_swPopFifo_ex (old := w0Old) hrel₀ hlocal₀ hpc₀ (Or.inr rfl) cSw0 (by decide)
      (R := Eq ((UInt32.ofBitVec w1Old).At (c3Sp + 292#32)) ⋆ R)
      (by rw [hsp]; exact (congrFun (by ac_rfl) _).mp hmem)
      (by rw [hsp]; exact isAligned_w32_add c3Sp_aligned 288 (by decide)) hf3
  rw [show ks₀.data.regs.get .sp + (288 : Int64).toBitVec.setWidth 32 =
    c3Sp + 288#32 by rw [hsp]; rfl] at hdm1
  have hloc1 := bioLocalSramDom_of_iff hlocal₀ hdom1
  have hsp1 : ks1.data.regs.get .sp = c3Sp := by rw [hr1]; exact hsp
  obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hr2, hdm2, hf2, _, hf2o, hev2, hfl2, hdom2, hoff2⟩ :=
    step_swPopFifo_ex (old := w1Old) hR1 hloc1 (hpc1.trans (pcAt_eq_c3 rfl)) (Or.inr rfl) cSw1
      (by decide)
      (R := Eq ((UInt32.ofBitVec w0).At (c3Sp + 288#32)) ⋆ R)
      (by rw [hsp1]; exact (congrFun (by ac_rfl) _).mp hdm1)
      (by rw [hsp1]; exact isAligned_w32_add c3Sp_aligned 292 (by decide)) hf1
  rw [show ks1.data.regs.get .sp + (292 : Int64).toBitVec.setWidth 32 =
    c3Sp + 292#32 by rw [hsp1]; rfl] at hdm2
  have hloc2 := bioLocalSramDom_of_iff hloc1 hdom2
  have hsp2 : ks2.data.regs.get .sp = c3Sp := by rw [hr2]; exact hsp1
  obtain ⟨c3, sh3, ks3, hE3, hR3, ⟨hpc3, hdm3, ha0_3, ha2_3, hsp3⟩, _, hoff3⟩ :=
    step_pureSL hR2 hloc2 (hpc2.trans (pcAt_eq_c3 rfl)) cSetup (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 1219) ∧ ms.data.dmem = ks2.data.dmem ∧
      ms.data.regs.get .a0 = c3Sp + 256#32 ∧ ms.data.regs.get .a2 = 8#32 ∧
        ms.data.regs.get .sp = c3Sp) (by
      refine sl_addi (v := c3Sp + 256#32) (by rw [hsp2]; rfl) fun q1 hq1 => ?_
      refine sl_addi (v := 8#32) (by rget_simp; rfl) fun q2 hq2 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_c3 rfl, rfl, by rw [hq2, hq1]; rget_simp,
        by rw [hq2]; rget_simp, by rw [hq2, hq1]; rget_simp; exact hsp2⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨hsh3f, hsh3e, hsh3fl⟩ := coreIoExec_comm_nil hE3
  have hEall := coreIoExec_chain_nilR (coreIoExec_chain hE1 hE2) hE3
  have hPcs : ([BitVec.ofNat 32 (2 * 1213)] ++ [BitVec.ofNat 32 (2 * 1215)]) ++
      blockPcs 0#32 (2 * 1217) [(2, ⟨.ADDI .a0 .sp (.int64 256)⟩), (2,
        ⟨.ADDI .a2 .x0 (.int64 8)⟩)] = c3Wave2Pcs := by
    simp only [c3Wave2Pcs, blockPcs, BitVec.zero_add, List.cons_append, List.nil_append]
  exact ⟨c3, sh3, ks3, fun clks hlen => by
      have h := coreIoExec_castPcs (hEall clks (by rw [hPcs]; exact hlen)) hPcs
      simpa only [List.cons_append, List.nil_append] using h,
    hR3, hpc3, by rw [hdm3]; exact (congrFun (by ac_rfl) _).mp hdm2, hsp3, ha0_3, ha2_3,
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
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * 1219))
    (hAl : isAligned .W32 ptr = true)
    (hne : vs ≠ []) (hEq : olds.length = vs.length) (hrem : vs.length ≤ rem) (hremLt : rem ≤ 8)
    (ha0 : ks₀.data.regs.get .a0 = ptr) (ha2 : ks₀.data.regs.get .a2 = BitVec.ofNat 32 rem)
    (hsp : ks₀.data.regs.get .sp = c3Sp)
    (hmem : ks₀.data.dmem =⋆ WordsAt ptr olds ⋆ R)
    (hf3 : (shared₀.fifos.get 3).entries = vs ++ rest3) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = (fifoLoopPcs 1219 vs.length).length →
        CoreIoExec 3 core₀ shared₀ clks core' shared' (vs.map (.fifoPop 3))
          (fifoLoopPcs 1219 vs.length)) ∧
      BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core' shared' ks' ∧
      ks'.pc = pcAt 0#32 (if rem == vs.length then 2 * 1224 else 2 * 1219) ∧
      (ks'.data.dmem =⋆ WordsAt ptr vs ⋆ R) ∧
      ks'.data.regs.get .a0 = ptr + BitVec.ofNat 32 (4 * vs.length) ∧
      ks'.data.regs.get .a2 = BitVec.ofNat 32 (rem - vs.length) ∧
      ks'.data.regs.get .sp = c3Sp ∧
      (shared'.fifos.get 3).entries = rest3 ∧
      (∀ f : FifoId, f ≠ 3 → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧
      shared'.filter = shared₀.filter ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 3 ks₀.data.dmem shared₀ shared' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, cSw, cStep, cBne, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := c3_main_chks
  obtain ⟨c', sh', ks', hE, hR, hpc', hdm', ha0', ha2', hsp', _, hf', hfo', hev', hfl', hdom',
    hoff'⟩ :=
    bioFifoPopChunk_io (cid := 3) (fid := 3) (h0 := 1219) (rem := rem) (ptr := ptr)
      (sp := c3Sp) (ra := ks₀.data.regs.get .ra) hrel₀ hlocal₀ hpc₀ (by decide) cSw cStep cBne
      hAl hne hEq hrem (by omega) ha0 ha2 hsp rfl hmem hf3
  exact ⟨c', sh', ks', hE, hR, hpc', hdm', ha0', ha2', hsp', hf', hfo', hev', hfl', hdom', hoff'⟩

/-- **Core 3 Wave 5 (`0x09fa .. 0x0a04`):** waits & clears `ev2` (`mask = 4#32`) and sets
`a0 := sp, a2 := 32` for the 32-word `Q3 → x18` push loop. -/
theorem c3Wave5_waitEv2SetupQ3_io {core₀ : BioCoreState} {shared₀ : BioSharedState}
  {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * 1277))
    (hsp : ks₀.data.regs.get .sp = c3Sp)
    (hready : (4#32 &&& shared₀.aggregatedEvents) ≠ 0#32) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = c3Wave5Pcs.length →
        CoreIoExec 3 core₀ shared₀ clks core' shared'
          [.evWait 4#32 shared₀.aggregatedEvents, .evClr ((4#32).extractLsb' 0 24)] c3Wave5Pcs) ∧
      BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core' shared' ks' ∧
      ks'.pc = pcAt 0#32 (2 * 1282) ∧
      ks'.data.dmem = ks₀.data.dmem ∧
      ks'.data.regs.get .sp = c3Sp ∧
      ks'.data.regs.get .a0 = c3Sp ∧
      ks'.data.regs.get .a2 = 32#32 ∧
      shared'.fifos = shared₀.fifos ∧
      shared'.eventBits = shared₀.eventBits &&& ~~~((4#32).extractLsb' 0 24) ∧
      shared'.filter = shared₀.filter ∧
      bioOffDmemPreserved 3 ks₀.data.dmem shared₀ shared' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, cMask, cJal, cSetup, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := c3_main_chks
  obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, ha0_1, hsp1⟩, _, hoff1⟩ :=
    step_pureSL hrel₀ hlocal₀ hpc₀ cMask (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 1278) ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs.get .a0 = 4#32 ∧ ms.data.regs.get .sp = c3Sp) (by
      refine sl_addi (v := 4#32) (by rget_simp; rfl) fun q1 hq1 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_c3 rfl, rfl, by rw [hq1]; rget_simp,
        by rw [hq1]; rget_simp; exact hsp⟩, ?_⟩
      simp only [fetchPcsOfLeak, blockPcs, List.nil_append])
  have ⟨hsh1f, hsh1e, hsh1fl⟩ := coreIoExec_comm_nil hE1
  have hloc1 : BioLocalSramDom ks1.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdm1])
  obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hr2, hdm2, _, hoff2⟩ :=
    step_pureJal hR1 hloc1 hpc1 cJal (tgtOff := 2 * 1104) (by decide) (by decide)
  have ⟨hsh2f, hsh2e, hsh2fl⟩ := coreIoExec_comm_nil hE2
  have hloc2 : BioLocalSramDom ks2.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdm2, hdm1])
  have hAgg2 : sh2.aggregatedEvents = shared₀.aggregatedEvents := by
    have h1 := (hE1 [0#30] (by simp [blockPcs])).comm_eq
    have h2 := (hE2 [0#30] rfl).comm_eq
    simp only [applyBioIoOps, List.foldl_nil] at h1 h2
    unfold BioSharedState.aggregatedEvents; rw [h2.1, h2.2.1, h2.2.2.1, h1.1, h1.2.1, h1.2.2.1]
  obtain ⟨c3, sh3, ks3, hE3, hR3, hpc3, hdm3, hsp3, _, hf3, hev3, hfl3, hoff3⟩ :=
    c3WaitEv_io (mask := 4#32) (sp := c3Sp) (ra := BitVec.ofNat 32 (2 * 1278) + 2#32)
      hR2 hloc2 hpc2 (by decide) (by rw [hr2]; rget_simp; exact ha0_1)
      (by
        rw [hr2]; rget_simp; exact hsp1) (by rw [hr2]; rget_simp) (Or.inr
          (by rw [hAgg2]; exact hready))
  have hloc3 : BioLocalSramDom ks3.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdm3, hdm2, hdm1])
  obtain ⟨c4, sh4, ks4, hE4, hR4, ⟨hpc4, hdm4, ha0_4, ha2_4, hsp4⟩, _, hoff4⟩ :=
    step_pureSL hR3 hloc3 (by rw [hpc3]; decide) cSetup (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 1282) ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs.get .a0 = c3Sp ∧ ms.data.regs.get .a2 = 32#32 ∧ ms.data.regs.get .sp = c3Sp) (by
      refine sl_add (v := c3Sp) (by rget_simp; exact hsp3) fun q1 hq1 => ?_
      refine sl_addi (v := 32#32) (by rget_simp; rfl) fun q2 hq2 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_c3 rfl, hdm3.trans (hdm2.trans hdm1),
        by rw [hq2, hq1]; rget_simp, by rw [hq2]; rget_simp, by rw [hq2,
                                                                 hq1]; rget_simp; exact hsp3⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨hsh4f, hsh4e, hsh4fl⟩ := coreIoExec_comm_nil hE4
  have hEall :=
    coreIoExec_chain_nilR (coreIoExec_chain_nilL (coreIoExec_chain_nilR hE1 hE2) hE3) hE4
  have h1277 : blockPcs 0#32 (2 * 1277) [(2,
    ⟨.ADDI .a0 .x0 (.int64 4)⟩)] = [BitVec.ofNat 32 (2 * 1277)] := by
    simp only [blockPcs, BitVec.zero_add]
  have hPcs : (((blockPcs 0#32 (2 * 1277) [(2, ⟨.ADDI .a0 .x0 (.int64 4)⟩)] ++
      [BitVec.ofNat 32 (2 * 1278)]) ++ c3WaitEvPcs) ++
      blockPcs 0#32 (2 * 1279) [(2, ⟨.ADD .a0 .x0 .sp⟩), (4,
        ⟨.ADDI .a2 .x0 (.int64 32)⟩)]) = c3Wave5Pcs := by
    rw [h1277]; simp only [c3Wave5Pcs, blockPcs, BitVec.zero_add, List.cons_append, List.nil_append]
  have hoffAll := bioOffDmemPreserved_trans'' (by intro a; rw [hdm3, hdm2, hdm1])
    (by rw [hfl3, hsh2fl, hsh1fl])
    (bioOffDmemPreserved_trans'' (by intro a; rw [hdm2, hdm1]) (by rw [hsh2fl, hsh1fl])
      (bioOffDmemPreserved_trans'' (by intro a; rw [hdm1]) hsh1fl hoff1 hoff2) hoff3) hoff4
  exact ⟨c4, sh4, ks4, fun clks hlen => by
      have h := coreIoExec_castPcs (hEall clks (by rw [hPcs]; exact hlen)) hPcs
      rwa [hAgg2] at h,
    hR4, hpc4, hdm4, hsp4, ha0_4, ha2_4, by rw [hsh4f, hf3, hsh2f, hsh1f],
    by rw [hsh4e, hev3, hsh2e, hsh1e], by rw [hsh4fl, hfl3, hsh2fl, hsh1fl], hoffAll⟩

/-- **Core 3 Wave 6 (`0x0a04`, resumable `1 ≤ k ≤ rem ≤ 32`, depth-8 FIFO safe!):**
pushes `k` words of `Q3` to `x18` (`FIFO2`). Call 4× with `k = 8` for bounded depth-8 streaming. -/
theorem c3Wave6_pushQ3Chunk_io {rem : Nat} {ptr : BitVec 32} {ws es2 : List (BitVec 32)}
    {R : Mem 32 → Prop} {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * 1282))
    (hAl : isAligned .W32 ptr = true)
    (hne : ws ≠ []) (hrem : ws.length ≤ rem) (hremLt : rem ≤ 32)
    (hcap : es2.length + ws.length ≤ 8)
    (ha0 : ks₀.data.regs.get .a0 = ptr) (ha2 : ks₀.data.regs.get .a2 = BitVec.ofNat 32 rem)
    (hsp : ks₀.data.regs.get .sp = c3Sp)
    (hmem : ks₀.data.dmem =⋆ WordsAt ptr ws ⋆ R)
    (hf2 : (shared₀.fifos.get 2).entries = es2) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = (fifoLoopPcs 1282 ws.length).length →
        CoreIoExec 3 core₀ shared₀ clks core' shared' (ws.map (.fifoPush 2))
          (fifoLoopPcs 1282 ws.length)) ∧
      BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core' shared' ks' ∧
      ks'.pc = pcAt 0#32 (if rem == ws.length then 2 * 1287 else 2 * 1282) ∧
      ks'.data.dmem = ks₀.data.dmem ∧
      ks'.data.regs.get .a0 = ptr + BitVec.ofNat 32 (4 * ws.length) ∧
      ks'.data.regs.get .a2 = BitVec.ofNat 32 (rem - ws.length) ∧
      ks'.data.regs.get .sp = c3Sp ∧
      (shared'.fifos.get 2).entries = es2 ++ ws ∧
      (∀ f : FifoId, f ≠ 2 → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧
      shared'.filter = shared₀.filter ∧
      bioOffDmemPreserved 3 ks₀.data.dmem shared₀ shared' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, cLw, cStep, cBne,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := c3_main_chks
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
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * 1287))
    (hsp : ks₀.data.regs.get .sp = c3Sp)
    (hkL : rawK.length = 8) (hsL : ∀ i : Fin 8, (s i).length = 8)
    (hmem : ks₀.data.dmem =⋆ Slots8 c3Sp s ⋆ WordsAt (c3Sp + 256#32) rawK ⋆
      Eq ((UInt32.ofBitVec dsRa).At (c3Sp - 16#32)) ⋆ WordsAt 0x0a90#32 constNWords ⋆ R) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32)
      (stN0 : FgState) (tail28 : List (BitVec 32)),
      (∀ clks : List (BitVec 30), clks.length = c3Wave7Pcs.length →
        CoreIoExec 3 core₀ shared₀ clks core' shared' [] c3Wave7Pcs) ∧
      BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core' shared' ks' ∧
      ks'.pc = pcAt 0#32 (2 * 1116) ∧
      stN0.wf ∧ stN0.bufA = n256Words9 ∧ stN0.bufG = rawK ++ [0#32] ∧
      stN0.rem = 20 ∧ stN0.ra = BitVec.ofNat 32 (2 * 1301) ∧ stN0.mode = true ∧
      stN0.delta = 0xffffffff#32 ∧ stN0.ping = false ∧ tail28.length = 28 ∧
      (ks'.data.dmem =⋆ FgFrame c3Sp stN0 ⋆ WordsAt (c3Sp + 144#32) tail28 ⋆
        WordsAt (c3Sp + 256#32) rawK ⋆ WordsAt 0x0a90#32 constNWords ⋆ R) ∧
      ks'.data.regs.get .sp = c3Sp ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 3 ks₀.data.dmem shared₀ shared' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    cMv0, cJalN, cCpPre, _, _, cSw0M, cJalFg, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := c3_main_chks
  obtain ⟨a9, g9, b9, u0, v0, q0, r0, rem0, ra0, mode0, d0, ping0, tail28, ha9L, hg9L, hb9L, ht28L,
    hSl⟩ :=
    c3_slots8_to_rawFg s hsL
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
      ms.pc = pcAt 0#32 (2 * 1288) ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs.get .a0 = c3Sp ∧ ms.data.regs.get .sp = c3Sp) (by
      refine sl_add (v := c3Sp) (by rget_simp; exact hsp) fun q1 hq1 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_c3 rfl, rfl, by rw [hq1]; rget_simp,
        by rw [hq1]; rget_simp; exact hsp⟩, ?_⟩
      simp only [fetchPcsOfLeak, blockPcs, List.nil_append])
  have ⟨_, _, hsh1fl⟩ := coreIoExec_comm_nil hE1
  have hloc1 : BioLocalSramDom ks1.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdm1])
  obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hr2, hdm2, _, hoff2⟩ :=
    step_pureJal hR1 hloc1 hpc1 cJalN (tgtOff := 2 * 990) (by decide) (by decide)
  have ⟨_, _, hsh2fl⟩ := coreIoExec_comm_nil hE2
  have hloc2 : BioLocalSramDom ks2.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdm2, hdm1])
  obtain ⟨c3, sh3, ks3, hE3, hR3, hpc3, hdm3, hsp3, _, hdom3, hoff3⟩ :=
    initN9_io (dst := c3Sp) (sp := c3Sp) (ra := BitVec.ofNat 32 (2 * 1288) + 2#32) (oldWs := a9)
      (R := WordsAt (c3Sp + 36#32) g9 ⋆ WordsAt (c3Sp + 256#32) rawK ⋆ Rsc)
      hR2 hloc2 hpc2 c3Sp_aligned (by decide) ha9L
      (by rw [hr2]; rget_simp; exact ha0_1) (by rw [hr2]; rget_simp; exact hsp1)
      (by
        rw [hr2]; rget_simp)
          (by rw [hdm2, hdm1]; dsimp only [Rsc]; exact (congrFun (by ac_rfl) _).mp hmem)
  have ⟨_, _, hsh3fl⟩ := coreIoExec_comm_nil hE3
  have hloc3 := bioLocalSramDom_of_iff hloc2 hdom3
  obtain ⟨c4, sh4, ks4, hE4, hR4, ⟨hpc4, hdm4, ha0_4, ha1_4, ha2_4, hsp4⟩, _, hoff4⟩ :=
    step_pureSL hR3 hloc3 (by rw [hpc3]; decide) cCpPre (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 1292) ∧ ms.data.dmem = ks3.data.dmem ∧
      ms.data.regs.get .a0 = c3Sp + 256#32 ∧ ms.data.regs.get .a1 = c3Sp + 36#32 ∧
      ms.data.regs.get .a2 = 8#32 ∧ ms.data.regs.get .sp = c3Sp) (by
      refine sl_addi (v := c3Sp + 256#32) (by rw [hsp3]; rfl) fun q1 hq1 => ?_
      refine sl_addi (v := c3Sp + 36#32) (by rw [hq1]; rget_simp; rw [hsp3]; rfl) fun q2 hq2 => ?_
      refine sl_addi (v := 8#32) (by rget_simp; rfl) fun q3 hq3 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_c3 rfl, rfl, by rw [hq3, hq2, hq1]; rget_simp,
        by rw [hq3, hq2]; rget_simp, by rw [hq3]; rget_simp,
        by rw [hq3, hq2, hq1]; rget_simp; exact hsp3⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨_, _, hsh4fl⟩ := coreIoExec_comm_nil hE4
  have hloc4 : BioLocalSramDom ks4.data.dmem := bioLocalSramDom_of_iff hloc3 (by intro a; rw [hdm4])
  have hgSplit : WordsAt (c3Sp + 36#32) g9 = WordsAt (c3Sp + 36#32) (g9.take 8) ⋆
      Eq ((UInt32.ofBitVec (g9.getD 8 0#32)).At (c3Sp + 68#32)) := by
    rw [wordsAt_split_c3 (c3Sp + 36#32) 8 g9 (by omega) (by omega)]
    have hdrop : g9.drop 8 = [g9.getD 8 0#32] := by
      have hL1 : (g9.drop 8).length = 1 := by simp [hg9L]
      match hd : g9.drop 8, hL1 with
      | [x], _ =>
        have hget : g9[8]'(by omega) = x := by
          have := congrArg (fun l => l[0]?) hd
          simp [List.getElem?_drop, List.getElem?_eq_getElem (by omega : 8 < g9.length)] at this
          exact this
        simp [List.getD, List.getElem?_eq_getElem (by omega : 8 < g9.length), hget]
    rw [hdrop,
      show c3Sp + 36#32 + BitVec.ofNat 32 (4 * 8) = c3Sp + 68#32 by decide, wordsAt_singleton_c3]
  obtain ⟨c5, sh5, ks5, hE5, hR5, hpc5, hdm5, hsp5, hdom5, hoff5⟩ :=
    c3_copyLoop_io (src := c3Sp + 256#32) (dst := c3Sp + 36#32) (sp := c3Sp) (ws := rawK)
      (olds := g9.take 8)
      (R := WordsAt c3Sp n256Words9 ⋆ Eq ((UInt32.ofBitVec (g9.getD 8 0#32)).At (c3Sp + 68#32)) ⋆
        WordsAt 0x0a90#32 constNWords ⋆ Rsc)
      hR4 hloc4 hpc4 (isAligned_w32_add c3Sp_aligned 256
        (by decide)) (isAligned_w32_add c3Sp_aligned 36 (by decide))
      (by intro h; rw [h] at hkL; simp at hkL) (by simp [hg9L, hkL]) (by omega)
      ha0_4 ha1_4 (by rw [hkL]; exact ha2_4) hsp4
      (by rw [hdm4]; rw [hgSplit] at hdm3; exact (congrFun (by ac_rfl) _).mp hdm3)
  have ⟨_, _, hsh5fl⟩ := coreIoExec_comm_nil hE5
  have hloc5 := bioLocalSramDom_of_iff hloc4 hdom5
  obtain ⟨c6, sh6, ks6, hE6, hR6, ⟨hpc6, hdm6, ha0_6, hsp6⟩, hdom6, hoff6⟩ :=
    step_pureSL hR5 hloc5 hpc5 cSw0M (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 1300) ∧
      (ms.data.dmem =⋆ WordsAt c3Sp n256Words9 ⋆ WordsAt (c3Sp + 36#32) (rawK ++ [0#32]) ⋆
        WordsAt (c3Sp + 256#32) rawK ⋆ WordsAt 0x0a90#32 constNWords ⋆ Rsc) ∧
      ms.data.regs.get .a0 = 1#32 ∧ ms.data.regs.get .sp = c3Sp) (by
      refine sl_sw (old := UInt32.ofBitVec (g9.getD 8 0#32))
        (R := WordsAt c3Sp n256Words9 ⋆ WordsAt (c3Sp + 36#32) rawK ⋆
          WordsAt (c3Sp + 256#32) rawK ⋆ WordsAt 0x0a90#32 constNWords ⋆ Rsc)
        (by rw [hsp5]; exact (congrFun (by ac_rfl) _).mp hdm5)
        (by rw [hsp5]; exact isAligned_w32_add c3Sp_aligned 68 (by decide)) fun d1 hd1 => ?_
      rw [show ks5.data.regs.get .sp + (68 : Int64).toBitVec.setWidth 32 =
        c3Sp + 68#32 by rw [hsp5]; rfl,
          RegFile.get_x0] at hd1
      refine sl_addi (v := 1#32) (by rget_simp; rfl) fun q1 hq1 => ?_
      have hJoinG : WordsAt (c3Sp + 36#32) (rawK ++ [0#32]) =
          WordsAt (c3Sp + 36#32) rawK ⋆ Eq ((UInt32.ofBitVec 0#32).At (c3Sp + 68#32)) := by
        rw [wordsAt_append (c3Sp + 36#32) rawK [0#32] (by simp [hkL]), hkL,
            show c3Sp + 36#32 + BitVec.ofNat 32 (4 * 8) =
              c3Sp + 68#32 by decide, wordsAt_singleton_c3]
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_c3 rfl,
        by rw [hJoinG]; exact (congrFun (by ac_rfl) _).mp hd1,
        by rw [hq1]; rget_simp, by rw [hq1]; rget_simp; exact hsp5⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨_, _, hsh6fl⟩ := coreIoExec_comm_nil hE6
  have hloc6 := bioLocalSramDom_of_iff hloc5 hdom6
  obtain ⟨c7, sh7, ks7, hE7, hR7, hpc7, hr7, hdm7, _, hoff7⟩ :=
    step_pureJal hR6 hloc6 hpc6 cJalFg (tgtOff := 2 * 1108) (by decide) (by decide)
  have ⟨_, _, hsh7fl⟩ := coreIoExec_comm_nil hE7
  have hloc7 : BioLocalSramDom ks7.data.dmem := bioLocalSramDom_of_iff hloc6 (by intro a; rw [hdm7])
  obtain ⟨c8, sh8, ks8, hE8, hR8, hpc8, hdm8, hsp8, hdom8, hoff8⟩ :=
    fgWorkerProl_raw_io (sp := c3Sp) (ra := BitVec.ofNat 32 (2 * 1301)) (mode := true)
      (a9 := n256Words9) (g9 := rawK ++ [0#32]) (b9 := b9)
      (u0 := u0) (v0 := v0) (q0 := q0) (r0 := r0) (rem0 := rem0) (ra0 := ra0) (mode0 := mode0)
      (d0 := d0) (ping0 := ping0) (dsRa := dsRa)
      (R := WordsAt (c3Sp + 144#32) tail28 ⋆ WordsAt (c3Sp + 256#32) rawK ⋆
        WordsAt 0x0a90#32 constNWords ⋆ R)
      hR7 hloc7 hpc7 c3Sp_aligned (by rw [hr7]; rget_simp; exact hsp6)
      (by rw [hr7]; rget_simp; decide) (by rw [hr7]; rget_simp; exact ha0_6)
      (by rw [hdm7]; dsimp only [Rsc] at hdm6; exact (congrFun (by ac_rfl) _).mp hdm6)
  have hEall :=
    coreIoExec_chain_nilR (coreIoExec_chain_nilR (coreIoExec_chain_nilR (coreIoExec_chain_nilR
    (coreIoExec_chain_nilR (coreIoExec_chain_nilR
      (coreIoExec_chain_nilR hE1 hE2) hE3) hE4) hE5) hE6) hE7) hE8
  have h1287 : blockPcs 0#32 (2 * 1287) [(2, ⟨.ADD .a0 .x0 .sp⟩)] = [BitVec.ofNat 32 (2 * 1287)] :=
    by
    simp only [blockPcs, BitVec.zero_add]
  have hPcs : (((((((blockPcs 0#32 (2 * 1287) [(2, ⟨.ADD .a0 .x0 .sp⟩)] ++
    [BitVec.ofNat 32 (2 * 1288)]) ++
      initN9Pcs) ++ blockPcs 0#32 (2 * 1289)
        [(2, ⟨.ADDI .a0 .sp (.int64 256)⟩), (2, ⟨.ADDI .a1 .sp (.int64 36)⟩), (2,
          ⟨.ADDI .a2 .x0 (.int64 8)⟩)]) ++
      (List.replicate rawK.length c3CopyIterPcs).flatten) ++
      blockPcs 0#32 (2 * 1298) [(2, ⟨.SW .x0 ⟨.sp, .int64 68⟩⟩), (2,
        ⟨.ADDI .a0 .x0 (.int64 1)⟩)]) ++
      [BitVec.ofNat 32 (2 * 1300)]) ++ fgProlPcs) = c3Wave7Pcs := by
    rw [h1287, hkL]; simp only [c3Wave7Pcs, c3Copy8Pcs, blockPcs, BitVec.zero_add,
      List.append_assoc, List.cons_append, List.nil_append]
  have hoffAll : bioOffDmemPreserved 3 ks₀.data.dmem shared₀ sh8 := by
    have htr := fun {dm₁ : Mem 32} {sh₁ sh₂ : BioSharedState}
        (hd : ∀ a, a ∈ dm₁ ↔ a ∈ ks₀.data.dmem) (hf : sh₁.filter = shared₀.filter)
        (h1 : bioOffDmemPreserved 3 ks₀.data.dmem shared₀ sh₁)
        (h2 : bioOffDmemPreserved 3 dm₁ sh₁ sh₂) =>
        bioOffDmemPreserved_trans'' hd hf h1 h2
    have d3 : ∀ a, a ∈ ks3.data.dmem ↔ a ∈ ks₀.data.dmem := fun a => by rw [hdom3 a, hdm2, hdm1]
    have d5 : ∀ a, a ∈ ks5.data.dmem ↔ a ∈ ks₀.data.dmem := fun a => by rw [hdom5 a, hdm4, d3 a]
    have d6 : ∀ a, a ∈ ks6.data.dmem ↔ a ∈ ks₀.data.dmem := fun a => by rw [hdom6 a, d5 a]
    have f2 : sh2.filter = shared₀.filter := by rw [hsh2fl, hsh1fl]
    have f3 : sh3.filter = shared₀.filter := by rw [hsh3fl, f2]
    have f4 : sh4.filter = shared₀.filter := by rw [hsh4fl, f3]
    have f5 : sh5.filter = shared₀.filter := by rw [hsh5fl, f4]
    have f6 : sh6.filter = shared₀.filter := by rw [hsh6fl, f5]
    exact htr (fun a => by rw [hdm7, d6 a]) (by rw [hsh7fl, f6])
      (htr d6 f6 (htr d5 f5 (htr (fun a => by rw [hdm4, d3 a]) f4
        (htr d3 f3 (htr (fun a => by rw [hdm2, hdm1]) f2
          (htr (fun a => by rw [hdm1]) hsh1fl hoff1 hoff2) hoff3) hoff4) hoff5) hoff6) hoff7) hoff8
  exact ⟨c8, sh8, ks8,
    { bufA := n256Words9, bufG := rawK ++ [0#32], bufB := b9, u := u0, v := v0, q := q0, r := r0,
      rem := 20, ra := BitVec.ofNat 32 (2 * 1301), mode := true, delta := 0xffffffff#32,
      ping := false, dsRa := dsRa },
    tail28,
    fun clks hlen => coreIoExec_castPcs (hEall clks (by rw [hPcs]; exact hlen)) hPcs,
    hR8, hpc8, ⟨rfl, by simp [hkL], hb9L⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ht28L,
    (congrFun (by ac_rfl) _).mp hdm8, hsp8,
    fun a => by rw [hdom8 a, hdm7, hdom6 a, hdom5 a, hdm4, hdom3 a, hdm2, hdm1], hoffAll⟩

/-- **Core 3 Wave 9 (`0x0a2a .. 0x0a36`, Phase 3 Mod-`P` init + `ev3` wait):**
runs `init_p9`, waits & clears `ev3` (`mask = 8#32`), and sets `a0 := sp + 36, a2 := 8`. -/
theorem c3Wave9_phase3InitWaitEv3_io {st : FgState} {R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * 1301))
    (hsp : ks₀.data.regs.get .sp = c3Sp) (hstWf : st.wf)
    (hmem : ks₀.data.dmem =⋆ FgFrame c3Sp st ⋆ R)
    (hready : (8#32 &&& shared₀.aggregatedEvents) ≠ 0#32) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = c3Wave9Pcs.length →
        CoreIoExec 3 core₀ shared₀ clks core' shared'
          [.evWait 8#32 shared₀.aggregatedEvents, .evClr ((8#32).extractLsb' 0 24)] c3Wave9Pcs) ∧
      BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core' shared' ks' ∧
      ks'.pc = pcAt 0#32 (2 * 1307) ∧
      (ks'.data.dmem =⋆ FgFrame c3Sp { st with bufA := p256Words9 } ⋆ R) ∧
      ks'.data.regs.get .sp = c3Sp ∧
      ks'.data.regs.get .a0 = c3Sp + 36#32 ∧
      ks'.data.regs.get .a2 = 8#32 ∧
      shared'.fifos = shared₀.fifos ∧
      shared'.eventBits = shared₀.eventBits &&& ~~~((8#32).extractLsb' 0 24) ∧
      shared'.filter = shared₀.filter ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 3 ks₀.data.dmem shared₀ shared' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, cMv0, cJalP, cMask, cJalW, cSetup, _, _, _, _, _, _, _, _⟩ := c3_main_chks
  obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, ha0_1, hsp1⟩, _, hoff1⟩ :=
    step_pureSL hrel₀ hlocal₀ hpc₀ cMv0 (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 1302) ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs.get .a0 = c3Sp ∧ ms.data.regs.get .sp = c3Sp) (by
      refine sl_add (v := c3Sp) (by rget_simp; exact hsp) fun q1 hq1 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_c3 rfl, rfl, by rw [hq1]; rget_simp,
        by rw [hq1]; rget_simp; exact hsp⟩, ?_⟩
      simp only [fetchPcsOfLeak, blockPcs, List.nil_append])
  have ⟨hsh1f, hsh1e, hsh1fl⟩ := coreIoExec_comm_nil hE1
  have hloc1 : BioLocalSramDom ks1.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdm1])
  obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hr2, hdm2, _, hoff2⟩ :=
    step_pureJal hR1 hloc1 hpc1 cJalP (tgtOff := 2 * 974) (by decide) (by decide)
  have ⟨hsh2f, hsh2e, hsh2fl⟩ := coreIoExec_comm_nil hE2
  have hloc2 : BioLocalSramDom ks2.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdm2, hdm1])
  let Rrest := WordsAt (c3Sp + 36#32) st.bufG ⋆ WordsAt (c3Sp + 72#32) st.bufB ⋆
    Eq ((UInt32.ofBitVec st.u).At (c3Sp + 108#32)) ⋆
      Eq ((UInt32.ofBitVec st.v).At (c3Sp + 112#32)) ⋆
    Eq ((UInt32.ofBitVec st.q).At (c3Sp + 116#32)) ⋆
      Eq ((UInt32.ofBitVec st.r).At (c3Sp + 120#32)) ⋆
    Eq ((UInt32.ofBitVec (BitVec.ofNat 32 st.rem)).At (c3Sp + 124#32)) ⋆
    Eq ((UInt32.ofBitVec st.ra).At (c3Sp + 128#32)) ⋆
      Eq ((UInt32.ofBitVec st.modeWord).At (c3Sp + 132#32)) ⋆
    Eq ((UInt32.ofBitVec st.delta).At (c3Sp + 136#32)) ⋆
      Eq ((UInt32.ofBitVec st.pingWord).At (c3Sp + 140#32)) ⋆
    Eq ((UInt32.ofBitVec st.dsRa).At (c3Sp - 16#32)) ⋆ R
  obtain ⟨c3, sh3, ks3, hE3, hR3, hpc3, hdm3, hsp3, _, hdom3, hoff3⟩ :=
    initP9_io (dst := c3Sp) (sp := c3Sp) (ra := BitVec.ofNat 32 (2 * 1302) + 2#32) (oldWs :=
      st.bufA) (R := Rrest)
      hR2 hloc2 hpc2 c3Sp_aligned (by decide) hstWf.1
      (by rw [hr2]; rget_simp; exact ha0_1) (by rw [hr2]; rget_simp; exact hsp1)
      (by rw [hr2]; rget_simp)
      (by
        rw [hdm2, hdm1]; unfold FgFrame at hmem; dsimp only [Rrest]; exact (congrFun
          (by ac_rfl) _).mp hmem)
  have ⟨hsh3f, hsh3e, hsh3fl⟩ := coreIoExec_comm_nil hE3
  have hloc3 := bioLocalSramDom_of_iff hloc2 hdom3
  obtain ⟨c4, sh4, ks4, hE4, hR4, ⟨hpc4, hdm4, ha0_4, hsp4⟩, _, hoff4⟩ :=
    step_pureSL hR3 hloc3 (by rw [hpc3]; decide) cMask (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 1304) ∧ ms.data.dmem = ks3.data.dmem ∧
      ms.data.regs.get .a0 = 8#32 ∧ ms.data.regs.get .sp = c3Sp) (by
      refine sl_addi (v := 8#32) (by rget_simp; rfl) fun q1 hq1 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_c3 rfl, rfl, by rw [hq1]; rget_simp,
        by rw [hq1]; rget_simp; exact hsp3⟩, ?_⟩
      simp only [fetchPcsOfLeak, blockPcs, List.nil_append])
  have ⟨hsh4f, hsh4e, hsh4fl⟩ := coreIoExec_comm_nil hE4
  have hloc4 : BioLocalSramDom ks4.data.dmem := bioLocalSramDom_of_iff hloc3 (by intro a; rw [hdm4])
  obtain ⟨c5, sh5, ks5, hE5, hR5, hpc5, hr5, hdm5, _, hoff5⟩ :=
    step_pureJal hR4 hloc4 hpc4 cJalW (tgtOff := 2 * 1104) (by decide) (by decide)
  have ⟨hsh5f, hsh5e, hsh5fl⟩ := coreIoExec_comm_nil hE5
  have hloc5 : BioLocalSramDom ks5.data.dmem := bioLocalSramDom_of_iff hloc3
    (by intro a; rw [hdm5, hdm4])
  have hE15 :=
    coreIoExec_chain_nilR (coreIoExec_chain_nilR (coreIoExec_chain_nilR
    (coreIoExec_chain_nilR hE1 hE2) hE3) hE4) hE5
  have hAgg5 : sh5.aggregatedEvents = shared₀.aggregatedEvents := by
    have h := (hE15 (List.replicate ((((blockPcs 0#32 (2 * 1301) [(2, ⟨.ADD .a0 .x0 .sp⟩)] ++
      [BitVec.ofNat 32 (2 * 1302)]) ++ initP9Pcs) ++
      blockPcs 0#32 (2 * 1303) [(2, ⟨.ADDI .a0 .x0 (.int64 8)⟩)]) ++
      [BitVec.ofNat 32 (2 * 1304)]).length 0#30) (List.length_replicate)).comm_eq
    simp only [applyBioIoOps, List.foldl_nil] at h
    unfold BioSharedState.aggregatedEvents; rw [h.1, h.2.1, h.2.2.1]
  obtain ⟨c6, sh6, ks6, hE6, hR6, hpc6, hdm6, hsp6, _, hf6, hev6, hfl6, hoff6⟩ :=
    c3WaitEv_io (mask := 8#32) (sp := c3Sp) (ra := BitVec.ofNat 32 (2 * 1304) + 2#32)
      hR5 hloc5 hpc5 (by decide) (by rw [hr5]; rget_simp; exact ha0_4)
      (by
        rw [hr5]; rget_simp; exact hsp4) (by rw [hr5]; rget_simp) (Or.inr
          (by rw [hAgg5]; exact hready))
  have hloc6 : BioLocalSramDom ks6.data.dmem := bioLocalSramDom_of_iff hloc5 (by intro a; rw [hdm6])
  obtain ⟨c7, sh7, ks7, hE7, hR7, ⟨hpc7, hdm7, ha0_7, ha2_7, hsp7⟩, _, hoff7⟩ :=
    step_pureSL hR6 hloc6 (by rw [hpc6]; decide) cSetup (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 1307) ∧ ms.data.dmem = ks3.data.dmem ∧
      ms.data.regs.get .a0 = c3Sp + 36#32 ∧ ms.data.regs.get .a2 = 8#32 ∧
        ms.data.regs.get .sp = c3Sp) (by
      refine sl_addi (v := c3Sp + 36#32) (by rw [hsp6]; rfl) fun q1 hq1 => ?_
      refine sl_addi (v := 8#32) (by rget_simp; rfl) fun q2 hq2 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_c3 rfl, hdm6.trans (hdm5.trans hdm4),
        by rw [hq2, hq1]; rget_simp, by rw [hq2]; rget_simp, by rw [hq2,
                                                                 hq1]; rget_simp; exact hsp6⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨hsh7f, hsh7e, hsh7fl⟩ := coreIoExec_comm_nil hE7
  have hEall := coreIoExec_chain_nilR (coreIoExec_chain_nilL hE15 hE6) hE7
  have h1301 : blockPcs 0#32 (2 * 1301) [(2, ⟨.ADD .a0 .x0 .sp⟩)] = [BitVec.ofNat 32 (2 * 1301)] :=
    by
    simp only [blockPcs, BitVec.zero_add]
  have h1303 : blockPcs 0#32 (2 * 1303) [(2,
    ⟨.ADDI .a0 .x0 (.int64 8)⟩)] = [BitVec.ofNat 32 (2 * 1303)] := by
    simp only [blockPcs, BitVec.zero_add]
  have hPcs : ((((((blockPcs 0#32 (2 * 1301) [(2, ⟨.ADD .a0 .x0 .sp⟩)] ++
    [BitVec.ofNat 32 (2 * 1302)]) ++
      initP9Pcs) ++ blockPcs 0#32 (2 * 1303) [(2, ⟨.ADDI .a0 .x0 (.int64 8)⟩)]) ++
      [BitVec.ofNat 32 (2 * 1304)]) ++ c3WaitEvPcs) ++
      blockPcs 0#32 (2 * 1305) [(2, ⟨.ADDI .a0 .sp (.int64 36)⟩), (2,
        ⟨.ADDI .a2 .x0 (.int64 8)⟩)]) = c3Wave9Pcs := by
    rw [h1301, h1303]; simp only [c3Wave9Pcs, blockPcs, BitVec.zero_add,
      List.append_assoc, List.cons_append, List.nil_append]
  have hoffAll : bioOffDmemPreserved 3 ks₀.data.dmem shared₀ sh7 := by
    have htr := fun {dm₁ : Mem 32} {sh₁ sh₂ : BioSharedState}
        (hd : ∀ a, a ∈ dm₁ ↔ a ∈ ks₀.data.dmem) (hf : sh₁.filter = shared₀.filter)
        (h1 : bioOffDmemPreserved 3 ks₀.data.dmem shared₀ sh₁)
        (h2 : bioOffDmemPreserved 3 dm₁ sh₁ sh₂) =>
        bioOffDmemPreserved_trans'' hd hf h1 h2
    have d3 : ∀ a, a ∈ ks3.data.dmem ↔ a ∈ ks₀.data.dmem := fun a => by rw [hdom3 a, hdm2, hdm1]
    have f2 : sh2.filter = shared₀.filter := by rw [hsh2fl, hsh1fl]
    have f3 : sh3.filter = shared₀.filter := by rw [hsh3fl, f2]
    have f4 : sh4.filter = shared₀.filter := by rw [hsh4fl, f3]
    have f5 : sh5.filter = shared₀.filter := by rw [hsh5fl, f4]
    exact htr (fun a => by rw [hdm6, hdm5, hdm4, d3 a]) (by rw [hfl6, f5])
      (htr (fun a => by rw [hdm5, hdm4, d3 a]) f5
        (htr (fun a => by rw [hdm4, d3 a]) f4
          (htr d3 f3 (htr (fun a => by rw [hdm2, hdm1]) f2
            (htr (fun a => by rw [hdm1]) hsh1fl hoff1 hoff2) hoff3) hoff4) hoff5) hoff6) hoff7
  exact ⟨c7, sh7, ks7, fun clks hlen => by
      have h := coreIoExec_castPcs (hEall clks (by rw [hPcs]; exact hlen)) hPcs
      rwa [hAgg5] at h,
    hR7, hpc7,
    by rw [hdm7]; unfold FgFrame
       have hmEq : ({ st with bufA := p256Words9 } : FgState).modeWord = st.modeWord := rfl
       have hpEq : ({ st with bufA := p256Words9 } : FgState).pingWord = st.pingWord := rfl
       rw [hmEq, hpEq]; dsimp only [Rrest] at hdm3; exact (congrFun (by ac_rfl) _).mp hdm3,
    hsp7, ha0_7, ha2_7,
    by rw [hsh7f, hf6, hsh5f, hsh4f, hsh3f, hsh2f, hsh1f],
    by rw [hsh7e, hev6, hsh5e, hsh4e, hsh3e, hsh2e, hsh1e],
    by rw [hsh7fl, hfl6, hsh5fl, hsh4fl, hsh3fl, hsh2fl, hsh1fl],
    fun a => by rw [hdm7, hdom3 a, hdm2, hdm1], hoffAll⟩

/-- **Core 3 Wave 10 (`0x0a36`, resumable `1 ≤ k ≤ rem ≤ 8`):** pops `k` words of `ZZ` from `x16`.
-/
theorem c3Wave10_popZZChunk_io {rem : Nat} {ptr : BitVec 32} {olds vs rest0 : List (BitVec 32)}
    {R : Mem 32 → Prop} {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * 1307))
    (hAl : isAligned .W32 ptr = true)
    (hne : vs ≠ []) (hEq : olds.length = vs.length) (hrem : vs.length ≤ rem) (hremLt : rem ≤ 8)
    (ha0 : ks₀.data.regs.get .a0 = ptr) (ha2 : ks₀.data.regs.get .a2 = BitVec.ofNat 32 rem)
    (hsp : ks₀.data.regs.get .sp = c3Sp)
    (hmem : ks₀.data.dmem =⋆ WordsAt ptr olds ⋆ R)
    (hf0 : (shared₀.fifos.get 0).entries = vs ++ rest0) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = (fifoLoopPcs 1307 vs.length).length →
        CoreIoExec 3 core₀ shared₀ clks core' shared' (vs.map (.fifoPop 0))
          (fifoLoopPcs 1307 vs.length)) ∧
      BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core' shared' ks' ∧
      ks'.pc = pcAt 0#32 (if rem == vs.length then 2 * 1312 else 2 * 1307) ∧
      (ks'.data.dmem =⋆ WordsAt ptr vs ⋆ R) ∧
      ks'.data.regs.get .a0 = ptr + BitVec.ofNat 32 (4 * vs.length) ∧
      ks'.data.regs.get .a2 = BitVec.ofNat 32 (rem - vs.length) ∧
      ks'.data.regs.get .sp = c3Sp ∧
      (shared'.fifos.get 0).entries = rest0 ∧
      (∀ f : FifoId, f ≠ 0 → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧
      shared'.filter = shared₀.filter ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 3 ks₀.data.dmem shared₀ shared' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, cSw, cStep, cBne, _, _, _, _, _⟩ := c3_main_chks
  obtain ⟨c', sh', ks', hE, hR, hpc', hdm', ha0', ha2', hsp', _, hf', hfo', hev', hfl', hdom',
    hoff'⟩ :=
    bioFifoPopChunk_io (cid := 3) (fid := 0) (h0 := 1307) (rem := rem) (ptr := ptr)
      (sp := c3Sp) (ra := ks₀.data.regs.get .ra) hrel₀ hlocal₀ hpc₀ (by decide) cSw cStep cBne
      hAl hne hEq hrem (by omega) ha0 ha2 hsp rfl hmem hf0
  exact ⟨c', sh', ks', hE, hR, hpc', hdm', ha0', ha2', hsp', hf', hfo', hev', hfl', hdom', hoff'⟩

/-- **Core 3 Wave 11 (`0x0a40 .. 0x0a46 → 0x08b8`, Phase 3 Worker `fg_worker` entry):**
zeros `68(sp)`, pushes `zz.headD 0` to `x17` (`FIFO1`), and runs worker `fg_worker` prologue
(`mode = false`, `ra = 2 * 1316`), landing at `h = 1116` (`0x08b8`). -/
theorem c3Wave11_phase3Prol_io {st : FgState} {zz es1 : List (BitVec 32)} {g8Old : BitVec 32}
    {R : Mem 32 → Prop} {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * 1312))
    (hsp : ks₀.data.regs.get .sp = c3Sp)
    (hzzL : zz.length = 8) (hf1 : (shared₀.fifos.get 1).entries = es1) (hcap1 : es1.length < 8)
    (hmem : ks₀.data.dmem =⋆ WordsAt c3Sp st.bufA ⋆ WordsAt (c3Sp + 36#32) zz ⋆
      Eq ((UInt32.ofBitVec g8Old).At (c3Sp + 68#32)) ⋆ WordsAt (c3Sp + 72#32) st.bufB ⋆
      Eq ((UInt32.ofBitVec st.u).At (c3Sp + 108#32)) ⋆
        Eq ((UInt32.ofBitVec st.v).At (c3Sp + 112#32)) ⋆
      Eq ((UInt32.ofBitVec st.q).At (c3Sp + 116#32)) ⋆
        Eq ((UInt32.ofBitVec st.r).At (c3Sp + 120#32)) ⋆
      Eq ((UInt32.ofBitVec (BitVec.ofNat 32 st.rem)).At (c3Sp + 124#32)) ⋆
      Eq ((UInt32.ofBitVec st.ra).At (c3Sp + 128#32)) ⋆
        Eq ((UInt32.ofBitVec st.modeWord).At (c3Sp + 132#32)) ⋆
      Eq ((UInt32.ofBitVec st.delta).At (c3Sp + 136#32)) ⋆
        Eq ((UInt32.ofBitVec st.pingWord).At (c3Sp + 140#32)) ⋆
      Eq ((UInt32.ofBitVec st.dsRa).At (c3Sp - 16#32)) ⋆ R) :
    let stP0 : FgState :=
      { st with bufG := zz ++ [0#32], rem := 20, ra := BitVec.ofNat 32 (2 * 1316),
                mode := false, delta := 0xffffffff#32, ping := false }
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = c3Wave11Pcs.length →
        CoreIoExec 3 core₀ shared₀ clks core' shared' [.fifoPush 1 (zz.headD 0#32)] c3Wave11Pcs) ∧
      BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core' shared' ks' ∧
      ks'.pc = pcAt 0#32 (2 * 1116) ∧
      (ks'.data.dmem =⋆ FgFrame c3Sp stP0 ⋆ R) ∧
      ks'.data.regs.get .sp = c3Sp ∧
      (shared'.fifos.get 1).entries = es1 ++ [zz.headD 0#32] ∧
      (∀ f : FifoId, f ≠ 1 → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧
      shared'.filter = shared₀.filter ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 3 ks₀.data.dmem shared₀ shared' := by
  intro stP0
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, cSw0, cLw17, cMode0, cJalFg, _⟩ := c3_main_chks
  let stG : FgState := { st with bufG := zz ++ [0#32] }
  have hJoinG : WordsAt (c3Sp + 36#32) (zz ++ [0#32]) =
      WordsAt (c3Sp + 36#32) zz ⋆ Eq ((UInt32.ofBitVec 0#32).At (c3Sp + 68#32)) := by
    rw [wordsAt_append (c3Sp + 36#32) zz [0#32] (by simp [hzzL]), hzzL,
        show c3Sp + 36#32 + BitVec.ofNat 32 (4 * 8) = c3Sp + 68#32 by decide, wordsAt_singleton_c3]
  obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, hsp1⟩, hdom1, hoff1⟩ :=
    step_pureSL hrel₀ hlocal₀ hpc₀ cSw0 (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 1313) ∧ (ms.data.dmem =⋆ FgFrame c3Sp stG ⋆
        R) ∧ ms.data.regs.get .sp = c3Sp) (by
      refine sl_sw (old := UInt32.ofBitVec g8Old)
        (R := WordsAt c3Sp st.bufA ⋆ WordsAt (c3Sp + 36#32) zz ⋆ WordsAt (c3Sp + 72#32) st.bufB ⋆
          Eq ((UInt32.ofBitVec st.u).At (c3Sp + 108#32)) ⋆
            Eq ((UInt32.ofBitVec st.v).At (c3Sp + 112#32)) ⋆
          Eq ((UInt32.ofBitVec st.q).At (c3Sp + 116#32)) ⋆
            Eq ((UInt32.ofBitVec st.r).At (c3Sp + 120#32)) ⋆
          Eq ((UInt32.ofBitVec (BitVec.ofNat 32 st.rem)).At (c3Sp + 124#32)) ⋆
          Eq ((UInt32.ofBitVec st.ra).At (c3Sp + 128#32)) ⋆
            Eq ((UInt32.ofBitVec st.modeWord).At (c3Sp + 132#32)) ⋆
          Eq ((UInt32.ofBitVec st.delta).At (c3Sp + 136#32)) ⋆
            Eq ((UInt32.ofBitVec st.pingWord).At (c3Sp + 140#32)) ⋆
          Eq ((UInt32.ofBitVec st.dsRa).At (c3Sp - 16#32)) ⋆ R)
        (by rw [hsp]; exact (congrFun (by ac_rfl) _).mp hmem)
        (by rw [hsp]; exact isAligned_w32_add c3Sp_aligned 68 (by decide)) fun d1 hd1 => ?_
      rw [show ks₀.data.regs.get .sp + (68 : Int64).toBitVec.setWidth 32 =
        c3Sp + 68#32 by rw [hsp]; rfl,
          RegFile.get_x0] at hd1
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_c3 rfl,
        by unfold FgFrame
           have hmEq : stG.modeWord = st.modeWord := rfl
           have hpEq : stG.pingWord = st.pingWord := rfl
           rw [hmEq, hpEq]; dsimp only [stG]; rw [hJoinG]; exact (congrFun (by ac_rfl) _).mp hd1,
        hsp⟩, ?_⟩
      simp only [fetchPcsOfLeak, blockPcs, List.nil_append])
  have ⟨hsh1f, hsh1e, hsh1fl⟩ := coreIoExec_comm_nil hE1
  have hloc1 := bioLocalSramDom_of_iff hlocal₀ hdom1
  have hZz0 : ∃ Rz, ks1.data.dmem =⋆
      Eq ((UInt32.ofBitVec (zz.headD 0#32)).At (ks1.data.regs.get .sp +
        (36 : Int64).toBitVec.setWidth 32)) ⋆ Rz := by
    cases hzz : zz with
    | nil => rw [hzz] at hzzL; simp at hzzL
    | cons z0 zRest =>
      rw [hsp1]; refine ⟨WordsAt c3Sp st.bufA ⋆ WordsAt (c3Sp + 36#32 + 4#32) (zRest ++ [0#32]) ⋆
        WordsAt (c3Sp + 72#32) st.bufB ⋆
        Eq ((UInt32.ofBitVec st.u).At (c3Sp + 108#32)) ⋆
          Eq ((UInt32.ofBitVec st.v).At (c3Sp + 112#32)) ⋆
        Eq ((UInt32.ofBitVec st.q).At (c3Sp + 116#32)) ⋆
          Eq ((UInt32.ofBitVec st.r).At (c3Sp + 120#32)) ⋆
        Eq ((UInt32.ofBitVec (BitVec.ofNat 32 st.rem)).At (c3Sp + 124#32)) ⋆
        Eq ((UInt32.ofBitVec st.ra).At (c3Sp + 128#32)) ⋆
          Eq ((UInt32.ofBitVec st.modeWord).At (c3Sp + 132#32)) ⋆
        Eq ((UInt32.ofBitVec st.delta).At (c3Sp + 136#32)) ⋆
          Eq ((UInt32.ofBitVec st.pingWord).At (c3Sp + 140#32)) ⋆
        Eq ((UInt32.ofBitVec st.dsRa).At (c3Sp - 16#32)) ⋆ R, ?_⟩
      unfold FgFrame at hdm1
      have hmEq : stG.modeWord = st.modeWord := rfl
      have hpEq : stG.pingWord = st.pingWord := rfl
      rw [hmEq, hpEq] at hdm1
      dsimp only [stG] at hdm1
      rw [hzz, List.cons_append] at hdm1
      simp only [WordsAt, List.headD] at hdm1 ⊢
      exact (congrFun (by ac_rfl) _).mp hdm1
  obtain ⟨Rz, hMzz⟩ := hZz0
  obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hd2, hf2, hf2o, hev2, hfl2, hoff2⟩ :=
    step_lwPushFifo2_ex (v := zz.headD 0#32) hR1 hpc1 cLw17 (by decide) hMzz
      (by rw [hsp1]; exact isAligned_w32_add c3Sp_aligned 36 (by decide))
      (by rw [hsp1]; decide)
      (by rw [hsh1f]; exact hf1) hcap1
  have hdm2 : ks2.data.dmem = ks1.data.dmem := congrArg MachineData.dmem hd2
  have hr2 : ks2.data.regs = ks1.data.regs := congrArg MachineData.regs hd2
  have hloc2 : BioLocalSramDom ks2.data.dmem := bioLocalSramDom_of_iff hloc1 (by intro a; rw [hdm2])
  obtain ⟨c3, sh3, ks3, hE3, hR3, ⟨hpc3, hdm3, ha0_3, hsp3⟩, _, hoff3⟩ :=
    step_pureSL hR2 hloc2 (hpc2.trans (pcAt_eq_c3 rfl)) cMode0 (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 1315) ∧ ms.data.dmem = ks1.data.dmem ∧
      ms.data.regs.get .a0 = 0#32 ∧ ms.data.regs.get .sp = c3Sp) (by
      refine sl_addi (v := 0#32) (by rget_simp; rfl) fun q1 hq1 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_c3 rfl, hdm2,
        by rw [hq1]; rget_simp, by rw [hq1]; rget_simp; rw [hr2]; exact hsp1⟩, ?_⟩
      simp only [fetchPcsOfLeak, blockPcs, List.nil_append])
  have ⟨hsh3f, hsh3e, hsh3fl⟩ := coreIoExec_comm_nil hE3
  have hloc3 : BioLocalSramDom ks3.data.dmem := bioLocalSramDom_of_iff hloc1 (by intro a; rw [hdm3])
  obtain ⟨c4, sh4, ks4, hE4, hR4, hpc4, hr4, hdm4, _, hoff4⟩ :=
    step_pureJal hR3 hloc3 hpc3 cJalFg (tgtOff := 2 * 1108) (by decide) (by decide)
  have ⟨hsh4f, hsh4e, hsh4fl⟩ := coreIoExec_comm_nil hE4
  have hloc4 : BioLocalSramDom ks4.data.dmem := bioLocalSramDom_of_iff hloc1
    (by intro a; rw [hdm4, hdm3])
  obtain ⟨c5, sh5, ks5, hE5, hR5, hpc5, hdm5, hsp5, hdom5, hoff5⟩ :=
    fgWorkerProl_io (sp := c3Sp) (ra := BitVec.ofNat 32 (2 * 1316)) (mode := false) (st₀ :=
      stG) (R := R)
      hR4 hloc4 hpc4 c3Sp_aligned (by rw [hr4]; rget_simp; exact hsp3)
      (by
        rw [hr4]; rget_simp; decide) (by rw [hr4]; rget_simp; exact ha0_3)
          (by rw [hdm4, hdm3]; exact hdm1)
  have ⟨hsh5f, hsh5e, hsh5fl⟩ := coreIoExec_comm_nil hE5
  have hEall := coreIoExec_chain_nilR (coreIoExec_chain_nilR (coreIoExec_chain_nilR
    (coreIoExec_chain_nilL hE1 hE2) hE3) hE4) hE5
  have h1312 : blockPcs 0#32 (2 * 1312) [(2, ⟨.SW .x0 ⟨.sp,
    .int64 68⟩⟩)] = [BitVec.ofNat 32 (2 * 1312)] := by
    simp only [blockPcs, BitVec.zero_add]
  have h1314 : blockPcs 0#32 (2 * 1314) [(2,
    ⟨.ADDI .a0 .x0 (.int64 0)⟩)] = [BitVec.ofNat 32 (2 * 1314)] := by
    simp only [blockPcs, BitVec.zero_add]
  have hPcs : ((((blockPcs 0#32 (2 * 1312) [(2, ⟨.SW .x0 ⟨.sp, .int64 68⟩⟩)] ++
    [BitVec.ofNat 32 (2 * 1313)]) ++
      blockPcs 0#32 (2 * 1314) [(2, ⟨.ADDI .a0 .x0 (.int64 0)⟩)]) ++
        [BitVec.ofNat 32 (2 * 1315)]) ++
      fgProlPcs) = c3Wave11Pcs := by
    rw [h1312, h1314]; simp only [c3Wave11Pcs, List.cons_append, List.nil_append]
  have hoffAll := bioOffDmemPreserved_trans'' (fun a =>
    by rw [hdm4, hdm3, hdom1 a]) (by rw [hsh4fl, hsh3fl, hfl2, hsh1fl])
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
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * 1316)) (n : Nat) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = n →
        CoreIoExec 3 core₀ shared₀ clks core' shared' [] (List.replicate n (BitVec.ofNat 32 (2 *
          1316)))) ∧
      BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core' shared' ks' ∧
      ks'.pc = pcAt 0#32 (2 * 1316) ∧
      ks'.data.regs = ks₀.data.regs ∧
      ks'.data.dmem = ks₀.data.dmem ∧
      shared'.fifos = shared₀.fifos ∧
      shared'.eventBits = shared₀.eventBits ∧
      shared'.filter = shared₀.filter := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, cPark⟩ := c3_main_chks
  exact bioPark_io n hrel₀ hlocal₀ hpc₀ cPark

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23
