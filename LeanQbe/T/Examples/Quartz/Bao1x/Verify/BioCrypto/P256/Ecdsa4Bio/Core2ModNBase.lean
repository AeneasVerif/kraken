/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core23FieldSub
import Kraken.RISCV.Regs
import LeanQbe.T.OpsLemmas

/-!
# Core 2 Mod-N Primitives (`Ecdsa4Bio.Core2ModNBase`)

Verifies the pure RV32IMC Core-2 mod-N subroutines (`c2ModNImg`, `0x05e4..0x0790`, 428 B):
1. `sub8_buf` (`0x05e4`) — 8-limb subtraction with borrow (`feSub8Words`).
2. `csel8` (`0x060c`) — constant-time 8-limb masked select (`keep ? a : b`).
3. `csub_n0` (`0x0628`) & `csub_n` (`0x062a`) — CT reduction mod `n256` (`csubN_spec`).
4. `cneg_n` (`0x0658`) — CT conditional negation mod `n256` (`neg ? n256 - x : x`).
5. `add_mod_n` (`0x0674`) — CT addition mod `n256` (`(x + y) % n256`).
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

/-! ## 1. Core-2 Mod-N Sub-Image (`0x05e4..0x0790`) & `const_N` Rodata Words -/

/-- Exact 107 words (`428 B`) of `[0x05e4, 0x0790)` in `p256_4core_c2`. -/
noncomputable def c2ModNWords : List (BitVec 32) := ((c23ImemWords 2).drop 377).take 107
noncomputable def c2ModNImg : ByteArray := wordsToByteArray c2ModNWords

theorem c2ModNWords_length : c2ModNWords.length = 107 := by
  simp [c2ModNWords, c23ImemWords_length]

/-- Exact 8 little-endian 32-bit words of `P256_N` (`const_N` at `0x0a90` in Core 2 & Core 3). -/
noncomputable def constNWords : List (BitVec 32) :=
  [ 0xfc632551#32, 0xf3b9cac2#32, 0xa7179e84#32, 0xbce6faad#32
  , 0xffffffff#32, 0xffffffff#32, 0x00000000#32, 0xffffffff#32 ]

theorem constNWords_length : constNWords.length = 8 := rfl

theorem evalWords32_constNWords : evalWords32 constNWords = n256 := by decide

theorem c2_constN_matches : ((c23ImemWords 2).drop 676).take 8 = constNWords := by decide +kernel

theorem c3_constN_matches : ((c23ImemWords 3).drop 676).take 8 = constNWords := by decide +kernel

theorem c2ModNImg_subimage_text :
    SubImageAt (wordsToByteArray ((c23ImemWords 2).take 640)) c2ModNImg 0#32 0x05e4#32 :=
  subImageAt_of_wordSlice (w0 := 377) (by simp [c23ImemWords_length])
    (by simp [c2ModNWords_length, c23ImemWords_length])
    (by
      rw [c2ModNWords_length]
      simp [c2ModNWords, List.drop_take, List.take_take])

/-! ## 2. Decoded Instruction Streams for `sub8_buf`, `csel8`, `csub_n`, `cneg_n`, `add_mod_n` -/

noncomputable def sub8InitBody : List (Nat × Instr) :=
  [ (2, ⟨.ADDI .t0 .x0 (.int64 0)⟩), (2, ⟨.ADDI .a5 .x0 (.int64 8)⟩) ]

noncomputable def sub8LoopBody : List (Nat × Instr) :=
  [ (2, ⟨.LW .a3 ⟨.a1, .int64 0⟩⟩), (2, ⟨.LW .a4 ⟨.a2, .int64 0⟩⟩)
  , (4, ⟨.SLTU .s0 .a3 .t0⟩), (4, ⟨.SUB .a3 .a3 .t0⟩)
  , (4, ⟨.SLTU .t0 .a3 .a4⟩), (2, ⟨.SUB .a3 .a3 .a4⟩)
  , (2, ⟨.SW .a3 ⟨.a0, .int64 0⟩⟩), (2, ⟨.ADD .t0 .t0 .s0⟩)
  , (2, ⟨.ADDI .a0 .a0 (.int64 4)⟩), (2, ⟨.ADDI .a1 .a1 (.int64 4)⟩)
  , (2, ⟨.ADDI .a2 .a2 (.int64 4)⟩), (2, ⟨.ADDI .a5 .a5 (.int64 (-1))⟩) ]

noncomputable def csel8LoopBody : List (Nat × Instr) :=
  [ (2, ⟨.LW .a3 ⟨.a0, .int64 0⟩⟩), (2, ⟨.LW .a4 ⟨.a1, .int64 0⟩⟩)
  , (2, ⟨.XOR .a3 .a3 .a4⟩), (4, ⟨.AND .a3 .a3 .t0⟩), (2, ⟨.XOR .a3 .a3 .a4⟩)
  , (2, ⟨.SW .a3 ⟨.a0, .int64 0⟩⟩)
  , (2, ⟨.ADDI .a0 .a0 (.int64 4)⟩), (2, ⟨.ADDI .a1 .a1 (.int64 4)⟩)
  , (2, ⟨.ADDI .a5 .a5 (.int64 (-1))⟩) ]

noncomputable def csubNPreBody : List (Nat × Instr) :=
  [ (2, ⟨.ADDI .sp .sp (.int64 (-48))⟩)
  , (2, ⟨.SW .ra ⟨.sp, .int64 32⟩⟩), (2, ⟨.SW .a0 ⟨.sp, .int64 36⟩⟩), (2, ⟨.SW .a1 ⟨.sp,
    .int64 40⟩⟩)
  , (2, ⟨.ADD .a1 .x0 .a0⟩), (2, ⟨.ADD .a0 .x0 .sp⟩)
  , (2, ⟨.LUI .a2 (.int64 1)⟩), (4, ⟨.ADDI .a2 .a2 (.int64 (-1392))⟩) ]

noncomputable def csubNMidBody : List (Nat × Instr) :=
  [ (2, ⟨.LW .a4 ⟨.sp, .int64 40⟩⟩), (4, ⟨.SUB .t0 .a4 .t0⟩), (4, ⟨.SRAI .t0 .t0 31⟩) ]

noncomputable def csnFin1Body : List (Nat × Instr) :=
  [ (2, ⟨.LW .a0 ⟨.sp, .int64 36⟩⟩), (2, ⟨.ADD .a1 .x0 .sp⟩) ]

noncomputable def csnFin2Body : List (Nat × Instr) :=
  [ (2, ⟨.LW .ra ⟨.sp, .int64 32⟩⟩), (2, ⟨.LW .a0 ⟨.sp, .int64 36⟩⟩), (2,
    ⟨.ADDI .sp .sp (.int64 48)⟩) ]

noncomputable def cnegNPreBody : List (Nat × Instr) :=
  [ (2, ⟨.ADDI .sp .sp (.int64 (-48))⟩)
  , (2, ⟨.SW .ra ⟨.sp, .int64 32⟩⟩), (2, ⟨.SW .a0 ⟨.sp, .int64 36⟩⟩), (2, ⟨.SW .a1 ⟨.sp,
    .int64 40⟩⟩)
  , (2, ⟨.ADD .a2 .x0 .a0⟩), (2, ⟨.ADD .a0 .x0 .sp⟩)
  , (2, ⟨.LUI .a1 (.int64 1)⟩), (4, ⟨.ADDI .a1 .a1 (.int64 (-1392))⟩) ]

noncomputable def cnegNMidBody : List (Nat × Instr) :=
  [ (2, ⟨.LW .t0 ⟨.sp, .int64 40⟩⟩), (4, ⟨.XORI .t0 .t0 (.int64 (-1))⟩) ]

noncomputable def addModNInitBody : List (Nat × Instr) :=
  [ (2, ⟨.ADD .t2 .x0 .a0⟩), (2, ⟨.ADDI .t0 .x0 (.int64 0)⟩), (2, ⟨.ADDI .a5 .x0 (.int64 8)⟩) ]

noncomputable def addModNLoopBody : List (Nat × Instr) :=
  [ (2, ⟨.LW .a3 ⟨.a1, .int64 0⟩⟩), (2, ⟨.LW .a4 ⟨.a2, .int64 0⟩⟩)
  , (2, ⟨.ADD .a4 .a4 .t0⟩), (4, ⟨.SLTU .s0 .a4 .t0⟩)
  , (2, ⟨.ADD .a3 .a3 .a4⟩), (4, ⟨.SLTU .t0 .a3 .a4⟩), (2, ⟨.ADD .t0 .t0 .s0⟩)
  , (4, ⟨.SW .a3 ⟨.t2, .int64 0⟩⟩)
  , (2, ⟨.ADDI .a1 .a1 (.int64 4)⟩), (2, ⟨.ADDI .a2 .a2 (.int64 4)⟩)
  , (2, ⟨.ADDI .t2 .t2 (.int64 4)⟩), (2, ⟨.ADDI .a5 .a5 (.int64 (-1))⟩) ]

theorem c2ModNBase_stream_ok :
    checkHalfInsnStream ((wordsToHalfwords c2ModNWords).drop 0)
      (sub8InitBody ++ sub8LoopBody ++
        [(2, ⟨.BNE .a5 .x0 (.int64 (-30))⟩), (2, ⟨.JALR .x0 .ra (.int64 0)⟩),
         (2, ⟨.ADDI .x0 .x0 (.int64 0)⟩),
         (2, ⟨.ADDI .a5 .x0 (.int64 8)⟩)] ++ csel8LoopBody ++
        [(2, ⟨.BNE .a5 .x0 (.int64 (-20))⟩), (2, ⟨.JALR .x0 .ra (.int64 0)⟩),
         (2, ⟨.ADDI .x0 .x0 (.int64 0)⟩),
         (2, ⟨.ADDI .a1 .x0 (.int64 0)⟩)] ++ csubNPreBody ++
        [(2, ⟨.JAL .ra (.int64 (-88))⟩)] ++ csubNMidBody ++ csnFin1Body ++
        [(2, ⟨.JAL .ra (.int64 (-64))⟩)] ++ csnFin2Body ++
        [(2, ⟨.JALR .x0 .ra (.int64 0)⟩), (2, ⟨.ADDI .x0 .x0 (.int64 0)⟩)] ++
        cnegNPreBody ++ [(2, ⟨.JAL .ra (.int64 (-134))⟩)] ++ cnegNMidBody ++
        [(2, ⟨.JAL .x0 (.int64 (-42))⟩)] ++ addModNInitBody ++ addModNLoopBody ++
        [(2, ⟨.BNE .a5 .x0 (.int64 (-30))⟩), (2, ⟨.ADD .a1 .x0 .t0⟩),
         (2, ⟨.JAL .x0 (.int64 (-114))⟩)]) = true := by decide +kernel

theorem checkHalfInsnStream_append_right {hs : List (BitVec 16)}
    {b1 b2 : List (Nat × Instr)}
    (h : checkHalfInsnStream hs (b1 ++ b2) = true) :
    checkHalfInsnStream (hs.drop (b1.foldl (fun acc p => acc + p.1 / 2) 0)) b2 = true := by
  suffices hgen : ∀ (b1 : List (Nat × Instr)) (hs : List (BitVec 16)) (n : Nat),
      checkHalfInsnStream hs (b1 ++ b2) = true →
      checkHalfInsnStream ((hs.drop (b1.foldl (fun acc p => acc + p.1 / 2) n - n))) b2 = true by
    simpa using hgen b1 hs 0 h
  intro b1
  induction b1 with
  | nil => intro hs n h; simpa using h
  | cons hd rest ih =>
    intro hs n h
    rcases hd with ⟨sz, ins⟩
    cases hs with
    | nil => cases h
    | cons lo tl =>
      have hfold : ∀ (l : List (Nat × Instr)) (a b : Nat),
          l.foldl (fun acc p => acc + p.1 / 2) (a + b) =
            l.foldl (fun acc p => acc + p.1 / 2) a + b := by
        intro l
        induction l with
        | nil => intro a b; rfl
        | cons x xs ihx =>
          intro a b
          simp only [List.foldl_cons]
          have h1 : a + b + x.1 / 2 = (a + x.1 / 2) + b := by omega
          rw [h1, ihx]
      match sz, h with
      | 2, h =>
        simp only [List.cons_append, checkHalfInsnStream, Bool.and_eq_true] at h
        have hstep := ih tl (n + 1) h.2
        have heq : (rest.foldl (fun acc p => acc + p.1 / 2) (n + 1)) - n =
            1 + ((rest.foldl (fun acc p => acc + p.1 / 2) (n + 1)) - (n + 1)) := by
          have := hfold rest 0 (n + 1); simp at this; omega
        simp only [List.foldl_cons]
        rw [show (2 : Nat) / 2 = 1 from rfl, heq, Nat.add_comm 1, ← List.drop_drop]
        simpa using hstep
      | 4, h =>
        cases tl with
        | nil => cases h
        | cons hi tl2 =>
          simp only [List.cons_append, checkHalfInsnStream, Bool.and_eq_true] at h
          have hstep := ih tl2 (n + 2) h.2
          have heq : (rest.foldl (fun acc p => acc + p.1 / 2) (n + 2)) - n =
              2 + ((rest.foldl (fun acc p => acc + p.1 / 2) (n + 2)) - (n + 2)) := by
            have := hfold rest 0 (n + 2); simp at this; omega
          simp only [List.foldl_cons]
          rw [show (4 : Nat) / 2 = 2 from rfl, heq, Nat.add_comm 2, ← List.drop_drop]
          simpa using hstep
      | 0, h | 1, h | 3, h | _ + 5, h => cases h

/-- Zero-cost slice extractor from `c2ModNBase_stream_ok` (ZERO extra `decide +kernel` calls!). -/
theorem c2ModN_slice {h0 : Nat} {pre mid post : List (Nat × Instr)}
    (hall : checkHalfInsnStream ((wordsToHalfwords c2ModNWords).drop 0) (pre ++ mid ++ post) = true)
    (hh0 : pre.foldl (fun acc p => acc + p.1 / 2) 0 = h0) :
    checkHalfInsnStream ((wordsToHalfwords c2ModNWords).drop h0) mid = true := by
  have hr := checkHalfInsnStream_append_right (b1 := pre) (b2 := mid ++ post)
    (by simpa [List.append_assoc] using hall)
  rw [hh0] at hr
  exact checkHalfInsnStream_append_left hr

/-! ## 3. Inductive `sub8_buf` (`0x05e4`) & `csel8` (`0x060c`) CT Specs -/

/-- Constant-time masked selection on a limb list (`keep = true => a`, `false => b`). -/
noncomputable def cselWords (keep : Bool) : List (BitVec 32) → List (BitVec 32) → List (BitVec 32)
  | a :: ar, b :: br => (if keep then a else b) :: cselWords keep ar br
  | _, _ => []

theorem cselWords_eq (keep : Bool) (xs ys : List (BitVec 32)) (h : xs.length = ys.length) :
    cselWords keep xs ys = if keep then xs else ys := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => cases keep <;> rfl | cons _ _ => simp at h
  | cons a ar ih =>
    cases ys with
    | nil => simp at h
    | cons b br =>
      simp only [cselWords, ih br (by simp at h; omega)]
      cases keep <;> rfl

/-- Exact PC-only constant trace of `n` iterations of `sub8LoopBody` + `bne`. -/
noncomputable def sub8LoopPcs : Nat → List (BitVec 32)
  | 0 => []
  | n + 1 =>
    [ 0x05e8#32, 0x05ea#32, 0x05ec#32, 0x05f0#32, 0x05f4#32, 0x05f8#32
    , 0x05fa#32, 0x05fc#32, 0x05fe#32, 0x0600#32, 0x0602#32, 0x0604#32, 0x0606#32 ] ++
    sub8LoopPcs n

/-- Exact PC-only constant trace of `sub8_buf` (`0x05e4`). -/
noncomputable def sub8BufPcs : List (BitVec 32) :=
  [0x05e4#32, 0x05e6#32] ++ sub8LoopPcs 8 ++ [0x0608#32]

/-- Exact PC-only constant trace of `n` iterations of `csel8LoopBody` + `bne`. -/
noncomputable def csel8LoopPcs : Nat → List (BitVec 32)
  | 0 => []
  | n + 1 =>
    [ 0x060e#32, 0x0610#32, 0x0612#32, 0x0614#32, 0x0618#32, 0x061a#32
    , 0x061c#32, 0x061e#32, 0x0620#32, 0x0622#32 ] ++ csel8LoopPcs n

/-- Exact PC-only constant trace of `csel8` (`0x060c`). -/
noncomputable def csel8Pcs : List (BitVec 32) :=
  [0x060c#32] ++ csel8LoopPcs 8 ++ [0x0624#32]

private theorem bv32_ofNat_ne_zero' {k : Nat} (hk1 : 1 ≤ k) (hk2 : k < 2 ^ 32) :
    BitVec.ofNat 32 k ≠ 0#32 := fun h => by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk2] at this
  omega

private theorem bv32_add_neg1_succ (k : Nat) :
    BitVec.ofNat 32 (k + 1) + (-1 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 k := by
  rw [BitVec.ofNat_add, show (-1 : Int64).toBitVec.setWidth 32 = -1#32 from rfl,
      BitVec.add_assoc, show (1#32 : BitVec 32) + -1#32 = 0#32 from rfl, BitVec.add_zero]

/-- **`sub8_buf` (`0x05e4`) Inductive CT & Separation Spec (Disjoint `out`, `a`, `b` in frame
`F`).** -/
private theorem sub8Loop_ct (n : Nat) (hn : 1 ≤ n ∧ n ≤ 8) :
    ∀ {o a b bIn : BitVec 32} {oldWs xs ys : List (BitVec 32)} {F : Mem 32 → Prop},
      isAligned .W32 o = true → isAligned .W32 a = true → isAligned .W32 b = true →
      oldWs.length = n → xs.length = n → ys.length = n →
      ∀ (rf0 : RegFile 32) (dm0 : Mem 32) (csrs0 : CsrFile 32) (tr0 : LeakTrace 32),
      rf0.get .a0 = o → rf0.get .a1 = a → rf0.get .a2 = b →
      rf0.get .a5 = BitVec.ofNat 32 n → rf0.get .t0 = bIn →
      (dm0 =⋆ WordsAt o oldWs ⋆ F) →
      (∃ Rx, F = WordsAt a xs ⋆ Rx) → (∃ Ry, F = WordsAt b ys ⋆ Ry) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c2ModNImg 0x05e4#32)
        (fun st =>
          st.ms.pc = pcAt 0x05e4#32 0x24 ∧
          (st.ms.data.dmem =⋆ WordsAt o (feSub8Words xs ys bIn).1 ⋆ F) ∧
          st.ms.data.regs.get .t0 = (feSub8Words xs ys bIn).2 ∧
          st.ms.data.regs.get .sp = rf0.get .sp ∧
          st.ms.data.regs.get .ra = rf0.get .ra ∧
          fetchPcsOfLeak st.leak = fetchPcsOfLeak tr0 ++ sub8LoopPcs n)
        ⟨⟨⟨rf0, dm0, csrs0⟩, pcAt 0x05e4#32 0x04⟩, tr0⟩ := by
  have hfit : (0x05e4#32 : BitVec 32).toNat + 4 * c2ModNWords.length ≤ 2 ^ 32 := by
    rw [c2ModNWords_length]; decide
  have hloopChk : checkStraightLineBlock Config.rv32imc c2ModNImg 0x05e4#32
      (pcAt 0x05e4#32 0x04) sub8LoopBody = true :=
    checkStraightLineBlock_of_halfStream (h0 := 2) hfit (by decide)
      (c2ModN_slice (pre := sub8InitBody) (mid := sub8LoopBody)
        (by simpa [List.append_assoc] using c2ModNBase_stream_ok) (by decide))
  have hbneFd : fetchDecode Config.rv32imc c2ModNImg 0x05e4#32 (pcAt 0x05e4#32 0x22) =
      some (2, ⟨.BNE .a5 .x0 (.int64 (-30))⟩) :=
    fetchDecode_of_halfStream_single (h0 := 17) hfit (by decide)
      (c2ModN_slice (pre := sub8InitBody ++ sub8LoopBody)
        (mid := [(2, ⟨.BNE .a5 .x0 (.int64 (-30))⟩)])
        (by simpa [List.append_assoc] using c2ModNBase_stream_ok) (by decide))
  induction n with
  | zero => omega
  | succ k ih =>
    intro o a b bIn oldWs xs ys F hoAl haAl hbAl hoL hxL hyL rf0 dm0 csrs0 tr0
      ha0 ha1 ha2 ha5 ht0 hmem ⟨Rx, hRx⟩ ⟨Ry, hRy⟩
    cases oldWs with | nil => simp at hoL | cons w0 wRest =>
    cases xs with | nil => simp at hxL | cons x0 xRest =>
    cases ys with | nil => simp at hyL | cons y0 yRest =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hoL hxL hyL
    dsimp only [WordsAt] at hmem
    have h0Eq : ∀ p : BitVec 32, p + (0 : Int64).toBitVec.setWidth 32 = p := fun p => by
      rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
    have hxM : ∃ R1, dm0 =⋆ Eq ((UInt32.ofBitVec x0).At a) ⋆ R1 := by
      rw [hRx] at hmem; dsimp only [WordsAt] at hmem; exact ⟨_, by ecancel⟩
    have hyM : ∃ R2, dm0 =⋆ Eq ((UInt32.ofBitVec y0).At b) ⋆ R2 := by
      rw [hRy] at hmem; dsimp only [WordsAt] at hmem; exact ⟨_, by ecancel⟩
    obtain ⟨R1, hx0M⟩ := hxM
    obtain ⟨R2, hy0M⟩ := hyM
    obtain ⟨p0, hp0⟩ : ∃ p, feSubLimb x0 y0 bIn = p := ⟨_, rfl⟩
    let b1 : BitVec 32 := if x0.ult bIn then 1#32 else 0#32
    let ab := x0 - bIn
    let b2 : BitVec 32 := if ab.ult y0 then 1#32 else 0#32
    have hp0_1 : ab - y0 = p0.1 := by rw [← hp0]; rfl
    have hp0_2 : b2 + b1 = p0.2 := by rw [← hp0]; rfl
    refine eventually_trans _ _ _ _ (straightLineBlock_sound (cfg := Config.rv32imc) hloopChk
      (Q := fun st =>
        st.ms.pc = pcAt 0x05e4#32 0x22 ∧
        (st.ms.data.dmem =⋆ Eq ((UInt32.ofBitVec p0.1).At o) ⋆ WordsAt (o + 4#32) wRest ⋆ F) ∧
        st.ms.data.regs.get .a0 = o + 4#32 ∧ st.ms.data.regs.get .a1 = a + 4#32 ∧
        st.ms.data.regs.get .a2 = b + 4#32 ∧ st.ms.data.regs.get .a5 = BitVec.ofNat 32 k ∧
        st.ms.data.regs.get .t0 = p0.2 ∧
        st.ms.data.regs.get .sp = rf0.get .sp ∧ st.ms.data.regs.get .ra = rf0.get .ra ∧
        fetchPcsOfLeak st.leak = fetchPcsOfLeak tr0 ++
          [ 0x05e8#32, 0x05ea#32, 0x05ec#32, 0x05f0#32, 0x05f4#32, 0x05f8#32
          , 0x05fa#32, 0x05fc#32, 0x05fe#32, 0x0600#32, 0x0602#32, 0x0604#32 ]) ?_) ?_
    · unfold sub8LoopBody
      refine sl_lw (v := x0) (by rw [ha1, h0Eq]; exact hx0M)
        (by rw [ha1, h0Eq]; exact haAl) fun r1 hr1 => ?_
      refine sl_lw (v := y0) (by rw [hr1]; rget_simp; rw [ha2, h0Eq]; exact hy0M)
        (by rw [hr1]; rget_simp; rw [ha2, h0Eq]; exact hbAl) fun r2 hr2 => ?_
      refine sl_sltu (v := b1) (by rw [hr2, hr1]; rget_simp; rw [ht0]) fun r3 hr3 => ?_
      refine sl_sub (v := ab) (by rw [hr3, hr2, hr1]; rget_simp; rw [ht0]) fun r4 hr4 => ?_
      refine sl_sltu (v := b2) (by rw [hr4, hr3, hr2]; rget_simp; rfl) fun r5 hr5 => ?_
      refine sl_sub (v := p0.1) (by rw [hr5, hr4, hr3, hr2]; rget_simp; exact hp0_1) fun r6 hr6 =>
        ?_
      have ho0 : r6.get .a0 + (0 : Int64).toBitVec.setWidth 32 = o := by
        rw [hr6, hr5, hr4, hr3, hr2, hr1]; rget_simp; rw [ha0, h0Eq]
      refine sl_sw (old := UInt32.ofBitVec w0) (R := WordsAt (o + 4#32) wRest ⋆ F)
        (by rw [ho0]; ecancel) (by rw [ho0]; exact hoAl) fun d1 hd1 => ?_
      rw [ho0, show r6.get .a3 = p0.1 by rw [hr6]; rget_simp] at hd1
      refine sl_add (v := p0.2) (by rw [hr6, hr5, hr4, hr3]; rget_simp; exact hp0_2) fun r7 hr7 =>
        ?_
      have hpr7 : r7.get .a0 = o ∧ r7.get .a1 = a ∧ r7.get .a2 = b ∧
          r7.get .a5 = BitVec.ofNat 32 (k + 1) ∧ r7.get .t0 = p0.2 ∧
          r7.get .sp = rf0.get .sp ∧ r7.get .ra = rf0.get .ra := by
        rw [hr7, hr6, hr5, hr4, hr3, hr2, hr1]; rget_simp
        exact ⟨ha0, ha1, ha2, ha5, trivial, trivial, trivial⟩
      clear hr1 hr2 hr3 hr4 hr5 hr6 hr7
      refine sl_addi (v := o + 4#32) (by rw [hpr7.1]; rfl) fun r8 hr8 => ?_
      refine sl_addi (v := a + 4#32) (by rw [hr8]; rget_simp; rw [hpr7.2.1]; rfl) fun r9 hr9 => ?_
      refine sl_addi (v := b + 4#32)
        (by rw [hr9, hr8]; rget_simp; rw [hpr7.2.2.1]; rfl) fun r10 hr10 => ?_
      refine sl_addi (v := BitVec.ofNat 32 k)
        (by
          rw [hr10, hr9,
            hr8]; rget_simp; rw [hpr7.2.2.2.1]; exact bv32_add_neg1_succ k) fun r11 hr11 => ?_
      refine execStraightLineCT_nil ⟨rfl, (by ecancel),
        (by rw [hr11, hr10, hr9, hr8]; rget_simp),
        (by rw [hr11, hr10, hr9]; rget_simp),
        (by rw [hr11, hr10]; rget_simp),
        (by rw [hr11]; rget_simp),
        (by rw [hr11, hr10, hr9, hr8]; rget_simp; exact hpr7.2.2.2.2.1),
        (by rw [hr11, hr10, hr9, hr8]; rget_simp; exact hpr7.2.2.2.2.2.1),
        (by rw [hr11, hr10, hr9, hr8]; rget_simp; exact hpr7.2.2.2.2.2.2), ?_⟩
      simp only [fetchPcsOfLeak_append, fetchPcsOfLeak, List.append_assoc, List.cons_append,
        List.nil_append]
      rfl
    · rintro ⟨⟨⟨rf1, dm1, cs1⟩, pc1⟩, tr1⟩
        ⟨rfl, hd1, ha0_1, ha1_1, ha2_1, ha5_1, ht0_1, hsp_1, hra_1, htr1⟩
      refine byteStepCT_bne_step hbneFd (tgtOff := 0x04) (by decide) (by decide) ?_
      dsimp only [feSub8Words]
      rw [hp0]
      cases k with
      | zero =>
        have htk : (rf1.get .a5 != rf1.get .x0) = false := by rw [ha5_1, RegFile.get_x0]; rfl
        rw [htk]
        cases wRest with | cons _ _ => simp at hoL | nil =>
        cases xRest with | cons _ _ => simp at hxL | nil =>
        cases yRest with | cons _ _ => simp at hyL | nil =>
        refine .done _ ⟨rfl,
          (by dsimp only [feSub8Words, WordsAt]; ecancel), ht0_1, hsp_1, hra_1, ?_⟩
        dsimp only at htr1 ⊢
        rw [fetchPcsOfLeak_append, htr1]
        simp only [fetchPcsOfLeak, sub8LoopPcs, List.append_assoc, List.cons_append,
          List.nil_append]
        rfl
      | succ m =>
        have hne : BitVec.ofNat 32 (m + 1) ≠ 0#32 :=
          bv32_ofNat_ne_zero' (Nat.succ_pos m) (Nat.lt_of_le_of_lt (Nat.le_of_lt hn.2) (by decide))
        have htk : (rf1.get .a5 != rf1.get .x0) = true := by
          rw [ha5_1, RegFile.get_x0]; simp [bne_iff_ne, hne]
        rw [htk]
        let F' := Eq ((UInt32.ofBitVec p0.1).At o) ⋆ F
        refine eventually_trans _ _ _ _
          (ih (by omega) (F := F')
            (isAligned_w32_add hoAl 4 (by decide)) (isAligned_w32_add haAl 4 (by decide))
            (isAligned_w32_add hbAl 4 (by decide)) hoL hxL hyL rf1 dm1 cs1 _
            ha0_1 ha1_1 ha2_1 ha5_1 ht0_1 (by dsimp only [F']; ecancel)
            ⟨Eq ((UInt32.ofBitVec p0.1).At o) ⋆ Eq ((UInt32.ofBitVec x0).At a) ⋆ Rx,
              by dsimp only [F']; rw [hRx]; dsimp only [WordsAt]; ecancel⟩
            ⟨Eq ((UInt32.ofBitVec p0.1).At o) ⋆ Eq ((UInt32.ofBitVec y0).At b) ⋆ Ry,
              by dsimp only [F']; rw [hRy]; dsimp only [WordsAt]; ecancel⟩) ?_
        rintro stF ⟨hpcF, hmemF, ht0F, hspF, hraF, htrF⟩
        refine .done _ ⟨hpcF, (by dsimp only [F', WordsAt] at hmemF ⊢; ecancel), ht0F,
          hsp_1 ▸ hspF, hra_1 ▸ hraF, ?_⟩
        rw [htrF, fetchPcsOfLeak_append, htr1]
        simp only [fetchPcsOfLeak, sub8LoopPcs, List.append_assoc, List.cons_append,
          List.nil_append]
        rfl

/-- **`sub8_buf` (`0x05e4`) Exact CT & Separation Spec.** -/
theorem sub8Buf_ct {o a b ra : BitVec 32} {oldWs xs ys : List (BitVec 32)} {F : Mem 32 → Prop}
    (hoAl : isAligned .W32 o = true) (haAl : isAligned .W32 a = true)
    (hbAl : isAligned .W32 b = true) (hraEven : ra.getLsbD 0 = false)
    (hoL : oldWs.length = 8) (hxL : xs.length = 8) (hyL : ys.length = 8)
    (rf0 : RegFile 32) (dm0 : Mem 32) (csrs0 : CsrFile 32) (tr0 : LeakTrace 32)
    (ha0 : rf0.get .a0 = o) (ha1 : rf0.get .a1 = a) (ha2 : rf0.get .a2 = b) (hra : rf0.get .ra = ra)
    (hmem : dm0 =⋆ WordsAt o oldWs ⋆ F)
    (hxF : ∃ Rx, F = WordsAt a xs ⋆ Rx) (hyF : ∃ Ry, F = WordsAt b ys ⋆ Ry) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c2ModNImg 0x05e4#32)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
        (st.ms.data.dmem =⋆ WordsAt o (feSub8Words xs ys 0#32).1 ⋆ F) ∧
        st.ms.data.regs.get .t0 = (feSub8Words xs ys 0#32).2 ∧
        st.ms.data.regs.get .sp = rf0.get .sp ∧
        st.ms.data.regs.get .ra = ra ∧
        fetchPcsOfLeak st.leak = fetchPcsOfLeak tr0 ++ sub8BufPcs)
      ⟨⟨⟨rf0, dm0, csrs0⟩, pcAt 0x05e4#32 0⟩, tr0⟩ := by
  have hfit : (0x05e4#32 : BitVec 32).toNat + 4 * c2ModNWords.length ≤ 2 ^ 32 := by
    rw [c2ModNWords_length]; decide
  have hinitChk : checkStraightLineBlock Config.rv32imc c2ModNImg 0x05e4#32
      (pcAt 0x05e4#32 0) sub8InitBody = true :=
    checkStraightLineBlock_of_halfStream (h0 := 0) hfit (by decide)
      (c2ModN_slice (pre := []) (mid := sub8InitBody)
        (by simpa [List.append_assoc] using c2ModNBase_stream_ok) (by decide))
  have hretFd : fetchDecode Config.rv32imc c2ModNImg 0x05e4#32 (pcAt 0x05e4#32 0x24) =
      some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) :=
    fetchDecode_of_halfStream_single (h0 := 18) hfit (by decide)
      (c2ModN_slice (pre := sub8InitBody ++ sub8LoopBody ++ [(2, ⟨.BNE .a5 .x0 (.int64 (-30))⟩)])
        (mid := [(2, ⟨.JALR .x0 .ra (.int64 0)⟩)])
        (by simpa [List.append_assoc] using c2ModNBase_stream_ok) (by decide))
  refine eventually_trans _ _ _ _ (straightLineBlock_sound (cfg := Config.rv32imc) hinitChk
    (Q := fun st =>
      st.ms.pc = pcAt 0x05e4#32 0x04 ∧ st.ms.data.dmem = dm0 ∧
      st.ms.data.regs.get .a0 = o ∧ st.ms.data.regs.get .a1 = a ∧ st.ms.data.regs.get .a2 = b ∧
      st.ms.data.regs.get .a5 = 8#32 ∧ st.ms.data.regs.get .t0 = 0#32 ∧
      st.ms.data.regs.get .sp = rf0.get .sp ∧ st.ms.data.regs.get .ra = ra ∧
      fetchPcsOfLeak st.leak = fetchPcsOfLeak tr0 ++ [0x05e4#32, 0x05e6#32]) ?_) ?_
  · unfold sub8InitBody
    refine sl_addi (v := 0#32) rfl fun r1 hr1 => ?_
    refine sl_addi (v := 8#32) (by rw [hr1]; rget_simp; rfl) fun r2 hr2 => ?_
    refine execStraightLineCT_nil ⟨rfl, rfl,
      (by rw [hr2, hr1]; rget_simp; exact ha0),
      (by rw [hr2, hr1]; rget_simp; exact ha1),
      (by rw [hr2, hr1]; rget_simp; exact ha2),
      (by rw [hr2]; rget_simp),
      (by rw [hr2, hr1]; rget_simp),
      (by rw [hr2, hr1]; rget_simp),
      (by rw [hr2, hr1]; rget_simp; exact hra),
      by simp only [fetchPcsOfLeak_append, fetchPcsOfLeak, List.append_assoc, List.cons_append,
           List.nil_append]; rfl⟩
  · rintro ⟨⟨⟨rf1, dm1, cs1⟩, pc1⟩, tr1⟩
      ⟨rfl, hdm1, ha0_1, ha1_1, ha2_1, ha5_1, ht0_1, hsp_1, hra_1, htr1⟩
    subst hdm1
    refine eventually_trans _ _ _ _
      (sub8Loop_ct 8 ⟨by decide, by decide⟩ hoAl haAl hbAl hoL hxL hyL rf1 dm1 cs1 tr1
        ha0_1 ha1_1 ha2_1 ha5_1 ht0_1 hmem hxF hyF) ?_
    rintro ⟨⟨dF, pcF⟩, trF⟩ ⟨rfl, hdF, ht0F, hspF, hraF, htrF⟩
    dsimp only at hdF ht0F hspF hraF htrF hsp_1 hra_1 htr1
    exact byteStepCT_jr_done hretFd (hra_1 ▸ hraF) hraEven ⟨rfl, hdF, ht0F, hsp_1 ▸ hspF,
      hra_1 ▸ hraF, by
      dsimp only
      rw [fetchPcsOfLeak_append, htrF, htr1]
      simp only [fetchPcsOfLeak, sub8BufPcs, List.append_assoc, List.cons_append, List.nil_append]
      rfl⟩

/-- **`csel8` (`0x060c`) Inductive CT & Separation Spec (`t0 = -1 => keep a`, `t0 = 0 => select
b`).** -/
private theorem csel8Loop_ct (n : Nat) (hn : 1 ≤ n ∧ n ≤ 8) (keep : Bool) :
    ∀ {a b : BitVec 32} {xs ys : List (BitVec 32)} {R : Mem 32 → Prop},
      isAligned .W32 a = true → isAligned .W32 b = true →
      xs.length = n → ys.length = n →
      ∀ (rf0 : RegFile 32) (dm0 : Mem 32) (csrs0 : CsrFile 32) (tr0 : LeakTrace 32),
      rf0.get .a0 = a → rf0.get .a1 = b → rf0.get .a5 = BitVec.ofNat 32 n →
      rf0.get .t0 = (if keep then BitVec.allOnes 32 else 0#32) →
      (dm0 =⋆ WordsAt a xs ⋆ WordsAt b ys ⋆ R) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c2ModNImg 0x05e4#32)
        (fun st =>
          st.ms.pc = pcAt 0x05e4#32 0x40 ∧
          (st.ms.data.dmem =⋆ WordsAt a (if keep then xs else ys) ⋆ WordsAt b ys ⋆ R) ∧
          st.ms.data.regs.get .sp = rf0.get .sp ∧
          st.ms.data.regs.get .ra = rf0.get .ra ∧
          fetchPcsOfLeak st.leak = fetchPcsOfLeak tr0 ++ csel8LoopPcs n)
        ⟨⟨⟨rf0, dm0, csrs0⟩, pcAt 0x05e4#32 0x2a⟩, tr0⟩ := by
  have hfit : (0x05e4#32 : BitVec 32).toNat + 4 * c2ModNWords.length ≤ 2 ^ 32 := by
    rw [c2ModNWords_length]; decide
  have hloopChk : checkStraightLineBlock Config.rv32imc c2ModNImg 0x05e4#32
      (pcAt 0x05e4#32 0x2a) csel8LoopBody = true :=
    checkStraightLineBlock_of_halfStream (h0 := 21) hfit (by decide)
      (c2ModN_slice
        (pre := sub8InitBody ++ sub8LoopBody ++
          [(2, ⟨.BNE .a5 .x0 (.int64 (-30))⟩), (2, ⟨.JALR .x0 .ra (.int64 0)⟩),
           (2, ⟨.ADDI .x0 .x0 (.int64 0)⟩), (2, ⟨.ADDI .a5 .x0 (.int64 8)⟩)])
        (mid := csel8LoopBody)
        (by simpa [List.append_assoc] using c2ModNBase_stream_ok) (by decide))
  have hbneFd : fetchDecode Config.rv32imc c2ModNImg 0x05e4#32 (pcAt 0x05e4#32 0x3e) =
      some (2, ⟨.BNE .a5 .x0 (.int64 (-20))⟩) :=
    fetchDecode_of_halfStream_single (h0 := 31) hfit (by decide)
      (c2ModN_slice
        (pre := sub8InitBody ++ sub8LoopBody ++
          [(2, ⟨.BNE .a5 .x0 (.int64 (-30))⟩), (2, ⟨.JALR .x0 .ra (.int64 0)⟩),
           (2, ⟨.ADDI .x0 .x0 (.int64 0)⟩), (2, ⟨.ADDI .a5 .x0 (.int64 8)⟩)] ++ csel8LoopBody)
        (mid := [(2, ⟨.BNE .a5 .x0 (.int64 (-20))⟩)])
        (by simpa [List.append_assoc] using c2ModNBase_stream_ok) (by decide))
  have hsel : ∀ x y : BitVec 32,
      ((x ^^^ y) &&& (if keep then BitVec.allOnes 32 else 0#32)) ^^^ y =
        if keep then x else y := fun x y => by
    cases keep
    · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.and_zero, BitVec.zero_xor]
    · simp only [↓reduceIte, BitVec.and_allOnes, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  induction n with
  | zero => omega
  | succ k ih =>
    intro a b xs ys R haAl hbAl hxL hyL rf0 dm0 csrs0 tr0 ha0 ha1 ha5 ht0 hmem
    cases xs with | nil => simp at hxL | cons x0 xRest =>
    cases ys with | nil => simp at hyL | cons y0 yRest =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hxL hyL
    dsimp only [WordsAt] at hmem
    have h0Eq : ∀ p : BitVec 32, p + (0 : Int64).toBitVec.setWidth 32 = p := fun p => by
      rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
    let sel0 := if keep then x0 else y0
    refine eventually_trans _ _ _ _ (straightLineBlock_sound (cfg := Config.rv32imc) hloopChk
      (Q := fun st =>
        st.ms.pc = pcAt 0x05e4#32 0x3e ∧
        (st.ms.data.dmem =⋆ Eq ((UInt32.ofBitVec sel0).At a) ⋆ WordsAt (a + 4#32) xRest ⋆
          Eq ((UInt32.ofBitVec y0).At b) ⋆ WordsAt (b + 4#32) yRest ⋆ R) ∧
        st.ms.data.regs.get .a0 = a + 4#32 ∧ st.ms.data.regs.get .a1 = b + 4#32 ∧
        st.ms.data.regs.get .a5 = BitVec.ofNat 32 k ∧
        st.ms.data.regs.get .t0 = (if keep then BitVec.allOnes 32 else 0#32) ∧
        st.ms.data.regs.get .sp = rf0.get .sp ∧ st.ms.data.regs.get .ra = rf0.get .ra ∧
        fetchPcsOfLeak st.leak = fetchPcsOfLeak tr0 ++
          [ 0x060e#32, 0x0610#32, 0x0612#32, 0x0614#32, 0x0618#32, 0x061a#32
          , 0x061c#32, 0x061e#32, 0x0620#32 ]) ?_) ?_
    · unfold csel8LoopBody
      refine sl_lw (v := x0) (by rw [ha0, h0Eq]; ecancel)
        (by rw [ha0, h0Eq]; exact haAl) fun r1 hr1 => ?_
      refine sl_lw (v := y0) (by rw [hr1]; rget_simp; rw [ha1, h0Eq]; ecancel)
        (by rw [hr1]; rget_simp; rw [ha1, h0Eq]; exact hbAl) fun r2 hr2 => ?_
      refine sl_xor (v := x0 ^^^ y0) (by rw [hr2, hr1]; rget_simp) fun r3 hr3 => ?_
      refine sl_and (v := (x0 ^^^ y0) &&& (if keep then BitVec.allOnes 32 else 0#32))
        (by rw [hr3, hr2, hr1]; rget_simp; rw [ht0]) fun r4 hr4 => ?_
      refine sl_xor (v := sel0) (by rw [hr4, hr3, hr2]; rget_simp; exact hsel x0 y0) fun r5 hr5 =>
        ?_
      have ha0_5 : r5.get .a0 + (0 : Int64).toBitVec.setWidth 32 = a := by
        rw [hr5, hr4, hr3, hr2, hr1]; rget_simp; rw [ha0, h0Eq]
      refine sl_sw (old := UInt32.ofBitVec x0)
        (R := WordsAt (a + 4#32) xRest ⋆ Eq ((UInt32.ofBitVec y0).At b) ⋆
          WordsAt (b + 4#32) yRest ⋆ R)
        (by rw [ha0_5]; ecancel) (by rw [ha0_5]; exact haAl) fun d1 hd1 => ?_
      rw [ha0_5, show r5.get .a3 = sel0 by rw [hr5]; rget_simp] at hd1
      refine sl_addi (v := a + 4#32)
        (by rw [hr5, hr4, hr3, hr2, hr1]; rget_simp; rw [ha0]; rfl) fun r6 hr6 => ?_
      refine sl_addi (v := b + 4#32)
        (by rw [hr6, hr5, hr4, hr3, hr2, hr1]; rget_simp; rw [ha1]; rfl) fun r7 hr7 => ?_
      refine sl_addi (v := BitVec.ofNat 32 k)
        (by
          rw [hr7, hr6, hr5, hr4, hr3, hr2,
            hr1]; rget_simp; rw [ha5]; exact bv32_add_neg1_succ k) fun r8 hr8 => ?_
      refine execStraightLineCT_nil ⟨rfl, (by ecancel),
        (by rw [hr8, hr7, hr6]; rget_simp),
        (by rw [hr8, hr7]; rget_simp),
        (by rw [hr8]; rget_simp),
        (by rw [hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]; rget_simp; exact ht0),
        (by rw [hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]; rget_simp),
        (by rw [hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]; rget_simp),
        by simp only [fetchPcsOfLeak_append, fetchPcsOfLeak, List.append_assoc, List.cons_append,
             List.nil_append]; rfl⟩
    · rintro ⟨⟨⟨rf1, dm1, cs1⟩, pc1⟩, tr1⟩
        ⟨rfl, hd1, ha0_1, ha1_1, ha5_1, ht0_1, hsp_1, hra_1, htr1⟩
      refine byteStepCT_bne_step hbneFd (tgtOff := 0x2a) (by decide) (by decide) ?_
      cases k with
      | zero =>
        have htk : (rf1.get .a5 != rf1.get .x0) = false := by rw [ha5_1, RegFile.get_x0]; rfl
        rw [htk]
        cases xRest with | cons _ _ => simp at hxL | nil =>
        cases yRest with | cons _ _ => simp at hyL | nil =>
        refine .done _ ⟨rfl, ?_, hsp_1, hra_1, ?_⟩
        · cases keep <;> (simp only [sel0, Bool.false_eq_true, ↓reduceIte,
            WordsAt] at hd1 ⊢; ecancel)
        · dsimp only at htr1 ⊢
          rw [fetchPcsOfLeak_append, htr1]
          simp only [fetchPcsOfLeak, csel8LoopPcs, List.append_assoc, List.cons_append,
            List.nil_append]
          rfl
      | succ m =>
        have hne : BitVec.ofNat 32 (m + 1) ≠ 0#32 :=
          bv32_ofNat_ne_zero' (Nat.succ_pos m) (Nat.lt_of_le_of_lt (Nat.le_of_lt hn.2) (by decide))
        have htk : (rf1.get .a5 != rf1.get .x0) = true := by
          rw [ha5_1, RegFile.get_x0]; simp [bne_iff_ne, hne]
        rw [htk]
        let R' := Eq ((UInt32.ofBitVec sel0).At a) ⋆ Eq ((UInt32.ofBitVec y0).At b) ⋆ R
        refine eventually_trans _ _ _ _
          (ih (by omega) (R := R') (isAligned_w32_add haAl 4 (by decide))
            (isAligned_w32_add hbAl 4 (by decide)) hxL hyL rf1 dm1 cs1 _
            ha0_1 ha1_1 ha5_1 ht0_1 (by dsimp only [R']; ecancel)) ?_
        rintro stF ⟨hpcF, hmemF, hspF, hraF, htrF⟩
        refine .done _ ⟨hpcF, ?_, hsp_1 ▸ hspF, hra_1 ▸ hraF, ?_⟩
        · cases keep <;> (simp only [R', sel0, Bool.false_eq_true, ↓reduceIte,
            WordsAt] at hmemF ⊢; ecancel)
        · rw [htrF, fetchPcsOfLeak_append, htr1]
          simp only [fetchPcsOfLeak, csel8LoopPcs, List.append_assoc, List.cons_append,
            List.nil_append]
          rfl

/-- **`csel8` (`0x060c`) Exact CT & Separation Spec.** -/
theorem csel8_ct {a b ra : BitVec 32} {xs ys : List (BitVec 32)} {R : Mem 32 → Prop} (keep : Bool)
    (haAl : isAligned .W32 a = true) (hbAl : isAligned .W32 b = true)
    (hraEven : ra.getLsbD 0 = false) (hxL : xs.length = 8) (hyL : ys.length = 8)
    (rf0 : RegFile 32) (dm0 : Mem 32) (csrs0 : CsrFile 32) (tr0 : LeakTrace 32)
    (ha0 : rf0.get .a0 = a) (ha1 : rf0.get .a1 = b)
    (ht0 : rf0.get .t0 = if keep then BitVec.allOnes 32 else 0#32) (hra : rf0.get .ra = ra)
    (hmem : dm0 =⋆ WordsAt a xs ⋆ WordsAt b ys ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c2ModNImg 0x05e4#32)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
        (st.ms.data.dmem =⋆ WordsAt a (if keep then xs else ys) ⋆ WordsAt b ys ⋆ R) ∧
        st.ms.data.regs.get .sp = rf0.get .sp ∧
        st.ms.data.regs.get .ra = ra ∧
        fetchPcsOfLeak st.leak = fetchPcsOfLeak tr0 ++ csel8Pcs)
      ⟨⟨⟨rf0, dm0, csrs0⟩, pcAt 0x05e4#32 0x28⟩, tr0⟩ := by
  have hfit : (0x05e4#32 : BitVec 32).toNat + 4 * c2ModNWords.length ≤ 2 ^ 32 := by
    rw [c2ModNWords_length]; decide
  have hinitChk : checkStraightLineBlock Config.rv32imc c2ModNImg 0x05e4#32
      (pcAt 0x05e4#32 0x28) [(2, ⟨.ADDI .a5 .x0 (.int64 8)⟩)] = true :=
    checkStraightLineBlock_of_halfStream (h0 := 20) hfit (by decide)
      (c2ModN_slice
        (pre := sub8InitBody ++ sub8LoopBody ++
          [(2, ⟨.BNE .a5 .x0 (.int64 (-30))⟩), (2, ⟨.JALR .x0 .ra (.int64 0)⟩),
           (2, ⟨.ADDI .x0 .x0 (.int64 0)⟩)])
        (mid := [(2, ⟨.ADDI .a5 .x0 (.int64 8)⟩)])
        (by simpa [List.append_assoc] using c2ModNBase_stream_ok) (by decide))
  have hretFd : fetchDecode Config.rv32imc c2ModNImg 0x05e4#32 (pcAt 0x05e4#32 0x40) =
      some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) :=
    fetchDecode_of_halfStream_single (h0 := 32) hfit (by decide)
      (c2ModN_slice
        (pre := sub8InitBody ++ sub8LoopBody ++
          [(2, ⟨.BNE .a5 .x0 (.int64 (-30))⟩), (2, ⟨.JALR .x0 .ra (.int64 0)⟩),
           (2, ⟨.ADDI .x0 .x0 (.int64 0)⟩), (2, ⟨.ADDI .a5 .x0 (.int64 8)⟩)] ++
          csel8LoopBody ++ [(2, ⟨.BNE .a5 .x0 (.int64 (-20))⟩)])
        (mid := [(2, ⟨.JALR .x0 .ra (.int64 0)⟩)])
        (by simpa [List.append_assoc] using c2ModNBase_stream_ok) (by decide))
  refine eventually_trans _ _ _ _ (straightLineBlock_sound (cfg := Config.rv32imc) hinitChk
    (Q := fun st =>
      st.ms.pc = pcAt 0x05e4#32 0x2a ∧ st.ms.data.dmem = dm0 ∧
      st.ms.data.regs.get .a0 = a ∧ st.ms.data.regs.get .a1 = b ∧
      st.ms.data.regs.get .a5 = 8#32 ∧
      st.ms.data.regs.get .t0 = (if keep then BitVec.allOnes 32 else 0#32) ∧
      st.ms.data.regs.get .sp = rf0.get .sp ∧ st.ms.data.regs.get .ra = ra ∧
      fetchPcsOfLeak st.leak = fetchPcsOfLeak tr0 ++ [0x060c#32]) ?_) ?_
  · refine sl_addi (v := 8#32) rfl fun r1 hr1 => ?_
    refine execStraightLineCT_nil ⟨rfl, rfl,
      (by rw [hr1]; rget_simp; exact ha0), (by rw [hr1]; rget_simp; exact ha1),
      (by rw [hr1]; rget_simp), (by rw [hr1]; rget_simp; exact ht0),
      (by rw [hr1]; rget_simp), (by rw [hr1]; rget_simp; exact hra),
      by
        rw [fetchPcsOfLeak_append]
        simp only [fetchPcsOfLeak]
        rfl⟩
  · rintro ⟨⟨⟨rf1, dm1, cs1⟩, pc1⟩, tr1⟩ ⟨rfl, hdm1, ha0_1, ha1_1, ha5_1, ht0_1, hsp_1, hra_1, htr1⟩
    subst hdm1
    refine eventually_trans _ _ _ _
      (csel8Loop_ct 8 ⟨by decide, by decide⟩ keep haAl hbAl hxL hyL rf1 dm1 cs1 tr1
        ha0_1 ha1_1 ha5_1 ht0_1 hmem) ?_
    rintro ⟨⟨dF, pcF⟩, trF⟩ ⟨rfl, hdF, hspF, hraF, htrF⟩
    dsimp only at hdF hspF hraF htrF hsp_1 hra_1 htr1
    exact byteStepCT_jr_done hretFd (hra_1 ▸ hraF) hraEven ⟨rfl, hdF, hsp_1 ▸ hspF, hra_1 ▸ hraF, by
      dsimp only
      rw [fetchPcsOfLeak_append, htrF, htr1]
      simp only [fetchPcsOfLeak, csel8Pcs, List.append_assoc, List.cons_append, List.nil_append]
      rfl⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23
