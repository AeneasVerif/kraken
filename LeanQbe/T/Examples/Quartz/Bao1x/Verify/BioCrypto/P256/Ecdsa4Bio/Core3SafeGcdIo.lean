/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core3Divsteps
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core3SafeGcdFg
import Kraken.RISCV.Regs

/-!
# Core 3 SafeGCD `fg_worker` (`Ecdsa4Bio.Core3SafeGcdIo`)

Verifies `fg_worker` (`0x08a8 .. 0x095c`, halfwords `1108..1198`) in BOTH modes:
- `mode = true` (`a0 = 1`): Phase 2 SafeGCD mod N MASTER (calls `divsteps_n`, pushes 4-word
  `(u, v, q, r)` to `x17`, runs shrinking `sg_update_fg` ping-pong, pushes final sign word `a5` to
  `x17`).
- `mode = false` (`a0 = 0`): Phase 3 SafeGCD mod P WORKER (pops 4-word `(u, v, q, r)` from `x19`,
  pushes 2-word `sg_limb0` to `x17`, runs shrinking `sg_update_fg` ping-pong, pushes final sign word
  `a5` to `x17`).

Each round is exposed as a standalone, Kahn-resumable `CoreIoExec` wave (bounded depth-8 FIFO safe:
≤ 5 words pushed/popped per round!) with constant PC trace `fgWorkerRoundPcs mode rem'` /
`fgWorkerLastPcs mode`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

local macro "rget_simp" : tactic =>
  `(tactic| simp only [RegFile.get_set_same, RegFile.get_set_of_ne, RegFile.get_x0,
    ne_eq, reduceCtorEq, not_false_eq_true, BitVec.zero_add])

private theorem pcAt_eq_io {a b : Nat} (h : a = b) : pcAt 0#32 a = pcAt 0#32 b :=
  congrArg (pcAt 0#32) h

private theorem prod5_eta {α β γ δ ε : Type} (p : α × β × γ × δ × ε) :
    p = (p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2) := rfl

private theorem wordsAt_cons_io (addr w : BitVec 32) (ws : List (BitVec 32)) :
    WordsAt addr (w :: ws) = Eq ((UInt32.ofBitVec w).At addr) ⋆ WordsAt (addr + 4#32) ws := rfl

private theorem bv32_ne_zero_io {m : Nat} (h1 : 0 < m) (h2 : m < 2 ^ 32) :
    BitVec.ofNat 32 m ≠ 0#32 := fun heq => by
  have := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2, BitVec.toNat_zero] at this; omega

private theorem bv32_dec_io {m : Nat} (h1 : 1 ≤ m) :
    BitVec.ofNat 32 m + (-1 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (m - 1) := by
  have hm : m = (m - 1) + 1 := by omega
  rw [show BitVec.ofNat 32 m = BitVec.ofNat 32 ((m - 1) + 1) from congrArg _ hm,
    show (-1 : Int64).toBitVec.setWidth 32 = -1#32 from rfl, BitVec.ofNat_add,
    BitVec.add_assoc, show (1#32 : BitVec 32) + -1#32 = 0#32 from rfl, BitVec.add_zero]

/-! ## 1. Frame State, Shrinking Schedule, & Pure Transition -/

/-- Shrinking limb parameter `t1` (`t1 + 1` limbs processed) for remaining rounds `rem' ∈ 1..19`. -/
noncomputable def fgShrinkT1 (rem' : Nat) : Nat :=
  if 11 ≤ rem' then 8 else (rem' + 1) / 2 + 2

theorem fgShrinkT1_bounds {rem' : Nat} (h1 : 1 ≤ rem') (h2 : rem' ≤ 19) :
    3 ≤ fgShrinkT1 rem' ∧ fgShrinkT1 rem' ≤ 8 := by
  unfold fgShrinkT1; split <;> omega

/-- Pure architectural state of `fg_worker`'s `0..143(sp)` ping-pong frame. -/
structure FgState where
  bufA  : List (BitVec 32)
  bufG  : List (BitVec 32)
  bufB  : List (BitVec 32)
  u     : BitVec 32
  v     : BitVec 32
  q     : BitVec 32
  r     : BitVec 32
  rem   : Nat
  ra    : BitVec 32
  mode  : Bool
  delta : BitVec 32
  ping  : Bool
  dsRa  : BitVec 32

def FgState.wf (st : FgState) : Prop :=
  st.bufA.length = 9 ∧ st.bufG.length = 9 ∧ st.bufB.length = 9

noncomputable def FgState.fBuf (st : FgState) : List (BitVec 32) :=
  if st.ping then st.bufB else st.bufA
noncomputable def FgState.fNextBuf (st : FgState) : List (BitVec 32) :=
  if st.ping then st.bufA else st.bufB
noncomputable def FgState.pingWord (st : FgState) : BitVec 32 := if st.ping then 72#32 else 0#32
noncomputable def FgState.modeWord (st : FgState) : BitVec 32 := if st.mode then 1#32 else 0#32

/-- Separation predicate for `fg_worker`'s `0..143(sp)` + `-16(sp)` stack frame. -/
noncomputable def FgFrame (sp : BitVec 32) (st : FgState) : Mem 32 → Prop :=
  WordsAt sp st.bufA ⋆
  WordsAt (sp + 36#32) st.bufG ⋆
  WordsAt (sp + 72#32) st.bufB ⋆
  Eq ((UInt32.ofBitVec st.u).At (sp + 108#32)) ⋆
  Eq ((UInt32.ofBitVec st.v).At (sp + 112#32)) ⋆
  Eq ((UInt32.ofBitVec st.q).At (sp + 116#32)) ⋆
  Eq ((UInt32.ofBitVec st.r).At (sp + 120#32)) ⋆
  Eq ((UInt32.ofBitVec (BitVec.ofNat 32 st.rem)).At (sp + 124#32)) ⋆
  Eq ((UInt32.ofBitVec st.ra).At (sp + 128#32)) ⋆
  Eq ((UInt32.ofBitVec st.modeWord).At (sp + 132#32)) ⋆
  Eq ((UInt32.ofBitVec st.delta).At (sp + 136#32)) ⋆
  Eq ((UInt32.ofBitVec st.pingWord).At (sp + 140#32)) ⋆
  Eq ((UInt32.ofBitVec st.dsRa).At (sp - 16#32))

/-- Replace the first `n` words of `old` with `pfx` (preserving total length `9`). -/
noncomputable def replacePrefix (n : Nat) (pfx old : List (BitVec 32)) : List (BitVec 32) :=
  pfx ++ old.drop n

theorem replacePrefix_len {n : Nat} {pfx old : List (BitVec 32)}
    (hp : pfx.length = n) (hle : n ≤ old.length) :
    (replacePrefix n pfx old).length = old.length := by
  simp only [replacePrefix, List.length_append, List.length_drop, hp]; omega

/-- Pure transition of one non-last `fg_worker` round (`rem' = st.rem - 1 ≥ 1`).
In worker mode (`st.mode = false`), `matIn = (u, v, q, r)` are popped from `x19` and
`(f_new[0], g_new[0])` are pushed to `x17`. In master mode (`st.mode = true`), `(u, v, q, r)`
are computed by `divstepsNSwar` and pushed to `x17`. -/
noncomputable def fgRoundStep (st : FgState)
  (matIn : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32) :
    FgState × List BioIoOp :=
  let f0 := st.fBuf.headD 0#32
  let f1 := (st.fBuf.drop 1).headD 0#32
  let g0 := st.bufG.headD 0#32
  let g1 := (st.bufG.drop 1).headD 0#32
  let (d', u', v', q', r', ops1, dsRa') :=
    if st.mode then
      let (d1, u1, v1, q1, r1) := divstepsNSwar st.delta f0 g0
      (d1, u1, v1, q1, r1,
        ([.fifoPush 1 u1, .fifoPush 1 v1, .fifoPush 1 q1, .fifoPush 1 r1] : List BioIoOp),
        BitVec.ofNat 32 (2 * 1124))
    else
      let (u1, v1, q1, r1) := matIn
      (st.delta, u1, v1, q1, r1,
        ([.fifoPop 3 u1, .fifoPop 3 v1, .fifoPop 3 q1, .fifoPop 3 r1] : List BioIoOp),
        st.dsRa)
  let rem' := st.rem - 1
  let ops2 : List BioIoOp :=
    if st.mode then []
    else [.fifoPush 1 (sgLimb0Word u' v' f0 f1 g0 g1),
          .fifoPush 1 (sgLimb0Word q' r' f0 f1 g0 g1)]
  let t1 := fgShrinkT1 rem'
  let fNew := (sgUpdateFgWords u' v' (st.fBuf.take (t1 + 1)) (st.bufG.take (t1 + 1))).1
  let gNew := (sgUpdateFgWords q' r' (st.fBuf.take (t1 + 1)) (st.bufG.take (t1 + 1))).1
  let bufA' := if st.ping then replacePrefix (t1 + 1) fNew st.bufA else st.bufA
  let bufB' := if st.ping then st.bufB else replacePrefix (t1 + 1) fNew st.bufB
  let bufG' := replacePrefix (t1 + 1) gNew st.bufG
  let st' : FgState :=
    { bufA := bufA', bufG := bufG', bufB := bufB', u := u', v := v', q := q', r := r',
      rem := rem', ra := st.ra, mode := st.mode, delta := d', ping := !st.ping, dsRa := dsRa' }
  (st', ops1 ++ ops2)

/-- Pure transition of the final round (`st.rem = 1`): produces `(st', ops, signWord)`. -/
noncomputable def fgLastStep (st : FgState)
  (matIn : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32) :
    FgState × List BioIoOp × BitVec 32 :=
  let f0 := st.fBuf.headD 0#32
  let g0 := st.bufG.headD 0#32
  let (d', u', v', q', r', ops1, dsRa') :=
    if st.mode then
      let (d1, u1, v1, q1, r1) := divstepsNSwar st.delta f0 g0
      (d1, u1, v1, q1, r1,
        ([.fifoPush 1 u1, .fifoPush 1 v1, .fifoPush 1 q1, .fifoPush 1 r1] : List BioIoOp),
        BitVec.ofNat 32 (2 * 1124))
    else
      let (u1, v1, q1, r1) := matIn
      (st.delta, u1, v1, q1, r1,
        ([.fifoPop 3 u1, .fifoPop 3 v1, .fifoPop 3 q1, .fifoPop 3 r1] : List BioIoOp),
        st.dsRa)
  let (fNew, signW) := sgUpdateFgWords u' v' (st.fBuf.take 3) (st.bufG.take 3)
  let bufA' := if st.ping then replacePrefix 3 fNew st.bufA else st.bufA
  let bufB' := if st.ping then st.bufB else replacePrefix 3 fNew st.bufB
  let st' : FgState :=
    { bufA := bufA', bufG := st.bufG, bufB := bufB', u := u', v := v', q := q', r := r',
      rem := 0, ra := st.ra, mode := st.mode, delta := d', ping := st.ping, dsRa := dsRa' }
  (st', ops1 ++ [BioIoOp.fifoPush 1 signW], signW)

/-! ## 2. Instruction Blocks & Constant PC Traces for `fg_worker` (`0x08a8..0x095c`) -/

noncomputable def fgProlBody : List (Nat × Instr) :=
  [ (2, ⟨.SW .ra ⟨.sp, .int64 128⟩⟩), (2, ⟨.SW .a0 ⟨.sp, .int64 132⟩⟩)
  , (2, ⟨.SW .x0 ⟨.sp, .int64 140⟩⟩), (2, ⟨.ADDI .a3 .x0 (.int64 (-1))⟩)
  , (2, ⟨.SW .a3 ⟨.sp, .int64 136⟩⟩), (2, ⟨.ADDI .a3 .x0 (.int64 20)⟩)
  , (2, ⟨.SW .a3 ⟨.sp, .int64 124⟩⟩), (2, ⟨.ADDI .x0 .x0 (.int64 0)⟩) ]

noncomputable def fgMasterPreBody : List (Nat × Instr) :=
  [ (2, ⟨.LW .a0 ⟨.sp, .int64 136⟩⟩), (2, ⟨.LW .a4 ⟨.sp, .int64 140⟩⟩)
  , (2, ⟨.ADD .a4 .a4 .sp⟩), (2, ⟨.LW .a1 ⟨.a4, .int64 0⟩⟩)
  , (2, ⟨.LW .a2 ⟨.sp, .int64 36⟩⟩) ]

noncomputable def fgMasterSaveBody : List (Nat × Instr) :=
  [ (2, ⟨.SW .a0 ⟨.sp, .int64 136⟩⟩), (2, ⟨.SW .s0 ⟨.sp, .int64 108⟩⟩)
  , (2, ⟨.SW .s1 ⟨.sp, .int64 112⟩⟩), (2, ⟨.SW .t0 ⟨.sp, .int64 116⟩⟩)
  , (2, ⟨.SW .t1 ⟨.sp, .int64 120⟩⟩) ]

noncomputable def fgWorkerSwUvBody : List (Nat × Instr) :=
  [ (2, ⟨.SW .s0 ⟨.sp, .int64 108⟩⟩), (2, ⟨.SW .s1 ⟨.sp, .int64 112⟩⟩) ]

noncomputable def fgDecBody : List (Nat × Instr) :=
  [ (2, ⟨.LW .a5 ⟨.sp, .int64 124⟩⟩), (2, ⟨.ADDI .a5 .a5 (.int64 (-1))⟩)
  , (2, ⟨.SW .a5 ⟨.sp, .int64 124⟩⟩) ]

noncomputable def fgLimb0Pre1Body : List (Nat × Instr) :=
  [ (2, ⟨.LW .a1 ⟨.sp, .int64 140⟩⟩), (2, ⟨.ADD .a1 .a1 .sp⟩)
  , (2, ⟨.ADDI .a2 .sp (.int64 36)⟩) ]

noncomputable def fgLimb0Pre2Body : List (Nat × Instr) :=
  [ (2, ⟨.LW .s0 ⟨.sp, .int64 116⟩⟩), (2, ⟨.LW .s1 ⟨.sp, .int64 120⟩⟩) ]

noncomputable def fgShrinkPreBody : List (Nat × Instr) :=
  [ (2, ⟨.LW .a3 ⟨.sp, .int64 124⟩⟩), (2, ⟨.ADDI .t1 .x0 (.int64 8)⟩)
  , (2, ⟨.ADDI .a4 .x0 (.int64 11)⟩) ]

noncomputable def fgShrinkSmallBody : List (Nat × Instr) :=
  [ (2, ⟨.ADDI .a3 .a3 (.int64 1)⟩), (2, ⟨.SRLI .a3 .a3 1⟩)
  , (2, ⟨.ADDI .a3 .a3 (.int64 2)⟩), (2, ⟨.ADD .t1 .x0 .a3⟩) ]

noncomputable def fgCall1PreBody : List (Nat × Instr) :=
  [ (2, ⟨.ADD .x26 .x0 .t1⟩), (2, ⟨.LW .a1 ⟨.sp, .int64 140⟩⟩)
  , (4, ⟨.XORI .a0 .a1 (.int64 72)⟩), (2, ⟨.ADD .a0 .a0 .sp⟩)
  , (2, ⟨.ADD .a1 .a1 .sp⟩), (2, ⟨.ADDI .a2 .sp (.int64 36)⟩)
  , (2, ⟨.LW .s0 ⟨.sp, .int64 108⟩⟩), (2, ⟨.LW .s1 ⟨.sp, .int64 112⟩⟩) ]

noncomputable def fgCall2PreBody : List (Nat × Instr) :=
  [ (2, ⟨.LW .a1 ⟨.sp, .int64 140⟩⟩), (4, ⟨.XORI .a4 .a1 (.int64 72)⟩)
  , (2, ⟨.SW .a4 ⟨.sp, .int64 140⟩⟩), (2, ⟨.ADD .a1 .a1 .sp⟩)
  , (2, ⟨.ADDI .a0 .sp (.int64 36)⟩), (2, ⟨.ADD .a2 .x0 .a0⟩)
  , (2, ⟨.LW .s0 ⟨.sp, .int64 116⟩⟩), (2, ⟨.LW .s1 ⟨.sp, .int64 120⟩⟩)
  , (2, ⟨.ADD .t1 .x0 .x26⟩) ]

noncomputable def fgLastPreBody : List (Nat × Instr) :=
  [ (2, ⟨.LW .a1 ⟨.sp, .int64 140⟩⟩), (4, ⟨.XORI .a0 .a1 (.int64 72)⟩)
  , (2, ⟨.ADD .a0 .a0 .sp⟩), (2, ⟨.ADD .a1 .a1 .sp⟩)
  , (2, ⟨.ADDI .a2 .sp (.int64 36)⟩), (2, ⟨.LW .s0 ⟨.sp, .int64 108⟩⟩)
  , (2, ⟨.LW .s1 ⟨.sp, .int64 112⟩⟩), (2, ⟨.ADDI .t1 .x0 (.int64 2)⟩) ]

noncomputable def fgProlPcs : List (BitVec 32) := blockPcs 0#32 (2 * 1108) fgProlBody

noncomputable def fgPhaseAPcs (mode : Bool) : List (BitVec 32) :=
  [BitVec.ofNat 32 (2 * 1116), BitVec.ofNat 32 (2 * 1117)] ++
  (if mode then
    blockPcs 0#32 (2 * 1118) fgMasterPreBody ++ [BitVec.ofNat 32 (2 * 1123)] ++ dsNPcs ++
    blockPcs 0#32 (2 * 1124) fgMasterSaveBody ++
    [BitVec.ofNat 32 (2 * 1129), BitVec.ofNat 32 (2 * 1130),
     BitVec.ofNat 32 (2 * 1131), BitVec.ofNat 32 (2 * 1132), BitVec.ofNat 32 (2 * 1133)]
   else
    [BitVec.ofNat 32 (2 * 1134), BitVec.ofNat 32 (2 * 1135)] ++
    blockPcs 0#32 (2 * 1136) fgWorkerSwUvBody ++
    [BitVec.ofNat 32 (2 * 1138), BitVec.ofNat 32 (2 * 1139)]) ++
  blockPcs 0#32 (2 * 1140) fgDecBody ++ [BitVec.ofNat 32 (2 * 1143)]

noncomputable def fgRoundPcs (mode : Bool) (rem' : Nat) : List (BitVec 32) :=
  fgPhaseAPcs mode ++
  [BitVec.ofNat 32 (2 * 1144), BitVec.ofNat 32 (2 * 1145)] ++
  (if mode then []
   else blockPcs 0#32 (2 * 1146) fgLimb0Pre1Body ++ [BitVec.ofNat 32 (2 * 1149)] ++ sgLimb0Pcs ++
        [BitVec.ofNat 32 (2 * 1150)] ++ blockPcs 0#32 (2 * 1151) fgLimb0Pre2Body ++
        [BitVec.ofNat 32 (2 * 1153)] ++ sgLimb0Pcs ++ [BitVec.ofNat 32 (2 * 1154)]) ++
  blockPcs 0#32 (2 * 1155) fgShrinkPreBody ++ [BitVec.ofNat 32 (2 * 1158)] ++
  (if 11 ≤ rem' then [] else blockPcs 0#32 (2 * 1160) fgShrinkSmallBody) ++
  blockPcs 0#32 (2 * 1164) fgCall1PreBody ++ [BitVec.ofNat 32 (2 * 1173)] ++
  sgUpdateFgPcs (fgShrinkT1 rem') ++
  blockPcs 0#32 (2 * 1174) fgCall2PreBody ++ [BitVec.ofNat 32 (2 * 1184)] ++
  sgUpdateFgPcs (fgShrinkT1 rem') ++ [BitVec.ofNat 32 (2 * 1185)]

noncomputable def fgLastPcs (mode : Bool) : List (BitVec 32) :=
  fgPhaseAPcs mode ++
  blockPcs 0#32 (2 * 1186) fgLastPreBody ++ [BitVec.ofNat 32 (2 * 1195)] ++
  sgUpdateFgPcs 2 ++
  [BitVec.ofNat 32 (2 * 1196), BitVec.ofNat 32 (2 * 1197), BitVec.ofNat 32 (2 * 1198)]

private theorem c3_fg_pure_chks :
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1108) fgProlBody = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1116)
      [(2, ⟨.LW .a3 ⟨.sp, .int64 132⟩⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1117)
      [(2, ⟨.BEQ .a3 .x0 (.int64 34)⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1118) fgMasterPreBody = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1123)
      [(2, ⟨.JAL .ra (.int64 (-570))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1124) fgMasterSaveBody = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1133)
      [(2, ⟨.JAL .x0 (.int64 14)⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1136) fgWorkerSwUvBody = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1140) fgDecBody = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1143)
      [(2, ⟨.BEQ .a5 .x0 (.int64 86)⟩)] = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem c3_fg_pure_chks2 :
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1144)
      [(2, ⟨.LW .a3 ⟨.sp, .int64 132⟩⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1145)
      [(2, ⟨.BNE .a3 .x0 (.int64 20)⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1146) fgLimb0Pre1Body = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1149)
      [(2, ⟨.JAL .ra (.int64 (-554))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1151) fgLimb0Pre2Body = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1153)
      [(2, ⟨.JAL .ra (.int64 (-562))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1155) fgShrinkPreBody = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1158)
      [(4, ⟨.BGE .a3 .a4 (.int64 12)⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1160) fgShrinkSmallBody = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1164) fgCall1PreBody = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1173)
      [(2, ⟨.JAL .ra (.int64 (-546))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1174) fgCall2PreBody = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1184)
      [(2, ⟨.JAL .ra (.int64 (-568))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1185)
      [(2, ⟨.JAL .x0 (.int64 (-138))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1186) fgLastPreBody = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1195)
      [(2, ⟨.JAL .ra (.int64 (-590))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1197)
      [(2, ⟨.LW .ra ⟨.sp, .int64 128⟩⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1198)
      [(2, ⟨.JALR .x0 .ra (.int64 0)⟩)] = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem c3_fg_io_chks :
    checkBioInsnAt (c23TextWords 3) 1129 2 (.ADD (fifoReg 1) .x0 .s0) = true ∧
    checkBioInsnAt (c23TextWords 3) 1130 2 (.ADD (fifoReg 1) .x0 .s1) = true ∧
    checkBioInsnAt (c23TextWords 3) 1131 2 (.ADD (fifoReg 1) .x0 .t0) = true ∧
    checkBioInsnAt (c23TextWords 3) 1132 2 (.ADD (fifoReg 1) .x0 .t1) = true ∧
    checkBioInsnAt (c23TextWords 3) 1134 2 (.ADD .s0 .x0 (fifoReg 3)) = true ∧
    checkBioInsnAt (c23TextWords 3) 1135 2 (.ADD .s1 .x0 (fifoReg 3)) = true ∧
    checkBioInsnAt (c23TextWords 3) 1138 2 (.SW (fifoReg 3) ⟨.sp, .int64 116⟩) = true ∧
    checkBioInsnAt (c23TextWords 3) 1139 2 (.SW (fifoReg 3) ⟨.sp, .int64 120⟩) = true ∧
    checkBioInsnAt (c23TextWords 3) 1150 2 (.ADD (fifoReg 1) .x0 .a3) = true ∧
    checkBioInsnAt (c23TextWords 3) 1154 2 (.ADD (fifoReg 1) .x0 .a3) = true ∧
    checkBioInsnAt (c23TextWords 3) 1196 2 (.ADD (fifoReg 1) .x0 .a5) = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## 3. Prologue (`0x08a8..0x08b6`), Phase A (`0x08b8..0x08ee`), Round Wave, & Last Wave -/

/-- `fg_worker` prologue (`0x08a8 .. 0x08b6`): initializes frame for 20 rounds. -/
theorem fgWorkerProl_io {sp ra : BitVec 32} {mode : Bool}
    {st₀ : FgState} {R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * 1108))
    (hspAl : isAligned .W32 sp = true)
    (hsp : ks₀.data.regs.get .sp = sp) (hra : ks₀.data.regs.get .ra = ra)
    (ha0 : ks₀.data.regs.get .a0 = if mode then 1#32 else 0#32)
    (hmem : ks₀.data.dmem =⋆ FgFrame sp st₀ ⋆ R) :
    let st₁ : FgState :=
      { st₀ with rem := 20, ra := ra, mode := mode, delta := 0xffffffff#32, ping := false }
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = fgProlPcs.length →
        CoreIoExec 3 core₀ shared₀ clks core' shared' [] fgProlPcs) ∧
      BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core' shared' ks' ∧
      ks'.pc = pcAt 0#32 (2 * 1116) ∧
      (ks'.data.dmem =⋆ FgFrame sp st₁ ⋆ R) ∧
      ks'.data.regs.get .sp = sp ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 3 ks₀.data.dmem shared₀ shared' := by
  obtain ⟨cProl, _, _, _, _, _, _, _, _, _⟩ := c3_fg_pure_chks
  let st₁ : FgState :=
    { st₀ with rem := 20, ra := ra, mode := mode, delta := 0xffffffff#32, ping := false }
  obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, hsp1⟩, hdom1, hoff1⟩ :=
    step_pureSL hrel₀ hlocal₀ hpc₀ cProl (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 1116) ∧ (ms.data.dmem =⋆ FgFrame sp st₁ ⋆ R) ∧
      ms.data.regs.get .sp = sp) (by
      unfold fgProlBody
      have hM : ks₀.data.dmem =⋆ Eq ((UInt32.ofBitVec st₀.ra).At (sp + 128#32)) ⋆
          (WordsAt sp st₀.bufA ⋆ WordsAt (sp + 36#32) st₀.bufG ⋆ WordsAt (sp + 72#32) st₀.bufB ⋆
           Eq ((UInt32.ofBitVec st₀.u).At (sp + 108#32)) ⋆
             Eq ((UInt32.ofBitVec st₀.v).At (sp + 112#32)) ⋆
           Eq ((UInt32.ofBitVec st₀.q).At (sp + 116#32)) ⋆
             Eq ((UInt32.ofBitVec st₀.r).At (sp + 120#32)) ⋆
           Eq ((UInt32.ofBitVec (BitVec.ofNat 32 st₀.rem)).At (sp + 124#32)) ⋆
           Eq ((UInt32.ofBitVec st₀.modeWord).At (sp + 132#32)) ⋆
           Eq ((UInt32.ofBitVec st₀.delta).At (sp + 136#32)) ⋆
           Eq ((UInt32.ofBitVec st₀.pingWord).At (sp + 140#32)) ⋆
           Eq ((UInt32.ofBitVec st₀.dsRa).At (sp - 16#32)) ⋆ R) := by
        unfold FgFrame at hmem; exact (congrFun (by ac_rfl) _).mp hmem
      refine sl_sw (old := UInt32.ofBitVec st₀.ra) (by rw [hsp]; exact hM)
        (by rw [hsp]; exact isAligned_w32_add hspAl 128 (by decide)) fun d1 hd1 => ?_
      rw [show ks₀.data.regs.get .sp + (128 : Int64).toBitVec.setWidth 32 =
        sp + 128#32 by rw [hsp]; rfl, hra] at hd1
      refine sl_sw (old := UInt32.ofBitVec st₀.modeWord)
        (R := WordsAt sp st₀.bufA ⋆ WordsAt (sp + 36#32) st₀.bufG ⋆ WordsAt (sp + 72#32) st₀.bufB ⋆
          Eq ((UInt32.ofBitVec st₀.u).At (sp + 108#32)) ⋆
            Eq ((UInt32.ofBitVec st₀.v).At (sp + 112#32)) ⋆
          Eq ((UInt32.ofBitVec st₀.q).At (sp + 116#32)) ⋆
            Eq ((UInt32.ofBitVec st₀.r).At (sp + 120#32)) ⋆
          Eq ((UInt32.ofBitVec (BitVec.ofNat 32 st₀.rem)).At (sp + 124#32)) ⋆
          Eq ((UInt32.ofBitVec ra).At (sp + 128#32)) ⋆
          Eq ((UInt32.ofBitVec st₀.delta).At (sp + 136#32)) ⋆
          Eq ((UInt32.ofBitVec st₀.pingWord).At (sp + 140#32)) ⋆
          Eq ((UInt32.ofBitVec st₀.dsRa).At (sp - 16#32)) ⋆ R)
        (by rw [hsp]; exact (congrFun (by ac_rfl) _).mp hd1)
        (by rw [hsp]; exact isAligned_w32_add hspAl 132 (by decide)) fun d2 hd2 => ?_
      rw [show ks₀.data.regs.get .sp + (132 : Int64).toBitVec.setWidth 32 =
        sp + 132#32 by rw [hsp]; rfl, ha0] at hd2
      refine sl_sw (old := UInt32.ofBitVec st₀.pingWord)
        (R := WordsAt sp st₀.bufA ⋆ WordsAt (sp + 36#32) st₀.bufG ⋆ WordsAt (sp + 72#32) st₀.bufB ⋆
          Eq ((UInt32.ofBitVec st₀.u).At (sp + 108#32)) ⋆
            Eq ((UInt32.ofBitVec st₀.v).At (sp + 112#32)) ⋆
          Eq ((UInt32.ofBitVec st₀.q).At (sp + 116#32)) ⋆
            Eq ((UInt32.ofBitVec st₀.r).At (sp + 120#32)) ⋆
          Eq ((UInt32.ofBitVec (BitVec.ofNat 32 st₀.rem)).At (sp + 124#32)) ⋆
          Eq ((UInt32.ofBitVec ra).At (sp + 128#32)) ⋆
          Eq ((UInt32.ofBitVec (if mode then 1#32 else 0#32)).At (sp + 132#32)) ⋆
          Eq ((UInt32.ofBitVec st₀.delta).At (sp + 136#32)) ⋆
          Eq ((UInt32.ofBitVec st₀.dsRa).At (sp - 16#32)) ⋆ R)
        (by rw [hsp]; exact (congrFun (by ac_rfl) _).mp hd2)
        (by rw [hsp]; exact isAligned_w32_add hspAl 140 (by decide)) fun d3 hd3 => ?_
      rw [show ks₀.data.regs.get .sp + (140 : Int64).toBitVec.setWidth 32 =
        sp + 140#32 by rw [hsp]; rfl, RegFile.get_x0] at hd3
      refine sl_addi (v := 0xffffffff#32) (by rget_simp; decide) fun r1 hr1 => ?_
      refine sl_sw (old := UInt32.ofBitVec st₀.delta)
        (R := WordsAt sp st₀.bufA ⋆ WordsAt (sp + 36#32) st₀.bufG ⋆ WordsAt (sp + 72#32) st₀.bufB ⋆
          Eq ((UInt32.ofBitVec st₀.u).At (sp + 108#32)) ⋆
            Eq ((UInt32.ofBitVec st₀.v).At (sp + 112#32)) ⋆
          Eq ((UInt32.ofBitVec st₀.q).At (sp + 116#32)) ⋆
            Eq ((UInt32.ofBitVec st₀.r).At (sp + 120#32)) ⋆
          Eq ((UInt32.ofBitVec (BitVec.ofNat 32 st₀.rem)).At (sp + 124#32)) ⋆
          Eq ((UInt32.ofBitVec ra).At (sp + 128#32)) ⋆
          Eq ((UInt32.ofBitVec (if mode then 1#32 else 0#32)).At (sp + 132#32)) ⋆
          Eq ((UInt32.ofBitVec 0#32).At (sp + 140#32)) ⋆
          Eq ((UInt32.ofBitVec st₀.dsRa).At (sp - 16#32)) ⋆ R)
        (by rw [hr1]; rget_simp; rw [hsp]; exact (congrFun (by ac_rfl) _).mp hd3)
        (by
          rw [hr1]; rget_simp; rw [hsp]; exact isAligned_w32_add hspAl 136
            (by decide)) fun d4 hd4 => ?_
      rw [show r1.get .sp + (136 : Int64).toBitVec.setWidth 32 =
        sp + 136#32 by rw [hr1]; rget_simp; rw [hsp]; rfl,
          show r1.get .a3 = 0xffffffff#32 by rw [hr1]; rget_simp] at hd4
      refine sl_addi (v := 20#32) (by rw [hr1]; rget_simp; rfl) fun r2 hr2 => ?_
      refine sl_sw (old := UInt32.ofBitVec (BitVec.ofNat 32 st₀.rem))
        (R := WordsAt sp st₀.bufA ⋆ WordsAt (sp + 36#32) st₀.bufG ⋆ WordsAt (sp + 72#32) st₀.bufB ⋆
          Eq ((UInt32.ofBitVec st₀.u).At (sp + 108#32)) ⋆
            Eq ((UInt32.ofBitVec st₀.v).At (sp + 112#32)) ⋆
          Eq ((UInt32.ofBitVec st₀.q).At (sp + 116#32)) ⋆
            Eq ((UInt32.ofBitVec st₀.r).At (sp + 120#32)) ⋆
          Eq ((UInt32.ofBitVec ra).At (sp + 128#32)) ⋆
          Eq ((UInt32.ofBitVec (if mode then 1#32 else 0#32)).At (sp + 132#32)) ⋆
          Eq ((UInt32.ofBitVec 0xffffffff#32).At (sp + 136#32)) ⋆
          Eq ((UInt32.ofBitVec 0#32).At (sp + 140#32)) ⋆
          Eq ((UInt32.ofBitVec st₀.dsRa).At (sp - 16#32)) ⋆ R)
        (by rw [hr2, hr1]; rget_simp; rw [hsp]; exact (congrFun (by ac_rfl) _).mp hd4)
        (by
          rw [hr2, hr1]; rget_simp; rw [hsp]; exact isAligned_w32_add hspAl 124
            (by decide)) fun d5 hd5 => ?_
      rw [show r2.get .sp + (124 : Int64).toBitVec.setWidth 32 =
        sp + 124#32 by rw [hr2, hr1]; rget_simp; rw [hsp]; rfl,
          show r2.get .a3 = 20#32 by rw [hr2]; rget_simp] at hd5
      refine sl_addi (v := 0#32) (by rw [RegFile.get_x0]; rfl) fun r3 hr3 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_io rfl, by
        dsimp only [st₁]; unfold FgFrame FgState.modeWord FgState.pingWord
        simp only [Bool.false_eq_true, ↓reduceIte]; exact (congrFun (by ac_rfl) _).mp hd5,
        by rw [hr3, RegFile.set_x0, hr2, hr1]; rget_simp; exact hsp⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  exact ⟨c1, sh1, ks1, hE1, hR1, hpc1, hdm1, hsp1, hdom1, hoff1⟩

private theorem fgWorkerPhaseA_worker_io {sp : BitVec 32} {st : FgState}
    {uIn vIn qIn rIn : BitVec 32} {rest3 : List (BitVec 32)} {R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * 1134))
    (hspAl : isAligned .W32 sp = true)
    (hsp : ks₀.data.regs.get .sp = sp)
    (hmem : ks₀.data.dmem =⋆ FgFrame sp st ⋆ R)
    (hpop3 : (shared₀.fifos.get 3).entries = uIn :: vIn :: qIn :: rIn :: rest3) :
    let stMid : FgState := { st with u := uIn, v := vIn, q := qIn, r := rIn }
    let pcs : List (BitVec 32) :=
      [BitVec.ofNat 32 (2 * 1134), BitVec.ofNat 32 (2 * 1135)] ++
      blockPcs 0#32 (2 * 1136) fgWorkerSwUvBody ++
      [BitVec.ofNat 32 (2 * 1138), BitVec.ofNat 32 (2 * 1139)]
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = pcs.length →
        CoreIoExec 3 core₀ shared₀ clks core' shared'
          [.fifoPop 3 uIn, .fifoPop 3 vIn, .fifoPop 3 qIn, .fifoPop 3 rIn] pcs) ∧
      BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core' shared' ks' ∧
      ks'.pc = pcAt 0#32 (2 * 1140) ∧
      (ks'.data.dmem =⋆ FgFrame sp stMid ⋆ R) ∧
      ks'.data.regs.get .sp = sp ∧
      ks'.data.regs.get .s0 = uIn ∧ ks'.data.regs.get .s1 = vIn ∧
      (shared'.fifos.get 3).entries = rest3 ∧
      (∀ f : FifoId, f ≠ 3 → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧
      shared'.filter = shared₀.filter ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 3 ks₀.data.dmem shared₀ shared' := by
  obtain ⟨_, _, _, _, _, _, _, cWUv, _, _⟩ := c3_fg_pure_chks
  obtain ⟨_, _, _, _, cPop0, cPop1, cSwQ, cSwR, _, _, _⟩ := c3_fg_io_chks
  obtain ⟨c3, sh3, ks3, hE3, hR3, hpc3, hr3, hdm3, hf3, _, hf3o, hev3, hfl3, hoff3⟩ :=
    step_popFifo_add_ex hrel₀ hpc₀ (Or.inl rfl) cPop0 (by decide) (by decide) (by decide) hpop3
  obtain ⟨c4, sh4, ks4, hE4, hR4, hpc4, hr4, hdm4, hf4, _, hf4o, hev4, hfl4, hoff4⟩ :=
    step_popFifo_add_ex hR3 (hpc3.trans (pcAt_eq_io rfl)) (Or.inl rfl) cPop1
      (by decide) (by decide) (by decide) hf3
  have hsp4 : ks4.data.regs.get .sp = sp := by rw [hr4, hr3]; rget_simp; exact hsp
  have hs0_4 : ks4.data.regs.get .s0 = uIn := by rw [hr4, hr3]; rget_simp
  have hs1_4 : ks4.data.regs.get .s1 = vIn := by rw [hr4]; rget_simp
  have hloc4 : BioLocalSramDom ks4.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdm4, hdm3])
  obtain ⟨c5, sh5, ks5, hE5, hR5, ⟨hpc5, hdm5, hsp5, hs0_5, hs1_5⟩, hdom5, hoff5⟩ :=
    step_pureSL hR4 hloc4 (hpc4.trans (pcAt_eq_io rfl)) cWUv (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 1138) ∧
      (ms.data.dmem =⋆ FgFrame sp { st with u := uIn, v := vIn } ⋆ R) ∧
      ms.data.regs.get .sp = sp ∧ ms.data.regs.get .s0 = uIn ∧ ms.data.regs.get .s1 = vIn) (by
      unfold fgWorkerSwUvBody
      refine sl_sw (old := UInt32.ofBitVec st.u)
        (R := WordsAt sp st.bufA ⋆ WordsAt (sp + 36#32) st.bufG ⋆ WordsAt (sp + 72#32) st.bufB ⋆
          Eq ((UInt32.ofBitVec st.v).At (sp + 112#32)) ⋆
            Eq ((UInt32.ofBitVec st.q).At (sp + 116#32)) ⋆
          Eq ((UInt32.ofBitVec st.r).At (sp + 120#32)) ⋆
          Eq ((UInt32.ofBitVec (BitVec.ofNat 32 st.rem)).At (sp + 124#32)) ⋆
          Eq ((UInt32.ofBitVec st.ra).At (sp + 128#32)) ⋆
            Eq ((UInt32.ofBitVec st.modeWord).At (sp + 132#32)) ⋆
          Eq ((UInt32.ofBitVec st.delta).At (sp + 136#32)) ⋆
            Eq ((UInt32.ofBitVec st.pingWord).At (sp + 140#32)) ⋆
          Eq ((UInt32.ofBitVec st.dsRa).At (sp - 16#32)) ⋆ R)
        (by rw [hsp4, hdm4, hdm3]; unfold FgFrame at hmem; exact (congrFun (by ac_rfl) _).mp hmem)
        (by rw [hsp4]; exact isAligned_w32_add hspAl 108 (by decide)) fun d1 hd1 => ?_
      rw [show ks4.data.regs.get .sp + (108 : Int64).toBitVec.setWidth 32 =
        sp + 108#32 by rw [hsp4]; rfl, hs0_4] at hd1
      refine sl_sw (old := UInt32.ofBitVec st.v)
        (R := WordsAt sp st.bufA ⋆ WordsAt (sp + 36#32) st.bufG ⋆ WordsAt (sp + 72#32) st.bufB ⋆
          Eq ((UInt32.ofBitVec uIn).At (sp + 108#32)) ⋆
            Eq ((UInt32.ofBitVec st.q).At (sp + 116#32)) ⋆
          Eq ((UInt32.ofBitVec st.r).At (sp + 120#32)) ⋆
          Eq ((UInt32.ofBitVec (BitVec.ofNat 32 st.rem)).At (sp + 124#32)) ⋆
          Eq ((UInt32.ofBitVec st.ra).At (sp + 128#32)) ⋆
            Eq ((UInt32.ofBitVec st.modeWord).At (sp + 132#32)) ⋆
          Eq ((UInt32.ofBitVec st.delta).At (sp + 136#32)) ⋆
            Eq ((UInt32.ofBitVec st.pingWord).At (sp + 140#32)) ⋆
          Eq ((UInt32.ofBitVec st.dsRa).At (sp - 16#32)) ⋆ R)
        (by rw [hsp4]; exact (congrFun (by ac_rfl) _).mp hd1)
        (by rw [hsp4]; exact isAligned_w32_add hspAl 112 (by decide)) fun d2 hd2' => ?_
      rw [show ks4.data.regs.get .sp + (112 : Int64).toBitVec.setWidth 32 =
        sp + 112#32 by rw [hsp4]; rfl, hs1_4] at hd2'
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_io rfl, by
        unfold FgFrame; dsimp only [FgState.modeWord, FgState.pingWord]
        unfold FgState.modeWord FgState.pingWord at hd2'
        exact (congrFun (by ac_rfl) _).mp hd2', hsp4, hs0_4, hs1_4⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨hsh5f, hsh5e, hsh5fl⟩ := coreIoExec_comm_nil hE5
  have hloc5 := bioLocalSramDom_of_iff hloc4 hdom5
  obtain ⟨c6, sh6, ks6, hE6, hR6, hpc6, hr6, hdm6, hf6, _, hf6o, hev6, hfl6, hdom6, hoff6⟩ :=
    step_swPopFifo_ex (old := st.q) hR5 hloc5 hpc5 (Or.inl rfl) cSwQ (by decide)
      (R := WordsAt sp st.bufA ⋆ WordsAt (sp + 36#32) st.bufG ⋆ WordsAt (sp + 72#32) st.bufB ⋆
        Eq ((UInt32.ofBitVec uIn).At (sp + 108#32)) ⋆ Eq ((UInt32.ofBitVec vIn).At (sp + 112#32)) ⋆
        Eq ((UInt32.ofBitVec st.r).At (sp + 120#32)) ⋆
        Eq ((UInt32.ofBitVec (BitVec.ofNat 32 st.rem)).At (sp + 124#32)) ⋆
        Eq ((UInt32.ofBitVec st.ra).At (sp + 128#32)) ⋆
          Eq ((UInt32.ofBitVec st.modeWord).At (sp + 132#32)) ⋆
        Eq ((UInt32.ofBitVec st.delta).At (sp + 136#32)) ⋆
          Eq ((UInt32.ofBitVec st.pingWord).At (sp + 140#32)) ⋆
        Eq ((UInt32.ofBitVec st.dsRa).At (sp - 16#32)) ⋆ R)
      (by
        rw [hsp5]; unfold FgFrame at hdm5; dsimp only [FgState.modeWord,
          FgState.pingWord] at hdm5 ⊢; exact (congrFun (by ac_rfl) _).mp hdm5)
      (by rw [hsp5]; exact isAligned_w32_add hspAl 116 (by decide))
      (by rw [hsh5f]; exact hf4)
  rw [show ks5.data.regs.get .sp + (116 : Int64).toBitVec.setWidth 32 =
    sp + 116#32 by rw [hsp5]; rfl] at hdm6
  have hloc6 := bioLocalSramDom_of_iff hloc5 hdom6
  have hsp6 : ks6.data.regs.get .sp = sp := by rw [hr6]; exact hsp5
  obtain ⟨c7, sh7, ks7, hE7, hR7, hpc7, hr7, hdm7, hf7, _, hf7o, hev7, hfl7, hdom7, hoff7⟩ :=
    step_swPopFifo_ex (old := st.r) hR6 hloc6 (hpc6.trans (pcAt_eq_io rfl)) (Or.inl rfl) cSwR
      (by decide)
      (R := WordsAt sp st.bufA ⋆ WordsAt (sp + 36#32) st.bufG ⋆ WordsAt (sp + 72#32) st.bufB ⋆
        Eq ((UInt32.ofBitVec uIn).At (sp + 108#32)) ⋆ Eq ((UInt32.ofBitVec vIn).At (sp + 112#32)) ⋆
        Eq ((UInt32.ofBitVec qIn).At (sp + 116#32)) ⋆
        Eq ((UInt32.ofBitVec (BitVec.ofNat 32 st.rem)).At (sp + 124#32)) ⋆
        Eq ((UInt32.ofBitVec st.ra).At (sp + 128#32)) ⋆
          Eq ((UInt32.ofBitVec st.modeWord).At (sp + 132#32)) ⋆
        Eq ((UInt32.ofBitVec st.delta).At (sp + 136#32)) ⋆
          Eq ((UInt32.ofBitVec st.pingWord).At (sp + 140#32)) ⋆
        Eq ((UInt32.ofBitVec st.dsRa).At (sp - 16#32)) ⋆ R)
      (by rw [hsp6]; exact (congrFun (by ac_rfl) _).mp hdm6)
      (by rw [hsp6]; exact isAligned_w32_add hspAl 120 (by decide)) hf6
  rw [show ks6.data.regs.get .sp + (120 : Int64).toBitVec.setWidth 32 =
    sp + 120#32 by rw [hsp6]; rfl] at hdm7
  have hEw :=
    coreIoExec_chain (coreIoExec_chain (coreIoExec_chain_nilR
    (coreIoExec_chain hE3 hE4) hE5) hE6) hE7
  have hPw : ((([BitVec.ofNat 32 (2 * 1134)] ++ [BitVec.ofNat 32 (2 * 1135)]) ++
      blockPcs 0#32 (2 * 1136) fgWorkerSwUvBody) ++ [BitVec.ofNat 32 (2 * 1138)]) ++
      [BitVec.ofNat 32 (2 * 1139)] =
      [BitVec.ofNat 32 (2 * 1134), BitVec.ofNat 32 (2 * 1135)] ++
      blockPcs 0#32 (2 * 1136) fgWorkerSwUvBody ++
      [BitVec.ofNat 32 (2 * 1138), BitVec.ofNat 32 (2 * 1139)] := by
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hoffW : bioOffDmemPreserved 3 ks₀.data.dmem shared₀ sh7 :=
    bioOffDmemPreserved_trans'' (fun a =>
      by rw [hdom6 a, hdom5 a, hdm4, hdm3]) (by rw [hfl6, hsh5fl, hfl4, hfl3])
      (bioOffDmemPreserved_trans'' (fun a =>
        by rw [hdom5 a, hdm4, hdm3]) (by rw [hsh5fl, hfl4, hfl3])
        (bioOffDmemPreserved_trans'' (by intro a; rw [hdm4, hdm3]) (by rw [hfl4, hfl3])
          (bioOffDmemPreserved_trans'' (by intro a; rw [hdm3]) hfl3 hoff3 hoff4) hoff5) hoff6) hoff7
  refine ⟨c7, sh7, ks7, fun clks hlen => ?_, hR7, hpc7.trans (pcAt_eq_io rfl), ?_,
    by rw [hr7]; exact hsp6, by rw [hr7, hr6]; exact hs0_5, by rw [hr7, hr6]; exact hs1_5,
    hf7, fun f hf => by rw [hf7o f hf, hf6o f hf, hsh5f, hf4o f hf, hf3o f hf],
    by rw [hev7, hev6, hsh5e, hev4, hev3], by rw [hfl7, hfl6, hsh5fl, hfl4, hfl3],
    fun a => by rw [hdom7 a, hdom6 a, hdom5 a, hdm4, hdm3], hoffW⟩
  · have h := coreIoExec_castPcs (hEw clks (by rw [hPw]; exact hlen)) hPw
    simpa only [List.cons_append, List.nil_append] using h
  · unfold FgFrame; dsimp only [FgState.modeWord, FgState.pingWord]
    unfold FgState.modeWord FgState.pingWord at hdm7
    exact (congrFun (by ac_rfl) _).mp hdm7

private theorem fgWorkerPhaseA_master_io {sp : BitVec 32} {st : FgState}
    {d1 u1 v1 q1 r1 : BitVec 32} {es1 : List (BitVec 32)} {R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * 1118))
    (hspAl : isAligned .W32 sp = true) (hstWf : st.wf)
    (hsp : ks₀.data.regs.get .sp = sp)
    (hmem : ks₀.data.dmem =⋆ FgFrame sp st ⋆ R)
    (hf1 : (shared₀.fifos.get 1).entries = es1)
    (hcap1 : es1.length + 4 ≤ 8)
    (hds : divstepsNSwar st.delta (st.fBuf.headD 0#32) (st.bufG.headD 0#32) = (d1, u1, v1, q1,
      r1)) :
    let stMid : FgState :=
      { st with u := u1, v := v1, q := q1, r := r1,
                delta := d1, dsRa := BitVec.ofNat 32 (2 * 1124) }
    let pcs : List (BitVec 32) :=
      blockPcs 0#32 (2 * 1118) fgMasterPreBody ++ [BitVec.ofNat 32 (2 * 1123)] ++ dsNPcs ++
      blockPcs 0#32 (2 * 1124) fgMasterSaveBody ++
      [BitVec.ofNat 32 (2 * 1129), BitVec.ofNat 32 (2 * 1130),
       BitVec.ofNat 32 (2 * 1131), BitVec.ofNat 32 (2 * 1132), BitVec.ofNat 32 (2 * 1133)]
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = pcs.length →
        CoreIoExec 3 core₀ shared₀ clks core' shared'
          [.fifoPush 1 u1, .fifoPush 1 v1, .fifoPush 1 q1, .fifoPush 1 r1] pcs) ∧
      BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core' shared' ks' ∧
      ks'.pc = pcAt 0#32 (2 * 1140) ∧
      (ks'.data.dmem =⋆ FgFrame sp stMid ⋆ R) ∧
      ks'.data.regs.get .sp = sp ∧
      ks'.data.regs.get .s0 = u1 ∧ ks'.data.regs.get .s1 = v1 ∧
      (shared'.fifos.get 1).entries = es1 ++ [u1, v1, q1, r1] ∧
      (∀ f : FifoId, f ≠ 1 → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧
      shared'.filter = shared₀.filter ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 3 ks₀.data.dmem shared₀ shared' := by
  intro stMid pcs
  obtain ⟨_, _, _, cMPre, cJalDs, cMSave, cJmpDone, _, _, _⟩ := c3_fg_pure_chks
  obtain ⟨cP0, cP1, cP2, cP3, _, _, _, _, _, _, _⟩ := c3_fg_io_chks
  let f0 := st.fBuf.headD 0#32
  let g0 := st.bufG.headD 0#32
  have hMemFG : ∃ Rfg, ks₀.data.dmem =⋆
      Eq ((UInt32.ofBitVec st.delta).At (sp + 136#32)) ⋆
      Eq ((UInt32.ofBitVec st.pingWord).At (sp + 140#32)) ⋆
      Eq ((UInt32.ofBitVec f0).At (st.pingWord + sp)) ⋆
      Eq ((UInt32.ofBitVec g0).At (sp + 36#32)) ⋆ Rfg := by
    cases hA : st.bufA with
    | nil => have := hstWf.1; rw [hA] at this; simp at this
    | cons a0 aRest =>
      cases hG : st.bufG with
      | nil => have := hstWf.2.1; rw [hG] at this; simp at this
      | cons g0' gRest =>
        cases hB : st.bufB with
        | nil => have := hstWf.2.2; rw [hB] at this; simp at this
        | cons b0 bRest =>
          cases hping : st.ping
          · refine ⟨WordsAt (sp + 4#32) aRest ⋆ WordsAt (sp + 36#32 + 4#32) gRest ⋆
              WordsAt (sp + 72#32) (b0 :: bRest) ⋆
              Eq ((UInt32.ofBitVec st.u).At (sp + 108#32)) ⋆
                Eq ((UInt32.ofBitVec st.v).At (sp + 112#32)) ⋆
              Eq ((UInt32.ofBitVec st.q).At (sp + 116#32)) ⋆
                Eq ((UInt32.ofBitVec st.r).At (sp + 120#32)) ⋆
              Eq ((UInt32.ofBitVec (BitVec.ofNat 32 st.rem)).At (sp + 124#32)) ⋆
              Eq ((UInt32.ofBitVec st.ra).At (sp + 128#32)) ⋆
                Eq ((UInt32.ofBitVec st.modeWord).At (sp + 132#32)) ⋆
              Eq ((UInt32.ofBitVec st.dsRa).At (sp - 16#32)) ⋆ R, ?_⟩
            unfold FgFrame at hmem
            simp only [f0, g0, FgState.fBuf, FgState.pingWord, hping, hA, hG, hB,
              Bool.false_eq_true, ↓reduceIte, BitVec.zero_add, List.headD] at hmem ⊢
            rw [wordsAt_cons_io sp, wordsAt_cons_io (sp + 36#32)] at hmem
            exact (congrFun (by ac_rfl) _).mp hmem
          · refine ⟨WordsAt sp (a0 :: aRest) ⋆ WordsAt (sp + 36#32 + 4#32) gRest ⋆
              WordsAt (sp + 72#32 + 4#32) bRest ⋆
              Eq ((UInt32.ofBitVec st.u).At (sp + 108#32)) ⋆
                Eq ((UInt32.ofBitVec st.v).At (sp + 112#32)) ⋆
              Eq ((UInt32.ofBitVec st.q).At (sp + 116#32)) ⋆
                Eq ((UInt32.ofBitVec st.r).At (sp + 120#32)) ⋆
              Eq ((UInt32.ofBitVec (BitVec.ofNat 32 st.rem)).At (sp + 124#32)) ⋆
              Eq ((UInt32.ofBitVec st.ra).At (sp + 128#32)) ⋆
                Eq ((UInt32.ofBitVec st.modeWord).At (sp + 132#32)) ⋆
              Eq ((UInt32.ofBitVec st.dsRa).At (sp - 16#32)) ⋆ R, ?_⟩
            unfold FgFrame at hmem
            simp only [f0, g0, FgState.fBuf, FgState.pingWord, hping, hA, hG, hB,
              ↓reduceIte, List.headD] at hmem ⊢
            rw [wordsAt_cons_io (sp + 72#32), wordsAt_cons_io (sp + 36#32)] at hmem
            rw [BitVec.add_comm 72#32 sp]; exact (congrFun (by ac_rfl) _).mp hmem
  obtain ⟨Rfg, hMfg⟩ := hMemFG
  have hPingAl : isAligned .W32 (st.pingWord + sp) = true := by
    cases hping : st.ping <;> simp only [FgState.pingWord, hping, Bool.false_eq_true, ↓reduceIte]
    · rw [BitVec.zero_add]; exact hspAl
    · rw [BitVec.add_comm]; exact isAligned_w32_add hspAl 72 (by decide)
  obtain ⟨c3, sh3, ks3, hE3, hR3, ⟨hpc3, hdm3, ha0_3, ha1_3, ha2_3, hsp3⟩, _, hoff3⟩ :=
    step_pureSL hrel₀ hlocal₀ hpc₀ cMPre (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 1123) ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs.get .a0 = st.delta ∧ ms.data.regs.get .a1 = f0 ∧
      ms.data.regs.get .a2 = g0 ∧ ms.data.regs.get .sp = sp) (by
      unfold fgMasterPreBody
      refine sl_lw (v := st.delta)
        (R := Eq ((UInt32.ofBitVec st.pingWord).At (sp + 140#32)) ⋆
          Eq ((UInt32.ofBitVec f0).At (st.pingWord + sp)) ⋆
            Eq ((UInt32.ofBitVec g0).At (sp + 36#32)) ⋆ Rfg)
        (by rw [hsp]; exact (congrFun (by ac_rfl) _).mp hMfg)
        (by rw [hsp]; exact isAligned_w32_add hspAl 136 (by decide)) fun q1 hq1 => ?_
      refine sl_lw (v := st.pingWord)
        (R := Eq ((UInt32.ofBitVec st.delta).At (sp + 136#32)) ⋆
          Eq ((UInt32.ofBitVec f0).At (st.pingWord + sp)) ⋆
            Eq ((UInt32.ofBitVec g0).At (sp + 36#32)) ⋆ Rfg)
        (by rw [hq1]; rget_simp; rw [hsp]; exact (congrFun (by ac_rfl) _).mp hMfg)
        (by
          rw [hq1]; rget_simp; rw [hsp]; exact isAligned_w32_add hspAl 140
            (by decide)) fun q2 hq2 => ?_
      refine sl_add (v := st.pingWord + sp) (by rw [hq2, hq1]; rget_simp; rw [hsp]) fun q3 hq3 => ?_
      refine sl_lw (v := f0)
        (R := Eq ((UInt32.ofBitVec st.delta).At (sp + 136#32)) ⋆
          Eq ((UInt32.ofBitVec st.pingWord).At (sp + 140#32)) ⋆
          Eq ((UInt32.ofBitVec g0).At (sp + 36#32)) ⋆ Rfg)
        (by
          rw [hq3]; rget_simp; rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
            BitVec.add_zero]; exact (congrFun (by ac_rfl) _).mp hMfg)
        (by
          rw [hq3]; rget_simp; rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
            BitVec.add_zero]; exact hPingAl) fun q4 hq4 => ?_
      refine sl_lw (v := g0)
        (R := Eq ((UInt32.ofBitVec st.delta).At (sp + 136#32)) ⋆
          Eq ((UInt32.ofBitVec st.pingWord).At (sp + 140#32)) ⋆
          Eq ((UInt32.ofBitVec f0).At (st.pingWord + sp)) ⋆ Rfg)
        (by rw [hq4, hq3, hq2, hq1]; rget_simp; rw [hsp]; exact (congrFun (by ac_rfl) _).mp hMfg)
        (by
          rw [hq4, hq3, hq2, hq1]; rget_simp; rw [hsp]; exact isAligned_w32_add hspAl 36
            (by decide)) fun q5 hq5 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_io rfl, rfl,
        by rw [hq5, hq4, hq3, hq2, hq1]; rget_simp, by rw [hq5, hq4]; rget_simp,
        by rw [hq5]; rget_simp, by rw [hq5, hq4, hq3, hq2, hq1]; rget_simp; exact hsp⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨hsh3f, hsh3e, hsh3fl⟩ := coreIoExec_comm_nil hE3
  have hloc3 : BioLocalSramDom ks3.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdm3])
  obtain ⟨c4, sh4, ks4, hE4, hR4, hpc4, hr4, hdm4, _, hoff4⟩ :=
    step_pureJal hR3 hloc3 hpc3 cJalDs (tgtOff := 2 * 838) (by decide) (by decide)
  have ⟨hsh4f, hsh4e, hsh4fl⟩ := coreIoExec_comm_nil hE4
  have hloc4 : BioLocalSramDom ks4.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdm4, hdm3])
  have hRaDs : (BitVec.ofNat 32 (2 * 1123) + 2#32) = BitVec.ofNat 32 (2 * 1124) := by decide
  have hDiv5 := divstepsN_io (d := st.delta) (f := f0) (g := g0)
      (ra := BitVec.ofNat 32 (2 * 1124)) (oldRa := st.dsRa)
      (R := WordsAt sp st.bufA ⋆ WordsAt (sp + 36#32) st.bufG ⋆ WordsAt (sp + 72#32) st.bufB ⋆
        Eq ((UInt32.ofBitVec st.u).At (sp + 108#32)) ⋆
          Eq ((UInt32.ofBitVec st.v).At (sp + 112#32)) ⋆
        Eq ((UInt32.ofBitVec st.q).At (sp + 116#32)) ⋆
          Eq ((UInt32.ofBitVec st.r).At (sp + 120#32)) ⋆
        Eq ((UInt32.ofBitVec (BitVec.ofNat 32 st.rem)).At (sp + 124#32)) ⋆
        Eq ((UInt32.ofBitVec st.ra).At (sp + 128#32)) ⋆
          Eq ((UInt32.ofBitVec st.modeWord).At (sp + 132#32)) ⋆
        Eq ((UInt32.ofBitVec st.delta).At (sp + 136#32)) ⋆
          Eq ((UInt32.ofBitVec st.pingWord).At (sp + 140#32)) ⋆ R)
      hR4 hloc4 hpc4 hspAl (by decide)
      (by rw [hr4]; rget_simp; exact ha0_3) (by rw [hr4]; rget_simp; exact ha1_3)
      (by rw [hr4]; rget_simp; exact ha2_3) (by rw [hr4]; rget_simp; exact hsp3)
      (by rw [hr4]; rget_simp; exact hRaDs)
      (by rw [hdm4, hdm3]; unfold FgFrame at hmem; exact (congrFun (by ac_rfl) _).mp hmem)
  rw [hds] at hDiv5
  obtain ⟨c5, sh5, ks5, hE5, hR5, hpc5, hdm5, ha0_5, hs0_5, hs1_5, ht0_5, ht1_5, hsp5, _, hdom5,
    hoff5⟩ := hDiv5
  have ⟨hsh5f, hsh5e, hsh5fl⟩ := coreIoExec_comm_nil hE5
  have hloc5 := bioLocalSramDom_of_iff hloc4 hdom5
  have hpc5' : ks5.pc = pcAt 0#32 (2 * 1124) := by rw [hpc5]; decide
  obtain ⟨c6, sh6, ks6, hE6, hR6, ⟨hpc6, hdm6, hs0_6, hs1_6, ht0_6, ht1_6, hsp6⟩, hdom6, hoff6⟩ :=
    step_pureSL hR5 hloc5 hpc5' cMSave (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 1129) ∧ (ms.data.dmem =⋆ FgFrame sp stMid ⋆ R) ∧
      ms.data.regs.get .s0 = u1 ∧ ms.data.regs.get .s1 = v1 ∧
      ms.data.regs.get .t0 = q1 ∧ ms.data.regs.get .t1 = r1 ∧
      ms.data.regs.get .sp = sp) (by
      unfold fgMasterSaveBody
      refine sl_sw (old := UInt32.ofBitVec st.delta)
        (R := WordsAt sp st.bufA ⋆ WordsAt (sp + 36#32) st.bufG ⋆ WordsAt (sp + 72#32) st.bufB ⋆
          Eq ((UInt32.ofBitVec st.u).At (sp + 108#32)) ⋆
            Eq ((UInt32.ofBitVec st.v).At (sp + 112#32)) ⋆
          Eq ((UInt32.ofBitVec st.q).At (sp + 116#32)) ⋆
            Eq ((UInt32.ofBitVec st.r).At (sp + 120#32)) ⋆
          Eq ((UInt32.ofBitVec (BitVec.ofNat 32 st.rem)).At (sp + 124#32)) ⋆
          Eq ((UInt32.ofBitVec st.ra).At (sp + 128#32)) ⋆
            Eq ((UInt32.ofBitVec st.modeWord).At (sp + 132#32)) ⋆
          Eq ((UInt32.ofBitVec st.pingWord).At (sp + 140#32)) ⋆
          Eq ((UInt32.ofBitVec (BitVec.ofNat 32 (2 * 1124))).At (sp - 16#32)) ⋆ R)
        (by rw [hsp5]; exact (congrFun (by ac_rfl) _).mp hdm5)
        (by rw [hsp5]; exact isAligned_w32_add hspAl 136 (by decide)) fun d1' hd1 => ?_
      rw [show ks5.data.regs.get .sp + (136 : Int64).toBitVec.setWidth 32 =
        sp + 136#32 by rw [hsp5]; rfl, ha0_5] at hd1
      refine sl_sw (old := UInt32.ofBitVec st.u)
        (R := WordsAt sp st.bufA ⋆ WordsAt (sp + 36#32) st.bufG ⋆ WordsAt (sp + 72#32) st.bufB ⋆
          Eq ((UInt32.ofBitVec st.v).At (sp + 112#32)) ⋆
            Eq ((UInt32.ofBitVec st.q).At (sp + 116#32)) ⋆
          Eq ((UInt32.ofBitVec st.r).At (sp + 120#32)) ⋆
          Eq ((UInt32.ofBitVec (BitVec.ofNat 32 st.rem)).At (sp + 124#32)) ⋆
          Eq ((UInt32.ofBitVec st.ra).At (sp + 128#32)) ⋆
            Eq ((UInt32.ofBitVec st.modeWord).At (sp + 132#32)) ⋆
          Eq ((UInt32.ofBitVec d1).At (sp + 136#32)) ⋆
            Eq ((UInt32.ofBitVec st.pingWord).At (sp + 140#32)) ⋆
          Eq ((UInt32.ofBitVec (BitVec.ofNat 32 (2 * 1124))).At (sp - 16#32)) ⋆ R)
        (by rw [hsp5]; exact (congrFun (by ac_rfl) _).mp hd1)
        (by rw [hsp5]; exact isAligned_w32_add hspAl 108 (by decide)) fun d2 hd2' => ?_
      rw [show ks5.data.regs.get .sp + (108 : Int64).toBitVec.setWidth 32 =
        sp + 108#32 by rw [hsp5]; rfl, hs0_5] at hd2'
      refine sl_sw (old := UInt32.ofBitVec st.v)
        (R := WordsAt sp st.bufA ⋆ WordsAt (sp + 36#32) st.bufG ⋆ WordsAt (sp + 72#32) st.bufB ⋆
          Eq ((UInt32.ofBitVec u1).At (sp + 108#32)) ⋆
            Eq ((UInt32.ofBitVec st.q).At (sp + 116#32)) ⋆
          Eq ((UInt32.ofBitVec st.r).At (sp + 120#32)) ⋆
          Eq ((UInt32.ofBitVec (BitVec.ofNat 32 st.rem)).At (sp + 124#32)) ⋆
          Eq ((UInt32.ofBitVec st.ra).At (sp + 128#32)) ⋆
            Eq ((UInt32.ofBitVec st.modeWord).At (sp + 132#32)) ⋆
          Eq ((UInt32.ofBitVec d1).At (sp + 136#32)) ⋆
            Eq ((UInt32.ofBitVec st.pingWord).At (sp + 140#32)) ⋆
          Eq ((UInt32.ofBitVec (BitVec.ofNat 32 (2 * 1124))).At (sp - 16#32)) ⋆ R)
        (by rw [hsp5]; exact (congrFun (by ac_rfl) _).mp hd2')
        (by rw [hsp5]; exact isAligned_w32_add hspAl 112 (by decide)) fun d3 hd3 => ?_
      rw [show ks5.data.regs.get .sp + (112 : Int64).toBitVec.setWidth 32 =
        sp + 112#32 by rw [hsp5]; rfl, hs1_5] at hd3
      refine sl_sw (old := UInt32.ofBitVec st.q)
        (R := WordsAt sp st.bufA ⋆ WordsAt (sp + 36#32) st.bufG ⋆ WordsAt (sp + 72#32) st.bufB ⋆
          Eq ((UInt32.ofBitVec u1).At (sp + 108#32)) ⋆ Eq ((UInt32.ofBitVec v1).At (sp + 112#32)) ⋆
          Eq ((UInt32.ofBitVec st.r).At (sp + 120#32)) ⋆
          Eq ((UInt32.ofBitVec (BitVec.ofNat 32 st.rem)).At (sp + 124#32)) ⋆
          Eq ((UInt32.ofBitVec st.ra).At (sp + 128#32)) ⋆
            Eq ((UInt32.ofBitVec st.modeWord).At (sp + 132#32)) ⋆
          Eq ((UInt32.ofBitVec d1).At (sp + 136#32)) ⋆
            Eq ((UInt32.ofBitVec st.pingWord).At (sp + 140#32)) ⋆
          Eq ((UInt32.ofBitVec (BitVec.ofNat 32 (2 * 1124))).At (sp - 16#32)) ⋆ R)
        (by rw [hsp5]; exact (congrFun (by ac_rfl) _).mp hd3)
        (by rw [hsp5]; exact isAligned_w32_add hspAl 116 (by decide)) fun d4 hd4 => ?_
      rw [show ks5.data.regs.get .sp + (116 : Int64).toBitVec.setWidth 32 =
        sp + 116#32 by rw [hsp5]; rfl, ht0_5] at hd4
      refine sl_sw (old := UInt32.ofBitVec st.r)
        (R := WordsAt sp st.bufA ⋆ WordsAt (sp + 36#32) st.bufG ⋆ WordsAt (sp + 72#32) st.bufB ⋆
          Eq ((UInt32.ofBitVec u1).At (sp + 108#32)) ⋆ Eq ((UInt32.ofBitVec v1).At (sp + 112#32)) ⋆
          Eq ((UInt32.ofBitVec q1).At (sp + 116#32)) ⋆
          Eq ((UInt32.ofBitVec (BitVec.ofNat 32 st.rem)).At (sp + 124#32)) ⋆
          Eq ((UInt32.ofBitVec st.ra).At (sp + 128#32)) ⋆
            Eq ((UInt32.ofBitVec st.modeWord).At (sp + 132#32)) ⋆
          Eq ((UInt32.ofBitVec d1).At (sp + 136#32)) ⋆
            Eq ((UInt32.ofBitVec st.pingWord).At (sp + 140#32)) ⋆
          Eq ((UInt32.ofBitVec (BitVec.ofNat 32 (2 * 1124))).At (sp - 16#32)) ⋆ R)
        (by rw [hsp5]; exact (congrFun (by ac_rfl) _).mp hd4)
        (by rw [hsp5]; exact isAligned_w32_add hspAl 120 (by decide)) fun d5 hd5 => ?_
      rw [show ks5.data.regs.get .sp + (120 : Int64).toBitVec.setWidth 32 =
        sp + 120#32 by rw [hsp5]; rfl, ht1_5] at hd5
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_io rfl, by
        unfold FgFrame; dsimp only [stMid, FgState.modeWord, FgState.pingWord]
        unfold FgState.modeWord FgState.pingWord at hd5
        exact (congrFun (by ac_rfl) _).mp hd5,
        hs0_5, hs1_5, ht0_5, ht1_5, hsp5⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨hsh6f, hsh6e, hsh6fl⟩ := coreIoExec_comm_nil hE6
  have hf6_1 : (sh6.fifos.get 1).entries = es1 := by rw [hsh6f, hsh5f, hsh4f, hsh3f]; exact hf1
  obtain ⟨c7, sh7, ks7, hE7, hR7, hpc7, hd7, hf7, hf7o, hev7, hfl7, hoff7⟩ :=
    step_pushFifo_ex (v := u1) hR6 hpc6 (Or.inl rfl) cP0 (by decide) hs0_6 hf6_1 (by omega)
  obtain ⟨c8, sh8, ks8, hE8, hR8, hpc8, hd8, hf8, hf8o, hev8, hfl8, hoff8⟩ :=
    step_pushFifo_ex (v := v1) hR7 (hpc7.trans (pcAt_eq_io rfl)) (Or.inl rfl) cP1 (by decide)
      (by rw [hd7]; exact hs1_6) hf7 (by simp; omega)
  obtain ⟨c9, sh9, ks9, hE9, hR9, hpc9, hd9, hf9, hf9o, hev9, hfl9, hoff9⟩ :=
    step_pushFifo_ex (v := q1) hR8 (hpc8.trans (pcAt_eq_io rfl)) (Or.inl rfl) cP2 (by decide)
      (by rw [hd8, hd7]; exact ht0_6) hf8 (by simp; omega)
  obtain ⟨c10, sh10, ks10, hE10, hR10, hpc10, hd10, hf10, hf10o, hev10, hfl10, hoff10⟩ :=
    step_pushFifo_ex (v := r1) hR9 (hpc9.trans (pcAt_eq_io rfl)) (Or.inl rfl) cP3 (by decide)
      (by rw [hd9, hd8, hd7]; exact ht1_6) hf9 (by simp; omega)
  have hdm10 : ks10.data.dmem = ks6.data.dmem := by rw [hd10, hd9, hd8, hd7]
  have hloc10 : BioLocalSramDom ks10.data.dmem :=
    bioLocalSramDom_of_iff (bioLocalSramDom_of_iff hloc5 hdom6) (by intro a; rw [hdm10])
  obtain ⟨c11, sh11, ks11, hE11, hR11, hpc11, hr11, hdm11, _, hoff11⟩ :=
    step_pureJal hR10 hloc10 (hpc10.trans (pcAt_eq_io rfl)) cJmpDone (tgtOff := 2 * 1140)
      (by decide) (by decide)
  have ⟨hsh11f, hsh11e, hsh11fl⟩ := coreIoExec_comm_nil hE11
  rw [RegFile.set_x0] at hr11
  have hEm := coreIoExec_chain_nilR (coreIoExec_chain (coreIoExec_chain (coreIoExec_chain
    (coreIoExec_chain_nilL (coreIoExec_chain_nilR (coreIoExec_chain_nilR
      (coreIoExec_chain_nilR hE3 hE4) hE5) hE6) hE7) hE8) hE9) hE10) hE11
  have hPm : (((((((blockPcs 0#32 (2 * 1118) fgMasterPreBody ++ [BitVec.ofNat 32 (2 * 1123)]) ++
      dsNPcs) ++ blockPcs 0#32 (2 * 1124) fgMasterSaveBody) ++ [BitVec.ofNat 32 (2 * 1129)]) ++
      [BitVec.ofNat 32 (2 * 1130)]) ++ [BitVec.ofNat 32 (2 * 1131)]) ++
        [BitVec.ofNat 32 (2 * 1132)]) ++
      [BitVec.ofNat 32 (2 * 1133)] = pcs := by
    simp only [pcs, List.append_assoc, List.cons_append, List.nil_append]
  have hoffM : bioOffDmemPreserved 3 ks₀.data.dmem shared₀ sh11 := by
    have htr := fun {dm₁ : Mem 32} {sh₁ sh₂ : BioSharedState}
        (hd : ∀ a, a ∈ dm₁ ↔ a ∈ ks₀.data.dmem) (hf : sh₁.filter = shared₀.filter)
        (h1 : bioOffDmemPreserved 3 ks₀.data.dmem shared₀ sh₁)
        (h2 : bioOffDmemPreserved 3 dm₁ sh₁ sh₂) =>
        bioOffDmemPreserved_trans'' hd hf h1 h2
    have d5 : ∀ a, a ∈ ks5.data.dmem ↔ a ∈ ks₀.data.dmem := fun a => by rw [hdom5 a, hdm4, hdm3]
    have d6 : ∀ a, a ∈ ks6.data.dmem ↔ a ∈ ks₀.data.dmem := fun a => by rw [hdom6 a, d5 a]
    have f4 : sh4.filter = shared₀.filter := by rw [hsh4fl, hsh3fl]
    have f5 : sh5.filter = shared₀.filter := by rw [hsh5fl, f4]
    have f6 : sh6.filter = shared₀.filter := by rw [hsh6fl, f5]
    have f7 : sh7.filter = shared₀.filter := by rw [hfl7, f6]
    have f8 : sh8.filter = shared₀.filter := by rw [hfl8, f7]
    have f9 : sh9.filter = shared₀.filter := by rw [hfl9, f8]
    exact htr (fun a => by rw [hdm10, d6 a]) (by rw [hfl10, f9])
      (htr (fun a => by rw [hd9, hd8, hd7, d6 a]) f9
        (htr (fun a => by rw [hd8, hd7, d6 a]) f8
          (htr (fun a => by rw [hd7, d6 a]) f7
            (htr d6 f6 (htr d5 f5 (htr (fun a => by rw [hdm4, hdm3]) f4
              (htr (fun a => by rw [hdm3]) hsh3fl hoff3 hoff4) hoff5) hoff6) hoff7)
            hoff8) hoff9) hoff10) hoff11
  refine ⟨c11, sh11, ks11, fun clks hlen => ?_, hR11, hpc11,
    by rw [hdm11, hdm10]; exact hdm6,
    by rw [hr11, hd10, hd9, hd8, hd7]; exact hsp6,
    by rw [hr11, hd10, hd9, hd8, hd7]; exact hs0_6,
    by rw [hr11, hd10, hd9, hd8, hd7]; exact hs1_6,
    by rw [hsh11f, hf10]; simp only [List.append_assoc, List.cons_append, List.nil_append],
    fun f hf =>
      by rw [hsh11f, hf10o f hf, hf9o f hf, hf8o f hf, hf7o f hf, hsh6f, hsh5f, hsh4f, hsh3f],
    by rw [hsh11e, hev10, hev9, hev8, hev7, hsh6e, hsh5e, hsh4e, hsh3e],
    by rw [hsh11fl, hfl10, hfl9, hfl8, hfl7, hsh6fl, hsh5fl, hsh4fl, hsh3fl],
    fun a => by rw [hdm11, hdm10, hdom6 a, hdom5 a, hdm4, hdm3], hoffM⟩
  have h := coreIoExec_castPcs (hEm clks (by rw [hPm]; exact hlen)) hPm
  simpa only [List.cons_append, List.nil_append] using h

/-- `fg_worker` Phase A (`0x08b8 .. 0x08ee`, halfwords `1116..1143`):
dispatches master (`divsteps_n` + push 4w to `x17`) vs worker (pop 4w from `x19`),
decrements `rem`, and branches to `.Lfgw_last` (`2 * 1186`) if `rem = 1` else `2 * 1144`. -/
theorem fgWorkerPhaseA_io {sp : BitVec 32} {st : FgState}
    {uIn vIn qIn rIn : BitVec 32} {es1 rest3 : List (BitVec 32)} {R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * 1116))
    (hspAl : isAligned .W32 sp = true) (hstWf : st.wf)
    (hrem1 : 1 ≤ st.rem) (hremLt : st.rem ≤ 20)
    (hsp : ks₀.data.regs.get .sp = sp)
    (hmem : ks₀.data.dmem =⋆ FgFrame sp st ⋆ R)
    (hf1 : (shared₀.fifos.get 1).entries = es1)
    (hcap1 : st.mode = true → es1.length + 4 ≤ 8)
    (hpop3 : st.mode = false → (shared₀.fifos.get 3).entries = [uIn, vIn, qIn, rIn] ++ rest3) :
    let f0 := st.fBuf.headD 0#32
    let g0 := st.bufG.headD 0#32
    let ds := divstepsNSwar st.delta f0 g0
    let d' := if st.mode then ds.1 else st.delta
    let u' := if st.mode then ds.2.1 else uIn
    let v' := if st.mode then ds.2.2.1 else vIn
    let q' := if st.mode then ds.2.2.2.1 else qIn
    let r' := if st.mode then ds.2.2.2.2 else rIn
    let dsRa' := if st.mode then BitVec.ofNat 32 (2 * 1124) else st.dsRa
    let stA : FgState :=
      { st with u := u', v := v', q := q', r := r', rem := st.rem - 1, delta := d', dsRa := dsRa' }
    let opsA : List BioIoOp :=
      if st.mode then [.fifoPush 1 u', .fifoPush 1 v', .fifoPush 1 q', .fifoPush 1 r']
      else [.fifoPop 3 uIn, .fifoPop 3 vIn, .fifoPop 3 qIn, .fifoPop 3 rIn]
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = (fgPhaseAPcs st.mode).length →
        CoreIoExec 3 core₀ shared₀ clks core' shared' opsA (fgPhaseAPcs st.mode)) ∧
      BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core' shared' ks' ∧
      ks'.pc = pcAt 0#32 (if st.rem == 1 then 2 * 1186 else 2 * 1144) ∧
      (ks'.data.dmem =⋆ FgFrame sp stA ⋆ R) ∧
      ks'.data.regs.get .sp = sp ∧
      ks'.data.regs.get .s0 = u' ∧ ks'.data.regs.get .s1 = v' ∧
      (st.mode = true → (shared'.fifos.get 1).entries = es1 ++ [u', v', q', r'] ∧
        ∀ f : FifoId, f ≠ 1 → shared'.fifos.get f = shared₀.fifos.get f) ∧
      (st.mode = false → (shared'.fifos.get 3).entries = rest3 ∧
        ∀ f : FifoId, f ≠ 3 → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧
      shared'.filter = shared₀.filter ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 3 ks₀.data.dmem shared₀ shared' := by
  intro f0 g0 ds d' u' v' q' r' dsRa' stA opsA
  obtain ⟨_, cLwMode, cBeqMode, _, _, _, _, _, cDec, cBeqLast⟩ := c3_fg_pure_chks
  obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, ha3_1, hsp1⟩, _, hoff1⟩ :=
    step_pureSL hrel₀ hlocal₀ hpc₀ cLwMode (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 1117) ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs.get .a3 = st.modeWord ∧ ms.data.regs.get .sp = sp) (by
      refine sl_lw (v := st.modeWord)
        (R := WordsAt sp st.bufA ⋆ WordsAt (sp + 36#32) st.bufG ⋆ WordsAt (sp + 72#32) st.bufB ⋆
          Eq ((UInt32.ofBitVec st.u).At (sp + 108#32)) ⋆
            Eq ((UInt32.ofBitVec st.v).At (sp + 112#32)) ⋆
          Eq ((UInt32.ofBitVec st.q).At (sp + 116#32)) ⋆
            Eq ((UInt32.ofBitVec st.r).At (sp + 120#32)) ⋆
          Eq ((UInt32.ofBitVec (BitVec.ofNat 32 st.rem)).At (sp + 124#32)) ⋆
          Eq ((UInt32.ofBitVec st.ra).At (sp + 128#32)) ⋆
          Eq ((UInt32.ofBitVec st.delta).At (sp + 136#32)) ⋆
          Eq ((UInt32.ofBitVec st.pingWord).At (sp + 140#32)) ⋆
          Eq ((UInt32.ofBitVec st.dsRa).At (sp - 16#32)) ⋆ R)
        (by rw [hsp]; unfold FgFrame at hmem; exact (congrFun (by ac_rfl) _).mp hmem)
        (by rw [hsp]; exact isAligned_w32_add hspAl 132 (by decide)) fun q1 hq1 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_io rfl, rfl, by rw [hq1]; rget_simp,
        by rw [hq1]; rget_simp; exact hsp⟩, ?_⟩
      simp only [fetchPcsOfLeak, blockPcs, List.nil_append])
  have ⟨hsh1f, hsh1e, hsh1fl⟩ := coreIoExec_comm_nil hE1
  have hloc1 : BioLocalSramDom ks1.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdm1])
  obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hd2, _, hoff2⟩ :=
    step_pureBeq hR1 hloc1 hpc1 cBeqMode (tgtOff := 2 * 1134) (by decide) (by decide)
  have ⟨hsh2f, hsh2e, hsh2fl⟩ := coreIoExec_comm_nil hE2
  have hr2 : ks2.data.regs = ks1.data.regs := congrArg MachineData.regs hd2
  have hdm2 : ks2.data.dmem = ks₀.data.dmem := (congrArg MachineData.dmem hd2).trans hdm1
  have hloc2 : BioLocalSramDom ks2.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdm2])
  let stMid : FgState := { st with u := u', v := v', q := q', r := r', delta := d', dsRa := dsRa' }
  let branchPcs : List (BitVec 32) :=
    if st.mode then
      blockPcs 0#32 (2 * 1118) fgMasterPreBody ++ [BitVec.ofNat 32 (2 * 1123)] ++ dsNPcs ++
      blockPcs 0#32 (2 * 1124) fgMasterSaveBody ++
      [BitVec.ofNat 32 (2 * 1129), BitVec.ofNat 32 (2 * 1130),
       BitVec.ofNat 32 (2 * 1131), BitVec.ofNat 32 (2 * 1132), BitVec.ofNat 32 (2 * 1133)]
    else
      [BitVec.ofNat 32 (2 * 1134), BitVec.ofNat 32 (2 * 1135)] ++
      blockPcs 0#32 (2 * 1136) fgWorkerSwUvBody ++
      [BitVec.ofNat 32 (2 * 1138), BitVec.ofNat 32 (2 * 1139)]
  have hBranch : ∃ cM shM ksM,
      (∀ clks : List (BitVec 30), clks.length = branchPcs.length →
        CoreIoExec 3 c2 sh2 clks cM shM opsA branchPcs) ∧
      BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 cM shM ksM ∧
      ksM.pc = pcAt 0#32 (2 * 1140) ∧
      (ksM.data.dmem =⋆ FgFrame sp stMid ⋆ R) ∧
      ksM.data.regs.get .sp = sp ∧
      ksM.data.regs.get .s0 = u' ∧ ksM.data.regs.get .s1 = v' ∧
      (st.mode = true → (shM.fifos.get 1).entries = es1 ++ [u', v', q', r'] ∧
        ∀ f : FifoId, f ≠ 1 → shM.fifos.get f = shared₀.fifos.get f) ∧
      (st.mode = false → (shM.fifos.get 3).entries = rest3 ∧
        ∀ f : FifoId, f ≠ 3 → shM.fifos.get f = shared₀.fifos.get f) ∧
      shM.eventBits = shared₀.eventBits ∧
      shM.filter = shared₀.filter ∧
      (∀ a, a ∈ ksM.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 3 ks2.data.dmem sh2 shM := by
    cases hmode : st.mode
    · have hpc2' : ks2.pc = pcAt 0#32 (2 * 1134) := by
        have hm0 : st.modeWord = 0#32 := by simp [FgState.modeWord, hmode]
        rw [hpc2, ha3_1, hm0, RegFile.get_x0,
          show ((0#32 : BitVec 32) == 0#32) = true from rfl, ite_eq_left rfl]
      obtain ⟨cM, shM, ksM, hEM, hRM, hpcM, hdmM, hspM, hs0M, hs1M, hf3M, hf3Mo, hevM, hflM, hdomM,
        hoffM⟩ :=
        fgWorkerPhaseA_worker_io (R := R) hR2 hloc2 hpc2' hspAl (by rw [hr2]; exact hsp1)
          (by rw [hdm2]; exact hmem) (by rw [hsh2f, hsh1f]; simpa using hpop3 hmode)
      refine ⟨cM, shM, ksM, ?_, hRM, hpcM, ?_, hspM, ?_, ?_,
        fun ht => absurd ht (by simp), fun _ => ⟨hf3M, fun f hf =>
          by rw [hf3Mo f hf, hsh2f, hsh1f]⟩,
        by rw [hevM, hsh2e, hsh1e], by rw [hflM, hsh2fl, hsh1fl],
        fun a => by rw [hdomM a, hdm2], hoffM⟩
      · simpa only [branchPcs, opsA, hmode, Bool.false_eq_true, ↓reduceIte] using hEM
      · simpa only [stMid, d', u', v', q', r', dsRa', hmode, Bool.false_eq_true,
          ↓reduceIte] using hdmM
      · simpa only [u', hmode, Bool.false_eq_true, ↓reduceIte] using hs0M
      · simpa only [v', hmode, Bool.false_eq_true, ↓reduceIte] using hs1M
    · have hpc2' : ks2.pc = pcAt 0#32 (2 * 1118) := by
        have hm1 : st.modeWord = 1#32 := by simp [FgState.modeWord, hmode]
        rewrite [hpc2, ha3_1, hm1, RegFile.get_x0,
          show ((1#32 : BitVec 32) == 0#32) = false from rfl, ite_eq_right Bool.false_ne_true]
        exact pcAt_eq_io rfl
      obtain ⟨cM, shM, ksM, hEM, hRM, hpcM, hdmM, hspM, hs0M, hs1M, hf1M, hf1Mo, hevM, hflM, hdomM,
        hoffM⟩ :=
        fgWorkerPhaseA_master_io (R := R) hR2 hloc2 hpc2' hspAl hstWf (by rw [hr2]; exact hsp1)
          (by rw [hdm2]; exact hmem) (by rw [hsh2f, hsh1f]; exact hf1) (hcap1 hmode)
          (prod5_eta ds)
      have hu : u' = ds.2.1 := by dsimp only [u']; rw [hmode]; rfl
      have hv : v' = ds.2.2.1 := by dsimp only [v']; rw [hmode]; rfl
      have hq : q' = ds.2.2.2.1 := by dsimp only [q']; rw [hmode]; rfl
      have hr' : r' = ds.2.2.2.2 := by dsimp only [r']; rw [hmode]; rfl
      have hd' : d' = ds.1 := by dsimp only [d']; rw [hmode]; rfl
      have hra' : dsRa' = BitVec.ofNat 32 (2 * 1124) := by dsimp only [dsRa']; rw [hmode]; rfl
      have hstM : stMid =
          { st with u := ds.2.1, v := ds.2.2.1, q := ds.2.2.2.1,
                    r := ds.2.2.2.2, delta := ds.1, dsRa := BitVec.ofNat 32 (2 * 1124) } := by
        dsimp only [stMid]; rw [hu, hv, hq, hr', hd', hra']
      have hopsM : opsA = [.fifoPush 1 ds.2.1, .fifoPush 1 ds.2.2.1,
          .fifoPush 1 ds.2.2.2.1, .fifoPush 1 ds.2.2.2.2] := by
        dsimp only [opsA]; rw [hmode, hu, hv, hq, hr']; rfl
      have hbrM : branchPcs =
          blockPcs 0#32 (2 * 1118) fgMasterPreBody ++ [BitVec.ofNat 32 (2 * 1123)] ++ dsNPcs ++
          blockPcs 0#32 (2 * 1124) fgMasterSaveBody ++
          [BitVec.ofNat 32 (2 * 1129), BitVec.ofNat 32 (2 * 1130),
           BitVec.ofNat 32 (2 * 1131), BitVec.ofNat 32 (2 * 1132), BitVec.ofNat 32 (2 * 1133)] := by
        dsimp only [branchPcs]; rw [hmode]; rfl
      refine ⟨cM, shM, ksM, ?_, hRM, hpcM, by rw [hstM]; exact hdmM, hspM,
        by rw [hu]; exact hs0M, by rw [hv]; exact hs1M,
        fun _ => ⟨by rw [hu, hv, hq, hr']; exact hf1M,
          fun f hf => by rw [hf1Mo f hf, hsh2f, hsh1f]⟩,
        fun hf => absurd hf (by simp),
        by rw [hevM, hsh2e, hsh1e], by rw [hflM, hsh2fl, hsh1fl],
        fun a => by rw [hdomM a, hdm2], hoffM⟩
      rw [hbrM, hopsM]; exact hEM
  obtain ⟨cM, shM, ksM, hEM, hRM, hpcM, hdmM, hspM, hs0M, hs1M, hf1M, hf3M, hevM, hflM, hdomM,
    hoffM⟩ := hBranch
  have hlocM := bioLocalSramDom_of_iff hlocal₀ hdomM
  -- 3. Decrement rem (1140..1142) & branch BEQ a5, x0, +86 (1143)
  obtain ⟨cD, shD, ksD, hED, hRD, ⟨hpcD, hdmD, ha5D, hspD, hs0D, hs1D⟩, hdomD, hoffD⟩ :=
    step_pureSL hRM hlocM hpcM cDec (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 1143) ∧ (ms.data.dmem =⋆ FgFrame sp stA ⋆ R) ∧
      ms.data.regs.get .a5 = BitVec.ofNat 32 (st.rem - 1) ∧
      ms.data.regs.get .sp = sp ∧ ms.data.regs.get .s0 = u' ∧ ms.data.regs.get .s1 = v') (by
      unfold fgDecBody
      refine sl_lw (v := BitVec.ofNat 32 st.rem)
        (R := WordsAt sp stMid.bufA ⋆ WordsAt (sp + 36#32) stMid.bufG ⋆
          WordsAt (sp + 72#32) stMid.bufB ⋆
          Eq ((UInt32.ofBitVec stMid.u).At (sp + 108#32)) ⋆
            Eq ((UInt32.ofBitVec stMid.v).At (sp + 112#32)) ⋆
          Eq ((UInt32.ofBitVec stMid.q).At (sp + 116#32)) ⋆
            Eq ((UInt32.ofBitVec stMid.r).At (sp + 120#32)) ⋆
          Eq ((UInt32.ofBitVec stMid.ra).At (sp + 128#32)) ⋆
            Eq ((UInt32.ofBitVec stMid.modeWord).At (sp + 132#32)) ⋆
          Eq ((UInt32.ofBitVec stMid.delta).At (sp + 136#32)) ⋆
            Eq ((UInt32.ofBitVec stMid.pingWord).At (sp + 140#32)) ⋆
          Eq ((UInt32.ofBitVec stMid.dsRa).At (sp - 16#32)) ⋆ R)
        (by rw [hspM]; unfold FgFrame at hdmM; exact (congrFun (by ac_rfl) _).mp hdmM)
        (by rw [hspM]; exact isAligned_w32_add hspAl 124 (by decide)) fun q1 hq1 => ?_
      refine sl_addi (v := BitVec.ofNat 32 (st.rem - 1))
        (by rw [hq1]; rget_simp; exact bv32_dec_io hrem1) fun q2 hq2 => ?_
      refine sl_sw (old := UInt32.ofBitVec (BitVec.ofNat 32 st.rem))
        (R := WordsAt sp stMid.bufA ⋆ WordsAt (sp + 36#32) stMid.bufG ⋆
          WordsAt (sp + 72#32) stMid.bufB ⋆
          Eq ((UInt32.ofBitVec stMid.u).At (sp + 108#32)) ⋆
            Eq ((UInt32.ofBitVec stMid.v).At (sp + 112#32)) ⋆
          Eq ((UInt32.ofBitVec stMid.q).At (sp + 116#32)) ⋆
            Eq ((UInt32.ofBitVec stMid.r).At (sp + 120#32)) ⋆
          Eq ((UInt32.ofBitVec stMid.ra).At (sp + 128#32)) ⋆
            Eq ((UInt32.ofBitVec stMid.modeWord).At (sp + 132#32)) ⋆
          Eq ((UInt32.ofBitVec stMid.delta).At (sp + 136#32)) ⋆
            Eq ((UInt32.ofBitVec stMid.pingWord).At (sp + 140#32)) ⋆
          Eq ((UInt32.ofBitVec stMid.dsRa).At (sp - 16#32)) ⋆ R)
        (by
          rw [hq2, hq1]; rget_simp; rw [hspM]; unfold FgFrame at hdmM; exact (congrFun
            (by ac_rfl) _).mp hdmM)
        (by
          rw [hq2, hq1]; rget_simp; rw [hspM]; exact isAligned_w32_add hspAl 124
            (by decide)) fun d1 hd1 => ?_
      rw [show q2.get .sp + (124 : Int64).toBitVec.setWidth 32 =
        sp + 124#32 by rw [hq2, hq1]; rget_simp; rw [hspM]; rfl,
          show q2.get .a5 = BitVec.ofNat 32 (st.rem - 1) by rw [hq2]; rget_simp] at hd1
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_io rfl,
        by unfold FgFrame; exact (congrFun (by ac_rfl) _).mp hd1,
        by rw [hq2]; rget_simp, by rw [hq2, hq1]; rget_simp; exact hspM,
        by rw [hq2, hq1]; rget_simp; exact hs0M, by rw [hq2, hq1]; rget_simp; exact hs1M⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨hshDf, hshDe, hshDfl⟩ := coreIoExec_comm_nil hED
  have hlocD := bioLocalSramDom_of_iff hlocM hdomD
  obtain ⟨cF, shF, ksF, hEF, hRF, hpcF, hdF, _, hoffF⟩ :=
    step_pureBeq hRD hlocD hpcD cBeqLast (tgtOff := 2 * 1186) (by decide) (by decide)
  have ⟨hshFf, hshFe, hshFfl⟩ := coreIoExec_comm_nil hEF
  have hpcF' : ksF.pc = pcAt 0#32 (if st.rem == 1 then 2 * 1186 else 2 * 1144) := by
    rw [hpcF, ha5D, RegFile.get_x0]
    by_cases hr1 : st.rem = 1
    · rw [hr1, show (1 - 1 : Nat) = 0 from rfl, show ((1 == 1) : Bool) = true from rfl,
        show ((0#32 : BitVec 32) == 0#32) = true from rfl, ite_eq_left rfl, ite_eq_left rfl]
    · have hne0 := bv32_ne_zero_io (by omega : 0 < st.rem - 1) (by omega)
      have hbe : (st.rem == 1) = false := beq_false_of_ne hr1
      rewrite [beq_false_of_ne hne0, hbe, ite_eq_right Bool.false_ne_true,
        ite_eq_right Bool.false_ne_true]
      exact pcAt_eq_io rfl
  have hEall := coreIoExec_chain_nilR (coreIoExec_chain_nilR (coreIoExec_chain_nilL
    (coreIoExec_chain_nilR hE1 hE2) hEM) hED) hEF
  have h1116 : blockPcs 0#32 (2 * 1116) [(2, ⟨.LW .a3 ⟨.sp,
    .int64 132⟩⟩)] = [BitVec.ofNat 32 (2 * 1116)] := by
    simp only [blockPcs, BitVec.zero_add]
  have hPcs : ((((blockPcs 0#32 (2 * 1116) [(2, ⟨.LW .a3 ⟨.sp, .int64 132⟩⟩)] ++
      [BitVec.ofNat 32 (2 * 1117)]) ++ branchPcs) ++ blockPcs 0#32 (2 * 1140) fgDecBody) ++
      [BitVec.ofNat 32 (2 * 1143)]) = fgPhaseAPcs st.mode := by
    rw [h1116]; simp only [fgPhaseAPcs, branchPcs, List.append_assoc, List.cons_append,
      List.nil_append]
  have hoffAll : bioOffDmemPreserved 3 ks₀.data.dmem shared₀ shF :=
    bioOffDmemPreserved_trans'' (fun a => by rw [hdomD a, hdomM a]) (by rw [hshDfl, hflM])
      (bioOffDmemPreserved_trans'' hdomM hflM
        (bioOffDmemPreserved_trans'' (by intro a; rw [hdm2]) (by rw [hsh2fl, hsh1fl])
          (bioOffDmemPreserved_trans''
            (by intro a; rw [hdm1]) hsh1fl hoff1 hoff2) hoffM) hoffD) hoffF
  exact ⟨cF, shF, ksF, fun clks hlen =>
    coreIoExec_castPcs (hEall clks (by rw [hPcs]; exact hlen)) hPcs,
    hRF, hpcF', by rw [congrArg MachineData.dmem hdF]; exact hdmD,
    by rw [congrArg MachineData.regs hdF]; exact hspD,
    by rw [congrArg MachineData.regs hdF]; exact hs0D,
    by rw [congrArg MachineData.regs hdF]; exact hs1D,
    fun hm => by rw [hshFf, hshDf]; exact hf1M hm,
    fun hm => by rw [hshFf, hshDf]; exact hf3M hm,
    by rw [hshFe, hshDe]; exact hevM, by rw [hshFfl, hshDfl]; exact hflM,
    fun a => by rw [congrArg MachineData.dmem hdF, hdomD a, hdomM a], hoffAll⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23
