/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.Core2Dispatch
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.Core2CmdLoadStore
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.Core2CmdCbd
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.Core2CmdIntt
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.Core2CmdBmac
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.Core2CmdBmac12
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.Core2CmdEnc
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.Core2CmdDec
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.StaticCerts2k1p
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Core 2 Top-Level End-to-End Driver (`Core2Driver`)

Top-level pure `BioIsa` / `BioSystemSteps` driver for `baoweb_2k1p_768_c2` (BaoWeb Wave-14
`2K+1P` ML-KEM-768 Poly Engine P, Core 2, `FIFO2/x18`, `ev[28]`, zero `x19`/`FIFO3`):
1. Unifies all 12 Core 2 commands (`LOAD`, `STORE`, `CBD`, `NTT`, `INTT`, `BMAC16`, `BMAC12`,
   `ENC_COMP`, `DEC_DECOMP`, `POLY_OP`, `POP_FLAG`, `GET_CYC`) into `Core2Cmd`.
2. Proves `core2_cmd_step`: every valid `Core2Cmd` transitions `Core2LoopInv` → `Core2LoopInv`
   via `Core2Exec` with exact stack/FIFO functional semantics and strict `FIFO3`/`eventBits`
   isolation.
3. Proves `core2_session_exec` and the top-level zero-Kraken-TCB headline theorem
   `core2_session_bioSystemSteps`: end-to-end `_start` (`0x000`) → arbitrary valid command list
   `cmds` → register-zeroizing `HALT` (`0x0c8`, `x5..x15 = 0`, `gpioMask = 0`) directly over
   `BioIsa.BioSystemSteps`, preserving `FIFO3` (Core 3 live GHASH) and `eventBits`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p

open Kraken.RISCV
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.Quartz.Bao1x.Bio
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math

@[expose] public section

/-! ## 1. Unified Core 2 Command Language (`Core2Cmd`) -/

/-- All 12 live operations of the `baoweb_2k1p_768_c2` command interpreter. -/
inductive Core2Cmd where
  | load (arg : BitVec 32) (ws : List (BitVec 32))
  | store (arg : BitVec 32)
  | cbd (arg : BitVec 32) (ws : List (BitVec 32))
  | ntt (arg : BitVec 32)
  | intt
  | bmac16 (arg : BitVec 32) (ws : List (BitVec 32))
  | bmac12 (arg : BitVec 32) (ws : List (BitVec 32))
  | enc (arg : BitVec 32) (expWs : List (BitVec 32))
  | dec (arg : BitVec 32) (ws : List (BitVec 32))
  | polyOp (isSub : Bool)
  | popFlag (arg : BitVec 32)
  | getCyc (arg : BitVec 32)

/-- 4-bit opcode of a `Core2Cmd`. -/
def Core2Cmd.opcode : Core2Cmd → Fin 16
  | .load _ _ => ⟨0, by decide⟩
  | .store _ => ⟨1, by decide⟩
  | .cbd _ _ => ⟨2, by decide⟩
  | .ntt _ => ⟨4, by decide⟩
  | .intt => ⟨5, by decide⟩
  | .bmac16 _ _ => ⟨6, by decide⟩
  | .bmac12 _ _ => ⟨6, by decide⟩
  | .enc _ _ => ⟨7, by decide⟩
  | .dec _ _ => ⟨8, by decide⟩
  | .polyOp _ => ⟨9, by decide⟩
  | .popFlag _ => ⟨9, by decide⟩
  | .getCyc _ => ⟨11, by decide⟩

/-- 28-bit argument word of a `Core2Cmd`. -/
def Core2Cmd.argWord : Core2Cmd → BitVec 32
  | .load arg _ => arg
  | .store arg => arg
  | .cbd arg _ => arg
  | .ntt arg => arg
  | .intt => 0#32
  | .bmac16 arg _ => arg
  | .bmac12 arg _ => arg
  | .enc arg _ => arg
  | .dec arg _ => arg
  | .polyOp isSub => if isSub then 1#32 else 0#32
  | .popFlag arg => arg
  | .getCyc arg => arg

/-- 32-bit encoded command word `(arg <<< 4) ||| op` pushed to `FIFO2`. -/
def Core2Cmd.cmdWord (c : Core2Cmd) : BitVec 32 :=
  (c.argWord <<< 4) ||| BitVec.ofNat 32 c.opcode.val

/-- Precondition for a `Core2Cmd` to execute safely on stack `st`. -/
def Core2Cmd.valid (c : Core2Cmd) (st : Fin 392 → BitVec 32) : Prop :=
  c.argWord.toNat < 2 ^ 28 ∧
  match c with
  | .load arg ws =>
      ws.length = 128 ∧ ((arg.ushiftRight 1) &&& 3#32).toNat < 3
  | .store _ => True
  | .cbd arg ws =>
      ws.length = 32 ∧ ((arg.ushiftRight 4) &&& 3#32).toNat < 3 ∧
      (((arg &&& 4#32) != 0#32) = true → ((arg &&& 128#32) != 0#32) = false)
  | .ntt arg =>
      let buf := (arg &&& 1#32) != 0#32
      ∀ (i : Nat) (hi : i < 128),
        let w := st ⟨polyBufWordOff buf + i,
          by cases buf <;> simp only [polyBufWordOff, Bool.false_eq_true, ↓reduceIte] <;> omega⟩
        swarLo16 w.toNat ≤ 3332 ∧ swarHi16 w.toNat ≤ 3332
  | .intt =>
      ∀ (i : Nat) (hi : i < 128),
        swarLo16 (st ⟨136 + i, by omega⟩).toNat < mlkemQ ∧
        swarHi16 (st ⟨136 + i, by omega⟩).toNat < mlkemQ
  | .bmac16 arg ws =>
      ws.length = 128 ∧ ((arg >>> 2) &&& 7#32).toNat < 3
  | .bmac12 arg ws =>
      ws.length = 96 ∧ ((arg >>> 2) &&& 7#32) = 5#32
  | .enc arg expWs =>
      (let kind : Fin 4 := ⟨(arg &&& 3#32).toNat, by wnf_omega⟩
       let buf := ((arg >>> 2) &&& 1#32) != 0#32
       let biasMode := (arg &&& 128#32) != 0#32
       ∀ i < mlkemN,
         if biasMode = false then (c2Poly st buf).getD i 0 < mlkemQ
         else if kind.val = 2 then (c2Poly st buf).getD i 0 ≤ 3332
         else if kind.val = 3 then (c2Poly st buf).getD i 0 < mlkemQ
         else (c2Poly st buf).getD i 0 ≤ 4997) ∧
      (((arg &&& 8#32) != 0#32) = true →
        expWs.length = 8 * core2KindD ⟨(arg &&& 3#32).toNat, by wnf_omega⟩)
  | .dec arg ws =>
      let kind : Fin 4 := ⟨(arg &&& 3#32).toNat, by wnf_omega⟩
      let buf := ((arg >>> 2) &&& 1#32) != 0#32
      let addMode := (arg &&& 8#32) != 0#32
      let clrFlag := (arg &&& 16#32) != 0#32
      let doNtt := (arg &&& 32#32) != 0#32
      ws.length = 8 * core2KindD kind ∧
      (doNtt = true → ∀ (i : Nat) (hi : i < 128),
        let w := core2DecLoopStack kind buf addMode clrFlag ws st ⟨polyBufWordOff buf + i,
          by cases buf <;> simp only [polyBufWordOff, Bool.false_eq_true, ↓reduceIte] <;> omega⟩
        swarLo16 w.toNat ≤ 3332 ∧ swarHi16 w.toNat ≤ 3332)
  | .polyOp _ =>
      (∀ (i : Nat) (hi : i < 128),
        swarLo16 (st ⟨136 + i, by omega⟩).toNat < mlkemQ ∧
        swarHi16 (st ⟨136 + i, by omega⟩).toNat < mlkemQ) ∧
      (∀ (i : Nat) (hi : i < 128),
        swarLo16 (st ⟨8 + i, by omega⟩).toNat < mlkemQ ∧
        swarHi16 (st ⟨8 + i, by omega⟩).toNat < mlkemQ)
  | .popFlag arg => (!arg.slt 2#32) = true
  | .getCyc _ => True

/-- Helper: stack state immediately after `.Lcmd_loop` dispatch stores `st[7] := arg` and
`st[0] := 2#2 ++ clk0`. -/
noncomputable def c2DispatchStack (st : Fin 392 → BitVec 32) (arg : BitVec 32)
    (clk0 : BitVec 30) : Fin 392 → BitVec 32 :=
  c2StackSet (c2StackSet st ⟨7, by decide⟩ arg) ⟨0, by decide⟩ (2#2 ++ clk0)

/-- Exact post-command stack state after executing `c` from `st` with clock timestamps
`(clk0, clk1)`. -/
noncomputable def Core2Cmd.nextStack (c : Core2Cmd) (st : Fin 392 → BitVec 32)
    (clk0 clk1 : BitVec 30) : Fin 392 → BitVec 32 :=
  let stD := c2DispatchStack st c.argWord clk0
  match c with
  | .load arg ws =>
      let buf := (arg &&& 1#32) != 0#32
      c2RecCycStack (swarLoadBufStack buf ws stD) clk1
  | .store _ => c2RecCycStack stD clk1
  | .cbd arg ws =>
      let buf := (arg &&& 1#32) != 0#32
      let addMode := (arg &&& 128#32) != 0#32
      let doNtt := (arg &&& 4#32) != 0#32
      let canon := (arg &&& 8#32) != 0#32
      c2RecCycStack (swarCmdCbdStack buf addMode doNtt canon ws stD) clk1
  | .ntt arg =>
      let buf := (arg &&& 1#32) != 0#32
      let canon := (arg &&& 2#32) != 0#32
      c2RecCycStack (swarCmdNttStack buf canon stD) clk1
  | .intt => c2RecCycStack (swarCmdInttStack stD) clk1
  | .bmac16 arg ws =>
      let accumMode := ((((arg &&& 3#32) >>> 1) ^^^ (arg &&& 3#32)) &&& 1#32) != 0#32
      let reduceMode := (arg &&& 2#32) != 0#32
      let scaleMode := (arg &&& 32#32) != 0#32
      let bCoeffs : Nat → BitVec 32 := fun i =>
        if i % 2 = 0 then ((ws.getD (i / 2) 0#32).extractLsb' 0 16).zeroExtend 32
        else ((ws.getD (i / 2) 0#32).extractLsb' 16 16).zeroExtend 32
      c2RecCycStack (swarCmdBmacStack accumMode reduceMode scaleMode bCoeffs stD) clk1
  | .bmac12 arg ws =>
      let accumMode := ((((arg &&& 3#32) >>> 1) ^^^ (arg &&& 3#32)) &&& 1#32) != 0#32
      let reduceMode := (arg &&& 2#32) != 0#32
      let scaleMode := (arg &&& 32#32) != 0#32
      let bCoeffs : Nat → BitVec 32 := fun i => BitVec.ofNat 32 (rawDecodeCoeff 12 ws i)
      c2RecCycStack (swarCmdBmacStack accumMode reduceMode scaleMode bCoeffs stD) clk1
  | .enc arg expWs =>
      let kind : Fin 4 := ⟨(arg &&& 3#32).toNat, by wnf_omega⟩
      let d := core2KindD kind
      let buf := ((arg >>> 2) &&& 1#32) != 0#32
      let cmpMode := (arg &&& 8#32) != 0#32
      let clrFlag := (arg &&& 16#32) != 0#32
      let biasMode := (arg &&& 128#32) != 0#32
      let encWs := byteEncodeWords d (core2EncPoly kind biasMode buf stD)
      let initFlag := if clrFlag then 0#32 else stD ⟨3, by decide⟩
      let endFlag := if cmpMode then c2CmpFlagFold initFlag encWs expWs else initFlag
      c2RecCycStack (c2StackSet stD ⟨3, by decide⟩ endFlag) clk1
  | .dec arg ws =>
      let kind : Fin 4 := ⟨(arg &&& 3#32).toNat, by wnf_omega⟩
      let buf := ((arg >>> 2) &&& 1#32) != 0#32
      let addMode := (arg &&& 8#32) != 0#32
      let clrFlag := (arg &&& 16#32) != 0#32
      let doNtt := (arg &&& 32#32) != 0#32
      c2RecCycStack (swarCmdDecStack kind buf addMode clrFlag doNtt ws stD) clk1
  | .polyOp isSub => c2RecCycStack (swarPolyOpStack isSub stD) clk1
  | .popFlag _ => c2RecCycStack stD clk1
  | .getCyc arg =>
      if (arg != 0#32) then c2StackSet st ⟨2, by decide⟩ 0#32 else st

/-- Exact FIFO2 output words emitted by `c` on stack `st` (with timestamp `clk1` for `getCyc`). -/
noncomputable def Core2Cmd.outStream (c : Core2Cmd) (st : Fin 392 → BitVec 32)
    (clk1 : BitVec 30) : List (BitVec 32) :=
  match c with
  | .store arg => c2PolyWords st ((arg &&& 1#32) != 0#32)
  | .enc arg _ =>
      let kind : Fin 4 := ⟨(arg &&& 3#32).toNat, by wnf_omega⟩
      let buf := ((arg >>> 2) &&& 1#32) != 0#32
      let cmpMode := (arg &&& 8#32) != 0#32
      let biasMode := (arg &&& 128#32) != 0#32
      if cmpMode then [] else byteEncodeWords (core2KindD kind) (core2EncPoly kind biasMode buf st)
  | .popFlag _ => [st ⟨3, by decide⟩]
  | .getCyc _ => [st ⟨1, by decide⟩, st ⟨2, by decide⟩, 2#2 ++ clk1]
  | _ => []

/-! ## 2. Helper Lemmas for Command Word Decoding & Dispatch Stack Preservation -/

private theorem cmdWord_lo4 (arg : BitVec 32) (op : Fin 16) :
    (((arg <<< 4) ||| BitVec.ofNat 32 op.val) &&& 15#32).toNat = op.val := by
  have hlt := op.isLt
  have hbv : ((arg <<< 4) ||| BitVec.ofNat 32 op.val) &&& 15#32 = BitVec.ofNat 32 op.val := by
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_shiftLeft]
    by_cases h4 : i < 4
    · have h15 : (15#32 : BitVec 32)[i] = true := by
        rw [BitVec.getElem_eq_testBit_toNat]
        have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
        rcases hcases with rfl | rfl | rfl | rfl <;> decide
      simp [h4, h15]
    · have h15 : (15#32 : BitVec 32)[i] = false := by
        rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
        change decide (15 / 2 ^ i % 2 = 1) = false
        have hdiv : 15 / 2 ^ i = 0 := Nat.div_eq_of_lt (by
          have h2 : 2 ^ 4 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
          omega)
        simp [hdiv]
      have hop0 : (BitVec.ofNat 32 op.val)[i] = false := by
        rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.testBit_eq_decide_div_mod_eq]
        have hdiv : op.val / 2 ^ i = 0 := Nat.div_eq_of_lt (by
          have h2 : 2 ^ 4 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
          omega)
        simp [hdiv]
      simp [h15, hop0]
  rw [hbv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem cmdWord_hi28 {arg : BitVec 32} (harg : arg.toNat < 2 ^ 28) (op : Fin 16) :
    ((arg <<< 4) ||| BitVec.ofNat 32 op.val).ushiftRight 4 = arg := by
  have hlt := op.isLt
  apply BitVec.eq_of_toNat_eq
  change (((arg <<< 4) ||| BitVec.ofNat 32 op.val) >>> 4).toNat = arg.toNat
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : op.val < 2 ^ 32), Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : arg.toNat * 2 ^ 4 < 2 ^ 32)]
  have hor : (arg.toNat * 2 ^ 4 ||| op.val) = arg.toNat * 2 ^ 4 + op.val := by
    have := Nat.shiftLeft_add_eq_or_of_lt (a := arg.toNat) (b := op.val) (i := 4)
      (by omega : op.val < 2 ^ 4)
    rw [Nat.shiftLeft_eq] at this
    exact this.symm
  rw [hor, Nat.shiftRight_eq_div_pow]
  omega

private theorem swarDoNttStack_slot4 (buf : Bool) (ra : BitVec 32) (st : Fin 392 → BitVec 32) :
    swarDoNttStack buf ra st ⟨4, by decide⟩ = st ⟨4, by decide⟩ := by
  have hBaseGe : 8 ≤ polyBufWordOff buf := by cases buf <;> decide
  dsimp only [swarDoNttStack]
  have hL : ∀ m ≤ 7,
      ((List.range m).foldl (fun acc l => swarNttLayerUpdate buf l acc)
        (swarNttBiasUpdate buf (c2StackSet (c2StackSet st ⟨1, by decide⟩ ra)
          ⟨6, by decide⟩ (polyBufAddr buf)))) ⟨4, by decide⟩ = st ⟨4, by decide⟩ := by
    intro m hm
    induction m with
    | zero =>
      simp only [List.range_zero, List.foldl_nil, swarNttBiasUpdate,
        show ¬ (polyBufWordOff buf ≤ 4 ∧ 4 < polyBufWordOff buf + 64) by omega, ↓reduceIte]
      rw [c2StackSet_ne _ (by decide), c2StackSet_ne _ (by decide)]
    | succ r ihr =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hSnd : ∀ (stM : Fin 392 → BitVec 32),
          swarNttLayerUpdate buf r stM ⟨4, by decide⟩ = stM ⟨4, by decide⟩ := fun stM => by
        dsimp only [swarNttLayerUpdate]
        have hAux : ∀ q ≤ 2 ^ r,
            ((List.range q).foldl (fun acc blk =>
              swarNttBlockUpdate (polyBufWordOff buf) (64 / 2 ^ r) blk
                (BitVec.ofNat 32 ((core2ZetaU16 (2 ^ r + blk) * mlkemQInv32) % 2 ^ 32)) acc)
              stM) ⟨4, by decide⟩ = stM ⟨4, by decide⟩ := by
          intro q hq
          induction q with
          | zero => rfl
          | succ q' ihq =>
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
            unfold swarNttBlockUpdate
            dsimp only
            simp only [show ¬(polyBufWordOff buf + q' * (2 * (64 / 2 ^ r)) ≤ 4 ∧
              4 < polyBufWordOff buf + q' * (2 * (64 / 2 ^ r)) + 64 / 2 ^ r) by omega,
              show ¬(polyBufWordOff buf + q' * (2 * (64 / 2 ^ r)) + 64 / 2 ^ r ≤ 4 ∧
              4 < polyBufWordOff buf + q' * (2 * (64 / 2 ^ r)) + 2 * (64 / 2 ^ r)) by omega,
              ↓reduceIte]
            exact ihq (by omega)
        exact hAux (2 ^ r) (Nat.le_refl _)
      rw [hSnd, ihr (by omega)]
  exact hL 7 (Nat.le_refl _)

private theorem swarBmacAfterStack_slot4 (reduceMode scaleMode : Bool)
    (st : Fin 392 → BitVec 32) :
    swarBmacAfterStack reduceMode scaleMode st ⟨4, by decide⟩ = st ⟨4, by decide⟩ := by
  unfold swarBmacAfterStack
  have hRed : swarBmacRedStack st ⟨4, by decide⟩ = st ⟨4, by decide⟩ := by
    unfold swarBmacRedStack
    simp only [show ¬(136 ≤ 4 ∧ 4 < 264) by decide, ↓reduceDIte]
  cases reduceMode
  · rfl
  · cases scaleMode
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hRed
    · simp only [↓reduceIte, show ¬(136 ≤ 4 ∧ 4 < 264) by decide]; exact hRed

private theorem c2DispatchStack_eq_of_ne {st : Fin 392 → BitVec 32} {arg : BitVec 32}
    {clk0 : BitVec 30} {i : Fin 392} (h0 : i.val ≠ 0) (h7 : i.val ≠ 7) :
    c2DispatchStack st arg clk0 i = st i := by
  unfold c2DispatchStack
  rw [c2StackSet_ne _ (fun h => h0 (congrArg Fin.val h)),
    c2StackSet_ne _ (fun h => h7 (congrArg Fin.val h))]

private theorem c2PolyWords_dispatchStack (st : Fin 392 → BitVec 32) (arg : BitVec 32)
    (clk0 : BitVec 30) (buf : Bool) :
    c2PolyWords (c2DispatchStack st arg clk0) buf = c2PolyWords st buf := by
  unfold c2PolyWords c2StackSlice
  apply List.ext_getElem (by rw [List.length_ofFn, List.length_ofFn])
  intro i h1 _
  have hi : i < 128 := by rw [List.length_ofFn] at h1; exact h1
  simp only [List.getElem_ofFn]
  have hge : 8 ≤ polyBufWordOff buf := by cases buf <;> decide
  exact c2DispatchStack_eq_of_ne (by dsimp only; omega) (by dsimp only; omega)

private theorem c2Poly_dispatchStack (st : Fin 392 → BitVec 32) (arg : BitVec 32)
    (clk0 : BitVec 30) (buf : Bool) :
    c2Poly (c2DispatchStack st arg clk0) buf = c2Poly st buf := by
  unfold c2Poly
  rw [c2PolyWords_dispatchStack]

private theorem core2EncPoly_dispatchStack (kind : Fin 4) (biasMode buf : Bool)
    (st : Fin 392 → BitVec 32) (arg : BitVec 32) (clk0 : BitVec 30) :
    core2EncPoly kind biasMode buf (c2DispatchStack st arg clk0) =
      core2EncPoly kind biasMode buf st := by
  unfold core2EncPoly
  rw [c2Poly_dispatchStack]

private theorem core2DecLoopStack_dispatchStack (kind : Fin 4) (buf addMode clrFlag : Bool)
    (ws : List (BitVec 32)) (st : Fin 392 → BitVec 32) (arg : BitVec 32) (clk0 : BitVec 30)
    {i : Fin 392} (hi : polyBufWordOff buf ≤ i.val ∧ i.val < polyBufWordOff buf + 128) :
    core2DecLoopStack kind buf addMode clrFlag ws (c2DispatchStack st arg clk0) i =
      core2DecLoopStack kind buf addMode clrFlag ws st i := by
  have hge : 8 ≤ polyBufWordOff buf := by cases buf <;> decide
  unfold core2DecLoopStack
  simp only [show i.val ≠ 3 by omega, show i.val ≠ 6 by omega, hi, and_self, ↓reduceIte]
  rw [c2DispatchStack_eq_of_ne (by omega) (by omega)]

private theorem c2Fifos_empty_after_one {sh₀ sh₁ : BioSharedState} {fid : FifoId}
    (hemp₀ : ∀ f : Fin 3, (sh₀.fifos.get ⟨f.val, by omega⟩).entries = [])
    (hempF : (sh₁.fifos.get fid).entries = [])
    (hoth : ∀ f' : FifoId, f' ≠ fid → sh₁.fifos.get f' = sh₀.fifos.get f') :
    ∀ f : Fin 3, (sh₁.fifos.get ⟨f.val, by omega⟩).entries = [] := by
  intro f
  by_cases h : (⟨f.val, by omega⟩ : FifoId) = fid
  · rw [h]; exact hempF
  · rw [hoth _ h]; exact hemp₀ f

/-! ## 3. Unified Per-Command Execution Theorem (`core2_cmd_step`) -/

/-- **Unified Per-Command Step (`core2_cmd_step`):**
From `Core2LoopInv st c₀ sh₀` at `.Lcmd_loop` (`0x020`), any valid `cmd : Core2Cmd` executes
completely through dispatch → command body → cycle record (and optional `ev[28]` wait),
restoring `Core2LoopInv (cmd.nextStack st clk0 clk1) c₁ sh₁` with exact output stream
`cmd.outStream st clk1`, preserving `FIFO3` and `eventBits`. -/
theorem core2_cmd_step {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {st : Fin 392 → BitVec 32} (cmd : Core2Cmd) (clk0 clk1 : BitVec 30)
    (hInv : Core2LoopInv st c₀ sh₀) (hVal : cmd.valid st) :
    ∃ c₁ sh₁ inF ops pcs,
      Core2Exec c₀ sh₀ c₁ sh₁ inF (cmd.outStream st clk1) ops pcs ∧
      Core2LoopInv (cmd.nextStack st clk0 clk1) c₁ sh₁ ∧
      sh₁.fifos.get ⟨3, by decide⟩ = sh₀.fifos.get ⟨3, by decide⟩ ∧
      sh₁.eventBits = sh₀.eventBits ∧ sh₁.fifoEvents = sh₀.fifoEvents := by
  rcases hVal with ⟨hargLt, hCmdVal⟩
  have hst4 : st ⟨4, by decide⟩ = 0x0758#32 := hInv.2.2.2.2.2.1
  have hcfg : Core2Fifo2EmptyEvCfg sh₀.fifoEvents := hInv.2.2.2.2.2.2.2.2.2
  obtain ⟨cD, shD, opsD, hExD, hntD, hnpD, hpcD, h2D, h3D, h12D, himD, hstD, hEmpD, hOthD,
      hevD, hfevD⟩ := core2_dispatch_exec cmd.cmdWord clk0 hInv
  have hopVal : (cmd.cmdWord &&& 15#32).toNat = cmd.opcode.val :=
    cmdWord_lo4 cmd.argWord cmd.opcode
  have hargEq : cmd.cmdWord.ushiftRight 4 = cmd.argWord := cmdWord_hi28 hargLt cmd.opcode
  have hcfgD : Core2Fifo2EmptyEvCfg shD.fifoEvents := by rw [hfevD]; exact hcfg
  let stD := c2DispatchStack st cmd.argWord clk0
  have hstD4 : stD ⟨4, by decide⟩ = 0x0758#32 := by
    dsimp only [stD]; rw [c2DispatchStack_eq_of_ne (by decide) (by decide)]; exact hst4
  have hstD7 : stD ⟨7, by decide⟩ = cmd.argWord := by
    unfold stD c2DispatchStack; rw [c2StackSet_ne _ (by decide), c2StackSet_same]
  have hFif3D : shD.fifos.get ⟨3, by decide⟩ = sh₀.fifos.get ⟨3, by decide⟩ :=
    hOthD ⟨3, by decide⟩ (by decide)
  have hsrcNe3 : ∀ s : Fin 3, ⟨3, by decide⟩ ≠ core2SrcFifoId s := fun s h => by
    have := congrArg Fin.val h; dsimp only [core2SrcFifoId] at this; omega
  cases cmd with
  | getCyc arg =>
    simp only [hopVal, Core2Cmd.opcode, Core2Cmd.argWord, hargEq, or_true, ↓reduceIte,
      core2CmdEntryPc] at hpcD h12D hstD
    obtain ⟨c1, sh1, opsC, hExC, hInv1, hOth1, hev1, hfev1⟩ :=
      core2_cmd_get_cyc_exec clk1 hntD hnpD hpcD h2D h3D (h12D (by decide)) hst4 himD hstD
        hEmpD hcfgD
    exact ⟨c1, sh1, _, _, _,
      by simpa only [Core2Cmd.outStream, List.nil_append, List.append_nil] using hExD.trans hExC,
      hInv1, (hOth1 ⟨3, by decide⟩ (by decide)).trans hFif3D, hev1.trans hevD, hfev1.trans hfevD⟩
  | load arg ws =>
    simp only [hopVal, Core2Cmd.opcode, Core2Cmd.argWord, hargEq,
      show ¬((0 : Nat) = 15 ∨ 0 = 11) by decide, ↓reduceIte, core2CmdEntryPc] at hpcD h12D hstD
    rcases hCmdVal with ⟨hws, hsrcLt⟩
    obtain ⟨cM, shM, opsM, hExM, hntM, hnpM, hpcM, h2M, h3M, himM, hstM, hEmpM, hOthM,
        hevM, hfevM⟩ :=
      core2_cmd_load_exec hws hsrcLt hntD hnpD hpcD h2D h3D (h12D (by decide)) himD hstD
        (hEmpD ⟨((arg.ushiftRight 1) &&& 3#32).toNat, hsrcLt⟩)
    have hstM4 : swarLoadBufStack ((arg &&& 1#32) != 0#32) ws stD ⟨4, by decide⟩ = 0x0758#32 := by
      unfold swarLoadBufStack
      have hge : 8 ≤ polyBufWordOff ((arg &&& 1#32) != 0#32) := by
        cases ((arg &&& 1#32) != 0#32) <;> decide
      simp only [show ¬(polyBufWordOff ((arg &&& 1#32) != 0#32) ≤ 4 ∧
        4 < polyBufWordOff ((arg &&& 1#32) != 0#32) + 128) by omega]
      exact hstD4
    obtain ⟨c1, sh1, opsE, hExE, hInv1, hfif1, hev1, hfev1⟩ :=
      core2_cmd_done_exec false clk1 hntM hnpM hpcM h2M h3M hstM4 himM hstM
        (c2Fifos_empty_after_one hEmpD hEmpM hOthM) (by rw [hfevM]; exact hcfgD)
    have hTot := (hExD.trans (Core2Exec.ofStream hExM)).trans hExE
    exact ⟨c1, sh1, _, _, _, by simpa only [Core2Cmd.outStream, List.append_nil] using hTot,
      hInv1, by rw [hfif1, hOthM ⟨3, by decide⟩ (hsrcNe3 _), hFif3D],
      hev1.trans (hevM.trans hevD), hfev1.trans (hfevM.trans hfevD)⟩
  | store arg =>
    simp only [hopVal, Core2Cmd.opcode, Core2Cmd.argWord, hargEq,
      show ¬((1 : Nat) = 15 ∨ 1 = 11) by decide, ↓reduceIte, core2CmdEntryPc] at hpcD h12D hstD
    obtain ⟨cM, shM, opsM, hExM, hntM, hnpM, hpcM, h2M, h3M, himM, hstM, hEmpM, hOthM,
        hevM, hfevM⟩ :=
      core2_cmd_store_exec hntD hnpD hpcD h2D h3D (h12D (by decide)) himD hstD
        (hEmpD ⟨2, by decide⟩)
    obtain ⟨c1, sh1, opsE, hExE, hInv1, hfif1, hev1, hfev1⟩ :=
      core2_cmd_done_exec true clk1 hntM hnpM hpcM h2M h3M hstD4 himM hstM
        (c2Fifos_empty_after_one hEmpD hEmpM hOthM) (by rw [hfevM]; exact hcfgD)
    have hTot := (hExD.trans (Core2Exec.ofStream hExM)).trans hExE
    change Core2Exec c₀ sh₀ c1 sh1 _ ([] ++ c2PolyWords stD ((arg &&& 1#32) != 0#32) ++
      []) _ _ at hTot
    rw [c2PolyWords_dispatchStack] at hTot
    exact ⟨c1, sh1, _, _, _,
      by simpa only [Core2Cmd.outStream, List.nil_append, List.append_nil] using hTot,
      hInv1, by rw [hfif1, hOthM ⟨3, by decide⟩ (by decide), hFif3D],
      hev1.trans (hevM.trans hevD), hfev1.trans (hfevM.trans hfevD)⟩
  | cbd arg ws =>
    simp only [hopVal, Core2Cmd.opcode, Core2Cmd.argWord, hargEq,
      show ¬((2 : Nat) = 15 ∨ 2 = 11) by decide, ↓reduceIte, core2CmdEntryPc] at hpcD h12D hstD
    rcases hCmdVal with ⟨hws, hsrcLt, hNttPre⟩
    obtain ⟨cM, shM, opsM, hExM, hntM, hnpM, hpcM, h2M, h3M, himM, hstM, hEmpM, hOthM,
        hevM, hfevM, _⟩ :=
      core2_cmd_cbd_exec hws hsrcLt hntD hnpD hpcD h2D h3D (h12D (by decide)) hstD4 hstD7
        hNttPre himD hstD (hEmpD ⟨((arg.ushiftRight 4) &&& 3#32).toNat, hsrcLt⟩)
    have hstM4 : swarCmdCbdStack ((arg &&& 1#32) != 0#32) ((arg &&& 128#32) != 0#32)
        ((arg &&& 4#32) != 0#32) ((arg &&& 8#32) != 0#32) ws stD ⟨4, by decide⟩ = 0x0758#32 := by
      unfold swarCmdCbdStack swarCanonBufStack
      have hbuf : ∀ b : Bool, ¬(polyBufWordOff b ≤ 4 ∧ 4 < polyBufWordOff b + 128) := by decide
      have hcbd4 : swarCbdLoopStack ((arg &&& 1#32) != 0#32) ((arg &&& 128#32) != 0#32) ws
          (c2StackSet stD ⟨6, by decide⟩ (polyBufAddr ((arg &&& 1#32) != 0#32))) ⟨4, by decide⟩ =
          0x0758#32 := by
        unfold swarCbdLoopStack
        simp only [hbuf]
        rw [c2StackSet_ne _ (by decide)]
        exact hstD4
      have h3_4 : (if ((arg &&& 4#32) != 0#32) = true then
          swarDoNttStack ((arg &&& 1#32) != 0#32) 0x580#32
            (swarCbdLoopStack ((arg &&& 1#32) != 0#32) ((arg &&& 128#32) != 0#32) ws
              (c2StackSet stD ⟨6, by decide⟩ (polyBufAddr ((arg &&& 1#32) != 0#32))))
          else swarCbdLoopStack ((arg &&& 1#32) != 0#32) ((arg &&& 128#32) != 0#32) ws
            (c2StackSet stD ⟨6, by decide⟩ (polyBufAddr ((arg &&& 1#32) != 0#32)))) ⟨4, by decide⟩ =
          0x0758#32 := by
        cases ((arg &&& 4#32) != 0#32)
        · exact hcbd4
        · simp only [↓reduceIte, swarDoNttStack_slot4]; exact hcbd4
      cases ((arg &&& 8#32) != 0#32)
      · exact h3_4
      · simp only [↓reduceIte, hbuf]; exact h3_4
    obtain ⟨c1, sh1, opsE, hExE, hInv1, hfif1, hev1, hfev1⟩ :=
      core2_cmd_done_exec false clk1 hntM hnpM hpcM h2M h3M hstM4 himM hstM
        (c2Fifos_empty_after_one hEmpD hEmpM hOthM) (by rw [hfevM]; exact hcfgD)
    have hTot := (hExD.trans (Core2Exec.ofStream hExM)).trans hExE
    exact ⟨c1, sh1, _, _, _, by simpa only [Core2Cmd.outStream, List.append_nil] using hTot,
      hInv1, by rw [hfif1, hOthM ⟨3, by decide⟩ (hsrcNe3 _), hFif3D],
      hev1.trans (hevM.trans hevD), hfev1.trans (hfevM.trans hfevD)⟩
  | ntt arg =>
    simp only [hopVal, Core2Cmd.opcode, Core2Cmd.argWord, hargEq,
      show ¬((4 : Nat) = 15 ∨ 4 = 11) by decide, ↓reduceIte, core2CmdEntryPc] at hpcD h12D hstD
    have hInD : ∀ (i : Nat) (hi : i < 128),
        let buf := (arg &&& 1#32) != 0#32
        let w := stD ⟨polyBufWordOff buf + i,
          by cases buf <;> simp only [polyBufWordOff, Bool.false_eq_true, ↓reduceIte] <;> omega⟩
        swarLo16 w.toNat ≤ 3332 ∧ swarHi16 w.toNat ≤ 3332 := fun i hi => by
      have hge : 8 ≤ polyBufWordOff ((arg &&& 1#32) != 0#32) := by
        cases ((arg &&& 1#32) != 0#32) <;> decide
      have heq := c2DispatchStack_eq_of_ne (st := st) (arg := arg) (clk0 := clk0)
        (i := ⟨polyBufWordOff ((arg &&& 1#32) != 0#32) + i,
          by cases ((arg &&& 1#32) != 0#32) <;>
          simp only [polyBufWordOff, Bool.false_eq_true, ↓reduceIte] <;> omega⟩)
        (by dsimp only; omega) (by dsimp only; omega)
      dsimp only [stD, Core2Cmd.argWord]
      rw [heq]
      exact hCmdVal i hi
    obtain ⟨rM, hRM, hM2, hM3, hPresM, _, _⟩ :=
      c2_cmd_ntt_spec (regs := cD.toScratchRegFile) (st := stD) (csrs := {}) (arg := arg)
        (by rw [cD.toScratchRegFile_get_lt16 (by decide), h2D])
        (by rw [cD.toScratchRegFile_get_lt16 (by decide), h3D])
        (by rw [cD.toScratchRegFile_get_lt16 (by decide), h12D (by decide)])
        hstD4 hstD7 hInD
    obtain ⟨cM, shM, hExM, hntM, hnpM, hpcM, hregM, _, _, himM, hstM, hfifM, hevM, hfevM⟩ :=
      c2Reach_to_coreIoExec (by decide) (by decide) (by decide) hntD hnpD hpcD himD hstD
        hRM (c2CmdNttLeak_safe _ _)
    have hstM4 : swarCmdNttStack ((arg &&& 1#32) != 0#32) ((arg &&& 2#32) != 0#32) stD
        ⟨4, by decide⟩ = 0x0758#32 := by
      have hbuf : ∀ b : Bool, ¬(polyBufWordOff b ≤ 4 ∧ 4 < polyBufWordOff b + 128) := by decide
      rw [hPresM ⟨4, by decide⟩ (by decide) (by decide) (hbuf _)]; exact hstD4
    obtain ⟨c1, sh1, opsE, hExE, hInv1, hfif1, hev1, hfev1⟩ :=
      core2_cmd_done_exec false clk1 hntM hnpM hpcM
        (by rw [hregM .x2 (by decide), hM2]) (by rw [hregM .x3 (by decide), hM3])
        hstM4 himM hstM (fun f => by rw [hfifM]; exact hEmpD f) (by rw [hfevM]; exact hcfgD)
    have hTot := (hExD.trans (Core2Exec.coreBurst
      (hExM (List.replicate _ 0#30) List.length_replicate) core2SafeOps_nil)).trans hExE
    exact ⟨c1, sh1, _, _, _, by simpa only [Core2Cmd.outStream, List.append_nil] using hTot,
      hInv1, by rw [hfif1, hfifM, hFif3D],
      hev1.trans (hevM.trans hevD), hfev1.trans (hfevM.trans hfevD)⟩
  | intt =>
    simp only [hopVal, Core2Cmd.opcode, Core2Cmd.argWord, hargEq,
      show ¬((5 : Nat) = 15 ∨ 5 = 11) by decide, ↓reduceIte, core2CmdEntryPc] at hpcD h12D hstD
    have hInD : ∀ (i : Nat) (hi : i < 128),
        swarLo16 (stD ⟨136 + i, by omega⟩).toNat < mlkemQ ∧
        swarHi16 (stD ⟨136 + i, by omega⟩).toNat < mlkemQ := fun i hi => by
      have heq := c2DispatchStack_eq_of_ne (st := st) (arg := 0#32) (clk0 := clk0)
        (i := ⟨136 + i, by omega⟩) (by dsimp only; omega) (by dsimp only; omega)
      dsimp only [stD, Core2Cmd.argWord]
      rw [heq]
      exact hCmdVal i hi
    obtain ⟨rM, hRM, hM2, hM3, hPresM, _, _⟩ :=
      c2_cmd_intt_spec (regs := cD.toScratchRegFile) (st := stD) (csrs := {})
        (by rw [cD.toScratchRegFile_get_lt16 (by decide), h2D])
        (by rw [cD.toScratchRegFile_get_lt16 (by decide), h3D])
        hstD4 hInD
    obtain ⟨cM, shM, hExM, hntM, hnpM, hpcM, hregM, _, _, himM, hstM, hfifM, hevM, hfevM⟩ :=
      c2Reach_to_coreIoExec (by decide) (by decide) (by decide) hntD hnpD hpcD himD hstD
        hRM c2CmdInttLeak_safe
    have hstM4 : swarCmdInttStack stD ⟨4, by decide⟩ = 0x0758#32 := by
      rw [hPresM ⟨4, by decide⟩ (by decide)]; exact hstD4
    obtain ⟨c1, sh1, opsE, hExE, hInv1, hfif1, hev1, hfev1⟩ :=
      core2_cmd_done_exec false clk1 hntM hnpM hpcM
        (by rw [hregM .x2 (by decide), hM2]) (by rw [hregM .x3 (by decide), hM3])
        hstM4 himM hstM (fun f => by rw [hfifM]; exact hEmpD f) (by rw [hfevM]; exact hcfgD)
    have hTot := (hExD.trans (Core2Exec.coreBurst
      (hExM (List.replicate _ 0#30) List.length_replicate) core2SafeOps_nil)).trans hExE
    exact ⟨c1, sh1, _, _, _, by simpa only [Core2Cmd.outStream, List.append_nil] using hTot,
      hInv1, by rw [hfif1, hfifM, hFif3D],
      hev1.trans (hevM.trans hevD), hfev1.trans (hfevM.trans hfevD)⟩
  | bmac16 arg ws =>
    simp only [hopVal, Core2Cmd.opcode, Core2Cmd.argWord, hargEq,
      show ¬((6 : Nat) = 15 ∨ 6 = 11) by decide, ↓reduceIte, core2CmdEntryPc] at hpcD h12D hstD
    rcases hCmdVal with ⟨hws, hsrcLt⟩
    obtain ⟨cM, shM, opsM, hExM, hntM, hnpM, hpcM, h2M, h3M, himM, hstM, hEmpM, hOthM,
        hevM, hfevM⟩ :=
      core2_cmd_bmac16_exec hws hsrcLt hntD hnpD hpcD h2D h3D (h12D (by decide)) hstD4 hstD7
        himD hstD (hEmpD ⟨((arg >>> 2) &&& 7#32).toNat, hsrcLt⟩)
    have hstM4 : swarCmdBmacStack ((((arg &&& 3#32) >>> 1) ^^^ (arg &&& 3#32)) &&& 1#32 != 0#32)
        ((arg &&& 2#32) != 0#32) ((arg &&& 32#32) != 0#32)
        (fun i => if i % 2 = 0 then ((ws.getD (i / 2) 0#32).extractLsb' 0 16).zeroExtend 32
                  else ((ws.getD (i / 2) 0#32).extractLsb' 16 16).zeroExtend 32)
        stD ⟨4, by decide⟩ = 0x0758#32 := by
      unfold swarCmdBmacStack
      rw [swarBmacAfterStack_slot4]
      unfold swarBmacAccStack
      simp only [show (4 : Nat) ≠ 1 by decide, show (4 : Nat) ≠ 6 by decide,
        show ¬(136 ≤ 4) by decide, ↓reduceIte, ↓reduceDIte]
      exact hstD4
    obtain ⟨c1, sh1, opsE, hExE, hInv1, hfif1, hev1, hfev1⟩ :=
      core2_cmd_done_exec false clk1 hntM hnpM hpcM h2M h3M hstM4 himM hstM
        (c2Fifos_empty_after_one hEmpD hEmpM hOthM) (by rw [hfevM]; exact hcfgD)
    have hTot := (hExD.trans (Core2Exec.ofStream hExM)).trans hExE
    exact ⟨c1, sh1, _, _, _, by simpa only [Core2Cmd.outStream, List.append_nil] using hTot,
      hInv1, by rw [hfif1, hOthM ⟨3, by decide⟩ (hsrcNe3 _), hFif3D],
      hev1.trans (hevM.trans hevD), hfev1.trans (hfevM.trans hfevD)⟩
  | bmac12 arg ws =>
    simp only [hopVal, Core2Cmd.opcode, Core2Cmd.argWord, hargEq,
      show ¬((6 : Nat) = 15 ∨ 6 = 11) by decide, ↓reduceIte, core2CmdEntryPc] at hpcD h12D hstD
    rcases hCmdVal with ⟨hws, hsrc5⟩
    obtain ⟨cM, shM, opsM, hExM, hntM, hnpM, hpcM, h2M, h3M, himM, hstM, hEmpM, hOthM,
        hevM, hfevM⟩ :=
      core2_cmd_bmac12_exec hws hsrc5 hntD hnpD hpcD h2D h3D (h12D (by decide)) hstD4 hstD7
        himD hstD (hEmpD ⟨2, by decide⟩)
    have hstM4 : swarCmdBmacStack ((((arg &&& 3#32) >>> 1) ^^^ (arg &&& 3#32)) &&& 1#32 != 0#32)
        ((arg &&& 2#32) != 0#32) ((arg &&& 32#32) != 0#32)
        (fun i => BitVec.ofNat 32 (rawDecodeCoeff 12 ws i)) stD ⟨4, by decide⟩ = 0x0758#32 := by
      unfold swarCmdBmacStack
      rw [swarBmacAfterStack_slot4]
      unfold swarBmacAccStack
      simp only [show (4 : Nat) ≠ 1 by decide, show (4 : Nat) ≠ 6 by decide,
        show ¬(136 ≤ 4) by decide, ↓reduceIte, ↓reduceDIte]
      exact hstD4
    obtain ⟨c1, sh1, opsE, hExE, hInv1, hfif1, hev1, hfev1⟩ :=
      core2_cmd_done_exec false clk1 hntM hnpM hpcM h2M h3M hstM4 himM hstM
        (c2Fifos_empty_after_one hEmpD hEmpM hOthM) (by rw [hfevM]; exact hcfgD)
    have hTot := (hExD.trans (Core2Exec.ofStream hExM)).trans hExE
    exact ⟨c1, sh1, _, _, _, by simpa only [Core2Cmd.outStream, List.append_nil] using hTot,
      hInv1, by rw [hfif1, hOthM ⟨3, by decide⟩ (by decide), hFif3D],
      hev1.trans (hevM.trans hevD), hfev1.trans (hfevM.trans hfevD)⟩
  | enc arg expWs =>
    simp only [hopVal, Core2Cmd.opcode, Core2Cmd.argWord, hargEq,
      show ¬((7 : Nat) = 15 ∨ 7 = 11) by decide, ↓reduceIte, core2CmdEntryPc] at hpcD h12D hstD
    rcases hCmdVal with ⟨hBnd, hExpLen⟩
    have hBndD : let kind : Fin 4 := ⟨(arg &&& 3#32).toNat, by wnf_omega⟩
        let buf := ((arg >>> 2) &&& 1#32) != 0#32
        let biasMode := (arg &&& 128#32) != 0#32
        ∀ i < mlkemN,
          if biasMode = false then (c2Poly stD buf).getD i 0 < mlkemQ
          else if kind.val = 2 then (c2Poly stD buf).getD i 0 ≤ 3332
          else if kind.val = 3 then (c2Poly stD buf).getD i 0 < mlkemQ
          else (c2Poly stD buf).getD i 0 ≤ 4997 := by
      dsimp only; rw [c2Poly_dispatchStack]; exact hBnd
    obtain ⟨cM, shM, opsM, hExM, hntM, hnpM, hpcM, h2M, h3M, himM, hstM, hEmpM, hOthM,
        hevM, hfevM⟩ :=
      core2_cmd_enc_exec hntD hnpD hpcD h2D h3D (h12D (by decide)) hstD4 hBndD hExpLen
        himD hstD (hEmpD ⟨2, by decide⟩)
    let cmpMode := (arg &&& 8#32) != 0#32
    have hpcM' : cM.pc = if !cmpMode then 0x06c#32 else 0x070#32 := by
      rw [hpcM]; dsimp only [cmpMode]
      by_cases hc : ((arg &&& 8#32) != 0#32) = true
      · simp [hc]
      · simp [hc]
    have hstM4 : ∀ v, c2StackSet stD ⟨3, by decide⟩ v ⟨4, by decide⟩ = 0x0758#32 := fun v => by
      rw [c2StackSet_ne _ (by decide)]; exact hstD4
    obtain ⟨c1, sh1, opsE, hExE, hInv1, hfif1, hev1, hfev1⟩ :=
      core2_cmd_done_exec (!cmpMode) clk1 hntM hnpM hpcM' h2M h3M (hstM4 _) himM hstM
        (c2Fifos_empty_after_one hEmpD hEmpM hOthM) (by rw [hfevM]; exact hcfgD)
    have hTot := (hExD.trans (Core2Exec.ofStream hExM)).trans hExE
    rw [core2EncPoly_dispatchStack] at hTot
    exact ⟨c1, sh1, _, _, _,
      by simpa only [Core2Cmd.outStream, List.nil_append, List.append_nil] using hTot,
      hInv1, by rw [hfif1, hOthM ⟨3, by decide⟩ (by decide), hFif3D],
      hev1.trans (hevM.trans hevD), hfev1.trans (hfevM.trans hfevD)⟩
  | dec arg ws =>
    simp only [hopVal, Core2Cmd.opcode, Core2Cmd.argWord, hargEq,
      show ¬((8 : Nat) = 15 ∨ 8 = 11) by decide, ↓reduceIte, core2CmdEntryPc] at hpcD h12D hstD
    rcases hCmdVal with ⟨hws, hBndNtt⟩
    have hBndNttD : ((arg &&& 32#32) != 0#32) = true →
        let kind : Fin 4 := ⟨(arg &&& 3#32).toNat, by wnf_omega⟩
        let buf := ((arg >>> 2) &&& 1#32) != 0#32
        let addMode := (arg &&& 8#32) != 0#32
        let clrFlag := (arg &&& 16#32) != 0#32
        let stL := core2DecLoopStack kind buf addMode clrFlag ws stD
        ∀ (i : Nat) (hi : i < 128),
          let w := stL ⟨polyBufWordOff buf + i,
            by cases buf <;> simp only [polyBufWordOff, Bool.false_eq_true, ↓reduceIte] <;> omega⟩
          swarLo16 w.toNat ≤ 3332 ∧ swarHi16 w.toNat ≤ 3332 := fun hN i hi => by
      dsimp only
      rw [core2DecLoopStack_dispatchStack _ _ _ _ _ _ _ _ (by dsimp only; omega)]
      exact hBndNtt hN i hi
    obtain ⟨cM, shM, opsM, hExM, hntM, hnpM, hpcM, h2M, h3M, himM, hstM, hEmpM, hOthM,
        hevM, hfevM⟩ :=
      core2_cmd_dec_exec hws hntD hnpD hpcD h2D h3D (h12D (by decide)) hstD4 hstD7 hBndNttD
        himD hstD (hEmpD ⟨2, by decide⟩)
    have hstM4 : swarCmdDecStack ⟨(arg &&& 3#32).toNat, by wnf_omega⟩
        (((arg >>> 2) &&& 1#32) != 0#32) ((arg &&& 8#32) != 0#32)
        ((arg &&& 16#32) != 0#32) ((arg &&& 32#32) != 0#32) ws stD ⟨4, by decide⟩ = 0x0758#32 := by
      have hbuf : ∀ b : Bool, ¬(polyBufWordOff b ≤ 4 ∧ 4 < polyBufWordOff b + 128) := by decide
      have hlp4 : core2DecLoopStack ⟨(arg &&& 3#32).toNat, by wnf_omega⟩
          (((arg >>> 2) &&& 1#32) != 0#32) ((arg &&& 8#32) != 0#32)
          ((arg &&& 16#32) != 0#32) ws stD ⟨4, by decide⟩ = 0x0758#32 := by
        unfold core2DecLoopStack
        simp only [show (4 : Nat) ≠ 3 by decide, show (4 : Nat) ≠ 6 by decide, hbuf, ↓reduceIte]
        exact hstD4
      unfold swarCmdDecStack
      cases ((arg &&& 32#32) != 0#32)
      · exact hlp4
      · simp only [↓reduceIte, swarDoNttStack_slot4]; exact hlp4
    obtain ⟨c1, sh1, opsE, hExE, hInv1, hfif1, hev1, hfev1⟩ :=
      core2_cmd_done_exec false clk1 hntM hnpM hpcM h2M h3M hstM4 himM hstM
        (c2Fifos_empty_after_one hEmpD hEmpM hOthM) (by rw [hfevM]; exact hcfgD)
    have hTot := (hExD.trans (Core2Exec.ofStream hExM)).trans hExE
    exact ⟨c1, sh1, _, _, _, by simpa only [Core2Cmd.outStream, List.append_nil] using hTot,
      hInv1, by rw [hfif1, hOthM ⟨3, by decide⟩ (by decide), hFif3D],
      hev1.trans (hevM.trans hevD), hfev1.trans (hfevM.trans hfevD)⟩
  | polyOp isSub =>
    simp only [hopVal, Core2Cmd.opcode, Core2Cmd.argWord, hargEq,
      show ¬((9 : Nat) = 15 ∨ 9 = 11) by decide, ↓reduceIte, core2CmdEntryPc] at hpcD h12D hstD
    rcases hCmdVal with ⟨hB0, hB1⟩
    have hB0D : ∀ (i : Nat) (hi : i < 128),
        swarLo16 (stD ⟨136 + i, by omega⟩).toNat < mlkemQ ∧
        swarHi16 (stD ⟨136 + i, by omega⟩).toNat < mlkemQ := fun i hi => by
      have heq := c2DispatchStack_eq_of_ne (st := st) (arg := if isSub then 1#32 else 0#32)
        (clk0 := clk0) (i := ⟨136 + i, by omega⟩) (by dsimp only; omega) (by dsimp only; omega)
      dsimp only [stD, Core2Cmd.argWord]
      rw [heq]
      exact hB0 i hi
    have hB1D : ∀ (i : Nat) (hi : i < 128),
        swarLo16 (stD ⟨8 + i, by omega⟩).toNat < mlkemQ ∧
        swarHi16 (stD ⟨8 + i, by omega⟩).toNat < mlkemQ := fun i hi => by
      have heq := c2DispatchStack_eq_of_ne (st := st) (arg := if isSub then 1#32 else 0#32)
        (clk0 := clk0) (i := ⟨8 + i, by omega⟩) (by dsimp only; omega) (by dsimp only; omega)
      dsimp only [stD, Core2Cmd.argWord]
      rw [heq]
      exact hB1 i hi
    obtain ⟨rM, hRM, hM2, hM3, hPresM, _, _⟩ :=
      c2_cmd_poly_op_spec (regs := cD.toScratchRegFile) (st := stD) (csrs := {}) (isSub := isSub)
        (by rw [cD.toScratchRegFile_get_lt16 (by decide), h2D])
        (by rw [cD.toScratchRegFile_get_lt16 (by decide), h3D])
        (by rw [cD.toScratchRegFile_get_lt16 (by decide), h12D (by decide)])
        hstD4 hB0D hB1D
    obtain ⟨cM, shM, hExM, hntM, hnpM, hpcM, hregM, _, _, himM, hstM, hfifM, hevM, hfevM⟩ :=
      c2Reach_to_coreIoExec (by decide) (by decide) (by decide) hntD hnpD hpcD himD hstD
        hRM (c2CmdPolyOpLeak_safe isSub)
    have hstM4 : swarPolyOpStack isSub stD ⟨4, by decide⟩ = 0x0758#32 := by
      rw [hPresM ⟨4, by decide⟩ (by decide)]; exact hstD4
    obtain ⟨c1, sh1, opsE, hExE, hInv1, hfif1, hev1, hfev1⟩ :=
      core2_cmd_done_exec false clk1 hntM hnpM hpcM
        (by rw [hregM .x2 (by decide), hM2]) (by rw [hregM .x3 (by decide), hM3])
        hstM4 himM hstM (fun f => by rw [hfifM]; exact hEmpD f) (by rw [hfevM]; exact hcfgD)
    have hTot := (hExD.trans (Core2Exec.coreBurst
      (hExM (List.replicate _ 0#30) List.length_replicate) core2SafeOps_nil)).trans hExE
    exact ⟨c1, sh1, _, _, _, by simpa only [Core2Cmd.outStream, List.append_nil] using hTot,
      hInv1, by rw [hfif1, hfifM, hFif3D],
      hev1.trans (hevM.trans hevD), hfev1.trans (hfevM.trans hfevD)⟩
  | popFlag arg =>
    simp only [hopVal, Core2Cmd.opcode, Core2Cmd.argWord, hargEq,
      show ¬((9 : Nat) = 15 ∨ 9 = 11) by decide, ↓reduceIte, core2CmdEntryPc] at hpcD h12D hstD
    obtain ⟨cM, shM, hExM, hSafeM, hntM, hnpM, hpcM, h2M, h3M, himM, hstM, hEntM, hOthM,
        hevM, hfevM⟩ :=
      core2_cmd_pop_flag_exec hntD hnpD hpcD h2D h3D (h12D (by decide)) hCmdVal himD hstD
        (hEmpD ⟨2, by decide⟩) (by decide)
    have hstD3 : stD ⟨3, by decide⟩ = st ⟨3, by decide⟩ := by
      dsimp only [stD]; exact c2DispatchStack_eq_of_ne (by decide) (by decide)
    have hEntM' : (shM.fifos.get ⟨2, by decide⟩).entries = [st ⟨3, by decide⟩] := by
      change (shM.fifos.get ⟨2, by decide⟩).entries = [] ++ [stD ⟨3, by decide⟩] at hEntM
      rw [hstD3] at hEntM; exact hEntM
    let shDr : BioSharedState :=
      { shM with fifos := shM.fifos.set ⟨2, by decide⟩ (shM.fifos.get ⟨2, by decide⟩).pop.2 }
    have hEmpDr : (shDr.fifos.get ⟨2, by decide⟩).entries = [] := by
      dsimp only [shDr]; rw [Vec4.get_set_same, BioFifo.pop, hEntM']
    have hOthDr : ∀ f' : FifoId, f' ≠ ⟨2, by decide⟩ → shDr.fifos.get f' = shD.fifos.get f' := by
      intro f' hf'; dsimp only [shDr]; rw [Vec4.get_set_of_ne _ hf'.symm, hOthM f' hf']
    obtain ⟨c1, sh1, opsE, hExE, hInv1, hfif1, hev1, hfev1⟩ :=
      core2_cmd_done_exec (sh₀ := shDr) true clk1 hntM hnpM hpcM h2M h3M hstD4 himM hstM
        (c2Fifos_empty_after_one hEmpD hEmpDr hOthDr) (by rw [hfevM]; exact hcfgD)
    have hTot := ((hExD.trans (Core2Exec.coreBurst
      (hExM (List.replicate c2CmdPopFlagPcs.length 0#30) List.length_replicate) hSafeM)).trans
      (Core2Exec.hostDrain2 hEntM')).trans hExE
    exact ⟨c1, sh1, _, _, _,
      by simpa only [Core2Cmd.outStream, List.nil_append, List.append_nil] using hTot,
      hInv1, by rw [hfif1, hOthDr ⟨3, by decide⟩ (by decide), hFif3D],
      hev1.trans (hevM.trans hevD), hfev1.trans (hfevM.trans hfevD)⟩

/-! ## 4. Multi-Command Program & Top-Level `BioSystemSteps` Session Theorem -/

/-- Validity predicate for a sequence of Core 2 commands starting from stack `st`. -/
def Core2ProgValid : List Core2Cmd → (Fin 392 → BitVec 32) → Prop
  | [], _ => True
  | cmd :: rest, st =>
      cmd.valid st ∧ Core2ProgValid rest (cmd.nextStack st 0#30 0#30)

/-- Functional final stack state after executing `cmds` from `st`. -/
noncomputable def core2ProgStack : List Core2Cmd → (Fin 392 → BitVec 32) → (Fin 392 → BitVec 32)
  | [], st => st
  | cmd :: rest, st => core2ProgStack rest (cmd.nextStack st 0#30 0#30)

/-- Functional `FIFO2` output stream produced by `cmds` starting from `st`. -/
noncomputable def core2ProgOut : List Core2Cmd → (Fin 392 → BitVec 32) → List (BitVec 32)
  | [], _ => []
  | cmd :: rest, st => cmd.outStream st 0#30 ++ core2ProgOut rest (cmd.nextStack st 0#30 0#30)

/-- **Multi-Command Core 2 Loop Execution (`core2_program_exec`):**
Executes any valid list `cmds : List Core2Cmd` from `Core2LoopInv`, preserving `Core2LoopInv`,
exact functional stack state `core2ProgStack cmds st`, exact `FIFO2` outputs `core2ProgOut cmds st`,
and strict `FIFO3` & `eventBits` isolation. -/
theorem core2_program_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {st : Fin 392 → BitVec 32} (cmds : List Core2Cmd)
    (hInv : Core2LoopInv st c₀ sh₀) (hVal : Core2ProgValid cmds st) :
    ∃ c₁ sh₁ inF ops pcs,
      Core2Exec c₀ sh₀ c₁ sh₁ inF (core2ProgOut cmds st) ops pcs ∧
      Core2LoopInv (core2ProgStack cmds st) c₁ sh₁ ∧
      sh₁.fifos.get ⟨3, by decide⟩ = sh₀.fifos.get ⟨3, by decide⟩ ∧
      sh₁.eventBits = sh₀.eventBits ∧ sh₁.fifoEvents = sh₀.fifoEvents := by
  induction cmds generalizing c₀ sh₀ st with
  | nil =>
    exact ⟨c₀, sh₀, [], [], [], Core2Exec.refl c₀ sh₀, hInv, rfl, rfl, rfl⟩
  | cons cmd rest ih =>
    rcases hVal with ⟨hV, hVR⟩
    obtain ⟨cM, shM, in1, ops1, pcs1, hEx1, hInvM, hF3M, hEvM, hFeM⟩ :=
      core2_cmd_step cmd 0#30 0#30 hInv hV
    obtain ⟨c1, sh1, in2, ops2, pcs2, hEx2, hInv1, hF31, hEv1, hFe1⟩ := ih hInvM hVR
    exact ⟨c1, sh1, in1 ++ in2, ops1 ++ ops2, pcs1 ++ pcs2, hEx1.trans hEx2, hInv1,
      hF31.trans hF3M, hEv1.trans hEvM, hFe1.trans hFeM⟩

/-- **Full Core 2 Session (`_start` → `cmds` → `HALT`) `Core2Exec` Theorem:**
Boots `baoweb_2k1p_768_c2` from `_start` (`pc = 0x000`), runs any valid `cmds : List Core2Cmd`,
then executes `HALT` (`cmd = 15`), zeroizing all working registers `x5..x15` and `x26`
(`gpioMask = 0`) and cleanly trapping at `0x0c8`, with exact functional stack & output stream
and strict `FIFO3` / `eventBits` preservation. -/
theorem core2_session_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {st : Fin 392 → BitVec 32} (cmds : List Core2Cmd)
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none) (hpc : c₀.pc = 0x000#32)
    (him : Core2ImemLoaded sh₀.imems)
    (hst : readBioWords 2 sh₀ 0x09e0#32 392 = List.ofFn st)
    (hemp : ∀ f : Fin 3, (sh₀.fifos.get ⟨f.val, by omega⟩).entries = [])
    (hcfg : Core2Fifo2EmptyEvCfg sh₀.fifoEvents)
    (hVal : Core2ProgValid cmds (c2BootStack st)) :
    let stFin := core2ProgStack cmds (c2BootStack st)
    let outWs := core2ProgOut cmds (c2BootStack st)
    ∃ c₁ sh₁ inF ops pcs,
      Core2Exec c₀ sh₀ c₁ sh₁ inF outWs ops pcs ∧
      c₁.trapped = true ∧ c₁.pc = 0x0c8#32 ∧
      (∀ r ∈ ([Reg.x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15] : List Reg),
        c₁.regs.get r = 0#32) ∧
      c₁.gpioMask = 0#32 ∧
      readBioWords 2 sh₁ 0x09e0#32 392 = List.ofFn stFin ∧
      sh₁.fifos.get ⟨3, by decide⟩ = sh₀.fifos.get ⟨3, by decide⟩ ∧
      sh₁.eventBits = sh₀.eventBits ∧ sh₁.fifoEvents = sh₀.fifoEvents := by
  intro stFin outWs
  obtain ⟨cB, shB, hExB, hInvB, hfifB, hevB, hfevB⟩ :=
    core2_boot_exec hnt hnp hpc him hst hemp hcfg
  obtain ⟨cP, shP, inP, opsP, pcsP, hExP, hInvP, hF3P, hEvP, hFeP⟩ :=
    core2_program_exec cmds hInvB hVal
  obtain ⟨cH, shH, opsD, hExD, hntH, hnpH, hpcH, _, _, _, himH, hstH, _, hOthH, hevH, hfevH⟩ :=
    core2_dispatch_exec 15#32 0#30 hInvP
  have hpcH' : cH.pc = 0x0b0#32 := by
    rw [hpcH]; unfold core2CmdEntryPc
    simp only [show (15#32 &&& 15#32 : BitVec 32).toNat = 15 by decide]
  have hstH' : readBioWords 2 shH 0x09e0#32 392 = List.ofFn stFin := by
    simpa only [stFin, show (15#32 &&& 15#32 : BitVec 32).toNat = 15 by decide, true_or,
      ↓reduceIte] using hstH
  obtain ⟨c1, sh1, hExH, hTr1, hpc1, hZero1, h26_1, hst1, hfif1, hev1, hfev1⟩ :=
    core2_cmd_halt_exec hntH hnpH hpcH' himH hstH'
  have hTot := ((hExB.trans hExP).trans hExD).trans hExH
  exact ⟨c1, sh1, _, _, _,
    by simpa only [List.nil_append, List.append_nil] using hTot,
    hTr1, hpc1, hZero1, h26_1, hst1,
    by rw [hfif1, hOthH ⟨3, by decide⟩ (by decide), hF3P, hfifB],
    hev1.trans (hevH.trans (hEvP.trans hevB)),
    hfev1.trans (hfevH.trans (hFeP.trans hfevB))⟩

/-- **Top-Level Zero-Kraken-TCB Headline Theorem (`core2_session_bioSystemSteps`):**
Pure `BioIsa.BioSystemSteps` end-to-end correctness, register-scrubbing halt, static binary
certification (`BLEP-001 = 0`, `0 DIV/REM`, strict `0 x19`, `0 x28/x29`, `SRAM ≤ 4,096 B`),
and live BaoWeb Core 3 (`FIFO3` / GHASH) isolation theorem for `baoweb_2k1p_768_c2`! -/
theorem core2_session_bioSystemSteps {sys₀ : BioSystem} {st : Fin 392 → BitVec 32}
    (cmds : List Core2Cmd)
    (hen : sys₀.coreEnabled.get ⟨2, by decide⟩ = true)
    (hnt : (sys₀.cores.get ⟨2, by decide⟩).trapped = false)
    (hnp : (sys₀.cores.get ⟨2, by decide⟩).pendingWb = none)
    (hpc : (sys₀.cores.get ⟨2, by decide⟩).pc = 0x000#32)
    (him : Core2ImemLoaded sys₀.shared.imems)
    (hst : readBioWords 2 sys₀.shared 0x09e0#32 392 = List.ofFn st)
    (hemp : ∀ f : Fin 3, (sys₀.shared.fifos.get ⟨f.val, by omega⟩).entries = [])
    (hcfg : Core2Fifo2EmptyEvCfg sys₀.shared.fifoEvents)
    (hVal : Core2ProgValid cmds (c2BootStack st)) :
    let stFin := core2ProgStack cmds (c2BootStack st)
    BaoWeb2k1pStaticOk baoweb_2k1p_768_c2 ∧
    ∃ evs sys₁,
      BioSystemSteps evs sys₀ sys₁ ∧
      (sys₁.cores.get ⟨2, by decide⟩).trapped = true ∧
      (sys₁.cores.get ⟨2, by decide⟩).pc = 0x0c8#32 ∧
      (∀ r ∈ ([Reg.x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15] : List Reg),
        (sys₁.cores.get ⟨2, by decide⟩).regs.get r = 0#32) ∧
      (sys₁.cores.get ⟨2, by decide⟩).gpioMask = 0#32 ∧
      readBioWords 2 sys₁.shared 0x09e0#32 392 = List.ofFn stFin ∧
      sys₁.shared.fifos.get ⟨3, by decide⟩ = sys₀.shared.fifos.get ⟨3, by decide⟩ ∧
      sys₁.shared.eventBits = sys₀.shared.eventBits ∧
      sys₁.shared.fifoEvents = sys₀.shared.fifoEvents := by
  intro stFin
  obtain ⟨c₁, sh₁, _, _, _, hEx, hTr1, hpc1, hZero1, h26_1, hst1, hF3, hEv, hFe⟩ :=
    core2_session_exec cmds hnt hnp hpc him hst hemp hcfg hVal
  obtain ⟨evs, hSteps⟩ := hEx.to_bioSystemSteps hen
  refine ⟨allBaoWeb2k1p768Images_static_ok baoweb_2k1p_768_c2 (by simp [allBaoWeb2k1p768Images]),
    evs, { sys₀ with cores := sys₀.cores.set ⟨2, by decide⟩ c₁, shared := sh₁ }, hSteps,
    by rw [Vec4.get_set_same]; exact hTr1,
    by rw [Vec4.get_set_same]; exact hpc1,
    fun r hr => by rw [Vec4.get_set_same]; exact hZero1 r hr,
    by rw [Vec4.get_set_same]; exact h26_1,
    hst1, hF3, hEv, hFe⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p
