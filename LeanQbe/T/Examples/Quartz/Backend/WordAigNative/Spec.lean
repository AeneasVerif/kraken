/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.Cec.Ref.Wire
public import LeanQbe.T.Examples.Cec.Seq.Aiger
public import LeanQbe.T.Examples.Cec.ShardCoverNative.Spec
public import LeanQbe.T.Examples.Quartz.Backend.WordNetlist
public import LeanQbe.T.Examples.Quartz.Backend.BitsPack
import LeanQbe.T.Examples.Cec.Seq.AigGrind
import LeanQbe.T.Examples.Quartz.Grind

/-!
# Pure Wire Specification & Soundness for Native `WordNetlist → AigerSeq` Lowering Checker
(`Quartz.Backend.WordAigNative.Spec`)

Pure-Lean (`<= std3`, `0` QBE/WP/ISA imports) specification and soundness proofs for the native
x86-64 `WordModule → AigerSeq` lowering witness checker (`check_word_aig`):
- `WAG1` (`aigBuf`): flat little-endian `AigerSeq` wire format (`[magic, nIn, nReg, nOut, nGates]`,
  `nGates` `(lhs, rhs)` pairs, `nReg` `latchNext`, `nOut` `outs`).
- `WRD1` (`wordBuf`): flat little-endian `WordModule` wire format covering **all 20 `WordOp`s**
  (`const`, `not`, `and`, `or`, `xor`, `add`, `sub`, `mul`, `shl`, `lshr`, `ashr`, `eq`, `ult`,
  `slt`, `extract`, `concat`, `zext`, `sext`, `rep`, `ite`).
- `WAW1` (`witBuf`): flat little-endian witness table (`slotMeta = (off, width, auxOff)`,
  `slotLits`, `auxLits`) verified with `0` scratch bytes.
- `checkAndLit`, `checkXorLit`, `checkIteLit`, `checkFaLit`: strashing-agnostic gate-equation
  checkers handling both unoptimized and constant-folded/strashed AIGs.
- `WordAigOk` & `wordAigRaw_sound`: proves `g.Wf` and bit-exact `nextState` / `outFn` agreement
  between `g.toSeqCircuit []` and `m.toSeqCircuit []` for every input and register valuation!
- `buildWordAigWitness`: fast runtime compiler + witness emitter from any `WordModule In Reg Out`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Backend.WordAigNative

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Seq.AigGrind
open LeanQbe.T.Examples.Cec.ShardCoverNative (rdU32At pushU32LE u32ToLEBytes)
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Grind
open scoped LeanQbe.T.Examples.Cec.Seq.AigGrind LeanQbe.T.Examples.Quartz.Grind

public section

/-! ## 1. Wire Format Constants & `WAG1` / `WRD1` / `WAW1` Layout Predicates -/

@[expose] def wag1Magic : UInt32 := 0x31474157  -- "WAG1"
@[expose] def wrd1Magic : UInt32 := 0x31445257  -- "WRD1"
@[expose] def waw1Magic : UInt32 := 0x31574157  -- "WAW1"

/-- Maximum single-slot bit-width supported by packed `u64` args (`2^20 = 1,048,576`). -/
@[expose] def waMaxWidth : Nat := 1048576

/-- Decoded `AigerSeq` header + array view of a `WAG1` byte buffer. -/
structure WagAigView (bs : List UInt8) (g : AigerSeq) : Prop where
  len_ge   : 20 ≤ bs.length
  magic_eq : rdU32At bs 0 = wag1Magic
  i_eq     : (rdU32At bs 4).toNat = g.I
  l_eq     : (rdU32At bs 8).toNat = g.L
  o_eq     : (rdU32At bs 12).toNat = g.O
  a_eq     : (rdU32At bs 16).toNat = g.A
  len_eq   : bs.length = 20 + 8 * g.A + 4 * g.L + 4 * g.O
  ands_sz  : g.ands.size = g.A
  next_sz  : g.latchNext.size = g.L
  reset_sz : g.latchReset.size = g.L
  outs_sz  : g.outs.size = g.O
  ands_eq  : ∀ i (hi : i < g.A),
    g.ands[i]'(ands_sz ▸ hi) = (rdU32At bs (20 + 8 * i), rdU32At bs (20 + 8 * i + 4))
  next_eq  : ∀ i (hi : i < g.L),
    g.latchNext[i]'(next_sz ▸ hi) = rdU32At bs (20 + 8 * g.A + 4 * i)
  outs_eq  : ∀ i (hi : i < g.O),
    g.outs[i]'(outs_sz ▸ hi) = rdU32At bs (20 + 8 * g.A + 4 * g.L + 4 * i)

/-- Canonical `WordOp` tag encoding (`0..19`). -/
@[expose] def wordOpTag : WordOp → Nat
  | .const _ _        => 0
  | .not _ _          => 1
  | .and _ _ _        => 2
  | .or _ _ _         => 3
  | .xor _ _ _        => 4
  | .add _ _ _        => 5
  | .sub _ _ _        => 6
  | .mul _ _ _        => 7
  | .shl _ _ _ _      => 8
  | .lshr _ _ _ _     => 9
  | .ashr _ _ _ _     => 10
  | .eq _ _ _         => 11
  | .ult _ _ _        => 12
  | .slt _ _ _        => 13
  | .extract _ _ _ _  => 14
  | .concat _ _ _ _   => 15
  | .zext _ _ _       => 16
  | .sext _ _ _       => 17
  | .rep _ _ _        => 18
  | .ite _ _ _ _      => 19

/-- Byte offset helpers for `WRD1` sections given header counts. -/
@[expose] def wrdInWOff : Nat := 32
@[expose] def wrdRegWOff (nInS : Nat) : Nat := 32 + 4 * nInS
@[expose] def wrdOutWOff (nInS nRegS : Nat) : Nat := 32 + 4 * nInS + 4 * nRegS
@[expose] def wrdStmtOff (nInS nRegS nOutS : Nat) : Nat :=
  32 + 4 * nInS + 4 * nRegS + 4 * nOutS
@[expose] def wrdNextOff (nInS nRegS nOutS nStmts : Nat) : Nat :=
  wrdStmtOff nInS nRegS nOutS + 20 * nStmts
@[expose] def wrdOutSOff (nInS nRegS nOutS nStmts : Nat) : Nat :=
  wrdNextOff nInS nRegS nOutS nStmts + 4 * nRegS
@[expose] def wrdConstOff (nInS nRegS nOutS nStmts : Nat) : Nat :=
  wrdOutSOff nInS nRegS nOutS nStmts + 4 * nOutS
@[expose] def wrdTotalBytes (nInS nRegS nOutS nStmts nConst : Nat) : Nat :=
  wrdConstOff nInS nRegS nOutS nStmts + 4 * nConst

/-- Exact correspondence between a `WordOp` and its 5-word record at `off` in `wordBs`
plus the `constBits` pool at `constBase`. -/
@[expose] def WordOpMatches (wordBs : List UInt8) (constBase nConst off : Nat) :
    WordOp → Prop
  | .const w val =>
    let bitOff := (rdU32At wordBs (off + 8)).toNat
    (rdU32At wordBs off).toNat = 0 ∧ (rdU32At wordBs (off + 4)).toNat = w ∧
    bitOff + w ≤ nConst ∧
    ∀ j < w, rdU32At wordBs (constBase + 4 * (bitOff + j)) = if val.getLsbD j then 1 else 0
  | .not w a =>
    (rdU32At wordBs off).toNat = 1 ∧ (rdU32At wordBs (off + 4)).toNat = w ∧
    (rdU32At wordBs (off + 8)).toNat = a
  | .and w a b =>
    (rdU32At wordBs off).toNat = 2 ∧ (rdU32At wordBs (off + 4)).toNat = w ∧
    (rdU32At wordBs (off + 8)).toNat = a ∧ (rdU32At wordBs (off + 12)).toNat = b
  | .or w a b =>
    (rdU32At wordBs off).toNat = 3 ∧ (rdU32At wordBs (off + 4)).toNat = w ∧
    (rdU32At wordBs (off + 8)).toNat = a ∧ (rdU32At wordBs (off + 12)).toNat = b
  | .xor w a b =>
    (rdU32At wordBs off).toNat = 4 ∧ (rdU32At wordBs (off + 4)).toNat = w ∧
    (rdU32At wordBs (off + 8)).toNat = a ∧ (rdU32At wordBs (off + 12)).toNat = b
  | .add w a b =>
    (rdU32At wordBs off).toNat = 5 ∧ (rdU32At wordBs (off + 4)).toNat = w ∧
    (rdU32At wordBs (off + 8)).toNat = a ∧ (rdU32At wordBs (off + 12)).toNat = b
  | .sub w a b =>
    (rdU32At wordBs off).toNat = 6 ∧ (rdU32At wordBs (off + 4)).toNat = w ∧
    (rdU32At wordBs (off + 8)).toNat = a ∧ (rdU32At wordBs (off + 12)).toNat = b
  | .mul w a b =>
    (rdU32At wordBs off).toNat = 7 ∧ (rdU32At wordBs (off + 4)).toNat = w ∧
    (rdU32At wordBs (off + 8)).toNat = a ∧ (rdU32At wordBs (off + 12)).toNat = b
  | .shl w nw a s =>
    (rdU32At wordBs off).toNat = 8 ∧ (rdU32At wordBs (off + 4)).toNat = w ∧
    (rdU32At wordBs (off + 8)).toNat = nw ∧ (rdU32At wordBs (off + 12)).toNat = a ∧
    (rdU32At wordBs (off + 16)).toNat = s
  | .lshr w nw a s =>
    (rdU32At wordBs off).toNat = 9 ∧ (rdU32At wordBs (off + 4)).toNat = w ∧
    (rdU32At wordBs (off + 8)).toNat = nw ∧ (rdU32At wordBs (off + 12)).toNat = a ∧
    (rdU32At wordBs (off + 16)).toNat = s
  | .ashr w nw a s =>
    (rdU32At wordBs off).toNat = 10 ∧ (rdU32At wordBs (off + 4)).toNat = w ∧
    (rdU32At wordBs (off + 8)).toNat = nw ∧ (rdU32At wordBs (off + 12)).toNat = a ∧
    (rdU32At wordBs (off + 16)).toNat = s
  | .eq w a b =>
    (rdU32At wordBs off).toNat = 11 ∧ (rdU32At wordBs (off + 4)).toNat = w ∧
    (rdU32At wordBs (off + 8)).toNat = a ∧ (rdU32At wordBs (off + 12)).toNat = b
  | .ult w a b =>
    (rdU32At wordBs off).toNat = 12 ∧ (rdU32At wordBs (off + 4)).toNat = w ∧
    (rdU32At wordBs (off + 8)).toNat = a ∧ (rdU32At wordBs (off + 12)).toNat = b
  | .slt w a b =>
    (rdU32At wordBs off).toNat = 13 ∧ (rdU32At wordBs (off + 4)).toNat = w ∧
    (rdU32At wordBs (off + 8)).toNat = a ∧ (rdU32At wordBs (off + 12)).toNat = b
  | .extract aw lo len a =>
    (rdU32At wordBs off).toNat = 14 ∧ (rdU32At wordBs (off + 4)).toNat = aw ∧
    (rdU32At wordBs (off + 8)).toNat = lo ∧ (rdU32At wordBs (off + 12)).toNat = len ∧
    (rdU32At wordBs (off + 16)).toNat = a
  | .concat w1 w2 hi lo =>
    (rdU32At wordBs off).toNat = 15 ∧ (rdU32At wordBs (off + 4)).toNat = w1 ∧
    (rdU32At wordBs (off + 8)).toNat = w2 ∧ (rdU32At wordBs (off + 12)).toNat = hi ∧
    (rdU32At wordBs (off + 16)).toNat = lo
  | .zext aw w' a =>
    (rdU32At wordBs off).toNat = 16 ∧ (rdU32At wordBs (off + 4)).toNat = aw ∧
    (rdU32At wordBs (off + 8)).toNat = w' ∧ (rdU32At wordBs (off + 12)).toNat = a
  | .sext aw w' a =>
    (rdU32At wordBs off).toNat = 17 ∧ (rdU32At wordBs (off + 4)).toNat = aw ∧
    (rdU32At wordBs (off + 8)).toNat = w' ∧ (rdU32At wordBs (off + 12)).toNat = a
  | .rep ew n a =>
    (rdU32At wordBs off).toNat = 18 ∧ (rdU32At wordBs (off + 4)).toNat = ew ∧
    (rdU32At wordBs (off + 8)).toNat = n ∧ (rdU32At wordBs (off + 12)).toNat = a
  | .ite w c t f =>
    (rdU32At wordBs off).toNat = 19 ∧ (rdU32At wordBs (off + 4)).toNat = w ∧
    (rdU32At wordBs (off + 8)).toNat = c ∧ (rdU32At wordBs (off + 12)).toNat = t ∧
    (rdU32At wordBs (off + 16)).toNat = f

/-- Exact correspondence between a `WRD1` byte buffer and `m : WordModule In Reg Out`. -/
structure WordModView {In Reg Out : List Nat} (bs : List UInt8)
    (m : WordModule In Reg Out) : Prop where
  len_ge     : 32 ≤ bs.length
  magic_eq   : rdU32At bs 0 = wrd1Magic
  nInS_eq    : (rdU32At bs 4).toNat = In.length
  nRegS_eq   : (rdU32At bs 8).toNat = Reg.length
  nStmts_eq  : (rdU32At bs 12).toNat = m.stmts.size
  nOutS_eq   : (rdU32At bs 16).toNat = Out.length
  nInB_eq    : (rdU32At bs 24).toNat = In.sum
  nRegB_eq   : (rdU32At bs 28).toNat = Reg.sum
  len_eq     : bs.length =
    wrdTotalBytes In.length Reg.length Out.length m.stmts.size (rdU32At bs 20).toNat
  inW_eq     : ∀ k (hk : k < In.length), (rdU32At bs (wrdInWOff + 4 * k)).toNat = In[k]'hk
  regW_eq    : ∀ k (hk : k < Reg.length),
    (rdU32At bs (wrdRegWOff In.length + 4 * k)).toNat = Reg[k]'hk
  outW_eq    : ∀ k (hk : k < Out.length),
    (rdU32At bs (wrdOutWOff In.length Reg.length + 4 * k)).toNat = Out[k]'hk
  stmts_eq   : ∀ s (hs : s < m.stmts.size),
    WordOpMatches bs (wrdConstOff In.length Reg.length Out.length m.stmts.size)
      (rdU32At bs 20).toNat (wrdStmtOff In.length Reg.length Out.length + 20 * s) (m.stmts[s]'hs)
  nextReg_sz : m.nextRegSlots.size = Reg.length
  nextReg_eq : ∀ k (hk : k < Reg.length),
    (rdU32At bs (wrdNextOff In.length Reg.length Out.length m.stmts.size + 4 * k)).toNat =
      m.nextRegSlots[k]'(nextReg_sz ▸ hk)
  outS_sz    : m.outSlots.size = Out.length
  outS_eq    : ∀ k (hk : k < Out.length),
    (rdU32At bs (wrdOutSOff In.length Reg.length Out.length m.stmts.size + 4 * k)).toNat =
      m.outSlots[k]'(outS_sz ▸ hk)

/-! ## 2. Strashing-Agnostic Gate-Equation Predicates & Soundness (`<= std3`) -/

/-- Exact AND-gate equation predicate matching `wa_check_and`:
`a` and `b` are bounded in `g`, and `res` equals either a constant-folded simplification or an
even gate literal `2 * nd` whose gate inputs in `g.nodes` are `(a, b)` or `(b, a)`. -/
@[expose] def CheckAndLit (g : Aig) (res a b : UInt32) : Prop :=
  (a >>> 1).toNat < g.A + 1 + g.nodes.size ∧
  (b >>> 1).toNat < g.A + 1 + g.nodes.size ∧
  if a = 0 ∨ b = 0 then res = 0
  else if a = 1 then res = b
  else if b = 1 then res = a
  else if a = b then res = a
  else if a = (b ^^^ 1) then res = 0
  else
    (res &&& 1) = 0 ∧
    let nd := (res >>> 1).toNat
    g.A + 1 ≤ nd ∧
    ∃ hlt : nd - (g.A + 1) < g.nodes.size,
      let (gl, gr) := g.nodes[nd - (g.A + 1)]'hlt
      (gl = a ∧ gr = b) ∨ (gl = b ∧ gr = a)

theorem checkAndLit_sound {g : Aig} (hwf : g.Wf) {res a b : UInt32}
    (h : CheckAndLit g res a b) :
    (res >>> 1).toNat < g.A + 1 + g.nodes.size ∧
    ∀ ρ, g.evalLit ρ res = (g.evalLit ρ a && g.evalLit ρ b) := by
  rcases h with ⟨ha, hb, hbody⟩
  by_cases h0 : a = 0 ∨ b = 0
  · rw [ite_eq_left h0] at hbody; subst hbody
    refine ⟨by aig_step_grind, fun ρ => ?_⟩
    rcases h0 with rfl | rfl <;> simp [Aig.evalLit_zero]
  · rw [ite_eq_right h0] at hbody
    by_cases ha1 : a = 1
    · rw [ite_eq_left ha1] at hbody; subst ha1; subst hbody
      exact ⟨hb, fun ρ => by simp [Aig.evalLit_one]⟩
    · rw [ite_eq_right ha1] at hbody
      by_cases hb1 : b = 1
      · rw [ite_eq_left hb1] at hbody; subst hb1; subst hbody
        exact ⟨ha, fun ρ => by simp [Aig.evalLit_one]⟩
      · rw [ite_eq_right hb1] at hbody
        by_cases hab : a = b
        · rw [ite_eq_left hab] at hbody; subst hab; subst hbody
          exact ⟨ha, fun ρ => by simp⟩
        · rw [ite_eq_right hab] at hbody
          by_cases hinv : a = (b ^^^ 1)
          · rw [ite_eq_left hinv] at hbody; subst hinv; subst hbody
            refine ⟨by aig_step_grind, fun ρ => ?_⟩
            rw [Aig.evalLit_zero, Aig.evalLit_xor_one]; cases g.evalLit ρ b <;> rfl
          · rw [ite_eq_right hinv] at hbody
            rcases hbody with ⟨heven, hge, hlt, hpair⟩
            refine ⟨by omega, fun ρ => ?_⟩
            dsimp only [Aig.evalLit]
            have hndEq : (res >>> 1).toNat = g.A + 1 + ((res >>> 1).toNat - (g.A + 1)) := by omega
            have hbit0 : (res &&& 1 != 0) = false := by rw [heven]; rfl
            rw [hbit0, Bool.xor_false, hndEq, Aig.evalNode_gate hwf ρ hlt]
            dsimp only at hpair
            rcases hpair with ⟨hgl, hgr⟩ | ⟨hgl, hgr⟩
            · rw [hgl, hgr]; rfl
            · rw [hgl, hgr, Bool.and_comm]; rfl

/-- `CheckOrLit` via De Morgan on `CheckAndLit`. -/
@[expose] def CheckOrLit (g : Aig) (res a b : UInt32) : Prop :=
  CheckAndLit g (res ^^^ 1) (a ^^^ 1) (b ^^^ 1)

theorem checkOrLit_sound {g : Aig} (hwf : g.Wf) {res a b : UInt32}
    (h : CheckOrLit g res a b) :
    (res >>> 1).toNat < g.A + 1 + g.nodes.size ∧
    ∀ ρ, g.evalLit ρ res = (g.evalLit ρ a || g.evalLit ρ b) := by
  obtain ⟨hbd, hev⟩ := checkAndLit_sound hwf h
  have hbd' : (res >>> 1).toNat < g.A + 1 + g.nodes.size := by
    have : ((res ^^^ 1) >>> 1).toNat = (res >>> 1).toNat := by aig_step_grind
    omega
  refine ⟨hbd', fun ρ => ?_⟩
  have := hev ρ
  rw [Aig.evalLit_xor_one, Aig.evalLit_xor_one, Aig.evalLit_xor_one] at this
  cases h1 : g.evalLit ρ res <;> cases h2 : g.evalLit ρ a <;> cases h3 : g.evalLit ρ b <;>
    simp_all

/-- `CheckXorLit`: `w1 = a ∧ b`, `w2 = ¬a ∧ ¬b`, `res = ¬w1 ∧ ¬w2`. -/
@[expose] def CheckXorLit (g : Aig) (res a b w1 w2 : UInt32) : Prop :=
  CheckAndLit g w1 a b ∧ CheckAndLit g w2 (a ^^^ 1) (b ^^^ 1) ∧
  CheckAndLit g res (w1 ^^^ 1) (w2 ^^^ 1)

theorem checkXorLit_sound {g : Aig} (hwf : g.Wf) {res a b w1 w2 : UInt32}
    (h : CheckXorLit g res a b w1 w2) :
    (res >>> 1).toNat < g.A + 1 + g.nodes.size ∧
    ∀ ρ, g.evalLit ρ res = (g.evalLit ρ a ^^ g.evalLit ρ b) := by
  obtain ⟨_, hev1⟩ := checkAndLit_sound hwf h.1
  obtain ⟨_, hev2⟩ := checkAndLit_sound hwf h.2.1
  obtain ⟨hbd, hev3⟩ := checkAndLit_sound hwf h.2.2
  refine ⟨hbd, fun ρ => ?_⟩
  have h1 := hev1 ρ; have h2 := hev2 ρ; have h3 := hev3 ρ
  rw [Aig.evalLit_xor_one, Aig.evalLit_xor_one] at h2 h3
  rw [h3, h1, h2]
  cases g.evalLit ρ a <;> cases g.evalLit ρ b <;> rfl

/-- `CheckIteLit`: `w1 = c ∧ t`, `w2 = ¬c ∧ f`, `res = w1 ∨ w2` (or `t = f ∧ res = t`). -/
@[expose] def CheckIteLit (g : Aig) (res c t f w1 w2 : UInt32) : Prop :=
  (t = f ∧ res = t ∧ (t >>> 1).toNat < g.A + 1 + g.nodes.size) ∨
  (CheckAndLit g w1 c t ∧ CheckAndLit g w2 (c ^^^ 1) f ∧ CheckOrLit g res w1 w2)

theorem checkIteLit_sound {g : Aig} (hwf : g.Wf) {res c t f w1 w2 : UInt32}
    (h : CheckIteLit g res c t f w1 w2) :
    (res >>> 1).toNat < g.A + 1 + g.nodes.size ∧
    ∀ ρ, g.evalLit ρ res = if g.evalLit ρ c then g.evalLit ρ t else g.evalLit ρ f := by
  rcases h with ⟨rfl, rfl, hbd⟩ | ⟨h1, h2, h3⟩
  · exact ⟨hbd, fun ρ => by cases g.evalLit ρ c <;> rfl⟩
  · obtain ⟨_, hev1⟩ := checkAndLit_sound hwf h1
    obtain ⟨_, hev2⟩ := checkAndLit_sound hwf h2
    obtain ⟨hbd, hev3⟩ := checkOrLit_sound hwf h3
    refine ⟨hbd, fun ρ => ?_⟩
    have e1 := hev1 ρ; have e2 := hev2 ρ; have e3 := hev3 ρ
    rw [Aig.evalLit_xor_one] at e2
    rw [e3, e1, e2]
    cases g.evalLit ρ c <;> cases g.evalLit ρ t <;> cases g.evalLit ρ f <;> rfl

/-- `CheckFaLit`: full-adder gate equations (`sum = a ⊕ b ⊕ cin`, `cout = atLeastTwo a b cin`). -/
@[expose] def CheckFaLit (g : Aig) (sum cout a b cin w1 w2 axb w3 w4 ab cAxb : UInt32) : Prop :=
  CheckXorLit g axb a b w1 w2 ∧
  CheckXorLit g sum axb cin w3 w4 ∧
  CheckAndLit g ab a b ∧
  CheckAndLit g cAxb axb cin ∧
  CheckOrLit g cout ab cAxb

theorem checkFaLit_sound {g : Aig} (hwf : g.Wf) {sum cout a b cin w1 w2 axb w3 w4 ab cAxb : UInt32}
    (h : CheckFaLit g sum cout a b cin w1 w2 axb w3 w4 ab cAxb) :
    (sum >>> 1).toNat < g.A + 1 + g.nodes.size ∧
    (cout >>> 1).toNat < g.A + 1 + g.nodes.size ∧
    ∀ ρ, g.evalLit ρ sum = ((g.evalLit ρ a ^^ g.evalLit ρ b) ^^ g.evalLit ρ cin) ∧
         g.evalLit ρ cout = Bool.atLeastTwo (g.evalLit ρ a) (g.evalLit ρ b) (g.evalLit ρ cin) := by
  obtain ⟨_, haxb⟩ := checkXorLit_sound hwf h.1
  obtain ⟨hbdS, hsum⟩ := checkXorLit_sound hwf h.2.1
  obtain ⟨_, hab⟩ := checkAndLit_sound hwf h.2.2.1
  obtain ⟨_, hca⟩ := checkAndLit_sound hwf h.2.2.2.1
  obtain ⟨hbdC, hco⟩ := checkOrLit_sound hwf h.2.2.2.2
  refine ⟨hbdS, hbdC, fun ρ => ⟨?_, ?_⟩⟩
  · rw [hsum ρ, haxb ρ]
  · rw [hco ρ, hab ρ, hca ρ, haxb ρ]
    unfold Bool.atLeastTwo
    cases g.evalLit ρ a <;> cases g.evalLit ρ b <;> cases g.evalLit ρ cin <;> rfl

/-! ## 3. Compound Operation Witness Soundness (`add`/`sub`/`ult`/`slt`/`eq`/`shift`/`mul`) -/

private theorem bv_carry_zero {w : Nat} (a b : BitVec w) (c : Bool) :
    BitVec.carry 0 a b c = c := by cases c <;> simp [BitVec.carry, Nat.mod_one]

/-- Ripple-carry chain soundness: if each bit `j < w` satisfies `CheckFaLit` from `cin0`, then
`sumLit` evaluates to `va + vb + cin0` and final carry evaluates to `BitVec.carry w va vb cin0`. -/
theorem addChain_sound {g : Aig} (hwf : g.Wf) {w : Nat} {cin0 : Bool}
    {aLit bLit sumLit carryLit : Nat → UInt32}
    (hcin0 : carryLit 0 = if cin0 then 1 else 0)
    (hfa : ∀ j < w, ∃ w1 w2 axb w3 w4 ab cAxb,
      CheckFaLit g (sumLit j) (carryLit (j + 1)) (aLit j) (bLit j) (carryLit j)
        w1 w2 axb w3 w4 ab cAxb)
    (ρ : Nat → Bool) (va vb : BitVec w)
    (ha : ∀ j < w, g.evalLit ρ (aLit j) = va.getLsbD j)
    (hb : ∀ j < w, g.evalLit ρ (bLit j) = vb.getLsbD j) :
    g.evalLit ρ (carryLit w) = BitVec.carry w va vb cin0 ∧
    ∀ j < w, g.evalLit ρ (sumLit j) =
      (va + vb + BitVec.setWidth w (BitVec.ofBool cin0)).getLsbD j := by
  have hcarry : ∀ k ≤ w, g.evalLit ρ (carryLit k) = BitVec.carry k va vb cin0 := by
    intro k
    induction k with
    | zero =>
      intro _; rw [hcin0, bv_carry_zero]; cases cin0 <;> simp [Aig.evalLit_zero, Aig.evalLit_one]
    | succ k ih =>
      intro hk
      obtain ⟨w1, w2, axb, w3, w4, ab, cAxb, hfak⟩ := hfa k (by omega)
      have hev := (checkFaLit_sound hwf hfak).2.2 ρ
      have hsub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
      rw [hev.2, ha k (by omega), hb k (by omega), ih (by omega), BitVec.carry_succ]
  refine ⟨hcarry w (Nat.le_refl w), fun j hj => ?_⟩
  obtain ⟨w1, w2, axb, w3, w4, ab, cAxb, hfaj⟩ := hfa j hj
  have hev := (checkFaLit_sound hwf hfaj).2.2 ρ
  rw [hev.1, ha j hj, hb j hj, hcarry j (by omega), BitVec.getLsbD_add_add_bool hj, Bool.xor_assoc]

/-- `eq` reduction chain soundness. -/
theorem eqChain_sound {g : Aig} (hwf : g.Wf) {w : Nat}
    {aLit bLit accLit : Nat → UInt32}
    (hacc0 : accLit 0 = 1)
    (hstep : ∀ j < w, ∃ w1 w2 xj,
      CheckXorLit g xj (aLit j) (bLit j) w1 w2 ∧
      CheckAndLit g (accLit (j + 1)) (accLit j) (xj ^^^ 1))
    (ρ : Nat → Bool) (va vb : BitVec w)
    (ha : ∀ j < w, g.evalLit ρ (aLit j) = va.getLsbD j)
    (hb : ∀ j < w, g.evalLit ρ (bLit j) = vb.getLsbD j) :
    g.evalLit ρ (accLit w) = (va == vb) := by
  have hinv : ∀ k ≤ w, g.evalLit ρ (accLit k) =
      decide (∀ i < k, va.getLsbD i = vb.getLsbD i) := by
    intro k
    induction k with
    | zero => intro _; rw [hacc0, Aig.evalLit_one]; simp
    | succ k ih =>
      intro hk
      obtain ⟨w1, w2, xj, hx, ha'⟩ := hstep k (by omega)
      have ex := (checkXorLit_sound hwf hx).2 ρ
      have ea := (checkAndLit_sound hwf ha').2 ρ
      rw [ea, ih (by omega), Aig.evalLit_xor_one, ex, ha k (by omega), hb k (by omega)]
      by_cases hprev : ∀ i < k, va.getLsbD i = vb.getLsbD i
      · by_cases hcur : va.getLsbD k = vb.getLsbD k
        · have hall : ∀ i < k + 1, va.getLsbD i = vb.getLsbD i := fun i hi => by
            by_cases hik : i = k
            · subst hik; exact hcur
            · exact hprev i (by omega)
          rw [decide_eq_true hprev, decide_eq_true hall, hcur]; simp
        · have hnot : ¬ ∀ i < k + 1, va.getLsbD i = vb.getLsbD i := fun hall =>
            hcur (hall k (Nat.lt_succ_self k))
          rw [decide_eq_true hprev, decide_eq_false hnot, Bool.true_and]
          cases h1 : va.getLsbD k <;> cases h2 : vb.getLsbD k <;> simp_all
      · have hnot : ¬ ∀ i < k + 1, va.getLsbD i = vb.getLsbD i := fun hall =>
          hprev (fun i hi => hall i (by omega))
        rw [decide_eq_false hprev, decide_eq_false hnot, Bool.false_and]
  rw [hinv w (Nat.le_refl w)]
  by_cases heq : va = vb
  · subst heq; simp
  · have hne : ¬ ∀ i < w, va.getLsbD i = vb.getLsbD i := fun h => heq (BitVec.eq_of_getLsbD_eq h)
    simp [heq, hne]

/-- Bit-level shift index semantics for barrel shift stage (`kind`: 0=shl, 1=lshr, 2=ashr). -/
@[expose] def shiftBitLit (kind w step : Nat) (curLit : Nat → UInt32) (j : Nat) : UInt32 :=
  if kind == 0 then
    if step ≤ j then curLit (j - step) else 0
  else if kind == 1 then
    if j + step < w then curLit (j + step) else 0
  else
    if j + step < w then curLit (j + step) else curLit (w - 1)

@[expose] def evalShiftByKind (kind : Nat) {w : Nat} (v : BitVec w) (s : Nat) : BitVec w :=
  if kind == 0 then v <<< s
  else if kind == 1 then v >>> s
  else v.sshiftRight s

private theorem evalShiftByKind_zero (kind : Nat) {w : Nat} (v : BitVec w) :
    evalShiftByKind kind v 0 = v := by
  unfold evalShiftByKind
  by_cases h0 : kind == 0
  · simp [h0]
  · by_cases h1 : kind == 1
    · simp [h0, h1]
    · simp [h0, h1]

private theorem evalShiftByKind_add (kind : Nat) {w : Nat} (v : BitVec w) (a b : Nat) :
    evalShiftByKind kind (evalShiftByKind kind v a) b = evalShiftByKind kind v (a + b) := by
  unfold evalShiftByKind
  by_cases h0 : kind == 0
  · simp only [h0, ↓reduceIte]; apply BitVec.eq_of_getLsbD_eq; intro i hi; quartz_bv_grind
  · by_cases h1 : kind == 1
    · simp only [h0, h1, Bool.false_eq_true, ↓reduceIte]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_ushiftRight, Nat.add_assoc]
    · simp only [h0, h1, Bool.false_eq_true, ↓reduceIte]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_sshiftRight, decide_eq_false (show ¬ w ≤ i by omega),
        Bool.not_false, Bool.true_and, BitVec.msb_eq_getLsbD_last]
      by_cases hb : b + i < w
      · simp only [hb, ↓reduceIte, decide_eq_false (show ¬ w ≤ b + i by omega),
          Bool.not_false, Bool.true_and]
        have hadd : a + (b + i) = a + b + i := by omega
        by_cases hab : a + b + i < w
        · simp [hab, hadd]
        · simp [hab, hadd]
      · simp only [hb, ↓reduceIte, show ¬ a + b + i < w by omega,
          decide_eq_false (show ¬ w ≤ w - 1 by omega), Bool.not_false, Bool.true_and]
        by_cases ha : a + (w - 1) < w
        · have ha0 : a = 0 := by omega
          subst ha0; simp only [Nat.zero_add, show w - 1 < w by omega, ↓reduceIte]
        · simp only [ha, ↓reduceIte]

private theorem shiftBitLit_eval {g : Aig} {kind w p : Nat} {curLit : Nat → UInt32}
    (ρ : Nat → Bool) (v : BitVec w)
    (hcur : ∀ j < w, g.evalLit ρ (curLit j) = v.getLsbD j)
    (hw24 : w < 2 ^ 24) :
    let step := if p < 24 then 2 ^ p else w
    ∀ j < w, g.evalLit ρ (shiftBitLit kind w step curLit j) =
      (evalShiftByKind kind v (2 ^ p)).getLsbD j := by
  intro step j hj
  have hge24 : ¬ p < 24 → w ≤ 2 ^ p := fun hge => by
    have h24 : 24 ≤ p := by omega
    have hpow : 2 ^ 24 ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) h24
    omega
  unfold shiftBitLit evalShiftByKind
  by_cases h0 : kind == 0
  · simp only [h0, ↓reduceIte, BitVec.getLsbD_shiftLeft, hj, decide_true, Bool.true_and]
    by_cases hp : p < 24
    · have hst : step = 2 ^ p := ite_eq_left hp
      rw [hst]
      by_cases hle : 2 ^ p ≤ j
      · simp [hle, show ¬ j < 2 ^ p by omega, hcur (j - 2 ^ p) (by omega)]
      · simp [hle, show j < 2 ^ p by omega, Aig.evalLit_zero]
    · have hst : step = w := ite_eq_right hp
      have h2p : w ≤ 2 ^ p := hge24 hp
      rw [hst]
      simp [show ¬ w ≤ j by omega, show j < 2 ^ p by omega, Aig.evalLit_zero]
  · by_cases h1 : kind == 1
    · simp only [h0, h1, Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_ushiftRight,
        Nat.add_comm (2 ^ p) j]
      by_cases hp : p < 24
      · have hst : step = 2 ^ p := ite_eq_left hp
        rw [hst]
        by_cases hlt : j + 2 ^ p < w
        · simp only [hlt, ↓reduceIte]; exact hcur (j + 2 ^ p) hlt
        · simp only [hlt, ↓reduceIte, Aig.evalLit_zero]
          exact (BitVec.getLsbD_of_ge v (j + 2 ^ p) (by omega)).symm
      · have hst : step = w := ite_eq_right hp
        have h2p : w ≤ 2 ^ p := hge24 hp
        rw [hst]
        simp only [show ¬ j + w < w by omega, ↓reduceIte, Aig.evalLit_zero]
        exact (BitVec.getLsbD_of_ge v (j + 2 ^ p) (by omega)).symm
    · simp only [h0, h1, Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_sshiftRight,
        decide_eq_false (show ¬ w ≤ j by omega), Bool.not_false, Bool.true_and,
        BitVec.msb_eq_getLsbD_last, Nat.add_comm (2 ^ p) j]
      by_cases hp : p < 24
      · have hst : step = 2 ^ p := ite_eq_left hp
        rw [hst]
        by_cases hlt : j + 2 ^ p < w
        · simp only [hlt, ↓reduceIte]; exact hcur (j + 2 ^ p) hlt
        · simp only [hlt, ↓reduceIte]; exact hcur (w - 1) (by omega)
      · have hst : step = w := ite_eq_right hp
        have h2p : w ≤ 2 ^ p := hge24 hp
        rw [hst]
        simp only [show ¬ j + w < w by omega, show ¬ j + 2 ^ p < w by omega, ↓reduceIte]
        exact hcur (w - 1) (by omega)

private theorem nat_mod_two_pow_succ_wa (n p : Nat) :
    n % 2 ^ (p + 1) = n % 2 ^ p + if n.testBit p then 2 ^ p else 0 := by
  have hpow : 2 ^ (p + 1) = 2 ^ p * 2 := Nat.pow_succ 2 p
  have hdiv := Nat.div_add_mod n (2 ^ p)
  have hq := Nat.div_add_mod (n / 2 ^ p) 2
  have hrm : n % 2 ^ p < 2 ^ p := Nat.mod_lt n (Nat.pow_pos (by decide))
  have hdm : (n / 2 ^ p) % 2 < 2 := Nat.mod_lt _ (by decide)
  have hmod : n % (2 ^ p * 2) = n % 2 ^ p + 2 ^ p * ((n / 2 ^ p) % 2) := by
    have heq : n = (2 ^ p * 2) * (n / 2 ^ p / 2) + (n % 2 ^ p + 2 ^ p * ((n / 2 ^ p) % 2)) := by
      have h1 : 2 ^ p * (n / 2 ^ p) = 2 ^ p * (2 * (n / 2 ^ p / 2) + (n / 2 ^ p) % 2) := by
        rw [hq]
      rw [Nat.mul_add, ← Nat.mul_assoc] at h1; omega
    have hlt : n % 2 ^ p + 2 ^ p * ((n / 2 ^ p) % 2) < 2 ^ p * 2 := by
      have : (n / 2 ^ p) % 2 ≤ 1 := by omega
      have hle : 2 ^ p * ((n / 2 ^ p) % 2) ≤ 2 ^ p * 1 := Nat.mul_le_mul_left _ this
      omega
    conv => lhs; rw [heq]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  rw [hpow, hmod, Nat.testBit_eq_decide_div_mod_eq]
  by_cases hb : (n / 2 ^ p) % 2 = 1
  · simp [hb]
  · have hb0 : (n / 2 ^ p) % 2 = 0 := by omega
    simp [hb0]

/-- Barrel-shifter witness soundness for `shl` (`kind=0`), `lshr` (`kind=1`), `ashr` (`kind=2`). -/
theorem shiftChain_sound {g : Aig} (hwf : g.Wf) {kind w nw : Nat} (hw24 : w < 2 ^ 24)
    {sLit : Nat → UInt32} {stageLit : Nat → Nat → UInt32}
    (hstage : ∀ p < nw, ∀ j < w, ∃ w1 w2,
      CheckIteLit g (stageLit (p + 1) j) (sLit p)
        (shiftBitLit kind w (if p < 24 then 2 ^ p else w) (stageLit p) j)
        (stageLit p j) w1 w2)
    (ρ : Nat → Bool) (va : BitVec w) (vs : BitVec nw)
    (ha : ∀ j < w, g.evalLit ρ (stageLit 0 j) = va.getLsbD j)
    (hs : ∀ p < nw, g.evalLit ρ (sLit p) = vs.getLsbD p) :
    ∀ j < w, g.evalLit ρ (stageLit nw j) =
      (if kind == 0 then va <<< vs
       else if kind == 1 then va >>> vs
       else BitVec.sshiftRight' va vs).getLsbD j := by
  have hinv : ∀ p ≤ nw, ∀ j < w,
      g.evalLit ρ (stageLit p j) = (evalShiftByKind kind va (vs.toNat % 2 ^ p)).getLsbD j := by
    intro p
    induction p with
    | zero =>
      intro _ j hj
      rw [ha j hj, Nat.pow_zero, Nat.mod_one, evalShiftByKind_zero]
    | succ p ih =>
      intro hp j hj
      obtain ⟨w1, w2, hite⟩ := hstage p (by omega) j hj
      have hev := (checkIteLit_sound hwf hite).2 ρ
      have hsh := shiftBitLit_eval (kind := kind) (p := p) ρ
        (evalShiftByKind kind va (vs.toNat % 2 ^ p)) (ih (by omega)) hw24 j hj
      have hsp : g.evalLit ρ (sLit p) = vs.toNat.testBit p := by
        rw [hs p (by omega), BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat]
      rw [hev, hsp, hsh, ih (by omega) j hj, nat_mod_two_pow_succ_wa vs.toNat p]
      cases vs.toNat.testBit p
      · simp
      · simp [evalShiftByKind_add]
  intro j hj
  have hfin := hinv nw (Nat.le_refl nw) j hj
  rw [Nat.mod_eq_of_lt vs.isLt] at hfin
  rw [hfin]
  unfold evalShiftByKind
  by_cases h0 : kind == 0
  · simp [h0]
  · by_cases h1 : kind == 1
    · simp [h0, h1]
    · simp [h0, h1]

/-- Shift-and-add multiplier witness soundness (`mul w a b`). -/
theorem mulChain_sound {g : Aig} (hwf : g.Wf) {w : Nat} (hw : 0 < w)
    {aLit bLit : Nat → UInt32}
    {accLit termLit : Nat → Nat → UInt32}
    (hacc0 : ∀ j < w, ∃ w1 w2, CheckIteLit g (accLit 0 j) (bLit 0) (aLit j) 0 w1 w2)
    (hterm : ∀ k, 1 ≤ k → k < w → ∀ j < w, ∃ w1 w2,
      CheckIteLit g (termLit k j) (bLit k) (if k ≤ j then aLit (j - k) else 0) 0 w1 w2)
    (hadd : ∀ k, 1 ≤ k → k < w →
      ∃ carryLit : Nat → UInt32, carryLit 0 = 0 ∧
        ∀ j < w, ∃ w1 w2 axb w3 w4 ab cAxb,
          CheckFaLit g (accLit k j) (carryLit (j + 1)) (accLit (k - 1) j) (termLit k j)
            (carryLit j) w1 w2 axb w3 w4 ab cAxb)
    (ρ : Nat → Bool) (va vb : BitVec w)
    (ha : ∀ j < w, g.evalLit ρ (aLit j) = va.getLsbD j)
    (hb : ∀ j < w, g.evalLit ρ (bLit j) = vb.getLsbD j) :
    ∀ j < w, g.evalLit ρ (accLit (w - 1) j) = (va * vb).getLsbD j := by
  have hinv : ∀ k < w, ∀ j < w, g.evalLit ρ (accLit k j) = (va.mulRec vb k).getLsbD j := by
    intro k
    induction k with
    | zero =>
      intro _ j hj
      obtain ⟨w1, w2, hite⟩ := hacc0 j hj
      have hev := (checkIteLit_sound hwf hite).2 ρ
      rw [hev, hb 0 hw, ha j hj, Aig.evalLit_zero, BitVec.mulRec_zero_eq]
      cases vb.getLsbD 0 <;> simp
    | succ k ih =>
      intro hk j hj
      obtain ⟨carryLit, hc0, hfa⟩ := hadd (k + 1) (by omega) hk
      have htEv : ∀ i < w, g.evalLit ρ (termLit (k + 1) i) =
          (if vb.getLsbD (k + 1) then va <<< (k + 1) else 0#w).getLsbD i := by
        intro i hi
        obtain ⟨w1, w2, hite⟩ := hterm (k + 1) (by omega) hk i hi
        have hev := (checkIteLit_sound hwf hite).2 ρ
        rw [hev, hb (k + 1) hk, Aig.evalLit_zero]
        cases vb.getLsbD (k + 1)
        · simp
        · simp only [↓reduceIte, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
          by_cases hle : k + 1 ≤ i
          · simp [hle, show ¬ i < k + 1 by omega, ha (i - (k + 1)) (by omega)]
          · simp [hle, show i < k + 1 by omega, Aig.evalLit_zero]
      have hsum := (addChain_sound hwf (cin0 := false) hc0 hfa ρ (va.mulRec vb k)
        (if vb.getLsbD (k + 1) then va <<< (k + 1) else 0#w) (ih (by omega)) htEv).2 j hj
      rw [hsum, show va.mulRec vb (k + 1) =
        va.mulRec vb k + (if vb.getLsbD (k + 1) then va <<< (k + 1) else 0#w) by
        rw [BitVec.mulRec_succ_eq]; rfl]
      simp
  intro j hj
  cases w with
  | zero => omega
  | succ m =>
    have hmulEq : va * vb = va.mulRec vb m := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_mul, BitVec.mulRec_succ_eq]; simp
    rw [hmulEq]; exact hinv m (Nat.lt_succ_self m) j hj

/-! ## 4. Top-Level `WordAigOk` Postcondition & `wordAigRaw_sound` (`<= std3`) -/

/-- Auxiliary raw gate predicate checked by `check_word_aig` for statement `s`. -/
@[expose] def StmtWitOk (g : Aig) (wordBs witBs : List UInt8)
    (nInS nRegS nOutS nStmts nConst nSlots nSlotLits nAuxLits : Nat) (s : Nat) : Prop :=
  let slot := nInS + nRegS + s
  let metaOff (u : Nat) := 16 + 12 * u
  let sOff (u : Nat) := (rdU32At witBs (metaOff u)).toNat
  let sW   (u : Nat) := (rdU32At witBs (metaOff u + 4)).toNat
  let sAux (u : Nat) := (rdU32At witBs (metaOff u + 8)).toNat
  let slotLitsBase := 16 + 12 * nSlots
  let auxLitsBase := slotLitsBase + 4 * nSlotLits
  let slLit (u j : Nat) := rdU32At witBs (slotLitsBase + 4 * (sOff u + j))
  let auxLit (idx : Nat) := rdU32At witBs (auxLitsBase + 4 * idx)
  let stOff := wrdStmtOff nInS nRegS nOutS + 20 * s
  let constBase := wrdConstOff nInS nRegS nOutS nStmts
  let tag := (rdU32At wordBs stOff).toNat
  let p0  := (rdU32At wordBs (stOff + 4)).toNat
  let p1  := (rdU32At wordBs (stOff + 8)).toNat
  let p2  := (rdU32At wordBs (stOff + 12)).toNat
  let p3  := (rdU32At wordBs (stOff + 16)).toNat
  let outW := sW slot
  let ax0 := sAux slot
  sOff slot + outW ≤ nSlotLits ∧ outW ≤ waMaxWidth ∧
  match tag with
  | 0 =>  -- const(w=p0, bitOff=p1)
    outW = p0 ∧ p1 + p0 ≤ nConst ∧
    ∀ j < p0,
      let b := rdU32At wordBs (constBase + 4 * (p1 + j))
      (b = 0 ∨ b = 1) ∧ slLit slot j = b
  | 1 =>  -- not(w=p0, a=p1)
    outW = p0 ∧ p1 < slot ∧ sW p1 = p0 ∧
    ∀ j < p0, slLit slot j = slLit p1 j ^^^ 1
  | 2 =>  -- and(w=p0, a=p1, b=p2)
    outW = p0 ∧ p1 < slot ∧ p2 < slot ∧ sW p1 = p0 ∧ sW p2 = p0 ∧
    ∀ j < p0, CheckAndLit g (slLit slot j) (slLit p1 j) (slLit p2 j)
  | 3 =>  -- or(w=p0, a=p1, b=p2)
    outW = p0 ∧ p1 < slot ∧ p2 < slot ∧ sW p1 = p0 ∧ sW p2 = p0 ∧
    ∀ j < p0, CheckOrLit g (slLit slot j) (slLit p1 j) (slLit p2 j)
  | 4 =>  -- xor(w=p0, a=p1, b=p2)
    outW = p0 ∧ p1 < slot ∧ p2 < slot ∧ sW p1 = p0 ∧ sW p2 = p0 ∧ ax0 + 2 * p0 ≤ nAuxLits ∧
    ∀ j < p0, CheckXorLit g (slLit slot j) (slLit p1 j) (slLit p2 j)
      (auxLit (ax0 + 2 * j)) (auxLit (ax0 + 2 * j + 1))
  | 5 =>  -- add(w=p0, a=p1, b=p2)
    outW = p0 ∧ p1 < slot ∧ p2 < slot ∧ sW p1 = p0 ∧ sW p2 = p0 ∧ ax0 + 8 * p0 ≤ nAuxLits ∧
    ∀ j < p0,
      let cin := if j = 0 then 0 else auxLit (ax0 + 8 * (j - 1) + 7)
      CheckFaLit g (slLit slot j) (auxLit (ax0 + 8 * j + 7)) (slLit p1 j) (slLit p2 j) cin
        (auxLit (ax0 + 8 * j)) (auxLit (ax0 + 8 * j + 1)) (auxLit (ax0 + 8 * j + 2))
        (auxLit (ax0 + 8 * j + 3)) (auxLit (ax0 + 8 * j + 4)) (auxLit (ax0 + 8 * j + 5))
        (auxLit (ax0 + 8 * j + 6))
  | 6 =>  -- sub(w=p0, a=p1, b=p2)
    outW = p0 ∧ p1 < slot ∧ p2 < slot ∧ sW p1 = p0 ∧ sW p2 = p0 ∧ ax0 + 8 * p0 ≤ nAuxLits ∧
    ∀ j < p0,
      let cin := if j = 0 then 1 else auxLit (ax0 + 8 * (j - 1) + 7)
      CheckFaLit g (slLit slot j) (auxLit (ax0 + 8 * j + 7)) (slLit p1 j) (slLit p2 j ^^^ 1) cin
        (auxLit (ax0 + 8 * j)) (auxLit (ax0 + 8 * j + 1)) (auxLit (ax0 + 8 * j + 2))
        (auxLit (ax0 + 8 * j + 3)) (auxLit (ax0 + 8 * j + 4)) (auxLit (ax0 + 8 * j + 5))
        (auxLit (ax0 + 8 * j + 6))
  | 7 =>  -- mul(w=p0, a=p1, b=p2)
    outW = p0 ∧ p1 < slot ∧ p2 < slot ∧ sW p1 = p0 ∧ sW p2 = p0 ∧
    (p0 = 0 ∨
      (ax0 + 3 * p0 + 12 * p0 * (p0 - 1) ≤ nAuxLits ∧
       let accAt (k j : Nat) :=
         if k = 0 then auxLit (ax0 + j)
         else auxLit (ax0 + 3 * p0 + 12 * p0 * (k - 1) + 3 * p0 + j)
       let termAt (k j : Nat) := auxLit (ax0 + 3 * p0 + 12 * p0 * (k - 1) + j)
       (∀ j < p0, CheckIteLit g (accAt 0 j) (slLit p2 0) (slLit p1 j) 0
         (auxLit (ax0 + p0 + 2 * j)) (auxLit (ax0 + p0 + 2 * j + 1))) ∧
       (∀ k, 1 ≤ k → k < p0 →
         let base := ax0 + 3 * p0 + 12 * p0 * (k - 1)
         (∀ j < p0, CheckIteLit g (termAt k j) (slLit p2 k)
           (if k ≤ j then slLit p1 (j - k) else 0) 0
           (auxLit (base + p0 + 2 * j)) (auxLit (base + p0 + 2 * j + 1))) ∧
         (∀ j < p0,
           let faBase := base + 4 * p0 + 8 * j
           let cin := if j = 0 then 0 else auxLit (base + 4 * p0 + 8 * (j - 1) + 7)
           CheckFaLit g (accAt k j) (auxLit (faBase + 7)) (accAt (k - 1) j) (termAt k j) cin
             (auxLit faBase) (auxLit (faBase + 1)) (auxLit (faBase + 2))
             (auxLit (faBase + 3)) (auxLit (faBase + 4)) (auxLit (faBase + 5))
             (auxLit (faBase + 6)))) ∧
       (∀ j < p0, slLit slot j = accAt (p0 - 1) j)))
  | 8 | 9 | 10 =>  -- shl(8) / lshr(9) / ashr(10): (w=p0, nw=p1, a=p2, s=p3)
    let kind := tag - 8
    outW = p0 ∧ p0 < 2 ^ 24 ∧ p1 < 2 ^ 24 ∧ p2 < slot ∧ p3 < slot ∧
    sW p2 = p0 ∧ sW p3 = p1 ∧ ax0 + 3 * p0 * p1 ≤ nAuxLits ∧
    let stageAt (p j : Nat) :=
      if p = 0 then slLit p2 j else auxLit (ax0 + 3 * p0 * (p - 1) + j)
    (∀ p < p1, ∀ j < p0,
      let step := if p < 24 then 2 ^ p else p0
      let base := ax0 + 3 * p0 * p
      CheckIteLit g (stageAt (p + 1) j) (slLit p3 p)
        (shiftBitLit kind p0 step (stageAt p) j) (stageAt p j)
        (auxLit (base + p0 + 2 * j)) (auxLit (base + p0 + 2 * j + 1))) ∧
    (∀ j < p0, slLit slot j = stageAt p1 j)
  | 11 =>  -- eq(w=p0, a=p1, b=p2)
    outW = 1 ∧ p1 < slot ∧ p2 < slot ∧ sW p1 = p0 ∧ sW p2 = p0 ∧ ax0 + 4 * p0 ≤ nAuxLits ∧
    let accAt (k : Nat) := if k = 0 then 1 else auxLit (ax0 + 4 * (k - 1) + 3)
    (∀ j < p0,
      let base := ax0 + 4 * j
      CheckXorLit g (auxLit (base + 2)) (slLit p1 j) (slLit p2 j)
        (auxLit base) (auxLit (base + 1)) ∧
      CheckAndLit g (accAt (j + 1)) (accAt j) (auxLit (base + 2) ^^^ 1)) ∧
    slLit slot 0 = accAt p0
  | 12 | 13 =>  -- ult(12) / slt(13): (w=p0, a=p1, b=p2)
    let isSlt := tag == 13
    outW = 1 ∧ p1 < slot ∧ p2 < slot ∧ sW p1 = p0 ∧ sW p2 = p0 ∧ ax0 + 9 * p0 ≤ nAuxLits ∧
    (if p0 = 0 then slLit slot 0 = 0
     else
       let flip (j : Nat) (l : UInt32) := if isSlt && j == p0 - 1 then l ^^^ 1 else l
       let cinAt (k : Nat) := if k = 0 then 1 else auxLit (ax0 + 9 * (k - 1) + 8)
       (∀ j < p0,
         let base := ax0 + 9 * j
         CheckFaLit g (auxLit (base + 7)) (auxLit (base + 8))
           (flip j (slLit p1 j)) (flip j (slLit p2 j) ^^^ 1) (cinAt j)
           (auxLit base) (auxLit (base + 1)) (auxLit (base + 2))
           (auxLit (base + 3)) (auxLit (base + 4)) (auxLit (base + 5))
           (auxLit (base + 6))) ∧
       slLit slot 0 = cinAt p0 ^^^ 1)
  | 14 =>  -- extract(aw=p0, lo=p1, len=p2, a=p3)
    outW = p2 ∧ p3 < slot ∧ sW p3 = p0 ∧
    ∀ j < p2, slLit slot j = if p1 + j < p0 then slLit p3 (p1 + j) else 0
  | 15 =>  -- concat(w1=p0, w2=p1, hi=p2, lo=p3)
    outW = p0 + p1 ∧ p2 < slot ∧ p3 < slot ∧ sW p2 = p0 ∧ sW p3 = p1 ∧
    ∀ j < p0 + p1, slLit slot j = if j < p1 then slLit p3 j else slLit p2 (j - p1)
  | 16 =>  -- zext(aw=p0, w'=p1, a=p2)
    outW = p1 ∧ p2 < slot ∧ sW p2 = p0 ∧
    ∀ j < p1, slLit slot j = if j < p0 then slLit p2 j else 0
  | 17 =>  -- sext(aw=p0, w'=p1, a=p2)
    outW = p1 ∧ p2 < slot ∧ sW p2 = p0 ∧
    ∀ j < p1, slLit slot j = if j < p0 then slLit p2 j else if 0 < p0 then slLit p2 (p0 - 1) else 0
  | 18 =>  -- rep(ew=p0, n=p1, a=p2)
    outW = p0 * p1 ∧ p2 < slot ∧ sW p2 = p0 ∧
    ∀ r < p1, ∀ k < p0, slLit slot (r * p0 + k) = slLit p2 k
  | 19 =>  -- ite(w=p0, c=p1, t=p2, f=p3)
    outW = p0 ∧ p1 < slot ∧ p2 < slot ∧ p3 < slot ∧
    sW p1 = 1 ∧ sW p2 = p0 ∧ sW p3 = p0 ∧ ax0 + 2 * p0 ≤ nAuxLits ∧
    ∀ j < p0, CheckIteLit g (slLit slot j) (slLit p1 0) (slLit p2 j) (slLit p3 j)
      (auxLit (ax0 + 2 * j)) (auxLit (ax0 + 2 * j + 1))
  | _ => False

/-- Complete semantic postcondition certified when `check_word_aig` returns `1#64`:
for ANY `g : AigerSeq` matching `aigBs` (`WagAigView`) and ANY `m : WordModule In Reg Out`
matching `wordBs` (`WordModView`), `g` is topologically well-formed (`g.Wf`), has exact dimensions
`(In.sum, Reg.sum, Out.sum)`, and its `nextState` and `outFn` agree bit-for-bit with
`m.toSeqCircuit []` for EVERY input vector `inp` and register state `st`! -/
@[expose] def WordAigOk (aigBs wordBs _witBs : List UInt8) : Prop :=
  ∀ {In Reg Out : List Nat} (g : AigerSeq) (m : WordModule In Reg Out),
    WagAigView aigBs g → WordModView wordBs m →
    g.Wf ∧
    ∃ (hI : g.I = In.sum) (hL : g.L = Reg.sum) (hO : g.O = Out.sum),
      ∀ (inp : Bits In.sum) (st : Bits Reg.sum),
        Bits.cast hL ((g.toSeqCircuit []).nextState (Bits.cast hI.symm inp)
            (Bits.cast hL.symm st)) =
          (m.toSeqCircuit []).nextState inp st ∧
        Bits.cast hO ((g.toSeqCircuit []).outFn (Bits.cast hI.symm inp) (Bits.cast hL.symm st)) =
          (m.toSeqCircuit []).outFn inp st

/-! ### Helper Lemmas Linking `packBits`/`pushHVec`/`readHVecBv` to Flat Bit Offsets -/

private theorem list_take_sum_add_lt {ws : List Nat} {k j : Nat}
    (hk : k < ws.length) (hj : j < ws[k]'hk) : (ws.take k).sum + j < ws.sum := by
  have hsp := List.take_append_drop k ws
  have hdrop : ws.drop k = ws[k]'hk :: ws.drop (k + 1) := List.drop_eq_getElem_cons hk
  have hsum : ws.sum = (ws.take k).sum + ws[k]'hk + (ws.drop (k + 1)).sum := by
    calc ws.sum = (ws.take k ++ ws.drop k).sum := by rw [hsp]
      _ = (ws.take k).sum + (ws.drop k).sum := List.sum_append
      _ = (ws.take k).sum + (ws[k]'hk + (ws.drop (k + 1)).sum) := by rw [hdrop, List.sum_cons]
      _ = (ws.take k).sum + ws[k]'hk + (ws.drop (k + 1)).sum := by omega
  omega

private theorem slotEval_pushHVec {g : Aig} {ρ : Nat → Bool}
    (slLit : Nat → Nat → UInt32) (sW : Nat → Nat) :
    ∀ {ws : List Nat} (xs : BitVecs ws) (baseSlot _baseBit : Nat)
      (acc : Array (Σ w : Nat, BitVec w)),
      acc.size = baseSlot →
      (∀ u (hu : u < acc.size),
        ∃ (w : Nat) (v : BitVec w), acc[u]'hu = ⟨w, v⟩ ∧ sW u = w ∧
          ∀ j < w, g.evalLit ρ (slLit u j) = v.getLsbD j) →
      (∀ k (hk : k < ws.length), sW (baseSlot + k) = ws[k]'hk) →
      (∀ k (hk : k < ws.length), ∀ j (hj : j < ws[k]'hk),
        g.evalLit ρ (slLit (baseSlot + k) j) =
          packBits xs ⟨(ws.take k).sum + j, list_take_sum_add_lt hk hj⟩) →
      (pushHVec xs acc).size = baseSlot + ws.length ∧
      ∀ u (hu : u < (pushHVec xs acc).size),
        ∃ (w : Nat) (v : BitVec w), (pushHVec xs acc)[u]'hu = ⟨w, v⟩ ∧ sW u = w ∧
          ∀ j < w, g.evalLit ρ (slLit u j) = v.getLsbD j := by
  intro ws
  induction ws with
  | nil =>
    intro xs baseSlot baseBit acc hsz hacc _ _
    cases xs; exact ⟨by simpa [pushHVec] using hsz, hacc⟩
  | cons w0 rest ih =>
    intro ⟨x0, xsRest⟩ baseSlot baseBit acc hsz hacc hW hEv
    have hw0 : sW baseSlot = w0 := by simpa using hW 0 (Nat.zero_lt_succ _)
    have hx0Ev : ∀ j < w0, g.evalLit ρ (slLit baseSlot j) = x0.getLsbD j := by
      intro j hj
      have h0 := hEv 0 (Nat.zero_lt_succ _) j hj
      simp only [List.take_zero, List.sum_nil, Nat.zero_add, packBits, hj, ↓reduceDIte] at h0
      exact h0
    have hacc' : ∀ u (hu : u < (acc.push ⟨w0, x0⟩).size),
        ∃ (w : Nat) (v : BitVec w), (acc.push ⟨w0, x0⟩)[u]'hu = ⟨w, v⟩ ∧ sW u = w ∧
          ∀ j < w, g.evalLit ρ (slLit u j) = v.getLsbD j := by
      intro u hu
      by_cases hlt : u < acc.size
      · rw [Array.getElem_push_lt hlt]; exact hacc u hlt
      · have heq : u = acc.size := by simp at hu; omega
        subst heq; rw [Array.getElem_push_eq]
        exact ⟨w0, x0, rfl, by simpa [hsz] using hw0, by simpa [hsz] using hx0Ev⟩
    have hW' : ∀ k (hk : k < rest.length), sW (baseSlot + 1 + k) = rest[k]'hk := fun k hk => by
      have := hW (k + 1) (Nat.succ_lt_succ hk)
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using this
    have hEv' : ∀ k (hk : k < rest.length), ∀ j (hj : j < rest[k]'hk),
        g.evalLit ρ (slLit (baseSlot + 1 + k) j) =
          packBits xsRest ⟨(rest.take k).sum + j, list_take_sum_add_lt hk hj⟩ := by
      intro k hk j hj
      have h1 := hEv (k + 1) (Nat.succ_lt_succ hk) j hj
      have hnot : ¬ (w0 + ((rest.take k).sum + j)) < w0 := by omega
      have hsub : w0 + ((rest.take k).sum + j) - w0 = (rest.take k).sum + j := by omega
      simp only [List.take_succ_cons, List.sum_cons, Nat.add_assoc] at h1
      simp only [packBits, hnot, ↓reduceDIte, hsub] at h1
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using h1
    obtain ⟨hszEnd, hallEnd⟩ :=
      ih xsRest (baseSlot + 1) (baseBit + w0) (acc.push ⟨w0, x0⟩) (by simp [hsz]) hacc' hW' hEv'
    exact ⟨by simp [pushHVec, hszEnd]; omega, hallEnd⟩

private theorem packBits_readHVecBv_eq {g : Aig} {ρ : Nat → Bool}
    {env : Array (Σ w : Nat, BitVec w)} {slLit : Nat → Nat → UInt32} {sW : Nat → Nat}
    (henv : ∀ u (hu : u < env.size),
      ∃ (w : Nat) (v : BitVec w), env[u]'hu = ⟨w, v⟩ ∧ sW u = w ∧
        ∀ j < w, g.evalLit ρ (slLit u j) = v.getLsbD j)
    (slots : Array Nat) :
    ∀ (ws : List Nat) (k : Nat) (target : Nat → UInt32) (hlen : k + ws.length ≤ slots.size),
      (∀ r (hr : r < ws.length),
        let sl := slots[k + r]'(by omega)
        sl < env.size ∧ sW sl = ws[r]'hr ∧
        ∀ j < ws[r]'hr, target ((ws.take r).sum + j) = slLit sl j) →
      ∀ (i : Fin ws.sum), g.evalLit ρ (target i.val) = packBits (readHVecBv env slots ws k) i := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ i; exact absurd i.isLt (by simp)
  | cons w0 rest ih =>
    intro k target hlen hmatch i
    have h0 := hmatch 0 (Nat.zero_lt_succ _)
    simp only [Nat.add_zero, List.getElem_cons_zero, List.take_zero, List.sum_nil,
      Nat.zero_add] at h0
    rcases h0 with ⟨hsl0Lt, hsW0, htar0⟩
    have hkLt : k < slots.size := by simp at hlen; omega
    by_cases hilt : i.val < w0
    · simp only [readHVecBv, packBits, hilt, ↓reduceDIte]
      rw [htar0 i.val hilt]
      obtain ⟨w', v', hget, hsW', hev'⟩ := henv (slots[k]'hkLt) hsl0Lt
      have hweq : w' = w0 := by rw [← hsW', hsW0]
      subst hweq
      have hlk : lookupBv env w' (slots.getD k 0) = v' := by
        unfold lookupBv
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hkLt,
            Option.getD_some, Array.getElem?_eq_getElem hsl0Lt, hget]
        simp
      rw [hlk]; exact hev' i.val hilt
    · simp only [readHVecBv, packBits, hilt, ↓reduceDIte]
      have hge : w0 ≤ i.val := Nat.le_of_not_lt hilt
      have hisLt : i.val < w0 + rest.sum := i.isLt
      have hrec := ih (k + 1) (fun d => target (w0 + d)) (by simp at hlen; omega) (fun r hr => by
        have hr' := hmatch (r + 1) (Nat.succ_lt_succ hr)
        simp only [List.getElem_cons_succ, List.take_succ_cons, List.sum_cons,
          Nat.add_assoc] at hr'
        simpa [Nat.add_assoc, Nat.add_comm 1 r] using hr')
        ⟨i.val - w0, by omega⟩
      have hadd : w0 + (i.val - w0) = i.val := by omega
      simpa [hadd] using hrec

private theorem lookupBv_of_env {env : Array (Σ w : Nat, BitVec w)} {u w : Nat}
    (hu : u < env.size) {v : BitVec w} (hget : env[u]'hu = ⟨w, v⟩) :
    lookupBv env w u = v := by
  unfold lookupBv
  rw [Array.getElem?_eq_getElem hu, hget]; simp

private theorem slt_eq_ult_flipMsb_wa {w : Nat} (hw : 0 < w) (a b : BitVec w) :
    (a ^^^ (1#w <<< (w - 1))).ult (b ^^^ (1#w <<< (w - 1))) = a.slt b := by
  have hflipBit (x : BitVec w) (i : Nat) (hi : i < w) :
      (x ^^^ (1#w <<< (w - 1))).getLsbD i = if i == w - 1 then !x.getLsbD i else x.getLsbD i := by
    quartz_bv_grind
  have h2pow : (2 : Int) ^ w = 2 * (2 : Int) ^ (w - 1) := by
    have hw1 : w = (w - 1) + 1 := by omega
    conv => lhs; rw [hw1, Int.pow_succ]
    omega
  have hsplit (x : BitVec w) :
      x.toNat = (if x.msb then 2 ^ (w - 1) else 0) + (x.setWidth (w - 1)).toNat := by
    have h2p : 2 ^ w = 2 * 2 ^ (w - 1) := by
      have hw1 : w = (w - 1) + 1 := by omega
      conv => lhs; rw [hw1, Nat.pow_succ]
      omega
    have hx := x.isLt; have hdm := Nat.div_add_mod x.toNat (2 ^ (w - 1))
    rw [BitVec.msb_eq_getLsbD_last, BitVec.toNat_setWidth]
    change x.toNat =
      (if x.toNat.testBit (w - 1) then 2 ^ (w - 1) else 0) + x.toNat % 2 ^ (w - 1)
    rw [Nat.testBit_eq_decide_div_mod_eq]
    by_cases hge : 2 ^ (w - 1) ≤ x.toNat
    · have hq : x.toNat / 2 ^ (w - 1) = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      rw [hq] at hdm ⊢; simp; omega
    · have hq : x.toNat / 2 ^ (w - 1) = 0 := Nat.div_eq_of_lt (by omega)
      rw [hq] at hdm ⊢; simp; omega
  have hrel (x : BitVec w) :
      ((x ^^^ (1#w <<< (w - 1))).toNat : Int) = x.toInt + (2 : Int) ^ (w - 1) := by
    let y := x ^^^ (1#w <<< (w - 1))
    have hlo : y.setWidth (w - 1) = x.setWidth (w - 1) := by quartz_bv_grind
    have hmsb : y.msb = !x.msb := by
      rw [BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last]
      simpa [y] using hflipBit x (w - 1) (by omega)
    rw [BitVec.toInt_eq_msb_cond, hsplit y, hlo, hmsb, hsplit x]
    cases x.msb <;> simp <;> push_cast <;> omega
  unfold BitVec.ult BitVec.slt
  have := hrel a; have := hrel b
  exact decide_eq_decide.mpr (by omega)

private theorem evalWordOp_of_stmtWitOk {g : Aig} (hwf : g.Wf) {ρ : Nat → Bool}
    {wordBs witBs : List UInt8}
    {nInS nRegS nOutS nStmts nConst nSlots nSlotLits nAuxLits sBase : Nat}
    {env : Array (Σ w : Nat, BitVec w)} {op : WordOp}
    (hSlotEq : env.size = nInS + nRegS + sBase)
    (hOpM : WordOpMatches wordBs (wrdConstOff nInS nRegS nOutS nStmts) nConst
      (wrdStmtOff nInS nRegS nOutS + 20 * sBase) op)
    (hWit : StmtWitOk g wordBs witBs
      nInS nRegS nOutS nStmts nConst nSlots nSlotLits nAuxLits sBase)
    (hinv : ∀ u (hu : u < env.size),
      ∃ (w : Nat) (v : BitVec w), env[u]'hu = ⟨w, v⟩ ∧
        (rdU32At witBs (16 + 12 * u + 4)).toNat = w ∧
        ∀ j < w, g.evalLit ρ (rdU32At witBs
          (16 + 12 * nSlots + 4 * ((rdU32At witBs (16 + 12 * u)).toNat + j))) = v.getLsbD j) :
    (rdU32At witBs (16 + 12 * (nInS + nRegS + sBase) + 4)).toNat = op.outWidth ∧
    ∀ j < op.outWidth,
      g.evalLit ρ (rdU32At witBs (16 + 12 * nSlots +
        4 * ((rdU32At witBs (16 + 12 * (nInS + nRegS + sBase))).toNat + j))) =
        (evalWordOp env op).getLsbD j := by
  let slot := nInS + nRegS + sBase
  have lookupSlot : ∀ (u w : Nat), u < slot →
      (rdU32At witBs (16 + 12 * u + 4)).toNat = w →
      ∀ j < w, g.evalLit ρ (rdU32At witBs
        (16 + 12 * nSlots + 4 * ((rdU32At witBs (16 + 12 * u)).toNat + j))) =
        (lookupBv env w u).getLsbD j := by
    intro u w hu hsw j hj
    obtain ⟨w', v', hget, hsw', hev'⟩ := hinv u (hSlotEq ▸ hu)
    have hweq : w' = w := by rw [← hsw', hsw]
    subst hweq
    rw [lookupBv_of_env (hSlotEq ▸ hu) hget]; exact hev' j hj
  dsimp only [slot] at lookupSlot
  cases op with
  | const w val =>
    rcases hOpM with ⟨htag, hp0, _, hbits⟩
    dsimp +zetaHave only [StmtWitOk] at hWit; rw [htag] at hWit
    rcases hWit with ⟨_, _, houtW, _, hch⟩
    simp only [hp0] at houtW hch
    refine ⟨houtW, fun j hj => ?_⟩
    change j < w at hj
    rw [(hch j hj).2, hbits j hj]
    change g.evalLit ρ (if val.getLsbD j then 1 else 0) = val.getLsbD j
    cases val.getLsbD j <;> simp [Aig.evalLit_zero, Aig.evalLit_one]
  | not w a =>
    rcases hOpM with ⟨htag, hp0, hp1⟩
    dsimp +zetaHave only [StmtWitOk] at hWit; rw [htag] at hWit
    rcases hWit with ⟨_, _, houtW, haLt, haW, hch⟩
    simp only [hp0, hp1] at houtW haLt haW hch
    refine ⟨houtW, fun j hj => ?_⟩
    change j < w at hj
    rw [hch j hj, Aig.evalLit_xor_one, lookupSlot a w haLt haW j hj]
    change (!(lookupBv env w a).getLsbD j) = (~~~lookupBv env w a).getLsbD j
    rw [BitVec.getLsbD_not, decide_eq_true hj, Bool.true_and]
  | and w a b =>
    rcases hOpM with ⟨htag, hp0, hp1, hp2⟩
    dsimp +zetaHave only [StmtWitOk] at hWit; rw [htag] at hWit
    rcases hWit with ⟨_, _, houtW, haLt, hbLt, haW, hbW, hch⟩
    simp only [hp0, hp1, hp2] at houtW haLt hbLt haW hbW hch
    refine ⟨houtW, fun j hj => ?_⟩
    change j < w at hj
    rw [(checkAndLit_sound hwf (hch j hj)).2 ρ,
        lookupSlot a w haLt haW j hj, lookupSlot b w hbLt hbW j hj]
    change _ = (lookupBv env w a &&& lookupBv env w b).getLsbD j
    rw [BitVec.getLsbD_and]
  | or w a b =>
    rcases hOpM with ⟨htag, hp0, hp1, hp2⟩
    dsimp +zetaHave only [StmtWitOk] at hWit; rw [htag] at hWit
    rcases hWit with ⟨_, _, houtW, haLt, hbLt, haW, hbW, hch⟩
    simp only [hp0, hp1, hp2] at houtW haLt hbLt haW hbW hch
    refine ⟨houtW, fun j hj => ?_⟩
    change j < w at hj
    rw [(checkOrLit_sound hwf (hch j hj)).2 ρ,
        lookupSlot a w haLt haW j hj, lookupSlot b w hbLt hbW j hj]
    change _ = (lookupBv env w a ||| lookupBv env w b).getLsbD j
    rw [BitVec.getLsbD_or]
  | xor w a b =>
    rcases hOpM with ⟨htag, hp0, hp1, hp2⟩
    dsimp +zetaHave only [StmtWitOk] at hWit; rw [htag] at hWit
    rcases hWit with ⟨_, _, houtW, haLt, hbLt, haW, hbW, _, hch⟩
    simp only [hp0, hp1, hp2] at houtW haLt hbLt haW hbW hch
    refine ⟨houtW, fun j hj => ?_⟩
    change j < w at hj
    rw [(checkXorLit_sound hwf (hch j hj)).2 ρ,
        lookupSlot a w haLt haW j hj, lookupSlot b w hbLt hbW j hj]
    change _ = (lookupBv env w a ^^^ lookupBv env w b).getLsbD j
    rw [BitVec.getLsbD_xor]
  | add w a b =>
    rcases hOpM with ⟨htag, hp0, hp1, hp2⟩
    dsimp +zetaHave only [StmtWitOk] at hWit; rw [htag] at hWit
    rcases hWit with ⟨_, _, houtW, haLt, hbLt, haW, hbW, _, hch⟩
    simp only [hp0, hp1, hp2] at houtW haLt hbLt haW hbW hch
    refine ⟨houtW, fun j hj => ?_⟩
    change j < w at hj
    let auxBase := 16 + 12 * nSlots + 4 * nSlotLits
    let ax0 := (rdU32At witBs (16 + 12 * (nInS + nRegS + sBase) + 8)).toNat
    let carryLit (k : Nat) :=
      if k = 0 then (0 : UInt32) else rdU32At witBs (auxBase + 4 * (ax0 + 8 * (k - 1) + 7))
    have hres := (addChain_sound hwf (cin0 := false) (carryLit := carryLit) rfl
      (fun i hi => ⟨_, _, _, _, _, _, _, hch i hi⟩)
      ρ (lookupBv env w a) (lookupBv env w b)
      (lookupSlot a w haLt haW) (lookupSlot b w hbLt hbW)).2 j hj
    change _ = (lookupBv env w a + lookupBv env w b).getLsbD j
    simpa using hres
  | sub w a b =>
    rcases hOpM with ⟨htag, hp0, hp1, hp2⟩
    dsimp +zetaHave only [StmtWitOk] at hWit; rw [htag] at hWit
    rcases hWit with ⟨_, _, houtW, haLt, hbLt, haW, hbW, _, hch⟩
    simp only [hp0, hp1, hp2] at houtW haLt hbLt haW hbW hch
    refine ⟨houtW, fun j hj => ?_⟩
    change j < w at hj
    let auxBase := 16 + 12 * nSlots + 4 * nSlotLits
    let ax0 := (rdU32At witBs (16 + 12 * (nInS + nRegS + sBase) + 8)).toNat
    let carryLit (k : Nat) :=
      if k = 0 then (1 : UInt32) else rdU32At witBs (auxBase + 4 * (ax0 + 8 * (k - 1) + 7))
    have hbNot : ∀ i < w,
        g.evalLit ρ (rdU32At witBs (16 + 12 * nSlots +
          4 * ((rdU32At witBs (16 + 12 * b)).toNat + i)) ^^^ 1) =
          (~~~lookupBv env w b).getLsbD i := by
      intro i hi; rw [Aig.evalLit_xor_one, lookupSlot b w hbLt hbW i hi]; simp [hi]
    have hres := (addChain_sound hwf (cin0 := true) (carryLit := carryLit) rfl
      (fun i hi => ⟨_, _, _, _, _, _, _, hch i hi⟩)
      ρ (lookupBv env w a) (~~~lookupBv env w b)
      (lookupSlot a w haLt haW) hbNot).2 j hj
    have hsubEq : lookupBv env w a + ~~~lookupBv env w b +
        BitVec.setWidth w (BitVec.ofBool true) = lookupBv env w a - lookupBv env w b := by
      have hw1 : BitVec.setWidth w (BitVec.ofBool true) = 1#w := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
      rw [hw1, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add, BitVec.add_assoc]
    rw [hsubEq] at hres; exact hres
  | mul w a b =>
    rcases hOpM with ⟨htag, hp0, hp1, hp2⟩
    dsimp +zetaHave only [StmtWitOk] at hWit; rw [htag] at hWit
    rcases hWit with ⟨_, _, houtW, haLt, hbLt, haW, hbW, hmul⟩
    simp only [hp0, hp1, hp2] at houtW haLt hbLt haW hbW hmul
    refine ⟨houtW, fun j hj => ?_⟩
    change j < w at hj
    rcases hmul with hw0 | ⟨_, hacc0, hstages, hfin⟩
    · omega
    · rw [hfin j hj]
      let auxBase := 16 + 12 * nSlots + 4 * nSlotLits
      let ax0 := (rdU32At witBs (16 + 12 * (nInS + nRegS + sBase) + 8)).toNat
      let aLit (i : Nat) :=
        rdU32At witBs (16 + 12 * nSlots + 4 * ((rdU32At witBs (16 + 12 * a)).toNat + i))
      let bLit (i : Nat) :=
        rdU32At witBs (16 + 12 * nSlots + 4 * ((rdU32At witBs (16 + 12 * b)).toNat + i))
      let accAt (k i : Nat) :=
        if k = 0 then rdU32At witBs (auxBase + 4 * (ax0 + i))
        else rdU32At witBs (auxBase + 4 * (ax0 + 3 * w + 12 * w * (k - 1) + 3 * w + i))
      let termAt (k i : Nat) :=
        rdU32At witBs (auxBase + 4 * (ax0 + 3 * w + 12 * w * (k - 1) + i))
      exact mulChain_sound hwf (by omega : 0 < w)
        (aLit := aLit) (bLit := bLit) (accLit := accAt) (termLit := termAt)
        (fun i hi => ⟨_, _, hacc0 i hi⟩)
        (fun k hk1 hkw i hi => ⟨_, _, (hstages k hk1 hkw).1 i hi⟩)
        (fun k hk1 hkw =>
          let base := ax0 + 3 * w + 12 * w * (k - 1)
          ⟨fun idx => if idx = 0 then 0
            else rdU32At witBs (auxBase + 4 * (base + 4 * w + 8 * (idx - 1) + 7)),
           rfl, fun i hi => ⟨_, _, _, _, _, _, _, (hstages k hk1 hkw).2 i hi⟩⟩)
        ρ (lookupBv env w a) (lookupBv env w b)
        (lookupSlot a w haLt haW) (lookupSlot b w hbLt hbW) j hj
  | shl w nw a s =>
    rcases hOpM with ⟨htag, hp0, hp1, hp2, hp3⟩
    dsimp +zetaHave only [StmtWitOk] at hWit; rw [htag] at hWit
    rcases hWit with ⟨_, _, houtW, hw24, _, haLt, hsLt, haW, hsW, _, hst, hfin⟩
    simp only [hp0, hp1, hp2, hp3] at houtW hw24 haLt hsLt haW hsW hst hfin
    refine ⟨houtW, fun j hj => ?_⟩
    change j < w at hj; rw [hfin j hj]
    have hres := shiftChain_sound hwf (kind := 0) hw24
      (fun p hp i hi => ⟨_, _, hst p hp i hi⟩)
      ρ (lookupBv env w a) (lookupBv env nw s)
      (lookupSlot a w haLt haW) (lookupSlot s nw hsLt hsW) j hj
    change _ = (lookupBv env w a <<< lookupBv env nw s).getLsbD j
    simpa using hres
  | lshr w nw a s =>
    rcases hOpM with ⟨htag, hp0, hp1, hp2, hp3⟩
    dsimp +zetaHave only [StmtWitOk] at hWit; rw [htag] at hWit
    rcases hWit with ⟨_, _, houtW, hw24, _, haLt, hsLt, haW, hsW, _, hst, hfin⟩
    simp only [hp0, hp1, hp2, hp3] at houtW hw24 haLt hsLt haW hsW hst hfin
    refine ⟨houtW, fun j hj => ?_⟩
    change j < w at hj; rw [hfin j hj]
    have hres := shiftChain_sound hwf (kind := 1) hw24
      (fun p hp i hi => ⟨_, _, hst p hp i hi⟩)
      ρ (lookupBv env w a) (lookupBv env nw s)
      (lookupSlot a w haLt haW) (lookupSlot s nw hsLt hsW) j hj
    change _ = (lookupBv env w a >>> lookupBv env nw s).getLsbD j
    simpa using hres
  | ashr w nw a s =>
    rcases hOpM with ⟨htag, hp0, hp1, hp2, hp3⟩
    dsimp +zetaHave only [StmtWitOk] at hWit; rw [htag] at hWit
    rcases hWit with ⟨_, _, houtW, hw24, _, haLt, hsLt, haW, hsW, _, hst, hfin⟩
    simp only [hp0, hp1, hp2, hp3] at houtW hw24 haLt hsLt haW hsW hst hfin
    refine ⟨houtW, fun j hj => ?_⟩
    change j < w at hj; rw [hfin j hj]
    have hres := shiftChain_sound hwf (kind := 2) hw24
      (fun p hp i hi => ⟨_, _, hst p hp i hi⟩)
      ρ (lookupBv env w a) (lookupBv env nw s)
      (lookupSlot a w haLt haW) (lookupSlot s nw hsLt hsW) j hj
    change _ = (BitVec.sshiftRight' (lookupBv env w a) (lookupBv env nw s)).getLsbD j
    simpa using hres
  | eq w a b =>
    rcases hOpM with ⟨htag, hp0, hp1, hp2⟩
    dsimp +zetaHave only [StmtWitOk] at hWit; rw [htag] at hWit
    rcases hWit with ⟨_, _, houtW, haLt, hbLt, haW, hbW, _, hst, hfin⟩
    simp only [hp0, hp1, hp2] at haLt hbLt haW hbW hst hfin
    refine ⟨houtW, fun j hj => ?_⟩
    change j < 1 at hj
    have hj0 : j = 0 := by omega
    subst hj0; rw [hfin]
    have hres := eqChain_sound hwf rfl
      (fun i hi => ⟨_, _, _, hst i hi⟩)
      ρ (lookupBv env w a) (lookupBv env w b)
      (lookupSlot a w haLt haW) (lookupSlot b w hbLt hbW)
    rw [hres]
    change _ = (if lookupBv env w a == lookupBv env w b then 1#1 else 0#1).getLsbD 0
    cases (lookupBv env w a == lookupBv env w b) <;> rfl
  | ult w a b =>
    rcases hOpM with ⟨htag, hp0, hp1, hp2⟩
    dsimp +zetaHave only [StmtWitOk] at hWit; rw [htag] at hWit
    rcases hWit with ⟨_, _, houtW, haLt, hbLt, haW, hbW, _, hult⟩
    simp only [hp0, hp1, hp2] at haLt hbLt haW hbW hult
    refine ⟨houtW, fun j hj => ?_⟩
    change j < 1 at hj
    have hj0 : j = 0 := by omega
    subst hj0
    by_cases hw0 : w = 0
    · rw [ite_eq_left hw0] at hult; subst hw0
      rw [hult, Aig.evalLit_zero]
      have ha0 : lookupBv env 0 a = 0#0 := Subsingleton.elim _ _
      have hb0 : lookupBv env 0 b = 0#0 := Subsingleton.elim _ _
      change false = (if lookupBv env 0 a < lookupBv env 0 b then 1#1 else 0#1).getLsbD 0
      simp [ha0, hb0]
    · rw [ite_eq_right hw0] at hult
      rcases hult with ⟨hfa, hfin⟩
      rw [hfin, Aig.evalLit_xor_one]
      let auxBase := 16 + 12 * nSlots + 4 * nSlotLits
      let ax0 := (rdU32At witBs (16 + 12 * (nInS + nRegS + sBase) + 8)).toNat
      let carryLit (k : Nat) :=
        if k = 0 then (1 : UInt32) else rdU32At witBs (auxBase + 4 * (ax0 + 9 * (k - 1) + 8))
      have hbNot : ∀ i < w,
          g.evalLit ρ (rdU32At witBs (16 + 12 * nSlots +
            4 * ((rdU32At witBs (16 + 12 * b)).toNat + i)) ^^^ 1) =
            (~~~lookupBv env w b).getLsbD i := by
        intro i hi; rw [Aig.evalLit_xor_one, lookupSlot b w hbLt hbW i hi]; simp [hi]
      have hc := (addChain_sound hwf (cin0 := true) (carryLit := carryLit) rfl
        (fun i hi => ⟨_, _, _, _, _, _, _, by
          have := hfa i hi
          simpa [carryLit, auxBase, ax0] using this⟩)
        ρ (lookupBv env w a) (~~~lookupBv env w b)
        (lookupSlot a w haLt haW) hbNot).1
      rw [hc]
      have hultEq : (!BitVec.carry w (lookupBv env w a) (~~~lookupBv env w b) true) =
          (lookupBv env w a).ult (lookupBv env w b) :=
        (BitVec.ult_eq_not_carry ..).symm
      rw [hultEq]
      change _ = (if lookupBv env w a < lookupBv env w b then 1#1 else 0#1).getLsbD 0
      dsimp only [BitVec.ult]
      by_cases hlt : lookupBv env w a < lookupBv env w b
      · have hlt' : (lookupBv env w a).toNat < (lookupBv env w b).toNat := BitVec.lt_def.mp hlt
        simp [hlt, hlt']
      · have hlt' : ¬ (lookupBv env w a).toNat < (lookupBv env w b).toNat :=
          fun h => hlt (BitVec.lt_def.mpr h)
        simp [hlt, hlt']
  | slt w a b =>
    rcases hOpM with ⟨htag, hp0, hp1, hp2⟩
    dsimp +zetaHave only [StmtWitOk] at hWit; rw [htag] at hWit
    rcases hWit with ⟨_, _, houtW, haLt, hbLt, haW, hbW, _, hslt⟩
    simp only [hp0, hp1, hp2] at haLt hbLt haW hbW hslt
    refine ⟨houtW, fun j hj => ?_⟩
    change j < 1 at hj
    have hj0 : j = 0 := by omega
    subst hj0
    by_cases hw0 : w = 0
    · rw [ite_eq_left hw0] at hslt; subst hw0
      rw [hslt, Aig.evalLit_zero]
      have ha0 : lookupBv env 0 a = 0#0 := Subsingleton.elim _ _
      have hb0 : lookupBv env 0 b = 0#0 := Subsingleton.elim _ _
      change false =
        (if BitVec.slt (lookupBv env 0 a) (lookupBv env 0 b) then 1#1 else 0#1).getLsbD 0
      simp [ha0, hb0]
    · rw [ite_eq_right hw0] at hslt
      rcases hslt with ⟨hfa, hfin⟩
      rw [hfin, Aig.evalLit_xor_one]
      let auxBase := 16 + 12 * nSlots + 4 * nSlotLits
      let ax0 := (rdU32At witBs (16 + 12 * (nInS + nRegS + sBase) + 8)).toNat
      let carryLit (k : Nat) :=
        if k = 0 then (1 : UInt32) else rdU32At witBs (auxBase + 4 * (ax0 + 9 * (k - 1) + 8))
      let flipV (x : BitVec w) : BitVec w := x ^^^ (1#w <<< (w - 1))
      have hflipBit (x : BitVec w) (i : Nat) (hi : i < w) :
          (flipV x).getLsbD i = if i == w - 1 then !x.getLsbD i else x.getLsbD i := by
        dsimp only [flipV]
        rw [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, decide_eq_true hi, Bool.true_and]
        by_cases hlast : i = w - 1
        · subst hlast
          have hsub : w - 1 - (w - 1) = 0 := Nat.sub_self _
          simp [hsub, show 0 < w by omega]
        · have hlt : i < w - 1 := by omega
          simp [hlast, hlt]
      have haFlip : ∀ i < w,
          g.evalLit ρ (if (true && (i == w - 1)) = true then
            rdU32At witBs (16 + 12 * nSlots + 4 * ((rdU32At witBs (16 + 12 * a)).toNat + i)) ^^^ 1
          else
            rdU32At witBs (16 + 12 * nSlots + 4 * ((rdU32At witBs (16 + 12 * a)).toNat + i))) =
            (flipV (lookupBv env w a)).getLsbD i := by
        intro i hi
        rw [hflipBit _ i hi]
        by_cases hlast : (i == w - 1) = true
        · simp [hlast, Aig.evalLit_xor_one, lookupSlot a w haLt haW i hi]
        · simp [hlast, lookupSlot a w haLt haW i hi]
      have hbFlipNot : ∀ i < w,
          g.evalLit ρ ((if (true && (i == w - 1)) = true then
            rdU32At witBs (16 + 12 * nSlots + 4 * ((rdU32At witBs (16 + 12 * b)).toNat + i)) ^^^ 1
          else
            rdU32At witBs (16 + 12 * nSlots +
              4 * ((rdU32At witBs (16 + 12 * b)).toNat + i))) ^^^ 1) =
            (~~~flipV (lookupBv env w b)).getLsbD i := by
        intro i hi
        rw [Aig.evalLit_xor_one, BitVec.getLsbD_not, decide_eq_true hi, Bool.true_and,
            hflipBit _ i hi]
        by_cases hlast : (i == w - 1) = true
        · simp [hlast, Aig.evalLit_xor_one, lookupSlot b w hbLt hbW i hi]
        · simp [hlast, lookupSlot b w hbLt hbW i hi]
      have hc := (addChain_sound hwf (cin0 := true) (carryLit := carryLit) rfl
        (fun i hi => ⟨_, _, _, _, _, _, _, by
          have := hfa i hi
          simpa [carryLit, auxBase, ax0] using this⟩)
        ρ (flipV (lookupBv env w a)) (~~~flipV (lookupBv env w b))
        haFlip hbFlipNot).1
      rw [hc]
      have hultEq :
          (!BitVec.carry w (flipV (lookupBv env w a)) (~~~flipV (lookupBv env w b)) true) =
            (flipV (lookupBv env w a)).ult (flipV (lookupBv env w b)) :=
        (BitVec.ult_eq_not_carry ..).symm
      rw [hultEq, slt_eq_ult_flipMsb_wa (Nat.pos_of_ne_zero hw0)
        (lookupBv env w a) (lookupBv env w b)]
      change _ = (if BitVec.slt (lookupBv env w a) (lookupBv env w b) then 1#1 else 0#1).getLsbD 0
      cases (lookupBv env w a).slt (lookupBv env w b) <;> rfl
  | extract aw lo len a =>
    rcases hOpM with ⟨htag, hp0, hp1, hp2, hp3⟩
    dsimp +zetaHave only [StmtWitOk] at hWit; rw [htag] at hWit
    rcases hWit with ⟨_, _, houtW, haLt, haW, hch⟩
    simp only [hp0, hp1, hp2, hp3] at houtW haLt haW hch
    refine ⟨houtW, fun j hj => ?_⟩
    change j < len at hj
    rw [hch j hj]
    change _ = ((lookupBv env aw a).extractLsb' lo len).getLsbD j
    rw [BitVec.getLsbD_extractLsb', decide_eq_true hj, Bool.true_and]
    by_cases hlt : lo + j < aw
    · simp only [hlt, ↓reduceIte]; exact lookupSlot a aw haLt haW (lo + j) hlt
    · simp only [hlt, ↓reduceIte, Aig.evalLit_zero]
      exact (BitVec.getLsbD_of_ge (lookupBv env aw a) (lo + j) (by omega)).symm
  | concat w1 w2 hi lo =>
    rcases hOpM with ⟨htag, hp0, hp1, hp2, hp3⟩
    dsimp +zetaHave only [StmtWitOk] at hWit; rw [htag] at hWit
    rcases hWit with ⟨_, _, houtW, hhiLt, hloLt, hhiW, hloW, hch⟩
    simp only [hp0, hp1, hp2, hp3] at houtW hhiLt hloLt hhiW hloW hch
    refine ⟨houtW, fun j hj => ?_⟩
    change j < w1 + w2 at hj
    rw [hch j hj]
    change _ = (lookupBv env w1 hi ++ lookupBv env w2 lo).getLsbD j
    rw [BitVec.getLsbD_append]
    by_cases hlt : j < w2
    · simp [hlt, lookupSlot lo w2 hloLt hloW j hlt]
    · simp [hlt, lookupSlot hi w1 hhiLt hhiW (j - w2) (by omega)]
  | zext aw w' a =>
    rcases hOpM with ⟨htag, hp0, hp1, hp2⟩
    dsimp +zetaHave only [StmtWitOk] at hWit; rw [htag] at hWit
    rcases hWit with ⟨_, _, houtW, haLt, haW, hch⟩
    simp only [hp0, hp1, hp2] at houtW haLt haW hch
    refine ⟨houtW, fun j hj => ?_⟩
    change j < w' at hj
    rw [hch j hj]
    change _ = ((lookupBv env aw a).setWidth w').getLsbD j
    rw [BitVec.getLsbD_setWidth, decide_eq_true hj, Bool.true_and]
    by_cases hlt : j < aw
    · simp only [hlt, ↓reduceIte]; exact lookupSlot a aw haLt haW j hlt
    · simp only [hlt, ↓reduceIte, Aig.evalLit_zero]
      exact (BitVec.getLsbD_of_ge (lookupBv env aw a) j (by omega)).symm
  | sext aw w' a =>
    rcases hOpM with ⟨htag, hp0, hp1, hp2⟩
    dsimp +zetaHave only [StmtWitOk] at hWit; rw [htag] at hWit
    rcases hWit with ⟨_, _, houtW, haLt, haW, hch⟩
    simp only [hp0, hp1, hp2] at houtW haLt haW hch
    refine ⟨houtW, fun j hj => ?_⟩
    change j < w' at hj
    rw [hch j hj]
    change _ = ((lookupBv env aw a).signExtend w').getLsbD j
    rw [BitVec.getLsbD_signExtend, decide_eq_true hj, Bool.true_and]
    by_cases hlt : j < aw
    · simp [hlt, lookupSlot a aw haLt haW j hlt]
    · simp only [hlt, ↓reduceIte]
      by_cases hpos : 0 < aw
      · simp only [hpos, ↓reduceIte, lookupSlot a aw haLt haW (aw - 1) (by omega),
          BitVec.msb_eq_getLsbD_last]
      · have haw0 : aw = 0 := by omega
        subst haw0
        have ha0 : lookupBv env 0 a = 0#0 := Subsingleton.elim _ _
        simp [ha0, Aig.evalLit_zero]
  | rep ew n a =>
    rcases hOpM with ⟨htag, hp0, hp1, hp2⟩
    dsimp +zetaHave only [StmtWitOk] at hWit; rw [htag] at hWit
    rcases hWit with ⟨_, _, houtW, haLt, haW, hch⟩
    simp only [hp0, hp1, hp2] at houtW haLt haW hch
    refine ⟨houtW, fun j hj => ?_⟩
    change j < ew * n at hj
    have hewPos : 0 < ew := by
      cases ew with | zero => simp at hj | succ _ => exact Nat.zero_lt_succ _
    have hrLt : j / ew < n := Nat.div_lt_of_lt_mul (Nat.mul_comm ew n ▸ hj)
    have hkLt : j % ew < ew := Nat.mod_lt j hewPos
    have hdm : (j / ew) * ew + j % ew = j := by
      have := Nat.div_add_mod j ew; rw [Nat.mul_comm]; exact this
    have hrep := hch (j / ew) hrLt (j % ew) hkLt
    rw [hdm] at hrep; rw [hrep, lookupSlot a ew haLt haW (j % ew) hkLt]
    change _ = (BitVec.replicate n (lookupBv env ew a)).getLsbD j
    rw [BitVec.getLsbD_replicate]; simp [hj]
  | ite w c t f =>
    rcases hOpM with ⟨htag, hp0, hp1, hp2, hp3⟩
    dsimp +zetaHave only [StmtWitOk] at hWit; rw [htag] at hWit
    rcases hWit with ⟨_, _, houtW, hcLt, htLt, hfLt, hcW, htW, hfW, _, hch⟩
    simp only [hp0, hp1, hp2, hp3] at houtW hcLt htLt hfLt hcW htW hfW hch
    refine ⟨houtW, fun j hj => ?_⟩
    change j < w at hj
    rw [(checkIteLit_sound hwf (hch j hj)).2 ρ,
        lookupSlot c 1 hcLt hcW 0 (by decide),
        lookupSlot t w htLt htW j hj, lookupSlot f w hfLt hfW j hj]
    change _ = (if lookupBv env 1 c == 1#1 then lookupBv env w t else lookupBv env w f).getLsbD j
    have hbv1 : (lookupBv env 1 c == 1#1) = (lookupBv env 1 c).getLsbD 0 := by
      let cv := lookupBv env 1 c
      have hlt : cv.toNat < 2 := cv.isLt
      change (cv == 1#1) = cv.getLsbD 0
      rcases show cv = 0#1 ∨ cv = 1#1 by
          by_cases h0 : cv.toNat = 0
          · exact Or.inl (BitVec.eq_of_toNat_eq (by simpa using h0))
          · exact Or.inr (BitVec.eq_of_toNat_eq (by simp; omega)) with h | h <;>
        rw [h] <;> rfl
    rw [hbv1]; cases (lookupBv env 1 c).getLsbD 0 <;> rfl

private theorem evalWordOps_step_inv {g : Aig} (hwf : g.Wf) {ρ : Nat → Bool}
    {wordBs witBs : List UInt8}
    {nInS nRegS nOutS nStmts nConst nSlots nSlotLits nAuxLits : Nat}
    (_hSlots : nSlots = nInS + nRegS + nStmts)
    (hStmts : ∀ s < nStmts, StmtWitOk g wordBs witBs
      nInS nRegS nOutS nStmts nConst nSlots nSlotLits nAuxLits s) :
    let metaOff (u : Nat) := 16 + 12 * u
    let sOff (u : Nat) := (rdU32At witBs (metaOff u)).toNat
    let sW   (u : Nat) := (rdU32At witBs (metaOff u + 4)).toNat
    let slotLitsBase := 16 + 12 * nSlots
    let slLit (u j : Nat) := rdU32At witBs (slotLitsBase + 4 * (sOff u + j))
    ∀ (ops : List WordOp) (sBase : Nat) (env : Array (Σ w : Nat, BitVec w)),
      sBase + ops.length = nStmts →
      env.size = nInS + nRegS + sBase →
      (∀ s (hs : s < ops.length),
        WordOpMatches wordBs (wrdConstOff nInS nRegS nOutS nStmts) nConst
          (wrdStmtOff nInS nRegS nOutS + 20 * (sBase + s)) (ops[s]'hs)) →
      (∀ u (hu : u < env.size),
        ∃ (w : Nat) (v : BitVec w), env[u]'hu = ⟨w, v⟩ ∧ sW u = w ∧
          ∀ j < w, g.evalLit ρ (slLit u j) = v.getLsbD j) →
      (evalWordOps env ops).size = nInS + nRegS + nStmts ∧
      ∀ u (hu : u < (evalWordOps env ops).size),
        ∃ (w : Nat) (v : BitVec w), (evalWordOps env ops)[u]'hu = ⟨w, v⟩ ∧ sW u = w ∧
          ∀ j < w, g.evalLit ρ (slLit u j) = v.getLsbD j := by
  intro metaOff sOff sW slotLitsBase slLit ops
  induction ops with
  | nil =>
    intro sBase env hlen hsz _ hinv
    have hsEq : sBase = nStmts := by simpa using hlen
    exact ⟨by simpa [evalWordOps, hsEq] using hsz, hinv⟩
  | cons op rest ih =>
    intro sBase env hlen hsz hOps hinv
    have hsLt : sBase < nStmts := by simp at hlen; omega
    have hOpM := hOps 0 (Nat.zero_lt_succ _)
    simp only [Nat.add_zero, List.getElem_cons_zero] at hOpM
    have hopOk := evalWordOp_of_stmtWitOk hwf hsz hOpM (hStmts sBase hsLt) hinv
    have hinv' : ∀ u (hu : u < (env.push ⟨op.outWidth, evalWordOp env op⟩).size),
        ∃ (w : Nat) (v : BitVec w),
          (env.push ⟨op.outWidth, evalWordOp env op⟩)[u]'hu = ⟨w, v⟩ ∧ sW u = w ∧
          ∀ j < w, g.evalLit ρ (slLit u j) = v.getLsbD j := by
      intro u hu
      by_cases hlt : u < env.size
      · rw [Array.getElem_push_lt hlt]; exact hinv u hlt
      · have heq : u = env.size := by simp at hu; omega
        subst heq; rw [Array.getElem_push_eq]
        exact ⟨op.outWidth, evalWordOp env op, rfl,
          by simpa [hsz, sW, metaOff] using hopOk.1,
          by simpa [hsz, slLit, sOff, metaOff, slotLitsBase] using hopOk.2⟩
    exact ih (sBase + 1) (env.push ⟨op.outWidth, evalWordOp env op⟩)
      (by simp at hlen; omega) (by simp [hsz]; omega)
      (fun s hs => by
        have := hOps (s + 1) (Nat.succ_lt_succ hs)
        simpa [Nat.add_assoc, Nat.add_comm 1 s] using this)
      hinv'

/-- Master soundness bridge from the flat invariants verified by `check_word_aig` directly to
`WordAigOk` (`<= std3`). -/
theorem wordAigRaw_sound {aigBs wordBs witBs : List UInt8}
    {nIn nReg nOut nGates nInS nRegS nOutS nStmts nConst nSlots nSlotLits nAuxLits : Nat}
    (hAI : (rdU32At aigBs 4).toNat = nIn)
    (hAL : (rdU32At aigBs 8).toNat = nReg)
    (hAO : (rdU32At aigBs 12).toNat = nOut)
    (hAA : (rdU32At aigBs 16).toNat = nGates)
    (hNodes : nIn + nReg + 1 + nGates < cecMaxNodes)
    (hWInS : (rdU32At wordBs 4).toNat = nInS)
    (hWRegS : (rdU32At wordBs 8).toNat = nRegS)
    (hWStmts : (rdU32At wordBs 12).toNat = nStmts)
    (hWOutS : (rdU32At wordBs 16).toNat = nOutS)
    (hWConst : (rdU32At wordBs 20).toNat = nConst)
    (hWInB : (rdU32At wordBs 24).toNat = nIn)
    (hWRegB : (rdU32At wordBs 28).toNat = nReg)
    (hSlotsEq : nSlots = nInS + nRegS + nStmts)
    (hAigAnds : ∀ i < nGates,
      let gl := rdU32At aigBs (20 + 8 * i)
      let gr := rdU32At aigBs (20 + 8 * i + 4)
      (gl >>> 1).toNat < nIn + nReg + 1 + i ∧
      (gr >>> 1).toNat < nIn + nReg + 1 + i ∧
      gl.toNat ≤ gr.toNat)
    (hAigNext : ∀ i < nReg, (rdU32At aigBs (20 + 8 * nGates + 4 * i) >>> 1).toNat <
      nIn + nReg + 1 + nGates)
    (hAigOuts : ∀ i < nOut, (rdU32At aigBs (20 + 8 * nGates + 4 * nReg + 4 * i) >>> 1).toNat <
      nIn + nReg + 1 + nGates)
    (hInSlots : ∀ (In : List Nat) (hInL : In.length = nInS),
      (∀ k (hk : k < nInS), (rdU32At wordBs (wrdInWOff + 4 * k)).toNat = In[k]'(by omega)) →
      ∀ k (hk : k < nInS),
        (rdU32At witBs (16 + 12 * k + 4)).toNat = In[k]'(by omega) ∧
        ∀ j < In[k]'(by omega),
          rdU32At witBs (16 + 12 * nSlots + 4 * ((rdU32At witBs (16 + 12 * k)).toNat + j)) =
            UInt32.ofNat (2 * (1 + (In.take k).sum + j)))
    (hRegSlots : ∀ (Reg : List Nat) (hRegL : Reg.length = nRegS),
      (∀ k (hk : k < nRegS),
        (rdU32At wordBs (wrdRegWOff nInS + 4 * k)).toNat = Reg[k]'(by omega)) →
      ∀ k (hk : k < nRegS),
        (rdU32At witBs (16 + 12 * (nInS + k) + 4)).toNat = Reg[k]'(by omega) ∧
        ∀ j < Reg[k]'(by omega),
          rdU32At witBs
            (16 + 12 * nSlots + 4 * ((rdU32At witBs (16 + 12 * (nInS + k))).toNat + j)) =
            UInt32.ofNat (2 * (1 + nIn + (Reg.take k).sum + j)))
    (hNextConn : ∀ (Reg : List Nat) (hRegL : Reg.length = nRegS), Reg.sum = nReg →
      (∀ k (hk : k < nRegS),
        (rdU32At wordBs (wrdRegWOff nInS + 4 * k)).toNat = Reg[k]'(by omega)) →
      ∀ k (hk : k < nRegS),
        let sl := (rdU32At wordBs (wrdNextOff nInS nRegS nOutS nStmts + 4 * k)).toNat
        sl < nSlots ∧ (rdU32At witBs (16 + 12 * sl + 4)).toNat = Reg[k]'(by omega) ∧
        ∀ j < Reg[k]'(by omega),
          rdU32At aigBs (20 + 8 * nGates + 4 * ((Reg.take k).sum + j)) =
            rdU32At witBs (16 + 12 * nSlots + 4 * ((rdU32At witBs (16 + 12 * sl)).toNat + j)))
    (hOutConn : ∀ (Out : List Nat) (hOutL : Out.length = nOutS),
      (∀ k (hk : k < nOutS),
        (rdU32At wordBs (wrdOutWOff nInS nRegS + 4 * k)).toNat = Out[k]'(by omega)) →
      Out.sum = nOut ∧
      ∀ k (hk : k < nOutS),
        let sl := (rdU32At wordBs (wrdOutSOff nInS nRegS nOutS nStmts + 4 * k)).toNat
        sl < nSlots ∧ (rdU32At witBs (16 + 12 * sl + 4)).toNat = Out[k]'(by omega) ∧
        ∀ j < Out[k]'(by omega),
          rdU32At aigBs (20 + 8 * nGates + 4 * nReg + 4 * ((Out.take k).sum + j)) =
            rdU32At witBs (16 + 12 * nSlots + 4 * ((rdU32At witBs (16 + 12 * sl)).toNat + j)))
    (hStmts : ∀ (g : Aig), g.A = nIn + nReg → ∀ (hSz : g.nodes.size = nGates),
      (∀ i (hi : i < nGates),
        g.nodes[i]'(by omega) = (rdU32At aigBs (20 + 8 * i), rdU32At aigBs (20 + 8 * i + 4))) →
      ∀ s < nStmts, StmtWitOk g wordBs witBs
        nInS nRegS nOutS nStmts nConst nSlots nSlotLits nAuxLits s) :
    WordAigOk aigBs wordBs witBs := by
  intro In Reg Out g m hAV hWV
  have hgI : g.I = nIn := by rw [← hAV.i_eq, hAI]
  have hgL : g.L = nReg := by rw [← hAV.l_eq, hAL]
  have hgO : g.O = nOut := by rw [← hAV.o_eq, hAO]
  have hgA : g.A = nGates := by rw [← hAV.a_eq, hAA]
  have hInS : In.length = nInS := by rw [← hWV.nInS_eq, hWInS]
  have hRegS : Reg.length = nRegS := by rw [← hWV.nRegS_eq, hWRegS]
  have hOutS : Out.length = nOutS := by rw [← hWV.nOutS_eq, hWOutS]
  have hStmS : m.stmts.size = nStmts := by rw [← hWV.nStmts_eq, hWStmts]
  have hInSum : In.sum = nIn := by rw [← hWV.nInB_eq, hWInB]
  have hRegSum : Reg.sum = nReg := by rw [← hWV.nRegB_eq, hWRegB]
  have hOutAll := hOutConn Out hOutS (fun k hk => by
    rw [← hInS, ← hRegS]; exact hWV.outW_eq k (by omega))
  have hOutSum : Out.sum = nOut := hOutAll.1
  have hI : g.I = In.sum := by omega
  have hL : g.L = Reg.sum := by omega
  have hO : g.O = Out.sum := by omega
  have hWfG : g.Wf := {
    m_le := by unfold AigerSeq.M cecMaxNodes at *; omega
    latchNext_sz := hAV.next_sz
    latchReset_sz := hAV.reset_sz
    outs_sz := hAV.outs_sz
    ands_sz := hAV.ands_sz
    latchNext_bd := fun i hi => by
      have hiL : i < g.L := hAV.next_sz ▸ hi
      rw [hAV.next_eq i hiL]
      have hb := hAigNext i (by omega)
      have hdiv :
          (rdU32At aigBs (20 + 8 * nGates + 4 * i)).toNat / 2 < nIn + nReg + 1 + nGates := by
        simpa [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow] using hb
      unfold AigerSeq.M; rw [hgA]; omega
    outs_bd := fun i hi => by
      have hiO : i < g.O := hAV.outs_sz ▸ hi
      rw [hAV.outs_eq i hiO]
      have hb := hAigOuts i (by omega)
      have hdiv : (rdU32At aigBs (20 + 8 * nGates + 4 * nReg + 4 * i)).toNat / 2 <
          nIn + nReg + 1 + nGates := by
        simpa [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow] using hb
      unfold AigerSeq.M; rw [hgA, hgL]; omega
    ands_wf := fun i hi => by
      have hiA : i < g.A := hAV.ands_sz ▸ hi
      rw [hAV.ands_eq i hiA]
      simpa [hgI, hgL] using hAigAnds i (by omega)
  }
  refine ⟨hWfG, hI, hL, hO, fun inp st => ?_⟩
  let ins : BitVecs In := unpackBits inp
  let regs : BitVecs Reg := unpackBits st
  let ρ := AigerSeq.aigEnv (Bits.cast hI.symm inp) (Bits.cast hL.symm st)
  have hToAigWf : g.toAig.Wf := AigerSeq.toAig_wf hWfG
  let sOff (u : Nat) := (rdU32At witBs (16 + 12 * u)).toNat
  let sW (u : Nat) := (rdU32At witBs (16 + 12 * u + 4)).toNat
  let slLit (u j : Nat) := rdU32At witBs (16 + 12 * nSlots + 4 * (sOff u + j))
  have hInSl := hInSlots In hInS (fun k hk => hWV.inW_eq k (by omega))
  have hRegSl := hRegSlots Reg hRegS (fun k hk => by rw [← hInS]; exact hWV.regW_eq k (by omega))
  have hPushIn := slotEval_pushHVec (g := g.toAig) (ρ := ρ) slLit sW ins 0 0 #[] rfl
    (fun _ h => by simp at h)
    (fun k hk => by dsimp only [sW]; rw [Nat.zero_add]; exact (hInSl k (by omega)).1)
    (fun k hk j hj => by
      dsimp only [slLit, sOff]; rw [Nat.zero_add, (hInSl k (by omega)).2 j hj]
      have hltSum : (In.take k).sum + j < In.sum := list_take_sum_add_lt hk hj
      have hlt32 : 2 * (1 + (In.take k).sum + j) < 2 ^ 32 := by
        unfold cecMaxNodes at hNodes; omega
      have hlsr : (UInt32.ofNat (2 * (1 + (In.take k).sum + j)) >>> 1).toNat =
          1 + (In.take k).sum + j := by
        rw [UInt32.toNat_shiftRight]; change (2 * (1 + (In.take k).sum + j)) % 2 ^ 32 / 2 = _
        rw [Nat.mod_eq_of_lt hlt32]; omega
      have hand1 : (UInt32.ofNat (2 * (1 + (In.take k).sum + j)) &&& 1) = 0 := by
        apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
        change (2 * (1 + (In.take k).sum + j)) % 2 ^ 32 &&& 1 = 0
        rw [Nat.mod_eq_of_lt hlt32, Nat.and_one_is_mod]; omega
      unfold Aig.evalLit
      have hbit0 : (UInt32.ofNat (2 * (1 + (In.take k).sum + j)) &&& 1 != 0) = false := by
        rw [hand1]; rfl
      rw [hbit0, Bool.xor_false, hlsr,
          Aig.evalNode_atom g.toAig ρ (by omega) (by dsimp [AigerSeq.toAig]; omega)]
      have hleI : 1 ≤ 1 + (In.take k).sum + j ∧ 1 + (In.take k).sum + j ≤ g.I := by omega
      simp [ρ, AigerSeq.aigEnv, hleI, Bits.cast, ins, packBits_unpackBits]
      congr 1; apply Fin.ext; dsimp; omega)
  have hPushReg := slotEval_pushHVec (g := g.toAig) (ρ := ρ) slLit sW regs In.length In.sum
    (pushHVec ins #[]) (by simpa using hPushIn.1) hPushIn.2
    (fun k hk => by dsimp only [sW]; rw [hInS]; exact (hRegSl k (by omega)).1)
    (fun k hk j hj => by
      dsimp only [slLit, sOff]; rw [hInS, (hRegSl k (by omega)).2 j hj]
      have hltSum : (Reg.take k).sum + j < Reg.sum := list_take_sum_add_lt hk hj
      have hlt32 : 2 * (1 + nIn + (Reg.take k).sum + j) < 2 ^ 32 := by
        unfold cecMaxNodes at hNodes; omega
      have hlsr : (UInt32.ofNat (2 * (1 + nIn + (Reg.take k).sum + j)) >>> 1).toNat =
          1 + nIn + (Reg.take k).sum + j := by
        rw [UInt32.toNat_shiftRight]; change (2 * (1 + nIn + (Reg.take k).sum + j)) % 2 ^ 32 / 2 = _
        rw [Nat.mod_eq_of_lt hlt32]; omega
      have hand1 : (UInt32.ofNat (2 * (1 + nIn + (Reg.take k).sum + j)) &&& 1) = 0 := by
        apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
        change (2 * (1 + nIn + (Reg.take k).sum + j)) % 2 ^ 32 &&& 1 = 0
        rw [Nat.mod_eq_of_lt hlt32, Nat.and_one_is_mod]; omega
      unfold Aig.evalLit
      have hbit0 : (UInt32.ofNat (2 * (1 + nIn + (Reg.take k).sum + j)) &&& 1 != 0) = false := by
        rw [hand1]; rfl
      rw [hbit0, Bool.xor_false, hlsr,
          Aig.evalNode_atom g.toAig ρ (by omega) (by dsimp [AigerSeq.toAig]; omega)]
      have hnotIn :
          ¬ (1 ≤ 1 + nIn + (Reg.take k).sum + j ∧ 1 + nIn + (Reg.take k).sum + j ≤ g.I) := by
        omega
      have hinL : g.I + 1 ≤ 1 + nIn + (Reg.take k).sum + j ∧
          1 + nIn + (Reg.take k).sum + j ≤ g.I + g.L := by omega
      have hsub : 1 + nIn + (Reg.take k).sum + j - (g.I + 1) = (Reg.take k).sum + j := by omega
      simp [ρ, AigerSeq.aigEnv, hnotIn, hinL, hsub, Bits.cast, regs, packBits_unpackBits])
  have hStmtsG := hStmts g.toAig (by dsimp [AigerSeq.toAig]; omega)
    (by dsimp [AigerSeq.toAig]; rw [hAV.ands_sz, hgA])
    (fun i hi => by dsimp [AigerSeq.toAig]; exact hAV.ands_eq i (by omega))
  have hEnvAll := evalWordOps_step_inv hToAigWf (ρ := ρ) hSlotsEq hStmtsG m.stmts.toList 0
    (pushHVec regs (pushHVec ins #[])) (by simp [hStmS]) (by rw [hPushReg.1, hInS, hRegS]; omega)
    (fun s hs => by
      simp only [Nat.zero_add]
      rw [← hInS, ← hRegS, ← hOutS, ← hStmS, ← hWConst]
      exact hWV.stmts_eq s (by simpa using hs))
    hPushReg.2
  have hNextAll := hNextConn Reg hRegS hRegSum
    (fun k hk => by rw [← hInS]; exact hWV.regW_eq k (by omega))
  constructor
  · funext i
    dsimp only [AigerSeq.toSeqCircuit, WordModule.toSeqCircuit, WordModule.step, WordModule.evalEnv,
      Bits.cast, AigerSeq.evalLit]
    have hiL : i.val < g.latchNext.size := by rw [hAV.next_sz]; omega
    rw [Fin.val_cast, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hiL, Option.getD_some,
        hAV.next_eq i.val (by omega), hgA]
    exact packBits_readHVecBv_eq hEnvAll.2 m.nextRegSlots Reg 0
      (fun d => rdU32At aigBs (20 + 8 * nGates + 4 * d)) (by rw [hWV.nextReg_sz]; omega)
      (fun r hr => by
        simp only [Nat.zero_add]
        have hnr := hNextAll r (by omega)
        have hslotEq : (rdU32At wordBs (wrdNextOff nInS nRegS nOutS nStmts + 4 * r)).toNat =
            m.nextRegSlots[r]'(hWV.nextReg_sz ▸ hr) := by
          rw [← hInS, ← hRegS, ← hOutS, ← hStmS]; exact hWV.nextReg_eq r hr
        rw [hslotEq] at hnr
        exact ⟨by rw [hEnvAll.1, ← hSlotsEq]; exact hnr.1, hnr.2.1, hnr.2.2⟩) i
  · funext i
    dsimp only [AigerSeq.toSeqCircuit, WordModule.toSeqCircuit, WordModule.step, WordModule.evalEnv,
      Bits.cast, AigerSeq.evalLit]
    have hiO : i.val < g.outs.size := by rw [hAV.outs_sz]; omega
    rw [Fin.val_cast, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hiO, Option.getD_some,
        hAV.outs_eq i.val (by omega)]
    rw [show 20 + 8 * g.A + 4 * g.L + 4 * i.val = 20 + 8 * nGates + 4 * nReg + 4 * i.val by omega]
    exact packBits_readHVecBv_eq hEnvAll.2 m.outSlots Out 0
      (fun d => rdU32At aigBs (20 + 8 * nGates + 4 * nReg + 4 * d)) (by rw [hWV.outS_sz]; omega)
      (fun r hr => by
        simp only [Nat.zero_add]
        have hor := hOutAll.2 r (by omega)
        have hslotEq : (rdU32At wordBs (wrdOutSOff nInS nRegS nOutS nStmts + 4 * r)).toNat =
            m.outSlots[r]'(hWV.outS_sz ▸ hr) := by
          rw [← hInS, ← hRegS, ← hOutS, ← hStmS]; exact hWV.outS_eq r hr
        rw [hslotEq] at hor
        exact ⟨by rw [hEnvAll.1, ← hSlotsEq]; exact hor.1, hor.2.1, hor.2.2⟩) i

/-! ## 5. Fast Runtime Witness Builder & Binary Encoders (`WAG1` / `WRD1` / `WAW1`) -/

/-- Encode an `AigerSeq` into a flat little-endian `WAG1` `ByteArray`. -/
def encodeWagAigBA (g : AigerSeq) : ByteArray := Id.run do
  let mut ba := ByteArray.emptyWithCapacity
    (20 + 8 * g.ands.size + 4 * g.latchNext.size + 4 * g.outs.size)
  ba := pushU32LE ba wag1Magic
  ba := pushU32LE ba (UInt32.ofNat g.I)
  ba := pushU32LE ba (UInt32.ofNat g.L)
  ba := pushU32LE ba (UInt32.ofNat g.O)
  ba := pushU32LE ba (UInt32.ofNat g.ands.size)
  for (l, r) in g.ands do
    ba := pushU32LE ba l; ba := pushU32LE ba r
  for l in g.latchNext do ba := pushU32LE ba l
  for l in g.outs do ba := pushU32LE ba l
  return ba

/-- Encode a `WordModule In Reg Out` into a flat little-endian `WRD1` `ByteArray`. -/
def encodeWordModBA {In Reg Out : List Nat} (m : WordModule In Reg Out) : ByteArray :=
    Id.run do
  let mut constBits : Array UInt32 := #[]
  let mut stmtWords : Array UInt32 := Array.mkEmpty (5 * m.stmts.size)
  for op in m.stmts do
    match op with
    | .const w val =>
      let bitOff := constBits.size
      for j in [0:w] do constBits := constBits.push (if val.getLsbD j then 1 else 0)
      stmtWords := stmtWords ++ #[0, UInt32.ofNat w, UInt32.ofNat bitOff, 0, 0]
    | .not w a => stmtWords := stmtWords ++ #[1, UInt32.ofNat w, UInt32.ofNat a, 0, 0]
    | .and w a b =>
      stmtWords := stmtWords ++ #[2, UInt32.ofNat w, UInt32.ofNat a, UInt32.ofNat b, 0]
    | .or w a b =>
      stmtWords := stmtWords ++ #[3, UInt32.ofNat w, UInt32.ofNat a, UInt32.ofNat b, 0]
    | .xor w a b =>
      stmtWords := stmtWords ++ #[4, UInt32.ofNat w, UInt32.ofNat a, UInt32.ofNat b, 0]
    | .add w a b =>
      stmtWords := stmtWords ++ #[5, UInt32.ofNat w, UInt32.ofNat a, UInt32.ofNat b, 0]
    | .sub w a b =>
      stmtWords := stmtWords ++ #[6, UInt32.ofNat w, UInt32.ofNat a, UInt32.ofNat b, 0]
    | .mul w a b =>
      stmtWords := stmtWords ++ #[7, UInt32.ofNat w, UInt32.ofNat a, UInt32.ofNat b, 0]
    | .shl w nw a s =>
      stmtWords := stmtWords ++
        #[8, UInt32.ofNat w, UInt32.ofNat nw, UInt32.ofNat a, UInt32.ofNat s]
    | .lshr w nw a s =>
      stmtWords := stmtWords ++
        #[9, UInt32.ofNat w, UInt32.ofNat nw, UInt32.ofNat a, UInt32.ofNat s]
    | .ashr w nw a s =>
      stmtWords := stmtWords ++
        #[10, UInt32.ofNat w, UInt32.ofNat nw, UInt32.ofNat a, UInt32.ofNat s]
    | .eq w a b =>
      stmtWords := stmtWords ++ #[11, UInt32.ofNat w, UInt32.ofNat a, UInt32.ofNat b, 0]
    | .ult w a b =>
      stmtWords := stmtWords ++ #[12, UInt32.ofNat w, UInt32.ofNat a, UInt32.ofNat b, 0]
    | .slt w a b =>
      stmtWords := stmtWords ++ #[13, UInt32.ofNat w, UInt32.ofNat a, UInt32.ofNat b, 0]
    | .extract aw lo len a =>
      stmtWords := stmtWords ++
        #[14, UInt32.ofNat aw, UInt32.ofNat lo, UInt32.ofNat len, UInt32.ofNat a]
    | .concat w1 w2 hi lo =>
      stmtWords := stmtWords ++
        #[15, UInt32.ofNat w1, UInt32.ofNat w2, UInt32.ofNat hi, UInt32.ofNat lo]
    | .zext aw w' a =>
      stmtWords := stmtWords ++ #[16, UInt32.ofNat aw, UInt32.ofNat w', UInt32.ofNat a, 0]
    | .sext aw w' a =>
      stmtWords := stmtWords ++ #[17, UInt32.ofNat aw, UInt32.ofNat w', UInt32.ofNat a, 0]
    | .rep ew n a =>
      stmtWords := stmtWords ++ #[18, UInt32.ofNat ew, UInt32.ofNat n, UInt32.ofNat a, 0]
    | .ite w c t f =>
      stmtWords := stmtWords ++
        #[19, UInt32.ofNat w, UInt32.ofNat c, UInt32.ofNat t, UInt32.ofNat f]
  let total := wrdTotalBytes In.length Reg.length Out.length m.stmts.size constBits.size
  let mut ba := ByteArray.emptyWithCapacity total
  ba := pushU32LE ba wrd1Magic
  ba := pushU32LE ba (UInt32.ofNat In.length)
  ba := pushU32LE ba (UInt32.ofNat Reg.length)
  ba := pushU32LE ba (UInt32.ofNat m.stmts.size)
  ba := pushU32LE ba (UInt32.ofNat Out.length)
  ba := pushU32LE ba (UInt32.ofNat constBits.size)
  ba := pushU32LE ba (UInt32.ofNat In.sum)
  ba := pushU32LE ba (UInt32.ofNat Reg.sum)
  for w in In do ba := pushU32LE ba (UInt32.ofNat w)
  for w in Reg do ba := pushU32LE ba (UInt32.ofNat w)
  for w in Out do ba := pushU32LE ba (UInt32.ofNat w)
  for u in stmtWords do ba := pushU32LE ba u
  for s in m.nextRegSlots do ba := pushU32LE ba (UInt32.ofNat s)
  for s in m.outSlots do ba := pushU32LE ba (UInt32.ofNat s)
  for b in constBits do ba := pushU32LE ba b
  return ba

private structure WitBuildState where
  nAtoms : Nat
  ands   : Array (UInt32 × UInt32)
  aux    : Array UInt32

private def wbMkAnd (st : WitBuildState) (a b : UInt32) : WitBuildState × UInt32 :=
  if a == 0 || b == 0 then (st, 0)
  else if a == 1 then (st, b)
  else if b == 1 then (st, a)
  else if a == b then (st, a)
  else if a == (b ^^^ 1) then (st, 0)
  else
    let (l, r) := if a.toNat ≤ b.toNat then (a, b) else (b, a)
    let lit := UInt32.ofNat (2 * (st.nAtoms + st.ands.size))
    ({ st with ands := st.ands.push (l, r) }, lit)

private def wbMkOr (st : WitBuildState) (a b : UInt32) : WitBuildState × UInt32 :=
  let (st1, n) := wbMkAnd st (a ^^^ 1) (b ^^^ 1)
  (st1, n ^^^ 1)

private def wbMkXorAux (st : WitBuildState) (a b : UInt32) :
    WitBuildState × UInt32 × UInt32 × UInt32 :=
  let (st1, w1) := wbMkAnd st a b
  let (st2, w2) := wbMkAnd st1 (a ^^^ 1) (b ^^^ 1)
  let (st3, r)  := wbMkAnd st2 (w1 ^^^ 1) (w2 ^^^ 1)
  (st3, w1, w2, r)

private def wbMkIteAux (st : WitBuildState) (c t f : UInt32) :
    WitBuildState × UInt32 × UInt32 × UInt32 :=
  if t == f then (st, 0, 0, t)
  else
    let (st1, w1) := wbMkAnd st c t
    let (st2, w2) := wbMkAnd st1 (c ^^^ 1) f
    let (st3, r)  := wbMkOr st2 w1 w2
    (st3, w1, w2, r)

private def wbMkFaAux (st : WitBuildState) (a b cin : UInt32) :
    WitBuildState × UInt32 × UInt32 × Array UInt32 :=
  let (st1, w1, w2, axb) := wbMkXorAux st a b
  let (st2, w3, w4, s)   := wbMkXorAux st1 axb cin
  let (st3, ab)          := wbMkAnd st2 a b
  let (st4, cAxb)        := wbMkAnd st3 axb cin
  let (st5, cout)        := wbMkOr st4 ab cAxb
  (st5, s, cout, #[w1, w2, axb, w3, w4, ab, cAxb])

/-- Compile any `WordModule In Reg Out` to an `AigerSeq` AND simultaneously emit its
`(aigBA, wordBA, witBA)` triple for `wordAigCheckProc` (`O(|stmts|)`). -/
def buildWordAigWitness {In Reg Out : List Nat} (m : WordModule In Reg Out) :
    Except String (AigerSeq × ByteArray × ByteArray × ByteArray) := do
  let nIn := In.sum; let nReg := Reg.sum; let nOut := Out.sum
  let mut st : WitBuildState := { nAtoms := nIn + nReg + 1, ands := #[], aux := #[] }
  let nSlots := In.length + Reg.length + m.stmts.size
  let mut slotOff : Array Nat := Array.mkEmpty nSlots
  let mut slotW   : Array Nat := Array.mkEmpty nSlots
  let mut slotAux : Array Nat := Array.mkEmpty nSlots
  let mut slotLits : Array UInt32 := #[]
  let mut curBit := 1
  for w in In do
    slotOff := slotOff.push slotLits.size; slotW := slotW.push w; slotAux := slotAux.push 0
    for j in [0:w] do slotLits := slotLits.push (UInt32.ofNat (2 * (curBit + j)))
    curBit := curBit + w
  for w in Reg do
    slotOff := slotOff.push slotLits.size; slotW := slotW.push w; slotAux := slotAux.push 0
    for j in [0:w] do slotLits := slotLits.push (UInt32.ofNat (2 * (curBit + j)))
    curBit := curBit + w
  let getLit (slotLits : Array UInt32) (slotOff : Array Nat) (u j : Nat) : UInt32 :=
    slotLits.getD (slotOff.getD u 0 + j) 0
  for op in m.stmts do
    let outStart := slotLits.size
    let auxStart := st.aux.size
    let outW := op.outWidth
    match op with
    | .const w val =>
      for j in [0:w] do slotLits := slotLits.push (if val.getLsbD j then 1 else 0)
    | .not w a =>
      for j in [0:w] do slotLits := slotLits.push (getLit slotLits slotOff a j ^^^ 1)
    | .and w a b =>
      for j in [0:w] do
        let (st', r) := wbMkAnd st (getLit slotLits slotOff a j) (getLit slotLits slotOff b j)
        st := st'; slotLits := slotLits.push r
    | .or w a b =>
      for j in [0:w] do
        let (st', r) := wbMkOr st (getLit slotLits slotOff a j) (getLit slotLits slotOff b j)
        st := st'; slotLits := slotLits.push r
    | .xor w a b =>
      for j in [0:w] do
        let (st', w1, w2, r) :=
          wbMkXorAux st (getLit slotLits slotOff a j) (getLit slotLits slotOff b j)
        st := { st' with aux := (st'.aux.push w1).push w2 }
        slotLits := slotLits.push r
    | .add w a b =>
      let mut cin : UInt32 := 0
      for j in [0:w] do
        let (st', s, cout, fa) :=
          wbMkFaAux st (getLit slotLits slotOff a j) (getLit slotLits slotOff b j) cin
        st := { st' with aux := (st'.aux ++ fa).push cout }
        slotLits := slotLits.push s; cin := cout
    | .sub w a b =>
      let mut cin : UInt32 := 1
      for j in [0:w] do
        let (st', s, cout, fa) :=
          wbMkFaAux st (getLit slotLits slotOff a j) (getLit slotLits slotOff b j ^^^ 1) cin
        st := { st' with aux := (st'.aux ++ fa).push cout }
        slotLits := slotLits.push s; cin := cout
    | .mul w a b =>
      if w > 0 then
        let mut accVec : Array UInt32 := Array.mkEmpty w
        let mut aux0 : Array UInt32 := Array.mkEmpty (2 * w)
        let b0 := getLit slotLits slotOff b 0
        for j in [0:w] do
          let (st', w1, w2, r) := wbMkIteAux st b0 (getLit slotLits slotOff a j) 0
          st := st'; accVec := accVec.push r; aux0 := (aux0.push w1).push w2
        st := { st with aux := st.aux ++ accVec ++ aux0 }
        for k in [1:w] do
          let mut termVec : Array UInt32 := Array.mkEmpty w
          let mut muxAux : Array UInt32 := Array.mkEmpty (2 * w)
          let bk := getLit slotLits slotOff b k
          for j in [0:w] do
            let aj := if k ≤ j then getLit slotLits slotOff a (j - k) else 0
            let (st', w1, w2, r) := wbMkIteAux st bk aj 0
            st := st'; termVec := termVec.push r; muxAux := (muxAux.push w1).push w2
          let mut nextAcc : Array UInt32 := Array.mkEmpty w
          let mut addAux : Array UInt32 := Array.mkEmpty (8 * w)
          let mut cin : UInt32 := 0
          for j in [0:w] do
            let (st', s, cout, fa) := wbMkFaAux st (accVec.getD j 0) (termVec.getD j 0) cin
            st := st'; nextAcc := nextAcc.push s; addAux := (addAux ++ fa).push cout; cin := cout
          st := { st with aux := st.aux ++ termVec ++ muxAux ++ nextAcc ++ addAux }
          accVec := nextAcc
        for j in [0:w] do slotLits := slotLits.push (accVec.getD j 0)
    | .shl w nw a s | .lshr w nw a s | .ashr w nw a s =>
      let kind := match op with | .shl .. => 0 | .lshr .. => 1 | _ => 2
      let mut cur : Array UInt32 := (Array.range w).map fun j => getLit slotLits slotOff a j
      for p in [0:nw] do
        let sp := getLit slotLits slotOff s p
        let step := if p < 24 then 2 ^ p else w
        let mut nxt : Array UInt32 := Array.mkEmpty w
        let mut muxAux : Array UInt32 := Array.mkEmpty (2 * w)
        for j in [0:w] do
          let shLit := shiftBitLit kind w step (fun idx => cur.getD idx 0) j
          let (st', w1, w2, r) := wbMkIteAux st sp shLit (cur.getD j 0)
          st := st'; nxt := nxt.push r; muxAux := (muxAux.push w1).push w2
        st := { st with aux := st.aux ++ nxt ++ muxAux }
        cur := nxt
      for j in [0:w] do slotLits := slotLits.push (cur.getD j 0)
    | .eq w a b =>
      let mut acc : UInt32 := 1
      for j in [0:w] do
        let (st1, w1, w2, xj) :=
          wbMkXorAux st (getLit slotLits slotOff a j) (getLit slotLits slotOff b j)
        let (st2, acc') := wbMkAnd st1 acc (xj ^^^ 1)
        st := { st2 with aux := (((st2.aux.push w1).push w2).push xj).push acc' }
        acc := acc'
      slotLits := slotLits.push acc
    | .ult w a b | .slt w a b =>
      let isSlt := match op with | .slt .. => true | _ => false
      if w == 0 then slotLits := slotLits.push 0
      else
        let mut cin : UInt32 := 1
        for j in [0:w] do
          let flip := isSlt && j == w - 1
          let al := if flip then getLit slotLits slotOff a j ^^^ 1 else getLit slotLits slotOff a j
          let bl := if flip then getLit slotLits slotOff b j ^^^ 1 else getLit slotLits slotOff b j
          let (st', s, cout, fa) := wbMkFaAux st al (bl ^^^ 1) cin
          st := { st' with aux := ((st'.aux ++ fa).push s).push cout }
          cin := cout
        slotLits := slotLits.push (cin ^^^ 1)
    | .extract aw lo len a =>
      for j in [0:len] do
        slotLits := slotLits.push (if lo + j < aw then getLit slotLits slotOff a (lo + j) else 0)
    | .concat w1 w2 hi lo =>
      for j in [0:w1 + w2] do
        slotLits := slotLits.push
          (if j < w2 then getLit slotLits slotOff lo j else getLit slotLits slotOff hi (j - w2))
    | .zext aw w' a =>
      for j in [0:w'] do
        slotLits := slotLits.push (if j < aw then getLit slotLits slotOff a j else 0)
    | .sext aw w' a =>
      for j in [0:w'] do
        let l := if j < aw then getLit slotLits slotOff a j
                 else if 0 < aw then getLit slotLits slotOff a (aw - 1) else 0
        slotLits := slotLits.push l
    | .rep ew n a =>
      for _ in [0:n] do
        for k in [0:ew] do slotLits := slotLits.push (getLit slotLits slotOff a k)
    | .ite w c t f =>
      let c0 := getLit slotLits slotOff c 0
      for j in [0:w] do
        let (st', w1, w2, r) :=
          wbMkIteAux st c0 (getLit slotLits slotOff t j) (getLit slotLits slotOff f j)
        st := { st' with aux := (st'.aux.push w1).push w2 }
        slotLits := slotLits.push r
    slotOff := slotOff.push outStart; slotW := slotW.push outW; slotAux := slotAux.push auxStart
  let mut latchNext : Array UInt32 := Array.mkEmpty nReg
  for idx in [0:Reg.length] do
    let sl := m.nextRegSlots.getD idx 0
    let w := Reg.getD idx 0
    for j in [0:w] do latchNext := latchNext.push (getLit slotLits slotOff sl j)
  let mut outs : Array UInt32 := Array.mkEmpty nOut
  for idx in [0:Out.length] do
    let sl := m.outSlots.getD idx 0
    let w := Out.getD idx 0
    for j in [0:w] do outs := outs.push (getLit slotLits slotOff sl j)
  let g : AigerSeq :=
    { I := nIn, L := nReg, O := nOut, A := st.ands.size
    , latchNext := latchNext, latchReset := m.latchReset, outs := outs, ands := st.ands }
  let mut witBA :=
    ByteArray.emptyWithCapacity (16 + 12 * nSlots + 4 * slotLits.size + 4 * st.aux.size)
  witBA := pushU32LE witBA waw1Magic
  witBA := pushU32LE witBA (UInt32.ofNat nSlots)
  witBA := pushU32LE witBA (UInt32.ofNat slotLits.size)
  witBA := pushU32LE witBA (UInt32.ofNat st.aux.size)
  for s in [0:nSlots] do
    witBA := pushU32LE witBA (UInt32.ofNat (slotOff.getD s 0))
    witBA := pushU32LE witBA (UInt32.ofNat (slotW.getD s 0))
    witBA := pushU32LE witBA (UInt32.ofNat (slotAux.getD s 0))
  for l in slotLits do witBA := pushU32LE witBA l
  for l in st.aux do witBA := pushU32LE witBA l
  .ok (g, encodeWagAigBA g, encodeWordModBA m, witBA)

end

end LeanQbe.T.Examples.Quartz.Backend.WordAigNative
