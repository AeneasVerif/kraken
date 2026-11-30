/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.ArtCore
public import LeanQbe.T.Examples.Arisca.ArtSoundPoly
public import LeanQbe.T.Examples.Arisca.ArtSoundAux
public import LeanQbe.T.Examples.Arisca.ArtSound
public import LeanQbe.T.Examples.Arisca.Spec.Ctx
public import LeanQbe.T.Examples.Arisca.Spec.Header.Base
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Logic.Rules
public import LeanQbe.T.Logic.SlabChain

/-!
# Semantic Invariants & Workspace Slab Predicates (`Arisca.Spec.Sem`)

Pure definitions shared across `Parse`, `Poly`, `Driver`, and `Module` specifications:
- AIG representation (`AigArraysRep`, `AigRep`, `aigOfArrays`), C0 signal valuation `cSig`,
  target circuit property `ariscaCircuitProp`, `sp0TargetEval`, and binding invariant `BindRep`
- Monomial & polynomial evaluation (`symListAt`, `monoValL`, `termEval`, `polyEvalRange`,
  `polyEval`, `polyEvalIdxOf`), vanishing pairs (`PartnerRep`), rule store (`RulesRep`),
  expanded rule (`CurRRep`), Bloom signatures (`sigBit`, `SigOk`), and sortedness
- Aligned `SlabChain`-backed memory groups (`arrayPad`, `aigArraysMem`, `netTablesMem`,
  `gateScratchMem`, `rsMem`, `tMem`, `qMem`, `rMem`).

Zero `Src.*` imports, zero `Proof.*` imports, zero `: Spec` contracts.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Spec

open LeanQbe.T
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Spec.Header

/-! ## 1. Constants, AIG Representation & Signal Valuation (`cSig`) -/

@[expose] def cNone32 : BitVec 32 := 0xFFFFFFFF#32
@[expose] def arAccept64 : BitVec 64 := 20#64
@[expose] def arReject64 : BitVec 64 := 0#64
@[expose] def arArtMagic32 : BitVec 32 := 0x31545241#32
@[expose] def arTTMaxAnd : Nat := 64
@[expose] def arTTStk : Nat := 160
@[expose] def arRMaxF : Nat := 24
@[expose] def arWRatio : Nat := 12

/-- Byte list converted to `List Nat` matching `ArtCore.parseAig`. -/
@[expose] def toNatBytes (bs : List UInt8) : List Nat := bs.map UInt8.toNat

/-- Low 32-bit literal unpacked from a packed AoS `u64` gate word. -/
@[expose] def aigLo32 (entry : BitVec 64) : BitVec 32 := entry.setWidth 32

/-- High 32-bit literal unpacked from a packed AoS `u64` gate word. -/
@[expose] def aigHi32 (entry : BitVec 64) : BitVec 32 := (entry >>> 32).setWidth 32

/-- Partial AIG array correspondence before `arisca_check_aig`'s runtime well-formedness checks. -/
structure AigArraysRep (g : Aig) (aig : List (BitVec 64)) (olit : List (BitVec 32)) : Prop where
  aig_len : aig.length = g.I + 1 + g.ands.length
  olit_len : olit.length = g.outs.length
  ands_eq : ∀ j, j < g.ands.length →
    let entry := aig.getD (g.I + 1 + j) 0#64
    let lo := (aigLo32 entry).toNat
    let hi := (aigHi32 entry).toNat
    let p := g.ands.getD j (0, 0)
    (lo = p.1 ∧ hi = p.2) ∨ (lo = p.2 ∧ hi = p.1)
  olit_eq : ∀ j, j < g.outs.length → (olit.getD j 0#32).toNat = g.outs.getD j 0

/-- Soundness invariant linking parsed `Aig` to C0's `(aig, olit)` arrays. -/
structure AigRep (g : Aig) (aig : List (BitVec 64)) (olit : List (BitVec 32)) : Prop where
  i_le_m : g.I ≤ g.M
  m_eq : g.M = g.I + g.ands.length
  aig_len : aig.length = g.I + 1 + g.ands.length
  olit_len : olit.length = g.outs.length
  ands_eq : ∀ j, j < g.ands.length →
    let entry := aig.getD (g.I + 1 + j) 0#64
    let lo := (aigLo32 entry).toNat
    let hi := (aigHi32 entry).toNat
    let p := g.ands.getD j (0, 0)
    (lo = p.1 ∧ hi = p.2) ∨ (lo = p.2 ∧ hi = p.1)
  olit_eq : ∀ j, j < g.outs.length → (olit.getD j 0#32).toNat = g.outs.getD j 0
  ands_wf : ∀ j, j < g.ands.length →
    (g.ands.getD j (0, 0)).1 / 2 < g.I + 1 + j ∧ (g.ands.getD j (0, 0)).2 / 2 < g.I + 1 + j
  outs_wf : ∀ j, j < g.outs.length → g.outs.getD j 0 / 2 ≤ g.M

/-- Construct an `Aig` directly from C0's `aig` (`u64`) and `olit` (`u32`) arrays (`M`, `I`). -/
@[expose] def aigOfArrays (M I : Nat) (aig : List (BitVec 64)) (olit : List (BitVec 32)) : Aig :=
  ⟨M, I, olit.map BitVec.toNat,
    (aig.drop (I + 1)).map (fun e => ((aigLo32 e).toNat, (aigHi32 e).toNat))⟩

/-- C0 polynomial signal assignment induced by AIG input valuation `ρ` and `bind` array. -/
@[expose] def cSig (g : Aig) (ρ : Nat → Bool) (bindArr : List (BitVec 32)) (x : Nat) : Bool :=
  g.litVal ρ (bindArr.getD (x / 2) 0#32).toNat ^^ (x % 2 == 1)

/-- Specification checked by ARiSCA v1.5 for circuit `g`:
- `spec = 0` / `1`: unsigned / signed multiplier (`outWord = inWord * inWord mod 2^O`)
- `spec = 2`: `w`-bit miter (`SPEC_MITER`, `O = 2*w`, `1 ≤ w ≤ 128`,
  `W(outA) ≡ W(outB) mod 2^w`). -/
@[expose] def ariscaCircuitProp (spec : BitVec 32) (g : Aig) : Prop :=
  if spec = 2#32 then
    g.outs.length % 2 = 0 ∧ 2 ≤ g.outs.length ∧ g.outs.length ≤ 256 ∧
      ∀ ρ : Nat → Bool,
        BitVec.ofNat (g.outs.length / 2) (outSlice g ρ 0 (g.outs.length / 2)) =
          BitVec.ofNat (g.outs.length / 2)
            (outSlice g ρ (g.outs.length / 2) (g.outs.length / 2))
  else
    (spec = 0#32 ∨ spec = 1#32) ∧
    ∀ ρ : Nat → Bool,
      BitVec.ofNat g.outs.length (outWord g ρ) =
        BitVec.ofInt g.outs.length (inWord (decide (spec = 1#32)) (g.I / 2) ρ 0) *
          BitVec.ofInt g.outs.length (inWord (decide (spec = 1#32)) (g.I / 2) ρ (g.I / 2))

/-- Target polynomial value `SP0` evaluated under valuation `cSig g ρ bindArr` (`mod 2^w`). -/
@[expose] def sp0TargetEval (spec : BitVec 32) (w : Nat) (g : Aig) (ρ : Nat → Bool) : BitVec w :=
  if spec = 2#32 then
    BitVec.ofNat w (outSlice g ρ 0 w) - BitVec.ofNat w (outSlice g ρ w w)
  else
    BitVec.ofNat w (outWord g ρ) -
      BitVec.ofInt w (inWord (decide (spec = 1#32)) (g.I / 2) ρ 0) *
        BitVec.ofInt w (inWord (decide (spec = 1#32)) (g.I / 2) ρ (g.I / 2))

/-- Soundness invariant on C0's `bind`, `in_net`, and `out_ref` tables. -/
structure BindRep (s : ArCtxState) (g : Aig)
    (bindArr inNetArr outRefArr : List (BitVec 32)) : Prop where
  nets_le : s.n_nets.toNat ≤ 0x3FFFFFFF
  bind_len : s.n_nets.toNat ≤ bindArr.length
  bind_bound : ∀ v < s.n_nets.toNat, bindArr.getD v 0#32 ≠ cNone32 →
    (bindArr.getD v 0#32).toNat ≤ 2 * g.M + 1
  spec_bd : s.spec = 0#32 ∨ s.spec = 1#32 ∨ s.spec = 2#32
  in_len : s.n_in.toNat ≤ inNetArr.length
  in_eq : s.n_in.toNat = g.I
  i_even : s.spec ≠ 2#32 → g.I % 2 = 0 ∧ 2 ≤ g.I
  in_ok : ∀ i < s.n_in.toNat,
    (s.spec = 2#32 ∧ inNetArr.getD i 0#32 = cNone32) ∨
    ((inNetArr.getD i 0#32).toNat < s.n_nets.toNat ∧
     (bindArr.getD (inNetArr.getD i 0#32).toNat 0#32).toNat = 2 * (i + 1))
  out_len : s.n_out.toNat ≤ outRefArr.length
  out_eq : s.n_out.toNat = g.outs.length
  out_even : s.spec = 2#32 → g.outs.length % 2 = 0
  out_bounds : 1 ≤ s.modW ∧ s.modW ≤ 128
  out_ok : ∀ j < s.n_out.toNat,
    (s.spec = 2#32 ∧ outRefArr.getD j 0#32 = cNone32 ∧ g.outs.getD j 0 ≤ 1) ∨
    (((outRefArr.getD j 0#32) >>> 1).toNat < s.n_nets.toNat ∧
     let b := bindArr.getD ((outRefArr.getD j 0#32) >>> 1).toNat 0#32
     b ≠ cNone32 ∧ (b ^^^ ((outRefArr.getD j 0#32) &&& 1#32)).toNat = g.outs.getD j 0)

/-! ## 2. Monomials, Polynomials, Vanishing Pairs & Rules -/

/-- List of C0 symbols stored in `pool` at monomial offset `off` (`pool[off]` = length). -/
@[expose] def symListAt (pool : List (BitVec 32)) (off : Nat) : List Nat :=
  let len := (pool.getD off 0#32).toNat
  (List.range len).map (fun i => (pool.getD (off + 1 + i) 0#32).toNat)

/-- Boolean product of a list of C0 signal variables under valuation `σ`. -/
@[expose] def monoValL (σ : Nat → Bool) : List Nat → Bool
  | [] => true
  | s :: rest => σ s && monoValL σ rest

/-- BitVec `nOut` evaluation of term `i` in SoA polynomial `(pool, mOff, cl, ch)`. -/
@[expose] def termEval (nOut : Nat) (σ : Nat → Bool) (pool mOff : List (BitVec 32))
    (cl ch : List (BitVec 64)) (i : Nat) : BitVec nOut :=
  if monoValL σ (symListAt pool (mOff.getD i 0#32).toNat) then
    coeff128 nOut (cl.getD i 0#64) (ch.getD i 0#64)
  else 0#nOut

/-- Sum of `termEval` over indices `lo .. lo + n - 1` modulo `2 ^ nOut`. -/
@[expose] def polyEvalRange (nOut : Nat) (σ : Nat → Bool) (pool mOff : List (BitVec 32))
    (cl ch : List (BitVec 64)) (lo n : Nat) : BitVec nOut :=
  (List.range n).foldl (fun acc k => acc + termEval nOut σ pool mOff cl ch (lo + k)) 0#nOut

/-- Sum of `termEval` over indices `0 .. n - 1`. -/
@[expose] def polyEval (nOut : Nat) (σ : Nat → Bool) (pool mOff : List (BitVec 32))
    (cl ch : List (BitVec 64)) (n : Nat) : BitVec nOut :=
  polyEvalRange nOut σ pool mOff cl ch 0 n

/-- Sum of `termEval` over indirect index table `ix[lo .. lo + n - 1]`. -/
@[expose] def polyEvalIdxOf (nOut : Nat) (σ : Nat → Bool) (pool mOff : List (BitVec 32))
    (cl ch : List (BitVec 64)) (ix : List (BitVec 32)) (lo n : Nat) : BitVec nOut :=
  (List.range n).foldl
    (fun acc k => acc + termEval nOut σ pool mOff cl ch (ix.getD (lo + k) 0#32).toNat) 0#nOut

/-- Well-formedness of a monomial slice `pool[off .. off + pool[off]]`. -/
@[expose] def MonoSliceOk (pool : List (BitVec 32)) (off bound : Nat) : Prop :=
  off < bound ∧ off + 1 + (pool.getD off 0#32).toNat ≤ bound

/-- Soundness invariant on C0 HA vanishing pairs (`partner`). -/
@[expose] def PartnerRep (σ : Nat → Bool) (nNets : Nat) (partnerArr : List (BitVec 32)) : Prop :=
  nNets ≤ partnerArr.length ∧
  ∀ v < nNets, partnerArr.getD v 0#32 ≠ cNone32 →
    let p := (partnerArr.getD v 0#32).toNat
    p < nNets ∧ ¬ (σ (2 * v) = true ∧ σ (2 * p) = true)

/-- Soundness invariant on C0 stored gate/cone rules (`rs_m`, `rs_l`, `rs_h`, `rs_pool`). -/
@[expose] def RulesRep (nOut : Nat) (σ : Nat → Bool) (s : ArCtxState)
    (ruleOff ruleN rsM : List (BitVec 32)) (rsL rsH : List (BitVec 64))
    (rsPool : List (BitVec 32)) : Prop :=
  s.n_nets.toNat ≤ ruleOff.length ∧ s.n_nets.toNat ≤ ruleN.length ∧
  s.rs_n.toNat ≤ s.rs_cap.toNat ∧ s.rs_ptop.toNat ≤ s.rs_pcap.toNat ∧
  s.rs_cap.toNat ≤ rsM.length ∧ s.rs_cap.toNat ≤ rsL.length ∧ s.rs_cap.toNat ≤ rsH.length ∧
  s.rs_pcap.toNat ≤ rsPool.length ∧
  (∀ i < s.rs_n.toNat, MonoSliceOk rsPool (rsM.getD i 0#32).toNat s.rs_ptop.toNat) ∧
  (∀ v < s.n_nets.toNat, ruleN.getD v 0#32 ≠ cNone32 →
    let off := (ruleOff.getD v 0#32).toNat
    let cnt := (ruleN.getD v 0#32).toNat
    off + cnt ≤ s.rs_n.toNat ∧
    bv nOut (σ (2 * v)) = polyEvalRange nOut σ rsPool rsM rsL rsH off cnt)

/-- Soundness invariant on C0 expanded replacement polynomial `cur_r*` for target symbol `sym`. -/
@[expose] def CurRRep (nOut : Nat) (σ : Nat → Bool) (curNr : Nat) (sym : Nat)
    (curRm : List (BitVec 32)) (curRl curRh : List (BitVec 64))
    (curRp : List (BitVec 32)) : Prop :=
  curNr ≤ curRm.length ∧ curNr ≤ curRl.length ∧ curNr ≤ curRh.length ∧
  (∀ i < curNr, MonoSliceOk curRp (curRm.getD i 0#32).toNat curRp.length) ∧
  bv nOut (σ sym) = polyEval nOut σ curRp curRm curRl curRh curNr

/-- 64-bit Bloom signature bit matching `ar_sigbit(sym)` in `Src/Poly.lean`. -/
@[expose] def sigBit (sym : BitVec 32) : BitVec 64 :=
  1#64 <<< (((sym * 0x9E3779B1#32) >>> 26).toNat)

/-- Strict ascending variable ordering on the monomial slice `pool[off .. off + pool[off]]`. -/
@[expose] def MonoSorted (pool : List (BitVec 32)) (off : Nat) : Prop :=
  (symListAt pool off).Pairwise (· < ·)

/-- Bloom signature soundness invariant for `n` polynomial terms `(pool, tm, ts)`. -/
@[expose] def SigOk (pool tm : List (BitVec 32)) (ts : List (BitVec 64)) (n : Nat) : Prop :=
  ∀ i < n, ∀ x ∈ symListAt pool (tm.getD i 0#32).toNat,
    (ts.getD i 0#64 &&& sigBit (BitVec.ofNat 32 x)) ≠ 0#64

/-- All `rs_n` stored monomials in `rs_pool[rs_m[i]]` are strictly sorted. -/
@[expose] def RulesSorted (rsPool rsM : List (BitVec 32)) (n : Nat) : Prop :=
  ∀ i < n, MonoSorted rsPool (rsM.getD i 0#32).toNat

/-! ## 3. Aligned Workspace Slab Groups -/

/-- `array ty ptr xs` followed by `align8`-rounding to `align8 (ty.bytes * xs.length)`. -/
@[expose] def arrayPad (ty : Ty) (ptr : BitVec 64) (xs : List (Val ty)) : Mem 64 → Prop :=
  (SlabSeg.ofArrayAlign8 ty xs (ty.bytes * xs.length) rfl).pred ptr

/-- Allocated AIG arrays (`aig`, `olit`). -/
@[expose] def aigArraysMem (s : ArCtxState) (aig : List (BitVec 64)) (olit : List (BitVec 32)) :
    Mem 64 → Prop :=
  array64 s.aig aig ⋆
  arrayPad i32 s.olit olit

/-- ART network & binding tables (`bind`, `rule_off`, `rule_n`, `partner`, `flipped`, `in_net`,
`out_ref`). -/
@[expose] def netTablesMem (s : ArCtxState) (bindArr ruleOff ruleN partnerArr : List (BitVec 32))
    (flippedArr : List (BitVec 8)) (inNetArr outRefArr : List (BitVec 32)) : Mem 64 → Prop :=
  arrayPad i32 s.bind bindArr ⋆
  arrayPad i32 s.rule_off ruleOff ⋆
  arrayPad i32 s.rule_n ruleN ⋆
  arrayPad i32 s.partner partnerArr ⋆
  arrayPad i8 s.flipped flippedArr ⋆
  arrayPad i32 s.in_net inNetArr ⋆
  arrayPad i32 s.out_ref outRefArr

/-- Gate-validation scratch arrays (`stk_n`, `stk_p`, `memo_n`, `memo_v`, `dense`, `gsy`, `gcl`,
`gch`). -/
@[expose] def gateScratchMem (s : ArCtxState) (stkN stkP memoN : List (BitVec 32))
    (memoV dense : List (BitVec 64)) (gsy : List (BitVec 32))
    (gcl gch : List (BitVec 64)) : Mem 64 → Prop :=
  arrayPad i32 s.stk_n stkN ⋆
  arrayPad i32 s.stk_p stkP ⋆
  arrayPad i32 s.memo_n memoN ⋆
  array64 s.memo_v memoV ⋆
  array64 s.dense dense ⋆
  arrayPad i32 s.gsy gsy ⋆
  array64 s.gcl gcl ⋆
  array64 s.gch gch

/-- Dynamic rule-store arrays (`rs_m`, `rs_l`, `rs_h`, `rs_pool`). -/
@[expose] def rsMem (s : ArCtxState) (rsM : List (BitVec 32)) (rsL rsH : List (BitVec 64))
    (rsPool : List (BitVec 32)) : Mem 64 → Prop :=
  arrayPad i32 s.rs_m rsM ⋆
  array64 s.rs_l rsL ⋆
  array64 s.rs_h rsH ⋆
  arrayPad i32 s.rs_pool rsPool

/-- Dynamic target-polynomial ping-pong arrays (`tm[0..1]`, `ts/tl/th[0..1]`, `pool[0..1]`). -/
@[expose] def tMem (s : ArCtxState) (tm0 tm1 : List (BitVec 32))
    (ts0 tl0 th0 ts1 tl1 th1 : List (BitVec 64))
    (pool0 pool1 : List (BitVec 32)) : Mem 64 → Prop :=
  arrayPad i32 (s.tm.getD 0 0#64) tm0 ⋆
  array64 (s.ts.getD 0 0#64) ts0 ⋆
  array64 (s.tl.getD 0 0#64) tl0 ⋆
  array64 (s.th.getD 0 0#64) th0 ⋆
  arrayPad i32 (s.tm.getD 1 0#64) tm1 ⋆
  array64 (s.ts.getD 1 0#64) ts1 ⋆
  array64 (s.tl.getD 1 0#64) tl1 ⋆
  array64 (s.th.getD 1 0#64) th1 ⋆
  arrayPad i32 (s.pool.getD 0 0#64) pool0 ⋆
  arrayPad i32 (s.pool.getD 1 0#64) pool1

/-- Dynamic merge/substitution scratch arrays (`qm..vq_skip`). -/
@[expose] def qMem (s : ArCtxState) (qm : List (BitVec 32)) (qs ql qh : List (BitVec 64))
    (ix ix2 bx vqOff vq : List (BitVec 32)) (vqSkip : List (BitVec 8)) : Mem 64 → Prop :=
  arrayPad i32 s.qm qm ⋆
  array64 s.qs qs ⋆
  array64 s.ql ql ⋆
  array64 s.qh qh ⋆
  arrayPad i32 s.ix ix ⋆
  arrayPad i32 s.ix2 ix2 ⋆
  arrayPad i32 s.bx bx ⋆
  arrayPad i32 s.vq_off vqOff ⋆
  arrayPad i32 s.vq vq ⋆
  arrayPad i8 s.vq_skip vqSkip

/-- Dynamic `FLIP`-expansion scratch arrays (`rm`, `rl`, `rh`, `rm2`, `rl2`, `rh2`, `rpool`). -/
@[expose] def rMem (s : ArCtxState) (rm : List (BitVec 32)) (rl rh : List (BitVec 64))
    (rm2 : List (BitVec 32)) (rl2 rh2 : List (BitVec 64))
    (rpool : List (BitVec 32)) : Mem 64 → Prop :=
  arrayPad i32 s.rm rm ⋆
  array64 s.rl rl ⋆
  array64 s.rh rh ⋆
  arrayPad i32 s.rm2 rm2 ⋆
  array64 s.rl2 rl2 ⋆
  array64 s.rh2 rh2 ⋆
  arrayPad i32 s.rpool rpool

end LeanQbe.T.Examples.Arisca.Spec

end
