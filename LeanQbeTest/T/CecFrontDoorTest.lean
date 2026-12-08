/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Flat
import LeanQbe.T.Module
import LeanQbe.T.FlatInterp
import LeanQbe.T.Examples.Bitblast.Src.Aig
import LeanQbe.T.Examples.Bitblast.Src.Tseitin
import LeanQbe.T.Examples.Kissat.Src.Full
import LeanQbe.T.Examples.Cec.Ref.Miter
import LeanQbe.T.Examples.Cec.Ref.Wire
import LeanQbe.T.Examples.Bitblast.Ref.Aig
import LeanQbe.T.Examples.Cec.Seq.Model
import LeanQbe.T.Examples.Cec.Seq.Aiger
import LeanQbe.T.Examples.Cec.Seq.AigerMiter
import LeanQbe.T.Examples.Cec.Src.Module
import LeanQbe.T.Examples.Cec.FrontDoor.Src.Header
import LeanQbe.T.Examples.Cec.FrontDoor.Src.Module
import LeanQbe.T.Examples.Cec.FrontDoor.Spec.Header
import LeanQbe.T.Examples.Cec.FrontDoor.Spec.Inv
import LeanQbe.T.Examples.Cec.FrontDoor.Spec.StepMiter
import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.Full
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Flat
meta import LeanQbe.T.Module
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.Examples.Bitblast.Src.Aig
meta import LeanQbe.T.Examples.Bitblast.Src.Tseitin
meta import LeanQbe.T.Examples.Kissat.Src.Full
meta import LeanQbe.T.Examples.Cec.Ref.Wire
meta import LeanQbe.T.Examples.Cec.Seq.Aiger
meta import LeanQbe.T.Examples.Cec.Seq.AigerMiter
meta import LeanQbe.T.Examples.Cec.Src.Module
meta import LeanQbe.T.Examples.Cec.FrontDoor.Src.Header
meta import LeanQbe.T.Examples.Cec.FrontDoor.Src.Module

/-!
# General-Purpose Verified AIGER Front-Door Runtime & Regression Tests (`CecFrontDoorTest`)

Tests `cecFrontDoorReducerModule` (`externs := []`, zero Kissat/Kitten deps) and
`cecFrontDoorPairModule` linked with `cecCoreFns` via `interpModule`:
1. Linked module acyclicity, `<= 6` args, and `Fn.Wf` checks.
2. Exact byte-for-byte match between `cec_build_aiger_step_miter` and pure `encodeCecProbOf`
   on combinational (`L = 0`) and sequential latched (`L > 0` with `RMAP1`) pairs.
3. End-to-end `cec_check_aiger_pair` returning `20` on combinational and sequential latched pairs,
   `10` on non-equivalent pairs with CEX hints, and `0` on malformed/negative inputs.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.CecFrontDoorTest

open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Src.Module
open LeanQbe.T.Examples.Cec.FrontDoor.Src
open LeanQbe.T.Examples.Cec.FrontDoor.Src.Module
open LeanQbe.T.Examples.Cec.FrontDoor.Spec
open LeanQbe.T.Examples.Cec.FrontDoor.Proofs.Full

/-! ## 1. Linked Module & Reducer Isolation Checks -/

private def linkedFrontDoorModule : Module where
  fns := kissatModule.fns ++ Aig.fns ++ Tseitin.fns ++ cecCoreFns ++ cecFrontDoorPairFns
  externs := []
  exits := []

#guard cecFrontDoorReducerModule.externs.isEmpty
#guard cecFrontDoorReducerModule.checkAcyclic == true
#guard cecFrontDoorReducerModule.fns.all (fun f => f.as.length <= 6)
#guard linkedFrontDoorModule.checkAcyclic == true
#guard linkedFrontDoorModule.exits.isEmpty
#guard (linkedFrontDoorModule.fns.map Fn.name).eraseDups.length ==
  linkedFrontDoorModule.fns.length

private theorem reducerWfCheck : ∀ f ∈ cecFrontDoorReducerModule.fns, Fn.Wf f :=
  cecFrontDoorReducerFns_wf

/-! ## 2. Pure AIGER / `RMAP1` / `CEH2` Wire Builders & Harness -/

private def u32BytesLE (w : Nat) : List UInt8 :=
  [ UInt8.ofNat (w % 256)
  , UInt8.ofNat ((w / 256) % 256)
  , UInt8.ofNat ((w / 65536) % 256)
  , UInt8.ofNat ((w / 16777216) % 256) ]

private def u64BytesLE (w : Nat) : List UInt8 :=
  u32BytesLE (w % 2 ^ 32) ++ u32BytesLE (w / 2 ^ 32)

private def encWords (ws : List Nat) : List UInt8 :=
  ws.flatMap u32BytesLE

private def ascii (cs : List Char) : List UInt8 :=
  cs.map fun c => UInt8.ofNat c.toNat

private def varintLE (n : Nat) : List UInt8 :=
  if n < 128 then [UInt8.ofNat n]
  else [UInt8.ofNat ((n % 128) + 128), UInt8.ofNat (n / 128)]

private def mkRMap1 (entries : List Nat) (piConsts : List (Nat × Nat)) : List UInt8 :=
  encWords ([0x31504D52, 1, entries.length, piConsts.length] ++ entries ++
    piConsts.flatMap (fun c => [c.1, c.2]))

private def mkCeh2Hints (ops : List (Nat × List Nat)) : List UInt8 :=
  encWords [0x32484543, ops.length] ++
    ops.flatMap (fun op => encWords ([op.1, 4 * op.2.length] ++ op.2))

private def readRange (m : Mem 64) (p : BitVec 64) (len : Nat) : List UInt8 :=
  (List.range len).map fun i => m.getD (p + BitVec.ofNat 64 i) 0

private def setupFrontDoorMem (aig0Bs aig1Bs rmapBs hintsBs : List UInt8)
    (workCap : Nat) (workPtr : BitVec 64 := 0x10000#64) :
    Mem 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  let descPtr : BitVec 64 := 0x1000#64
  let aig0Ptr : BitVec 64 := 0x2000#64
  let aig1Ptr : BitVec 64 := 0x4000#64
  let rmapPtr : BitVec 64 := 0x6000#64
  let hintsPtr : BitVec 64 := 0x8000#64
  let rPtrArg : BitVec 64 := if rmapBs.isEmpty then 0#64 else rmapPtr
  let hPtrArg : BitVec 64 := if hintsBs.isEmpty then 0#64 else hintsPtr
  let descBytes : List UInt8 :=
    [ aig0Ptr.toNat, aig0Bs.length, aig1Ptr.toNat, aig1Bs.length
    , rPtrArg.toNat, rmapBs.length, workPtr.toNat, workCap ].flatMap u64BytesLE
  let g0 := aig0Ptr.toNat - (descPtr.toNat + descBytes.length)
  let g1 := aig1Ptr.toNat - (aig0Ptr.toNat + aig0Bs.length)
  let g2 := rmapPtr.toNat - (aig1Ptr.toNat + aig1Bs.length)
  let g3 := hintsPtr.toNat - (rmapPtr.toNat + rmapBs.length)
  let g4 := workPtr.toNat - (hintsPtr.toNat + hintsBs.length)
  let img := descBytes ++ List.replicate g0 0 ++ aig0Bs ++
    List.replicate g1 0 ++ aig1Bs ++ List.replicate g2 0 ++ rmapBs ++
    List.replicate g3 0 ++ hintsBs ++ List.replicate g4 0 ++ List.replicate workCap 0
  (img.At descPtr, descPtr, hPtrArg, workPtr)

private def runReducer (aig0Bs aig1Bs rmapBs : List UInt8) (workCap : Nat := 16384)
    (workPtr : BitVec 64 := 0x10000#64) (fuel : Nat := 500000) :
    Option (BitVec 64 × List UInt8) :=
  let (m0, descPtr, _, _) := setupFrontDoorMem aig0Bs aig1Bs rmapBs [] workCap workPtr
  match interpModule cecFrontDoorReducerModule fuel "cec_build_aiger_step_miter"
      [i64] [i64] (descPtr, ()) m0 with
  | .ok (len, ()) m1 => some (len, readRange m1 workPtr len.toNat)
  | _ => none

private def runPairCheck (aig0Bs aig1Bs rmapBs hintsBs : List UInt8)
    (workCap : Nat := 16384) (workPtr : BitVec 64 := 0x10000#64)
    (fuel : Nat := 2000000) : Option (BitVec 64) :=
  let (m0, descPtr, hPtrArg, _) := setupFrontDoorMem aig0Bs aig1Bs rmapBs hintsBs workCap workPtr
  match interpModule linkedFrontDoorModule fuel "cec_check_aiger_pair"
      [i64, i64, i64] [i64] (descPtr, hPtrArg, BitVec.ofNat 64 hintsBs.length, ()) m0 with
  | .ok (r, ()) _ => some r
  | _ => none

/-! ## 3. Fixtures: Combinational (`L = 0`), Sequential Latched (`L > 0`), Non-Equiv & Negatives -/

-- Combinational gold: x & x (M=2, I=1, L=0, O=1, A=1)
private def combGold : List UInt8 :=
  ascii ['a','i','g',' ','2',' ','1',' ','0',' ','1',' ','1','\n','4','\n'] ++
    varintLE 2 ++ varintLE 0

-- Combinational impl: x (M=1, I=1, L=0, O=1, A=0)
private def combImpl : List UInt8 :=
  ascii ['a','i','g',' ','1',' ','1',' ','0',' ','1',' ','0','\n','2','\n']

private def combExpectedCec2 : Option (List UInt8) := do
  let g0 ← parseAigerSeq combGold
  let g1 ← parseAigerSeq combImpl
  let rm ← parseRMap [] g0.I g0.L g1.L
  let p ← buildStepMiterProb g0 g1 rm
  some (encodeCecProbOf p)

#guard
  match runReducer combGold combImpl [], combExpectedCec2 with
  | some (len, bs), some exp => len.toNat == exp.length && bs == exp
  | _, _ => false

#guard runPairCheck combGold combImpl [] [] == some 20#64

-- Sequential gold (M=5, I=2, L=2, O=1, A=1):
-- latch0: nxt = g0 & c (10), rst = 0; latch1: nxt = !g0 (7), rst = 1; out = g0 & c (10)
private def seqGold : List UInt8 :=
  ascii ['a','i','g',' ','5',' ','2',' ','2',' ','1',' ','1','\n',
         '1','0',' ','0','\n','7',' ','1','\n','1','0','\n'] ++
    varintLE 4 ++ varintLE 2

-- Sequential impl (M=5, I=2, L=3, O=1, A=0):
-- latch0 (i0 = !g0): nxt = i0 (6), rst = 1
-- latch1 (i1 = const 1): nxt = 1, rst = 1
-- latch2 (i2 = free): nxt = !i2 (11), rst = undef (10)
-- out = !i0 (7)
private def seqImpl : List UInt8 :=
  ascii ['a','i','g',' ','5',' ','2',' ','3',' ','1',' ','0','\n',
         '6',' ','1','\n','1',' ','1','\n','1','1',' ','1','0','\n','7','\n']

-- RMAP1: i0 -> goldBit 0 inv=true (1), i1 -> CONST1 (0xFFFFFFFD), i2 -> FREE (0xFFFFFFFF),
-- piConsts: [(1, 1)]
private def seqRmap : List UInt8 :=
  mkRMap1 [1, 0xFFFFFFFD, 0xFFFFFFFF] [(1, 1)]

private def seqExpectedCec2 : Option (List UInt8) := do
  let g0 ← parseAigerSeq seqGold
  let g1 ← parseAigerSeq seqImpl
  let rm ← parseRMap seqRmap g0.I g0.L g1.L
  let p ← buildStepMiterProb g0 g1 rm
  some (encodeCecProbOf p)

#guard
  match runReducer seqGold seqImpl seqRmap, seqExpectedCec2 with
  | some (len, bs), some exp => len.toNat == exp.length && bs == exp
  | _, _ => false

#guard runPairCheck seqGold seqImpl seqRmap [] == some 20#64

-- Non-equivalent combinational pair (x & y vs !(x & y)) with CEX hints (x=0, y=0) -> 10#64
private def neGold : List UInt8 :=
  ascii ['a','i','g',' ','3',' ','2',' ','0',' ','1',' ','1','\n','6','\n'] ++
    varintLE 2 ++ varintLE 2

private def neImpl : List UInt8 :=
  ascii ['a','i','g',' ','3',' ','2',' ','0',' ','1',' ','1','\n','7','\n'] ++
    varintLE 2 ++ varintLE 2

private def neCexHints : List UInt8 :=
  mkCeh2Hints [(5, [1, 0])]

#guard runPairCheck neGold neImpl [] neCexHints == some 10#64

-- Negative / malformed input rejection tests -> 0#64
private def badRmapMagic : List UInt8 :=
  encWords [0xDEADBEEF, 1, 0, 0]

private def badHeaderMismatchI : List UInt8 :=
  ascii ['a','i','g',' ','2',' ','2',' ','0',' ','1',' ','0','\n','2','\n']

private def badVarintGate : List UInt8 :=
  ascii ['a','i','g',' ','2',' ','1',' ','0',' ','1',' ','1','\n','4','\n'] ++
    varintLE 0 ++ varintLE 0

private def badLatchReset : List UInt8 :=
  ascii ['a','i','g',' ','2',' ','1',' ','1',' ','1',' ','0','\n','2',' ','9','\n','4','\n']

#guard runPairCheck combGold combImpl badRmapMagic [] == some 0#64
#guard runPairCheck combGold badHeaderMismatchI [] [] == some 0#64
#guard runPairCheck badVarintGate combImpl [] [] == some 0#64
#guard runPairCheck badLatchReset seqImpl seqRmap [] == some 0#64
#guard runPairCheck seqGold seqImpl [] [] == some 0#64
#guard runPairCheck combGold combImpl [] [] (workCap := 200) == some 0#64
#guard runPairCheck combGold combImpl [] [] (workPtr := 0x10004#64) == some 0#64

/-! ## 4. Non-Vacuous End-to-End `TraceEquiv` Instantiations & Axiom Checks -/

private def combGoldG : AigerSeq :=
  { I := 1, L := 0, O := 1, A := 1
    latchNext := #[], latchReset := #[], outs := #[4], ands := #[(2, 2)] }

private def combImplG : AigerSeq :=
  { I := 1, L := 0, O := 1, A := 0
    latchNext := #[], latchReset := #[], outs := #[2], ands := #[] }

private def combRm : RMap := { entries := #[], piConsts := [] }

private def combProb : CecProb :=
  { orig := { A := 1, nodes := #[(2, 2)] }, outs := [(4, 2)] }

private def decFuel : Nat → List UInt8 → Nat → Nat → Nat → Option (UInt32 × Nat)
  | 0, _, _, _, _ => none
  | k + 1, bs, pos, v, nd =>
    if h : pos < bs.length then
      let c := bs[pos].toNat
      if 48 ≤ c && c ≤ 57 then
        let v' := v * 10 + (c - 48)
        let nd' := nd + 1
        if 10 < nd' || 0xFFFFFFFF < v' then none
        else decFuel k bs (pos + 1) v' nd'
      else if nd == 0 then none else some (UInt32.ofNat v, pos)
    else if nd == 0 then none else some (UInt32.ofNat v, pos)

private theorem decFuel_eq (k : Nat) (bs : List UInt8) (pos v nd : Nat)
    (hk : bs.length - pos < k) :
    parseDecAux bs pos v nd = decFuel k bs pos v nd := by
  induction k generalizing pos v nd with
  | zero => omega
  | succ k ih =>
    rw [parseDecAux_step, decFuel]
    by_cases h1 : pos < bs.length
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : (48 ≤ bs[pos].toNat && bs[pos].toNat ≤ 57) = true
      · simp only [h2, ↓reduceIte]
        by_cases h3 : (10 < nd + 1 || 0xFFFFFFFF < v * 10 + (bs[pos].toNat - 48)) = true
        · simp [h3]
        · simp only [Bool.not_eq_true] at h3
          simp only [h3, Bool.false_eq_true, ↓reduceIte]
          exact ih _ _ _ (by omega)
      · simp only [Bool.not_eq_true] at h2
        simp [h2]
    · simp [h1]

private def varintFuel : Nat → List UInt8 → Nat → Nat → Nat → Option (UInt32 × Nat)
  | 0, _, _, _, _ => none
  | k + 1, bs, pos, x, i =>
    if i < 5 then
      if h : pos < bs.length then
        let c := bs[pos].toNat
        let x' := x ||| ((c &&& 0x7F) <<< (7 * i))
        if (c &&& 0x80) == 0 then
          if 0xFFFFFFFF < x' then none else some (UInt32.ofNat x', pos + 1)
        else varintFuel k bs (pos + 1) x' (i + 1)
      else none
    else none

private theorem varintFuel_eq (k : Nat) (bs : List UInt8) (pos x i : Nat) (hk : 5 - i < k) :
    parseVarintAux bs pos x i = varintFuel k bs pos x i := by
  induction k generalizing pos x i with
  | zero => omega
  | succ k ih =>
    rw [parseVarintAux_step, varintFuel]
    by_cases h1 : i < 5
    · simp only [h1, ↓reduceIte]
      by_cases h2 : pos < bs.length
      · simp only [h2, ↓reduceDIte]
        by_cases h3 : ((bs[pos].toNat &&& 0x80) == 0) = true
        · simp [h3]
        · simp only [Bool.not_eq_true] at h3
          simp only [h3, Bool.false_eq_true, ↓reduceIte]
          exact ih _ _ _ (by omega)
      · simp [h2]
    · simp [h1]

private def latchesFuel (k : Nat) (bs : List UInt8) (I M total idx pos : Nat)
    (accNxt : Array UInt32) (accRst : Array LatchReset) :
    Option (Array UInt32 × Array LatchReset × Nat) :=
  match k with
  | 0 => none
  | k + 1 =>
    if idx < total then
      match decFuel (bs.length + 1) bs pos 0 0 with
      | none => none
      | some (nxt, pos1) =>
        if 2 * M + 1 < nxt.toNat then none
        else if h : pos1 < bs.length then
          let b := bs[pos1]
          if b == 10 then
            latchesFuel k bs I M total (idx + 1) (pos1 + 1) (accNxt.push nxt) (accRst.push .zero)
          else if b == 32 then
            match decFuel (bs.length + 1) bs (pos1 + 1) 0 0 with
            | none => none
            | some (rst, pos2) =>
              match parseCh bs pos2 10 with
              | none => none
              | some pos3 =>
                let lr :=
                  if rst == 0 then some LatchReset.zero
                  else if rst == 1 then some LatchReset.one
                  else if rst.toNat == 2 * (I + 1 + idx) then some LatchReset.undef
                  else none
                match lr with
                | none => none
                | some r =>
                  latchesFuel k bs I M total (idx + 1) pos3 (accNxt.push nxt) (accRst.push r)
          else none
        else none
    else some (accNxt, accRst, pos)

private theorem latchesFuel_eq (k : Nat) (bs : List UInt8) (I M total idx pos : Nat)
    (accNxt : Array UInt32) (accRst : Array LatchReset) (hk : total - idx < k) :
    parseLatchesAux bs I M total idx pos accNxt accRst =
      latchesFuel k bs I M total idx pos accNxt accRst := by
  induction k generalizing idx pos accNxt accRst with
  | zero => omega
  | succ k ih =>
    rw [parseLatchesAux_step, latchesFuel]
    by_cases hlt : idx < total
    · simp only [hlt, ↓reduceIte, parseDec, decFuel_eq (bs.length + 1) bs pos 0 0 (by omega)]
      cases decFuel (bs.length + 1) bs pos 0 0 with
      | none => rfl
      | some np =>
        dsimp only
        by_cases hbd : 2 * M + 1 < np.1.toNat
        · simp [hbd]
        · simp only [hbd, ↓reduceIte]
          by_cases hp1 : np.2 < bs.length
          · simp only [hp1, ↓reduceDIte]
            by_cases hb10 : (bs[np.2] == 10) = true
            · simp only [hb10, ↓reduceIte]
              exact ih _ _ _ _ (by omega)
            · simp only [Bool.not_eq_true] at hb10
              simp only [hb10, Bool.false_eq_true, ↓reduceIte]
              by_cases hb32 : (bs[np.2] == 32) = true
              · simp only [hb32, ↓reduceIte,
                  decFuel_eq (bs.length + 1) bs (np.2 + 1) 0 0 (by omega)]
                cases decFuel (bs.length + 1) bs (np.2 + 1) 0 0 with
                | none => rfl
                | some rp =>
                  dsimp only
                  cases parseCh bs rp.2 10 with
                  | none => rfl
                  | some pos3 =>
                    dsimp only
                    cases (if rp.1 == 0 then some LatchReset.zero
                      else if rp.1 == 1 then some LatchReset.one
                      else if rp.1.toNat == 2 * (I + 1 + idx) then some LatchReset.undef
                      else none) with
                    | none => rfl
                    | some r => exact ih _ _ _ _ (by omega)
              · simp only [Bool.not_eq_true] at hb32
                simp [hb32]
          · simp [hp1]
    · simp [hlt]

private def andsFuel (k : Nat) (bs : List UInt8) (I L total j pos : Nat)
    (acc : Array (UInt32 × UInt32)) : Option (Array (UInt32 × UInt32) × Nat) :=
  match k with
  | 0 => none
  | k + 1 =>
    if j < total then
      let lhs := 2 * (I + L + 1 + j)
      match varintFuel 6 bs pos 0 0 with
      | none => none
      | some (d0, pos1) =>
        if d0 == 0 || lhs < d0.toNat then none
        else
          let r0 := lhs - d0.toNat
          match varintFuel 6 bs pos1 0 0 with
          | none => none
          | some (d1, pos2) =>
            if r0 < d1.toNat then none
            else
              let r1 := r0 - d1.toNat
              andsFuel k bs I L total (j + 1) pos2 (acc.push (UInt32.ofNat r1, UInt32.ofNat r0))
    else some (acc, pos)

private theorem andsFuel_eq (k : Nat) (bs : List UInt8) (I L total j pos : Nat)
    (acc : Array (UInt32 × UInt32)) (hk : total - j < k) :
    parseAigAndsAux bs I L total j pos acc = andsFuel k bs I L total j pos acc := by
  induction k generalizing j pos acc with
  | zero => omega
  | succ k ih =>
    rw [parseAigAndsAux_step, andsFuel]
    by_cases hlt : j < total
    · simp only [hlt, ↓reduceIte, parseVarint, varintFuel_eq 6 bs pos 0 0 (by omega)]
      cases varintFuel 6 bs pos 0 0 with
      | none => rfl
      | some dp1 =>
        dsimp only
        by_cases h0 : (dp1.1 == 0 || 2 * (I + L + 1 + j) < dp1.1.toNat) = true
        · simp [h0]
        · simp only [Bool.not_eq_true] at h0
          simp only [h0, Bool.false_eq_true, ↓reduceIte,
            varintFuel_eq 6 bs dp1.2 0 0 (by omega)]
          cases varintFuel 6 bs dp1.2 0 0 with
          | none => rfl
          | some dp2 =>
            dsimp only
            by_cases h1 : 2 * (I + L + 1 + j) - dp1.1.toNat < dp2.1.toNat
            · simp [h1]
            · simp only [h1, ↓reduceIte]
              exact ih _ _ _ (by omega)
    · simp [hlt]

private def parseAigerHdrFuel (bs : List UInt8) : Option (AigerHdr × Nat) := do
  let p1 ← parseCh bs 0 97
  let p2 ← parseCh bs p1 105
  let p3 ← parseCh bs p2 103
  let p4 ← parseCh bs p3 32
  let (m32, p5) ← decFuel (bs.length + 1) bs p4 0 0
  let p6 ← parseCh bs p5 32
  let (i32, p7) ← decFuel (bs.length + 1) bs p6 0 0
  let p8 ← parseCh bs p7 32
  let (l32, p9) ← decFuel (bs.length + 1) bs p8 0 0
  let p10 ← parseCh bs p9 32
  let (o32, p11) ← decFuel (bs.length + 1) bs p10 0 0
  let p12 ← parseCh bs p11 32
  let (a32, p13) ← decFuel (bs.length + 1) bs p12 0 0
  let p14 ← parseCh bs p13 10
  let M := m32.toNat; let I := i32.toNat; let L := l32.toNat
  let O := o32.toNat; let A := a32.toNat
  if M ≤ aigerMaxM && M == I + L + A then
    some ({ M := M, I := I, L := L, O := O, A := A }, p14)
  else none

private def parseOutsFuel (bs : List UInt8) (M : Nat) :
    Nat → Nat → Array UInt32 → Option (Array UInt32 × Nat)
  | 0, pos, acc => some (acc, pos)
  | k + 1, pos, acc =>
    match decFuel (bs.length + 1) bs pos 0 0 with
    | none => none
    | some (lit, pos1) =>
      if 2 * M + 1 < lit.toNat then none
      else match parseCh bs pos1 10 with
        | none => none
        | some pos2 => parseOutsFuel bs M k pos2 (acc.push lit)

private def parseAigerSeqFuel (bs : List UInt8) : Option AigerSeq := do
  let (hdr, p1) ← parseAigerHdrFuel bs
  let (lnxt, lrst, p2) ← latchesFuel (hdr.L + 1) bs hdr.I hdr.M hdr.L 0 p1 #[] #[]
  let (outs, p3) ← parseOutsFuel bs hdr.M hdr.O p2 #[]
  let (ands, _) ← andsFuel (hdr.A + 1) bs hdr.I hdr.L hdr.A 0 p3 #[]
  some { I := hdr.I, L := hdr.L, O := hdr.O, A := hdr.A
         latchNext := lnxt, latchReset := lrst, outs := outs, ands := ands }

private theorem parseOutsFuel_eq (bs : List UInt8) (M k pos : Nat) (acc : Array UInt32) :
    parseAigOutsAux bs M k pos acc = parseOutsFuel bs M k pos acc := by
  induction k generalizing pos acc with
  | zero => rfl
  | succ k ih =>
    unfold parseAigOutsAux parseOutsFuel
    simp only [parseDec, decFuel_eq (bs.length + 1) bs pos 0 0 (by omega)]
    cases decFuel (bs.length + 1) bs pos 0 0 with
    | none => rfl
    | some lp =>
      dsimp only
      by_cases hbd : 2 * M + 1 < lp.1.toNat
      · simp [hbd]
      · simp only [hbd, ↓reduceIte]
        cases parseCh bs lp.2 10 with
        | none => rfl
        | some pos2 => exact ih pos2 (acc.push lp.1)

private theorem parseAigerHdrFuel_eq (bs : List UInt8) :
    parseAigerHdr bs = parseAigerHdrFuel bs := by
  unfold parseAigerHdr parseAigerHdrFuel
  have hd (p : Nat) : parseDec bs p = decFuel (bs.length + 1) bs p 0 0 :=
    decFuel_eq (bs.length + 1) bs p 0 0 (by omega)
  simp only [hd]

private theorem parseAigerSeq_eq_fuel (bs : List UInt8) :
    parseAigerSeq bs = parseAigerSeqFuel bs := by
  unfold parseAigerSeq parseAigerSeqFuel
  rw [parseAigerHdrFuel_eq]
  cases parseAigerHdrFuel bs with
  | none => rfl
  | some hp =>
    simp only [Bind.bind, Option.bind]
    rw [latchesFuel_eq (hp.1.L + 1) bs hp.1.I hp.1.M hp.1.L 0 hp.2 #[] #[] (by omega)]
    cases latchesFuel (hp.1.L + 1) bs hp.1.I hp.1.M hp.1.L 0 hp.2 #[] #[] with
    | none => rfl
    | some lp =>
      dsimp only [Bind.bind, Option.bind]
      rw [parseOutsFuel_eq]
      cases parseOutsFuel bs hp.1.M hp.1.O lp.2.2 #[] with
      | none => rfl
      | some op =>
        dsimp only [Bind.bind, Option.bind]
        rw [andsFuel_eq (hp.1.A + 1) bs hp.1.I hp.1.L hp.1.A 0 op.2 #[] (by omega)]

private theorem comb_parse0 : parseAigerSeq combGold = some combGoldG := by
  rw [parseAigerSeq_eq_fuel]; rfl

private theorem comb_parse1 : parseAigerSeq combImpl = some combImplG := by
  rw [parseAigerSeq_eq_fuel]; rfl

private theorem comb_parseRm : parseRMap [] 1 0 0 = some combRm := by rfl

private theorem comb_buildProb : buildStepMiterProb combGoldG combImplG combRm = some combProb := by
  simp [buildStepMiterProb, buildStepMiterOk, buildStepMiterOuts, RMap.nFree, countFreeBefore,
    remapGoldLit, remapGoldNode, remapImplLit, remapImplNode, piConstLookup,
    cecMaxNodes, cecMaxOut, combGoldG, combImplG, combRm, combProb]

private theorem comb_miter_equiv : MiterEquiv combProb.toMiter := by
  intro ρ q hq
  simp only [CecProb.toMiter, combProb, List.mem_singleton] at hq
  subst hq
  have hwf : combProb.toMiter.orig.Wf := by
    clear ρ
    intro i hi
    match i with
    | 0 => simp [CecProb.toMiter, combProb]
    | _ + 1 => simp [CecProb.toMiter, combProb] at hi
  have hg : combProb.toMiter.orig.evalNode ρ 2 =
      (combProb.toMiter.orig.evalLit ρ 2 && combProb.toMiter.orig.evalLit ρ 2) := by
    simpa [CecProb.toMiter, combProb] using
      Aig.evalNode_gate hwf ρ (i := 0) (by simp [CecProb.toMiter, combProb])
  change combProb.toMiter.orig.evalLit ρ 4 = combProb.toMiter.orig.evalLit ρ 2
  have hl4 : combProb.toMiter.orig.evalLit ρ 4 = combProb.toMiter.orig.evalNode ρ 2 := by
    simp [Aig.evalLit]
  have hl2 : combProb.toMiter.orig.evalLit ρ 2 = combProb.toMiter.orig.evalNode ρ 1 := by
    simp [Aig.evalLit]
  rw [hl4, hg, hl2]
  cases combProb.toMiter.orig.evalNode ρ 1 <;> rfl

/-- Non-vacuous combinational `TraceEquiv` theorem instantiated via
`fd_stepMiter_buf_implies_traceEquiv`. -/
theorem comb_aig_stepMiter_traceEquiv :
    TraceEquiv (combGoldG.toSeqCircuit combRm.piConsts)
      (combImplG.toSeqCircuit combRm.piConsts) rfl rfl
      (combRm.toRegCorr 0 0 (parseRMap_wf comb_parseRm)).Rel := by
  have hProbWf :=
    buildStepMiterProb_wf (parseAigerSeq_wf comb_parse0) (parseAigerSeq_wf comb_parse1)
      (parseRMap_wf comb_parseRm) comb_buildProb
  exact fd_stepMiter_buf_implies_traceEquiv comb_parse0 comb_parse1 comb_parseRm comb_buildProb
    rfl (parseCecProb_encodeCecProbOf hProbWf) comb_miter_equiv rfl rfl

private def seqGoldG : AigerSeq :=
  { I := 2, L := 2, O := 1, A := 1
    latchNext := #[10, 7]
    latchReset := #[.zero, .one]
    outs := #[10]
    ands := #[(4, 6)] }

private def seqImplG : AigerSeq :=
  { I := 2, L := 3, O := 1, A := 0
    latchNext := #[6, 1, 11]
    latchReset := #[.one, .one, .undef]
    outs := #[7]
    ands := #[] }

private def seqRm : RMap :=
  { entries := #[.goldBit 0 true, .constVal true, .free]
    piConsts := [(1, true)] }

private def seqProb : CecProb :=
  { orig := { A := 5, nodes := #[(1, 6)] }
    outs := [(12, 6), (13, 7), (1, 1)] }

private theorem seq_parse0 : parseAigerSeq seqGold = some seqGoldG := by
  rw [parseAigerSeq_eq_fuel]; rfl

private theorem seq_parse1 : parseAigerSeq seqImpl = some seqImplG := by
  rw [parseAigerSeq_eq_fuel]; rfl

private theorem seq_parseRm : parseRMap seqRmap 2 2 3 = some seqRm := by rfl

private theorem seq_buildProb : buildStepMiterProb seqGoldG seqImplG seqRm = some seqProb := by
  simp [buildStepMiterProb, buildStepMiterOk, buildStepMiterOuts, RMap.nFree, countFreeBefore,
    remapGoldLit, remapGoldNode, remapImplLit, remapImplNode, piConstLookup,
    List.finRange, List.ofFn, Fin.foldr_succ, Fin.foldr_zero,
    cecMaxNodes, cecMaxOut, seqGoldG, seqImplG, seqRm, seqProb]

private theorem seq_eval_step (ρ : Nat → Bool) :
    seqProb.toMiter.orig.evalLit ρ 12 = seqProb.toMiter.orig.evalLit ρ 6 ∧
    seqProb.toMiter.orig.evalLit ρ 13 = seqProb.toMiter.orig.evalLit ρ 7 ∧
    seqProb.toMiter.orig.evalLit ρ 1 = seqProb.toMiter.orig.evalLit ρ 1 := by
  have hwf : seqProb.toMiter.orig.Wf := by
    clear ρ
    intro i hi
    match i with
    | 0 => simp [CecProb.toMiter, seqProb]
    | _ + 1 => simp [CecProb.toMiter, seqProb] at hi
  have hg : seqProb.toMiter.orig.evalNode ρ 6 = seqProb.toMiter.orig.evalNode ρ 3 := by
    have hgate := Aig.evalNode_gate hwf ρ (i := 0) (by simp [CecProb.toMiter, seqProb])
    change seqProb.toMiter.orig.evalNode ρ 6 =
      (seqProb.toMiter.orig.evalLit ρ 1 && seqProb.toMiter.orig.evalLit ρ 6) at hgate
    rw [hgate, Aig.evalLit_one, Bool.true_and]
    simp [Aig.evalLit]
  have hl12 : seqProb.toMiter.orig.evalLit ρ 12 = seqProb.toMiter.orig.evalNode ρ 6 := by
    simp [Aig.evalLit]
  have hl6 : seqProb.toMiter.orig.evalLit ρ 6 = seqProb.toMiter.orig.evalNode ρ 3 := by
    simp [Aig.evalLit]
  have hl13 : seqProb.toMiter.orig.evalLit ρ 13 = !(seqProb.toMiter.orig.evalNode ρ 6) := by
    simp [Aig.evalLit]
  have hl7 : seqProb.toMiter.orig.evalLit ρ 7 = !(seqProb.toMiter.orig.evalNode ρ 3) := by
    simp [Aig.evalLit]
  rw [hl12, hl6, hl13, hl7, hg]
  exact ⟨rfl, rfl, rfl⟩

private theorem seq_miter_equiv : MiterEquiv seqProb.toMiter := by
  intro ρ q hq
  have h := seq_eval_step ρ
  simp only [CecProb.toMiter, seqProb, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2

/-- Non-vacuous sequential latched (`L > 0` with `RMAP1` correspondence) `TraceEquiv` theorem
instantiated via `fd_stepMiter_buf_implies_traceEquiv`. -/
theorem seq_aig_stepMiter_traceEquiv :
    TraceEquiv (seqGoldG.toSeqCircuit seqRm.piConsts)
      (seqImplG.toSeqCircuit seqRm.piConsts) rfl rfl
      (seqRm.toRegCorr 2 3 (parseRMap_wf seq_parseRm)).Rel := by
  have hProbWf :=
    buildStepMiterProb_wf (parseAigerSeq_wf seq_parse0) (parseAigerSeq_wf seq_parse1)
      (parseRMap_wf seq_parseRm) seq_buildProb
  exact fd_stepMiter_buf_implies_traceEquiv seq_parse0 seq_parse1 seq_parseRm seq_buildProb
    rfl (parseCecProb_encodeCecProbOf hProbWf) seq_miter_equiv rfl rfl

/-- Combinational (`L = 0`) output agreement witness via `aigPair_comb_equiv`. -/
theorem comb_aig_evalComb_equiv :
    ∀ iv : Nat → Bool, combGoldG.evalComb iv = combImplG.evalComb iv :=
  (aigPair_comb_equiv (parseAigerSeq_wf comb_parse0) (parseAigerSeq_wf comb_parse1)
    (parseRMap_wf comb_parseRm) rfl rfl rfl comb_buildProb comb_miter_equiv).2.2

#assert_std3 comb_aig_stepMiter_traceEquiv
#assert_std3 seq_aig_stepMiter_traceEquiv
#assert_std3 cecFrontDoorReducer_moduleOk
#assert_std3 cecFrontDoorPair_moduleOk
#assert_std3 cec_build_aiger_step_miter_implies_traceEquiv
#assert_std3 cec_check_aiger_pair_implies_traceEquiv

end LeanQbeTest.T.CecFrontDoorTest
