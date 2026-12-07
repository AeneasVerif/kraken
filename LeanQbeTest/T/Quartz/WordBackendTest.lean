/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Native.NatBytes
import LeanQbe.T.Examples.Bitblast.Ref.Aig
import LeanQbe.T.Examples.Bitblast.Ref.BVProg
import LeanQbe.T.Examples.Arisca.ArtCore
import LeanQbe.T.Examples.Arisca.ArtSound
import LeanQbe.T.Examples.Arisca.Spec.Sem
import LeanQbe.T.Examples.Cec.Ref.Miter
import LeanQbe.T.Examples.Cec.Ref.Wire
import LeanQbe.T.Examples.Cec.BvFraigVerify
import LeanQbe.T.Examples.Cec.Seq.Model
import LeanQbe.T.Examples.Cec.Seq.Aiger
import LeanQbe.T.Examples.Cec.Seq.Aiger19
import LeanQbe.T.Examples.Cec.Seq.AigerMiter
import LeanQbe.T.Examples.Cec.Seq.AigerEncode
import LeanQbe.T.Examples.Cec.Seq.SelfComp
import LeanQbe.T.Examples.Cec.IndInv.Model
import LeanQbe.T.Examples.Cec.Netlist.Syntax
import LeanQbe.T.Examples.Cec.Netlist.Parser
import LeanQbe.T.Examples.Cec.Netlist.Cells
import LeanQbe.T.Examples.Cec.Netlist.AigLower
import LeanQbe.T.Examples.Cec.Netlist.Lower
import LeanQbe.T.Examples.Quartz.Backend.BitsPack
import LeanQbe.T.Examples.Quartz.Backend.WordNetlist
import LeanQbe.T.Examples.Quartz.Backend.Bitblast
import LeanQbe.T.Examples.Quartz.Backend.BitblastLemmas
import LeanQbe.T.Examples.Quartz.Backend.FastEncode
import LeanQbe.T.Examples.Quartz.Backend.FastLower
import LeanQbe.T.Examples.Quartz.Backend.CecBridge
import LeanQbe.T.Examples.Quartz.Backend.PdrBridge
meta import LeanQbe.T.Examples.Bitblast.Ref.Aig
meta import LeanQbe.T.Examples.Cec.Ref.Miter
meta import LeanQbe.T.Examples.Cec.BvFraigVerify
meta import LeanQbe.T.Examples.Cec.Seq.Aiger
meta import LeanQbe.T.Examples.Cec.Seq.Aiger19
meta import LeanQbe.T.Examples.Cec.Seq.AigerMiter
meta import LeanQbe.T.Examples.Cec.Seq.AigerEncode
meta import LeanQbe.T.Examples.Cec.IndInv.Model
meta import LeanQbe.T.Examples.Cec.Netlist.Syntax
meta import LeanQbe.T.Examples.Cec.Netlist.Parser
meta import LeanQbe.T.Examples.Cec.Netlist.Cells
meta import LeanQbe.T.Examples.Cec.Netlist.AigLower
meta import LeanQbe.T.Examples.Cec.Netlist.Lower
meta import LeanQbe.T.Examples.Quartz.Backend.BitsPack
meta import LeanQbe.T.Examples.Quartz.Backend.WordNetlist
meta import LeanQbe.T.Examples.Quartz.Backend.Bitblast
meta import LeanQbe.T.Examples.Quartz.Backend.FastEncode
meta import LeanQbe.T.Examples.Quartz.Backend.FastLower
meta import LeanQbe.T.Examples.Quartz.Backend.CecBridge
meta import LeanQbe.T.Examples.Quartz.Backend.PdrBridge

/-!
# End-to-End Tests & `<= std3` Axiom Audits for `Quartz.Backend` (`WordBackendTest`)

Exercises the direct first-order `WordModule` verification backend (`<= std3`, `0` sorry):
1. **8-Bit Even-Incrementing `WordModule` Counter (`evenCounter8`):**
   - Proved cycle-for-cycle `TraceEquiv` (`evenCounter8_traceEquiv_netlist`) against a structural
     gate-level standard-cell & DFF netlist (`ICG_POS`, `FA`, `DFF_ARST`, `TIE0`/`TIE1`, `BUF`),
     with `#guard` confirmation against `Cec.Netlist.parseModule >>= lowerNetlist`.
   - Proved unboundedly safe (`evenCounter8_safe : evenCounter8.Safe 0`,
     `∀ k s0 tr, evenCounter8.initOk s0 → evenCounter8.badAt 0 s0 tr k = false`) on non-empty
     `badSlots := #[5]` via `Cec.IndInv.Model` + `wordSeq_safe_of_indInv`.
2. **Mixed-Reset 2-Channel Pipeline Noninterference (`mixedSecPipe`):**
   - Exercises mixed deterministic (`LatchReset.zero`) + unconstrained (`LatchReset.undef`)
     per-bit `latchReset` and proves `TraceNonInterference` via `wordSeq_nonInterference_of_fraig`.
3. **4-Bit Unsigned Multiplier (`mul4WordSpec` vs `mul4WordImpl` & `Arisca` Miter):**
   - Proves combinational equivalence (`mul4Word_eq_impl`) via `wordComb_eq_of_fraig` and symbolic
     `Arisca.parseAig` round-trip (`mul4Word_arisca_parse_roundtrip`).
4. **Sharded `FastEncode` & `fastCompileWordRange` Round-Trips + `#assert_std3` Guards.**
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Quartz.WordBackendTest

open LeanQbe.T.Native
open LeanQbe.T.Examples
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg (BinTree u32Bound)
open LeanQbe.T.Examples.Cec
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.IndInv
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Quartz.Backend

section
set_option maxRecDepth 16384

/-! ## 0. Pure Kernel-Reducible FRAIG Witness Builder for Compact Test Circuits -/

private def autoStrashSweep (nPi : Nat) :
    Nat → List (UInt32 × UInt32) → Nat → BinTree (UInt32 × UInt32) → BinTree UInt32 →
    List ((UInt32 × UInt32) × Nat) → List Nat →
    List Nat × BinTree (UInt32 × UInt32) × Nat × BinTree UInt32
  | _, [], nc, ng, subst, _, hintsRev => (hintsRev.reverse, ng, nc, subst)
  | cur, (g0, g1) :: rest, nc, ng, subst, seen, hintsRev =>
    let lhs := fraigSubstLit nPi subst g0
    let rhs := fraigSubstLit nPi subst g1
    if lhs == 0 || rhs == 0 then
      autoStrashSweep nPi (cur + 1) rest nc ng (subst.insert cur 0) seen (0 :: hintsRev)
    else if lhs == 1 then
      autoStrashSweep nPi (cur + 1) rest nc ng (subst.insert cur rhs) seen (0 :: hintsRev)
    else if rhs == 1 then
      autoStrashSweep nPi (cur + 1) rest nc ng (subst.insert cur lhs) seen (0 :: hintsRev)
    else if lhs == rhs then
      autoStrashSweep nPi (cur + 1) rest nc ng (subst.insert cur lhs) seen (0 :: hintsRev)
    else if lhs == (rhs ^^^ 1) then
      autoStrashSweep nPi (cur + 1) rest nc ng (subst.insert cur 0) seen (0 :: hintsRev)
    else
      let pair := if lhs > rhs then (rhs, lhs) else (lhs, rhs)
      match seen.find? (fun p => p.1 == pair) with
      | some (_, hid) =>
        autoStrashSweep nPi (cur + 1) rest nc ng
          (subst.insert cur (UInt32.ofNat (2 * hid))) seen (hid :: hintsRev)
      | none =>
        let nid := nPi + 1 + nc
        autoStrashSweep nPi (cur + 1) rest (nc + 1) (ng.insert nid pair)
          (subst.insert cur (UInt32.ofNat (2 * nid))) ((pair, nid) :: seen) (0 :: hintsRev)

/-- Pure untrusted witness builder producing `[.strash ..., .outputSat ...]` checked by
`Cec.BvFraigVerify.verifyCecFraig`. -/
private def autoFraigSteps (prob : CecProb) : List FraigStep :=
  let nPi := prob.orig.A
  let gs := prob.orig.nodes.toList
  let (hints, ng, nc, subst) := autoStrashSweep nPi (nPi + 1) gs 0 .empty .empty [] []
  match fraigFoldMiterOuts nPi ng nc subst 0 prob.outs with
  | none => []
  | some (_, nc', root) =>
    let cone := if root == 0 then [] else List.range' (nPi + 1) nc'
    [.strash gs.length hints, .outputSat cone]

/-! ## 1. 8-Bit Even-Incrementing `WordModule` Counter (`Cec.Netlist` + `IndInv` Safety) -/

/-- 8-bit even-incrementing counter (`In = [1, 1, 1]` for `(clk, rst, en)`, `Reg = [8]`,
`Out = [8]`), with non-empty `badSlots := #[5]` asserting `cnt[0] == 1` (odd count).
Slot map:
- `0`: `clk : BitVec 1`
- `1`: `rst : BitVec 1`
- `2`: `en  : BitVec 1`
- `3`: `cnt : BitVec 8` (reset to `0#8`)
- `4`: `const 0#8`
- `5`: `const 2#8`
- `6`: `add 8 cnt 2#8`
- `7`: `ite 8 en (cnt + 2#8) cnt`
- `8`: `ite 8 rst 0#8 (ite en (cnt + 2#8) cnt)`
- `9`: `extract 8 0 1 cnt` (`1#1` iff `cnt` is odd!) -/
def evenCounter8 : WordModule [1, 1, 1] [8] [8] where
  latchReset := Array.replicate 8 LatchReset.zero
  stmts := #[
    .const 8 0#8,
    .const 8 2#8,
    .add 8 3 5,
    .ite 8 2 6 3,
    .ite 8 1 4 7,
    .extract 8 0 1 3
  ]
  nextRegSlots := #[8]
  outSlots := #[3]
  badSlots := #[9]

theorem evenCounter8_wf : evenCounter8.checkWf = true := rfl

/-- Structural gate-level cell & DFF netlist implementing `evenCounter8` using only primitive
standard cells (`ICG_POS`, `TIE0`, `TIE1`, `FA`, `DFF_ARST`, `BUF`). -/
private def evenCounter8NetlistSrc : String := Id.run do
  let mut lines : Array String := #[
    "module even_counter8 (",
    "  input clk,",
    "  input rst,",
    "  input en,",
    "  output [0:7] q",
    ");",
    "  wire gclk, zero_b, one_b;",
    "  wire [0:8] c;",
    "  wire [0:7] sum, cnt;",
    "  ICG_POS u_icg (.CLK(clk), .EN(en), .TE(1'b0), .GCLK(gclk));",
    "  TIE0 u_z (.Y(zero_b));",
    "  TIE1 u_o (.Y(one_b));",
    "  TIE0 u_c0 (.Y(c[0]));"
  ]
  for i in List.range 8 do
    let bPin := if i == 1 then "one_b" else "zero_b"
    lines := lines.push
      s!"  FA u_fa_{i} (.A(cnt[{i}]), .B({bPin}), .CI(c[{i}]), .SUM(sum[{i}]), .CO(c[{i+1}]));"
    lines := lines.push
      s!"  DFF_ARST u_ff_{i} (.CLK(gclk), .D(sum[{i}]), .RST(rst), .Q(cnt[{i}]), .QN());"
    lines := lines.push s!"  BUF u_q_{i} (.A(cnt[{i}]), .Y(q[{i}]));"
  lines := lines.push "endmodule"
  return String.intercalate "\n" lines.toList

/-- Elaborated structural gate-level `ElabNetlist` matching `evenCounter8NetlistSrc`. -/
def evenCounter8Elab : ElabNetlist :=
  let piIds : Array NetId := #[0, 1, 2]
  let poSigs : Array NetSig := ((List.range 8).map fun i => .net (3 + i)).toArray
  let flops : Array ElabFlop := ((List.range 8).map fun i =>
    { instName := "u_ff", laneIdx := i, qId := 11 + i, dSig := .net (19 + i)
    , enConds := [{ enSig := .net 2, enActive := true, teSig? := some (.const false) }]
    , rst := { kind := .async, sig? := some (.net 1), active := true, resetVal := false }
    , rootClock := .net 0, clkPol := .posedge }).toArray
  let c0Drv : CombNetDriver := { outId := 27, expr := .const false }
  let faDrvs : List CombNetDriver := (List.range 8).flatMap fun i =>
    let a := CombNetExpr.net (11 + i)
    let b := CombNetExpr.const (i == 1)
    let ci := CombNetExpr.net (27 + i)
    [ { outId := 19 + i, expr := .xor (.xor a b) ci }
    , { outId := 27 + i + 1, expr := .or (.and a b) (.and ci (.xor a b)) } ]
  let qDrvs : List CombNetDriver := (List.range 8).map fun i =>
    { outId := 3 + i, expr := .net (11 + i) }
  { numNets := 36, piIds := piIds, poSigs := poSigs, flops := flops
  , drivers := c0Drv :: (faDrvs ++ qDrvs) }

private def emptyAigerSeq : AigerSeq where
  I := 0
  L := 0
  O := 0
  A := 0
  latchNext := #[]
  latchReset := #[]
  outs := #[]
  ands := #[]

private def evenCounter8RawSeq : AigerSeq :=
  (fastRevCompileWordToAigSeq evenCounter8).getD emptyAigerSeq

private def evenCounter8GoldAig : AigerSeq where
  I := 3
  L := 8
  O := 8
  A := evenCounter8RawSeq.A
  latchNext := evenCounter8RawSeq.latchNext
  latchReset := Array.replicate 8 LatchReset.zero
  outs := evenCounter8RawSeq.outs
  ands := evenCounter8RawSeq.ands

private def evenCounter8LoweredTriple : Aig × Array UInt32 × Array UInt32 :=
  match fastLowerElabToAig evenCounter8Elab with
  | .ok t => t
  | .error _ => ({ A := 0, nodes := #[] }, #[], #[])

private def evenCounter8ImplAig : Aig where
  A := 11
  nodes := evenCounter8LoweredTriple.1.nodes
private def evenCounter8ImplNext : Array UInt32 := evenCounter8LoweredTriple.2.1
private def evenCounter8ImplOuts : Array UInt32 := evenCounter8LoweredTriple.2.2

/-- Confirm `parseModule evenCounter8NetlistSrc >>= lowerNetlist` matches `evenCounter8Elab`. -/
private def evenCounter8ParsedMatchesElab : Bool :=
  match parseModule evenCounter8NetlistSrc >>= (lowerNetlist · genericCellLib) with
  | .ok lc =>
    let p := fastMergeMiterProb
      lc.aig (lc.outLits.toList ++ lc.nextLits.toList)
      evenCounter8ImplAig (evenCounter8ImplOuts.toList ++ evenCounter8ImplNext.toList)
    lc.elabNet.piIds.size == 3 &&
    lc.elabNet.flops.size == 8 &&
    lc.elabNet.poSigs.size == 8 &&
    verifyCecFraig 64 p (autoFraigSteps p)
  | .error _ => false

#guard evenCounter8ParsedMatchesElab

private theorem evenCounter8_compile_seq :
    compileWordToAigSeq evenCounter8 = some evenCounter8GoldAig :=
  fastRevCompileWordToAigSeq_eq evenCounter8
    (checkAigSeqEq_sound
      (rfl : checkAigSeqEq (fastRevCompileWordToAigSeq evenCounter8) evenCounter8GoldAig = true))

private theorem evenCounter8_elab_wf : checkElabWf evenCounter8Elab = true :=
  fastCheckElabWf_sound rfl

private theorem evenCounter8_lower_ok :
    lowerElabToAig evenCounter8Elab =
      .ok (evenCounter8ImplAig, evenCounter8ImplNext, evenCounter8ImplOuts) :=
  fastLowerElabToAig_eq (by decide)
    (checkLowerEq_sound
      (rfl : checkLowerEq (fastLowerElabToAig evenCounter8Elab)
        evenCounter8ImplAig evenCounter8ImplNext evenCounter8ImplOuts = true))

private def evenCounter8MiterProb : CecProb :=
  fastMergeMiterProb
    evenCounter8GoldAig.toAig
    (evenCounter8GoldAig.outs.toList ++ evenCounter8GoldAig.latchNext.toList)
    evenCounter8ImplAig (evenCounter8ImplOuts.toList ++ evenCounter8ImplNext.toList)

private def evenCounter8FraigSteps : List FraigStep :=
  autoFraigSteps evenCounter8MiterProb

private theorem evenCounter8_prob_eq :
    mergeMiterProb
      evenCounter8GoldAig.toAig
      (evenCounter8GoldAig.outs.toList ++ evenCounter8GoldAig.latchNext.toList)
      evenCounter8ImplAig
      (evenCounter8ImplOuts.toList ++ evenCounter8ImplNext.toList) =
      evenCounter8MiterProb :=
  (fastMergeMiterProb_eq _ _ _ _).symm

set_option maxRecDepth 8192 in
private theorem evenCounter8_fraig_ok :
    verifyCecFraig 64
      (mergeMiterProb
        evenCounter8GoldAig.toAig
        (evenCounter8GoldAig.outs.toList ++ evenCounter8GoldAig.latchNext.toList)
        evenCounter8ImplAig
        (evenCounter8ImplOuts.toList ++ evenCounter8ImplNext.toList))
      evenCounter8FraigSteps = true := by
  rw [evenCounter8_prob_eq]; rfl

private theorem evenCounter8_net_in : evenCounter8Elab.piIds.size = [1, 1, 1].sum := rfl
private theorem evenCounter8_net_reg : evenCounter8Elab.flops.size = [8].sum := rfl
private theorem evenCounter8_net_out : evenCounter8Elab.poSigs.size = [8].sum := rfl

set_option maxHeartbeats 800000 in
/-- End-to-end `<= std3` 1-step & unbounded `TraceEquiv` between `evenCounter8 : WordModule` and
the structural gate-level cell & DFF netlist `evenCounter8Elab`. -/
theorem evenCounter8_traceEquiv_netlist :
    let circ := mkElabSeqCircuit evenCounter8Elab evenCounter8ImplAig
      evenCounter8ImplNext evenCounter8ImplOuts
    (∀ (ins : BitVecs [1, 1, 1]) (regs : BitVecs [8]),
      unpackBits (Bits.cast evenCounter8_net_reg (evalNetlistNext true evenCounter8Elab
        (Bits.cast evenCounter8_net_in.symm (packBits ins))
        (Bits.cast evenCounter8_net_reg.symm (packBits regs)))) =
        (evenCounter8.step ins regs).1 ∧
      unpackBits (Bits.cast evenCounter8_net_out (evalNetlistOut evenCounter8Elab
        (Bits.cast evenCounter8_net_in.symm (packBits ins))
        (Bits.cast evenCounter8_net_reg.symm (packBits regs)))) =
        (evenCounter8.step ins regs).2) ∧
    TraceEquiv (evenCounter8.toSeqCircuit []) circ
      evenCounter8_net_in evenCounter8_net_out
      (fun sG sI => Bits.cast evenCounter8_net_reg sI = sG) ∧
    (∀ (s0 : BitVecs [8]) (tr : Nat → BitVecs [1, 1, 1]) (k : Nat),
      unpackBits (Bits.cast evenCounter8_net_reg
        (Cec.Seq.stateAt circ (Bits.cast evenCounter8_net_reg.symm (packBits s0))
          (fun t => Bits.cast evenCounter8_net_in.symm (packBits (tr t))) k)) =
        evenCounter8.stepN s0 tr k ∧
      unpackBits (Bits.cast evenCounter8_net_out
        (Cec.Seq.runTrace circ (Bits.cast evenCounter8_net_reg.symm (packBits s0))
          (fun t => Bits.cast evenCounter8_net_in.symm (packBits (tr t))) k).2) =
        (evenCounter8.runTrace s0 tr k).2) :=
  wordSeq_traceEquiv_elabNetlist_of_fraig evenCounter8 evenCounter8_wf
    evenCounter8_compile_seq evenCounter8_elab_wf evenCounter8_lower_ok
    evenCounter8_net_in evenCounter8_net_reg evenCounter8_net_out
    rfl rfl rfl 64 evenCounter8FraigSteps evenCounter8_fraig_ok

/-! ### 1B. Unbounded `IndInv` Safety on Non-Empty `badSlots` (`evenCounter8.Safe 0`) -/

private def evenCounter8Raw19 : Aiger19 :=
  (fastRevCompileWordToAig19 evenCounter8).getD
    (Aiger19.ofSeq evenCounter8GoldAig)

private def evenCounter8Aig19 : Aiger19 where
  base := evenCounter8GoldAig
  bad := evenCounter8Raw19.bad
  cons := #[]
  justice := #[]
  fair := #[]
  nFields := 6

#guard evenCounter8Aig19.bad.size == 1
#guard evenCounter8Aig19.nFields == 6

private theorem evenCounter8_compile_19 :
    compileWordToAig19 evenCounter8 = some evenCounter8Aig19 :=
  fastRevCompileWordToAig19_eq evenCounter8
    (checkAig19Eq_sound
      (rfl : checkAig19Eq (fastRevCompileWordToAig19 evenCounter8) evenCounter8Aig19 = true))

/-- 1-clause CNF inductive invariant `¬cnt[0]` (latch `0` negated: literal `2 * 0 + 1 = 1`). -/
def evenCounter8Inv : IndInv where
  prop := 0
  clauses := [[1]]

private def evenCounter8InvProb : CecProb :=
  (indInvProb evenCounter8Aig19 evenCounter8Inv).getD
    { orig := { A := 0, nodes := #[] }, outs := [] }

private def evenCounter8InvSteps : List FraigStep :=
  autoFraigSteps evenCounter8InvProb

private theorem evenCounter8_inv_wf :
    checkIndInvWf evenCounter8Aig19.base.L evenCounter8Inv = true := rfl

private theorem evenCounter8_inv_prop_lt :
    evenCounter8Inv.prop < evenCounter8.badSlots.size := Nat.zero_lt_succ 0

private theorem evenCounter8_inv_prob_ok :
    indInvProb evenCounter8Aig19 evenCounter8Inv = some evenCounter8InvProb :=
  checkOptCecProbEq_sound
    (rfl : checkOptCecProbEq
      (indInvProb evenCounter8Aig19 evenCounter8Inv) evenCounter8InvProb = true)

private theorem evenCounter8_inv_fraig_ok :
    verifyCecFraig 64 evenCounter8InvProb evenCounter8InvSteps = true := rfl

/-- End-to-end `<= std3` unbounded safety of `evenCounter8` on non-empty `badSlots`:
for every cycle `k : Nat`, every reset-valid state `s0`, and every input trace `tr`,
`evenCounter8.badAt 0 s0 tr k = false` (the counter is never odd). -/
theorem evenCounter8_safe : evenCounter8.Safe 0 :=
  wordSeq_safe_of_indInv (h := evenCounter8Aig19) (inv := evenCounter8Inv)
    (p := evenCounter8InvProb)
    evenCounter8 evenCounter8_wf evenCounter8_compile_19
    evenCounter8_inv_wf evenCounter8_inv_prop_lt evenCounter8_inv_prob_ok
    64 evenCounter8InvSteps evenCounter8_inv_fraig_ok

/-! ## 2. Mixed-Reset 2-Channel Pipeline Noninterference (`Cec.Seq.SelfComp`) -/

/-- 2-channel 4-bit sequential pipeline with mixed deterministic + unconstrained reset:
- `pubReg : BitVec 4` resets deterministically to `0` (`LatchReset.zero`)
- `secReg : BitVec 4` is unreset (`LatchReset.undef`)
- `pubOut = pubReg ^^^ pubIn`, `secOut = secReg + secIn`. -/
def mixedSecPipe : WordModule [4, 4] [4, 4] [4, 4] where
  latchReset := Array.replicate 4 LatchReset.zero ++ Array.replicate 4 LatchReset.undef
  stmts := #[
    .xor 4 2 0,
    .add 4 3 1
  ]
  nextRegSlots := #[4, 5]
  outSlots := #[4, 5]

theorem mixedSecPipe_wf : mixedSecPipe.checkWf = true := rfl

private def mixedSecPipeRaw : AigerSeq :=
  (fastRevCompileWordToAigSeq mixedSecPipe).getD emptyAigerSeq

private def mixedSecPipeAig : AigerSeq where
  I := 8
  L := 8
  O := 8
  A := mixedSecPipeRaw.A
  latchNext := mixedSecPipeRaw.latchNext
  latchReset := mixedSecPipe.latchReset
  outs := mixedSecPipeRaw.outs
  ands := mixedSecPipeRaw.ands

private theorem mixedSecPipe_compile :
    compileWordToAigSeq mixedSecPipe = some mixedSecPipeAig :=
  fastRevCompileWordToAigSeq_eq mixedSecPipe
    (checkAigSeqEq_sound
      (rfl : checkAigSeqEq (fastRevCompileWordToAigSeq mixedSecPipe) mixedSecPipeAig = true))

/-- Security partition marking the low 4-bit channel public/observable and the high 4-bit channel
secret. -/
def mixedSecPart : SecPartition (mixedSecPipe.toSeqCircuit []) where
  pubPI i := decide (i.val < 4)
  obsPO j := decide (j.val < 4)
  pubReg r := decide (r.val < 4)

private def mixedSecProb : CecProb :=
  cecProbOfMiter (selfCompMiter
    (wordToSeqAig mixedSecPipe mixedSecPipe_wf mixedSecPipe_compile mixedSecPart
      (fun _ _ => trivial)))

private def mixedSecSteps : List FraigStep :=
  autoFraigSteps mixedSecProb

set_option maxHeartbeats 800000 in
/-- End-to-end `<= std3` unbounded hardware noninterference for `mixedSecPipe`. -/
theorem mixedSecPipe_nonInterference :
    TraceNonInterference (mixedSecPipe.toSeqCircuit []) mixedSecPart :=
  wordSeq_nonInterference_of_fraig mixedSecPipe mixedSecPipe_wf mixedSecPipe_compile
    mixedSecPart (fun _ _ => trivial) (by decide) rfl 64 mixedSecSteps rfl

/-! ## 3. 4-Bit Unsigned Multiplier (`mul4WordSpec` vs `mul4WordImpl` & `Arisca`) -/

/-- 4-bit unsigned multiplier specification (`zext 4 8 a * zext 4 8 b`). -/
def mul4WordSpec : WordCombModule [4, 4] [8] :=
  WordModule.ofComb #[
    .zext 4 8 0,
    .zext 4 8 1,
    .mul 8 2 3
  ] #[4]

/-- 4-bit shift-and-add unsigned multiplier implementation (4 partial products). -/
def mul4WordImpl : WordCombModule [4, 4] [8] :=
  WordModule.ofComb #[
    .zext 4 8 0,         -- 2: ea
    .const 8 0#8,        -- 3: zero8
    .const 1 0#1,        -- 4: zero1
    .const 2 0#2,        -- 5: zero2
    .const 3 0#3,        -- 6: zero3
    .extract 4 0 1 1,    -- 7: b[0]
    .extract 4 1 1 1,    -- 8: b[1]
    .extract 4 2 1 1,    -- 9: b[2]
    .extract 4 3 1 1,    -- 10: b[3]
    .extract 8 0 7 2,    -- 11: ea[6:0]
    .extract 8 0 6 2,    -- 12: ea[5:0]
    .extract 8 0 5 2,    -- 13: ea[4:0]
    .concat 7 1 11 4,    -- 14: ea << 1
    .concat 6 2 12 5,    -- 15: ea << 2
    .concat 5 3 13 6,    -- 16: ea << 3
    .ite 8 7 2 3,        -- 17: p0
    .ite 8 8 14 3,       -- 18: p1
    .ite 8 9 15 3,       -- 19: p2
    .ite 8 10 16 3,      -- 20: p3
    .add 8 17 18,        -- 21: p0 + p1
    .add 8 21 19,        -- 22: p0 + p1 + p2
    .add 8 22 20         -- 23: p0 + p1 + p2 + p3
  ] #[23]

theorem mul4WordSpec_wf : mul4WordSpec.checkWf = true := rfl
theorem mul4WordImpl_wf : mul4WordImpl.checkWf = true := rfl

private def mul4GoldRaw : AigerSeq :=
  (fastRevCompileWordToAigSeq mul4WordSpec).getD emptyAigerSeq

private def mul4GoldAig : AigerSeq where
  I := 8
  L := 0
  O := 8
  A := mul4GoldRaw.A
  latchNext := #[]
  latchReset := #[]
  outs := mul4GoldRaw.outs
  ands := mul4GoldRaw.ands

private def mul4ImplRaw : AigerSeq :=
  (fastRevCompileWordToAigSeq mul4WordImpl).getD emptyAigerSeq

private def mul4ImplAig : AigerSeq where
  I := 8
  L := 0
  O := 8
  A := mul4ImplRaw.A
  latchNext := #[]
  latchReset := #[]
  outs := mul4ImplRaw.outs
  ands := mul4ImplRaw.ands

private theorem mul4_gold_compile : compileWordToAigSeq mul4WordSpec = some mul4GoldAig :=
  fastRevCompileWordToAigSeq_eq mul4WordSpec
    (checkAigSeqEq_sound
      (rfl : checkAigSeqEq (fastRevCompileWordToAigSeq mul4WordSpec) mul4GoldAig = true))

private theorem mul4_impl_compile : compileWordToAigSeq mul4WordImpl = some mul4ImplAig :=
  fastRevCompileWordToAigSeq_eq mul4WordImpl
    (checkAigSeqEq_sound
      (rfl : checkAigSeqEq (fastRevCompileWordToAigSeq mul4WordImpl) mul4ImplAig = true))

private def mul4MiterProb : CecProb :=
  fastMergeMiterProb mul4GoldAig.toAig mul4GoldAig.outs.toList
    mul4ImplAig.toAig mul4ImplAig.outs.toList

private def mul4Steps : List FraigStep :=
  autoFraigSteps mul4MiterProb

private theorem mul4_prob_eq :
    mergeMiterProb mul4GoldAig.toAig mul4GoldAig.outs.toList
      mul4ImplAig.toAig mul4ImplAig.outs.toList = mul4MiterProb :=
  (fastMergeMiterProb_eq _ _ _ _).symm

set_option maxRecDepth 8192 in
private theorem mul4_fraig_ok :
    verifyCecFraig 64
      (mergeMiterProb mul4GoldAig.toAig mul4GoldAig.outs.toList
        mul4ImplAig.toAig mul4ImplAig.outs.toList)
      mul4Steps = true := by
  rw [mul4_prob_eq]; rfl

/-- End-to-end `<= std3` combinational equivalence between `mul4WordSpec` and `mul4WordImpl`. -/
theorem mul4Word_eq_impl : ∀ ins : BitVecs [4, 4],
    mul4WordSpec.evalComb ins = mul4WordImpl.evalComb ins :=
  wordComb_eq_of_fraig mul4WordSpec mul4WordImpl mul4WordSpec_wf mul4WordImpl_wf
    mul4_gold_compile mul4_impl_compile rfl 64 mul4Steps mul4_fraig_ok

set_option maxHeartbeats 800000 in
/-- Symbolic `Arisca.parseAig` round-trip on `encodeAigerSeq mul4GoldAig`. -/
theorem mul4Word_arisca_parse_roundtrip :
    Arisca.parseAig ((encodeAigerSeq mul4GoldAig).map UInt8.toNat) = some mul4GoldAig.toArisca :=
  arisca_parseAig_encode_compileWordToAigSeq mul4WordSpec mul4WordSpec_wf mul4_gold_compile
    (by decide)

/-! ## 4. Sharded `FastEncode` & `fastCompileWordRange` Round-Trips -/

private def mkIdRMap (n : Nat) : RMap :=
  { entries := ((List.range n).map fun i => .goldBit i false).toArray, piConsts := [] }

private def fastEncodeShardedRoundTripOk : Bool :=
  let gDirect := compileWordToAigSeq evenCounter8
  let gFast := fastRevCompileWordToAigSeq evenCounter8
  let g19Direct := compileWordToAig19 evenCounter8
  let g19Fast := fastRevCompileWordToAig19 evenCounter8
  -- Sharded AND-gate delta-varint encoding via `encodeAndsSized` + `sbConcat`
  let gs := evenCounter8GoldAig.ands.toList
  let half := gs.length / 2
  let sb0 := encodeAndsSized evenCounter8GoldAig.I evenCounter8GoldAig.L 0 (gs.take half)
  let sb1 := encodeAndsSized evenCounter8GoldAig.I evenCounter8GoldAig.L half (gs.drop half)
  let shardedAndsOk := (sbConcat sb0 sb1).toList ==
    (encodeAndsSized evenCounter8GoldAig.I evenCounter8GoldAig.L 0 gs).toList
  -- Sharded `fastCompileWordRange` across 2 halves of `mul4WordImpl.stmts`
  let ops := mul4WordImpl.stmts.toList
  let g0 : Aig := { A := 8, nodes := #[] }
  let (s0, t0) := pushHVecTree (allocHVec 1 [4, 4]) 0 .empty
  let fullFast := fastCompileWordRange ops s0 g0 t0
  let splitFast := (fastCompileWordRange (ops.take 11) s0 g0 t0).bind fun (s1, g1, t1) =>
    fastCompileWordRange (ops.drop 11) s1 g1 t1
  let shardedOpsOk :=
    match fullFast, splitFast with
    | some (sa, ga, _), some (sb, gb, _) => sa == sb && ga.A == gb.A && ga.nodes == gb.nodes
    | _, _ => false
  let sbAigOk := (encodeAigerSeqSized evenCounter8GoldAig).toList ==
    encodeAigerSeq evenCounter8GoldAig
  let parseAigOk := parseAigerSeq (encodeAigerSeq evenCounter8GoldAig) == some evenCounter8GoldAig
  let parseAig19Ok := parseAiger19 (encodeAigerSeq evenCounter8GoldAig) ==
    some (Aiger19.ofSeq evenCounter8GoldAig)
  let rm := mkIdRMap 8
  let parseRmOk := parseRMap (encodeRMapFull rm) 3 8 8 == some rm
  let sbProbOk := (encodeCecProbSized evenCounter8InvProb).toList ==
    encodeCecProbOf evenCounter8InvProb
  let ariscaMiterOk := (buildAriscaMiterAiger mul4GoldAig mul4ImplAig).isSome
  (gDirect == gFast) && (g19Direct == g19Fast) && shardedAndsOk && shardedOpsOk &&
    sbAigOk && parseAigOk && parseAig19Ok && parseRmOk && sbProbOk && ariscaMiterOk

#guard fastEncodeShardedRoundTripOk

/-! ## 5. Strict `<= std3` Kernel Axiom Guards Across All `Quartz.Backend` Deliverables -/

#assert_std3 LeanQbe.T.Examples.Quartz.Backend.unpackBits_packBits
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.packBits_unpackBits
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.ResetSpec.toLatchResets_initOk
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.WordModule.toSeqCircuit_stateAt
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.WordModule.toSeqCircuit_runTrace_snd
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.compileWordToAigSeq_sound
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.compileWordToAig19_sound
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.toList_sbConcat
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.toList_encodeAigerSeqSized
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.toList_encodeCecProbSized
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.fastCompileWordRange_eq
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.fastCheckElabWf_sound
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.fastLowerElabToAig_eq
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.fastRevCompileWordToAigSeq_eq
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.fastRevCompileWordToAig19_eq
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.wordComb_eq_of_fraig
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.wordComb_eq_loweredNetlist_of_fraig
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.wordSeq_traceEquiv_elabNetlist_of_fraig
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.wordSeq_traceEquiv_loweredNetlist_of_fraig
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.wordSeq_eq_loweredNetlist_of_fraig
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.wordSeq_traceEquiv_from_reset_of_fd19Accept
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.wordComb_eq_of_ariscaMiter
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.wordMul_eq_of_ariscaUnsigned
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.wordSeq_badReachableAt_iff
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.wordSeq_safe_of_indInv
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.wordSeq_safe_of_indInv_cecAccept
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.wordSeq_nonInterference_of_miterEquiv
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.wordSeq_nonInterference_of_fraig
#assert_std3 LeanQbe.T.Examples.Quartz.Backend.wordSeq_nonInterference_with_inv
#assert_std3 evenCounter8_traceEquiv_netlist
#assert_std3 evenCounter8_safe
#assert_std3 mixedSecPipe_nonInterference
#assert_std3 mul4Word_eq_impl
#assert_std3 mul4Word_arisca_parse_roundtrip

end

end LeanQbeTest.T.Quartz.WordBackendTest
