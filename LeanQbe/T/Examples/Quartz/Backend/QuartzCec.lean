/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.NatBytes
public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.Arisca.ArtCore
public import LeanQbe.T.Examples.Arisca.ArtSound
public import LeanQbe.T.Examples.Arisca.Spec.Sem
public import LeanQbe.T.Examples.Cec.Ref.Miter
public import LeanQbe.T.Examples.Cec.Ref.Wire
public import LeanQbe.T.Examples.Cec.BvFraigVerify
public import LeanQbe.T.Examples.Cec.Seq.Model
public import LeanQbe.T.Examples.Cec.Seq.Aiger
public import LeanQbe.T.Examples.Cec.Seq.Aiger19
public import LeanQbe.T.Examples.Cec.Seq.AigerMiter
public import LeanQbe.T.Examples.Cec.Seq.AigerEncode
public import LeanQbe.T.Examples.Cec.Seq.SelfComp
public import LeanQbe.T.Examples.Cec.IndInv.Model
public import LeanQbe.T.Examples.Cec.Netlist.Syntax
public import LeanQbe.T.Examples.Cec.Netlist.Cells
public import LeanQbe.T.Examples.Cec.Netlist.AigLower
public import LeanQbe.T.Examples.Cec.Netlist.Lower
public import LeanQbe.T.Examples.Quartz.Syntax
public import LeanQbe.T.Examples.Quartz.Transform
public import LeanQbe.T.Examples.Quartz.Wf
public import LeanQbe.T.Examples.Quartz.Backend.BitsPack
public import LeanQbe.T.Examples.Quartz.Backend.WordNetlist
public import LeanQbe.T.Examples.Quartz.Backend.Bitblast
public import LeanQbe.T.Examples.Quartz.Backend.BitblastLemmas
public import LeanQbe.T.Examples.Quartz.Backend.FastEncode
public import LeanQbe.T.Examples.Quartz.Backend.FastLower
public import LeanQbe.T.Examples.Quartz.Backend.CecBridge
public import LeanQbe.T.Examples.Quartz.Backend.PdrBridge
public import LeanQbe.T.Examples.Quartz.Backend.Flatten
public import LeanQbe.T.Examples.Quartz.Backend.FlattenLemmas

/-!
# Top-Level Quartz Reference HDL → `Cec.Netlist` / `Arisca` / `Pdr` / `SelfComp` Theorem Bridge
  (`Quartz.Backend.QuartzCec`)

Pure `<= std3` (`0` behavioral Verilog/SystemVerilog RTL semantics, `0` Kissat / C0-proof / arch
imports, `0` custom axioms) end-to-end verification bridge connecting typed `Quartz` reference
specifications (`QFns` and `QSeqModule`) via `flattenQFns` / `flattenQSeq` directly to:
1. **Structural Gate-Level Netlists (`Cec.Netlist`):**
   - `quartzComb_eq_of_fraig`, `quartzComb_eq_netlist`, `quartzComb_eq_loweredNetlist`
   - `quartzSeq_traceEquiv_netlist`, `quartzSeq_traceEquiv_loweredNetlist`,
     `quartzSeq_traceEquiv_of_fraig`, `quartzSeq_traceEquiv_from_reset_of_fd19Accept`
2. **Unbounded Inductive-Invariant Safety (`Cec.IndInv.Model` / IC3-PDR):**
   - `quartzSeq_safeProp_of_indInv`, `quartzSeq_safe_of_indInv`,
     `quartzSeq_safeProp_of_indInv_cecAccept`
3. **2-Copy Self-Composition Hardware Noninterference (`Cec.Seq.SelfComp`):**
   - `QSecPartition`, `QuartzNonInterference`, `quartzSeq_nonInterference`,
     `quartzSeq_nonInterference_with_inv`
4. **Algebraic Multiplier Verification (`Arisca`):**
   - `quartzMul_eq_of_arisca`, `quartzComb_eq_of_ariscaMiter`
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Backend

open LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Cec
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.IndInv
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Quartz

@[expose] public section

/-! ## 1. Bit-Vector ↔ `Bits` Marshaling & Quartz Compilation Wrappers -/

/-- Pack a typed Quartz value `v : t.interp` into LSB-first `Bits t.size`. -/
def qtypeToBits (t : QType) (v : t.interp) : Bits t.size :=
  fun i => (t.pack v).getLsbD i.val

/-- Unpack LSB-first `Bits t.size` back into a typed Quartz value `t.interp`. -/
def qtypeOfBits (t : QType) (bs : Bits t.size) : t.interp :=
  t.unpack (bitsToBitVec t.size bs)

/-- Compile a combinational `QFns` package to `AigerSeq` (`L = 0`). -/
def compileQFnsToAigSeq {In Out : QType} (fs : ∀ var fn, QFns var fn In Out) :
    Option AigerSeq :=
  compileWordToAigSeq (flattenQFns fs)

/-- Kernel-fast (`O(N)`) mirror of `compileQFnsToAigSeq`. -/
def fastCompileQFnsToAigSeq {In Out : QType} (fs : ∀ var fn, QFns var fn In Out) :
    Option AigerSeq :=
  fastRevCompileWordToAigSeq (flattenQFns fs)

/-- Compile a sequential `QSeqModule` to `AigerSeq`. -/
def compileQSeqToAigSeq {In State Out : QType} (m : QSeqModule In State Out) :
    Option AigerSeq :=
  compileWordToAigSeq (flattenQSeq m)

/-- Kernel-fast (`O(N)`) mirror of `compileQSeqToAigSeq`. -/
def fastCompileQSeqToAigSeq {In State Out : QType} (m : QSeqModule In State Out) :
    Option AigerSeq :=
  fastRevCompileWordToAigSeq (flattenQSeq m)

/-- Compile a sequential `QSeqModule` (including `m.bads`) to `Aiger19`. -/
def compileQSeqToAig19 {In State Out : QType} (m : QSeqModule In State Out) :
    Option Aiger19 :=
  compileWordToAig19 (flattenQSeq m)

/-- Kernel-fast (`O(N)`) mirror of `compileQSeqToAig19`. -/
def fastCompileQSeqToAig19 {In State Out : QType} (m : QSeqModule In State Out) :
    Option Aiger19 :=
  fastRevCompileWordToAig19 (flattenQSeq m)

/-- Typed Quartz security partition over `In`, `State`, and `Out` bit positions. -/
structure QSecPartition (In State Out : QType) where
  pubPI  : Fin In.size → Bool
  obsPO  : Fin Out.size → Bool
  pubReg : Fin State.size → Bool

/-- Lower a `QSecPartition` to `Cec.Seq.SecPartition ((flattenQSeq m).toSeqCircuit [])`. -/
def QSecPartition.toSecPartition {In State Out : QType}
    (qp : QSecPartition In State Out) (m : QSeqModule In State Out) :
    SecPartition ((flattenQSeq m).toSeqCircuit []) where
  pubPI i := qp.pubPI ⟨i.val, by have := i.isLt; simp [WordModule.toSeqCircuit] at this; omega⟩
  obsPO j := qp.obsPO ⟨j.val, by have := j.isLt; simp [WordModule.toSeqCircuit] at this; omega⟩
  pubReg k := qp.pubReg ⟨k.val, by have := k.isLt; simp [WordModule.toSeqCircuit] at this; omega⟩

/-- Typed Quartz unbounded multi-cycle noninterference: any two reset-valid initial states `s0, s1`
agreeing on `qp.pubReg` and any two input traces `tr0, tr1` agreeing on `qp.pubPI` at every cycle
produce `m.outAt` outputs agreeing on `qp.obsPO` at every cycle `k : Nat`. -/
def QuartzNonInterference {In State Out : QType}
    (m : QSeqModule In State Out) (qp : QSecPartition In State Out) : Prop :=
  ∀ (s0 s1 : State.interp),
    m.initState.matchesState s0 →
    m.initState.matchesState s1 →
    AgreeOn qp.pubReg (qtypeToBits State s0) (qtypeToBits State s1) →
    ∀ (tr0 tr1 : Nat → In.interp),
      (∀ t, AgreeOn qp.pubPI (qtypeToBits In (tr0 t)) (qtypeToBits In (tr1 t))) →
      ∀ k : Nat, AgreeOn qp.obsPO (qtypeToBits Out (m.outAt s0 tr0 k))
        (qtypeToBits Out (m.outAt s1 tr1 k))

end

public section

/-! ## 2. Marshaling & Fast-Compilation Bridge Lemmas -/

private theorem bitsToBitVec_getLsbD {w : Nat} (bv : BitVec w) :
    bitsToBitVec w (fun i : Fin w => bv.getLsbD i.val) = bv := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_bitsToBitVec]
  simp [hi]

theorem qtypeOfBits_qtypeToBits (t : QType) (v : t.interp) :
    qtypeOfBits t (qtypeToBits t v) = v := by
  unfold qtypeOfBits qtypeToBits
  rw [bitsToBitVec_getLsbD, QType.unpack_pack]

theorem sum_singleton (w : Nat) : [w].sum = w := by simp

private theorem bits_cast_packBits_singleton {n : Nat} (t : QType)
    (h1 : n = [t.size].sum) (h2 : n = t.size) (v : t.interp) :
    Bits.cast h1.symm (packBits (ws := [t.size]) (t.pack v, ())) =
      Bits.cast h2.symm (qtypeToBits t v) := by
  subst h2
  funext i
  simp only [Bits.cast, packBits, qtypeToBits, Fin.val_cast, i.isLt, ↓reduceDIte]

private theorem unpackBits_singleton_eq_qtypeOfBits {n : Nat} (t : QType)
    (h1 : n = [t.size].sum) (h2 : n = t.size) (bs : Bits n) :
    t.unpack (unpackBits (ws := [t.size]) (Bits.cast h1 bs)).1 =
      qtypeOfBits t (Bits.cast h2 bs) := by
  rfl

theorem fastCompileQFnsToAigSeq_eq {In Out : QType} (fs : ∀ var fn, QFns var fn In Out)
    {g : AigerSeq} (h : fastCompileQFnsToAigSeq fs = some g) :
    compileQFnsToAigSeq fs = some g :=
  fastRevCompileWordToAigSeq_eq (flattenQFns fs) h

theorem fastCompileQSeqToAigSeq_eq {In State Out : QType} (m : QSeqModule In State Out)
    {g : AigerSeq} (h : fastCompileQSeqToAigSeq m = some g) :
    compileQSeqToAigSeq m = some g :=
  fastRevCompileWordToAigSeq_eq (flattenQSeq m) h

theorem fastCompileQSeqToAig19_eq {In State Out : QType} (m : QSeqModule In State Out)
    {h19 : Aiger19} (h : fastCompileQSeqToAig19 m = some h19) :
    compileQSeqToAig19 m = some h19 :=
  fastRevCompileWordToAig19_eq (flattenQSeq m) h

/-! ## 3. Combinational Quartz CEC & `Cec.Netlist` Equivalence (`quartzComb_eq_*`) -/

/-- Zero-axiom (`<= std3`) combinational equivalence of two Quartz `QFns` specifications closed by
`BvFraigVerify.verifyCecFraig`. -/
theorem quartzComb_eq_of_fraig {In Out : QType}
    (fs1 fs2 : ∀ var fn, QFns var fn In Out)
    (hwf1 : QFns.Wf fs1) (hwf2 : QFns.Wf fs2)
    {g1 g2 : AigerSeq}
    (hc1 : compileWordToAigSeq (flattenQFns fs1) = some g1)
    (hc2 : compileWordToAigSeq (flattenQFns fs2) = some g2)
    (hchk : checkMergePairWf g1.toAig g1.outs.toList g2.toAig g2.outs.toList = true)
    (fuel : Nat) (steps : List FraigStep)
    (hver : verifyCecFraig fuel
      (mergeMiterProb g1.toAig g1.outs.toList g2.toAig g2.outs.toList) steps = true) :
    ∀ x : In.interp,
      (fs1 QType.interp QType.interpFn).interp x =
        (fs2 QType.interp QType.interpFn).interp x := by
  intro x
  have heq := wordComb_eq_of_fraig (flattenQFns fs1) (flattenQFns fs2)
    (flattenQFns_checkWf fs1 hwf1) (flattenQFns_checkWf fs2 hwf2) hc1 hc2 hchk fuel steps hver
    (In.pack x, ())
  rw [flattenQFns_sound fs1 hwf1 x, flattenQFns_sound fs2 hwf2 x] at heq
  exact QType.pack_inj (congrArg Prod.fst heq)

/-- Zero-axiom (`<= std3`) combinational equivalence between a Quartz `QFns` reference specification
and a structural gate-level `ElabNetlist` (`Cec.Netlist.lowerElabToAig_sound`), closed by
`BvFraigVerify.verifyCecFraig`. -/
theorem quartzComb_eq_netlist {In Out : QType}
    (fs : ∀ var fn, QFns var fn In Out) (hwf : QFns.Wf fs)
    {g : AigerSeq} (hc : compileWordToAigSeq (flattenQFns fs) = some g)
    {nl : ElabNetlist} (hnlWf : checkElabWf nl = true)
    {aig : Aig} {nextLits outLits : Array UInt32}
    (hlow : lowerElabToAig nl = .ok (aig, nextLits, outLits))
    (hIn : nl.piIds.size = In.size) (hReg : nl.flops.size = 0) (hOut : nl.poSigs.size = Out.size)
    (hchk : checkMergePairWf g.toAig g.outs.toList aig outLits.toList = true)
    (fuel : Nat) (steps : List FraigStep)
    (hver : verifyCecFraig fuel
      (mergeMiterProb g.toAig g.outs.toList aig outLits.toList) steps = true) :
    ∀ (x : In.interp) (st : Bits nl.flops.size),
      qtypeOfBits Out (Bits.cast hOut
        (evalNetlistOut nl (Bits.cast hIn.symm (qtypeToBits In x)) st)) =
        (fs QType.interp QType.interpFn).interp x := by
  have hIn' : nl.piIds.size = [In.size].sum := hIn.trans (sum_singleton In.size).symm
  have hOut' : nl.poSigs.size = [Out.size].sum := hOut.trans (sum_singleton Out.size).symm
  intro x st
  have hword := wordComb_eq_elabNetlist_of_fraig (flattenQFns fs) (flattenQFns_checkWf fs hwf)
    hc hnlWf hlow hIn' hReg hOut' hchk fuel steps hver (In.pack x, ()) st
  rw [flattenQFns_sound fs hwf x, bits_cast_packBits_singleton In hIn' hIn x] at hword
  have hfst := congrArg (fun p => Out.unpack p.1) hword
  dsimp only at hfst
  rwa [unpackBits_singleton_eq_qtypeOfBits Out hOut' hOut, QType.unpack_pack] at hfst

/-- Zero-axiom (`<= std3`) combinational equivalence between a Quartz `QFns` reference specification
and a parsed structural `NetlistModule` (`lowerNetlist vmod lib = .ok lc`). -/
theorem quartzComb_eq_loweredNetlist {In Out : QType}
    (fs : ∀ var fn, QFns var fn In Out) (hwf : QFns.Wf fs)
    {g : AigerSeq} (hc : compileWordToAigSeq (flattenQFns fs) = some g)
    {vmod : NetlistModule} {lib : CellLib} {lc : LoweredCircuit}
    (hlow : lowerNetlist vmod lib = .ok lc)
    (hIn : lc.elabNet.piIds.size = In.size) (hReg : lc.elabNet.flops.size = 0)
    (hOut : lc.elabNet.poSigs.size = Out.size)
    (hchk : checkMergePairWf g.toAig g.outs.toList lc.aig lc.outLits.toList = true)
    (fuel : Nat) (steps : List FraigStep)
    (hver : verifyCecFraig fuel
      (mergeMiterProb g.toAig g.outs.toList lc.aig lc.outLits.toList) steps = true) :
    ∀ (x : In.interp) (st : Bits lc.elabNet.flops.size),
      qtypeOfBits Out (Bits.cast hOut
        (evalNetlistOut lc.elabNet (Bits.cast hIn.symm (qtypeToBits In x)) st)) =
        (fs QType.interp QType.interpFn).interp x := by
  have hIn' : lc.elabNet.piIds.size = [In.size].sum := hIn.trans (sum_singleton In.size).symm
  have hOut' : lc.elabNet.poSigs.size = [Out.size].sum := hOut.trans (sum_singleton Out.size).symm
  intro x st
  have hword := wordComb_eq_loweredNetlist_of_fraig (flattenQFns fs) (flattenQFns_checkWf fs hwf)
    hc hlow hIn' hReg hOut' hchk fuel steps hver (In.pack x, ()) st
  rw [flattenQFns_sound fs hwf x, bits_cast_packBits_singleton In hIn' hIn x] at hword
  have hfst := congrArg (fun p => Out.unpack p.1) hword
  dsimp only at hfst
  rwa [unpackBits_singleton_eq_qtypeOfBits Out hOut' hOut, QType.unpack_pack] at hfst

/-! ## 4. Sequential Quartz → `Cec.Netlist` & `CecFrontDoor19` Equivalence
  (`quartzSeq_traceEquiv_*`) -/

/-- Zero-axiom (`<= std3`) single-step, `SeqCircuit` `TraceEquiv`, and multi-cycle `stateAt`/`outAt`
equivalence between a Quartz `QSeqModule` reference specification and an elaborated structural
gate-level standard-cell & DFF netlist (`Cec.Netlist.lowerElabToAig_sound`), closed by
`BvFraigVerify.verifyCecFraig`. -/
theorem quartzSeq_traceEquiv_netlist {In State Out : QType}
    (m : QSeqModule In State Out) (hwf : m.Wf)
    {g : AigerSeq} (hc : compileWordToAigSeq (flattenQSeq m) = some g)
    {nl : ElabNetlist} (hnlWf : checkElabWf nl = true)
    {aig : Aig} {nextLits outLits : Array UInt32}
    (hlow : lowerElabToAig nl = .ok (aig, nextLits, outLits))
    (hIn : nl.piIds.size = In.size) (hReg : nl.flops.size = State.size)
    (hOut : nl.poSigs.size = Out.size)
    (hOutSz : outLits.size = nl.poSigs.size) (hNextSz : nextLits.size = nl.flops.size)
    (hchk : checkMergePairWf g.toAig (g.outs.toList ++ g.latchNext.toList)
      aig (outLits.toList ++ nextLits.toList) = true)
    (fuel : Nat) (steps : List FraigStep)
    (hver : verifyCecFraig fuel
      (mergeMiterProb g.toAig (g.outs.toList ++ g.latchNext.toList)
        aig (outLits.toList ++ nextLits.toList)) steps = true) :
    let circ := mkElabSeqCircuit nl aig nextLits outLits
    (∀ (st : State.interp) (inp : In.interp),
      qtypeOfBits State (Bits.cast hReg (evalNetlistNext true nl
        (Bits.cast hIn.symm (qtypeToBits In inp))
        (Bits.cast hReg.symm (qtypeToBits State st)))) = (m.stepFn st inp).1 ∧
      qtypeOfBits Out (Bits.cast hOut (evalNetlistOut nl
        (Bits.cast hIn.symm (qtypeToBits In inp))
        (Bits.cast hReg.symm (qtypeToBits State st)))) = (m.stepFn st inp).2) ∧
    TraceEquiv ((flattenQSeq m).toSeqCircuit []) circ
      (hIn.trans (sum_singleton In.size).symm)
      (hOut.trans (sum_singleton Out.size).symm)
      (fun sG sI => Bits.cast (hReg.trans (sum_singleton State.size).symm) sI = sG) ∧
    (∀ (s0 : State.interp) (inputs : Nat → In.interp) (k : Nat),
      qtypeOfBits State (Bits.cast hReg (Cec.Seq.stateAt circ
        (Bits.cast hReg.symm (qtypeToBits State s0))
        (fun t => Bits.cast hIn.symm (qtypeToBits In (inputs t))) k)) = m.stateAt s0 inputs k ∧
      qtypeOfBits Out (Bits.cast hOut (Cec.Seq.runTrace circ
        (Bits.cast hReg.symm (qtypeToBits State s0))
        (fun t => Bits.cast hIn.symm (qtypeToBits In (inputs t))) k).2) = m.outAt s0 inputs k) := by
  have hIn' : nl.piIds.size = [In.size].sum := hIn.trans (sum_singleton In.size).symm
  have hReg' : nl.flops.size = [State.size].sum := hReg.trans (sum_singleton State.size).symm
  have hOut' : nl.poSigs.size = [Out.size].sum := hOut.trans (sum_singleton Out.size).symm
  obtain ⟨hStep, hTE, hTrace⟩ := wordSeq_traceEquiv_elabNetlist_of_fraig (flattenQSeq m)
    (flattenQSeq_checkWf m hwf) hc hnlWf hlow hIn' hReg' hOut' hOutSz hNextSz hchk fuel steps hver
  refine ⟨fun st inp => ?_, hTE, fun s0 inputs k => ?_⟩
  · obtain ⟨hN, hO⟩ := hStep (In.pack inp, ()) (State.pack st, ())
    rw [flattenQSeq_sound m hwf st inp, bits_cast_packBits_singleton In hIn' hIn inp,
      bits_cast_packBits_singleton State hReg' hReg st] at hN hO
    have hN1 := congrArg (fun p => State.unpack p.1) hN
    have hO1 := congrArg (fun p => Out.unpack p.1) hO
    dsimp only at hN1 hO1
    rw [unpackBits_singleton_eq_qtypeOfBits State hReg' hReg, QType.unpack_pack] at hN1
    rw [unpackBits_singleton_eq_qtypeOfBits Out hOut' hOut, QType.unpack_pack] at hO1
    exact ⟨hN1, hO1⟩
  · let circ := mkElabSeqCircuit nl aig nextLits outLits
    have hInC : circ.nIn = In.size := hIn
    have hRegC : circ.nReg = State.size := hReg
    have hOutC : circ.nOut = Out.size := hOut
    have hInC' : circ.nIn = [In.size].sum := hIn'
    have hRegC' : circ.nReg = [State.size].sum := hReg'
    have hOutC' : circ.nOut = [Out.size].sum := hOut'
    obtain ⟨hStK, hOutK⟩ :=
      hTrace (State.pack s0, ()) (fun t => (In.pack (inputs t), ())) k
    have htrEq : (fun t => Bits.cast hInC'.symm (packBits (ws := [In.size])
        (In.pack (inputs t), ()))) =
        (fun t => Bits.cast hInC.symm (qtypeToBits In (inputs t))) := by
      funext t; exact bits_cast_packBits_singleton In hInC' hInC (inputs t)
    have hs0Eq : Bits.cast hRegC'.symm (packBits (ws := [State.size]) (State.pack s0, ())) =
        Bits.cast hRegC.symm (qtypeToBits State s0) :=
      bits_cast_packBits_singleton State hRegC' hRegC s0
    rw [WordModule.stepN, flattenQSeq_stateAt m hwf s0 inputs k, hs0Eq, htrEq] at hStK
    rw [flattenQSeq_outAt m hwf s0 inputs k, hs0Eq, htrEq] at hOutK
    have hSt1 := congrArg (fun p => State.unpack p.1) hStK
    have hOut1 := congrArg (fun p => Out.unpack p.1) hOutK
    exact ⟨hSt1.trans (QType.unpack_pack State _), hOut1.trans (QType.unpack_pack Out _)⟩

/-- Zero-axiom (`<= std3`) sequential step & `TraceEquiv` between a Quartz `QSeqModule` and a
parsed structural `NetlistModule` (`lowerNetlist vmod lib = .ok lc`). -/
theorem quartzSeq_traceEquiv_loweredNetlist {In State Out : QType}
    (m : QSeqModule In State Out) (hwf : m.Wf)
    {g : AigerSeq} (hc : compileWordToAigSeq (flattenQSeq m) = some g)
    {vmod : NetlistModule} {lib : CellLib} {lc : LoweredCircuit}
    (hlow : lowerNetlist vmod lib = .ok lc)
    (hIn : lc.elabNet.piIds.size = In.size) (hReg : lc.elabNet.flops.size = State.size)
    (hOut : lc.elabNet.poSigs.size = Out.size)
    (hOutSz : lc.outLits.size = lc.elabNet.poSigs.size)
    (hNextSz : lc.nextLits.size = lc.elabNet.flops.size)
    (hchk : checkMergePairWf g.toAig (g.outs.toList ++ g.latchNext.toList)
      lc.aig (lc.outLits.toList ++ lc.nextLits.toList) = true)
    (fuel : Nat) (steps : List FraigStep)
    (hver : verifyCecFraig fuel
      (mergeMiterProb g.toAig (g.outs.toList ++ g.latchNext.toList)
        lc.aig (lc.outLits.toList ++ lc.nextLits.toList)) steps = true) :
    (∀ (st : State.interp) (inp : In.interp),
      qtypeOfBits State (Bits.cast hReg (evalNetlistNext true lc.elabNet
        (Bits.cast hIn.symm (qtypeToBits In inp))
        (Bits.cast hReg.symm (qtypeToBits State st)))) = (m.stepFn st inp).1 ∧
      qtypeOfBits Out (Bits.cast hOut (evalNetlistOut lc.elabNet
        (Bits.cast hIn.symm (qtypeToBits In inp))
        (Bits.cast hReg.symm (qtypeToBits State st)))) = (m.stepFn st inp).2) ∧
    TraceEquiv ((flattenQSeq m).toSeqCircuit []) lc.toSeqCircuit
      (hIn.trans (sum_singleton In.size).symm)
      (hOut.trans (sum_singleton Out.size).symm)
      (fun sG sI => Bits.cast (hReg.trans (sum_singleton State.size).symm) sI = sG) := by
  have hIn' : lc.elabNet.piIds.size = [In.size].sum := hIn.trans (sum_singleton In.size).symm
  have hReg' : lc.elabNet.flops.size = [State.size].sum :=
    hReg.trans (sum_singleton State.size).symm
  have hOut' : lc.elabNet.poSigs.size = [Out.size].sum := hOut.trans (sum_singleton Out.size).symm
  obtain ⟨hStep, hTE⟩ := wordSeq_traceEquiv_loweredNetlist_of_fraig (flattenQSeq m)
    (flattenQSeq_checkWf m hwf) hc hlow hIn' hReg' hOut' hOutSz hNextSz hchk fuel steps hver
  refine ⟨fun st inp => ?_, hTE⟩
  obtain ⟨hN, hO⟩ := hStep (In.pack inp, ()) (State.pack st, ())
  rw [flattenQSeq_sound m hwf st inp, bits_cast_packBits_singleton In hIn' hIn inp,
    bits_cast_packBits_singleton State hReg' hReg st] at hN hO
  have hN1 := congrArg (fun p => State.unpack p.1) hN
  have hO1 := congrArg (fun p => Out.unpack p.1) hO
  dsimp only at hN1 hO1
  rw [unpackBits_singleton_eq_qtypeOfBits State hReg' hReg, QType.unpack_pack] at hN1
  rw [unpackBits_singleton_eq_qtypeOfBits Out hOut' hOut, QType.unpack_pack] at hO1
  exact ⟨hN1, hO1⟩

/-- Zero-axiom (`<= std3`) sequential `TraceEquiv` between two `QSeqModule`s under an `RMap`. -/
theorem quartzSeq_traceEquiv_of_fraig {In State1 State2 Out : QType}
    (m1 : QSeqModule In State1 Out) (m2 : QSeqModule In State2 Out)
    (hwf1 : m1.Wf) (hwf2 : m2.Wf)
    {g1 g2 : AigerSeq}
    (hc1 : compileWordToAigSeq (flattenQSeq m1) = some g1)
    (hc2 : compileWordToAigSeq (flattenQSeq m2) = some g2)
    {rm : RMap} (hrm : rm.Wf g1.I g1.L g2.L)
    {p : CecProb} (hp : buildStepMiterProb g1 g2 rm = some p)
    (fuel : Nat) (steps : List FraigStep)
    (hver : verifyCecFraig fuel p steps = true) :
    ∃ (hrm' : rm.Wf [In.size].sum [State1.size].sum [State2.size].sum),
      TraceEquiv ((flattenQSeq m1).toSeqCircuit rm.piConsts)
        ((flattenQSeq m2).toSeqCircuit rm.piConsts)
        rfl rfl (rm.toRegCorr [State1.size].sum [State2.size].sum hrm').Rel :=
  wordSeq_traceEquiv_of_fraig (flattenQSeq m1) (flattenQSeq m2)
    (flattenQSeq_checkWf m1 hwf1) (flattenQSeq_checkWf m2 hwf2) hc1 hc2 hrm hp fuel steps hver

/-- `CecFrontDoor19` sequential `TraceEquiv` from reset (`Aiger19` + `RMAP1` + `ResetCompat`) for a
Quartz `QSeqModule` (`<= std3`, zero initial-state correspondence hypothesis). -/
theorem quartzSeq_traceEquiv_from_reset_of_fd19Accept {In State Out : QType}
    (m : QSeqModule In State Out) (hwf : m.Wf) {g0 : AigerSeq}
    (hc : compileWordToAigSeq (flattenQSeq m) = some g0) (hO32 : [Out.size].sum < 2 ^ 32)
    {rm : RMap} {L1 : Nat} (hrmWf : rm.Wf [In.size].sum [State.size].sum L1)
    (hL1 : L1 < 2 ^ 32) (hNP : rm.piConsts.length < 2 ^ 32)
    {aig1Bs : List UInt8}
    (hfd19 : ∃ (h0 h1 : Aiger19) (rm' : RMap) (p : CecProb)
        (hrm' : rm'.Wf h0.base.I h0.base.L h1.base.L),
      parseAiger19 (encodeAigerSeq g0) = some h0 ∧
      parseAiger19 aig1Bs = some h1 ∧
      h0.cons.size = 0 ∧ h1.cons.size = 0 ∧
      parseRMap (encodeRMapFull rm) h0.base.I h0.base.L h1.base.L = some rm' ∧
      ResetCompat h0.base h1.base rm' ∧
      buildStepMiterProb h0.base h1.base rm' = some p ∧
      h0.base.I = h1.base.I ∧ h0.base.O = h1.base.O ∧
      ∃ (hIn : h1.base.I = h0.base.I) (hOut : h1.base.O = h0.base.O),
        TraceEquiv (h0.base.toSeqCircuit rm'.piConsts) (h1.base.toSeqCircuit rm'.piConsts)
          hIn hOut (rm'.toRegCorr h0.base.L h1.base.L hrm').Rel) :
    ∃ h1 : Aiger19, parseAiger19 aig1Bs = some h1 ∧ h1.cons.size = 0 ∧
      ResetCompat g0 h1.base rm ∧
      ∃ (hIn : h1.base.I = [In.size].sum) (hOut : h1.base.O = [Out.size].sum),
        TraceEquiv ((flattenQSeq m).toSeqCircuit rm.piConsts) (h1.base.toSeqCircuit rm.piConsts)
          hIn hOut (fun _ _ => True) :=
  wordSeq_traceEquiv_from_reset_of_fd19Accept (flattenQSeq m) (flattenQSeq_checkWf m hwf)
    hc hO32 hrmWf hL1 hNP hfd19

/-! ## 5. Unbounded Inductive-Invariant Safety (`Cec.IndInv.Model` → `QSeqModule.badAt = false`) -/

/-- Zero-axiom (`<= std3`) per-property unbounded safety theorem for a `QSeqModule`: verifying
`indInvProb h inv = some p` with `verifyCecFraig` proves both `(flattenQSeq m).Safe inv.prop` and
that `m.bads[inv.prop]` evaluates to `0#1` at every cycle `k : Nat` from any reset-valid initial
state `s0`. -/
theorem quartzSeq_safeProp_of_indInv {In State Out : QType}
    (m : QSeqModule In State Out) (hwf : m.Wf)
    {h : Aiger19} (hc : compileWordToAig19 (flattenQSeq m) = some h)
    {inv : IndInv} (hInvChk : checkIndInvWf h.base.L inv = true)
    (hprop : inv.prop < m.bads.length)
    {p : CecProb} (hp : indInvProb h inv = some p)
    (fuel : Nat) (steps : List FraigStep)
    (hver : verifyCecFraig fuel p steps = true) :
    (flattenQSeq m).Safe inv.prop ∧
    (∀ (k : Nat) (s0 : State.interp) (inputs : Nat → In.interp),
      m.initState.matchesState s0 →
      ((m.bads[inv.prop]'hprop) QType.interp QType.interpFn).interp
        (m.stateAt s0 inputs k, inputs k) = 0#1) := by
  have hpropSz : inv.prop < (flattenQSeq m).badSlots.size := by
    rw [flattenQSeq_badSlots_size m hwf]; exact hprop
  have hSafe := wordSeq_safe_of_indInv (flattenQSeq m) (flattenQSeq_checkWf m hwf)
    hc hInvChk hpropSz hp fuel steps hver
  refine ⟨hSafe, fun k s0 inputs hinit => ?_⟩
  have hbadF := hSafe k (State.pack s0, ()) (fun t => (In.pack (inputs t), ()))
    (flattenQSeq_initOk_of_matchesState m s0 hinit)
  rw [flattenQSeq_badAt m hwf s0 inputs hprop k] at hbadF
  rcases QType.bool_cases (((m.bads[inv.prop]'hprop) QType.interp QType.interpFn).interp
      (m.stateAt s0 inputs k, inputs k)) with h0 | h1
  · exact h0
  · rw [h1] at hbadF; cases hbadF

/-- Zero-axiom (`<= std3`) unbounded safety theorem for a single-property `QSeqModule`
(`m.bads.length = 1`, `inv.prop = 0`): proves `(flattenQSeq m).Safe 0` AND
`∀ k s0 inputs, m.initState.matchesState s0 → m.badAt s0 inputs k = false`! -/
theorem quartzSeq_safe_of_indInv {In State Out : QType}
    (m : QSeqModule In State Out) (hwf : m.Wf)
    (hbads1 : m.bads.length = 1)
    {h : Aiger19} (hc : compileWordToAig19 (flattenQSeq m) = some h)
    {inv : IndInv} (hprop0 : inv.prop = 0) (hInvChk : checkIndInvWf h.base.L inv = true)
    {p : CecProb} (hp : indInvProb h inv = some p)
    (fuel : Nat) (steps : List FraigStep)
    (hver : verifyCecFraig fuel p steps = true) :
    (flattenQSeq m).Safe 0 ∧
    (∀ (k : Nat) (s0 : State.interp) (inputs : Nat → In.interp),
      m.initState.matchesState s0 → m.badAt s0 inputs k = false) := by
  have hprop : inv.prop < m.bads.length := by omega
  obtain ⟨hSafeW, hSafeQ⟩ :=
    quartzSeq_safeProp_of_indInv m hwf hc hInvChk hprop hp fuel steps hver
  refine ⟨hprop0 ▸ hSafeW, fun k s0 inputs hinit => ?_⟩
  have h0 := hSafeQ k s0 inputs hinit
  unfold QSeqModule.badAt
  cases hb : m.bads with
  | nil => simp [hb] at hbads1
  | cons b0 rest =>
      have hrest : rest = [] := by
        cases rest with
        | nil => rfl
        | cons _ _ => simp [hb] at hbads1
      subst hrest
      have hget : m.bads[inv.prop]'hprop = b0 := by simp [hb, hprop0]
      rw [hget] at h0
      simp [h0]

/-- `CEC2` / `INV1` wire-certificate safety bridge for `QSeqModule` (`<= std3`). -/
theorem quartzSeq_safeProp_of_indInv_cecAccept {In State Out : QType}
    (m : QSeqModule In State Out) (hwf : m.Wf)
    {h : Aiger19} (hc : compileWordToAig19 (flattenQSeq m) = some h)
    {invBs : List UInt8} {inv : IndInv}
    (hparseInv : parseIndInv invBs h.base.L = some inv)
    (hprop : inv.prop < m.bads.length)
    {p : CecProb} (hp : indInvProb h inv = some p)
    {probBs : List UInt8} (henc : probBs = encodeCecProbOf p)
    (hcec : ∃ p' : CecProb, parseCecProb probBs = some p' ∧ MiterEquiv p'.toMiter) :
    (flattenQSeq m).Safe inv.prop ∧
    (∀ (k : Nat) (s0 : State.interp) (inputs : Nat → In.interp),
      m.initState.matchesState s0 →
      ((m.bads[inv.prop]'hprop) QType.interp QType.interpFn).interp
        (m.stateAt s0 inputs k, inputs k) = 0#1) := by
  have hpropSz : inv.prop < (flattenQSeq m).badSlots.size := by
    rw [flattenQSeq_badSlots_size m hwf]; exact hprop
  have hSafe := wordSeq_safe_of_indInv_cecAccept (flattenQSeq m) (flattenQSeq_checkWf m hwf)
    hc hparseInv hpropSz hp henc hcec
  refine ⟨hSafe, fun k s0 inputs hinit => ?_⟩
  have hbadF := hSafe k (State.pack s0, ()) (fun t => (In.pack (inputs t), ()))
    (flattenQSeq_initOk_of_matchesState m s0 hinit)
  rw [flattenQSeq_badAt m hwf s0 inputs hprop k] at hbadF
  rcases QType.bool_cases (((m.bads[inv.prop]'hprop) QType.interp QType.interpFn).interp
      (m.stateAt s0 inputs k, inputs k)) with h0 | h1
  · exact h0
  · rw [h1] at hbadF; cases hbadF

/-! ## 6. 2-Copy Self-Composition Hardware Noninterference (`Cec.Seq.SelfComp`) -/

private theorem traceNonInterference_implies_quartzNonInterference {In State Out : QType}
    (m : QSeqModule In State Out) (hwf : m.Wf) (qp : QSecPartition In State Out)
    (hTNI : TraceNonInterference ((flattenQSeq m).toSeqCircuit []) (qp.toSecPartition m)) :
    QuartzNonInterference m qp := by
  intro s0 s1 hs0 hs1 hAgReg tr0 tr1 hAgPI k
  let c := (flattenQSeq m).toSeqCircuit []
  let bS0 : Bits c.nReg := packBits (ws := [State.size]) (State.pack s0, ())
  let bS1 : Bits c.nReg := packBits (ws := [State.size]) (State.pack s1, ())
  let bTr0 : Nat → Bits c.nIn := fun t => packBits (ws := [In.size]) (In.pack (tr0 t), ())
  let bTr1 : Nat → Bits c.nIn := fun t => packBits (ws := [In.size]) (In.pack (tr1 t), ())
  have hInit0 : c.initOk bS0 := flattenQSeq_initOk_of_matchesState m s0 hs0
  have hInit1 : c.initOk bS1 := flattenQSeq_initOk_of_matchesState m s1 hs1
  have hReg01 : AgreeOn (qp.toSecPartition m).pubReg bS0 bS1 := by
    intro i hi
    have hiLt : i.val < State.size := by
      have := i.isLt; simp [WordModule.toSeqCircuit] at this; omega
    have hq := hAgReg ⟨i.val, hiLt⟩ hi
    simpa [bS0, bS1, packBits, qtypeToBits, hiLt] using hq
  have hPI01 : ∀ t, AgreeOn (qp.toSecPartition m).pubPI (bTr0 t) (bTr1 t) := by
    intro t i hi
    have hiLt : i.val < In.size := by
      have := i.isLt; simp [WordModule.toSeqCircuit] at this; omega
    have hq := hAgPI t ⟨i.val, hiLt⟩ hi
    simpa [bTr0, bTr1, packBits, qtypeToBits, hiLt] using hq
  have hAss0 : ∀ t, c.assume (bTr0 t) (Cec.Seq.stateAt c bS0 bTr0 t) :=
    fun _ _ hcMem => nomatch hcMem
  have hAss1 : ∀ t, c.assume (bTr1 t) (Cec.Seq.stateAt c bS1 bTr1 t) :=
    fun _ _ hcMem => nomatch hcMem
  have hObs := hTNI bS0 bS1 hInit0 hInit1 hReg01 trivial bTr0 bTr1 hPI01 hAss0 hAss1
    (fun _ => trivial) (fun _ => trivial) k
  intro j hj
  have hjSum : j.val < c.nOut := by simp [c, WordModule.toSeqCircuit, j.isLt]
  have hjEq := hObs ⟨j.val, hjSum⟩ hj
  rw [WordModule.toSeqCircuit_runTrace_snd (flattenQSeq m) [] (State.pack s0, ())
        (fun t => (In.pack (tr0 t), ())) k,
      WordModule.toSeqCircuit_runTrace_snd (flattenQSeq m) [] (State.pack s1, ())
        (fun t => (In.pack (tr1 t), ())) k,
      flattenQSeq_outAt m hwf s0 tr0 k,
      flattenQSeq_outAt m hwf s1 tr1 k] at hjEq
  simpa [packBits, qtypeToBits, j.isLt] using hjEq

/-- Zero-axiom (`<= std3`) unbounded hardware noninterference theorem for a Quartz `QSeqModule`:
closing `cecProbOfMiter (selfCompMiter ...)` with `BvFraigVerify.verifyCecFraig` establishes both
`TraceNonInterference ((flattenQSeq m).toSeqCircuit []) (qp.toSecPartition m)` AND typed
`QuartzNonInterference m qp`! -/
theorem quartzSeq_nonInterference {In State Out : QType}
    (m : QSeqModule In State Out) (hwf : m.Wf)
    {g : AigerSeq} (hc : compileWordToAigSeq (flattenQSeq m) = some g)
    (qp : QSecPartition In State Out)
    (hBound : 2 * scNodeBound
      (wordToSeqAig (flattenQSeq m) (flattenQSeq_checkWf m hwf) hc
        (qp.toSecPartition m) (fun _ _ => trivial)) 0 < 4294967296)
    (hpWf : checkCecProbWf (cecProbOfMiter (selfCompMiter
      (wordToSeqAig (flattenQSeq m) (flattenQSeq_checkWf m hwf) hc
        (qp.toSecPartition m) (fun _ _ => trivial)))) = true)
    (fuel : Nat) (steps : List FraigStep)
    (hver : verifyCecFraig fuel (cecProbOfMiter (selfCompMiter
      (wordToSeqAig (flattenQSeq m) (flattenQSeq_checkWf m hwf) hc
        (qp.toSecPartition m) (fun _ _ => trivial)))) steps = true) :
    TraceNonInterference ((flattenQSeq m).toSeqCircuit []) (qp.toSecPartition m) ∧
    QuartzNonInterference m qp := by
  have hTNI := wordSeq_nonInterference_of_fraig (flattenQSeq m) (flattenQSeq_checkWf m hwf)
    hc (qp.toSecPartition m) (fun _ _ => trivial) hBound hpWf fuel steps hver
  exact ⟨hTNI, traceNonInterference_implies_quartzNonInterference m hwf qp hTNI⟩

/-- Lift `MiterEquiv` on `selfCompMiterWithInv` with a 2-copy `InvAig` relational invariant
directly to `TraceNonInterferenceWithInv ((flattenQSeq m).toSeqCircuit []) p Inv` (`<= std3`). -/
theorem quartzSeq_nonInterference_with_inv {In State Out : QType}
    (m : QSeqModule In State Out) (hwf : m.Wf)
    {g : AigerSeq} (hc : compileWordToAigSeq (flattenQSeq m) = some g)
    (p : SecPartition ((flattenQSeq m).toSeqCircuit []))
    (hpub : ∀ inp st, p.pubAssume inp st)
    {Inv : Bits ((flattenQSeq m).toSeqCircuit []).nReg →
           Bits ((flattenQSeq m).toSeqCircuit []).nReg → Prop}
    (inv : InvAig ((flattenQSeq m).toSeqCircuit []) Inv)
    (hBound : 2 * scNodeBound
      (wordToSeqAig (flattenQSeq m) (flattenQSeq_checkWf m hwf) hc p hpub)
      inv.aig.nodes.size < 4294967296)
    (hm : MiterEquiv (selfCompMiterWithInv
      (wordToSeqAig (flattenQSeq m) (flattenQSeq_checkWf m hwf) hc p hpub) inv)) :
    TraceNonInterferenceWithInv ((flattenQSeq m).toSeqCircuit []) p Inv :=
  wordSeq_nonInterference_with_inv (flattenQSeq m) (flattenQSeq_checkWf m hwf)
    hc p hpub inv hBound hm

/-! ## 7. Algebraic Multiplier Verification Bridges (`Arisca`) -/

/-- Direct `Arisca` unsigned-multiplier (`spec = 0#32`) bridge for Quartz (`<= std3`):
proves that any combinational `AigerSeq` certified by `ariscaCircuitProp 0#32 g.toArisca`
computes the exact denotation of a Quartz `(.pair (.bits w) (.bits w)) → (.bits outW)` unsigned
multiplier `fs`. -/
theorem quartzMul_eq_of_arisca {w outW : Nat}
    (fs : ∀ var fn, QFns var fn (.pair (.bits w) (.bits w)) (.bits outW))
    (hspec : ∀ a b : BitVec w,
      (fs QType.interp QType.interpFn).interp (a, b) = BitVec.ofNat outW (a.toNat * b.toNat))
    {g : AigerSeq} (hwf : g.Wf) (hL : g.L = 0) (hI : g.I = w + w) (hO : g.O = outW)
    (har : ariscaCircuitProp 0#32 g.toArisca) :
    ∀ (x : (QType.pair (.bits w) (.bits w)).interp),
      qtypeOfBits (.bits outW) (Bits.cast hO (evalCombBits g
        (Bits.cast hI.symm (qtypeToBits (.pair (.bits w) (.bits w)) x)))) =
        (fs QType.interp QType.interpFn).interp x := by
  intro ⟨a, b⟩
  have hmul := wordMul_eq_of_ariscaUnsigned hwf hL hI hO har b a
  have hInEq :
      Bits.cast (by simp [hI]) (packBits (ws := [w, w]) (b, a, ())) =
      Bits.cast hI.symm (qtypeToBits (.pair (.bits w) (.bits w)) (a, b)) := by
    funext i
    dsimp only [Bits.cast, qtypeToBits]
    change packBits (ws := [w, w]) (b, a, ()) ⟨i.val, _⟩ = (a ++ b).getLsbD i.val
    by_cases hlt : i.val < w
    · simp [packBits, BitVec.getLsbD_append, hlt]
    · have := i.isLt
      have hi2 : i.val - w < w := by omega
      simp [packBits, BitVec.getLsbD_append, hlt, hi2]
  rw [hInEq] at hmul
  have hfst := congrArg Prod.fst hmul
  have houtEq : (unpackBits (ws := [outW]) (Bits.cast (hO.trans (sum_singleton outW).symm)
      (evalCombBits g (Bits.cast hI.symm (qtypeToBits (.pair (.bits w) (.bits w)) (a, b)))))).1 =
      qtypeOfBits (.bits outW) (Bits.cast hO
        (evalCombBits g (Bits.cast hI.symm (qtypeToBits (.pair (.bits w) (.bits w)) (a, b))))) :=
    rfl
  rw [houtEq] at hfst
  rw [hfst, hspec a b]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [← Nat.mul_mod, Nat.mul_comm]

/-- `Arisca` `SPEC_MITER` (`spec = 2#32`) bridge for arbitrary combinational Quartz `QFns` specs
(`outW ≤ 128`, including signed, unsigned, MAC, and mixed-width multipliers; `<= std3`):
symbolically eliminates `Arisca.parseAig` via `arisca_parseAig_encodeAigerSeq`. -/
theorem quartzComb_eq_of_ariscaMiter {In : QType} {outW : Nat}
    (fs : ∀ var fn, QFns var fn In (.bits outW)) (hwf : QFns.Wf fs) (hw : outW ≤ 128)
    {g0 g1 gM : AigerSeq}
    (hc : compileWordToAigSeq (flattenQFns fs) = some g0) (hg1 : g1.Wf)
    (hm : buildAriscaMiterAiger g0 g1 = some gM)
    (har : ∃ ga : Arisca.Aig,
      Arisca.parseAig ((encodeAigerSeq gM).map UInt8.toNat) = some ga ∧
      ariscaCircuitProp 2#32 ga) :
    ∃ (hI : g1.I = In.size) (hO : g1.O = outW),
      ∀ x : In.interp,
        qtypeOfBits (.bits outW) (Bits.cast hO
          (evalCombBits g1 (Bits.cast hI.symm (qtypeToBits In x)))) =
          (fs QType.interp QType.interpFn).interp x := by
  obtain ⟨hI', hO, hword⟩ := wordComb_eq_of_ariscaMiter (flattenQFns fs)
    (flattenQFns_checkWf fs hwf) hw hc hg1 hm har
  have hI : g1.I = In.size := hI'.trans (sum_singleton In.size)
  refine ⟨hI, hO, fun x => ?_⟩
  have hx := hword (In.pack x, ())
  rw [flattenQFns_sound fs hwf x, bits_cast_packBits_singleton In hI' hI x] at hx
  exact congrArg Prod.fst hx

end

end LeanQbe.T.Examples.Quartz.Backend
