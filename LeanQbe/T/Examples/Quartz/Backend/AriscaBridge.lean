/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Syntax
public import LeanQbe.T.Examples.Quartz.Transform
public import LeanQbe.T.Examples.Quartz.Wf
public import LeanQbe.T.Examples.Quartz.Backend.BitsPack
public import LeanQbe.T.Examples.Quartz.Backend.WordNetlist
public import LeanQbe.T.Examples.Quartz.Backend.Flatten
public import LeanQbe.T.Examples.Quartz.Backend.FlattenLemmas
public import LeanQbe.T.Examples.Quartz.Backend.Bitblast
public import LeanQbe.T.Examples.Quartz.Backend.BitblastLemmas
public import LeanQbe.T.Examples.Quartz.Backend.FastEncode
public import LeanQbe.T.Examples.Quartz.Backend.FastLower
public import LeanQbe.T.Examples.Quartz.Backend.CecBridge
public import LeanQbe.T.Examples.Quartz.Backend.QuartzCec
public import LeanQbe.T.Examples.Cec.Seq.Model
public import LeanQbe.T.Examples.Cec.Seq.Aiger
public import LeanQbe.T.Examples.Cec.Seq.Aiger19
public import LeanQbe.T.Examples.Cec.Seq.AigerEncode
public import LeanQbe.T.Examples.Cec.Seq.Aiger19Arisca
public import LeanQbe.T.Examples.Cec.Netlist.AigLower
public import LeanQbe.T.Examples.Cec.Netlist.Lower
public import LeanQbe.T.Examples.Arisca.ArtCore
public import LeanQbe.T.Examples.Arisca.ArtCoreB
public import LeanQbe.T.Examples.Arisca.ArtSound
public import LeanQbe.T.Examples.Arisca.ArtSoundB
public import LeanQbe.T.Examples.Arisca.Spec.Sem

/-!
# Clean-Room Quartz → ARiSCA Algebraic Bridge (`Quartz.Backend.AriscaBridge`)

Bridges combinational (`QCombModule` / `QFns`) and sequential (`QSeqModule` step/output/next-state
cones) Quartz circuits as well as structural gate-level netlists (`Cec.Netlist.ElabNetlist` and
`Cec.Netlist.LoweredCircuit`) into `Cec.Seq.Aiger19Arisca` and `Arisca` (`<= std3`, zero `sorry`,
zero untrusted front-end assumptions):
- Supports both square unsigned & signed `w × w → outW` multipliers (`spec = 0` / `spec = 1`,
  `checkArt`, `checkArtB`, `checkWords`, `checkWordsB`) and general algebraic / rectangular
  `N × M → outW` / GF($2^8$) / polynomial arithmetic cones (`spec = 2` `SPEC_MITER`,
  `checkArtMiter`, `checkArtBMiter`, `checkWordsMiter`, `checkWordsBMiter`, `ariscaCircuitProp`).
- Proves bit-exact functional equivalence (`evalNetlistOut = QSpec.eval` and
  `evalCombBits = QSpec.eval`) across `parseAigerSeq`, `parseAiger19`, `encodeAigerSeq`,
  `lowerElabToAig`, and `lowerNetlist`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Backend

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Netlist

@[expose] public section

/-! ## 1. Combinational Quartz Modules & Sequential Cone Extractors -/

/-- Bundled combinational Quartz module parameterized over `(In Out : QType)`. -/
structure QCombModule (In Out : QType) where
  name : String
  body : ∀ var fn, QFns var fn In Out

namespace QCombModule

/-- Well-formedness of a combinational Quartz module via `QFns.Wf`. -/
def Wf {In Out : QType} (m : QCombModule In Out) : Prop :=
  QFns.Wf m.body

/-- Reference functional evaluation in Lean's denotational Quartz semantics. -/
def eval {In Out : QType} (m : QCombModule In Out) (x : In.interp) : Out.interp :=
  (m.body QType.interp QType.interpFn).interp x

/-- Lower to a flat combinational word netlist (`WordCombModule [In.size] [Out.size]`). -/
def flatten {In Out : QType} (m : QCombModule In Out) :
    WordCombModule [In.size] [Out.size] :=
  flattenQFns m.body

/-- Reference compilation to a well-formed combinational `AigerSeq` (`L = 0`). -/
def compileToAigSeq {In Out : QType} (m : QCombModule In Out) : Option AigerSeq :=
  compileQFnsToAigSeq m.body

/-- Fast array-backed compilation to `AigerSeq`. -/
def fastCompileToAigSeq {In Out : QType} (m : QCombModule In Out) : Option AigerSeq :=
  fastCompileQFnsToAigSeq m.body

end QCombModule

/-- Transform the output expression at the leaf `retFn` of a `QFns` definition while preserving
all local helper function bindings (`letFn`). -/
def mapQFnsOut {var : QType → Type} {fn : QType → QType → Type} {a b c : QType}
    (post : var b → QEExpr var fn c) : QFns var fn a b → QFns var fn a c
  | .letFn f arg body cont => .letFn f arg body fun g => mapQFnsOut post (cont g)
  | .retFn f arg body => .retFn f arg fun x => .bind "cone_res" (body x) post

/-- Transform both input and output at the leaf `retFn` of a `QFns` definition while preserving
all local helper function bindings (`letFn`). -/
def mapQFnsLeaf {var : QType → Type} {fn : QType → QType → Type} {a b c d : QType}
    (pre : var c → QExpr var fn a) (post : var b → QEExpr var fn d) :
    QFns var fn a b → QFns var fn c d
  | .letFn f arg body cont => .letFn f arg body fun g => mapQFnsLeaf pre post (cont g)
  | .retFn f arg body => .retFn f arg fun x =>
      .letE "cone_in" (pre x) fun x' =>
      .bind "cone_res" (body x') post

namespace QCombModule

/-- Lift a combinational module to a stateless (`State = .unit`) `QSeqModule`. -/
def toSeqModule {In Out : QType} (m : QCombModule In Out) : QSeqModule In .unit Out where
  name := m.name
  initState := .undef .unit
  step := fun var fn =>
    mapQFnsLeaf
      (fun si => .get (.pairR .unit .hole) (.var si) .tt)
      (fun out => .ret (.binop .mkPair (.const (t := .unit) 0#0) (.var out)))
      (m.body var fn)

end QCombModule

/-- Reinterpret a sequential module's transition+output relation `m.step` as a combinational
`QCombModule (.pair State In) (.pair State Out)`. -/
def qseqStepComb {In State Out : QType} (m : QSeqModule In State Out) :
    QCombModule (.pair State In) (.pair State Out) where
  name := m.name ++ "_step"
  body := m.step

/-- Extract the pure single-cycle output cone `State × In → Out` as a `QCombModule`. -/
def qseqOutConeComb {In State Out : QType} (m : QSeqModule In State Out) :
    QCombModule (.pair State In) Out where
  name := m.name ++ "_out"
  body := fun var fn =>
    mapQFnsOut (fun res => .ret (.get (.pairR State .hole) (.var res) .tt)) (m.step var fn)

/-- Extract the pure single-cycle next-state cone `State × In → State` as a `QCombModule`. -/
def qseqNextStateConeComb {In State Out : QType} (m : QSeqModule In State Out) :
    QCombModule (.pair State In) State where
  name := m.name ++ "_next"
  body := fun var fn =>
    mapQFnsOut (fun res => .ret (.get (.pairL .hole Out) (.var res) .tt)) (m.step var fn)

/-! ## 2. Sequential Cone & Structural Netlist Packaging to Combinational `AigerSeq` -/

/-- Append two bit-vectors `(lo, hi)` putting `lo` in `[0 .. n0)` and `hi` in `[n0 .. n0 + n1)`
(matching `AigerSeq` PI `[0..I)` followed by latch `[I..I+L)` variable order). -/
def appendBitsLoHi {n0 n1 : Nat} (lo : Bits n0) (hi : Bits n1) : Bits (n0 + n1) :=
  fun i =>
    if h : i.val < n0 then lo ⟨i.val, h⟩
    else hi ⟨i.val - n0, by omega⟩

/-- Reinterpret a sequential `AigerSeq` `(I, L, O)` as a pure combinational `AigerSeq`
`(I + L, 0, outs'.size)` with custom output literal array `outs'`. -/
def aigerSeqWithCombOuts (g : AigerSeq) (outs' : Array UInt32) : AigerSeq where
  I := g.I + g.L
  L := 0
  O := outs'.size
  A := g.A
  latchNext := #[]
  latchReset := #[]
  outs := outs'
  ands := g.ands

/-- Extract the combinational output cone `(I + L, 0, O)` of a sequential `AigerSeq`. -/
def combOutConeAig (g : AigerSeq) : AigerSeq :=
  aigerSeqWithCombOuts g g.outs

/-- Extract the combinational next-state cone `(I + L, 0, L)` of a sequential `AigerSeq`. -/
def combNextConeAig (g : AigerSeq) : AigerSeq :=
  aigerSeqWithCombOuts g g.latchNext

/-- Extract the full sequential step cone `(I + L, 0, L + O)` outputting `latchNext ++ outs`. -/
def combStepConeAig (g : AigerSeq) : AigerSeq :=
  aigerSeqWithCombOuts g (g.latchNext ++ g.outs)

/-- Package an elaborated netlist and its lowered `(aig, nextLits, outLits)` into a canonical
`AigerSeq` (normalizing AND operands so `l ≤ r`, checking `I + L + A ≤ aigerMaxM`). -/
def elabToAigerSeq (nl : ElabNetlist) (aig : Bitblast.Ref.Aig)
    (nextLits outLits : Array UInt32)
    (resets : Array LatchReset := nl.defaultLatchResets) : Except String AigerSeq :=
  let I := nl.piIds.size
  let L := nl.flops.size
  let O := nl.poSigs.size
  let A := aig.nodes.size
  if !(I + L + A ≤ aigerMaxM) then
    .error s!"AIGER variable capacity exceeded (M = {I + L + A} > {aigerMaxM})"
  else if resets.size != L then
    .error s!"latch reset count {resets.size} does not match flop count {L}"
  else
    .ok
      { I := I
      , L := L
      , O := O
      , A := A
      , latchNext := nextLits
      , latchReset := resets
      , outs := outLits
      , ands := aig.nodes.map normalizeAndPair }

/-- Package an elaborated netlist and its lowered AIG directly into a 5-field `Aiger19` model. -/
def elabToAiger19 (nl : ElabNetlist) (aig : Bitblast.Ref.Aig)
    (nextLits outLits : Array UInt32)
    (resets : Array LatchReset := nl.defaultLatchResets) : Except String Aiger19 :=
  (elabToAigerSeq nl aig nextLits outLits resets).map Aiger19.ofSeq

/-- Construct an extended PI valuation `Nat → Bool` matching `inp : Bits n` on indices `< n`. -/
def piEnvOfBits {n : Nat} (inp : Bits n) : Nat → Bool :=
  fun i => if h : i < n then inp ⟨i, h⟩ else false

/-- Unsigned or two's-complement signed `n × m → outW` bit-vector multiplier specification. -/
def evalMulBv (signed : Bool) (n m outW : Nat) (a : BitVec n) (b : BitVec m) :
    BitVec outW :=
  if signed then (a.signExtend outW) * (b.signExtend outW)
  else (a.zeroExtend outW) * (b.zeroExtend outW)

end

/-! ## 3. Core `QCombModule`, Sequential Cone & Netlist Packaging Lemmas (`<= std3`) -/

public section

private theorem qexprRel_monoVar {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {Γv1 Γv2 : QVarCtx var1 var2} {Γf : QFnCtx fn1 fn2} {t : QType}
    {e1 : QExpr var1 fn1 t} {e2 : QExpr var2 fn2 t}
    (hsub : Γv1 ⊆ Γv2) (hr : QExprRel Γv1 Γf e1 e2) : QExprRel Γv2 Γf e1 e2 := by
  induction hr with
  | const c => exact .const c
  | var hmem => exact .var (hsub hmem)
  | get p _ _ ihr ihi => exact .get p ihr ihi
  | unop op _ ih => exact .unop op ih
  | binop op _ _ iha ihb => exact .binop op iha ihb
  | ite _ _ _ ihc iha ihb => exact .ite ihc iha ihb
  | call hmem _ ih => exact .call hmem ih

private theorem list_subset_cons_cons {α : Type} {x : α} {xs ys : List α}
    (h : xs ⊆ ys) : (x :: xs) ⊆ (x :: ys) := by
  intro z hz
  rcases List.mem_cons.mp hz with rfl | hz'
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem x (h hz')

private theorem qeexprRel_monoVar {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {Γf : QFnCtx fn1 fn2} {t : QType} {e1 : QEExpr var1 fn1 t} {e2 : QEExpr var2 fn2 t}
    {Γv1 Γv2 : QVarCtx var1 var2}
    (hsub : Γv1 ⊆ Γv2) (hr : QEExprRel Γv1 Γf e1 e2) : QEExprRel Γv2 Γf e1 e2 := by
  induction hr generalizing Γv2 with
  | ret he => exact .ret (qexprRel_monoVar hsub he)
  | letE h ha _ ih =>
    exact .letE h (qexprRel_monoVar hsub ha) fun x1 x2 => ih x1 x2 (list_subset_cons_cons hsub)
  | bind h _ _ iha ihb =>
    exact .bind h (iha hsub) fun x1 x2 => ihb x1 x2 (list_subset_cons_cons hsub)
  | ite hc _ _ iha ihb =>
    exact .ite (qexprRel_monoVar hsub hc) (iha hsub) (ihb hsub)
  | case hs _ _ ihl ihr =>
    exact .case (qexprRel_monoVar hsub hs)
      (fun x1 x2 => ihl x1 x2 (list_subset_cons_cons hsub))
      (fun x1 x2 => ihr x1 x2 (list_subset_cons_cons hsub))
  | upd p hi hs hv =>
    exact .upd p (qexprRel_monoVar hsub hi) (qexprRel_monoVar hsub hs) (qexprRel_monoVar hsub hv)

private theorem qfnsRel_mapOut {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {a b c : QType} (post1 : var1 b → QEExpr var1 fn1 c)
    (post2 : var2 b → QEExpr var2 fn2 c)
    (hpost : ∀ {Γv : QVarCtx var1 var2} {Γf : QFnCtx fn1 fn2} (r1 : var1 b) (r2 : var2 b),
      QEExprRel (⟨b, (r1, r2)⟩ :: Γv) Γf (post1 r1) (post2 r2))
    {Γf : QFnCtx fn1 fn2} {fs1 : QFns var1 fn1 a b} {fs2 : QFns var2 fn2 a b}
    (hrel : QFnsRel Γf fs1 fs2) :
    QFnsRel Γf (mapQFnsOut post1 fs1) (mapQFnsOut post2 fs2) :=
  match hrel with
  | .letFn fnH argH hb hcont =>
    .letFn fnH argH hb fun f1 f2 => qfnsRel_mapOut post1 post2 hpost (hcont f1 f2)
  | .retFn fnH argH hb =>
    .retFn fnH argH fun x1 x2 => .bind "cone_res" (hb x1 x2) hpost

private theorem qfnsRel_mapLeaf {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {a b c d : QType}
    (pre1 : var1 c → QExpr var1 fn1 a) (pre2 : var2 c → QExpr var2 fn2 a)
    (post1 : var1 b → QEExpr var1 fn1 d) (post2 : var2 b → QEExpr var2 fn2 d)
    (hpre : ∀ {Γf : QFnCtx fn1 fn2} (x1 : var1 c) (x2 : var2 c),
      QExprRel [⟨c, (x1, x2)⟩] Γf (pre1 x1) (pre2 x2))
    (hpost : ∀ {Γv : QVarCtx var1 var2} {Γf : QFnCtx fn1 fn2} (r1 : var1 b) (r2 : var2 b),
      QEExprRel (⟨b, (r1, r2)⟩ :: Γv) Γf (post1 r1) (post2 r2))
    {Γf : QFnCtx fn1 fn2} {fs1 : QFns var1 fn1 a b} {fs2 : QFns var2 fn2 a b}
    (hrel : QFnsRel Γf fs1 fs2) :
    QFnsRel Γf (mapQFnsLeaf pre1 post1 fs1) (mapQFnsLeaf pre2 post2 fs2) :=
  match hrel with
  | .letFn fnH argH hb hcont =>
    .letFn fnH argH hb fun f1 f2 => qfnsRel_mapLeaf pre1 pre2 post1 post2 hpre hpost (hcont f1 f2)
  | .retFn fnH argH hb =>
    .retFn fnH argH fun x1 x2 =>
      .letE "cone_in" (hpre x1 x2) fun x'1 x'2 =>
      .bind "cone_res" (qeexprRel_monoVar (fun z hz => by simp_all) (hb x'1 x'2)) hpost

private theorem qfns_mapOut_interp {a b c : QType}
    (post : b.interp → QEExpr QType.interp QType.interpFn c)
    (fs : QFns QType.interp QType.interpFn a b) (x : a.interp) :
    (mapQFnsOut post fs).interp x = (post (fs.interp x)).interp := by
  match fs with
  | .letFn _ _ _ cont => exact qfns_mapOut_interp post (cont _) x
  | .retFn _ _ _ => rfl

private theorem qfns_mapLeaf_interp {a b c d : QType}
    (pre : c.interp → QExpr QType.interp QType.interpFn a)
    (post : b.interp → QEExpr QType.interp QType.interpFn d)
    (fs : QFns QType.interp QType.interpFn a b) (x : c.interp) :
    (mapQFnsLeaf pre post fs).interp x = (post (fs.interp (pre x).interp)).interp := by
  match fs with
  | .letFn _ _ _ cont => exact qfns_mapLeaf_interp pre post (cont _) x
  | .retFn _ _ _ => rfl

theorem qcomb_wf_of_qfns {In Out : QType} {name : String}
    {body : ∀ var fn, QFns var fn In Out} (hwf : QFns.Wf body) :
    (QCombModule.mk name body).Wf := hwf

theorem qcomb_flatten_checkWf {In Out : QType} (m : QCombModule In Out)
    (hwf : m.Wf) : m.flatten.checkWf = true :=
  flattenQFns_checkWf m.body hwf

theorem qcomb_flatten_sound {In Out : QType} (m : QCombModule In Out)
    (hwf : m.Wf) (x : In.interp) :
    WordModule.evalComb m.flatten (In.pack x, ()) = (Out.pack (m.eval x), ()) :=
  flattenQFns_sound m.body hwf x

private theorem packBits_single_eq_qtypeToBits (t : QType) (v : t.interp) :
    Bits.cast (by simp) (packBits (ws := [t.size]) (t.pack v, ())) = qtypeToBits t v := by
  funext i
  simp [Bits.cast, packBits, qtypeToBits]
  rfl

private theorem qtypeOfBits_packBits_single (t : QType) (v : t.interp) :
    qtypeOfBits t (Bits.cast (by simp) (packBits (ws := [t.size]) (t.pack v, ()))) = v := by
  rw [packBits_single_eq_qtypeToBits]
  exact qtypeOfBits_qtypeToBits t v

private theorem bits_cast_eq {a b : Nat} (h1 h2 : a = b) (v : Bits a) :
    Bits.cast h1 v = Bits.cast h2 v := rfl

theorem bitsToBitVec_getLsbD' {w : Nat} (f : Bits w) (i : Fin w) :
    (bitsToBitVec w f).getLsbD i.val = f i := by
  have hsum : [w].sum = w := by simp
  have h0 := congrFun (packBits_unpackBits (ws := [w]) (Bits.cast hsum.symm f)) ⟨i.val, by simp⟩
  have hL : (packBits (ws := [w]) (unpackBits (Bits.cast hsum.symm f))) ⟨i.val, by simp⟩ =
      (bitsToBitVec w f).getLsbD i.val := by
    simp only [packBits, unpackBits, Bits.cast, i.isLt, ↓reduceDIte]
    congr 2
  rw [hL] at h0
  exact h0.trans (by simp only [Bits.cast]; exact congrArg f (Fin.ext rfl))

theorem qcomb_flatten_evalComb_bits {In Out : QType} (m : QCombModule In Out)
    (hwf : m.Wf) (x : In.interp) :
    qtypeOfBits Out (Bits.cast (by simp)
      (packBits (WordModule.evalComb m.flatten (In.pack x, ())))) = m.eval x := by
  rw [qcomb_flatten_sound m hwf x]
  exact qtypeOfBits_packBits_single Out (m.eval x)

theorem QCombModule.toSeqModule_wf {In Out : QType} (m : QCombModule In Out)
    (hwf : m.Wf) : m.toSeqModule.Wf := by
  refine ⟨fun var1 var2 fn1 fn2 => ?_, fun _ hb => by cases hb⟩
  exact qfnsRel_mapLeaf
    (fun si => .get (.pairR .unit .hole) (.var si) .tt)
    (fun si => .get (.pairR .unit .hole) (.var si) .tt)
    (fun out => .ret (.binop .mkPair (.const (t := .unit) 0#0) (.var out)))
    (fun out => .ret (.binop .mkPair (.const (t := .unit) 0#0) (.var out)))
    (fun x1 x2 => .get (.pairR .unit .hole) (.var (by simp))
      (by unfold QExpr.tt; exact .const (t := .unit) 0#0))
    (fun r1 r2 => .ret (.binop .mkPair (.const (t := .unit) 0#0) (.var (by simp))))
    (hwf var1 var2 fn1 fn2)

theorem QCombModule.toSeqModule_step_eval {In Out : QType} (m : QCombModule In Out)
    (s : BitVec 0) (x : In.interp) :
    (m.toSeqModule.step QType.interp QType.interpFn).interp (s, x) = (0#0, m.eval x) :=
  qfns_mapLeaf_interp
    (fun si : (QType.unit.pair In).interp => QExpr.get (.pairR .unit .hole) (.var si) .tt)
    (fun out => QEExpr.ret (.binop .mkPair (.const (t := .unit) 0#0) (.var out)))
    (m.body QType.interp QType.interpFn) (s, x)

theorem qseqOutConeComb_wf {In State Out : QType} (m : QSeqModule In State Out)
    (hwf : m.Wf) : (qseqOutConeComb m).Wf := by
  intro var1 var2 fn1 fn2
  exact qfnsRel_mapOut
    (fun res => .ret (.get (.pairR State .hole) (.var res) .tt))
    (fun res => .ret (.get (.pairR State .hole) (.var res) .tt))
    (fun r1 r2 => .ret (.get (.pairR State .hole) (.var (by simp))
      (by unfold QExpr.tt; exact .const (t := .unit) 0#0)))
    (hwf.1 var1 var2 fn1 fn2)

theorem qseqNextStateConeComb_wf {In State Out : QType} (m : QSeqModule In State Out)
    (hwf : m.Wf) : (qseqNextStateConeComb m).Wf := by
  intro var1 var2 fn1 fn2
  exact qfnsRel_mapOut
    (fun res => .ret (.get (.pairL .hole Out) (.var res) .tt))
    (fun res => .ret (.get (.pairL .hole Out) (.var res) .tt))
    (fun r1 r2 => .ret (.get (.pairL .hole Out) (.var (by simp))
      (by unfold QExpr.tt; exact .const (t := .unit) 0#0)))
    (hwf.1 var1 var2 fn1 fn2)

theorem qseqOutConeComb_eval {In State Out : QType} (m : QSeqModule In State Out)
    (s : State.interp) (i : In.interp) :
    (qseqOutConeComb m).eval (s, i) = ((m.step QType.interp QType.interpFn).interp (s, i)).2 :=
  qfns_mapOut_interp
    (fun res => QEExpr.ret (.get (.pairR State .hole) (.var res) .tt))
    (m.step QType.interp QType.interpFn) (s, i)

theorem qseqNextStateConeComb_eval {In State Out : QType} (m : QSeqModule In State Out)
    (s : State.interp) (i : In.interp) :
    (qseqNextStateConeComb m).eval (s, i) =
      ((m.step QType.interp QType.interpFn).interp (s, i)).1 :=
  qfns_mapOut_interp
    (fun res => QEExpr.ret (.get (.pairL .hole Out) (.var res) .tt))
    (m.step QType.interp QType.interpFn) (s, i)

private theorem encodeEnv_eq_aigEnv' (nl : ElabNetlist)
    (inp : Bits nl.piIds.size) (st : Bits nl.flops.size)
    (n : Nat) (h1 : 1 ≤ n) (h2 : n ≤ nl.piIds.size + nl.flops.size) :
    encodeEnv nl inp st n = AigerSeq.aigEnv inp st n := by
  unfold encodeEnv AigerSeq.aigEnv
  have hne0 : (n == 0) = false := beq_false_of_ne (by omega : n ≠ 0)
  simp only [hne0, Bool.false_eq_true, ↓reduceIte]
  by_cases hpi : n - 1 < nl.piIds.size
  · have hpi2 : 1 ≤ n ∧ n ≤ nl.piIds.size := ⟨h1, by omega⟩
    simp only [hpi, hpi2, ↓reduceDIte, and_self]
  · have hpi2 : ¬ (1 ≤ n ∧ n ≤ nl.piIds.size) := by omega
    have hfl1 : n - 1 - nl.piIds.size < nl.flops.size := by omega
    have hfl2 : nl.piIds.size + 1 ≤ n ∧ n ≤ nl.piIds.size + nl.flops.size := by omega
    simp only [hpi, hpi2, hfl1, hfl2, ↓reduceDIte, and_self]
    exact congrArg st (Fin.ext (by dsimp; omega))

private theorem elab_aig_stepVal_norm (acc : Array Bool) (p : UInt32 × UInt32) :
    Aig.stepVal acc (normalizeAndPair p) = Aig.stepVal acc p := by
  unfold normalizeAndPair Aig.stepVal
  split <;> simp [Bool.and_comm]

private theorem elab_aig_foldl_norm (gs : List (UInt32 × UInt32)) (acc : Array Bool) :
    (gs.map normalizeAndPair).foldl Aig.stepVal acc = gs.foldl Aig.stepVal acc := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, List.foldl_cons, elab_aig_stepVal_norm]
    exact ih _

private theorem aig_evalLit_congr_atoms' {g : Bitblast.Ref.Aig} {ρ1 ρ2 : Nat → Bool}
    (h : ∀ n, 1 ≤ n → n ≤ g.A → ρ1 n = ρ2 n) (l : UInt32) :
    g.evalLit ρ1 l = g.evalLit ρ2 l := by
  have hi : Aig.initVals g.A ρ1 = Aig.initVals g.A ρ2 := by
    unfold Aig.initVals
    congr 1
    funext i
    by_cases h0 : i.val = 0
    · simp [h0]
    · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]
      exact h i.val (by omega) (by omega)
  simp only [Aig.evalLit, Aig.evalNode, Aig.evalNodes, hi]

private theorem normPair_le (p : UInt32 × UInt32) :
    (normalizeAndPair p).1.toNat ≤ (normalizeAndPair p).2.toNat := by
  unfold normalizeAndPair
  split
  · next hle => exact UInt32.le_iff_toNat_le.mp hle
  · next hgt =>
    have hnot : ¬ (p.1.toNat ≤ p.2.toNat) := fun h => hgt (UInt32.le_iff_toNat_le.mpr h)
    dsimp only; omega

private theorem normPair_lsr1_lt {p : UInt32 × UInt32} {lim : Nat}
    (h1 : (p.1 >>> 1).toNat < lim) (h2 : (p.2 >>> 1).toNat < lim) :
    ((normalizeAndPair p).1 >>> 1).toNat < lim ∧ ((normalizeAndPair p).2 >>> 1).toNat < lim := by
  unfold normalizeAndPair
  split
  · exact ⟨h1, h2⟩
  · exact ⟨h2, h1⟩

private theorem lsr1_eq_div2 (l : UInt32) : (l >>> 1).toNat = l.toNat / 2 := by
  rw [UInt32.toNat_shiftRight, show (1 : UInt32).toNat = 1 from rfl,
    show 1 % 32 = 1 from rfl, Nat.shiftRight_eq_div_pow, Nat.pow_one]

/-- Soundness of packaging a lowered elaborated netlist into `AigerSeq` (`<= std3`). -/
theorem elabToAigerSeq_sound {nl : ElabNetlist}
    (hwf : checkElabWf nl = true)
    {aig : Bitblast.Ref.Aig} {nextLits outLits : Array UInt32}
    (hlow : lowerElabToAig nl = .ok (aig, nextLits, outLits))
    {resets : Array LatchReset} {g : AigerSeq}
    (hseq : elabToAigerSeq nl aig nextLits outLits resets = .ok g) :
    g.Wf ∧ g.I = nl.piIds.size ∧ g.L = nl.flops.size ∧ g.O = nl.poSigs.size ∧
    (∀ (inp : Bits nl.piIds.size) (st : Bits nl.flops.size)
        (hI : nl.piIds.size = g.I) (hL : nl.flops.size = g.L),
      (∀ i : Fin nl.flops.size,
        g.evalLit (Bits.cast hI inp) (Bits.cast hL st)
          (g.latchNext.getD i.val 0) = evalNetlistNext true nl inp st i) ∧
      (∀ j : Fin nl.poSigs.size,
        g.evalLit (Bits.cast hI inp) (Bits.cast hL st)
          (g.outs.getD j.val 0) = evalNetlistOut nl inp st j)) := by
  unfold elabToAigerSeq at hseq
  dsimp only at hseq
  split at hseq
  · simp at hseq
  · next hM =>
    split at hseq
    · simp at hseq
    · next hRst =>
      simp only [Except.ok.injEq] at hseq
      subst hseq
      have hMle : nl.piIds.size + nl.flops.size + aig.nodes.size ≤ aigerMaxM := by simpa using hM
      have hRstSz : resets.size = nl.flops.size := by simpa using hRst
      have hSnd := lowerElabToAig_sound hwf hlow
      have hLits := lowerElabToAig_lits_wf hwf hlow
      have hAigWf := hSnd.1
      have hAeq := hLits.1
      let seq : AigerSeq :=
        { I := nl.piIds.size, L := nl.flops.size, O := nl.poSigs.size, A := aig.nodes.size
        , latchNext := nextLits, latchReset := resets, outs := outLits
        , ands := aig.nodes.map normalizeAndPair }
      have hWf : seq.Wf :=
        { m_le := by unfold aigerMaxM at hMle; exact hMle
        , latchNext_sz := hLits.2.1
        , latchReset_sz := hRstSz
        , outs_sz := hLits.2.2.1
        , ands_sz := by simp [seq]
        , latchNext_bd := fun i hi => by
            have hlt := hLits.2.2.2.1 i hi
            rw [lsr1_eq_div2, hAeq] at hlt
            dsimp only [AigerSeq.M, seq]; omega
        , outs_bd := fun j hj => by
            have hlt := hLits.2.2.2.2 j hj
            rw [lsr1_eq_div2, hAeq] at hlt
            dsimp only [AigerSeq.M, seq]; omega
        , ands_wf := fun j hj => by
            have hj' : j < aig.nodes.size := by simpa [seq] using hj
            have hw := hAigWf j hj'
            rw [hAeq] at hw
            simp only [seq, Array.getElem_map]
            have hlr := normPair_lsr1_lt hw.1 hw.2
            exact ⟨hlr.1, hlr.2, normPair_le aig.nodes[j]⟩ }
      refine ⟨hWf, rfl, rfl, rfl, fun inp st hI hL => ?_⟩
      have hNormEval : ∀ l : UInt32,
          seq.evalLit (Bits.cast hI inp) (Bits.cast hL st) l =
            aig.evalLit (encodeEnv nl inp st) l := by
        intro l
        have hCastI : Bits.cast hI inp = inp := rfl
        have hCastL : Bits.cast hL st = st := rfl
        rw [hCastI, hCastL]
        unfold AigerSeq.evalLit AigerSeq.toAig
        dsimp only [seq]
        have hEqNodes :
            ({ A := nl.piIds.size + nl.flops.size, nodes := aig.nodes.map normalizeAndPair } :
                Bitblast.Ref.Aig).evalNodes (AigerSeq.aigEnv inp st) =
              aig.evalNodes (AigerSeq.aigEnv inp st) := by
          unfold Aig.evalNodes
          rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map,
            elab_aig_foldl_norm, hAeq]
        have hEv :
            ({ A := nl.piIds.size + nl.flops.size, nodes := aig.nodes.map normalizeAndPair } :
                Bitblast.Ref.Aig).evalLit (AigerSeq.aigEnv inp st) l =
              aig.evalLit (AigerSeq.aigEnv inp st) l := by
          simp only [Aig.evalLit, Aig.evalNode, hEqNodes]
        rw [hEv]
        exact (aig_evalLit_congr_atoms' (fun n hn1 hn2 =>
          encodeEnv_eq_aigEnv' nl inp st n hn1 (by rw [← hAeq]; exact hn2)) l).symm
      refine ⟨fun i => ?_, fun j => ?_⟩
      · rw [hNormEval]; exact hSnd.2.1 inp st i
      · rw [hNormEval]; exact hSnd.2.2 inp st j

/-- For a combinational netlist (`nl.flops.size = 0`), `evalCombBits` of `elabToAigerSeq` equals
`evalNetlistOut` bit-for-bit at any dummy state `st`. -/
theorem evalCombBits_elabToAigerSeq {nl : ElabNetlist}
    (hwf : checkElabWf nl = true) (hL0 : nl.flops.size = 0)
    {aig : Bitblast.Ref.Aig} {nextLits outLits : Array UInt32}
    (hlow : lowerElabToAig nl = .ok (aig, nextLits, outLits))
    {g : AigerSeq}
    (hseq : elabToAigerSeq nl aig nextLits outLits #[] = .ok g)
    (inp : Bits g.I) (st : Bits nl.flops.size) :
    ∃ (hI : nl.piIds.size = g.I) (hO : nl.poSigs.size = g.O),
      g.Wf ∧ g.L = 0 ∧
      Bits.cast hO (evalNetlistOut nl (Bits.cast hI.symm inp) st) = evalCombBits g inp := by
  have hs := elabToAigerSeq_sound hwf hlow hseq
  refine ⟨hs.2.1.symm, hs.2.2.2.1.symm, hs.1, by rw [hs.2.2.1, hL0], ?_⟩
  funext j
  have hI : nl.piIds.size = g.I := hs.2.1.symm
  have hL : nl.flops.size = g.L := hs.2.2.1.symm
  have hO : nl.poSigs.size = g.O := hs.2.2.2.1.symm
  have hZero : Bits.cast hL st = (fun _ : Fin g.L => false) := by
    funext k; have hk := k.isLt; exact absurd (by omega : k.val < 0) (Nat.not_lt_zero _)
  have hev := (hs.2.2.2.2 (Bits.cast hI.symm inp) st hI hL).2 ⟨j.val, by rw [hO]; exact j.isLt⟩
  change evalNetlistOut nl (Bits.cast hI.symm inp) st ⟨j.val, _⟩ =
    g.evalLit inp (fun _ => false) (g.outs.getD j.val 0)
  rw [← hev, hZero]
  have hCastIn : Bits.cast hI (Bits.cast hI.symm inp) = inp := rfl
  rw [hCastIn]

/-- Package a combinational `LoweredCircuit` (`lc.elabNet.flops.size = 0`) into an `AigerSeq` with
bit-exact `evalCombBits = evalNetlistOut` soundness. -/
theorem evalCombBits_loweredToAigerSeq {lc : LoweredCircuit}
    (hL0 : lc.elabNet.flops.size = 0)
    (hwf : checkElabWf lc.elabNet = true)
    (hlow : lowerElabToAig lc.elabNet = .ok (lc.aig, lc.nextLits, lc.outLits))
    {g : AigerSeq}
    (hseq : lc.toAigerSeq #[] = .ok g)
    (inp : Bits g.I) (st : Bits lc.elabNet.flops.size) :
    ∃ (hI : lc.elabNet.piIds.size = g.I) (hO : lc.elabNet.poSigs.size = g.O),
      g.Wf ∧ g.L = 0 ∧
      Bits.cast hO (evalNetlistOut lc.elabNet (Bits.cast hI.symm inp) st) = evalCombBits g inp :=
  evalCombBits_elabToAigerSeq hwf hL0 hlow hseq inp st

/-- Direct `lowerNetlist` version of `evalCombBits_loweredToAigerSeq` for parsed combinational
gate-level netlists. -/
theorem evalCombBits_lowerNetlist {mod : NetlistModule} {lib : CellLib} {lc : LoweredCircuit}
    (hlc : lowerNetlist mod lib = .ok lc)
    (hL0 : lc.elabNet.flops.size = 0)
    {g : AigerSeq} (hseq : lc.toAigerSeq #[] = .ok g)
    (inp : Bits g.I) (st : Bits lc.elabNet.flops.size) :
    ∃ (hI : lc.elabNet.piIds.size = g.I) (hO : lc.elabNet.poSigs.size = g.O),
      g.Wf ∧ g.L = 0 ∧
      Bits.cast hO (evalNetlistOut lc.elabNet (Bits.cast hI.symm inp) st) = evalCombBits g inp := by
  have ⟨hwf, hlow⟩ := lowerNetlist_wf_parts hlc
  exact evalCombBits_loweredToAigerSeq hL0 hwf hlow hseq inp st

/-- Well-formedness and combinational flag (`L = 0`) of `aigerSeqWithCombOuts`. -/
theorem aigerSeqWithCombOuts_wf {g : AigerSeq} (hwf : g.Wf)
    (outs' : Array UInt32) (hbd : ∀ j (hj : j < outs'.size), outs'[j].toNat ≤ 2 * g.M + 1) :
    (aigerSeqWithCombOuts g outs').Wf ∧ (aigerSeqWithCombOuts g outs').L = 0 := by
  have hM : (aigerSeqWithCombOuts g outs').M = g.M := by
    unfold AigerSeq.M aigerSeqWithCombOuts; dsimp only; omega
  refine ⟨?_, rfl⟩
  exact
    { m_le := hM ▸ hwf.m_le
    , latchNext_sz := rfl
    , latchReset_sz := rfl
    , outs_sz := rfl
    , ands_sz := hwf.ands_sz
    , latchNext_bd := fun _ hi => absurd hi (by simp [aigerSeqWithCombOuts])
    , outs_bd := fun k hk => by
        rw [hM]; exact hbd k (by simpa [aigerSeqWithCombOuts] using hk)
    , ands_wf := fun k hk => by
        have hw := hwf.ands_wf k (by simpa [aigerSeqWithCombOuts] using hk)
        have hI : (aigerSeqWithCombOuts g outs').I + (aigerSeqWithCombOuts g outs').L + 1 + k =
            g.I + g.L + 1 + k := by
          simp [aigerSeqWithCombOuts]
        rw [hI]
        exact hw }

/-- Sequential-cone well-formedness & bit-exactness of `aigerSeqWithCombOuts`. -/
theorem aigerSeqWithCombOuts_sound {g : AigerSeq} (hwf : g.Wf)
    (outs' : Array UInt32) (hbd : ∀ j (hj : j < outs'.size), outs'[j].toNat ≤ 2 * g.M + 1)
    (inp : Bits g.I) (st : Bits g.L) (j : Fin outs'.size) :
    (aigerSeqWithCombOuts g outs').Wf ∧
    (aigerSeqWithCombOuts g outs').L = 0 ∧
    evalCombBits (aigerSeqWithCombOuts g outs') (appendBitsLoHi inp st) ⟨j.val, j.isLt⟩ =
      g.evalLit inp st (outs'.getD j.val 0) := by
  rcases aigerSeqWithCombOuts_wf hwf outs' hbd with ⟨hWf, hL0⟩
  refine ⟨hWf, hL0, ?_⟩
  unfold evalCombBits AigerSeq.evalLit AigerSeq.toAig aigerSeqWithCombOuts
  dsimp only
  have hEq : AigerSeq.aigEnv (appendBitsLoHi inp st) (fun _ : Fin 0 => false) =
      AigerSeq.aigEnv inp st := by
    funext n
    unfold AigerSeq.aigEnv
    by_cases h1 : 1 ≤ n ∧ n ≤ g.I
    · have h1' : 1 ≤ n ∧ n ≤ g.I + g.L := ⟨h1.1, by omega⟩
      have hlt : n - 1 < g.I := by omega
      simp [appendBitsLoHi, h1, h1', hlt]
    · by_cases h2 : g.I + 1 ≤ n ∧ n ≤ g.I + g.L
      · have h1' : 1 ≤ n ∧ n ≤ g.I + g.L := ⟨by omega, h2.2⟩
        have hnlt : ¬ (n - 1 < g.I) := by omega
        have hnle : ¬ (n ≤ g.I) := by omega
        simp [appendBitsLoHi, h1', h2, hnlt, hnle]
        exact congrArg st (Fin.ext (by dsimp; omega))
      · have h1' : ¬ (1 ≤ n ∧ n ≤ g.I + g.L) := by omega
        simp [h1, h1', h2]
  have hAeq : g.I + g.L + 0 = g.I + g.L := by omega
  have hEv : ({ A := g.I + g.L + 0, nodes := g.ands } : Bitblast.Ref.Aig).evalLit
      (AigerSeq.aigEnv (appendBitsLoHi inp st) (fun _ : Fin 0 => false)) (outs'.getD j.val 0) =
      ({ A := g.I + g.L, nodes := g.ands } : Bitblast.Ref.Aig).evalLit (AigerSeq.aigEnv inp st)
        (outs'.getD j.val 0) := by
    rw [hEq, hAeq]
  exact hEv

/-- Evaluating `combOutConeAig g` equals evaluating `g`'s primary outputs at `(inp, st)`. -/
theorem combOutConeAig_sound {g : AigerSeq} (hwf : g.Wf)
    (inp : Bits g.I) (st : Bits g.L) (j : Fin g.O) :
    (combOutConeAig g).Wf ∧ (combOutConeAig g).L = 0 ∧
    evalCombBits (combOutConeAig g) (appendBitsLoHi inp st)
        ⟨j.val, by simp [combOutConeAig, aigerSeqWithCombOuts, hwf.outs_sz, j.isLt]⟩ =
      g.evalLit inp st (g.outs.getD j.val 0) := by
  have hj : j.val < g.outs.size := by rw [hwf.outs_sz]; exact j.isLt
  exact aigerSeqWithCombOuts_sound hwf g.outs hwf.outs_bd inp st ⟨j.val, hj⟩

/-- Evaluating `combNextConeAig g` equals evaluating `g`'s next-state latches at `(inp, st)`. -/
theorem combNextConeAig_sound {g : AigerSeq} (hwf : g.Wf)
    (inp : Bits g.I) (st : Bits g.L) (i : Fin g.L) :
    (combNextConeAig g).Wf ∧ (combNextConeAig g).L = 0 ∧
    evalCombBits (combNextConeAig g) (appendBitsLoHi inp st)
        ⟨i.val, by simp [combNextConeAig, aigerSeqWithCombOuts, hwf.latchNext_sz, i.isLt]⟩ =
      g.evalLit inp st (g.latchNext.getD i.val 0) := by
  have hi : i.val < g.latchNext.size := by rw [hwf.latchNext_sz]; exact i.isLt
  exact aigerSeqWithCombOuts_sound hwf g.latchNext hwf.latchNext_bd inp st ⟨i.val, hi⟩

/-! ## 4. Bit-Vector, Integer & Polynomial ARiSCA Bridges (`<= std3`) -/

private theorem boolListToNat_append (xs ys : List Bool) :
    boolListToNat (xs ++ ys) = boolListToNat xs + 2 ^ xs.length * boolListToNat ys := by
  induction xs with
  | nil => simp [boolListToNat]
  | cons x xs ih =>
    simp only [List.cons_append, List.length_cons]
    change x.toNat + 2 * boolListToNat (xs ++ ys) =
      (x.toNat + 2 * boolListToNat xs) + 2 ^ (xs.length + 1) * boolListToNat ys
    have hpow : 2 * (2 ^ xs.length * boolListToNat ys) =
        2 ^ (xs.length + 1) * boolListToNat ys := by
      rw [Nat.pow_succ', Nat.mul_assoc]
    rw [ih, Nat.mul_add, hpow]
    omega

private theorem boolListToNat_getLsbD (bs : List Bool) (k : Nat) :
    (boolListToNat bs).testBit k = if h : k < bs.length then bs[k] else false := by
  induction bs generalizing k with
  | nil => simp [boolListToNat]
  | cons b bs ih =>
    change (b.toNat + 2 * boolListToNat bs).testBit k = _
    have hmul : b.toNat + 2 * boolListToNat bs = 2 * boolListToNat bs + b.toNat := by omega
    rw [hmul]
    cases k with
    | zero =>
      simp only [Nat.testBit_zero, Nat.mul_add_mod]
      cases b <;> rfl
    | succ k' =>
      have hdiv : (2 * boolListToNat bs + b.toNat) / 2 = boolListToNat bs := by
        cases b <;> simp <;> omega
      rw [Nat.testBit_succ, hdiv, ih k']
      simp

private theorem ofNat_boolListToNat_ofFn {w : Nat} (f : Bits w) :
    BitVec.ofNat w (boolListToNat (List.ofFn f)) = bitsToBitVec w f := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  change (BitVec.ofNat w (boolListToNat (List.ofFn f))).getLsbD i = (bitsToBitVec w f).getLsbD i
  rw [BitVec.getLsbD_ofNat, bitsToBitVec_getLsbD' f ⟨i, hi⟩, boolListToNat_getLsbD]
  simp [hi]

private theorem ofNat_outWord_toArisca_eq (g : AigerSeq) (hwf : g.Wf) (hL : g.L = 0)
    (inp : Bits g.I) :
    BitVec.ofNat g.O (Arisca.outWord g.toArisca (piEnvOfBits inp)) =
      bitsToBitVec g.O (evalCombBits g inp) := by
  rw [toArisca_outWord g hwf hL (piEnvOfBits inp)]
  have hev : g.evalComb (piEnvOfBits inp) = List.ofFn (evalCombBits g inp) := by
    apply List.ext_getElem
    · simp [AigerSeq.evalComb]
    · intro j hj1 hj2
      simp only [AigerSeq.evalComb, List.getElem_ofFn, evalCombBits]
      have hpi : (fun i : Fin g.I => piEnvOfBits inp i.val) = inp := by
        funext i; simp [piEnvOfBits, i.isLt]
      have hzero : Bits.zero g.L = (fun _ : Fin g.L => false) := rfl
      rw [hpi, hzero]
  rw [hev]
  exact ofNat_boolListToNat_ofFn (evalCombBits g inp)

private theorem inWordL_append (signed : Bool) (n : Nat) (ρ : Nat → Bool) (off : Nat)
    (l1 l2 : List Nat) :
    Arisca.inWordL signed n ρ off (l1 ++ l2) =
      Arisca.inWordL signed n ρ off l1 + Arisca.inWordL signed n ρ off l2 := by
  induction l1 with
  | nil => simp [Arisca.inWordL]
  | cons i is ih =>
    simp only [List.cons_append, Arisca.inWordL, ih]
    omega

private theorem inWordL_false_n_irrel (n m : Nat) (ρ : Nat → Bool) (off : Nat)
    (l : List Nat) :
    Arisca.inWordL false n ρ off l = Arisca.inWordL false m ρ off l := by
  induction l with
  | nil => rfl
  | cons i is ih =>
    simp [Arisca.inWordL, ih]

private theorem inWordL_unsigned_eq_signed_lt (m : Nat) (ρ : Nat → Bool) (off : Nat)
    {l : List Nat} (hl : ∀ i ∈ l, i < m) :
    Arisca.inWordL true (m + 1) ρ off l = Arisca.inWordL false m ρ off l := by
  induction l with
  | nil => rfl
  | cons i is ih =>
    have hi : i < m := hl i List.mem_cons_self
    have ih' := ih (fun k hk => hl k (List.mem_cons_of_mem i hk))
    have hneq : i ≠ m := by omega
    simp [Arisca.inWordL, hneq, ih']

private theorem boolListToNat_lt_pow {bs : List Bool} :
    boolListToNat bs < 2 ^ bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    simp only [List.length_cons, Nat.pow_succ']
    change b.toNat + 2 * boolListToNat bs < _
    cases b <;> simp <;> omega

private theorem boolListToNat_range_eq_inWord_false (n : Nat) (ρ : Nat → Bool) (off : Nat) :
    (boolListToNat (List.ofFn fun i : Fin n => ρ (off + i.val)) : Int) =
      Arisca.inWord false n ρ off := by
  induction n with
  | zero => simp [boolListToNat, Arisca.inWord, Arisca.inWordL]
  | succ n ih =>
    unfold Arisca.inWord
    rw [List.ofFn_succ_last, boolListToNat_append, List.range_succ, inWordL_append]
    rw [inWordL_false_n_irrel (n + 1) n ρ off (List.range n)]
    have hlast : (Fin.last n).val = n := rfl
    have heq : (List.ofFn fun i : Fin n => ρ (off + (Fin.castSucc i).val)) =
        (List.ofFn fun i : Fin n => ρ (off + i.val)) := rfl
    have htail : Arisca.inWordL false (n + 1) ρ off [n] =
        (2 ^ n : Int) * ((ρ (off + n)).toNat : Int) := by
      simp [Arisca.inWordL]
    have hsingle : boolListToNat [ρ (off + (Fin.last n).val)] = (ρ (off + n)).toNat := by
      rw [hlast]; simp [boolListToNat]
    unfold Arisca.inWord at ih
    rw [heq, htail, hsingle, List.length_ofFn]
    push_cast
    rw [ih]

private theorem bitsToBitVec_toNat_eq_boolListToNat {w : Nat} (f : Bits w) :
    (bitsToBitVec w f).toNat = boolListToNat (List.ofFn f) := by
  rw [← ofNat_boolListToNat_ofFn f, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt
    (by simpa [List.length_ofFn] using (boolListToNat_lt_pow (bs := List.ofFn f)))

private theorem bv_toInt_eq_inWord_true (m : Nat) (ρ : Nat → Bool) (off : Nat) :
    (bitsToBitVec (m + 1) fun i => ρ (off + i.val)).toInt =
      Arisca.inWord true (m + 1) ρ off := by
  let f : Bits (m + 1) := fun i => ρ (off + i.val)
  let bv := bitsToBitVec (m + 1) f
  let lowBits := List.ofFn fun i : Fin m => ρ (off + i.val)
  have hfn : List.ofFn f = lowBits ++ [ρ (off + m)] := by
    rw [List.ofFn_succ_last]
    rfl
  have hNat : bv.toNat = boolListToNat lowBits + 2 ^ m * (ρ (off + m)).toNat := by
    rw [bitsToBitVec_toNat_eq_boolListToNat, hfn, boolListToNat_append]
    simp [lowBits, boolListToNat, List.length_ofFn]
  have hLowLt : boolListToNat lowBits < 2 ^ m := by
    simpa [lowBits, List.length_ofFn] using (boolListToNat_lt_pow (bs := lowBits))
  have hPref : (boolListToNat lowBits : Int) =
      Arisca.inWordL true (m + 1) ρ off (List.range m) := by
    rw [inWordL_unsigned_eq_signed_lt m ρ off (fun i hi => List.mem_range.mp hi)]
    exact boolListToNat_range_eq_inWord_false m ρ off
  have hIn : Arisca.inWord true (m + 1) ρ off =
      Arisca.inWordL true (m + 1) ρ off (List.range m) +
        -(2 ^ m : Int) * (ρ (off + m)).toNat := by
    unfold Arisca.inWord
    rw [List.range_succ, inWordL_append]
    simp [Arisca.inWordL]
  rw [hIn, ← hPref]
  change bv.toInt = _
  rw [BitVec.toInt_eq_toNat_cond, hNat]
  cases hbit : ρ (off + m) <;> simp [Nat.pow_succ] <;> omega

theorem inWord_ofInt_eq_evalMul_operand (signed : Bool) (w outW : Nat)
    (hw : signed = false ∨ 0 < w) (a b : BitVec w) :
    let inp : Bits (w + w) := fun i =>
      if i.val < w then a.getLsbD i.val else b.getLsbD (i.val - w)
    BitVec.ofInt outW (Arisca.inWord signed w (piEnvOfBits inp) 0) =
      (if signed then a.signExtend outW else a.zeroExtend outW) ∧
    BitVec.ofInt outW (Arisca.inWord signed w (piEnvOfBits inp) w) =
      (if signed then b.signExtend outW else b.zeroExtend outW) := by
  intro inp
  have hpiA : ∀ i : Fin w, piEnvOfBits inp (0 + i.val) = a.getLsbD i.val := by
    intro i; simp [piEnvOfBits, inp, i.isLt, Nat.lt_add_right w i.isLt]
  have hpiB : ∀ i : Fin w, piEnvOfBits inp (w + i.val) = b.getLsbD i.val := by
    intro i
    have hlt : w + i.val < w + w := by omega
    have hge : ¬ (w + i.val < w) := by omega
    simp [piEnvOfBits, inp, hlt, hge]
  have hbvA : bitsToBitVec w (fun i => piEnvOfBits inp (0 + i.val)) = a := by
    apply BitVec.eq_of_getElem_eq
    intro i hi
    change (bitsToBitVec w _).getLsbD i = a.getLsbD i
    rw [bitsToBitVec_getLsbD' _ ⟨i, hi⟩, hpiA ⟨i, hi⟩]
  have hbvB : bitsToBitVec w (fun i => piEnvOfBits inp (w + i.val)) = b := by
    apply BitVec.eq_of_getElem_eq
    intro i hi
    change (bitsToBitVec w _).getLsbD i = b.getLsbD i
    rw [bitsToBitVec_getLsbD' _ ⟨i, hi⟩, hpiB ⟨i, hi⟩]
  cases signed with
  | false =>
    change _ = a.zeroExtend outW ∧ _ = b.zeroExtend outW
    have hA : Arisca.inWord false w (piEnvOfBits inp) 0 = (a.toNat : Int) := by
      rw [← boolListToNat_range_eq_inWord_false, ← bitsToBitVec_toNat_eq_boolListToNat, hbvA]
    have hB : Arisca.inWord false w (piEnvOfBits inp) w = (b.toNat : Int) := by
      rw [← boolListToNat_range_eq_inWord_false, ← bitsToBitVec_toNat_eq_boolListToNat, hbvB]
    rw [hA, hB]
    exact ⟨by simp [BitVec.zeroExtend], by simp [BitVec.zeroExtend]⟩
  | true =>
    rcases hw with hfalse | hpos
    · cases hfalse
    · rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos) with ⟨m, rfl⟩
      change _ = a.signExtend outW ∧ _ = b.signExtend outW
      have hA : Arisca.inWord true (m + 1) (piEnvOfBits inp) 0 = a.toInt := by
        rw [← bv_toInt_eq_inWord_true m (piEnvOfBits inp) 0, hbvA]
      have hB : Arisca.inWord true (m + 1) (piEnvOfBits inp) (m + 1) = b.toInt := by
        rw [← bv_toInt_eq_inWord_true m (piEnvOfBits inp) (m + 1), hbvB]
      rw [hA, hB]
      exact ⟨rfl, rfl⟩

/-- An accepted ARiSCA multiplier property (`spec = 0` unsigned or `spec = 1` signed) on a
combinational `AigerSeq` implies exact bit-vector multiplication under `QType.pack (.pair ...)`. -/
theorem ariscaProp_implies_evalCombBits_mul (signed : Bool) {w outW : Nat} {g : AigerSeq}
    (hw : signed = false ∨ 0 < w)
    (hwf : g.Wf) (hL : g.L = 0) (hI : g.I = w + w) (hO : g.O = outW)
    (har : Arisca.Spec.ariscaCircuitProp (if signed then 1#32 else 0#32) g.toArisca)
    (a b : BitVec w) :
    bitsToBitVec outW (Bits.cast hO (evalCombBits g
      (Bits.cast hI.symm (qtypeToBits (.pair (.bits w) (.bits w)) (a, b))))) =
      evalMulBv signed w w outW a b := by
  have hProp : ∀ ρ : Nat → Bool,
      BitVec.ofNat g.toArisca.outs.length (Arisca.outWord g.toArisca ρ) =
        BitVec.ofInt g.toArisca.outs.length (Arisca.inWord signed (g.toArisca.I / 2) ρ 0) *
        BitVec.ofInt g.toArisca.outs.length
          (Arisca.inWord signed (g.toArisca.I / 2) ρ (g.toArisca.I / 2)) := by
    cases signed
    · intro ρ
      have har' := har
      simp only [Arisca.Spec.ariscaCircuitProp] at har'
      exact har'.2 ρ
    · intro ρ
      have har' := har
      simp only [Arisca.Spec.ariscaCircuitProp] at har'
      exact har'.2 ρ
  have hO' : g.toArisca.outs.length = outW := by
    simpa [AigerSeq.toArisca, hwf.outs_sz] using hO
  have hI' : g.toArisca.I / 2 = w := by
    change g.I / 2 = w; rw [hI]; omega
  let inp : Bits (w + w) := fun i =>
    if i.val < w then b.getLsbD i.val else a.getLsbD (i.val - w)
  have hSzPair : ((QType.bits w).pair (.bits w)).size = w + w := rfl
  have hInp0 : Bits.cast hSzPair (qtypeToBits (.pair (.bits w) (.bits w)) (a, b)) = inp := by
    funext i
    change ((QType.bits w).pack a ++ (QType.bits w).pack b).getLsbD i.val = inp i
    rw [BitVec.getLsbD_append]
    by_cases hi : i.val < w
    · simp [inp, hi, QType.pack, QType.size]
    · simp [inp, hi, QType.pack, QType.size]
  have hInpEq : Bits.cast hI.symm (qtypeToBits (.pair (.bits w) (.bits w)) (a, b)) =
      Bits.cast hI.symm inp := by
    funext k
    exact congrFun hInp0 ⟨k.val, by rw [← hI]; exact k.isLt⟩
  have hSpec := hProp (piEnvOfBits (Bits.cast hI.symm inp))
  rw [hO', hI'] at hSpec
  have hOut : BitVec.ofNat outW (Arisca.outWord g.toArisca (piEnvOfBits (Bits.cast hI.symm inp))) =
      bitsToBitVec outW (Bits.cast hO (evalCombBits g (Bits.cast hI.symm inp))) := by
    have hOw := ofNat_outWord_toArisca_eq g hwf hL (Bits.cast hI.symm inp)
    have hCastBv : BitVec.cast hO (BitVec.ofNat g.O (Arisca.outWord g.toArisca
        (piEnvOfBits (Bits.cast hI.symm inp)))) =
        BitVec.ofNat outW (Arisca.outWord g.toArisca (piEnvOfBits (Bits.cast hI.symm inp))) := by
      apply BitVec.eq_of_getElem_eq
      intro k hk
      change (BitVec.cast hO (BitVec.ofNat g.O _)).getLsbD k = (BitVec.ofNat outW _).getLsbD k
      simp [hk]
    rw [← hCastBv, hOw]
    apply BitVec.eq_of_getElem_eq
    intro k hk
    change (BitVec.cast hO (bitsToBitVec g.O _)).getLsbD k = (bitsToBitVec outW _).getLsbD k
    rw [BitVec.getLsbD_cast, bitsToBitVec_getLsbD' _ ⟨k, by rw [hO]; exact hk⟩,
      bitsToBitVec_getLsbD' _ ⟨k, hk⟩]
    rfl
  have hInPair : (piEnvOfBits (Bits.cast hI.symm inp)) = piEnvOfBits inp := by
    funext n
    by_cases hn : n < g.I
    · have hn' : n < w + w := by rw [← hI]; exact hn
      simp [piEnvOfBits, hn, hn', Bits.cast]
    · have hn' : ¬ (n < w + w) := by rw [← hI]; exact hn
      simp [piEnvOfBits, hn, hn']
  rw [hInPair] at hSpec hOut
  have hOps := inWord_ofInt_eq_evalMul_operand signed w outW hw b a
  rw [hInpEq, ← hOut, hSpec, hOps.1, hOps.2]
  cases signed <;> simp [evalMulBv, BitVec.mul_comm]

/-! ## 5. ARiSCA Checker & `Aiger19` / `AigerSeq` Parser Adapter Theorems -/

theorem ariscaProp_of_checkWords (signed : Bool) (g : AigerSeq) (ws : List Nat)
    (h : Arisca.checkWords signed g.toArisca ws = true) :
    Arisca.Spec.ariscaCircuitProp (if signed then 1#32 else 0#32) g.toArisca := by
  have hs := Arisca.checkWords_sound signed g.toArisca ws h
  cases signed <;> refine ⟨by decide, fun ρ => ?_⟩ <;> simpa using hs ρ

theorem ariscaProp_of_checkWordsB (signed : Bool) (g : AigerSeq) (ws : List Nat)
    (h : Arisca.checkWordsB signed g.toArisca ws = true) :
    Arisca.Spec.ariscaCircuitProp (if signed then 1#32 else 0#32) g.toArisca := by
  have hs := Arisca.checkWordsB_sound signed g.toArisca ws h
  cases signed <;> refine ⟨by decide, fun ρ => ?_⟩ <;> simpa using hs ρ

theorem ariscaPropMiter_of_checkWordsMiter (g : AigerSeq) (ws : List Nat)
    (h : Arisca.checkWordsMiter g.toArisca ws = true) :
    Arisca.Spec.ariscaCircuitProp 2#32 g.toArisca := by
  simpa [Arisca.Spec.ariscaCircuitProp] using Arisca.checkWordsMiter_sound g.toArisca ws h

theorem ariscaPropMiter_of_checkWordsBMiter (g : AigerSeq) (ws : List Nat)
    (h : Arisca.checkWordsBMiter g.toArisca ws = true) :
    Arisca.Spec.ariscaCircuitProp 2#32 g.toArisca := by
  simpa [Arisca.Spec.ariscaCircuitProp] using Arisca.checkWordsBMiter_sound g.toArisca ws h

theorem ariscaProp_of_checkArt_bytes (signed : Bool) {g : AigerSeq}
    {aigN aigLen artN artLen : Nat}
    (hparse : Arisca.parseAig (Arisca.toBytes aigN aigLen) = some g.toArisca)
    (hcheck : Arisca.checkArt signed aigN aigLen artN artLen = true) :
    Arisca.Spec.ariscaCircuitProp (if signed then 1#32 else 0#32) g.toArisca := by
  rcases Arisca.checkArt_sound signed aigN aigLen artN artLen hcheck with ⟨ga, hga, hmul⟩
  have hEq : ga = g.toArisca := Option.some.inj (hga.symm.trans hparse)
  subst hEq
  cases signed <;> refine ⟨by decide, hmul⟩

theorem ariscaProp_of_checkArtB_bytes (signed : Bool) {g : AigerSeq}
    {aigN aigLen artN artLen : Nat}
    (hparse : Arisca.parseAig (Arisca.toBytes aigN aigLen) = some g.toArisca)
    (hcheck : Arisca.checkArtB signed aigN aigLen artN artLen = true) :
    Arisca.Spec.ariscaCircuitProp (if signed then 1#32 else 0#32) g.toArisca := by
  rcases Arisca.checkArtB_sound signed aigN aigLen artN artLen hcheck with ⟨ga, hga, hmul⟩
  have hEq : ga = g.toArisca := Option.some.inj (hga.symm.trans hparse)
  subst hEq
  cases signed <;> refine ⟨by decide, hmul⟩

theorem ariscaProp_of_parseAigerSeq_checkArt (signed : Bool) {bs : List UInt8} {g : AigerSeq}
    {aigN aigLen artN artLen : Nat}
    (hseq : parseAigerSeq bs = some g) (hL : g.L = 0)
    (hbytes : Arisca.toBytes aigN aigLen = bs.map UInt8.toNat)
    (hcheck : Arisca.checkArt signed aigN aigLen artN artLen = true) :
    Arisca.Spec.ariscaCircuitProp (if signed then 1#32 else 0#32) g.toArisca :=
  ariscaProp_of_checkArt_bytes signed (hbytes ▸ parseAig_of_parseAigerSeq hseq hL) hcheck

theorem ariscaProp_of_parseAigerSeq_checkArtB (signed : Bool) {bs : List UInt8} {g : AigerSeq}
    {aigN aigLen artN artLen : Nat}
    (hseq : parseAigerSeq bs = some g) (hL : g.L = 0)
    (hbytes : Arisca.toBytes aigN aigLen = bs.map UInt8.toNat)
    (hcheck : Arisca.checkArtB signed aigN aigLen artN artLen = true) :
    Arisca.Spec.ariscaCircuitProp (if signed then 1#32 else 0#32) g.toArisca :=
  ariscaProp_of_checkArtB_bytes signed (hbytes ▸ parseAig_of_parseAigerSeq hseq hL) hcheck

theorem ariscaProp_of_parseAiger19_checkArt (signed : Bool) {bs : List UInt8} {g : Aiger19}
    {aigN aigLen artN artLen : Nat}
    (h19 : parseAiger19 bs = some g) (hL : g.base.L = 0) (h5 : g.nFields = 5)
    (hbytes : Arisca.toBytes aigN aigLen = bs.map UInt8.toNat)
    (hcheck : Arisca.checkArt signed aigN aigLen artN artLen = true) :
    Arisca.Spec.ariscaCircuitProp (if signed then 1#32 else 0#32) g.base.toArisca :=
  ariscaProp_of_checkArt_bytes signed (hbytes ▸ parseAig_of_parseAiger19 h19 hL h5) hcheck

theorem ariscaPropMiter_of_checkArtMiter_bytes {g : AigerSeq}
    {aigN aigLen artN artLen : Nat}
    (hparse : Arisca.parseAig (Arisca.toBytes aigN aigLen) = some g.toArisca)
    (hcheck : Arisca.checkArtMiter aigN aigLen artN artLen = true) :
    Arisca.Spec.ariscaCircuitProp 2#32 g.toArisca := by
  rcases Arisca.checkArtMiter_sound aigN aigLen artN artLen hcheck with ⟨ga, hga, hmiter⟩
  have hEq : ga = g.toArisca := Option.some.inj (hga.symm.trans hparse)
  subst hEq
  simpa [Arisca.Spec.ariscaCircuitProp] using hmiter

theorem ariscaPropMiter_of_checkArtBMiter_bytes {g : AigerSeq}
    {aigN aigLen artN artLen : Nat}
    (hparse : Arisca.parseAig (Arisca.toBytes aigN aigLen) = some g.toArisca)
    (hcheck : Arisca.checkArtBMiter aigN aigLen artN artLen = true) :
    Arisca.Spec.ariscaCircuitProp 2#32 g.toArisca := by
  rcases Arisca.checkArtBMiter_sound aigN aigLen artN artLen hcheck with ⟨ga, hga, hmiter⟩
  have hEq : ga = g.toArisca := Option.some.inj (hga.symm.trans hparse)
  subst hEq
  simpa [Arisca.Spec.ariscaCircuitProp] using hmiter

/-! ## 6. End-to-End Quartz ↔ ARiSCA Bridges (`<= std3`) -/

/-! ### 6a. Unsigned & Signed Multipliers (`spec = 0 / 1`) -/

/-- End-to-end `<= std3` theorem: an ARiSCA multiplier certificate (`spec = 0` unsigned or
`spec = 1` signed) accepted on combinational `g : AigerSeq` proves bit-exact agreement with any
matching `QCombModule (.pair (.bits w) (.bits w)) (.bits outW)` algebraic specification. -/
theorem quartzMul_eq_aiger_of_arisca (signed : Bool) {w outW : Nat}
    (q : QCombModule (.pair (.bits w) (.bits w)) (.bits outW))
    (hw : signed = false ∨ 0 < w)
    (hspec : ∀ a b : BitVec w, q.eval (a, b) = evalMulBv signed w w outW a b)
    {g : AigerSeq} (hwf : g.Wf) (hL : g.L = 0) (hI : g.I = w + w) (hO : g.O = outW)
    (har : Arisca.Spec.ariscaCircuitProp (if signed then 1#32 else 0#32) g.toArisca)
    (x : ((QType.bits w).pair (.bits w)).interp) :
    qtypeOfBits (.bits outW) (Bits.cast hO (evalCombBits g
      (Bits.cast hI.symm (qtypeToBits (.pair (.bits w) (.bits w)) x)))) = q.eval x := by
  rcases x with ⟨a, b⟩
  change qtypeOfBits (.bits outW) (Bits.cast hO (evalCombBits g
    (Bits.cast hI.symm (qtypeToBits (.pair (.bits w) (.bits w)) (a, b))))) = q.eval (a, b)
  rw [hspec a b]
  exact ariscaProp_implies_evalCombBits_mul signed hw hwf hL hI hO har a b

/-- Direct `checkWords` / `checkWordsB` multiplier endpoint (`geobucket = false | true`). -/
theorem quartzMul_eq_aiger_of_checkWords (signed geobucket : Bool) {w outW : Nat}
    (q : QCombModule (.pair (.bits w) (.bits w)) (.bits outW))
    (hw : signed = false ∨ 0 < w)
    (hspec : ∀ a b : BitVec w, q.eval (a, b) = evalMulBv signed w w outW a b)
    {g : AigerSeq} (hwf : g.Wf) (hL : g.L = 0) (hI : g.I = w + w) (hO : g.O = outW)
    (ws : List Nat)
    (hcheck : (if geobucket then Arisca.checkWordsB signed g.toArisca ws
               else Arisca.checkWords signed g.toArisca ws) = true)
    (x : ((QType.bits w).pair (.bits w)).interp) :
    qtypeOfBits (.bits outW) (Bits.cast hO (evalCombBits g
      (Bits.cast hI.symm (qtypeToBits (.pair (.bits w) (.bits w)) x)))) = q.eval x := by
  have har : Arisca.Spec.ariscaCircuitProp (if signed then 1#32 else 0#32) g.toArisca := by
    cases geobucket
    · exact ariscaProp_of_checkWords signed g ws hcheck
    · exact ariscaProp_of_checkWordsB signed g ws hcheck
  exact quartzMul_eq_aiger_of_arisca signed q hw hspec hwf hL hI hO har x

/-- Direct byte-level `parseAiger19` + `checkArt` multiplier bridge (`Cec.Seq.Aiger19Arisca`). -/
theorem quartzMul_eq_aiger19_of_checkArt (signed geobucket : Bool) {w outW : Nat}
    (q : QCombModule (.pair (.bits w) (.bits w)) (.bits outW))
    (hw : signed = false ∨ 0 < w)
    (hspec : ∀ a b : BitVec w, q.eval (a, b) = evalMulBv signed w w outW a b)
    {bs : List UInt8} {g19 : Aiger19} {aigN aigLen artN artLen : Nat}
    (h19 : parseAiger19 bs = some g19) (hwf : g19.Wf) (hL : g19.base.L = 0)
    (h5 : g19.nFields = 5) (hI : g19.base.I = w + w) (hO : g19.base.O = outW)
    (hbytes : Arisca.toBytes aigN aigLen = bs.map UInt8.toNat)
    (hcheck : (if geobucket then Arisca.checkArtB signed aigN aigLen artN artLen
               else Arisca.checkArt signed aigN aigLen artN artLen) = true)
    (x : ((QType.bits w).pair (.bits w)).interp) :
    qtypeOfBits (.bits outW) (Bits.cast hO (evalCombBits g19.base
      (Bits.cast hI.symm (qtypeToBits (.pair (.bits w) (.bits w)) x)))) = q.eval x := by
  have har : Arisca.Spec.ariscaCircuitProp (if signed then 1#32 else 0#32) g19.base.toArisca := by
    cases geobucket
    · exact ariscaProp_of_parseAiger19_checkArt signed h19 hL h5 hbytes hcheck
    · exact ariscaProp_of_checkArtB_bytes signed (hbytes ▸ parseAig_of_parseAiger19 h19 hL h5)
        hcheck
  exact quartzMul_eq_aiger_of_arisca signed q hw hspec hwf.base_wf hL hI hO har x

/-- End-to-end `<= std3` theorem on a structural gate-level netlist (`ElabNetlist`):
an ARiSCA multiplier certificate on its lowered combinational `AigerSeq` implies bit-exact
`evalNetlistOut = q.eval` (unsigned OR signed `w × w → outW`). -/
theorem quartzMul_eq_elabNetlist_of_arisca (signed : Bool) {w outW : Nat}
    (q : QCombModule (.pair (.bits w) (.bits w)) (.bits outW))
    (hw : signed = false ∨ 0 < w)
    (hspec : ∀ a b : BitVec w, q.eval (a, b) = evalMulBv signed w w outW a b)
    {nl : ElabNetlist} (hwf : checkElabWf nl = true) (hL0 : nl.flops.size = 0)
    {aig : Bitblast.Ref.Aig} {nextLits outLits : Array UInt32}
    (hlow : lowerElabToAig nl = .ok (aig, nextLits, outLits))
    {g : AigerSeq} (hseq : elabToAigerSeq nl aig nextLits outLits #[] = .ok g)
    (hIn : nl.piIds.size = w + w) (hOut : nl.poSigs.size = outW)
    (har : Arisca.Spec.ariscaCircuitProp (if signed then 1#32 else 0#32) g.toArisca)
    (x : ((QType.bits w).pair (.bits w)).interp) (st : Bits nl.flops.size) :
    qtypeOfBits (.bits outW) (Bits.cast hOut
      (evalNetlistOut nl (Bits.cast hIn.symm (qtypeToBits (.pair (.bits w) (.bits w)) x)) st)) =
      q.eval x := by
  have hSnd := elabToAigerSeq_sound hwf hlow hseq
  have hPiEq : nl.piIds.size = g.I := hSnd.2.1.symm
  have hs := evalCombBits_elabToAigerSeq hwf hL0 hlow hseq
    (Bits.cast hPiEq (Bits.cast hIn.symm (qtypeToBits (.pair (.bits w) (.bits w)) x))) st
  rcases hs with ⟨hPiG, hPoG, hgWf, hgL, hEvalEq⟩
  have hI : g.I = w + w := by rw [← hPiG, hIn]
  have hO : g.O = outW := by rw [← hPoG, hOut]
  have hInCast : Bits.cast hPiG.symm (Bits.cast hPiEq (Bits.cast hIn.symm
      (qtypeToBits (.pair (.bits w) (.bits w)) x))) =
      Bits.cast hIn.symm (qtypeToBits (.pair (.bits w) (.bits w)) x) := rfl
  have hOutCast : Bits.cast hI.symm (qtypeToBits (.pair (.bits w) (.bits w)) x) =
      Bits.cast hPiEq (Bits.cast hIn.symm (qtypeToBits (.pair (.bits w) (.bits w)) x)) := rfl
  have hCastOut : Bits.cast hOut
      (evalNetlistOut nl (Bits.cast hIn.symm (qtypeToBits (.pair (.bits w) (.bits w)) x)) st) =
      Bits.cast hO (evalCombBits g
        (Bits.cast hI.symm (qtypeToBits (.pair (.bits w) (.bits w)) x))) := by
    funext k
    have h0 := congrFun hEvalEq ⟨k.val, by rw [← hPoG, hOut]; exact k.isLt⟩
    change evalNetlistOut nl (Bits.cast hIn.symm (qtypeToBits (.pair (.bits w) (.bits w)) x)) st
        (Fin.cast hOut.symm k) =
      evalCombBits g (Bits.cast hI.symm (qtypeToBits (.pair (.bits w) (.bits w)) x))
        (Fin.cast hO.symm k)
    rw [← hInCast, hOutCast]
    exact h0
  exact (congrArg (qtypeOfBits (.bits outW)) hCastOut).trans
    (quartzMul_eq_aiger_of_arisca signed q hw hspec hgWf hgL hI hO har x)

/-- Direct `lowerNetlist` + `ariscaCircuitProp` structural multiplier bridge (`<= std3`):
parsed gate-level netlist lowered by `lowerNetlist mod lib` agrees bit-for-bit with `q.eval`. -/
theorem quartzMul_eq_loweredNetlist_of_arisca (signed : Bool) {w outW : Nat}
    (q : QCombModule (.pair (.bits w) (.bits w)) (.bits outW))
    (hw : signed = false ∨ 0 < w)
    (hspec : ∀ a b : BitVec w, q.eval (a, b) = evalMulBv signed w w outW a b)
    {mod : NetlistModule} {lib : CellLib} {lc : LoweredCircuit}
    (hlc : lowerNetlist mod lib = .ok lc) (hL0 : lc.elabNet.flops.size = 0)
    {g : AigerSeq} (hseq : lc.toAigerSeq #[] = .ok g)
    (hIn : lc.elabNet.piIds.size = w + w) (hOut : lc.elabNet.poSigs.size = outW)
    (har : Arisca.Spec.ariscaCircuitProp (if signed then 1#32 else 0#32) g.toArisca)
    (x : ((QType.bits w).pair (.bits w)).interp) (st : Bits lc.elabNet.flops.size) :
    qtypeOfBits (.bits outW) (Bits.cast hOut
      (evalNetlistOut lc.elabNet
        (Bits.cast hIn.symm (qtypeToBits (.pair (.bits w) (.bits w)) x)) st)) =
      q.eval x := by
  have ⟨hwf, hlow⟩ := lowerNetlist_wf_parts hlc
  exact quartzMul_eq_elabNetlist_of_arisca signed q hw hspec hwf hL0 hlow hseq hIn hOut har x st

/-- Direct `lowerNetlist` + `checkWords`/`checkWordsB` structural multiplier bridge. -/
theorem quartzMul_eq_loweredNetlist_of_checkWords (signed geobucket : Bool) {w outW : Nat}
    (q : QCombModule (.pair (.bits w) (.bits w)) (.bits outW))
    (hw : signed = false ∨ 0 < w)
    (hspec : ∀ a b : BitVec w, q.eval (a, b) = evalMulBv signed w w outW a b)
    {mod : NetlistModule} {lib : CellLib} {lc : LoweredCircuit}
    (hlc : lowerNetlist mod lib = .ok lc) (hL0 : lc.elabNet.flops.size = 0)
    {g : AigerSeq} (hseq : lc.toAigerSeq #[] = .ok g)
    (hIn : lc.elabNet.piIds.size = w + w) (hOut : lc.elabNet.poSigs.size = outW)
    (ws : List Nat)
    (hcheck : (if geobucket then Arisca.checkWordsB signed g.toArisca ws
               else Arisca.checkWords signed g.toArisca ws) = true)
    (x : ((QType.bits w).pair (.bits w)).interp) (st : Bits lc.elabNet.flops.size) :
    qtypeOfBits (.bits outW) (Bits.cast hOut
      (evalNetlistOut lc.elabNet
        (Bits.cast hIn.symm (qtypeToBits (.pair (.bits w) (.bits w)) x)) st)) =
      q.eval x := by
  have har : Arisca.Spec.ariscaCircuitProp (if signed then 1#32 else 0#32) g.toArisca := by
    cases geobucket
    · exact ariscaProp_of_checkWords signed g ws hcheck
    · exact ariscaProp_of_checkWordsB signed g ws hcheck
  exact quartzMul_eq_loweredNetlist_of_arisca signed q hw hspec hlc hL0 hseq hIn hOut har x st

/-! ### 6b. General Algebraic / Rectangular `N × M` / GF($2^8$) / Polynomial Cones (`SPEC_MITER`) -/

/-- General miter bridge for arbitrary `(In Out : QType)` (`Out.size ≤ 128`): if
`ariscaCircuitProp 2#32` holds on `buildAriscaMiterAiger gSpec gImpl = some gMiter`, then
combinational `gImpl` evaluates bit-for-bit equal to the flattened Quartz spec on all inputs. -/
theorem quartzComb_eq_aiger_of_ariscaMiter {In Out : QType}
    (q : QCombModule In Out) (hqwf : q.Wf) (hOutLe : Out.size ≤ 128)
    {gSpec gImpl gMiter : AigerSeq}
    (hcomp : compileWordToAigSeq q.flatten = some gSpec)
    (hg1wf : gImpl.Wf) (hmiter : buildAriscaMiterAiger gSpec gImpl = some gMiter)
    (har : Arisca.Spec.ariscaCircuitProp 2#32 gMiter.toArisca) :
    ∃ (hI : gImpl.I = In.size) (hO : gImpl.O = Out.size),
      (∀ x : In.interp,
        qtypeOfBits Out (Bits.cast hO (evalCombBits gImpl (Bits.cast hI.symm (qtypeToBits In x)))) =
          q.eval x) ∧
      (∀ inp : Bits In.size,
        Bits.cast hO (evalCombBits gImpl (Bits.cast hI.symm inp)) =
          Bits.cast (by simp) (packBits (WordModule.evalComb q.flatten
            (unpackBits (Bits.cast (by simp) inp))))) := by
  have hm_wf := qcomb_flatten_checkWf q hqwf
  have hspecWf := (compileWordToAigSeq_sound q.flatten hm_wf hcomp).1
  have hm_spec := buildAriscaMiterAiger_spec hspecWf hg1wf hmiter
  have hspecO : gSpec.O = Out.size :=
    (compileWordToAigSeq_sound q.flatten hm_wf hcomp).2.2.2.1.trans (Nat.add_zero _)
  have hMlt : gMiter.O < 2 ^ 32 := by
    have hmO := hm_spec.2.2.2.2.2.2.2.1
    omega
  have hparse : Arisca.parseAig (List.map UInt8.toNat (encodeAigerSeq gMiter)) =
      some gMiter.toArisca :=
    arisca_parseAig_encodeAigerSeq hm_spec.1 hm_spec.2.1 hMlt
  have hword := wordComb_eq_of_ariscaMiter q.flatten hm_wf hOutLe hcomp hg1wf hmiter
    ⟨gMiter.toArisca, hparse, har⟩
  rcases hword with ⟨hI, hO, hEq⟩
  have hI' : gImpl.I = In.size := hI.trans (Nat.add_zero _)
  have hO' : gImpl.O = Out.size := hO.trans (Nat.add_zero _)
  refine ⟨hI', hO', ?_, ?_⟩
  · intro x
    have hx := hEq (In.pack x, ())
    have hInPack : Bits.cast (Nat.add_zero In.size)
        (packBits (ws := [In.size]) (In.pack x, ())) = qtypeToBits In x :=
      packBits_single_eq_qtypeToBits In x
    have hInCast : Bits.cast hI.symm (packBits (ws := [In.size]) (In.pack x, ())) =
        Bits.cast hI'.symm (qtypeToBits In x) := by
      rw [← hInPack]
      rfl
    have hEv := congrArg (fun bv : BitVecs [Out.size] =>
      qtypeOfBits Out (Bits.cast (Nat.add_zero Out.size) (packBits bv))) hx
    have hR : qtypeOfBits Out (Bits.cast (Nat.add_zero Out.size)
        (packBits (WordModule.evalComb q.flatten (In.pack x, ())))) = q.eval x :=
      qcomb_flatten_evalComb_bits q hqwf x
    rw [hR] at hEv
    have hL1 : Bits.cast (Nat.add_zero Out.size)
        (packBits (unpackBits (ws := [Out.size]) (Bits.cast hO
          (evalCombBits gImpl (Bits.cast hI.symm (packBits (In.pack x, ()))))))) =
        Bits.cast hO' (evalCombBits gImpl (Bits.cast hI'.symm (qtypeToBits In x))) := by
      rw [packBits_unpackBits, hInCast]
      rfl
    rw [hL1] at hEv
    exact hEv
  · intro inp
    have hx := hEq (unpackBits (Bits.cast (Nat.add_zero In.size).symm inp))
    have hEv := congrArg (fun bv : BitVecs [Out.size] =>
      Bits.cast (Nat.add_zero Out.size) (packBits bv)) hx
    have hInPack : Bits.cast hI.symm (packBits (unpackBits (ws := [In.size])
        (Bits.cast (Nat.add_zero In.size).symm inp))) = Bits.cast hI'.symm inp := by
      rw [packBits_unpackBits]
      rfl
    have hOutPack : Bits.cast (Nat.add_zero Out.size) (packBits (unpackBits (ws := [Out.size])
        (Bits.cast hO (evalCombBits gImpl (Bits.cast hI.symm (packBits (unpackBits
          (Bits.cast (Nat.add_zero In.size).symm inp)))))))) =
        Bits.cast hO' (evalCombBits gImpl (Bits.cast hI'.symm inp)) := by
      rw [packBits_unpackBits, hInPack]
      rfl
    rw [hOutPack] at hEv
    exact hEv

/-- Direct `checkWordsMiter` / `checkWordsBMiter` endpoint for
`quartzComb_eq_aiger_of_ariscaMiter`. -/
theorem quartzComb_eq_aiger_of_checkWordsMiter (geobucket : Bool) {In Out : QType}
    (q : QCombModule In Out) (hqwf : q.Wf) (hOutLe : Out.size ≤ 128)
    {gSpec gImpl gMiter : AigerSeq}
    (hcomp : compileWordToAigSeq q.flatten = some gSpec)
    (hg1wf : gImpl.Wf) (hmiter : buildAriscaMiterAiger gSpec gImpl = some gMiter)
    (ws : List Nat)
    (hcheck : (if geobucket then Arisca.checkWordsBMiter gMiter.toArisca ws
               else Arisca.checkWordsMiter gMiter.toArisca ws) = true) :
    ∃ (hI : gImpl.I = In.size) (hO : gImpl.O = Out.size),
      ∀ x : In.interp,
        qtypeOfBits Out (Bits.cast hO (evalCombBits gImpl (Bits.cast hI.symm (qtypeToBits In x)))) =
          q.eval x := by
  have har : Arisca.Spec.ariscaCircuitProp 2#32 gMiter.toArisca := by
    cases geobucket
    · exact ariscaPropMiter_of_checkWordsMiter gMiter ws hcheck
    · exact ariscaPropMiter_of_checkWordsBMiter gMiter ws hcheck
  rcases quartzComb_eq_aiger_of_ariscaMiter q hqwf hOutLe hcomp hg1wf hmiter har with
    ⟨hI, hO, hQ, _⟩
  exact ⟨hI, hO, hQ⟩

/-- Direct byte-level `checkArtMiter` / `checkArtBMiter` endpoint for
`quartzComb_eq_aiger_of_ariscaMiter`. -/
theorem quartzComb_eq_aiger_of_checkArtMiter (geobucket : Bool) {In Out : QType}
    (q : QCombModule In Out) (hqwf : q.Wf) (hOutLe : Out.size ≤ 128)
    {gSpec gImpl gMiter : AigerSeq}
    (hcomp : compileWordToAigSeq q.flatten = some gSpec)
    (hg1wf : gImpl.Wf) (hmiter : buildAriscaMiterAiger gSpec gImpl = some gMiter)
    {aigN aigLen artN artLen : Nat}
    (hbytes : Arisca.toBytes aigN aigLen = (encodeAigerSeq gMiter).map UInt8.toNat)
    (hcheck : (if geobucket then Arisca.checkArtBMiter aigN aigLen artN artLen
               else Arisca.checkArtMiter aigN aigLen artN artLen) = true) :
    ∃ (hI : gImpl.I = In.size) (hO : gImpl.O = Out.size),
      ∀ x : In.interp,
        qtypeOfBits Out (Bits.cast hO (evalCombBits gImpl (Bits.cast hI.symm (qtypeToBits In x)))) =
          q.eval x := by
  have hm_wf := qcomb_flatten_checkWf q hqwf
  have hspecWf := (compileWordToAigSeq_sound q.flatten hm_wf hcomp).1
  have hm_spec := buildAriscaMiterAiger_spec hspecWf hg1wf hmiter
  have hspecO : gSpec.O = Out.size := by
    have ho := (compileWordToAigSeq_sound q.flatten hm_wf hcomp).2.2.2.1
    simpa using ho
  have hMlt : gMiter.O < 2 ^ 32 := by
    have hmO := hm_spec.2.2.2.2.2.2.2.1
    omega
  have hparse : Arisca.parseAig (Arisca.toBytes aigN aigLen) = some gMiter.toArisca := by
    rw [hbytes]
    exact arisca_parseAig_encodeAigerSeq hm_spec.1 hm_spec.2.1 hMlt
  have har : Arisca.Spec.ariscaCircuitProp 2#32 gMiter.toArisca := by
    cases geobucket
    · exact ariscaPropMiter_of_checkArtMiter_bytes hparse hcheck
    · exact ariscaPropMiter_of_checkArtBMiter_bytes hparse hcheck
  rcases quartzComb_eq_aiger_of_ariscaMiter q hqwf hOutLe hcomp hg1wf hmiter har with
    ⟨hI, hO, hQ, _⟩
  exact ⟨hI, hO, hQ⟩

/-- End-to-end `<= std3` theorem on a structural gate-level netlist (`ElabNetlist`) via
`SPEC_MITER`: supports arbitrary `QCombModule In Out` (`Out.size ≤ 128`, e.g., rectangular
`N × M → outW` multipliers, GF($2^8$), polynomial arithmetic cones) returning `evalNetlistOut`. -/
theorem quartzComb_eq_elabNetlist_of_ariscaMiter {In Out : QType}
    (q : QCombModule In Out) (hqwf : q.Wf) (hOutLe : Out.size ≤ 128)
    {nl : ElabNetlist} (hwf : checkElabWf nl = true) (hL0 : nl.flops.size = 0)
    {aig : Bitblast.Ref.Aig} {nextLits outLits : Array UInt32}
    (hlow : lowerElabToAig nl = .ok (aig, nextLits, outLits))
    {gSpec gImpl gMiter : AigerSeq}
    (hcomp : compileWordToAigSeq q.flatten = some gSpec)
    (hseq : elabToAigerSeq nl aig nextLits outLits #[] = .ok gImpl)
    (hmiter : buildAriscaMiterAiger gSpec gImpl = some gMiter)
    (har : Arisca.Spec.ariscaCircuitProp 2#32 gMiter.toArisca) :
    ∃ (hIn : nl.piIds.size = In.size) (hOut : nl.poSigs.size = Out.size),
      ∀ (x : In.interp) (st : Bits nl.flops.size),
        qtypeOfBits Out (Bits.cast hOut
          (evalNetlistOut nl (Bits.cast hIn.symm (qtypeToBits In x)) st)) = q.eval x := by
  have hSnd := elabToAigerSeq_sound hwf hlow hseq
  rcases quartzComb_eq_aiger_of_ariscaMiter q hqwf hOutLe hcomp hSnd.1 hmiter har with
    ⟨hI, hO, hQ, _⟩
  have hIn : nl.piIds.size = In.size := by rw [← hSnd.2.1, hI]
  have hOut : nl.poSigs.size = Out.size := by rw [← hSnd.2.2.2.1, hO]
  refine ⟨hIn, hOut, fun x st => ?_⟩
  have hComb := evalCombBits_elabToAigerSeq hwf hL0 hlow hseq
    (Bits.cast hI.symm (qtypeToBits In x)) st
  rcases hComb with ⟨hPiG, hPoG, _, _, hEq⟩
  have hCast : Bits.cast hOut
      (evalNetlistOut nl (Bits.cast hIn.symm (qtypeToBits In x)) st) =
      Bits.cast hO (evalCombBits gImpl (Bits.cast hI.symm (qtypeToBits In x))) := by
    funext k
    have h0 := congrFun hEq ⟨k.val, by rw [← hPoG, hOut]; exact k.isLt⟩
    change evalNetlistOut nl (Bits.cast hIn.symm (qtypeToBits In x)) st (Fin.cast hOut.symm k) =
      evalCombBits gImpl (Bits.cast hI.symm (qtypeToBits In x)) (Fin.cast hO.symm k)
    have hInEq : Bits.cast hPiG.symm (Bits.cast hI.symm (qtypeToBits In x)) =
        Bits.cast hIn.symm (qtypeToBits In x) := rfl
    rw [← hInEq]
    exact h0
  rw [hCast]
  exact hQ x

/-- Direct `lowerNetlist` + `SPEC_MITER` endpoint on a parsed combinational gate-level netlist
(`<= std3`, zero untrusted front-end assumptions). -/
theorem quartzComb_eq_loweredNetlist_of_ariscaMiter {In Out : QType}
    (q : QCombModule In Out) (hqwf : q.Wf) (hOutLe : Out.size ≤ 128)
    {mod : NetlistModule} {lib : CellLib} {lc : LoweredCircuit}
    (hlc : lowerNetlist mod lib = .ok lc) (hL0 : lc.elabNet.flops.size = 0)
    {gSpec gImpl gMiter : AigerSeq}
    (hcomp : compileWordToAigSeq q.flatten = some gSpec)
    (hseq : lc.toAigerSeq #[] = .ok gImpl)
    (hmiter : buildAriscaMiterAiger gSpec gImpl = some gMiter)
    (har : Arisca.Spec.ariscaCircuitProp 2#32 gMiter.toArisca) :
    ∃ (hIn : lc.elabNet.piIds.size = In.size) (hOut : lc.elabNet.poSigs.size = Out.size),
      ∀ (x : In.interp) (st : Bits lc.elabNet.flops.size),
        qtypeOfBits Out (Bits.cast hOut
          (evalNetlistOut lc.elabNet (Bits.cast hIn.symm (qtypeToBits In x)) st)) = q.eval x := by
  have ⟨hwf, hlow⟩ := lowerNetlist_wf_parts hlc
  exact quartzComb_eq_elabNetlist_of_ariscaMiter q hqwf hOutLe hwf hL0 hlow hcomp hseq hmiter har

/-- Direct `lowerNetlist` + `checkWordsMiter`/`checkWordsBMiter` endpoint on a parsed
combinational gate-level netlist (`<= std3`). -/
theorem quartzComb_eq_loweredNetlist_of_checkWordsMiter (geobucket : Bool) {In Out : QType}
    (q : QCombModule In Out) (hqwf : q.Wf) (hOutLe : Out.size ≤ 128)
    {mod : NetlistModule} {lib : CellLib} {lc : LoweredCircuit}
    (hlc : lowerNetlist mod lib = .ok lc) (hL0 : lc.elabNet.flops.size = 0)
    {gSpec gImpl gMiter : AigerSeq}
    (hcomp : compileWordToAigSeq q.flatten = some gSpec)
    (hseq : lc.toAigerSeq #[] = .ok gImpl)
    (hmiter : buildAriscaMiterAiger gSpec gImpl = some gMiter)
    (ws : List Nat)
    (hcheck : (if geobucket then Arisca.checkWordsBMiter gMiter.toArisca ws
               else Arisca.checkWordsMiter gMiter.toArisca ws) = true) :
    ∃ (hIn : lc.elabNet.piIds.size = In.size) (hOut : lc.elabNet.poSigs.size = Out.size),
      ∀ (x : In.interp) (st : Bits lc.elabNet.flops.size),
        qtypeOfBits Out (Bits.cast hOut
          (evalNetlistOut lc.elabNet (Bits.cast hIn.symm (qtypeToBits In x)) st)) = q.eval x := by
  have har : Arisca.Spec.ariscaCircuitProp 2#32 gMiter.toArisca := by
    cases geobucket
    · exact ariscaPropMiter_of_checkWordsMiter gMiter ws hcheck
    · exact ariscaPropMiter_of_checkWordsBMiter gMiter ws hcheck
  exact quartzComb_eq_loweredNetlist_of_ariscaMiter q hqwf hOutLe hlc hL0 hcomp hseq hmiter har

/-- Direct `lowerNetlist` + `checkArtMiter`/`checkArtBMiter` endpoint on a parsed combinational
gate-level netlist (`<= std3`). -/
theorem quartzComb_eq_loweredNetlist_of_checkArtMiter (geobucket : Bool) {In Out : QType}
    (q : QCombModule In Out) (hqwf : q.Wf) (hOutLe : Out.size ≤ 128)
    {mod : NetlistModule} {lib : CellLib} {lc : LoweredCircuit}
    (hlc : lowerNetlist mod lib = .ok lc) (hL0 : lc.elabNet.flops.size = 0)
    {gSpec gImpl gMiter : AigerSeq}
    (hcomp : compileWordToAigSeq q.flatten = some gSpec)
    (hseq : lc.toAigerSeq #[] = .ok gImpl)
    (hmiter : buildAriscaMiterAiger gSpec gImpl = some gMiter)
    {aigN aigLen artN artLen : Nat}
    (hbytes : Arisca.toBytes aigN aigLen = (encodeAigerSeq gMiter).map UInt8.toNat)
    (hcheck : (if geobucket then Arisca.checkArtBMiter aigN aigLen artN artLen
               else Arisca.checkArtMiter aigN aigLen artN artLen) = true) :
    ∃ (hIn : lc.elabNet.piIds.size = In.size) (hOut : lc.elabNet.poSigs.size = Out.size),
      ∀ (x : In.interp) (st : Bits lc.elabNet.flops.size),
        qtypeOfBits Out (Bits.cast hOut
          (evalNetlistOut lc.elabNet (Bits.cast hIn.symm (qtypeToBits In x)) st)) = q.eval x := by
  have ⟨hwf, hlow⟩ := lowerNetlist_wf_parts hlc
  have hm_wf := qcomb_flatten_checkWf q hqwf
  have hspecWf := (compileWordToAigSeq_sound q.flatten hm_wf hcomp).1
  have hElabWf := (elabToAigerSeq_sound hwf hlow hseq).1
  have hm_spec := buildAriscaMiterAiger_spec hspecWf hElabWf hmiter
  have hspecO : gSpec.O = Out.size := by
    have ho := (compileWordToAigSeq_sound q.flatten hm_wf hcomp).2.2.2.1
    simpa using ho
  have hMlt : gMiter.O < 2 ^ 32 := by
    have hmO := hm_spec.2.2.2.2.2.2.2.1
    omega
  have hparse : Arisca.parseAig (Arisca.toBytes aigN aigLen) = some gMiter.toArisca := by
    rw [hbytes]
    exact arisca_parseAig_encodeAigerSeq hm_spec.1 hm_spec.2.1 hMlt
  have har : Arisca.Spec.ariscaCircuitProp 2#32 gMiter.toArisca := by
    cases geobucket
    · exact ariscaPropMiter_of_checkArtMiter_bytes hparse hcheck
    · exact ariscaPropMiter_of_checkArtBMiter_bytes hparse hcheck
  exact quartzComb_eq_loweredNetlist_of_ariscaMiter q hqwf hOutLe hlc hL0 hcomp hseq hmiter har

private theorem appendBits_cast_match {nPi nFlop nI nL nTot : Nat}
    (hPi : nPi = nI) (hFl : nFlop = nL) (hTot : nTot = nI + nL)
    (hPiFlop : nPi + nFlop = nTot)
    (inpBits : Bits nPi) (stBits : Bits nFlop) (v : Bits nTot)
    (hMatch : Bits.cast hPiFlop (appendBitsLoHi inpBits stBits) = v) :
    Bits.cast hTot v = appendBitsLoHi (Bits.cast hPi inpBits) (Bits.cast hFl stBits) := by
  funext idx
  have hidx : idx.val < nTot := by omega
  have hm := congrFun hMatch ⟨idx.val, hidx⟩
  have hmL : Bits.cast hPiFlop (appendBitsLoHi inpBits stBits) ⟨idx.val, hidx⟩ =
      appendBitsLoHi (Bits.cast hPi inpBits) (Bits.cast hFl stBits) idx := by
    dsimp only [Bits.cast, appendBitsLoHi, Fin.cast]
    by_cases hlt : idx.val < nPi
    · have hlt' : idx.val < nI := by omega
      simp only [hlt, hlt', ↓reduceDIte]
    · have hlt' : ¬ (idx.val < nI) := by omega
      simp only [hlt, hlt', ↓reduceDIte]
      exact congrArg stBits (Fin.ext (by dsimp; omega))
  have hmR : v ⟨idx.val, hidx⟩ = Bits.cast hTot v idx :=
    congrArg v (Fin.ext rfl)
  exact hmR.symm.trans (hm.symm.trans hmL)

/-! ### 6c. Sequential `QSeqModule` Output & Transition Cones vs Sequential Netlists -/

/-- End-to-end `<= std3` sequential output-cone bridge on an elaborated netlist `nl`:
if `qseqOutConeComb qm` matches `combOutConeAig gSeq` via ARiSCA `SPEC_MITER`, then
`evalNetlistOut nl` matches `qm.step`'s output bit-for-bit on every `(s, i)` pair. -/
theorem quartzSeq_outCone_eq_elabNetlist_of_ariscaMiter {In State Out : QType}
    (qm : QSeqModule In State Out) (hqwf : qm.Wf) (hOutLe : Out.size ≤ 128)
    {nl : ElabNetlist} (hwfElab : checkElabWf nl = true)
    {aig : Bitblast.Ref.Aig} {nextLits outLits : Array UInt32}
    (hlow : lowerElabToAig nl = .ok (aig, nextLits, outLits))
    {resets : Array LatchReset} {gSpec gSeq gMiter : AigerSeq}
    (hcomp : compileWordToAigSeq (qseqOutConeComb qm).flatten = some gSpec)
    (hseq : elabToAigerSeq nl aig nextLits outLits resets = .ok gSeq)
    (hmiter : buildAriscaMiterAiger gSpec (combOutConeAig gSeq) = some gMiter)
    (har : Arisca.Spec.ariscaCircuitProp 2#32 gMiter.toArisca) :
    ∃ (hPiFlop : nl.piIds.size + nl.flops.size = State.size + In.size)
      (hOut : nl.poSigs.size = Out.size),
      ∀ (s : State.interp) (i : In.interp)
        (inpBits : Bits nl.piIds.size) (stBits : Bits nl.flops.size),
        Bits.cast hPiFlop (appendBitsLoHi inpBits stBits) = qtypeToBits (.pair State In) (s, i) →
        qtypeOfBits Out (Bits.cast hOut (evalNetlistOut nl inpBits stBits)) =
          ((qm.step QType.interp QType.interpFn).interp (s, i)).2 := by
  have hElabSnd := elabToAigerSeq_sound hwfElab hlow hseq
  have hConeWf : (combOutConeAig gSeq).Wf :=
    (aigerSeqWithCombOuts_wf hElabSnd.1 gSeq.outs hElabSnd.1.outs_bd).1
  rcases quartzComb_eq_aiger_of_ariscaMiter (qseqOutConeComb qm) (qseqOutConeComb_wf qm hqwf)
      hOutLe hcomp hConeWf hmiter har with
    ⟨hI, hO, hQ, _⟩
  have hPiFlop : nl.piIds.size + nl.flops.size = State.size + In.size := by
    have h1 : (combOutConeAig gSeq).I = gSeq.I + gSeq.L := rfl
    rw [← hElabSnd.2.1, ← hElabSnd.2.2.1, ← h1]
    exact hI
  have hOut : nl.poSigs.size = Out.size := by
    have hO' : (combOutConeAig gSeq).O = gSeq.outs.size := rfl
    rw [← hElabSnd.2.2.2.1, ← hElabSnd.1.outs_sz, ← hO']
    exact hO
  refine ⟨hPiFlop, hOut, fun s i inpBits stBits hMatch => ?_⟩
  have hPiEq : nl.piIds.size = gSeq.I := hElabSnd.2.1.symm
  have hFlopEq : nl.flops.size = gSeq.L := hElabSnd.2.2.1.symm
  have hPoEq : nl.poSigs.size = gSeq.O := hElabSnd.2.2.2.1.symm
  have hCombEq : Bits.cast hOut (evalNetlistOut nl inpBits stBits) =
      Bits.cast hO (evalCombBits (combOutConeAig gSeq)
        (Bits.cast hI.symm (qtypeToBits (.pair State In) (s, i)))) := by
    funext k
    have hkPo : k.val < nl.poSigs.size := by rw [hOut]; exact k.isLt
    have hkG : k.val < gSeq.O := by rw [← hPoEq]; exact hkPo
    have hNet := (hElabSnd.2.2.2.2 inpBits stBits hPiEq hFlopEq).2 ⟨k.val, hkPo⟩
    have hCone := (combOutConeAig_sound hElabSnd.1 (Bits.cast hPiEq inpBits)
      (Bits.cast hFlopEq stBits) ⟨k.val, hkG⟩).2.2
    have hInEq := appendBits_cast_match hPiEq hFlopEq hI.symm hPiFlop inpBits stBits
      (qtypeToBits (.pair State In) (s, i)) hMatch
    have hkCone : k.val < (combOutConeAig gSeq).O := by rw [hO]; exact k.isLt
    have hCone' := (congrArg (fun x => evalCombBits (combOutConeAig gSeq) x ⟨k.val, hkCone⟩)
      hInEq).trans hCone
    have hEval : evalNetlistOut nl inpBits stBits (Fin.cast hOut.symm k) =
        evalNetlistOut nl inpBits stBits ⟨k.val, hkPo⟩ := rfl
    have hEvalC : evalCombBits (combOutConeAig gSeq)
        (Bits.cast hI.symm (qtypeToBits (.pair State In) (s, i))) (Fin.cast hO.symm k) =
        evalCombBits (combOutConeAig gSeq)
        (Bits.cast hI.symm (qtypeToBits (.pair State In) (s, i))) ⟨k.val, hkCone⟩ := rfl
    change evalNetlistOut nl inpBits stBits (Fin.cast hOut.symm k) =
      evalCombBits (combOutConeAig gSeq) (Bits.cast hI.symm (qtypeToBits (.pair State In) (s, i)))
        (Fin.cast hO.symm k)
    exact hEval.trans (hNet.symm.trans (hCone'.symm.trans hEvalC.symm))
  rw [hCombEq, ← qseqOutConeComb_eval qm s i]
  exact hQ (s, i)

/-- End-to-end `<= std3` sequential output-cone bridge: if the combinational output cone
`qseqOutConeComb qm` of a sequential Quartz module `qm` matches `combOutConeAig gSeq` of a lowered
sequential gate-level netlist `lc` via ARiSCA `SPEC_MITER`, then at every `(s, i)` state and input
pair, `evalNetlistOut lc.elabNet` matches `qm.step`'s output bit-for-bit. -/
theorem quartzSeq_outCone_eq_loweredNetlist_of_ariscaMiter {In State Out : QType}
    (qm : QSeqModule In State Out) (hqwf : qm.Wf) (hOutLe : Out.size ≤ 128)
    {mod : NetlistModule} {lib : CellLib} {lc : LoweredCircuit}
    (hlc : lowerNetlist mod lib = .ok lc)
    {resets : Array LatchReset} {gSpec gSeq gMiter : AigerSeq}
    (hcomp : compileWordToAigSeq (qseqOutConeComb qm).flatten = some gSpec)
    (hseq : lc.toAigerSeq resets = .ok gSeq)
    (hmiter : buildAriscaMiterAiger gSpec (combOutConeAig gSeq) = some gMiter)
    (har : Arisca.Spec.ariscaCircuitProp 2#32 gMiter.toArisca) :
    ∃ (hPiFlop : lc.elabNet.piIds.size + lc.elabNet.flops.size = State.size + In.size)
      (hOut : lc.elabNet.poSigs.size = Out.size),
      ∀ (s : State.interp) (i : In.interp)
        (inpBits : Bits lc.elabNet.piIds.size) (stBits : Bits lc.elabNet.flops.size),
        Bits.cast hPiFlop (appendBitsLoHi inpBits stBits) = qtypeToBits (.pair State In) (s, i) →
        qtypeOfBits Out (Bits.cast hOut (evalNetlistOut lc.elabNet inpBits stBits)) =
          ((qm.step QType.interp QType.interpFn).interp (s, i)).2 := by
  have ⟨hwfElab, hlow⟩ := lowerNetlist_wf_parts hlc
  exact quartzSeq_outCone_eq_elabNetlist_of_ariscaMiter qm hqwf hOutLe hwfElab hlow hcomp hseq
    hmiter har

/-- End-to-end `<= std3` sequential next-state cone bridge: if `qseqNextStateConeComb qm` matches
`combNextConeAig gSeq` via ARiSCA `SPEC_MITER` (`State.size ≤ 128`), then `evalNetlistNext true`
matches `qm.step`'s next-state component bit-for-bit. -/
theorem quartzSeq_nextStateCone_eq_loweredNetlist_of_ariscaMiter {In State Out : QType}
    (qm : QSeqModule In State Out) (hqwf : qm.Wf) (hStLe : State.size ≤ 128)
    {mod : NetlistModule} {lib : CellLib} {lc : LoweredCircuit}
    (hlc : lowerNetlist mod lib = .ok lc)
    {resets : Array LatchReset} {gSpec gSeq gMiter : AigerSeq}
    (hcomp : compileWordToAigSeq (qseqNextStateConeComb qm).flatten = some gSpec)
    (hseq : lc.toAigerSeq resets = .ok gSeq)
    (hmiter : buildAriscaMiterAiger gSpec (combNextConeAig gSeq) = some gMiter)
    (har : Arisca.Spec.ariscaCircuitProp 2#32 gMiter.toArisca) :
    ∃ (hPiFlop : lc.elabNet.piIds.size + lc.elabNet.flops.size = State.size + In.size)
      (hSt : lc.elabNet.flops.size = State.size),
      ∀ (s : State.interp) (i : In.interp)
        (inpBits : Bits lc.elabNet.piIds.size) (stBits : Bits lc.elabNet.flops.size),
        Bits.cast hPiFlop (appendBitsLoHi inpBits stBits) = qtypeToBits (.pair State In) (s, i) →
        qtypeOfBits State (Bits.cast hSt (evalNetlistNext true lc.elabNet inpBits stBits)) =
          ((qm.step QType.interp QType.interpFn).interp (s, i)).1 := by
  have ⟨hwfElab, hlow⟩ := lowerNetlist_wf_parts hlc
  have hElabSnd := elabToAigerSeq_sound hwfElab hlow hseq
  have hConeWf : (combNextConeAig gSeq).Wf :=
    (aigerSeqWithCombOuts_wf hElabSnd.1 gSeq.latchNext hElabSnd.1.latchNext_bd).1
  rcases quartzComb_eq_aiger_of_ariscaMiter (qseqNextStateConeComb qm)
      (qseqNextStateConeComb_wf qm hqwf) hStLe hcomp hConeWf hmiter har with
    ⟨hI, hO, hQ, _⟩
  have hPiFlop : lc.elabNet.piIds.size + lc.elabNet.flops.size = State.size + In.size := by
    have h1 : (combNextConeAig gSeq).I = gSeq.I + gSeq.L := rfl
    rw [← hElabSnd.2.1, ← hElabSnd.2.2.1, ← h1]
    exact hI
  have hSt : lc.elabNet.flops.size = State.size := by
    have hO' : (combNextConeAig gSeq).O = gSeq.latchNext.size := rfl
    rw [← hElabSnd.2.2.1, ← hElabSnd.1.latchNext_sz, ← hO']
    exact hO
  refine ⟨hPiFlop, hSt, fun s i inpBits stBits hMatch => ?_⟩
  have hPiEq : lc.elabNet.piIds.size = gSeq.I := hElabSnd.2.1.symm
  have hFlopEq : lc.elabNet.flops.size = gSeq.L := hElabSnd.2.2.1.symm
  have hCombEq : Bits.cast hSt (evalNetlistNext true lc.elabNet inpBits stBits) =
      Bits.cast hO (evalCombBits (combNextConeAig gSeq)
        (Bits.cast hI.symm (qtypeToBits (.pair State In) (s, i)))) := by
    funext k
    have hkFl : k.val < lc.elabNet.flops.size := by rw [hSt]; exact k.isLt
    have hkG : k.val < gSeq.L := by rw [← hFlopEq]; exact hkFl
    have hNet := (hElabSnd.2.2.2.2 inpBits stBits hPiEq hFlopEq).1 ⟨k.val, hkFl⟩
    have hCone := (combNextConeAig_sound hElabSnd.1 (Bits.cast hPiEq inpBits)
      (Bits.cast hFlopEq stBits) ⟨k.val, hkG⟩).2.2
    have hInEq := appendBits_cast_match hPiEq hFlopEq hI.symm hPiFlop inpBits stBits
      (qtypeToBits (.pair State In) (s, i)) hMatch
    have hkCone : k.val < (combNextConeAig gSeq).O := by rw [hO]; exact k.isLt
    have hCone' := (congrArg (fun x => evalCombBits (combNextConeAig gSeq) x ⟨k.val, hkCone⟩)
      hInEq).trans hCone
    have hEval : evalNetlistNext true lc.elabNet inpBits stBits (Fin.cast hSt.symm k) =
        evalNetlistNext true lc.elabNet inpBits stBits ⟨k.val, hkFl⟩ := rfl
    have hEvalC : evalCombBits (combNextConeAig gSeq)
        (Bits.cast hI.symm (qtypeToBits (.pair State In) (s, i))) (Fin.cast hO.symm k) =
        evalCombBits (combNextConeAig gSeq)
        (Bits.cast hI.symm (qtypeToBits (.pair State In) (s, i))) ⟨k.val, hkCone⟩ := rfl
    change evalNetlistNext true lc.elabNet inpBits stBits (Fin.cast hSt.symm k) =
      evalCombBits (combNextConeAig gSeq) (Bits.cast hI.symm (qtypeToBits (.pair State In) (s, i)))
        (Fin.cast hO.symm k)
    exact hEval.trans (hNet.symm.trans (hCone'.symm.trans hEvalC.symm))
  rw [hCombEq, ← qseqNextStateConeComb_eval qm s i]
  exact hQ (s, i)

end

end LeanQbe.T.Examples.Quartz.Backend
