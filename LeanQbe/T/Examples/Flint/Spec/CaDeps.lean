/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Std.BigNum.Spec
public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.Flint.Ref.Poly
public import LeanQbe.T.Examples.Flint.Ref.Ca
public import LeanQbe.T.Examples.Flint.Spec.Mag
public import LeanQbe.T.Examples.Flint.Spec.Arf
public import LeanQbe.T.Examples.Flint.Spec.Arb
public import LeanQbe.T.Examples.Flint.Spec.Poly
public import LeanQbe.T.Examples.Flint.Spec.BigNumOom
public import LeanQbe.T.Examples.Flint.Spec.Qqbar
public import LeanQbe.T.Examples.Flint.Spec.Ca

/-!
# Calcium Logical Models, Heap Predicates, & Upstream Dependency Contracts (`Spec/CaDeps.lean`)
Arch-free, exit-insensitive (`Spec.XFree`), unbudgeted separation-logic contracts matching
`flintCaField_fns ++ flintCa_fns ++ flintCaPoly_fns ++ flintCaMat_fns` (`29 + 57 + 8 + 13 = 107`
functions) verbatim, cleanly decoupled from in-flight upstream modules via `CaDeps`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Examples.Flint.Ref

@[expose] public section

/-! ## 1. Pure Logical Models (`CaCtxLayout`, `CaExtEntry`, `CaFieldEntry`, `CaCtxState`) -/

/-- Constant pointer & capacity layout of an initialized `ca_ctx_t` (`120` B). -/
structure CaCtxLayout where
  polyPtr : BitVec 64
  arbPtr : BitVec 64
  qctxPtr : BitVec 64
  poolPtr : BitVec 64
  arenaPtr : BitVec 64
  scrPtr : BitVec 64
  scrCap : Nat
  extsPtr : BitVec 64
  extCap : Nat
  fieldsPtr : BitVec 64
  fieldCap : Nat
  argsPtr : BitVec 64
  argCap : Nat
def CaCtxLayout.Wf (L : CaCtxLayout) : Prop :=
  L.scrCap < 2 ^ 58 ∧ 0 < L.scrPtr.toNat ∧ L.scrPtr.toNat + L.scrCap < 2 ^ 64 ∧
  1 ≤ L.extCap ∧ L.extCap < 2 ^ 24 ∧ 1 ≤ L.fieldCap ∧ L.fieldCap < 2 ^ 24 ∧ L.argCap < 2 ^ 24
def caCNeg (z : CComplex) : CComplex := (-z.1, -z.2)
def caDistGt (d x y : CReal) : Prop := d < x - y ∨ d < y - x

/-- Quarter-separated `qqbar` enclosure (`4 * max(rr, ri) < L∞ dist` to every other root). -/
def CaQqbarQSep (P : FmpzPoly) (z : CComplex) (b : AcbVal) : Prop :=
  ∃ br bi : RatBall,
    b = (.ball br, .ball bi) ∧ b.contains z ∧ ∀ w : CComplex, evalZPolyC P w = (0, 0) → w ≠ z →
      caDistGt (CReal.ofRat (4 * max br.rad bi.rad)) z.1 w.1 ∨
      caDistGt (CReal.ofRat (4 * max br.rad bi.rad)) z.2 w.2
def caAcbOverlaps (a b : AcbVal) : Prop := ∃ u : CComplex, a.contains u ∧ b.contains u
def caArbIsExactZero : ArbVal → Bool
  | .ball b => decide (b.mid = 0 ∧ b.rad = 0)
  | .indet => false
def caAcbIsReal (v : AcbVal) : Bool := caArbIsExactZero v.2
def caArbNeg : ArbVal → ArbVal
  | .ball b => .ball ⟨-b.mid, b.rad, b.rad_nonneg⟩
  | .indet => .indet
def caAcbNeg (v : AcbVal) : AcbVal := (caArbNeg v.1, caArbNeg v.2)

/-- Logical snapshot of one `ca_ext_t` (`224` B) entry in `ctx->exts`. -/
structure CaExtEntry where
  kind : CaExtKind
  argIdx : Option Nat
  qEnc : AcbVal
  enc : AcbVal
  prec : Nat
def CaExtEntry.ConjSound (e : CaExtEntry) : Prop :=
  match e.kind with
  | .constPi | .constLog2 => True
  | .qqbar poly z =>
    (caAcbIsReal e.enc = true ∧ z.2 = 0) ∨ poly = [1, 0, 1] ∨ z.1 * z.1 + z.2 * z.2 = 1
  | .sqrtOf _ | .expOf _ | .logOf _ | .atanOf _ | .atanhOf _ => e.kind.denote.2 = 0
def CaExtEntry.CanonQuad (e : CaExtEntry) : Prop :=
  match e.kind with
  | .qqbar poly z =>
    (poly = [1, 0, 1] → z = (0, 1)) ∧
    (∀ d : Int, 0 < d → poly = [-d, 0, 1] → z = (cSqrt (CReal.ofRat (d : Rat)), 0))
  | _ => True

/-- Logical snapshot of one `ca_field_t` (`96` B) entry in `ctx->fields`. -/
inductive CaFieldEntry where
  | qq
  | nf (extIdx : Nat) (nfMod : FmpqPoly)
  | mpoly (extIdxs : List Nat) (ideal : List FmpzMpoly) (isVieta : Bool)
      (vietaScale : Int) (vietaPoly : FmpzPoly)
def CaFieldEntry.extIdxs : CaFieldEntry → List Nat
  | .qq => []
  | .nf e _ => [e]
  | .mpoly es _ _ _ _ => es
def CaFieldEntry.scale : CaFieldEntry → Int
  | .mpoly _ _ true s _ => s
  | _ => 1
noncomputable def CaFieldEntry.toRef (exts : List CaExtEntry) : CaFieldEntry → CaFieldRef
  | .qq => ⟨[], []⟩
  | .nf e _ =>
    match exts[e]? with
    | some ent => ⟨[ent.kind], []⟩
    | none => ⟨[], []⟩
  | .mpoly es ideal isVieta s vp =>
    if isVieta then
      ⟨es.map (fun i =>
        let z := match exts[i]? with | some ent => ent.kind.denote | none => (0, 0)
        .qqbar vp (CComplex.cMul (CReal.ofRat (s : Rat), 0) z)), ideal⟩
    else
      ⟨es.map (fun i => match exts[i]? with | some ent => ent.kind | none => .constPi), ideal⟩
structure CaCtxState where
  exts : List CaExtEntry
  fields : List CaFieldEntry
  args : List CaElemRef
  precLim : BitVec 64
  vietaLim : BitVec 64
  trigForm : BitVec 64
  argSnap : Nat → Mem 64 := fun _ => ∅
noncomputable def CaCtxState.toRef (cs : CaCtxState) : CaCtxRef :=
  ⟨cs.fields.map (·.toRef cs.exts)⟩
def caElemFieldIdx : CaElemRef → Nat
  | .rat _ => 0
  | .nf fi _ => fi
  | .mpolyQ fi _ _ => fi
  | .special _ => 0
def caFieldScale (cs : CaCtxState) (fi : Nat) : Int :=
  (cs.fields[fi]?.map CaFieldEntry.scale).getD 1
def CaFieldCompatible (cs : CaCtxState) (f1 f2 : Nat) : Prop :=
  f1 = f2 ∨ f1 = 0 ∨ f2 = 0 ∨ (caFieldScale cs f1 = 1 ∧ caFieldScale cs f2 = 1)
def CaElemWf (cs : CaCtxState) (x : CaElemRef) : Prop :=
  match x with
  | .rat _ => True
  | .nf fi poly =>
    fi < cs.fields.length ∧ (∃ e m, cs.fields[fi]? = some (.nf e m)) ∧ qPolyIsNormal poly
  | .mpolyQ fi num den =>
    ∃ es id iv sc vp, cs.fields[fi]? = some (.mpoly es id iv sc vp) ∧
      num.nvars = es.length ∧ den.nvars = es.length ∧ mpolyQIsCanonical ⟨num, den⟩ ∧
      mpolyExpsU32 num.terms ∧ mpolyExpsU32 den.terms
  | .special tag => 0 < tag ∧ tag < 2 ^ 64
def CaElemReduceWf (cs : CaCtxState) (x : CaElemRef) : Prop :=
  match x with
  | .mpolyQ fi num den =>
    ∃ es id iv sc vp, cs.fields[fi]? = some (.mpoly es id iv sc vp) ∧
      num.nvars = es.length ∧ den.nvars = es.length ∧ mpolyIsCanonical num ∧
      mpolyIsCanonical den ∧ den.terms ≠ [] ∧ mpolyExpsU32 num.terms ∧ mpolyExpsU32 den.terms
  | _ => CaElemWf cs x
def CaExtEntry.WfAt (cs : CaCtxState) (idx : Nat) (e : CaExtEntry) : Prop :=
  e.kind.Wf ∧ e.enc.contains e.kind.denote ∧ match e.kind with
  | .qqbar poly val =>
    e.argIdx = none ∧ zPolyIsNormal poly ∧ 2 ≤ poly.length ∧ CaQqbarQSep poly val e.qEnc
  | .constPi | .constLog2 => e.argIdx = none
  | .expOf arg | .logOf arg | .sqrtOf arg =>
    ∃ aidx argElem, e.argIdx = some aidx ∧ cs.args[aidx]? = some argElem ∧
      CaElemWf cs argElem ∧ caFieldScale cs (caElemFieldIdx argElem) = 1 ∧
      caDen cs.toRef argElem = some arg ∧
      (∀ (f : CaFieldEntry), cs.fields[caElemFieldIdx argElem]? = some f → ∀ k ∈ f.extIdxs, k < idx)
  | .atanOf _ | .atanhOf _ => False
def CaFieldEntry.Wf (exts : List CaExtEntry) (f : CaFieldEntry) : Prop :=
  (f.toRef exts).Valid ∧ match f with
  | .qq => True
  | .nf e nfMod =>
    ∃ P z ent, exts[e]? = some ent ∧ ent.kind = .qqbar P z ∧
      qPolyIsMonic nfMod ∧ 2 ≤ nfMod.length ∧ evalQPolyC nfMod z = (0, 0)
  | .mpoly es ideal isVieta s vp =>
    (∀ i ∈ es, i < exts.length) ∧ es.length < 2 ^ 24 ∧
    (∀ g ∈ ideal, g.nvars = es.length ∧ mpolyIsCanonical g ∧ mpolyExpsU32 g.terms ∧
      (∀ t, g.terms.head? = some t → t.coeff = 1)) ∧
    (isVieta = false → s = 1) ∧ (isVieta = true → 0 < s ∧ vp ≠ []) ∧ 0 < es.length ∧ es.Nodup
def CaCtxState.Wf (L : CaCtxLayout) (cs : CaCtxState) : Prop :=
  L.Wf ∧ cs.exts.length ≤ L.extCap ∧ cs.fields.length ≤ L.fieldCap ∧ cs.args.length ≤ L.argCap ∧
  cs.fields[0]? = some .qq ∧ (∀ (i : Nat) (hi : i < cs.exts.length), (cs.exts[i]'hi).WfAt cs i) ∧
  (∀ f ∈ cs.fields, f.Wf cs.exts) ∧ (∀ a ∈ cs.args, CaElemWf cs a) ∧
  (∀ i : Nat, cs.fields[i]? = some .qq → i = 0)
def CaCtxState.Extends (c c' : CaCtxState) : Prop :=
  c.exts.length ≤ c'.exts.length ∧ c.fields.length ≤ c'.fields.length ∧
  c.args.length ≤ c'.args.length ∧ (∀ i, i < c.exts.length →
    ∃ e e', c.exts[i]? = some e ∧ c'.exts[i]? = some e' ∧
      e'.kind = e.kind ∧ e'.argIdx = e.argIdx ∧ e'.qEnc = e.qEnc ∧
      (∀ p z, e.kind = .qqbar p z → caAcbIsReal e.enc = true → caAcbIsReal e'.enc = true)) ∧
  (∀ i, i < c.fields.length → c'.fields[i]? = c.fields[i]?) ∧
  (∀ i, i < c.args.length → c'.args[i]? = c.args[i]?) ∧
  (∀ i, i < c.args.length → c'.argSnap i = c.argSnap i) ∧
  c'.precLim = c.precLim
def CaCtxState.CanonQuad (cs : CaCtxState) : Prop := ∀ e ∈ cs.exts, e.CanonQuad
def CaElemConjSound (cs : CaCtxState) (x : CaElemRef) : Prop :=
  ∀ (f : CaFieldEntry), cs.fields[caElemFieldIdx x]? = some f →
    ∀ i ∈ f.extIdxs, ∀ (e : CaExtEntry), cs.exts[i]? = some e → e.ConjSound
def CaCtxState.LogNonzero (cs : CaCtxState) : Prop :=
  ∀ e ∈ cs.exts, ∀ arg, e.kind = .logOf arg → arg ≠ (0, 0)
def CaIsPole (cs : CaCtxState) (x : CaElemRef) : Prop :=
  match x with
  | .special _ => True
  | .mpolyQ fi num den =>
    ∃ f, cs.fields[fi]? = some f ∧ evalMpolyC num (f.toRef cs.exts).env ≠ (0, 0) ∧
      evalMpolyC den (f.toRef cs.exts).env = (0, 0)
  | _ => False
def CaPoolStep (st st' : PoolState) : Prop := st'.Wf ∧ st.Extends st'
def CaPolyStep (st st' : PoolState) (ar ar' : ArenaState) : Prop :=
  st'.Wf ∧ st.Extends st' ∧ ar'.Wf ∧ ar.Extends ar'
def CaStep (st st' : PoolState) (ar ar' : ArenaState) (cs cs' : CaCtxState) : Prop :=
  st'.Wf ∧ st.Extends st' ∧ ar'.Wf ∧ ar.Extends ar' ∧ cs.Extends cs' ∧
  (cs.CanonQuad → cs'.CanonQuad) ∧ (cs.LogNonzero → cs'.LogNonzero)
noncomputable def caZPow (z : CComplex) (e : Int) : CComplex :=
  if 0 ≤ e then caComplexPow z e.toNat else caComplexInv (caComplexPow z (-e).toNat)

/-! ## 2. Concrete Separation-Logic Heap Predicates (`CaFull*`, `CaReads`, `CaReadable`) -/

def memSub (mSub m : Mem 64) : Prop :=
  ∀ (k : BitVec 64) (v : UInt8), mSub[k]? = some v → m[k]? = some v
def CaPolyCtxPtrs (polyPtr poolPtr arenaPtr : BitVec 64)
    (st : PoolState) (ar : ArenaState) : Mem 64 → Prop :=
  cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
  BiPool.At poolPtr st ⋆ FlintArenaAt arenaPtr ar
def CaArbCtxPtrs (arbPtr poolPtr scrPtr : BitVec 64) (scrCap : Nat)
    (st : PoolState) : Mem 64 → Prop :=
  fun m =>
    scrCap < 2 ^ 58 ∧ 0 < scrPtr.toNat ∧ scrPtr.toNat + scrCap < 2 ^ 64 ∧
    (cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
     cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
     BiPool.At poolPtr st ⋆ region scrPtr scrCap) m
def CaQqbarCtxPtrs (qctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64) (scrCap : Nat)
    (st : PoolState) (ar : ArenaState) : Mem 64 → Prop :=
  fun m =>
    scrCap < 2 ^ 58 ∧ 0 < scrPtr.toNat ∧ scrPtr.toNat + scrCap < 2 ^ 64 ∧
    (cell64 qctxPtr polyPtr ⋆ cell64 (qctxPtr + 8#64) arbPtr ⋆
     cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
     cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
     cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
     BiPool.At poolPtr st ⋆ FlintArenaAt arenaPtr ar ⋆ region scrPtr scrCap) m
def CaHdrSlot (p : BitVec 64) : Mem 64 → Prop := region p 144
def CaFullSlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ D : BitVec 64 → Prop, (CaHdrSlot p ⋆ MemDom D) m
def CaFullSlotsAt (p : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => CaFullSlot p ⋆ CaFullSlotsAt (p + 144#64) n
def CaInitAt (st : PoolState) (p : BitVec 64) : Mem 64 → Prop :=
  cell64 p 0#64 ⋆ cell64 (p + 8#64) 0#64 ⋆ BigRat.AtRat st (p + 16#64) 0 ⋆
  FmpqPolyEmptySlot (p + 32#64) ⋆
  cell64 (p + 64#64) 0#64 ⋆ cell64 (p + 72#64) 0#64 ⋆ cell64 (p + 80#64) 0#64 ⋆
  cell64 (p + 88#64) 0#64 ⋆ cell64 (p + 96#64) 0#64 ⋆ cell64 (p + 104#64) 0#64 ⋆
  cell64 (p + 112#64) 0#64 ⋆ cell64 (p + 120#64) 0#64 ⋆ cell64 (p + 128#64) 0#64 ⋆
  cell64 (p + 136#64) 0#64
def CaFullAt (st : PoolState) (p : BitVec 64) (x : CaElemRef) : Mem 64 → Prop :=
  match x with
  | .rat q =>
    cell64 p 0#64 ⋆ cell64 (p + 8#64) 0#64 ⋆ BigRat.AtRat st (p + 16#64) q ⋆ region (p + 32#64) 112
  | .nf fi poly =>
    cell64 p (BitVec.ofNat 64 fi) ⋆ cell64 (p + 8#64) 0#64 ⋆
    BigRat.Slot (p + 16#64) ⋆ FmpqPolyAt st (p + 32#64) poly ⋆ region (p + 64#64) 80
  | .mpolyQ fi num den =>
    cell64 p (BitVec.ofNat 64 fi) ⋆ cell64 (p + 8#64) 0#64 ⋆
    BigRat.Slot (p + 16#64) ⋆ region (p + 32#64) 32 ⋆ FmpzMpolyQAt st (p + 64#64) ⟨num, den⟩
  | .special tag =>
    fun m => ∃ fIdx : BitVec 64,
      (cell64 p fIdx ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 tag) ⋆ region (p + 16#64) 128) m
def CaFullReduceAt (st : PoolState) (p : BitVec 64) (x : CaElemRef) : Mem 64 → Prop :=
  match x with
  | .mpolyQ fi num den =>
    cell64 p (BitVec.ofNat 64 fi) ⋆ cell64 (p + 8#64) 0#64 ⋆
    BigRat.Slot (p + 16#64) ⋆ region (p + 32#64) 32 ⋆
    FmpzMpolyAt st (p + 64#64) num ⋆ FmpzMpolyAt st (p + 104#64) den
  | _ => CaFullAt st p x
def CaFullArrayAt (st : PoolState) (p : BitVec 64) : List CaElemRef → Mem 64 → Prop
  | [] => emp
  | x :: xs => CaFullAt st p x ⋆ CaFullArrayAt st (p + 144#64) xs
def CaArgArrayAt (st : PoolState) (p : BitVec 64) (args : List CaElemRef)
    (snaps : Nat → Mem 64) (idx : Nat := 0) : Mem 64 → Prop :=
  match args with
  | [] => emp
  | x :: xs => (fun m => m = snaps idx ∧ CaFullAt st p x m) ⋆
      CaArgArrayAt st (p + 144#64) xs snaps (idx + 1)
def BigRatReads (st : PoolState) (m : Mem 64) (p : BitVec 64) (q : Rat) : Prop :=
  ∃ mSub : Mem 64, memSub mSub m ∧ BigRat.AtRat st p q mSub
def FmpqPolyReads (st : PoolState) (m : Mem 64) (p : BitVec 64) (P : FmpqPoly) : Prop :=
  ∃ mSub : Mem 64, memSub mSub m ∧ FmpqPolyAt st p P mSub
def FmpzMpolyReads (st : PoolState) (m : Mem 64) (p : BitVec 64) (P : FmpzMpoly) : Prop :=
  ∃ mSub : Mem 64, memSub mSub m ∧ FmpzMpolyAt st p P mSub
def FmpzMpolyQReads (st : PoolState) (m : Mem 64) (p : BitVec 64) (Q : FmpzMpolyQ) : Prop :=
  mpolyQIsCanonical Q ∧ FmpzMpolyReads st m p Q.num ∧ FmpzMpolyReads st m (p + 40#64) Q.den
def AcbReads (st : PoolState) (m : Mem 64) (p : BitVec 64) (v : AcbVal) : Prop :=
  ∃ mSub : Mem 64, memSub mSub m ∧ AcbAt st p v mSub
def CaReads (st : PoolState) (m : Mem 64) (p : BitVec 64) (x : CaElemRef) : Prop :=
  match x with
  | .rat q =>
    loadVal m i64 p = some 0#64 ∧ loadVal m i64 (p + 8#64) = some 0#64 ∧
    BigRatReads st m (p + 16#64) q
  | .nf fi poly =>
    loadVal m i64 p = some (BitVec.ofNat 64 fi) ∧ loadVal m i64 (p + 8#64) = some 0#64 ∧
    (∃ qn qd : BitVec 64, loadVal m i64 (p + 16#64) = some qn ∧
      loadVal m i64 (p + 24#64) = some qd) ∧ FmpqPolyReads st m (p + 32#64) poly
  | .mpolyQ fi num den =>
    loadVal m i64 p = some (BitVec.ofNat 64 fi) ∧ loadVal m i64 (p + 8#64) = some 0#64 ∧
    (∃ qn qd : BitVec 64, loadVal m i64 (p + 16#64) = some qn ∧
      loadVal m i64 (p + 24#64) = some qd) ∧ FmpzMpolyQReads st m (p + 64#64) ⟨num, den⟩
  | .special tag =>
    (∃ fIdx : BitVec 64, loadVal m i64 p = some fIdx) ∧
    loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 tag) ∧
    (∃ qn qd : BitVec 64, loadVal m i64 (p + 16#64) = some qn ∧ loadVal m i64 (p + 24#64) = some qd)
def CaShallowArgReads (_L : CaCtxLayout) (st : PoolState) (cs : CaCtxState)
    (mR : Mem 64) (p : BitVec 64) (x : CaElemRef) : Prop :=
  ∃ (fi aidx : Nat) (Nx Dx P : FmpzMpoly),
    aidx < cs.args.length ∧ cs.args[aidx]? = some (.mpolyQ fi Nx Dx) ∧ (P = Nx ∨ P = Dx) ∧
    x = .mpolyQ fi P ⟨P.nvars, [⟨1, List.replicate P.nvars 0⟩]⟩ ∧
    loadVal mR i64 p = some (BitVec.ofNat 64 fi) ∧ loadVal mR i64 (p + 8#64) = some 0#64 ∧
    (∃ qn qd, loadVal mR i64 (p + 16#64) = some qn ∧ loadVal mR i64 (p + 24#64) = some qd) ∧
    mpolyQIsCanonical ⟨P, ⟨P.nvars, [⟨1, List.replicate P.nvars 0⟩]⟩⟩ ∧
    FmpzMpolyReads st mR (p + 104#64) ⟨P.nvars, [⟨1, List.replicate P.nvars 0⟩]⟩ ∧
    ((cs.argSnap aidx).inter mR = ∅ →
      FmpzMpolyReads st ((cs.argSnap aidx).union mR) (p + 64#64) P)
def CaReadable (L : CaCtxLayout) (st : PoolState) (cs : CaCtxState)
    (mR : Mem 64) (p : BitVec 64) (x : CaElemRef) : Prop :=
  CaReads st mR p x ∨ (∃ aidx : Nat, aidx < cs.args.length ∧
    p = L.argsPtr + BitVec.ofNat 64 (144 * aidx) ∧ cs.args[aidx]? = some x) ∨
  CaShallowArgReads L st cs mR p x
def CaExtFullAt (st : PoolState) (p : BitVec 64) (e : CaExtEntry) : Mem 64 → Prop :=
  fun m => ∃ (hash auxFlag : BitVec 64),
    (cell64 p (caExtTag e.kind) ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 e.prec) ⋆
     cell64 (p + 16#64) (match e.argIdx with
       | some i => BitVec.ofNat 64 i | none => 0xFFFFFFFFFFFFFFFF#64) ⋆ cell64 (p + 24#64) hash ⋆
     (match e.kind with
      | .qqbar poly _ => FmpzPolyAt st (p + 32#64) poly ⋆ AcbAt st (p + 56#64) e.qEnc
      | _ => FmpzPolyEmptySlot (p + 32#64) ⋆ AcbAt st (p + 56#64) e.qEnc) ⋆
     AcbAt st (p + 136#64) e.enc ⋆ cell64 (p + 216#64) auxFlag) m
def CaExtArrayAt (st : PoolState) (p : BitVec 64) : List CaExtEntry → Mem 64 → Prop
  | [] => emp
  | e :: es => CaExtFullAt st p e ⋆ CaExtArrayAt st (p + 224#64) es
def CaFieldFullAt (st : PoolState) (p : BitVec 64) (f : CaFieldEntry) : Mem 64 → Prop :=
  match f with
  | .qq =>
    cell64 p 0#64 ⋆ cell64 (p + 8#64) 0#64 ⋆ cell64 (p + 16#64) 0#64 ⋆
    FmpqPolyEmptySlot (p + 24#64) ⋆
    cell64 (p + 56#64) 0#64 ⋆ cell64 (p + 64#64) 0#64 ⋆ cell64 (p + 72#64) 0#64 ⋆
    cell64 (p + 80#64) 0#64 ⋆ cell64 (p + 88#64) 3#64
  | .nf extIdx nfMod =>
    fun m => ∃ extPtr : BitVec 64,
      (cell64 p 1#64 ⋆ cell64 (p + 8#64) 1#64 ⋆ cell64 (p + 16#64) extPtr ⋆
       array64 extPtr [BitVec.ofNat 64 extIdx] ⋆ FmpqPolyAt st (p + 24#64) nfMod ⋆
       cell64 (p + 56#64) 0#64 ⋆ cell64 (p + 64#64) 0#64 ⋆ cell64 (p + 72#64) 0#64 ⋆
       cell64 (p + 80#64) 0#64 ⋆ cell64 (p + 88#64) 3#64) m
  | .mpoly extIdxs ideal isVieta scale _ =>
    fun m => ∃ (extPtr idealPtr hScale : BitVec 64) (idealCap : Nat),
      ideal.length ≤ idealCap ∧ idealCap < 2 ^ 30 ∧ BigInt.Denotes st hScale scale ∧
      (cell64 p 2#64 ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 extIdxs.length) ⋆
       cell64 (p + 16#64) extPtr ⋆ array64 extPtr (extIdxs.map (BitVec.ofNat 64)) ⋆
       FmpqPolyEmptySlot (p + 24#64) ⋆ cell64 (p + 56#64) idealPtr ⋆
       cell64 (p + 64#64) (BitVec.ofNat 64 ideal.length) ⋆
       cell64 (p + 72#64) (BitVec.ofNat 64 idealCap) ⋆
       cell64 (p + 80#64) (if isVieta then 1#64 else 0#64) ⋆ cell64 (p + 88#64) hScale ⋆
       FmpzMpolyArrayAt st idealPtr ideal ⋆ region (idealPtr + BitVec.ofNat 64 (40 * ideal.length))
         (40 * (idealCap - ideal.length))) m
def CaFieldReads (st : PoolState) (m : Mem 64) (p : BitVec 64) (f : CaFieldEntry) : Prop :=
  ∃ mSub : Mem 64, memSub mSub m ∧ CaFieldFullAt st p f mSub
def CaFieldReadable (L : CaCtxLayout) (st : PoolState) (cs : CaCtxState)
    (mR : Mem 64) (p : BitVec 64) (f : CaFieldEntry) : Prop :=
  CaFieldReads st mR p f ∨
  ∃ fi : Nat, cs.fields[fi]? = some f ∧ p = L.fieldsPtr + BitVec.ofNat 64 (96 * fi)
def CaPolyReadable (L : CaCtxLayout) (st : PoolState) (cs : CaCtxState)
    (mR : Mem 64) (p : BitVec 64) (P : FmpzPoly) : Prop :=
  FmpzPolyReads st mR p P ∨
  (∃ (ei : Nat) (e : CaExtEntry) (z : CComplex),
    cs.exts[ei]? = some e ∧ e.kind = .qqbar P z ∧
    p = L.extsPtr + BitVec.ofNat 64 (224 * ei) + 32#64) ∨
  (∃ (ai fi : Nat) (Q : FmpqPoly),
    ai < cs.args.length ∧ cs.args[ai]? = some (.nf fi Q) ∧
    (cs.argSnap ai).inter mR = ∅ ∧ FmpzPolyReads st ((cs.argSnap ai).union mR) p P)
def FmpzMpolyInitSlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => FmpzMpolyEmptySlot p m ∨ region p 40 m
def CaFieldArrayAt (st : PoolState) (p : BitVec 64) : List CaFieldEntry → Mem 64 → Prop
  | [] => emp
  | f :: fs => CaFieldFullAt st p f ⋆ CaFieldArrayAt st (p + 96#64) fs
def CaCtxFullAt (L : CaCtxLayout) (ctxPtr : BitVec 64) (st : PoolState) (ar : ArenaState)
    (cs : CaCtxState) : Mem 64 → Prop :=
  fun m => cs.Wf L ∧ (cell64 ctxPtr L.polyPtr ⋆ cell64 (ctxPtr + 8#64) L.arbPtr ⋆
     cell64 (ctxPtr + 16#64) L.qctxPtr ⋆ cell64 (ctxPtr + 24#64) L.extsPtr ⋆
     cell64 (ctxPtr + 32#64) (BitVec.ofNat 64 cs.exts.length) ⋆
     cell64 (ctxPtr + 40#64) (BitVec.ofNat 64 L.extCap) ⋆ cell64 (ctxPtr + 48#64) L.fieldsPtr ⋆
     cell64 (ctxPtr + 56#64) (BitVec.ofNat 64 cs.fields.length) ⋆
     cell64 (ctxPtr + 64#64) (BitVec.ofNat 64 L.fieldCap) ⋆ cell64 (ctxPtr + 72#64) L.argsPtr ⋆
     cell64 (ctxPtr + 80#64) (BitVec.ofNat 64 cs.args.length) ⋆
     cell64 (ctxPtr + 88#64) (BitVec.ofNat 64 L.argCap) ⋆
     cell64 (ctxPtr + 96#64) cs.precLim ⋆ cell64 (ctxPtr + 104#64) cs.vietaLim ⋆
     cell64 (ctxPtr + 112#64) cs.trigForm ⋆
     CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr L.scrPtr L.scrCap st ar ⋆
     CaExtArrayAt st L.extsPtr cs.exts ⋆ region (L.extsPtr + BitVec.ofNat 64 (224 * cs.exts.length))
       (224 * (L.extCap - cs.exts.length)) ⋆ CaFieldArrayAt st L.fieldsPtr cs.fields ⋆
     region (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length))
       (96 * (L.fieldCap - cs.fields.length)) ⋆ CaArgArrayAt st L.argsPtr cs.args cs.argSnap ⋆
     region (L.argsPtr + BitVec.ofNat 64 (144 * cs.args.length))
       (144 * (L.argCap - cs.args.length))) m
def CaCtxCoreAt (L : CaCtxLayout) (ctxPtr : BitVec 64) (st : PoolState) (ar : ArenaState)
    (cs : CaCtxState) (fSkip aSkip : Nat) : Mem 64 → Prop :=
  fun m => cs.Wf L ∧ cs.fields.length + fSkip ≤ L.fieldCap ∧ cs.args.length + aSkip ≤ L.argCap ∧
    (cell64 ctxPtr L.polyPtr ⋆ cell64 (ctxPtr + 8#64) L.arbPtr ⋆
     cell64 (ctxPtr + 16#64) L.qctxPtr ⋆ cell64 (ctxPtr + 24#64) L.extsPtr ⋆
     cell64 (ctxPtr + 32#64) (BitVec.ofNat 64 cs.exts.length) ⋆
     cell64 (ctxPtr + 40#64) (BitVec.ofNat 64 L.extCap) ⋆ cell64 (ctxPtr + 48#64) L.fieldsPtr ⋆
     cell64 (ctxPtr + 56#64) (BitVec.ofNat 64 cs.fields.length) ⋆
     cell64 (ctxPtr + 64#64) (BitVec.ofNat 64 L.fieldCap) ⋆ cell64 (ctxPtr + 72#64) L.argsPtr ⋆
     cell64 (ctxPtr + 80#64) (BitVec.ofNat 64 cs.args.length) ⋆
     cell64 (ctxPtr + 88#64) (BitVec.ofNat 64 L.argCap) ⋆
     cell64 (ctxPtr + 96#64) cs.precLim ⋆ cell64 (ctxPtr + 104#64) cs.vietaLim ⋆
     cell64 (ctxPtr + 112#64) cs.trigForm ⋆
     CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr L.scrPtr L.scrCap st ar ⋆
     CaExtArrayAt st L.extsPtr cs.exts ⋆ region (L.extsPtr + BitVec.ofNat 64 (224 * cs.exts.length))
       (224 * (L.extCap - cs.exts.length)) ⋆ CaFieldArrayAt st L.fieldsPtr cs.fields ⋆
     region (L.fieldsPtr + BitVec.ofNat 64 (96 * (cs.fields.length + fSkip)))
       (96 * (L.fieldCap - (cs.fields.length + fSkip))) ⋆
     CaArgArrayAt st L.argsPtr cs.args cs.argSnap ⋆
     region (L.argsPtr + BitVec.ofNat 64 (144 * (cs.args.length + aSkip)))
       (144 * (L.argCap - (cs.args.length + aSkip)))) m
def CaCtxSubPtrs (L : CaCtxLayout) (ctxPtr : BitVec 64) (st : PoolState) (ar : ArenaState) :
    Mem 64 → Prop :=
  cell64 ctxPtr L.polyPtr ⋆ cell64 (ctxPtr + 8#64) L.arbPtr ⋆
  cell64 L.polyPtr L.poolPtr ⋆ cell64 (L.polyPtr + 8#64) L.arenaPtr ⋆
  CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st ⋆ FlintArenaAt L.arenaPtr ar
def CaPolyFullAt (st : PoolState) (p : BitVec 64) (cs : List CaElemRef) : Mem 64 → Prop :=
  fun m => ∃ (cPtr : BitVec 64) (alloc : Nat),
    cs.length ≤ alloc ∧ alloc < 2 ^ 24 ∧
    (cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 cs.length) ⋆
     cell64 (p + 16#64) (BitVec.ofNat 64 alloc) ⋆ CaFullArrayAt st cPtr cs ⋆
     CaFullSlotsAt (cPtr + BitVec.ofNat 64 (144 * cs.length)) (alloc - cs.length)) m
def CaPolyAnyAt (st : PoolState) (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ csF : List CaElemRef, CaPolyFullAt st p csF m
def CaPolySlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ (cPtr : BitVec 64) (len alloc : Nat), len ≤ alloc ∧ alloc < 2 ^ 24 ∧
    (cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 len) ⋆
     cell64 (p + 16#64) (BitVec.ofNat 64 alloc) ⋆ CaFullSlotsAt cPtr alloc) m
def CaMatFullAt (st : PoolState) (p : BitVec 64) (r c : Nat) (entries : List CaElemRef) :
    Mem 64 → Prop :=
  fun m => ∃ ePtr : BitVec 64,
    entries.length = r * c ∧ r < 2 ^ 16 ∧ c < 2 ^ 16 ∧
    (cell64 p ePtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 r) ⋆
     cell64 (p + 16#64) (BitVec.ofNat 64 c) ⋆ CaFullArrayAt st ePtr entries) m
def CaMatFullSlot (p : BitVec 64) (r c : Nat) : Mem 64 → Prop :=
  fun m => ∃ ePtr : BitVec 64,
    r < 2 ^ 16 ∧ c < 2 ^ 16 ∧ (cell64 p ePtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 r) ⋆
     cell64 (p + 16#64) (BitVec.ofNat 64 c) ⋆ CaFullSlotsAt ePtr (r * c)) m
def CaUnaryPre (L : CaCtxLayout) (st : PoolState) (cs : CaCtxState)
    (resPtr xPtr : BitVec 64) (x : CaElemRef) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  (if resPtr = xPtr then CaFullAt st resPtr x else CaFullSlot resPtr) ⋆
  (fun mR => (resPtr ≠ xPtr → CaReadable L st cs mR xPtr x) ∧ R mR)
def CaBinPre (L : CaCtxLayout) (st : PoolState) (cs : CaCtxState)
    (resPtr xPtr yPtr : BitVec 64) (x y : CaElemRef) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  (if resPtr = xPtr then
     if resPtr = yPtr then fun m => x = y ∧ CaFullAt st resPtr x m
     else CaFullAt st resPtr x
   else if resPtr = yPtr then CaFullAt st resPtr y
   else CaFullSlot resPtr) ⋆ (fun mR => (resPtr ≠ xPtr → CaReadable L st cs mR xPtr x) ∧
    (resPtr ≠ yPtr → CaReadable L st cs mR yPtr y) ∧ R mR)
def CaReadPre (L : CaCtxLayout) (st : PoolState) (cs : CaCtxState)
    (xPtr : BitVec 64) (x : CaElemRef) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  fun mR => CaReadable L st cs mR xPtr x ∧ R mR
def CaReadPairPre (L : CaCtxLayout) (st : PoolState) (cs : CaCtxState)
    (xPtr yPtr : BitVec 64) (x y : CaElemRef) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  fun mR => CaReadable L st cs mR xPtr x ∧ CaReadable L st cs mR yPtr y ∧ R mR

/-! ## 3. Decoupled Upstream Dependency Contracts (`CaDeps`, All 93 Externs) -/

namespace CaDeps

def brBinOomSpec (P : Rat → Rat → Prop) (f : Rat → Rat → Rat) :
    Spec [i64, i64, i64, i64] [i64] :=
  fun (pool, out, a, b, ()) m Q _ =>
    ∃ (st : PoolState) (qa qb : Rat) (R : Mem 64 → Prop),
      st.Wf ∧ P qa qb ∧ ((if out = a then
          if out = b then fun m0 => qa = qb ∧ BigRat.AtRat st out qa m0
          else BigRat.AtRat st out qa
        else if out = b then BigRat.AtRat st out qb else BigRat.Slot out) ⋆ BiPool.At pool st ⋆
       (fun mR => (out ≠ a → BigRatReads st mR a qa) ∧
         (out ≠ b → BigRatReads st mR b qb) ∧ R mR)) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → CaPoolStep st st' →
        (rc = 1#64 → (BiPool.At pool st' ⋆ BigRat.AtRat st' out (f qa qb) ⋆ R) m' →
          Q (1#64, ()) m') ∧
        (rc = 0#64 → (BiPool.At pool st' ⋆ BigRat.Slot out ⋆ R) m' → Q (0#64, ()) m')
def brFromI64OomSpec : Spec [i64, i64, i64] [i64] := fun (pool, out, x, ()) m Q _ =>
  ∃ (st : PoolState) (R : Mem 64 → Prop),
    st.Wf ∧ (BiPool.At pool st ⋆ BigRat.Slot out ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaPoolStep st st' →
      (rc = 1#64 → (BiPool.At pool st' ⋆ BigRat.AtRat st' out (x.toInt : Rat) ⋆ R) m' →
        Q (1#64, ()) m') ∧
      (rc = 0#64 → (BiPool.At pool st' ⋆ BigRat.Slot out ⋆ R) m' → Q (0#64, ()) m')
def brCmpReadsSpec : Spec [i64, i64, i64] [i64] := fun (pool, a, b, ()) m Q _ =>
  ∃ (st : PoolState) (qa qb : Rat) (R : Mem 64 → Prop),
    st.Wf ∧
    (BiPool.At pool st ⋆ (fun mR => BigRatReads st mR a qa ∧ BigRatReads st mR b qb ∧ R mR)) m ∧
    ∀ rc : BitVec 64, (rc = 0#64 ↔ qa = qb) → (BitVec.slt rc 0#64 = true ↔ qa < qb) → Q (rc, ()) m
def brAddOomSpec := brBinOomSpec (fun _ _ => True) (· + ·)
def brSubOomSpec := brBinOomSpec (fun _ _ => True) (· - ·)
def brMulOomSpec := brBinOomSpec (fun _ _ => True) (· * ·)
def brDivOomSpec := brBinOomSpec (fun _ qb => qb ≠ 0) (· / ·)
def fmpzPolyEqualReadsSpec : Spec [i64, i64, i64] [i64] := fun (pool, a, b, ()) m Q _ =>
  ∃ (st : PoolState) (A B : FmpzPoly) (R : Mem 64 → Prop),
    st.Wf ∧ (BiPool.At pool st ⋆
      (fun mR => FmpzPolyReads st mR a A ∧ FmpzPolyReads st mR b B ∧ R mR)) m ∧
    Q (if A = B then 1#64 else 0#64, ()) m
def fmpzPolySetFromReadsSpec : Spec [i64, i64, i64] [i64] := fun (arena, res, a, ()) m Q _ =>
  ∃ (st : PoolState) (ar : ArenaState) (A : FmpzPoly) (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧ (FlintArenaAt arena ar ⋆ FmpzPolyEmptySlot res ⋆
      (fun mR => FmpzPolyReads st mR a A ∧ R mR)) m ∧
    ∀ (rc : BitVec 64) (ar' : ArenaState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → ar'.Wf → ar.Extends ar' →
      (rc = 1#64 → (FlintArenaAt arena ar' ⋆ FmpzPolyAt st res A ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (FlintArenaAt arena ar' ⋆ FmpzPolySlot res ⋆ R) m' → Q (0#64, ()) m')
def fmpzPolyDerivCtxSpec : Spec [i64, i64, i64] [i64] := fun (ctx, res, p, ()) m Q _ =>
  ∃ (pool arena : BitVec 64) (st : PoolState) (ar : ArenaState) (P : FmpzPoly)
    (dRes : BitVec 64 → Prop) (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧ (CaPolyCtxPtrs ctx pool arena st ar ⋆ WithDom (FmpzPolyEmptySlot res) dRes ⋆
      (fun mR => FmpzPolyReads st mR p P ∧ R mR)) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
      (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaPolyStep st st' ar ar' → ar.Conserves ar' dRes dRes' →
      (rc = 1#64 → (CaPolyCtxPtrs ctx pool arena st' ar' ⋆
        WithDom (FmpzPolyAt st' res (zPolyDeriv P)) dRes' ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaPolyCtxPtrs ctx pool arena st' ar' ⋆
        WithDom (FmpzPolySlot res) dRes' ⋆ R) m' → Q (0#64, ()) m')
def fmpzPolyCycCtxSpec : Spec [i64, i64, i64] [i64] := fun (ctx, res, n, ()) m Q _ =>
  ∃ (pool arena : BitVec 64) (st : PoolState) (ar : ArenaState) (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧ 1 ≤ n.toNat ∧
    (CaPolyCtxPtrs ctx pool arena st ar ⋆ FmpzPolyEmptySlot res ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (P : FmpzPoly) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaPolyStep st st' ar ar' →
      (rc = 1#64 → 2 ≤ P.length → zPolyIsNormal P → (∀ p : Nat, Nat.gcd p n.toNat = 1 →
          evalZPolyC P (caComplexExp (0, CReal.ofRat (2 * (p : Rat) / (n.toNat : Rat)) * cPi)) =
            (0, 0)) →
        (∀ w : CComplex, evalZPolyC P w = (0, 0) → ∃ k : Nat, k < n.toNat ∧ Nat.gcd k n.toNat = 1 ∧
          w = caComplexExp (0, CReal.ofRat (2 * (k : Rat) / (n.toNat : Rat)) * cPi)) →
        (CaPolyCtxPtrs ctx pool arena st' ar' ⋆ FmpzPolyAt st' res P ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaPolyCtxPtrs ctx pool arena st' ar' ⋆ FmpzPolySlot res ⋆ R) m' →
        Q (0#64, ()) m')
def fmpqPolyCanonSpec : Spec [i64, i64] [i64] := fun (pool, p, ()) m Q _ =>
  ∃ (st : PoolState) (cs : FmpzPoly) (den : Nat) (R : Mem 64 → Prop),
    st.Wf ∧ 0 < den ∧ (BiPool.At pool st ⋆ FmpqPolyRawAt st p cs (den : Int) ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaPoolStep st st' →
      (rc = 1#64 → (BiPool.At pool st' ⋆ FmpqPolyAt st' p (qPolyOfZPoly cs den) ⋆ R) m' →
        Q (1#64, ()) m') ∧
      (rc = 0#64 → (BiPool.At pool st' ⋆ FmpqPolySlot p ⋆ R) m' → Q (0#64, ()) m')
def fmpqPolyZeroSpec : Spec [i64] [] := fun (p, ()) m Q _ =>
  ∃ (st : PoolState) (R : Mem 64 → Prop),
    st.Wf ∧ (FmpqPolySlot p ⋆ R) m ∧ ∀ m', (FmpqPolyAt st p [] ⋆ R) m' → Q () m'
def fmpqPolyOneSpec : Spec [i64, i64] [i64] := fun (arena, p, ()) m Q _ =>
  ∃ (st : PoolState) (ar : ArenaState) (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧ (FlintArenaAt arena ar ⋆ FmpqPolySlot p ⋆ R) m ∧
    ∀ (rc : BitVec 64) (ar' : ArenaState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → ar'.Wf → ar.Extends ar' →
      (rc = 1#64 → (FlintArenaAt arena ar' ⋆ FmpqPolyAt st p [1] ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (FlintArenaAt arena ar' ⋆ FmpqPolySlot p ⋆ R) m' → Q (0#64, ()) m')
def fmpqPolyEqualReadsSpec : Spec [i64, i64, i64] [i64] := fun (pool, a, b, ()) m Q _ =>
  ∃ (st : PoolState) (A B : FmpqPoly) (R : Mem 64 → Prop),
    st.Wf ∧ (BiPool.At pool st ⋆
      (fun mR => FmpqPolyReads st mR a A ∧ FmpqPolyReads st mR b B ∧ R mR)) m ∧
    Q (if A = B then 1#64 else 0#64, ()) m
def fmpqPolySetReadsSpec : Spec [i64, i64, i64] [i64] := fun (arena, res, a, ()) m Q _ =>
  ∃ (st : PoolState) (ar : ArenaState) (A : FmpqPoly) (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧ (FlintArenaAt arena ar ⋆ FmpqPolySlot res ⋆
      (fun mR => FmpqPolyReads st mR a A ∧ R mR)) m ∧
    ∀ (rc : BitVec 64) (ar' : ArenaState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → ar'.Wf → ar.Extends ar' →
      (rc = 1#64 → (FlintArenaAt arena ar' ⋆ FmpqPolyAt st res A ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (FlintArenaAt arena ar' ⋆ FmpqPolySlot res ⋆ R) m' → Q (0#64, ()) m')
def fmpqPolyUnarySpec (f : FmpqPoly → FmpqPoly) : Spec [i64, i64, i64] [i64] :=
  fun (ctx, res, a, ()) m Q _ =>
    ∃ (pool arena : BitVec 64) (st : PoolState) (ar : ArenaState) (A : FmpqPoly)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ (CaPolyCtxPtrs ctx pool arena st ar ⋆
       (if res = a then FmpqPolyAt st res A else FmpqPolySlot res) ⋆
       (fun mR => (res ≠ a → FmpqPolyReads st mR a A) ∧ R mR)) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → CaPolyStep st st' ar ar' →
        (rc = 1#64 → (CaPolyCtxPtrs ctx pool arena st' ar' ⋆ FmpqPolyAt st' res (f A) ⋆ R) m' →
          Q (1#64, ()) m') ∧
        (rc = 0#64 → (CaPolyCtxPtrs ctx pool arena st' ar' ⋆ FmpqPolySlot res ⋆ R) m' →
          Q (0#64, ()) m')
def fmpqPolyMakeMonicRawSpec : Spec [i64, i64, i64] [i64] := fun (ctx, res, a, ()) m Q _ =>
  ∃ (pool arena : BitVec 64) (st : PoolState) (ar : ArenaState) (cs : FmpzPoly) (den : Int)
    (R : Mem 64 → Prop),
    res = a ∧ st.Wf ∧ ar.Wf ∧ zPolyIsNormal cs ∧ 2 ≤ cs.length ∧ den ≠ 0 ∧
    (CaPolyCtxPtrs ctx pool arena st ar ⋆ FmpqPolyRawAt st res cs den ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (M : FmpqPoly) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaPolyStep st st' ar ar' →
      (rc = 1#64 → qPolyIsMonic M → M.length = cs.length →
        (∀ z : CComplex, evalZPolyC cs z = (0, 0) → evalQPolyC M z = (0, 0)) →
        (CaPolyCtxPtrs ctx pool arena st' ar' ⋆ FmpqPolyAt st' res M ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaPolyCtxPtrs ctx pool arena st' ar' ⋆ FmpqPolySlot res ⋆ R) m' →
        Q (0#64, ()) m')
def fmpqPolyBinSpec (f : FmpqPoly → FmpqPoly → FmpqPoly) : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctx, res, a, b, ()) m Q _ =>
    ∃ (pool arena : BitVec 64) (st : PoolState) (ar : ArenaState) (A B : FmpqPoly)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ (CaPolyCtxPtrs ctx pool arena st ar ⋆
       (if res = a then FmpqPolyAt st res A else FmpqPolySlot res) ⋆
       (fun mR => (res ≠ a → FmpqPolyReads st mR a A) ∧ FmpqPolyReads st mR b B ∧ R mR)) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → CaPolyStep st st' ar ar' →
        (rc = 1#64 → (CaPolyCtxPtrs ctx pool arena st' ar' ⋆ FmpqPolyAt st' res (f A B) ⋆ R) m' →
          Q (1#64, ()) m') ∧
        (rc = 0#64 → (CaPolyCtxPtrs ctx pool arena st' ar' ⋆ FmpqPolySlot res ⋆ R) m' →
          Q (0#64, ()) m')
def fmpqPolyRemSpec : Spec [i64, i64, i64, i64] [i64] := fun (ctx, r, a, b, ()) m Q _ =>
  ∃ (pool arena : BitVec 64) (st : PoolState) (ar : ArenaState) (A B : FmpqPoly)
    (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧ B ≠ [] ∧ (CaPolyCtxPtrs ctx pool arena st ar ⋆
     (if r = a then FmpqPolyAt st r A else FmpqPolySlot r) ⋆
     (fun mR => (r ≠ a → FmpqPolyReads st mR a A) ∧ FmpqPolyReads st mR b B ∧ R mR)) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (rem : FmpqPoly) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaPolyStep st st' ar ar' →
      (rc = 1#64 → (∃ q : FmpqPoly, qPolyDivremSpec q rem A B) →
        (CaPolyCtxPtrs ctx pool arena st' ar' ⋆ FmpqPolyAt st' r rem ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaPolyCtxPtrs ctx pool arena st' ar' ⋆ FmpqPolySlot r ⋆ R) m' → Q (0#64, ()) m')
def fmpqPolyInvmodSpec : Spec [i64, i64, i64, i64] [i64] := fun (ctx, res, a, b, ()) m Q _ =>
  ∃ (pool arena : BitVec 64) (st : PoolState) (ar : ArenaState) (A B : FmpqPoly)
    (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧ B ≠ [] ∧ (CaPolyCtxPtrs ctx pool arena st ar ⋆ FmpqPolySlot res ⋆
     (fun mR => FmpqPolyReads st mR a A ∧ FmpqPolyReads st mR b B ∧ R mR)) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (invP : FmpqPoly) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaPolyStep st st' ar ar' →
      (rc = 1#64 → (∀ z : CComplex, evalQPolyC B z = (0, 0) →
          CComplex.cMul (evalQPolyC A z) (evalQPolyC invP z) = (1, 0)) →
        (CaPolyCtxPtrs ctx pool arena st' ar' ⋆ FmpqPolyAt st' res invP ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaPolyCtxPtrs ctx pool arena st' ar' ⋆ FmpqPolySlot res ⋆ R) m' →
        Q (0#64, ()) m')
def fmpqPolyNegSpec := fmpqPolyUnarySpec qPolyNeg
def fmpqPolyAddSpec := fmpqPolyBinSpec qPolyAdd
def fmpqPolySubSpec := fmpqPolyBinSpec qPolySub
def fmpqPolyMulSpec := fmpqPolyBinSpec qPolyMul
def fmpqMatDetCtxSpec : Spec [i64, i64, i64] [i64] := fun (ctx, det, mat, ()) m Q _ =>
  ∃ (pool arena : BitVec 64) (st : PoolState) (ar : ArenaState) (M : FmpqMat) (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧ M.Wf ∧ M.rows = M.cols ∧
    (CaPolyCtxPtrs ctx pool arena st ar ⋆ BigRat.Slot det ⋆ FmpqMatAt st mat M ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (d : Rat) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaPolyStep st st' ar ar' → (rc = 1#64 → d = qMatDet M →
        (CaPolyCtxPtrs ctx pool arena st' ar' ⋆ BigRat.AtRat st' det d ⋆
          FmpqMatAt st' mat M ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaPolyCtxPtrs ctx pool arena st' ar' ⋆ BigRat.Slot det ⋆
          FmpqMatAt st' mat M ⋆ R) m' → Q (0#64, ()) m')
def fmpqMatCharpolyCtxSpec : Spec [i64, i64, i64] [i64] := fun (ctx, cp, mat, ()) m Q _ =>
  ∃ (pool arena : BitVec 64) (st : PoolState) (ar : ArenaState) (M : FmpqMat) (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧ M.Wf ∧ M.rows = M.cols ∧
    (CaPolyCtxPtrs ctx pool arena st ar ⋆ FmpqPolyEmptySlot cp ⋆ FmpqMatAt st mat M ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (P : FmpqPoly) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaPolyStep st st' ar ar' →
      (rc = 1#64 → P = charpoly M → qPolyIsMonic P → P.length = M.rows + 1 →
        (CaPolyCtxPtrs ctx pool arena st' ar' ⋆ FmpqPolyAt st' cp P ⋆
          FmpqMatAt st' mat M ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaPolyCtxPtrs ctx pool arena st' ar' ⋆ FmpqPolySlot cp ⋆
          FmpqMatAt st' mat M ⋆ R) m' → Q (0#64, ()) m')
def fmpzMpolyFitLengthSpec : Spec [i64, i64, i64] [i64] := fun (arena, p, len, ()) m Q _ =>
  ∃ (ar : ArenaState) (nv : Nat) (dP : BitVec 64 → Prop) (R : Mem 64 → Prop),
    ar.Wf ∧ nv < 2 ^ 24 ∧ (FlintArenaAt arena ar ⋆ WithDom (fun m0 => ∃ c e : BitVec 64,
       (cell64 p c ⋆ cell64 (p + 8#64) e ⋆ cell64 (p + 16#64) 0#64 ⋆
        cell64 (p + 24#64) 0#64 ⋆ cell64 (p + 32#64) (BitVec.ofNat 64 nv)) m0) dP ⋆ R) m ∧
    ∀ (rc : BitVec 64) (ar' : ArenaState) (dP' : BitVec 64 → Prop) (cPtr ePtr : BitVec 64)
      (alloc : Nat) (cs : List (BitVec 64)) (es : List (BitVec 32)) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dP dP' →
      (rc = 1#64 → len.toNat ≤ alloc → alloc < 2 ^ 28 → cs.length = alloc → es.length = alloc * nv →
        (FlintArenaAt arena ar' ⋆ WithDom (cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆
          cell64 (p + 16#64) 0#64 ⋆ cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆
          cell64 (p + 32#64) (BitVec.ofNat 64 nv) ⋆ array64 cPtr cs ⋆
          array (t := i32) ePtr es) dP' ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (FlintArenaAt arena ar' ⋆ WithDom (FmpzMpolySlot p) dP' ⋆ R) m' →
        Q (0#64, ()) m')
def fmpzMpolyOneSpec : Spec [i64, i64] [i64] := fun (arena, p, ()) m Q _ =>
  ∃ (st : PoolState) (ar : ArenaState) (nv : Nat) (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧ nv < 2 ^ 24 ∧ (FlintArenaAt arena ar ⋆ (fun m0 => ∃ c e : BitVec 64,
       (cell64 p c ⋆ cell64 (p + 8#64) e ⋆ cell64 (p + 16#64) 0#64 ⋆
        cell64 (p + 24#64) 0#64 ⋆ cell64 (p + 32#64) (BitVec.ofNat 64 nv)) m0) ⋆ R) m ∧
    ∀ (rc : BitVec 64) (ar' : ArenaState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → ar'.Wf → ar.Extends ar' → (rc = 1#64 → (FlintArenaAt arena ar' ⋆
        FmpzMpolyAt st p ⟨nv, [⟨1, List.replicate nv 0⟩]⟩ ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (FlintArenaAt arena ar' ⋆ FmpzMpolySlot p ⋆ R) m' → Q (0#64, ()) m')
def fmpzMpolySetReadsSpec : Spec [i64, i64, i64] [i64] := fun (arena, res, a, ()) m Q _ =>
  ∃ (st : PoolState) (ar : ArenaState) (A : FmpzMpoly) (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧ (FlintArenaAt arena ar ⋆ FmpzMpolySlot res ⋆
      (fun mR => FmpzMpolyReads st mR a A ∧ R mR)) m ∧
    ∀ (rc : BitVec 64) (ar' : ArenaState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → ar'.Wf → ar.Extends ar' →
      (rc = 1#64 → (FlintArenaAt arena ar' ⋆ FmpzMpolyAt st res A ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (FlintArenaAt arena ar' ⋆ FmpzMpolySlot res ⋆ R) m' → Q (0#64, ()) m')
def fmpzMpolyIsOneReadsSpec : Spec [i64, i64] [i64] := fun (pool, p, ()) m Q _ =>
  ∃ (st : PoolState) (P : FmpzMpoly) (R : Mem 64 → Prop),
    st.Wf ∧ (BiPool.At pool st ⋆ (fun mR => FmpzMpolyReads st mR p P ∧ R mR)) m ∧
    Q (if P.terms = [⟨1, List.replicate P.nvars 0⟩] then 1#64 else 0#64, ()) m
def fmpzMpolyEqualReadsSpec : Spec [i64, i64, i64] [i64] := fun (pool, a, b, ()) m Q _ =>
  ∃ (st : PoolState) (A B : FmpzMpoly) (R : Mem 64 → Prop),
    st.Wf ∧ (BiPool.At pool st ⋆
      (fun mR => FmpzMpolyReads st mR a A ∧ FmpzMpolyReads st mR b B ∧ R mR)) m ∧
    Q (if A = B then 1#64 else 0#64, ()) m
def FmpzMpolyRawAt (st : PoolState) (p : BitVec 64) (P : FmpzMpoly) : Mem 64 → Prop :=
  fun m => ∃ (cPtr ePtr : BitVec 64) (hs cTail : List (BitVec 64)) (eTail : List (BitVec 32)),
    (∀ t ∈ P.terms, t.exp.length = P.nvars) ∧ mpolyExpsU32 P.terms ∧ hs.length = P.terms.length ∧
    let alloc := hs.length + cTail.length
    alloc < 2 ^ 56 ∧ eTail.length = cTail.length * P.nvars ∧
    BigIntListDenotes st hs (P.terms.map fun t => t.coeff) ∧
    (cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
     cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆ cell64 (p + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
     array64 cPtr (hs ++ cTail) ⋆ array (t := i32) ePtr (mpolyEncodeExps P.terms ++ eTail)) m
def fmpzMpolySortCombineSpec : Spec [i64, i64] [i64] := fun (ctx, p, ()) m Q _ =>
  ∃ (pool arena : BitVec 64) (st : PoolState) (ar : ArenaState) (P : FmpzMpoly)
    (dP : BitVec 64 → Prop) (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧ (CaPolyCtxPtrs ctx pool arena st ar ⋆
      WithDom (FmpzMpolyRawAt st p P) dP ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dP' : BitVec 64 → Prop)
      (Pc : FmpzMpoly) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaPolyStep st st' ar ar' → ar.Conserves ar' dP dP' →
      (rc = 1#64 → Pc.nvars = P.nvars → (∀ v : Nat → CComplex, evalMpolyC Pc v = evalMpolyC P v) →
        (CaPolyCtxPtrs ctx pool arena st' ar' ⋆ WithDom (FmpzMpolyAt st' p Pc) dP' ⋆ R) m' →
          Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaPolyCtxPtrs ctx pool arena st' ar' ⋆ WithDom (FmpzMpolySlot p) dP' ⋆ R) m' →
        Q (0#64, ()) m')
def fmpzMpolyNegSpec : Spec [i64, i64, i64] [i64] := fun (ctx, res, a, ()) m Q _ =>
  ∃ (pool arena : BitVec 64) (st : PoolState) (ar : ArenaState) (A : FmpzMpoly)
    (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧ (CaPolyCtxPtrs ctx pool arena st ar ⋆
     (if res = a then FmpzMpolyAt st res A else FmpzMpolySlot res) ⋆
     (fun mR => (res ≠ a → FmpzMpolyReads st mR a A) ∧ R mR)) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (resP : FmpzMpoly) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaPolyStep st st' ar ar' →
      (rc = 1#64 → resP.nvars = A.nvars → (∀ v, evalMpolyC resP v = caCNeg (evalMpolyC A v)) →
        (CaPolyCtxPtrs ctx pool arena st' ar' ⋆ FmpzMpolyAt st' res resP ⋆ R) m' →
          Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaPolyCtxPtrs ctx pool arena st' ar' ⋆ FmpzMpolySlot res ⋆ R) m' →
        Q (0#64, ()) m')
def fmpzMpolyBinSpec (op : CComplex → CComplex → CComplex) : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctx, res, a, b, ()) m Q _ =>
    ∃ (pool arena : BitVec 64) (st : PoolState) (ar : ArenaState) (A B : FmpzMpoly)
      (dRes : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ A.nvars = B.nvars ∧ (CaPolyCtxPtrs ctx pool arena st ar ⋆
       WithDom (if res = a then FmpzMpolyAt st res A else FmpzMpolySlot res) dRes ⋆
       (fun mR => (res ≠ a → FmpzMpolyReads st mR a A) ∧ FmpzMpolyReads st mR b B ∧ R mR)) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
        (resP : FmpzMpoly) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → CaPolyStep st st' ar ar' → ar.Conserves ar' dRes dRes' →
        (rc = 1#64 → resP.nvars = A.nvars →
          (∀ v, evalMpolyC resP v = op (evalMpolyC A v) (evalMpolyC B v)) →
          (CaPolyCtxPtrs ctx pool arena st' ar' ⋆ WithDom (FmpzMpolyAt st' res resP) dRes' ⋆ R) m' →
            Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (CaPolyCtxPtrs ctx pool arena st' ar' ⋆ WithDom (FmpzMpolySlot res) dRes' ⋆ R) m' →
          Q (0#64, ()) m')
def fmpzMpolyAddSpec := fmpzMpolyBinSpec CComplex.cAdd
def fmpzMpolySubSpec := fmpzMpolyBinSpec CComplex.cSub
def fmpzMpolyMulSpec := fmpzMpolyBinSpec CComplex.cMul
def fmpzMpolyMulTermSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctx, res, a, cH, expPtr, ()) m Q _ =>
    ∃ (pool arena : BitVec 64) (st : PoolState) (ar : ArenaState) (A : FmpzMpoly)
      (zc : Int) (es : List (BitVec 32)) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ BigInt.Denotes st cH zc ∧ es.length = A.nvars ∧
      (CaPolyCtxPtrs ctx pool arena st ar ⋆ FmpzMpolySlot res ⋆ array (t := i32) expPtr es ⋆
       (fun mR => FmpzMpolyReads st mR a A ∧ R mR)) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (resP : FmpzMpoly) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → CaPolyStep st st' ar ar' → (rc = 1#64 → resP.nvars = A.nvars →
          (∀ v, evalMpolyC resP v = CComplex.cMul (evalMpolyC A v)
            (CComplex.cMul (CReal.ofRat (zc : Rat), 0)
              (evalMonomialCAux v 0 (es.map BitVec.toNat)))) →
          (CaPolyCtxPtrs ctx pool arena st' ar' ⋆ FmpzMpolyAt st' res resP ⋆
           array (t := i32) expPtr es ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 → (CaPolyCtxPtrs ctx pool arena st' ar' ⋆ FmpzMpolySlot res ⋆
           array (t := i32) expPtr es ⋆ R) m' → Q (0#64, ()) m')
def fmpzMpolyDivremIdealSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (ctx, qPtr, rPtr, fPtr, gensPtr, ngens, ()) m Q _ =>
    ∃ (pool arena : BitVec 64) (st : PoolState) (ar : ArenaState) (F : FmpzMpoly)
      (gs : List FmpzMpoly) (R : Mem 64 → Prop),
      qPtr = 0#64 ∧ rPtr = fPtr ∧ st.Wf ∧ ar.Wf ∧ gs.length = ngens.toNat ∧
      (∀ g ∈ gs, g.nvars = F.nvars) ∧ (CaPolyCtxPtrs ctx pool arena st ar ⋆
       FmpzMpolyAt st rPtr F ⋆ FmpzMpolyArrayAt st gensPtr gs ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (rem : FmpzMpoly) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → CaPolyStep st st' ar ar' → (rc = 1#64 → rem.nvars = F.nvars →
          (∀ v : Nat → CComplex, (∀ g ∈ gs, evalMpolyC g v = (0, 0)) →
            evalMpolyC rem v = evalMpolyC F v) →
          (CaPolyCtxPtrs ctx pool arena st' ar' ⋆ FmpzMpolyAt st' rPtr rem ⋆
           FmpzMpolyArrayAt st' gensPtr gs ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 → (CaPolyCtxPtrs ctx pool arena st' ar' ⋆ FmpzMpolySlot rPtr ⋆
           FmpzMpolyArrayAt st' gensPtr gs ⋆ R) m' → Q (0#64, ()) m')
def fmpzMpolyQSetReadsSpec : Spec [i64, i64, i64] [i64] := fun (arena, res, a, ()) m Q _ =>
  ∃ (st : PoolState) (ar : ArenaState) (A : FmpzMpolyQ) (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧ (FlintArenaAt arena ar ⋆ FmpzMpolyQSlot res ⋆
      (fun mR => FmpzMpolyQReads st mR a A ∧ R mR)) m ∧
    ∀ (rc : BitVec 64) (ar' : ArenaState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → ar'.Wf → ar.Extends ar' →
      (rc = 1#64 → (FlintArenaAt arena ar' ⋆ FmpzMpolyQAt st res A ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (FlintArenaAt arena ar' ⋆ FmpzMpolyQSlot res ⋆ R) m' → Q (0#64, ()) m')
def fmpzMpolyQCanonSpec : Spec [i64, i64] [i64] := fun (ctx, x, ()) m Q _ =>
  ∃ (pool arena : BitVec 64) (st : PoolState) (ar : ArenaState) (X : FmpzMpolyQ)
    (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧ (CaPolyCtxPtrs ctx pool arena st ar ⋆ FmpzMpolyQRawAt st x X ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (Xc : FmpzMpolyQ) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaPolyStep st st' ar ar' →
      (rc = 1#64 → Xc.num.nvars = X.num.nvars → Xc.den.nvars = X.den.nvars →
        (∀ v, evalMpolyC X.den v ≠ (0, 0) → evalMpolyC Xc.den v ≠ (0, 0) ∧
          caComplexDiv (evalMpolyC Xc.num v) (evalMpolyC Xc.den v) =
            caComplexDiv (evalMpolyC X.num v) (evalMpolyC X.den v)) →
        (∀ v, evalMpolyC X.num v ≠ (0, 0) → evalMpolyC X.den v = (0, 0) →
          evalMpolyC Xc.num v ≠ (0, 0) ∧ evalMpolyC Xc.den v = (0, 0)) →
        (CaPolyCtxPtrs ctx pool arena st' ar' ⋆ FmpzMpolyQAt st' x Xc ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaPolyCtxPtrs ctx pool arena st' ar' ⋆ FmpzMpolyQSlot x ⋆ R) m' →
        Q (0#64, ()) m')
def fmpzMpolyQBinSpec (op : CComplex → CComplex → CComplex) (P : CComplex → Prop) :
    Spec [i64, i64, i64, i64] [i64] :=
  fun (ctx, res, a, b, ()) m Q _ =>
    ∃ (pool arena : BitVec 64) (st : PoolState) (ar : ArenaState) (A B : FmpzMpolyQ)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ A.num.nvars = B.num.nvars ∧ (CaPolyCtxPtrs ctx pool arena st ar ⋆
       FmpzMpolyQSlot res ⋆
       (fun mR => FmpzMpolyQReads st mR a A ∧ FmpzMpolyQReads st mR b B ∧ R mR)) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (resQ : FmpzMpolyQ) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → CaPolyStep st st' ar ar' →
        (rc = 1#64 → resQ.num.nvars = A.num.nvars →
          (∀ v, evalMpolyC A.den v ≠ (0, 0) → evalMpolyC B.den v ≠ (0, 0) →
            P (evalMpolyC B.num v) → evalMpolyC resQ.den v ≠ (0, 0) ∧
            caComplexDiv (evalMpolyC resQ.num v) (evalMpolyC resQ.den v) =
              op (caComplexDiv (evalMpolyC A.num v) (evalMpolyC A.den v))
                 (caComplexDiv (evalMpolyC B.num v) (evalMpolyC B.den v))) →
          (CaPolyCtxPtrs ctx pool arena st' ar' ⋆ FmpzMpolyQAt st' res resQ ⋆ R) m' →
            Q (1#64, ()) m') ∧
        (rc = 0#64 → (CaPolyCtxPtrs ctx pool arena st' ar' ⋆ FmpzMpolyQSlot res ⋆ R) m' →
          Q (0#64, ()) m')
def fmpzMpolyQInvSpec : Spec [i64, i64, i64] [i64] := fun (ctx, res, a, ()) m Q _ =>
  ∃ (pool arena : BitVec 64) (st : PoolState) (ar : ArenaState) (A : FmpzMpolyQ)
    (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧ (CaPolyCtxPtrs ctx pool arena st ar ⋆ FmpzMpolyQSlot res ⋆
     (fun mR => FmpzMpolyQReads st mR a A ∧ R mR)) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (resQ : FmpzMpolyQ) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaPolyStep st st' ar ar' →
      (rc = 1#64 → resQ.num.nvars = A.num.nvars →
        (∀ v, evalMpolyC A.den v ≠ (0, 0) → evalMpolyC A.num v ≠ (0, 0) →
          evalMpolyC resQ.den v ≠ (0, 0) ∧
          caComplexDiv (evalMpolyC resQ.num v) (evalMpolyC resQ.den v) =
            caComplexInv (caComplexDiv (evalMpolyC A.num v) (evalMpolyC A.den v))) →
        (∀ v, evalMpolyC A.den v ≠ (0, 0) → evalMpolyC A.num v = (0, 0) →
          evalMpolyC resQ.num v ≠ (0, 0) ∧ evalMpolyC resQ.den v = (0, 0)) →
        (CaPolyCtxPtrs ctx pool arena st' ar' ⋆ FmpzMpolyQAt st' res resQ ⋆ R) m' →
          Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaPolyCtxPtrs ctx pool arena st' ar' ⋆ FmpzMpolyQSlot res ⋆ R) m' →
        Q (0#64, ()) m')
def fmpzMpolyQAddSpec := fmpzMpolyQBinSpec CComplex.cAdd (fun _ => True)
def fmpzMpolyQSubSpec := fmpzMpolyQBinSpec CComplex.cSub (fun _ => True)
def fmpzMpolyQMulSpec : Spec [i64, i64, i64, i64] [i64] := fun (ctx, res, a, b, ()) m Q _ =>
  ∃ (pool arena : BitVec 64) (st : PoolState) (ar : ArenaState) (A B : FmpzMpolyQ)
    (R : Mem 64 → Prop),
    st.Wf ∧ ar.Wf ∧ A.num.nvars = B.num.nvars ∧ (CaPolyCtxPtrs ctx pool arena st ar ⋆
     FmpzMpolyQSlot res ⋆
     (fun mR => FmpzMpolyQReads st mR a A ∧ FmpzMpolyQReads st mR b B ∧ R mR)) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (resQ : FmpzMpolyQ) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaPolyStep st st' ar ar' →
      (rc = 1#64 → resQ.num.nvars = A.num.nvars →
        (∀ v, evalMpolyC A.den v ≠ (0, 0) → evalMpolyC B.den v ≠ (0, 0) →
          evalMpolyC resQ.den v ≠ (0, 0) ∧
          caComplexDiv (evalMpolyC resQ.num v) (evalMpolyC resQ.den v) =
            CComplex.cMul (caComplexDiv (evalMpolyC A.num v) (evalMpolyC A.den v))
              (caComplexDiv (evalMpolyC B.num v) (evalMpolyC B.den v))) →
        (∀ v, evalMpolyC A.num v ≠ (0, 0) → evalMpolyC A.den v ≠ (0, 0) →
          evalMpolyC B.num v ≠ (0, 0) → evalMpolyC B.den v = (0, 0) →
          evalMpolyC resQ.num v ≠ (0, 0) ∧ evalMpolyC resQ.den v = (0, 0)) →
        (CaPolyCtxPtrs ctx pool arena st' ar' ⋆ FmpzMpolyQAt st' res resQ ⋆ R) m' →
          Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaPolyCtxPtrs ctx pool arena st' ar' ⋆ FmpzMpolyQSlot res ⋆ R) m' →
        Q (0#64, ()) m')
def fmpzMpolyQDivSpec := fmpzMpolyQBinSpec caComplexDiv (fun z => z ≠ (0, 0))
def arbSetFmpzSpec : Spec [i64, i64] [i64] := fun (res, zH, ()) m Q _ =>
  ∃ (st : PoolState) (z : Int) (R : Mem 64 → Prop),
    st.Wf ∧ BigInt.Denotes st zH z ∧ (ArbSlot res ⋆ R) m ∧
    ∀ m', (ArbAt st res (.ball (RatBall.point (z : Rat))) ⋆ R) m' → Q (1#64, ()) m'
def arbSetSiSpec : Spec [i64, i64, i64] [i64] := fun (pool, res, v, ()) m Q _ =>
  ∃ (st : PoolState) (R : Mem 64 → Prop),
    st.Wf ∧ (BiPool.At pool st ⋆ ArbSlot res ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaPoolStep st st' → (rc = 1#64 → (BiPool.At pool st' ⋆
        ArbAt st' res (.ball (RatBall.point (v.toInt : Rat))) ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (BiPool.At pool st' ⋆ ArbSlot res ⋆ R) m' → Q (0#64, ()) m')
def arbIsZeroSpec : Spec [i64] [i64] := fun (x, ()) m Q _ =>
  ∃ (st : PoolState) (vx : ArbVal) (R : Mem 64 → Prop),
    st.Wf ∧ (ArbAt st x vx ⋆ R) m ∧ Q (if caArbIsExactZero vx then 1#64 else 0#64, ()) m
def arbAbsSpec : Spec [i64, i64, i64] [i64] := fun (pool, res, x, ()) m Q _ =>
  ∃ (st : PoolState) (vx : ArbVal) (R : Mem 64 → Prop),
    st.Wf ∧ (BiPool.At pool st ⋆ ArbSlot res ⋆ ArbAt st x vx ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (vr : ArbVal) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaPoolStep st st' →
      (rc = 1#64 → (∀ r : CReal, vx.contains r → vr.contains r ∧ vr.contains (-r)) →
        (BiPool.At pool st' ⋆ ArbAt st' res vr ⋆ ArbAt st' x vx ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (BiPool.At pool st' ⋆ ArbSlot res ⋆ ArbAt st' x vx ⋆ R) m' → Q (0#64, ()) m')
def arbLtSpec : Spec [i64, i64, i64] [i64] := fun (ctx, x, y, ()) m Q _ =>
  ∃ (pool scr : BitVec 64) (cap : Nat) (st : PoolState) (vx vy : ArbVal) (R : Mem 64 → Prop),
    st.Wf ∧ (CaArbCtxPtrs ctx pool scr cap st ⋆ ArbAt st x vx ⋆ ArbAt st y vy ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaPoolStep st st' →
      (rc = 1#64 → ∀ rx ry : CReal, vx.contains rx → vy.contains ry → rx < ry) →
      (CaArbCtxPtrs ctx pool scr cap st' ⋆ ArbAt st' x vx ⋆ ArbAt st' y vy ⋆ R) m' → Q (rc, ()) m'
def arbConstCtxSpec (c : CReal) : Spec [i64, i64, i64] [i64] := fun (ctx, res, p, ()) m Q _ =>
  ∃ (pool scr : BitVec 64) (cap : Nat) (st : PoolState) (R : Mem 64 → Prop),
    st.Wf ∧ (CaArbCtxPtrs ctx pool scr cap st ⋆ ArbSlot res ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (vr : ArbVal) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaPoolStep st st' → (rc = 1#64 → vr.contains c →
        (128 ≤ p.toNat → ∃ br : RatBall, vr = .ball br ∧ br.rad ≤ 1 / 2 ^ 120) →
        (CaArbCtxPtrs ctx pool scr cap st' ⋆ ArbAt st' res vr ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaArbCtxPtrs ctx pool scr cap st' ⋆ ArbSlot res ⋆ R) m' → Q (0#64, ()) m')
def arbUnaryCtxSpec (P : CReal → Prop) (f : CReal → CReal) : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctx, res, x, p, ()) m Q _ =>
    ∃ (pool scr : BitVec 64) (cap : Nat) (st : PoolState) (vx : ArbVal) (R : Mem 64 → Prop),
      st.Wf ∧ (CaArbCtxPtrs ctx pool scr cap st ⋆
        (if res = x then ArbAt st res vx else ArbSlot res ⋆ ArbAt st x vx) ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vr : ArbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → CaPoolStep st st' →
        (rc = 1#64 → (∀ r, vx.contains r → P r → vr.contains (f r)) →
          (∀ b : RatBall, 128 ≤ p.toNat → vx = .ball b → b.rad = 0 → 1 ≤ b.mid →
            P (CReal.ofRat b.mid) → ∃ br : RatBall, vr = .ball br ∧ br.rad ≤ 1 / 4) →
          (CaArbCtxPtrs ctx pool scr cap st' ⋆ ArbAt st' res vr ⋆
            (if res = x then emp else ArbAt st' x vx) ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 → (CaArbCtxPtrs ctx pool scr cap st' ⋆ ArbSlot res ⋆
            (if res = x then emp else ArbAt st' x vx) ⋆ R) m' → Q (0#64, ()) m')
def arbBinCtxSpec (P : CReal → CReal → Prop) (f : CReal → CReal → CReal) :
    Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctx, res, x, y, _p, ()) m Q _ =>
    ∃ (pool scr : BitVec 64) (cap : Nat) (st : PoolState) (vx vy : ArbVal) (R : Mem 64 → Prop),
      st.Wf ∧ (CaArbCtxPtrs ctx pool scr cap st ⋆ (if res = x then ArbAt st res vx ⋆ ArbAt st y vy
         else ArbSlot res ⋆ ArbAt st x vx ⋆ ArbAt st y vy) ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vr : ArbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → CaPoolStep st st' →
        (rc = 1#64 → (∀ rx ry, vx.contains rx → vy.contains ry → P rx ry → vr.contains (f rx ry)) →
          (CaArbCtxPtrs ctx pool scr cap st' ⋆ ArbAt st' res vr ⋆
            (if res = x then emp else ArbAt st' x vx) ⋆ ArbAt st' y vy ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 → (CaArbCtxPtrs ctx pool scr cap st' ⋆ ArbSlot res ⋆
            (if res = x then emp else ArbAt st' x vx) ⋆ ArbAt st' y vy ⋆ R) m' → Q (0#64, ()) m')
def arbScalarCtxSpec (P : Int → Prop) (f : CReal → Int → CReal) (RB : Rat → Int → Rat → Prop) :
    Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctx, res, x, c, p, ()) m Q _ =>
    ∃ (pool scr : BitVec 64) (cap : Nat) (st : PoolState) (vx : ArbVal) (R : Mem 64 → Prop),
      st.Wf ∧ P c.toInt ∧ (CaArbCtxPtrs ctx pool scr cap st ⋆
        (if res = x then ArbAt st res vx else ArbSlot res ⋆ ArbAt st x vx) ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vr : ArbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → CaPoolStep st st' →
        (rc = 1#64 → (∀ r, vx.contains r → vr.contains (f r c.toInt)) →
          (∀ b : RatBall, 128 ≤ p.toNat → vx = .ball b →
            ∃ br : RatBall, vr = .ball br ∧ RB b.rad c.toInt br.rad) →
          (CaArbCtxPtrs ctx pool scr cap st' ⋆ ArbAt st' res vr ⋆
            (if res = x then emp else ArbAt st' x vx) ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 → (CaArbCtxPtrs ctx pool scr cap st' ⋆ ArbSlot res ⋆
            (if res = x then emp else ArbAt st' x vx) ⋆ R) m' → Q (0#64, ()) m')
def arbSinCosCtxSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctx, sOut, cOut, x, p, ()) m Q _ =>
    ∃ (pool scr : BitVec 64) (cap : Nat) (st : PoolState) (vx : ArbVal) (R : Mem 64 → Prop),
      st.Wf ∧ (CaArbCtxPtrs ctx pool scr cap st ⋆ ArbSlot sOut ⋆ ArbSlot cOut ⋆
        ArbAt st x vx ⋆ R) m ∧ ∀ (rc : BitVec 64) (st' : PoolState) (vs vc : ArbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → CaPoolStep st st' →
        (rc = 1#64 → (∀ r, vx.contains r → vs.contains (cSin r) ∧ vc.contains (cCos r)) →
          (∀ b : RatBall, 128 ≤ p.toNat → vx = .ball b → b.rad ≤ 1 / 2 ^ 100 →
            ∃ bs bc : RatBall, vs = .ball bs ∧ vc = .ball bc ∧
              bs.rad ≤ 1 / 2 ^ 90 ∧ bc.rad ≤ 1 / 2 ^ 90) →
          (CaArbCtxPtrs ctx pool scr cap st' ⋆ ArbAt st' sOut vs ⋆ ArbAt st' cOut vc ⋆
            ArbAt st' x vx ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 → (CaArbCtxPtrs ctx pool scr cap st' ⋆ ArbSlot sOut ⋆ ArbSlot cOut ⋆
            ArbAt st' x vx ⋆ R) m' → Q (0#64, ()) m')
def arbGetUniqueFmpzCtxSpec : Spec [i64, i64, i64] [i64] := fun (ctx, zOut, x, ()) m Q _ =>
  ∃ (pool scr : BitVec 64) (cap : Nat) (st : PoolState) (vx : ArbVal) (wOld : BitVec 64)
    (R : Mem 64 → Prop),
    st.Wf ∧ (CaArbCtxPtrs ctx pool scr cap st ⋆ cell64 zOut wOld ⋆ ArbAt st x vx ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (zh : BitVec 64) (z : Int) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaPoolStep st st' → (rc = 1#64 → BigInt.Denotes st' zh z →
        (∀ k : Int, vx.contains (CReal.ofRat (k : Rat)) → k = z) →
        (CaArbCtxPtrs ctx pool scr cap st' ⋆ cell64 zOut zh ⋆ ArbAt st' x vx ⋆ R) m' →
          Q (1#64, ()) m') ∧ (rc = 0#64 → (CaArbCtxPtrs ctx pool scr cap st' ⋆ cell64 zOut zh ⋆
        ArbAt st' x vx ⋆ R) m' → Q (0#64, ()) m')
def arbConstPiSpec := arbConstCtxSpec cPi
def arbConstLog2Spec := arbConstCtxSpec cLog2
def arbSqrtSpec := arbUnaryCtxSpec (fun r => 0 ≤ r) cSqrt
def arbSubSpec := arbBinCtxSpec (fun _ _ => True) (· - ·)
def arbDivSpec := arbBinCtxSpec (fun _ ry => ry ≠ 0) (· / ·)
def arbMulSiSpec := arbScalarCtxSpec (fun _ => True) (fun r c => r * CReal.ofRat (c : Rat))
  (fun r0 c r1 => r1 ≤ (c.natAbs : Rat) * r0 + (max 1 c.natAbs : Rat) / 2 ^ 116)
def arbDivSiSpec := arbScalarCtxSpec (fun c => c ≠ 0) (fun r c => r / CReal.ofRat (c : Rat))
  (fun r0 c r1 => r1 ≤ r0 / (c.natAbs : Rat) + 1 / 2 ^ 116)
def acbConstSpec (v : AcbVal) : Spec [i64] [] := fun (z, ()) m Q _ =>
  ∃ (st : PoolState) (R : Mem 64 → Prop),
    st.Wf ∧ (AcbSlot z ⋆ R) m ∧ ∀ m', (AcbAt st z v ⋆ R) m' → Q () m'
def acbZeroSpec := acbConstSpec (.ball (RatBall.point 0), .ball (RatBall.point 0))
def acbOneSpec := acbConstSpec (.ball (RatBall.point 1), .ball (RatBall.point 0))
def acbOneiSpec := acbConstSpec (.ball (RatBall.point 0), .ball (RatBall.point 1))
def acbIndetSpec := acbConstSpec (.indet, .indet)
def acbSetReadsSpec : Spec [i64, i64] [] := fun (res, z, ()) m Q _ =>
  ∃ (st : PoolState) (vz : AcbVal) (R : Mem 64 → Prop),
    st.Wf ∧ ((if res = z then AcbAt st res vz else AcbSlot res) ⋆
      (fun mR => (res ≠ z → AcbReads st mR z vz) ∧ R mR)) m ∧
    ∀ m', (AcbAt st res vz ⋆ R) m' → Q () m'
def acbSetFmpqCtxSpec : Spec [i64, i64, i64, i64] [i64] := fun (ctx, res, qPtr, _p, ()) m Q _ =>
  ∃ (pool scr : BitVec 64) (cap : Nat) (st : PoolState) (q : Rat) (R : Mem 64 → Prop),
    st.Wf ∧ (CaArbCtxPtrs ctx pool scr cap st ⋆ AcbSlot res ⋆
      (fun mR => BigRatReads st mR qPtr q ∧ R mR)) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (vr : AcbVal) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaPoolStep st st' → (rc = 1#64 → vr.contains (CReal.ofRat q, 0) →
        (CaArbCtxPtrs ctx pool scr cap st' ⋆ AcbAt st' res vr ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaArbCtxPtrs ctx pool scr cap st' ⋆ AcbSlot res ⋆ R) m' → Q (0#64, ()) m')
def acbContainsZeroSpec : Spec [i64, i64] [i64] := fun (pool, z, ()) m Q _ =>
  ∃ (st : PoolState) (vz : AcbVal) (R : Mem 64 → Prop),
    st.Wf ∧ (BiPool.At pool st ⋆ AcbAt st z vz ⋆ R) m ∧ ∀ rc : BitVec 64, (rc = 0#64 ∨ rc = 1#64) →
      (rc = 0#64 → ¬ vz.contains (0, 0)) → Q (rc, ()) m
def acbIsRealSpec : Spec [i64] [i64] := fun (z, ()) m Q _ =>
  ∃ (st : PoolState) (vz : AcbVal) (R : Mem 64 → Prop),
    st.Wf ∧ (AcbAt st z vz ⋆ R) m ∧ Q (if caAcbIsReal vz then 1#64 else 0#64, ()) m
def acbOverlapsReadsSpec : Spec [i64, i64, i64] [i64] := fun (ctx, x, y, ()) m Q _ =>
  ∃ (pool scr : BitVec 64) (cap : Nat) (st : PoolState) (vx vy : AcbVal) (R : Mem 64 → Prop),
    st.Wf ∧ (CaArbCtxPtrs ctx pool scr cap st ⋆
      (fun mR => AcbReads st mR x vx ∧ AcbReads st mR y vy ∧ R mR)) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaPoolStep st st' →
      (rc = 0#64 → ¬ caAcbOverlaps vx vy) → (rc = 1#64 → caAcbOverlaps vx vy) →
      (CaArbCtxPtrs ctx pool scr cap st' ⋆ R) m' → Q (rc, ()) m'
def acbNegExactSpec : Spec [i64, i64, i64] [i64] := fun (pool, res, z, ()) m Q _ =>
  ∃ (st : PoolState) (vz : AcbVal) (R : Mem 64 → Prop),
    st.Wf ∧ (BiPool.At pool st ⋆ AcbSlot res ⋆ AcbAt st z vz ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaPoolStep st st' →
      (rc = 1#64 → (BiPool.At pool st' ⋆ AcbAt st' res (caAcbNeg vz) ⋆ AcbAt st' z vz ⋆ R) m' →
        Q (1#64, ()) m') ∧
      (rc = 0#64 → (BiPool.At pool st' ⋆ AcbSlot res ⋆ AcbAt st' z vz ⋆ R) m' → Q (0#64, ()) m')
def acbUnaryCtxSpec (P : CComplex → Prop) (f : CComplex → CComplex) :
    Spec [i64, i64, i64, i64] [i64] :=
  fun (ctx, res, z, _p, ()) m Q _ =>
    ∃ (pool scr : BitVec 64) (cap : Nat) (st : PoolState) (vz : AcbVal) (R : Mem 64 → Prop),
      st.Wf ∧ (CaArbCtxPtrs ctx pool scr cap st ⋆ AcbSlot res ⋆
        (fun mR => AcbReads st mR z vz ∧ R mR)) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vr : AcbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → CaPoolStep st st' →
        (rc = 1#64 → (∀ w, vz.contains w → P w → vr.contains (f w)) →
          (CaArbCtxPtrs ctx pool scr cap st' ⋆ AcbAt st' res vr ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 → (CaArbCtxPtrs ctx pool scr cap st' ⋆ AcbSlot res ⋆ R) m' → Q (0#64, ()) m')
def acbBinCtxSpec (P : CComplex → CComplex → Prop) (f : CComplex → CComplex → CComplex) :
    Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctx, res, x, y, _p, ()) m Q _ =>
    ∃ (pool scr : BitVec 64) (cap : Nat) (st : PoolState) (vx vy : AcbVal) (R : Mem 64 → Prop),
      st.Wf ∧ (CaArbCtxPtrs ctx pool scr cap st ⋆
        (if res = x then AcbAt st res vx else AcbSlot res) ⋆
        (fun mR => (res ≠ x → AcbReads st mR x vx) ∧ AcbReads st mR y vy ∧ R mR)) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vr : AcbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → CaPoolStep st st' →
        (rc = 1#64 → (∀ ux uy, vx.contains ux → vy.contains uy → P ux uy → vr.contains (f ux uy)) →
          (caAcbIsReal vx = true → caAcbIsReal vy = true → caAcbIsReal vr = true) →
          (CaArbCtxPtrs ctx pool scr cap st' ⋆ AcbAt st' res vr ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 → (CaArbCtxPtrs ctx pool scr cap st' ⋆ AcbSlot res ⋆ R) m' → Q (0#64, ()) m')
def acbMulArbCtxSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctx, res, x, c, _p, ()) m Q _ =>
    ∃ (pool scr : BitVec 64) (cap : Nat) (st : PoolState) (vx : AcbVal) (vc : ArbVal)
      (R : Mem 64 → Prop),
      st.Wf ∧ (CaArbCtxPtrs ctx pool scr cap st ⋆ AcbSlot res ⋆ ArbAt st c vc ⋆
        (fun mR => AcbReads st mR x vx ∧ R mR)) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vr : AcbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → CaPoolStep st st' →
        (rc = 1#64 → (∀ u r, vx.contains u → vc.contains r → vr.contains (CComplex.cMul (r, 0) u)) →
          (CaArbCtxPtrs ctx pool scr cap st' ⋆ AcbAt st' res vr ⋆ ArbAt st' c vc ⋆ R) m' →
            Q (1#64, ()) m') ∧
        (rc = 0#64 → (CaArbCtxPtrs ctx pool scr cap st' ⋆ AcbSlot res ⋆ ArbAt st' c vc ⋆ R) m' →
          Q (0#64, ()) m')
def acbPowUiCtxSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctx, res, z, e, _p, ()) m Q _ =>
    ∃ (pool scr : BitVec 64) (cap : Nat) (st : PoolState) (vz : AcbVal) (R : Mem 64 → Prop),
      st.Wf ∧ (CaArbCtxPtrs ctx pool scr cap st ⋆ AcbSlot res ⋆
        (fun mR => AcbReads st mR z vz ∧ R mR)) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (vr : AcbVal) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → CaPoolStep st st' →
        (rc = 1#64 → (∀ w, vz.contains w → vr.contains (caComplexPow w e.toNat)) →
          (CaArbCtxPtrs ctx pool scr cap st' ⋆ AcbAt st' res vr ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 → (CaArbCtxPtrs ctx pool scr cap st' ⋆ AcbSlot res ⋆ R) m' → Q (0#64, ()) m')
def acbAddSpec := acbBinCtxSpec (fun _ _ => True) CComplex.cAdd
def acbSubSpec := acbBinCtxSpec (fun _ _ => True) CComplex.cSub
def acbMulSpec := acbBinCtxSpec (fun _ _ => True) CComplex.cMul
def acbDivSpec := acbBinCtxSpec (fun _ uy => uy ≠ (0, 0)) cComplexDiv
def acbSqrtSpec := acbUnaryCtxSpec (fun _ => True) caComplexSqrt
def acbExpSpec := acbUnaryCtxSpec (fun _ => True) caComplexExp
def acbLogSpec := acbUnaryCtxSpec (fun _ => True) caComplexLog
def QqbarQSepAt (st : PoolState) (p : BitVec 64) (P : FmpzPoly) (z : CComplex) : Mem 64 → Prop :=
  fun m => ∃ enc : AcbVal,
    2 ≤ P.length ∧ evalZPolyC P z = (0, 0) ∧ CaQqbarQSep P z enc ∧
    (FmpzPolyAt st p P ⋆ AcbAt st (p + 24#64) enc) m
def QqbarQSepArrayAt (st : PoolState) (p : BitVec 64) :
    List (FmpzPoly × CComplex) → Mem 64 → Prop
  | [] => emp
  | (P, z) :: rest => QqbarQSepAt st p P z ⋆ QqbarQSepArrayAt st (p + 104#64) rest
def qqbarInitHdrSpec : Spec [i64] [] := fun (x, ()) m Q _ =>
  ∃ R : Mem 64 → Prop, (QqbarHdrSlot x ⋆ R) m ∧ ∀ m', (QqbarEmptySlot x ⋆ R) m' → Q () m'
def qqbarRootOfUnityCtxSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (qctx, res, p, q, ()) m Q _ =>
    ∃ (poly arb pool arena scr : BitVec 64) (cap : Nat) (st : PoolState) (ar : ArenaState)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ 1 ≤ q.toNat ∧
      (CaQqbarCtxPtrs qctx poly arb pool arena scr cap st ar ⋆ QqbarEmptySlot res ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (P : FmpzPoly) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → CaPolyStep st st' ar ar' →
        let z := caComplexExp (0, CReal.ofRat (2 * (p.toInt : Rat) / (q.toNat : Rat)) * cPi)
        (rc = 1#64 → (CaQqbarCtxPtrs qctx poly arb pool arena scr cap st' ar' ⋆
          QqbarQSepAt st' res P z ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 → (CaQqbarCtxPtrs qctx poly arb pool arena scr cap st' ar' ⋆
          QqbarSlot res ⋆ R) m' → Q (0#64, ()) m')
def qqbarRootsRealCertCtxSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (qctx, rootsOut, ivalsOut, pPtr, ()) m Q _ =>
    ∃ (poly arb pool arena scr : BitVec 64) (cap : Nat) (st : PoolState) (ar : ArenaState)
      (P : FmpqPoly) (n : Nat) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ P.length = n + 1 ∧ 1 ≤ n ∧
      (CaQqbarCtxPtrs qctx poly arb pool arena scr cap st ar ⋆ QqbarEmptySlotsAt rootsOut n ⋆
       QqbarIsoIntervalSlotsAt ivalsOut n ⋆ FmpqPolyAt st pPtr P ⋆ R) m ∧
      ∀ (cnt : BitVec 64) (st' : PoolState) (ar' : ArenaState)
        (rs : List (FmpzPoly × CComplex)) (ivs : List (Rat × Rat)) (m' : Mem 64),
        CaPolyStep st st' ar ar' → ((cnt = 0xFFFFFFFFFFFFFFFF#64 ∧
          (CaQqbarCtxPtrs qctx poly arb pool arena scr cap st' ar' ⋆ QqbarSlotsAt rootsOut n ⋆
           QqbarIsoIntervalSlotsAt ivalsOut n ⋆ FmpqPolyAt st' pPtr P ⋆ R) m') ∨
         (cnt.toNat ≤ n ∧ rs.length = cnt.toNat ∧ ivs.length = cnt.toNat ∧
          (∀ rz ∈ rs, evalQPolyC P rz.2 = (0, 0) ∧ rz.2.2 = 0) ∧
          (∀ (i j : Nat) (hi : i < rs.length) (hj : j < rs.length), i < j →
            (rs[i]'hi).2.1 ≠ (rs[j]'hj).2.1) ∧
          (CaQqbarCtxPtrs qctx poly arb pool arena scr cap st' ar' ⋆
           QqbarQSepArrayAt st' rootsOut rs ⋆
           QqbarSlotsAt (rootsOut + BitVec.ofNat 64 (104 * cnt.toNat)) (n - cnt.toNat) ⋆
           QqbarIsoIntervalArrayAt st' ivalsOut ivs ⋆
           QqbarIsoIntervalSlotsAt (ivalsOut + BitVec.ofNat 64 (32 * cnt.toNat)) (n - cnt.toNat) ⋆
           FmpqPolyAt st' pPtr P ⋆ R) m')) → Q (cnt, ()) m'
def qqbarRootsFmpqPolyCtxSpec : Spec [i64, i64, i64] [i64] :=
  fun (qctx, rootsOut, pPtr, ()) m Q _ =>
    ∃ (poly arb pool arena scr : BitVec 64) (cap : Nat) (st : PoolState) (ar : ArenaState)
      (P : FmpqPoly) (n : Nat) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ P.length = n + 1 ∧ 1 ≤ n ∧
      (CaQqbarCtxPtrs qctx poly arb pool arena scr cap st ar ⋆ QqbarSlotsAt rootsOut n ⋆
       FmpqPolyAt st pPtr P ⋆ R) m ∧ ∀ (cnt : BitVec 64) (st' : PoolState) (ar' : ArenaState)
        (rs : List (FmpzPoly × CComplex)) (m' : Mem 64),
        CaPolyStep st st' ar ar' → ((cnt = 0xFFFFFFFFFFFFFFFF#64 ∧
          (CaQqbarCtxPtrs qctx poly arb pool arena scr cap st' ar' ⋆ QqbarSlotsAt rootsOut n ⋆
           FmpqPolyAt st' pPtr P ⋆ R) m') ∨
         (cnt.toNat ≤ n ∧ rs.length = cnt.toNat ∧ (∀ rz ∈ rs, evalQPolyC P rz.2 = (0, 0)) ∧
          (∀ (i j : Nat) (hi : i < rs.length) (hj : j < rs.length), i < j →
            (rs[i]'hi).2 ≠ (rs[j]'hj).2) ∧
          (CaQqbarCtxPtrs qctx poly arb pool arena scr cap st' ar' ⋆
           QqbarQSepArrayAt st' rootsOut rs ⋆
           QqbarSlotsAt (rootsOut + BitVec.ofNat 64 (104 * cnt.toNat)) (n - cnt.toNat) ⋆
           FmpqPolyAt st' pPtr P ⋆ R) m')) → Q (cnt, ()) m'

/-- Complete `93`-row upstream dependency table for `CaField ++ Ca ++ CaPoly ++ CaMat`. -/
abbrev dSE {ps rs : List Ty} (nm : String) (S : Spec ps rs) : SpecEntry := ⟨nm, ps, rs, S, false⟩
def caDepsSpecs : List SpecEntry :=
  [ dSE "bi_is_neg" biIsNegSpec, dSE "bi_from_i64" biFromI64OomSpec, dSE "bi_cmp" biCmpSpec
  , dSE "bi_neg" biNegOomSpec, dSE "bi_add" biAddOomSpec, dSE "bi_sub" biSubOomSpec
  , dSE "bi_mul" biMulOomSpec, dSE "bi_divmod" biDivModOomSpec, dSE "bi_gcd" biGcdOomSpec
  , dSE "br_normalize" brNormalizeOomSpec, dSE "br_from_i64" brFromI64OomSpec
  , dSE "br_add" brAddOomSpec, dSE "br_sub" brSubOomSpec, dSE "br_mul" brMulOomSpec
  , dSE "br_div" brDivOomSpec, dSE "br_cmp" brCmpReadsSpec
  , dSE "fmpz_poly_set" fmpzPolySetFromReadsSpec, dSE "fmpz_poly_equal" fmpzPolyEqualReadsSpec
  , dSE "fmpz_poly_derivative" fmpzPolyDerivCtxSpec, dSE "fmpz_poly_cyclotomic" fmpzPolyCycCtxSpec
  , dSE "fmpq_poly_canonicalise" fmpqPolyCanonSpec, dSE "fmpq_poly_zero" fmpqPolyZeroSpec
  , dSE "fmpq_poly_one" fmpqPolyOneSpec, dSE "fmpq_poly_equal" fmpqPolyEqualReadsSpec
  , dSE "fmpq_poly_set" fmpqPolySetReadsSpec, dSE "fmpq_poly_make_monic" fmpqPolyMakeMonicRawSpec
  , dSE "fmpq_poly_neg" fmpqPolyNegSpec, dSE "fmpq_poly_add" fmpqPolyAddSpec
  , dSE "fmpq_poly_sub" fmpqPolySubSpec, dSE "fmpq_poly_mul" fmpqPolyMulSpec
  , dSE "fmpq_poly_rem" fmpqPolyRemSpec, dSE "fmpq_poly_invmod" fmpqPolyInvmodSpec
  , dSE "fmpq_mat_det" fmpqMatDetCtxSpec, dSE "fmpq_mat_charpoly" fmpqMatCharpolyCtxSpec
  , dSE "fmpz_mpoly_fit_length" fmpzMpolyFitLengthSpec, dSE "fmpz_mpoly_one" fmpzMpolyOneSpec
  , dSE "fmpz_mpoly_set" fmpzMpolySetReadsSpec, dSE "fmpz_mpoly_is_one" fmpzMpolyIsOneReadsSpec
  , dSE "fmpz_mpoly_equal" fmpzMpolyEqualReadsSpec
  , dSE "fmpz_mpoly_sort_combine" fmpzMpolySortCombineSpec
  , dSE "fmpz_mpoly_neg" fmpzMpolyNegSpec, dSE "fmpz_mpoly_add" fmpzMpolyAddSpec
  , dSE "fmpz_mpoly_sub" fmpzMpolySubSpec, dSE "fmpz_mpoly_mul" fmpzMpolyMulSpec
  , dSE "fmpz_mpoly_mul_term" fmpzMpolyMulTermSpec
  , dSE "fmpz_mpoly_divrem_ideal_monic" fmpzMpolyDivremIdealSpec
  , dSE "fmpz_mpoly_q_set" fmpzMpolyQSetReadsSpec
  , dSE "fmpz_mpoly_q_canonicalise" fmpzMpolyQCanonSpec
  , dSE "fmpz_mpoly_q_add" fmpzMpolyQAddSpec, dSE "fmpz_mpoly_q_sub" fmpzMpolyQSubSpec
  , dSE "fmpz_mpoly_q_mul" fmpzMpolyQMulSpec, dSE "fmpz_mpoly_q_inv" fmpzMpolyQInvSpec
  , dSE "fmpz_mpoly_q_div" fmpzMpolyQDivSpec, dSE "mag_zero" magZeroSpec
  , dSE "arb_zero" arbZeroSpec, dSE "arb_one" arbOneSpec, dSE "arb_set_si" arbSetSiSpec
  , dSE "arb_set_fmpz" arbSetFmpzSpec, dSE "arb_abs" arbAbsSpec, dSE "arb_is_zero" arbIsZeroSpec
  , dSE "arb_lt" arbLtSpec, dSE "arb_mul_si" arbMulSiSpec, dSE "arb_div_si" arbDivSiSpec
  , dSE "arb_sqrt" arbSqrtSpec, dSE "arb_const_pi" arbConstPiSpec
  , dSE "arb_const_log2" arbConstLog2Spec, dSE "arb_sin_cos" arbSinCosCtxSpec
  , dSE "arb_sub" arbSubSpec, dSE "arb_div" arbDivSpec
  , dSE "arb_get_unique_fmpz" arbGetUniqueFmpzCtxSpec, dSE "acb_zero" acbZeroSpec
  , dSE "acb_one" acbOneSpec, dSE "acb_onei" acbOneiSpec, dSE "acb_indeterminate" acbIndetSpec
  , dSE "acb_set" acbSetReadsSpec, dSE "acb_set_fmpq" acbSetFmpqCtxSpec
  , dSE "acb_contains_zero" acbContainsZeroSpec, dSE "acb_overlaps" acbOverlapsReadsSpec
  , dSE "acb_is_real" acbIsRealSpec, dSE "acb_neg" acbNegExactSpec, dSE "acb_add" acbAddSpec
  , dSE "acb_sub" acbSubSpec, dSE "acb_mul" acbMulSpec, dSE "acb_mul_arb" acbMulArbCtxSpec
  , dSE "acb_div" acbDivSpec, dSE "acb_pow_ui" acbPowUiCtxSpec, dSE "acb_sqrt" acbSqrtSpec
  , dSE "acb_exp" acbExpSpec, dSE "acb_log" acbLogSpec, dSE "qqbar_init" qqbarInitHdrSpec
  , dSE "qqbar_root_of_unity" qqbarRootOfUnityCtxSpec
  , dSE "qqbar_roots_fmpq_poly_real_cert" qqbarRootsRealCertCtxSpec
  , dSE "qqbar_roots_fmpq_poly" qqbarRootsFmpqPolyCtxSpec ]

end CaDeps


end

end LeanQbe.T.Examples.Flint.Spec
