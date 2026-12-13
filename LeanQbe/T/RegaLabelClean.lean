module

public import LeanQbe.T.Target
public import LeanQbe.T.RegaDefs

/-!
# Target-Side Label Hygiene Side Conditions (`Rega.NoLab`, `Rega.LabelClean`)

Factored out of `LeanQbe.T.Rega` to keep `Rega.lean` well below the 2,500-line cap while preserving
the `LeanQbe.T.Rega.{NoLab, LabelClean}` namespace and public re-export from `Rega.lean`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T
namespace Rega

/-- No directive of `c` is a label. -/
def NoLab (I : Isa) (c : List I.Directive) : Prop := ∀ l, I.frame.label l ∉ c

/-- Target-side side condition for `LabelsUnique`: `label` is injective and no `Isa` snippet emits
a label directive. -/
structure LabelClean (I : Isa) : Prop where
  label_inj : ∀ a b, I.frame.label a = I.frame.label b → a = b
  (mov : ∀ d s, NoLab I (I.gpr.mov d s)) (movi : ∀ d c, NoLab I (I.gpr.movi d c))
  (setcc : ∀ d c, NoLab I (I.gpr.setcc d c)) (jmp : ∀ l, NoLab I (I.gpr.jmp l))
  (jcc : ∀ c l, NoLab I (I.gpr.jcc c l)) (jnzGpr : ∀ r l, NoLab I (I.gpr.jnzGpr r l).1)
  jnzGprInv : ∀ fn r inv l, I.gpr.jnzGprInv? = some fn → NoLab I (fn r inv l).1 :=
    by intro _ _ _ _ h; cases h
  op : ∀ {sig rs : List Ty} (code : OpCode sig rs) pas dsts vh c cl,
    I.gpr.op code pas dsts vh = some (c, cl) → NoLab I c
  testOp : ∀ w neg pa pb pd c cl, I.gpr.testOp w neg pa pb pd = some (c, cl) → NoLab I c :=
    by intro _ _ _ _ _ _ _ h; cases h
  cmpMem : ∀ co w a pb pd c cl, I.gpr.cmpMem co w a pb pd = some (c, cl) → NoLab I c :=
    by intro _ _ _ _ _ _ _ h; cases h
  cmpMemAddrScr : ∀ fn scr sa co w a pb pd c cl scrOut saOut,
    I.gpr.cmpMemAddrScr? = some fn →
    fn scr sa co w a pb pd = some (c, cl, scrOut, saOut) → NoLab I c :=
    by intros; contradiction
  testMem : ∀ w neg a pb pd c cl, I.gpr.testMem w neg a pb pd = some (c, cl) → NoLab I c :=
    by intro _ _ _ _ _ _ _ h; cases h
  loadSext : ∀ m n r a c cl, I.gpr.loadSext m n r a = some (c, cl) → NoLab I c :=
    by intro _ _ _ _ _ _ h; cases h
  loadSextAddrScr : ∀ fn scr sa m n r a c cl scrOut saOut,
    I.gpr.loadSextAddrScr? = some fn →
    fn scr sa m n r a = some (c, cl, scrOut, saOut) → NoLab I c :=
    by intros; contradiction
  cmpZeroJcc : ∀ co w r l c cl, I.gpr.cmpZeroJcc co w r l = some (c, cl) → NoLab I c :=
    by intro _ _ _ _ _ _ h; cases h
  testJcc : ∀ neg w r mask l c cl, I.gpr.testJcc neg w r mask l = some (c, cl) → NoLab I c :=
    by intro _ _ _ _ _ _ _ h; cases h
  aluMem : ∀ w code memRhs a pb rd c cl,
    I.gpr.aluMem w code memRhs a pb rd = some (c, cl) → NoLab I c :=
    by intro _ _ _ _ _ _ _ _ h; cases h
  jnzMem : ∀ a inv l c cl, I.gpr.jnzMem a inv l = some (c, cl) → NoLab I c :=
    by intro _ _ _ _ _ h; cases h
  rmwMem : ∀ w code a pb c cl, I.gpr.rmwMem w code a pb = some (c, cl) → NoLab I c :=
    by intro _ _ _ _ _ _ h; cases h
  leaArith : ∀ w base? idx sc disp rd c cl,
    I.gpr.leaArith w base? idx sc disp rd = some (c, cl) → NoLab I c :=
    by intro _ _ _ _ _ _ _ _ h; cases h
  loadZextIdx : ∀ t rd base idx sc disp c cl,
    I.gpr.loadZextIdx t rd base idx sc disp = some (c, cl) → NoLab I c :=
    by intro _ _ _ _ _ _ _ _ h; cases h
  loadSextZextIdx : ∀ m n rd base idx sc disp c cl,
    I.gpr.loadSextZextIdx m n rd base idx sc disp = some (c, cl) → NoLab I c :=
    by intro _ _ _ _ _ _ _ _ _ h; cases h
  loadSextZextIdxAddrScr : ∀ fn scr sa m n rd base idx sc disp c cl scrOut saOut,
    I.gpr.loadSextZextIdxAddrScr? = some fn →
    fn scr sa m n rd base idx sc disp = some (c, cl, scrOut, saOut) → NoLab I c :=
    by intros; contradiction
  storeZextIdx : ∀ t pa base idx sc disp c cl,
    I.gpr.storeZextIdx t pa base idx sc disp = some (c, cl) → NoLab I c :=
    by intro _ _ _ _ _ _ _ _ h; cases h
  leaArithZext : ∀ base? idx sh disp rd c cl,
    I.gpr.leaArithZext base? idx sh disp rd = some (c, cl) → NoLab I c :=
    by intro _ _ _ _ _ _ _ h; cases h
  shiftAlu : ∀ w code ra rb sh n rd c cl,
    I.gpr.shiftAlu w code ra rb sh n rd = some (c, cl) → NoLab I c :=
    by intro _ _ _ _ _ _ _ _ _ h; cases h
  shiftCmp : ∀ o w ra rb sh n lhsShift pd c cl,
    I.gpr.shiftCmp o w ra rb sh n lhsShift pd = some (c, cl) → NoLab I c :=
    by intro _ _ _ _ _ _ _ _ _ _ h; cases h
  moviDeadFlags : ∀ fn d c, I.gpr.moviDeadFlags? = some fn → NoLab I (fn d c).1 :=
    by intro _ _ _ h; cases h
  mulHi : ∀ fn isSigned n pa pb rd c cl,
    I.gpr.mulHi? = some fn → fn isSigned n pa pb rd = some (c, cl) → NoLab I c :=
    by intros; contradiction
  storeScr : ∀ fn scr t pa a c cl scrOut,
    I.gpr.storeScr? = some fn → fn scr t pa a = some (c, cl, scrOut) → NoLab I c :=
    by intros; contradiction
  storeZextIdxScr : ∀ fn scr t pa base idx sc disp c cl scrOut,
    I.gpr.storeZextIdxScr? = some fn → fn scr t pa base idx sc disp = some (c, cl, scrOut) →
    NoLab I c :=
    by intros; contradiction
  loadScr : ∀ fn scr t r a c cl scrOut,
    I.gpr.loadScr? = some fn → fn scr t r a = some (c, cl, scrOut) → NoLab I c :=
    by intros; contradiction
  loadZextIdxScr : ∀ fn scr t rd base idx sc disp c cl scrOut,
    I.gpr.loadZextIdxScr? = some fn → fn scr t rd base idx sc disp = some (c, cl, scrOut) →
    NoLab I c :=
    by intros; contradiction
  opScr : ∀ fn scr {sig rs : List Ty} (code : OpCode sig rs) pas dsts vh c cl scrOut,
    I.gpr.opScr? = some fn → fn scr code pas dsts vh = some (c, cl, scrOut) → NoLab I c :=
    by intros; contradiction
  ccmp : ∀ fn prevCond isOr co n pa pb dstCond c cl,
    I.gpr.ccmp? = some fn → fn prevCond isOr co n pa pb = some (dstCond, c, cl) → NoLab I c :=
    by intros; contradiction
  selectNeg : ∀ fn n pc rx negFirst rd c cl,
    I.gpr.selectNeg? = some fn → fn n pc rx negFirst rd = some (c, cl) → NoLab I c :=
    by intros; contradiction
  mulAdd : ∀ fn w isSub rn rm ra rd c cl,
    I.gpr.mulAdd? = some fn → fn w isSub rn rm ra rd = some (c, cl) → NoLab I c :=
    by intros; contradiction
  cmpMemZextIdx : ∀ co w rb ri sc disp pb pd c cl,
    I.gpr.cmpMemZextIdx co w rb ri sc disp pb pd = some (c, cl) → NoLab I c :=
    by intros; contradiction
  cmpMemZextIdxAddrScr : ∀ fn scr sa co w rb ri sc disp pb pd c cl scrOut saOut,
    I.gpr.cmpMemZextIdxAddrScr? = some fn →
    fn scr sa co w rb ri sc disp pb pd = some (c, cl, scrOut, saOut) → NoLab I c :=
    by intros; contradiction
  testMemZextIdx : ∀ fn w neg rb ri sc disp pb pd c cl,
    I.gpr.testMemZextIdx? = some fn →
    fn w neg rb ri sc disp pb pd = some (c, cl) → NoLab I c :=
    by intros; contradiction
  testOpScr : ∀ fn scr w neg pa pb pd c cl scrOut,
    I.gpr.testOpScr? = some fn →
    fn scr w neg pa pb pd = some (c, cl, scrOut) → NoLab I c :=
    by intros; contradiction
  testMemScr : ∀ fn scr w neg a pb pd c cl scrOut,
    I.gpr.testMemScr? = some fn →
    fn scr w neg a pb pd = some (c, cl, scrOut) → NoLab I c :=
    by intros; contradiction
  storeAddrScr : ∀ fn scr sa t pa a c cl scrOut saOut,
    I.gpr.storeAddrScr? = some fn → fn scr sa t pa a = some (c, cl, scrOut, saOut) →
    NoLab I c :=
    by intros; contradiction
  storeZextIdxAddrScr : ∀ fn scr sa t pa base idx sc disp c cl scrOut saOut,
    I.gpr.storeZextIdxAddrScr? = some fn →
    fn scr sa t pa base idx sc disp = some (c, cl, scrOut, saOut) → NoLab I c :=
    by intros; contradiction
  loadAddrScr : ∀ fn scr sa t r a c cl scrOut saOut,
    I.gpr.loadAddrScr? = some fn → fn scr sa t r a = some (c, cl, scrOut, saOut) → NoLab I c :=
    by intros; contradiction
  loadZextIdxAddrScr : ∀ fn scr sa t rd base idx sc disp c cl scrOut saOut,
    I.gpr.loadZextIdxAddrScr? = some fn →
    fn scr sa t rd base idx sc disp = some (c, cl, scrOut, saOut) → NoLab I c :=
    by intros; contradiction
  opAddrScr : ∀ fn scr sa {sig rs : List Ty} (code : OpCode sig rs) pas dsts vh c cl scrOut
      saOut,
    I.gpr.opAddrScr? = some fn → fn scr sa code pas dsts vh = some (c, cl, scrOut, saOut) →
    NoLab I c :=
    by intros; contradiction
  leaArithScr : ∀ fn sa w base? idx sc disp rd c cl saOut,
    I.gpr.leaArithScr? = some fn → fn sa w base? idx sc disp rd = some (c, cl, saOut) →
    NoLab I c :=
    by intros; contradiction
  leaArithZextScr : ∀ fn sa base? idx sh disp rd c cl saOut,
    I.gpr.leaArithZextScr? = some fn → fn sa base? idx sh disp rd = some (c, cl, saOut) →
    NoLab I c :=
    by intros; contradiction
  cmpZeroMemJcc : ∀ fn co w a l c cl,
    I.gpr.cmpZeroMemJcc? = some fn → fn co w a l = some (c, cl) → NoLab I c :=
    by intros; contradiction
  cmpZeroMemZextIdxJcc : ∀ fn co w rb ri sc disp l c cl,
    I.gpr.cmpZeroMemZextIdxJcc? = some fn → fn co w rb ri sc disp l = some (c, cl) → NoLab I c :=
    by intros; contradiction
  opZ : ∀ fn isZ {sig rs : List Ty} (code : OpCode sig rs) pas dsts vh c cl,
    I.gpr.opZ? = some fn → fn isZ code pas dsts vh = some (c, cl) → NoLab I c :=
    by intros; contradiction
  bitfield : ∀ fn op w rn lsb width rd c cl,
    I.gpr.bitfield? = some fn → fn op w rn lsb width rd = some (c, cl) → NoLab I c :=
    by intros; contradiction
  selectExt : ∀ fn isInv n pc ra rb opFirst rd c cl,
    I.gpr.selectExt? = some fn → fn isInv n pc ra rb opFirst rd = some (c, cl) → NoLab I c :=
    by intros; contradiction
  shiftInvAlu : ∀ fn w code ra rb sh n rd c cl,
    I.gpr.shiftInvAlu? = some fn → fn w code ra rb sh n rd = some (c, cl) → NoLab I c :=
    by intros; contradiction
  shiftTest : ∀ fn neg w ra rb sh n lhsShift pd c cl,
    I.gpr.shiftTest? = some fn → fn neg w ra rb sh n lhsShift pd = some (c, cl) → NoLab I c :=
    by intros; contradiction
  shiftCmnZero : ∀ fn o w ra rb sh n lhsShift pd c cl,
    I.gpr.shiftCmnZero? = some fn → fn o w ra rb sh n lhsShift pd = some (c, cl) → NoLab I c :=
    by intros; contradiction
  cmnImmZero : ∀ fn o w ra imm pd c cl,
    I.gpr.cmnImmZero? = some fn → fn o w ra imm pd = some (c, cl) → NoLab I c :=
    by intros; contradiction
  shiftCmnNegEqNe : ∀ fn o w ra rb sh n lhsShiftNeg pd c cl,
    I.gpr.shiftCmnNegEqNe? = some fn → fn o w ra rb sh n lhsShiftNeg pd = some (c, cl) →
    NoLab I c :=
    by intros; contradiction
  (load : ∀ t r a c cl, I.gpr.load t r a = some (c, cl) → NoLab I c)
  (store : ∀ t pa a c cl, I.gpr.store t pa a = some (c, cl) → NoLab I c)
  (clearFlags : NoLab I I.gpr.clearFlags) (vmov : ∀ w d s, NoLab I (I.vec.vmov w d s))
  (vmovi : ∀ w d c code, I.vec.vmovi w d c = some code → NoLab I code)
  (vslotSt : ∀ w i s, NoLab I (I.vec.vslotSt w i s))
  (vslotLd : ∀ w d i, NoLab I (I.vec.vslotLd w d i))
  vop : ∀ {sig rs : List Ty} (code : OpCode sig rs) pas dsts vh c cl,
    I.vec.vop code pas dsts vh = some (c, cl) → NoLab I c
  (vload : ∀ t d a c cl, I.vec.vload t d a = some (c, cl) → NoLab I c)
  (vstore : ∀ t s a c cl, I.vec.vstore t s a = some (c, cl) → NoLab I c)
  vffmaMem : ∀ fn t vd pa a pc c cl,
    I.vec.vffmaMem? = some fn → fn t vd pa a pc = some (c, cl) → NoLab I c :=
    by intro _ _ _ _ _ _ _ _ h; cases h
  vfcvtMem : ∀ fn sTy dTy vd a c cl,
    I.vec.vfcvtMem? = some fn → fn sTy dTy vd a = some (c, cl) → NoLab I c :=
    by intro _ _ _ _ _ _ _ h; cases h
  fcmpJcc : ∀ fn o f pa pb inv l c cl,
    I.vec.fcmpJcc? = some fn → fn o f pa pb inv l = some (c, cl) → NoLab I c :=
    by intro _ _ _ _ _ _ _ _ _ h; cases h
  (prologue : ∀ n, NoLab I (I.frame.prologue n).1)
  (epilogue : ∀ n, NoLab I (I.frame.epilogue n).1)
  (slotSt : ∀ i r, NoLab I (I.frame.slotSt i r)) (slotLd : ∀ r i, NoLab I (I.frame.slotLd r i))
  enterFn : ∀ fn nslots saved,
    I.frame.enterFn? = some fn → NoLab I (fn nslots saved).1 :=
    by intro _ _ _ h; cases h
  leaveFn : ∀ fn nslots saved,
    I.frame.leaveFn? = some fn → NoLab I (fn nslots saved).1 :=
    by intro _ _ _ h; cases h
  (canonAbi : ∀ t r, NoLab I (I.frame.canonAbi t r).1) (call : ∀ f, NoLab I (I.frame.call f))
  callTable : ∀ r tblName,
    I.frame.callIdxReg? = some r → NoLab I (I.frame.callTable tblName r) :=
    by intro _ _ h; cases h
  preCallVzero : ∀ vz,
    I.frame.preCallVzero? = some vz → NoLab I vz :=
    by intro _ h; cases h
  epilogueVzero : ∀ vz,
    I.frame.epilogueVzero? = some vz → NoLab I vz :=
    by intro _ h; cases h
  roAddr : ∀ fn rd sym,
    I.frame.roAddr? = some fn → NoLab I (fn rd sym) :=
    by intro _ _ _ h; cases h
  spOff : ∀ fn rd off, I.frame.spOff? = some fn → NoLab I (fn rd off) :=
    by intro _ _ _ h; cases h
  callInd : ∀ r fn,
    I.frame.callIndReg? = some r → I.frame.callInd? = some fn → NoLab I (fn r) :=
    by intro _ _ h; cases h
  fnAddr : ∀ fn rd sym,
    I.frame.fnAddr? = some fn → NoLab I (fn rd sym) :=
    by intro _ _ _ h; cases h
  (exitJmp : ∀ f, NoLab I (I.frame.exitJmp f)) (ret : NoLab I I.frame.ret)
  postPair_label_mem : ∀ (ds : List I.Directive) (fn l : Sym),
    ds.head? = some (I.frame.label fn) →
    I.frame.label l ∈ I.postPair ds →
    I.frame.label l ∈ ds ∨ ∃ a : Nat, l = Rega.lname fn a :=
    by intro _ _ _ _ h; exact Or.inl h
  postPair_labelsUnique : ∀ (ds : List I.Directive),
    (∀ (i j : Nat) (l : Sym), ds[i]? = some (I.frame.label l) →
      ds[j]? = some (I.frame.label l) → i = j) →
    (∀ (i j : Nat) (l : Sym), (I.postPair ds)[i]? = some (I.frame.label l) →
      (I.postPair ds)[j]? = some (I.frame.label l) → i = j) :=
    by intro _ h; exact h

end Rega
end LeanQbe.T
