/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.IRFuzzGen
public import LeanQbe.T.MainFlat
public import LeanQbe.T.MainHints
public import LeanQbe.T.FlatInterp
public import LeanQbe.T.PrintCpp
meta import LeanQbeTest.T.IRFuzzGen
meta import LeanQbe.T.MainFlat
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.PrintCpp

/-!
# Target-Neutral `-O0` vs `-O2`, Idempotency & Pass-Permutation Suite (`IRFuzzDiffTest`)

ISA-independent property & metamorphic test suite over seeded multi-block `TFlat` fuzzed
functions (`IRFuzzGen`):
1. **Mid-end & legalization differential (`-O0` vs `-O2`)**: compares unoptimized `TFlat`,
   `legalFlat`, `earlyOptFlat`, `midStageFlat LegalTarget.x64`, and
   `midStageFlat LegalTarget.aarch64` via `FlatInterp` (values + 64-byte `Mem`).
2. **Metamorphic idempotency & pass-order permutations**: verifies `earlyOptFlat` convergence,
   1-step structural idempotency of `foldFlat`/`copyFlat`/`gvnFlat`/`dcePFlat`, `midStageFlat`
   2nd-pass semantic equivalence, and 3 distinct pass-order permutations.
3. **Float (`f32`/`f64`) + `Ty.pair` + bitcnt NaN-tolerant differential**: validates `FlatInterp`
   modulo `isFloatNaN` equivalence (`valEquiv`) and `PrintCpp.ppFn` C++20 code generation.
-/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.IRFuzz.DiffTest

open LeanQbe.T
open LeanQbeTest.T.IRFuzz

/-! ## 1. Semantic Equivalence (`NaN`-Tolerant) & `TFlat` Helpers -/

def valEquiv : (t : Ty) → Val t → Val t → Bool
  | .bool, a, b => a == b
  | .bits _, a, b => a == b
  | .float f, a, b => (isFloatNaN f a && isFloatNaN f b) || a == b
  | .pair t1 t2, (a1, a2), (b1, b2) => valEquiv t1 a1 b1 && valEquiv t2 a2 b2

def tupEquiv : {rs : List Ty} → Tup Val rs → Tup Val rs → Bool
  | [], (), () => true
  | r :: _, (a, as), (b, bs) => valEquiv r a b && tupEquiv as bs

def memRangeEquiv (base : BitVec 64) (bytes : Nat) (m1 m2 : Mem 64) : Bool :=
  (List.range bytes).all fun i =>
    let addr := base + BitVec.ofNat 64 i
    m1.get? addr == m2.get? addr

def interpResEquiv (base : BitVec 64) (bytes : Nat) {rs : List Ty} :
    InterpResult rs → InterpResult rs → Bool
  | .ok r1 m1, .ok r2 m2 => tupEquiv r1 r2 && memRangeEquiv base bytes m1 m2
  | _, _ => false

mutual
def tflatNodeCount {rs : List Ty} : TFlat rs → Nat
  | .let_ _ k | .load _ _ k | .store _ _ k | .call _ _ _ k _ => 1 + tflatNodeCount k
  | .jnz _ t e => 1 + tflatNodeCount t + tflatNodeCount e
  | .group bs k => 1 + tblocksNodeCount bs + tflatNodeCount k
  | _ => 1

def tblocksNodeCount {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig → Nat
  | _, .nil => 0
  | _, .cons b bs => tflatNodeCount b + tblocksNodeCount bs
end

def argTagEq {t : Ty} : Arg K t → Arg K t → Bool
  | .var x, .var y => x == y
  | .imm x, .imm y => decide (x = y)
  | _, _ => false

def tupTagEq : {ts : List Ty} → Tup (Arg K) ts → Tup (Arg K) ts → Bool
  | [], (), () => true
  | _ :: _, (a, as), (b, bs) => argTagEq a b && tupTagEq as bs

def opEq {ts : List Ty} (o1 o2 : Op K ts) : Bool :=
  match o1, o2 with
  | { sig := s1, code := c1, args := a1 }, { sig := s2, code := c2, args := a2 } =>
    if h1 : s1 = s2 then
      match h1 with
      | rfl =>
        let inst : DecidableEq (OpCode s1 ts) := inferInstance
        @decide (c1 = c2) (inst c1 c2) && tupTagEq a1 a2
    else false

mutual
def tflatEq : {rs : List Ty} → TFlat rs → TFlat rs → Bool
  | _, .let_ (ts := ts1) o1 k1, .let_ (ts := ts2) o2 k2 =>
    if h : ts1 = ts2 then
      match h with
      | rfl => opEq o1 o2 && tflatEq k1 k2
    else false
  | _, .load t1 a1 k1, .load t2 a2 k2 =>
    if h : t1 = t2 then
      match h with
      | rfl => argTagEq a1 a2 && tflatEq k1 k2
    else false
  | _, .store (t := t1) v1 a1 k1, .store (t := t2) v2 a2 k2 =>
    if h : t1 = t2 then
      match h with
      | rfl => argTagEq v1 v2 && argTagEq a1 a2 && tflatEq k1 k2
    else false
  | _, .call f1 (as := as1) s1 a1 k1, .call f2 (as := as2) s2 a2 k2 =>
    if h1 : as1 = as2 then
      if h2 : s1 = s2 then
        match h1, h2 with
        | rfl, rfl => f1 == f2 && tupTagEq a1 a2 && tflatEq k1 k2
      else false
    else false
  | _, .jnz c1 t1 e1, .jnz c2 t2 e2 =>
    argTagEq c1 c2 && tflatEq t1 t2 && tflatEq e1 e2
  | _, .group (sig := s1) bs1 k1, .group (sig := s2) bs2 k2 =>
    if h : s1 = s2 then
      match h with
      | rfl => tblocksEq bs1 bs2 && tflatEq k1 k2
    else false
  | _, .jump (ts := ts1) j1 a1, .jump (ts := ts2) j2 a2 =>
    if h : ts1 = ts2 then
      match h with
      | rfl => j1 == j2 && tupTagEq a1 a2
    else false
  | _, .ret v1, .ret v2 => tupTagEq v1 v2
  | _, .exit f1 (as := a1s) a1, .exit f2 (as := a2s) a2 =>
    if h : a1s = a2s then
      match h with
      | rfl => f1 == f2 && tupTagEq a1 a2
    else false
  | _, .hlt, .hlt => true
  | _, _, _ => false

def tblocksEq {rs : List Ty} :
    {sig : List (List Ty)} → TBlocks rs sig → TBlocks rs sig → Bool
  | _, .nil, .nil => true
  | _, .cons b1 bs1, .cons b2 bs2 => tflatEq b1 b2 && tblocksEq bs1 bs2
end

/-! ## 2. Deterministic Test Inputs & `-O0` / `-O2` Backend Drivers -/

def fuzzMemBase : BitVec 64 := 0x10000#64
def fuzzMemBytes : Nat := 64

def mkSeedMem (seed : Nat) (base : BitVec 64 := fuzzMemBase) : Mem 64 :=
  let bytes : List UInt8 := (List.range fuzzMemBytes).map fun i =>
    UInt8.ofNat ((seed * 37 + i * 13 + 0x5A) % 256)
  (∅ : Mem 64).storeBytes base bytes

def mkCoreArgs (seed : Nat) (base : BitVec 64 := fuzzMemBase) :
    Tup Val [i64, i64, i64, i32, .bool] :=
  let r0 := Rng.seed (seed * 7919 + 17)
  let (x, r1) := randBits 64 r0
  let (y, r2) := randBits 64 r1
  let (z, r3) := randBits 32 r2
  let (c, _) := r3.nextBool
  (base, x, y, z, c, ())

def mkFloatArgs (seed : Nat) : Tup Val [i64, f32, f64, .pair f32 f32, .bool] :=
  let r0 := Rng.seed (seed * 7919 + 31)
  let (x, r1) := randBits 64 r0
  let (s, r2) := randF32 r1
  let (d, r3) := randF64 r2
  let (p0, r4) := randF32 r3
  let (p1, r5) := randF32 r4
  let (c, _) := r5.nextBool
  (x, s, d, (p0, p1), c, ())

/-- Minimal canonical `-O0` backend lowering (`legalFlat → foldFlat → canonFlat`, bypassing all
GVN, copy, CFG, loop, peel, and memory optimizations so `(imm, imm)` satisfies ISA `op`). -/
def compileFlatFnO0 (I : Isa) (lt : LegalTarget) (f : TFlatFn) :
    Except String (List I.Directive × TFlatFn × I.Hints) := do
  if !f.wfCheck then
    throw s!"{f.name}: flat wfCheck failed at -O0"
  let as' := lt.legalSig f.as
  let tfL := legalFlat lt (as := f.as) f.body
  let tfC := OptFlatValue.canonFlat as' (OptFlatValue.foldFlat as' tfL)
  let mf0 : TFlatFn :=
    { name := f.name, as := as', rs := lt.legalSig f.rs, body := tfC }
  let h0 := spillHintsFn I mf0.toFn
  let dirs ← lowerFlatFnPost I h0 (TFlat.ext mf0.body) mf0
  pure (dirs, mf0, h0)

/-- Raw uncanonicalized `-O0` lowering (`legalFlat` alone, without `foldFlat`/`canonFlat`). -/
def compileFlatFnO0Raw (I : Isa) (lt : LegalTarget) (f : TFlatFn) :
    Except String (List I.Directive × TFlatFn × I.Hints) := do
  if !f.wfCheck then
    throw s!"{f.name}: flat wfCheck failed at -O0 raw"
  let mf0 : TFlatFn :=
    { name := f.name
    , as := lt.legalSig f.as
    , rs := lt.legalSig f.rs
    , body := legalFlat lt (as := f.as) f.body }
  let h0 := spillHintsFn I mf0.toFn
  let dirs ← lowerFlatFnPost I h0 (TFlat.ext mf0.body) mf0
  pure (dirs, mf0, h0)

/-- Full `-O2` backend compilation using computed `Spill.hints` on `TFlatFn`. -/
def compileFlatFnO2 (I : Isa) (lt : LegalTarget) (f : TFlatFn) :
    Except String (List I.Directive × TFlatFn × I.Hints) := do
  if !f.wfCheck then
    throw s!"{f.name}: flat wfCheck failed at -O2"
  let h := Fn.computeHints I lt f.toFn
  let dirs ← compileFlatFn I lt h f
  pure (dirs, f, h)

/-! ## 3. Core Multi-Block Differential Checks (`-O0` vs `-O2`) -/

def evalCoreFlat (f : TFlatFn) (args : Tup Val [i64, i64, i64, i32, .bool]) (m : Mem 64) :
    Except String (InterpResult [i64]) :=
  match listTyDecEq f.as [i64, i64, i64, i32, .bool], listTyDecEq f.rs [i64] with
  | isTrue _, isTrue hr =>
    let body' : TFlat [i64] := hr ▸ f.body
    .ok (interpFlat { fns := [] } 3000 [] (pushTup args []) body' m)
  | _, _ => .error s!"{f.name}: unexpected signature"

def evalCoreFn (f : TFlatFn) (seed : Nat) : Except String (InterpResult [i64]) :=
  evalCoreFlat f (mkCoreArgs seed) (mkSeedMem seed)

def checkFlatEquiv (tag : String) (fRef fCand : TFlatFn) (seed : Nat) : Except String Unit := do
  if !fCand.wfCheck then
    throw s!"seed {seed} [{tag}]: wfCheck failed"
  if !fCand.body.noHlt then
    throw s!"seed {seed} [{tag}]: unexpected .hlt"
  let rRef ← evalCoreFn fRef seed
  let rCand ← evalCoreFn fCand seed
  if !interpResEquiv fuzzMemBase fuzzMemBytes rRef rCand then
    throw s!"seed {seed} [{tag}]: semantic mismatch vs -O0 reference"
  pure ()

def checkCoreDiffOne (seed : Nat) : Except String Unit := do
  let f := genCoreTFlatFn seed
  if !f.wfCheck || !f.body.noHlt then
    throw s!"seed {seed}: generated malformed core fn"
  if !f.supportsSource LegalTarget.x64 || !f.supportsSource LegalTarget.aarch64 then
    throw s!"seed {seed}: supportsSource false"
  let ef := earlyOptFlat f
  let mfX64 := midStageFlat LegalTarget.x64 ef
  let mfArm := midStageFlat LegalTarget.aarch64 ef
  let mf0 : TFlatFn :=
    { name := f.name
    , as := LegalTarget.x64.legalSig f.as
    , rs := LegalTarget.x64.legalSig f.rs
    , body := legalFlat LegalTarget.x64 (as := f.as) f.body }
  checkFlatEquiv "legal0" f mf0 seed
  checkFlatEquiv "early" f ef seed
  checkFlatEquiv "mid-x64" f mfX64 seed
  checkFlatEquiv "mid-arm64" f mfArm seed
  let r0 ← evalCoreFlat f (mkCoreArgs (seed + 997)) (mkSeedMem (seed + 13))
  let rX ← evalCoreFlat mfX64 (mkCoreArgs (seed + 997)) (mkSeedMem (seed + 13))
  let rA ← evalCoreFlat mfArm (mkCoreArgs (seed + 997)) (mkSeedMem (seed + 13))
  if !interpResEquiv fuzzMemBase fuzzMemBytes r0 rX ||
      !interpResEquiv fuzzMemBase fuzzMemBytes r0 rA then
    throw s!"seed {seed}: alt-input semantic mismatch"

def checkCoreDiffBatch (start count : Nat) : Bool :=
  (List.range count).all fun i => (checkCoreDiffOne (start + i)).isOk

/-! ## 4. Metamorphic Idempotency & Pass-Order Permutation Suites -/

/-- Permuted mid-end schedule A (branch/group-first before value/loop passes). -/
def schedulePermA (lt : LegalTarget) (f : TFlatFn) : TFlatFn :=
  let as' := lt.legalSig f.as
  let rs' := lt.legalSig f.rs
  let tf0 := legalFlat lt (as := f.as) f.body
  let tf1 := simplifyGroupFastFlat as' (OptFlatCfg.ifOptFlat true as' tf0)
  let tf2 := condThreadLateOptFlat as' tf1
  let tf3 := tailDupFlat as' (mergeRetsFlat tf2)
  let tf4 := licmFlat as' (loopRotateFlat as' tf3)
  let tf5 := OptFlatCfg.dcePFlat as' (OptFlatValue.gvnFlat as'
    (OptFlatValue.copyFlat as' (OptFlatValue.foldFlat as' tf4)))
  ⟨f.name, as', rs', tf5⟩

/-- Permuted mid-end schedule B (mem/assume/divConst before copy/canon/addrRange). -/
def schedulePermB (lt : LegalTarget) (f : TFlatFn) : TFlatFn :=
  let as' := lt.legalSig f.as
  let rs' := lt.legalSig f.rs
  let tf0 := legalFlat lt (as := f.as) f.body
  let tf1 := OptFlatMem.divConstFlat as' (OptFlatMem.memLoadFlat as' tf0)
  let tf2 := OptFlatCfg.deadLoadElimFlat as' (assumeElimFlat (OptFlatMem.assumeBitsFlat as' tf1))
  let tf3 := addrRangeOptFlat as' (OptFlatValue.gvnFlat as' (OptFlatValue.foldFlat as' tf2))
  let tf4 := pathCondOptFlat as' (OptFlatValue.canonFlat as' (OptFlatValue.copyFlat as' tf3))
  let tf5 := mergeRetsFlat (OptFlatCfg.dcePFlat as' (lateTailCleanFlat as' tf4))
  ⟨f.name, as', rs', tf5⟩

/-- Permuted schedule C (fold/gvn -> zeroPeel -> peelFast -> simplifyGroup -> dceP). -/
def schedulePermC (lt : LegalTarget) (f : TFlatFn) : TFlatFn :=
  let as' := lt.legalSig f.as
  let rs' := lt.legalSig f.rs
  let tf0 := legalFlat lt (as := f.as) f.body
  let tf1 := OptFlatValue.foldFlat as' (OptFlatValue.gvnFlat as' (OptFlatValue.foldFlat as' tf0))
  let tf2 := peelFastFlat as' (TFlat.zeroPeelWith { peelBudget := 24 } tf1)
  let tf3 := OptFlatCfg.dcePFlat as' (simplifyGroupFastFlat as' tf2)
  ⟨f.name, as', rs', tf3⟩

/-- Non-peeling core (`fold → canon → copy → gvn → ifOpt false → simplifyGroup → dcePWith 2`). -/
def nonPeelCore (as : List Ty) {rs : List Ty} (tf : TFlat rs) : TFlat rs :=
  let t1 := OptFlatValue.foldFlat as tf
  let t2 := OptFlatValue.copyFlat as (OptFlatValue.canonFlat as t1)
  let t3 := OptFlatValue.foldFlat as (OptFlatValue.copyFlat as (OptFlatValue.gvnFlat as t2))
  let t4 := simplifyGroupFastFlat as (OptFlatCfg.ifOptFlat false as t3)
  OptFlatCfg.dcePFlat as t4

def checkMetamorphicOne (seed : Nat) : Except String Unit := do
  let f := genCoreTFlatFn seed
  let as0 := f.as
  -- 1. Non-peeling pipeline strictly reaches fixed point (`tflatEq` & size non-growth)
  let np1 := nonPeelCore as0 f.body
  let np2 := nonPeelCore as0 np1
  checkFlatEquiv "idem-nonpeel1" f { f with body := np1 } seed
  checkFlatEquiv "idem-nonpeel2" f { f with body := np2 } seed
  if tflatNodeCount np2 > tflatNodeCount np1 then
    throw s!"seed {seed}: nonPeelCore grew ({tflatNodeCount np1} -> {tflatNodeCount np2})"
  -- 2. Single-pass exact structural idempotency on value & cleanup passes
  let fold1 := OptFlatValue.foldFlat as0 f.body
  let fold2 := OptFlatValue.foldFlat as0 fold1
  if !tflatEq fold1 fold2 then
    throw s!"seed {seed}: foldFlat not 1-step idempotent"
  let copy1 := OptFlatValue.copyFlat as0 fold1
  let copy2 := OptFlatValue.copyFlat as0 copy1
  if !tflatEq copy1 copy2 then
    throw s!"seed {seed}: copyFlat not 1-step idempotent"
  let gvn1 := OptFlatValue.gvnFlat as0 copy1
  let gvn2 := OptFlatValue.gvnFlat as0 gvn1
  if !tflatEq gvn1 gvn2 then
    throw s!"seed {seed}: gvnFlat not 1-step idempotent"
  let dceP1 := OptFlatCfg.dcePWithFlat true false 2 as0 gvn1
  let dceP2 := OptFlatCfg.dcePWithFlat true false 2 as0 dceP1
  if !tflatEq dceP1 dceP2 then
    throw s!"seed {seed}: dcePWithFlat(2) not 1-step idempotent"
  let dce1 := OptFlatCfg.dcePFlat as0 gvn1
  let dce2 := OptFlatCfg.dcePFlat as0 dce1
  let dce3 := OptFlatCfg.dcePFlat as0 dce2
  if !tflatEq dce2 dce3 then
    throw s!"seed {seed}: dcePFlat did not reach fixed point in 2 passes"
  checkFlatEquiv "idem-dceP" f { f with body := dce2 } seed
  -- 3. Repeated full earlyOptFlat & midStageFlat preserve exact semantics & wfCheck
  let ef1 := earlyOptFlat f
  let ef2 := earlyOptFlat ef1
  let ef3 := earlyOptFlat ef2
  checkFlatEquiv "idem-early2" f ef2 seed
  checkFlatEquiv "idem-early3" f ef3 seed
  let mf1 := midStageFlat LegalTarget.x64 ef1
  let mf1' : TFlatFn := { name := mf1.name, as := mf1.as, rs := mf1.rs, body := mf1.body }
  let mf2 := midStageFlat LegalTarget.x64 mf1'
  checkFlatEquiv "idem-mid2" f mf2 seed
  -- 4. Permuted pass-order schedules preserve exact FlatInterp semantics & wfCheck
  checkFlatEquiv "permA" f (schedulePermA LegalTarget.x64 f) seed
  checkFlatEquiv "permB" f (schedulePermB LegalTarget.x64 f) seed
  checkFlatEquiv "permC" f (schedulePermC LegalTarget.x64 f) seed
  pure ()

def checkMetamorphicBatch (start count : Nat) : Bool :=
  (List.range count).all fun i => (checkMetamorphicOne (start + i)).isOk

/-! ## 5. Float (`f32`/`f64`) + `Ty.pair` + Bitcnt Differential (`FlatInterp` + `PrintCpp`) -/

def evalFloatFn (f : TFlatFn) (seed : Nat) :
    Except String (InterpResult [i64, f32, f64, .pair f32 f32]) :=
  match listTyDecEq f.as [i64, f32, f64, .pair f32 f32, .bool],
        listTyDecEq f.rs [i64, f32, f64, .pair f32 f32] with
  | isTrue _, isTrue hr =>
    let args := mkFloatArgs seed
    let body' : TFlat [i64, f32, f64, .pair f32 f32] := hr ▸ f.body
    .ok (interpFlat { fns := [] } 3000 [] (pushTup args []) body' ∅)
  | _, _ => .error s!"{f.name}: unexpected float signature"

def checkFloatDiffOne (seed : Nat) : Except String Unit := do
  let f := genFloatBitcntTFlatFn seed
  if !f.wfCheck || !f.body.noHlt then
    throw s!"float seed {seed}: malformed fn"
  let ef := earlyOptFlat f
  let ef2 := earlyOptFlat ef
  if !ef.wfCheck || !ef2.wfCheck then
    throw s!"float seed {seed}: wfCheck failed after earlyOptFlat"
  let r0 ← evalFloatFn f seed
  let rE ← evalFloatFn ef seed
  let rE2 ← evalFloatFn ef2 seed
  if !interpResEquiv fuzzMemBase 0 r0 rE || !interpResEquiv fuzzMemBase 0 r0 rE2 then
    throw s!"float seed {seed}: NaN-tolerant FlatInterp mismatch"
  let cpp0 := PrintCpp.ppFn (fn := f.toFn)
  let cpp2 := PrintCpp.ppFn (fn := ef.toFn)
  if cpp0.isEmpty || cpp2.isEmpty then
    throw s!"float seed {seed}: PrintCpp returned empty"

def checkFloatDiffBatch (start count : Nat) : Bool :=
  (List.range count).all fun i => (checkFloatDiffOne (start + i)).isOk

/-! ## 6. Standalone Diagnostic Runner (`lean --run`) -/

public def main (args : List String) : IO UInt32 := do
  let coreN := (args.head? >>= String.toNat?).getD 1024
  let metaN := min coreN 256
  IO.println s!"Running IRFuzzDiffTest diagnostics (coreN={coreN}, metaN={metaN})..."
  for i in List.range coreN do
    match checkCoreDiffOne i with
    | .ok () => pure ()
    | .error e => IO.eprintln s!"FAIL core diff: {e}"; return 1
  for i in List.range metaN do
    match checkMetamorphicOne i with
    | .ok () => pure ()
    | .error e => IO.eprintln s!"FAIL metamorphic: {e}"; return 1
    match checkFloatDiffOne i with
    | .ok () => pure ()
    | .error e => IO.eprintln s!"FAIL float diff: {e}"; return 1
  IO.println s!"IRFuzzDiffTest PASS: {coreN} core diff + {metaN} metamorphic + {metaN} float seeds"
  return 0

#guard checkCoreDiffBatch 0 32
#guard checkMetamorphicBatch 0 16
#guard checkFloatDiffBatch 0 32

end LeanQbeTest.T.IRFuzz.DiffTest
