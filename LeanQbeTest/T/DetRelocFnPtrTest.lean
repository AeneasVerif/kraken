/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.IL
import LeanQbe.T.Flat
import LeanQbe.T.Rodata
import LeanQbe.T.FlatInterp
import LeanQbe.T.FlatInterpRo
import LeanQbe.T.Det.OpDet
import LeanQbe.T.Det.FlatInterpDet
import LeanQbe.T.Det.RelocBase
import LeanQbe.T.Det.RelocCheck
import LeanQbe.T.Det.RelocLockstepRo
import LeanQbe.T.Det.RelocLockstepRoArena
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave `FN-1` `Det`/`Reloc` Uniform IR Closure Tests (`DetRelocFnPtrTest`)

M6 private-import leaf test verifying (`<= std3`, `#assert_std3`):
1. `OpDet.opsDetCore` accepts `.fnAddr`, `.callInd`, `.roAddr`, AND `.stackalloc`.
2. `Module.relocCheckRo` + `Module.relocCheckRo_lockstep` certifies:
   - `.fnAddr` + `.callInd` (typed `RKind.codePtr`),
   - `.roAddr` loading an 8-byte `CellKind.codePtr` slot from a read-only `.data.rel.ro` struct
     and dispatching through `.callInd`,
   - nullable `RKind.optCodePtr` with `== 0` / `!= 0` `BranchRef.codePtrNonNull` refinement,
   - non-escaping lexical `.stackalloc` with local store/load and scalar return.
3. Negative soundness gates:
   - Pointer bit-inspection / arithmetic on `codePtr` (`<u`, `+`) is **rejected** (`false`).
   - Storing into a `readOnlyRegions` `.rodata`/`.data.rel.ro` address is **rejected** (`false`).
   - Escaping a `.stackalloc` pointer via `.ret` is **rejected** (`false`).
4. Lock-step `FnRelocLockstepRo` theorem extracted from `Module.relocCheckRo_lockstep` with
   strictly `<= std3` axioms.
-/

set_option autoImplicit false

open LeanQbe.T

namespace LeanQbeTest.T.DetRelocFnPtrTest

/-! ## 1. Test IR Functions -/

/-- Pure scalar leaf `inc10(x) = x + 10`. -/
def inc10Body : Func [i64] [i64] :=
  fun _ _ (x, ()) =>
    .let_ (op2 (.add i64) (.var x) (.imm 10#64)) fun (r, ()) =>
    .ret (.var r, ())

/-- Direct `.fnAddr` + `.callInd` dispatch. -/
def fnAddrCallBody : Func [i64] [i64] :=
  fun _ _ (x, ()) =>
    .fnAddr "inc10" fun fp =>
    .callInd (.var fp) (as := [i64]) (bs := [i64]) (.var x, ()) fun (r, ()) =>
    .ret (.var r, ())

/-- Loads 8-byte `CellKind.codePtr` from `.data.rel.ro` descriptor `k_vtable` at offset `0` and
invokes it via `.callInd`. -/
def roVtableCallBody : Func [i64] [i64] :=
  fun _ _ (x, ()) =>
    .roAddr "k_vtable" fun tbl =>
    .load i64 (.var tbl) fun fp =>
    .callInd (.var fp) (as := [i64]) (bs := [i64]) (.var x, ()) fun (r, ()) =>
    .ret (.var r, ())

/-- Nullable `optCodePtr` with `!= 0` null check (`BranchRef.codePtrNonNull` refinement). -/
def optCallIndBody : Func [i64, i64] [i64] :=
  fun _ _ (fp, x, ()) =>
    .let_ (op2 (.ne i64) (.var fp) (.imm 0#64)) fun (nz, ()) =>
    .jnz (.var nz)
      (.callInd (.var fp) (as := [i64]) (bs := [i64]) (.var x, ()) fun (r, ()) =>
        .ret (.var r, ()))
      (.ret (.var x, ()))

/-- Lexical `.stackalloc 8 8` storing `x`, loading it back, and calling `inc10` indirectly. -/
def stackAllocFnPtrBody : Func [i64] [i64] :=
  fun _ _ (x, ()) =>
    .stackalloc 8 8 (ts := [i64])
      (fun sp done =>
        .store (t := i64) (.var x) (.var sp) <|
        .load i64 (.var sp) fun xv =>
        .fnAddr "inc10" fun fp =>
        .callInd (.var fp) (as := [i64]) (bs := [i64]) (.var xv, ()) fun (r, ()) =>
        .jump done (.var r, ()))
      (fun (out, ()) => .ret (.var out, ()))

/-- Negative test 1: bit-inspecting a `codePtr` via `<u` MUST fail `relocCheckRo`. -/
def badCodePtrLtBody : Func [i64] [i64] :=
  fun _ _ (x, ()) =>
    .fnAddr "inc10" fun fp =>
    .let_ (op2 (.ult i64) (.var fp) (.var x)) fun (c, ()) =>
    .let_ (op1 (.ofBool 64) (.var c)) fun (r, ()) =>
    .ret (.var r, ())

/-- Negative test 2: writing to read-only `.rodata` region MUST fail `relocCheckRo`. -/
def badStoreRoBody : Func [i64] [i64] :=
  fun _ _ (x, ()) =>
    .roAddr "k_vtable" fun tbl =>
    .store (t := i64) (.var x) (.var tbl) <|
    .ret (.var x, ())

/-- Negative test 3: escaping a `.stackalloc` pointer via `.ret` MUST fail `relocCheckRo`. -/
def badEscapeStackBody : Func [i64] [i64] :=
  fun _ _ (_, ()) =>
    .stackalloc 8 8 (ts := [i64])
      (fun sp done => .jump done (.var sp, ()))
      (fun (p, ()) => .ret (.var p, ()))

/-! ## 2. Relocation Configuration & Signatures -/

def scalar1Sig : RelocSig :=
  { argKinds := [.scal .any], retKinds := [.scal .any] }

def optCallSig : RelocSig :=
  { argKinds := [.optCodePtr [i64] [i64] [.scal .any] [.scal .any], .scal .any]
    retKinds := [.scal .any] }

def vtableStruct : StructDesc :=
  { size := 8
    ptrCells := Trie.empty.insert 0 (.codePtr [i64] [i64] scalar1Sig) }

def testRoCfg : RoRelocCfg :=
  { cfg := ⟨[{ alignLog2 := 3, struct? := some vtableStruct }]⟩
    roSyms := [("k_vtable", 0, 0)]
    readOnlyRegions := [0] }

def inc10Fn : Fn := ⟨"inc10", [i64], [i64], inc10Body⟩
def fnAddrCallFn : Fn := ⟨"fn_addr_call", [i64], [i64], fnAddrCallBody⟩
def roVtableCallFn : Fn := ⟨"ro_vtable_call", [i64], [i64], roVtableCallBody⟩
def optCallIndFn : Fn := ⟨"opt_call_ind", [i64, i64], [i64], optCallIndBody⟩
def stackAllocFnPtrFn : Fn := ⟨"stack_alloc_fnptr", [i64], [i64], stackAllocFnPtrBody⟩

def goodMod : Module :=
  { fns := [inc10Fn, fnAddrCallFn, roVtableCallFn, optCallIndFn, stackAllocFnPtrFn] }

def goodTbl : SigTable :=
  [ ("inc10", scalar1Sig)
  , ("fn_addr_call", scalar1Sig)
  , ("ro_vtable_call", scalar1Sig)
  , ("opt_call_ind", optCallSig)
  , ("stack_alloc_fnptr", scalar1Sig) ]

/-! ## 3. Positive Certification, Lock-Step Theorem & Negative Soundness Gates -/

theorem goodMod_opsDetCore : goodMod.opsDetCore = true := by decide

theorem goodMod_relocCheckRo :
    goodMod.relocCheckRo testRoCfg goodTbl (fun _ => Trie.empty) = true := by
  decide

theorem fnAddrCall_lockstep :
    FnRelocLockstepRo testRoCfg goodTbl.lookup (goodMod.fnSigLookupOf goodTbl.lookup)
      goodMod fnAddrCallFn scalar1Sig :=
  goodMod.relocCheckRo_lockstep goodMod_relocCheckRo (by simp [goodMod]) (by decide)

theorem roVtableCall_lockstep :
    FnRelocLockstepRo testRoCfg goodTbl.lookup (goodMod.fnSigLookupOf goodTbl.lookup)
      goodMod roVtableCallFn scalar1Sig :=
  goodMod.relocCheckRo_lockstep goodMod_relocCheckRo (by simp [goodMod]) (by decide)

theorem optCallInd_lockstep :
    FnRelocLockstepRo testRoCfg goodTbl.lookup (goodMod.fnSigLookupOf goodTbl.lookup)
      goodMod optCallIndFn optCallSig :=
  goodMod.relocCheckRo_lockstep goodMod_relocCheckRo (by simp [goodMod]) (by decide)

theorem stackAllocFnPtr_lockstep :
    FnRelocLockstepRo testRoCfg goodTbl.lookup (goodMod.fnSigLookupOf goodTbl.lookup)
      goodMod stackAllocFnPtrFn scalar1Sig :=
  goodMod.relocCheckRo_lockstep goodMod_relocCheckRo (by simp [goodMod]) (by decide)

theorem badCodePtrLt_rejected :
    badCodePtrLtBody.relocCheckRo testRoCfg goodTbl.lookup
      (goodMod.fnSigLookupOf goodTbl.lookup) Trie.empty scalar1Sig = false := by
  decide

theorem badStoreRo_rejected :
    badStoreRoBody.relocCheckRo testRoCfg goodTbl.lookup
      (goodMod.fnSigLookupOf goodTbl.lookup) Trie.empty scalar1Sig = false := by
  decide

theorem badEscapeStack_rejected :
    badEscapeStackBody.relocCheckRo testRoCfg goodTbl.lookup
      (goodMod.fnSigLookupOf goodTbl.lookup) Trie.empty scalar1Sig = false := by
  decide

#assert_std3 goodMod_opsDetCore
#assert_std3 goodMod_relocCheckRo
#assert_std3 fnAddrCall_lockstep
#assert_std3 roVtableCall_lockstep
#assert_std3 optCallInd_lockstep
#assert_std3 stackAllocFnPtr_lockstep
#assert_std3 badCodePtrLt_rejected
#assert_std3 badStoreRo_rejected
#assert_std3 badEscapeStack_rejected

/-! ## 4. Concrete Non-Vacuity Witnesses (`P0-1` & `P0-2`) & End-to-End Instantiation -/

private def witnessCodeAddr1 (s : Sym) : Option (BitVec 64) :=
  match s with
  | "inc10" => some 0x8000_0000_0000_0000#64
  | "fn_addr_call" => some 0x8000_0000_0000_0008#64
  | "ro_vtable_call" => some 0x8000_0000_0000_0010#64
  | "opt_call_ind" => some 0x8000_0000_0000_0018#64
  | "stack_alloc_fnptr" => some 0x8000_0000_0000_0020#64
  | _ => none

private def witnessCodeSym1 (p : BitVec 64) : Option Sym :=
  if p == 0x8000_0000_0000_0000#64 then some "inc10"
  else if p == 0x8000_0000_0000_0008#64 then some "fn_addr_call"
  else if p == 0x8000_0000_0000_0010#64 then some "ro_vtable_call"
  else if p == 0x8000_0000_0000_0018#64 then some "opt_call_ind"
  else if p == 0x8000_0000_0000_0020#64 then some "stack_alloc_fnptr"
  else none

private def witnessCodeAddr2 (s : Sym) : Option (BitVec 64) :=
  match s with
  | "inc10" => some 0x8000_0000_0000_1000#64
  | "fn_addr_call" => some 0x8000_0000_0000_1008#64
  | "ro_vtable_call" => some 0x8000_0000_0000_1010#64
  | "opt_call_ind" => some 0x8000_0000_0000_1018#64
  | "stack_alloc_fnptr" => some 0x8000_0000_0000_1020#64
  | _ => none

private def witnessCodeSym2 (p : BitVec 64) : Option Sym :=
  if p == 0x8000_0000_0000_1000#64 then some "inc10"
  else if p == 0x8000_0000_0000_1008#64 then some "fn_addr_call"
  else if p == 0x8000_0000_0000_1010#64 then some "ro_vtable_call"
  else if p == 0x8000_0000_0000_1018#64 then some "opt_call_ind"
  else if p == 0x8000_0000_0000_1020#64 then some "stack_alloc_fnptr"
  else none

private def witnessFnSigs : FnSigLookup := goodMod.fnSigLookupOf goodTbl.lookup

private def witnessCode1 : CodePlacement where
  fnAddr := witnessCodeAddr1
  fnOfAddr := witnessCodeSym1
  fnSig := witnessFnSigs
  fnNonNull f p h := by
    unfold witnessCodeAddr1 at h
    split at h <;> cases h <;> decide
  fnInj f g p hf hg := by
    unfold witnessCodeAddr1 at hf hg
    split at hf <;> cases hf <;> split at hg <;> cases hg <;> first | rfl | contradiction
  fnOfAddr_of_fnAddr f p h := by
    unfold witnessCodeAddr1 at h
    split at h <;> cases h <;> decide
  fnAddr_of_fnOfAddr p f h := by
    unfold witnessCodeSym1 at h
    split at h
    · next h0 => cases h; rw [beq_iff_eq.mp h0]; rfl
    · split at h
      · next h1 => cases h; rw [beq_iff_eq.mp h1]; rfl
      · split at h
        · next h2 => cases h; rw [beq_iff_eq.mp h2]; rfl
        · split at h
          · next h3 => cases h; rw [beq_iff_eq.mp h3]; rfl
          · split at h
            · next h4 => cases h; rw [beq_iff_eq.mp h4]; rfl
            · cases h

private def witnessCode2 : CodePlacement where
  fnAddr := witnessCodeAddr2
  fnOfAddr := witnessCodeSym2
  fnSig := witnessFnSigs
  fnNonNull f p h := by
    unfold witnessCodeAddr2 at h
    split at h <;> cases h <;> decide
  fnInj f g p hf hg := by
    unfold witnessCodeAddr2 at hf hg
    split at hf <;> cases hf <;> split at hg <;> cases hg <;> first | rfl | contradiction
  fnOfAddr_of_fnAddr f p h := by
    unfold witnessCodeAddr2 at h
    split at h <;> cases h <;> decide
  fnAddr_of_fnOfAddr p f h := by
    unfold witnessCodeSym2 at h
    split at h
    · next h0 => cases h; rw [beq_iff_eq.mp h0]; rfl
    · split at h
      · next h1 => cases h; rw [beq_iff_eq.mp h1]; rfl
      · split at h
        · next h2 => cases h; rw [beq_iff_eq.mp h2]; rfl
        · split at h
          · next h3 => cases h; rw [beq_iff_eq.mp h3]; rfl
          · split at h
            · next h4 => cases h; rw [beq_iff_eq.mp h4]; rfl
            · cases h

def witnessRho1 : Placement where
  base := fun _ => 0x1000_0000#64
  size := fun _ => 8
  code := witnessCode1

def witnessRho2 : Placement where
  base := fun _ => 0x2000_0000#64
  size := fun _ => 8
  code := witnessCode2

def witnessRo1 : RoState where
  addr := fun s => if s == "k_vtable" then some 0x1000_0000#64 else none
  mem := (u64ToLeBytes 0x8000_0000_0000_0000#64).At 0x1000_0000#64
  codeAddr := witnessCodeAddr1

def witnessRo2 : RoState where
  addr := fun s => if s == "k_vtable" then some 0x2000_0000#64 else none
  mem := (u64ToLeBytes 0x8000_0000_0000_1000#64).At 0x2000_0000#64
  codeAddr := witnessCodeAddr2

def witnessCm1 : RoCodeMap where
  addrOfSym := witnessCodeAddr1
  symOfAddr := witnessCodeSym1

def witnessCm2 : RoCodeMap where
  addrOfSym := witnessCodeAddr2
  symOfAddr := witnessCodeSym2

def witnessSpLo1 : Nat := 0x7FFE_0000_0000
def witnessSpLo2 : Nat := 0x7FFC_0000_0000
def witnessSp2 : Nat := 0x7FFD_0000_0000

private theorem witness_loadVal_ro1 :
    loadVal witnessRo1.mem i64 0x1000_0000#64 = some 0x8000_0000_0000_0000#64 := by
  have hbs : witnessRo1.mem.loadBytes 0x1000_0000#64 8 =
      some (u64ToLeBytes 0x8000_0000_0000_0000#64) := by
    rw [loadBytes_eq_some_iff]
    refine ⟨rfl, fun i hi => ?_⟩
    exact get?_At_idx _ 0x1000_0000#64 i (by omega) (by decide)
  rw [loadVal_i64_of_loadBytes hbs]; decide

private theorem witness_loadVal_ro2 :
    loadVal witnessRo2.mem i64 0x2000_0000#64 = some 0x8000_0000_0000_1000#64 := by
  have hbs : witnessRo2.mem.loadBytes 0x2000_0000#64 8 =
      some (u64ToLeBytes 0x8000_0000_0000_1000#64) := by
    rw [loadBytes_eq_some_iff]
    refine ⟨rfl, fun i hi => ?_⟩
    exact get?_At_idx _ 0x2000_0000#64 i (by omega) (by decide)
  rw [loadVal_i64_of_loadBytes hbs]; decide

theorem witness_goodPair : GoodPair testRoCfg.cfg witnessRho1 witnessRho2 := by
  have hV1 : ValidPlacement testRoCfg.cfg witnessRho1 := {
    nonnull := fun r hr => by have : r = 0 := by simp [testRoCfg, RelocCfg.numRegions] at hr; omega
                              subst this; decide
    alignBound := fun r hr => by
      have : r = 0 := by simp [testRoCfg, RelocCfg.numRegions] at hr; omega
      subst this; decide
    aligned := fun r hr => by have : r = 0 := by simp [testRoCfg, RelocCfg.numRegions] at hr; omega
                              subst this; decide
    structSize := fun r hr sd hsd => by
      have : r = 0 := by simp [testRoCfg, RelocCfg.numRegions] at hr; omega
      subst this
      simp [testRoCfg, RelocCfg.struct?, RelocCfg.regionSpec, listGet?, vtableStruct] at hsd
      subst hsd; decide
    fits := fun r hr => by
      have : r = 0 := by simp [testRoCfg, RelocCfg.numRegions] at hr; omega
      subst this; simp [witnessRho1, relocSlack]
    totalSize := by
      simp [totalRegionSize, testRoCfg, RelocCfg.numRegions, witnessRho1, relocMaxTotalSize]
    disjoint := fun r₁ hr₁ r₂ hr₂ hne => by
      simp [testRoCfg, RelocCfg.numRegions] at hr₁ hr₂; omega
  }
  have hV2 : ValidPlacement testRoCfg.cfg witnessRho2 := {
    nonnull := fun r hr => by have : r = 0 := by simp [testRoCfg, RelocCfg.numRegions] at hr; omega
                              subst this; decide
    alignBound := fun r hr => by
      have : r = 0 := by simp [testRoCfg, RelocCfg.numRegions] at hr; omega
      subst this; decide
    aligned := fun r hr => by have : r = 0 := by simp [testRoCfg, RelocCfg.numRegions] at hr; omega
                              subst this; decide
    structSize := fun r hr sd hsd => by
      have : r = 0 := by simp [testRoCfg, RelocCfg.numRegions] at hr; omega
      subst this
      simp [testRoCfg, RelocCfg.struct?, RelocCfg.regionSpec, listGet?, vtableStruct] at hsd
      subst hsd; decide
    fits := fun r hr => by
      have : r = 0 := by simp [testRoCfg, RelocCfg.numRegions] at hr; omega
      subst this; simp [witnessRho2, relocSlack]
    totalSize := by
      simp [totalRegionSize, testRoCfg, RelocCfg.numRegions, witnessRho2, relocMaxTotalSize]
    disjoint := fun r₁ hr₁ r₂ hr₂ hne => by
      simp [testRoCfg, RelocCfg.numRegions] at hr₁ hr₂; omega
  }
  refine {
    valid₁ := hV1
    valid₂ := hV2
    sameSize := fun _ _ => rfl
    shift_coh₁ := fun r hr r₁ hr₁ r₂ hr₂ _ _ _ => by
      simp [testRoCfg, RelocCfg.numRegions] at hr hr₁ hr₂; omega
    shift_coh₂ := fun r hr r₁ hr₁ r₂ hr₂ _ _ _ => by
      simp [testRoCfg, RelocCfg.numRegions] at hr hr₁ hr₂; omega
    null_disj := fun r hr _ p ⟨r₁, hr₁, off₁, hoff₁, hp₁⟩ ⟨r₂, hr₂, off₂, hoff₂, hp₂⟩ => by
      simp [testRoCfg, RelocCfg.numRegions] at hr hr₁ hr₂
      subst hr₁; subst hr₂
      simp [witnessRho1, witnessRho2] at hoff₁ hoff₂ hp₁ hp₂
      have h : (0x1000_0000#64 + BitVec.ofNat 64 off₁).toNat =
          (0x2000_0000#64 + BitVec.ofNat 64 off₂).toNat := by rw [← hp₁, ← hp₂]
      simp [BitVec.toNat_add, BitVec.toNat_ofNat] at h
      omega
  }

theorem witness_roMem_rel :
    MemRel testRoCfg.cfg witnessRho1 witnessRho2 witnessRo1.mem witnessRo2.mem := by
  refine {
    dom₁ := fun p hp => by
      have hmem : p ∈ witnessRo1.mem := by
        cases h : witnessRo1.mem.get? p with
        | none => rw [h] at hp; cases hp
        | some _ =>
          rw [Std.ExtHashMap.get?_eq_getElem?] at h
          exact (Std.ExtHashMap.getElem?_eq_some_iff.mp h).1
      obtain ⟨i, hi, rfl⟩ := (mem_At_iff _ 0x1000_0000#64 p).mp hmem
      exact ⟨0, by decide, i, by simpa [u64ToLeBytes, witnessRho1] using hi, rfl⟩
    dom₂ := fun p hp => by
      have hmem : p ∈ witnessRo2.mem := by
        cases h : witnessRo2.mem.get? p with
        | none => rw [h] at hp; cases hp
        | some _ =>
          rw [Std.ExtHashMap.get?_eq_getElem?] at h
          exact (Std.ExtHashMap.getElem?_eq_some_iff.mp h).1
      obtain ⟨i, hi, rfl⟩ := (mem_At_iff _ 0x2000_0000#64 p).mp hmem
      exact ⟨0, by decide, i, by simpa [u64ToLeBytes, witnessRho2] using hi, rfl⟩
    mappedEq := fun r hr off hoff => by
      have : r = 0 := by simp [testRoCfg, RelocCfg.numRegions] at hr; omega
      subst this
      have hoff8 : off < 8 := hoff
      have h1 := get?_At_idx (u64ToLeBytes 0x8000_0000_0000_0000#64) 0x1000_0000#64 off
        (by omega) (by decide)
      have h2 := get?_At_idx (u64ToLeBytes 0x8000_0000_0000_1000#64) 0x2000_0000#64 off
        (by omega) (by decide)
      dsimp only [witnessRho1, witnessRho2]
      rw [show witnessRo1.mem.get? (0x1000_0000#64 + BitVec.ofNat 64 off) =
          (u64ToLeBytes 0x8000_0000_0000_0000#64)[off]? from h1,
        show witnessRo2.mem.get? (0x2000_0000#64 + BitVec.ofNat 64 off) =
          (u64ToLeBytes 0x8000_0000_0000_1000#64)[off]? from h2]
      rw [List.getElem?_eq_getElem (by simp [u64ToLeBytes]; omega),
        List.getElem?_eq_getElem (by simp [u64ToLeBytes]; omega)]
      simp
    scalarBytes := fun r hr off hoff hsc => by
      have : r = 0 := by simp [testRoCfg, RelocCfg.numRegions] at hr; omega
      subst this
      have hoff8 : off < 8 := hoff
      have hdiv : off / 8 = 0 := by omega
      simp only [testRoCfg, RelocCfg.isScalarByte, RelocCfg.struct?, RelocCfg.regionSpec,
        listGet?, Option.getD_some, StructDesc.isScalarByte, StructDesc.isScalarSlot, hdiv,
        vtableStruct, hoff8, ↓reduceIte] at hsc
      cases hsc
    ptrSlots := fun r hr sd hsd q hq v₁ v₂ hl₁ hl₂ => by
      have : r = 0 := by simp [testRoCfg, RelocCfg.numRegions] at hr; omega
      subst this
      simp [testRoCfg, RelocCfg.struct?, RelocCfg.regionSpec, listGet?] at hsd
      subst hsd
      have hq0 : q = 0 := by
        have hbd := StructDesc.slotKind_ne_scal_bounds hq
        simp [vtableStruct] at hbd; omega
      subst hq0
      dsimp only [witnessRho1, witnessRho2] at hl₁ hl₂
      simp only [Nat.mul_zero, BitVec.add_zero] at hl₁ hl₂
      have hv1 : v₁ = 0x8000_0000_0000_0000#64 := by
        rw [witness_loadVal_ro1, Option.some.injEq] at hl₁; exact hl₁.symm
      have hv2 : v₂ = 0x8000_0000_0000_1000#64 := by
        rw [witness_loadVal_ro2, Option.some.injEq] at hl₂; exact hl₂.symm
      subst hv1; subst hv2
      exact ⟨"inc10", rfl, rfl, by decide, by decide⟩
    fieldRanges₁ := fun r hr sd hsd fr hfr => by
      have : r = 0 := by simp [testRoCfg, RelocCfg.numRegions] at hr; omega
      subst this
      simp [testRoCfg, RelocCfg.struct?, RelocCfg.regionSpec, listGet?] at hsd
      subst hsd; cases hfr
    fieldRanges₂ := fun r hr sd hsd fr hfr => by
      have : r = 0 := by simp [testRoCfg, RelocCfg.numRegions] at hr; omega
      subst this
      simp [testRoCfg, RelocCfg.struct?, RelocCfg.regionSpec, listGet?] at hsd
      subst hsd; cases hfr
  }

theorem witness_roCodeRel :
    RoCodeRel testRoCfg goodTbl.lookup witnessFnSigs
      witnessRho1 witnessRho2 witnessRo1 witnessRo2 witnessCm1 witnessCm2 := by
  refine {
    roSymAddr := fun sym r off hlk => by
      unfold RoRelocCfg.lookupRoSym testRoCfg at hlk
      simp only [List.find?_cons, List.find?_nil] at hlk
      split at hlk
      · next hbeq =>
        have hsym : "k_vtable" = sym := beq_iff_eq.mp hbeq
        subst hsym
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hlk
        rcases hlk with ⟨rfl, rfl⟩
        exact ⟨by decide, rfl, rfl, by decide⟩
      · cases hlk
    roMemRel := roMemRel_of_regionSplit witness_goodPair.toValidPair witness_roMem_rel
      (fun r hr => by
      left
      have : r = 0 := by simp [testRoCfg, RelocCfg.numRegions] at hr; omega
      subst this
      intro off hoff
      have hoff8 : off < 8 := hoff
      have h1 := get?_At_idx (u64ToLeBytes 0x8000_0000_0000_0000#64) 0x1000_0000#64 off
        (by omega) (by decide)
      change (witnessRo1.mem.get? (0x1000_0000#64 + BitVec.ofNat 64 off)).isSome = true
      rw [show witnessRo1.mem.get? (0x1000_0000#64 + BitVec.ofNat 64 off) =
          (u64ToLeBytes 0x8000_0000_0000_0000#64)[off]? from h1,
        List.getElem?_eq_getElem (by simp [u64ToLeBytes]; omega)]
      rfl)
    fnAddrAgree := fun sym as bs sig hsig p₁ p₂ hp1 hp2 => by
      exact ⟨hp1, hp2, hsig, hsig⟩
    symOfAddrAgree₁ := fun f p₁ hp1 => witnessCode1.fnOfAddr_of_fnAddr f p₁ hp1
    symOfAddrAgree₂ := fun f p₂ hp2 => witnessCode2.fnOfAddr_of_fnAddr f p₂ hp2
    codeSigAgree := fun f as bs sig hsig => by
      dsimp only [witnessRho1, witnessCode1, witnessFnSigs, Module.fnSigLookupOf] at hsig
      cases hfn : goodMod.fns.find? (·.name == f) <;> cases hlk : goodTbl.lookup f <;>
        simp [hfn, hlk] at hsig
      exact congrArg some hsig.2.2
  }

private theorem bv64_ofNat_toNat {a : Nat} (ha : a < 2 ^ 64) :
    (BitVec.ofNat 64 a).toNat = a := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt ha

private theorem bv64_add_toNat {a b : Nat} (hab : a + b < 2 ^ 64) :
    (BitVec.ofNat 64 a + BitVec.ofNat 64 b).toNat = a + b := by
  rw [BitVec.toNat_add, bv64_ofNat_toNat (by omega), bv64_ofNat_toNat (by omega),
    Nat.mod_eq_of_lt hab]

private theorem bv64_add3_toNat {a b c : Nat} (habc : a + b + c < 2 ^ 64) :
    ((BitVec.ofNat 64 a + BitVec.ofNat 64 b) + BitVec.ofNat 64 c).toNat = a + b + c := by
  rw [BitVec.toNat_add, bv64_add_toNat (by omega), bv64_ofNat_toNat (by omega),
    Nat.mod_eq_of_lt habc]

private theorem goodMod_relocCheckRo_pushStack :
    goodMod.relocCheckRo testRoCfg.pushStack goodTbl (fun _ => Trie.empty) = true := by
  decide

private theorem witness_not_inReg1 (a : Nat) (h1 : witnessSpLo1 ≤ a) (h2 : a < defaultGuestSp) :
    ¬ inRegion witnessRho1 0 (BitVec.ofNat 64 a) := by
  rintro ⟨off, hoff, heq⟩
  simp [witnessRho1] at hoff heq
  dsimp only [witnessSpLo1, defaultGuestSp] at h1 h2
  have h := congrArg BitVec.toNat heq
  rw [bv64_add_toNat (by omega), bv64_ofNat_toNat (by omega)] at h
  omega

private theorem witness_not_inReg2 (a : Nat) (h1 : witnessSpLo2 ≤ a) (h2 : a < witnessSp2) :
    ¬ inRegion witnessRho2 0 (BitVec.ofNat 64 a) := by
  rintro ⟨off, hoff, heq⟩
  simp [witnessRho2] at hoff heq
  dsimp only [witnessSpLo2, witnessSp2] at h1 h2
  have h := congrArg BitVec.toNat heq
  rw [bv64_add_toNat (by omega), bv64_ofNat_toNat (by omega)] at h
  omega

theorem witness_stackArena :
    StackArena testRoCfg.cfg witnessRho1 witnessRho2 witnessRo1 witnessRo2
      witnessSpLo1 defaultGuestSp witnessSpLo2 witnessSp2 := by
  refine {
    lo₁_pos := by simp [witnessSpLo1]
    lo₂_pos := by simp [witnessSpLo2]
    lo₁_le := by simp [witnessSpLo1, defaultGuestSp]
    lo₂_le := by simp [witnessSpLo2, witnessSp2]
    align₁ := by exact ⟨0x7FFF_0000_000, rfl⟩
    align₂ := by exact ⟨0x7FFD_0000_000, rfl⟩
    fits₁ := by simp [defaultGuestSp, relocSlack]
    fits₂ := by simp [witnessSp2, relocSlack]
    total₁ := by
      simp [totalRegionSize, testRoCfg, RelocCfg.numRegions, witnessRho1, witnessSpLo1,
        defaultGuestSp, relocMaxTotalSize]
    total₂ := by
      simp [totalRegionSize, testRoCfg, RelocCfg.numRegions, witnessRho2, witnessSpLo2,
        witnessSp2, relocMaxTotalSize]
    headroom₁ := by
      simp [totalRegionSize, testRoCfg, RelocCfg.numRegions, witnessRho1, defaultGuestSp]
    headroom₂ := by
      simp [totalRegionSize, testRoCfg, RelocCfg.numRegions, witnessRho2, witnessSp2]
    disjReg₁ := fun r hr a h1 h2 => by
      have : r = 0 := by simp [testRoCfg, RelocCfg.numRegions] at hr; omega
      subst this; exact witness_not_inReg1 a h1 h2
    disjReg₂ := fun r hr a h1 h2 => by
      have : r = 0 := by simp [testRoCfg, RelocCfg.numRegions] at hr; omega
      subst this; exact witness_not_inReg2 a h1 h2
    disjRo₁ := fun a h1 h2 => by
      rw [Std.ExtHashMap.get?_eq_getElem?]
      apply Std.ExtHashMap.getElem?_eq_none
      intro hmem
      obtain ⟨i, hi, heq⟩ := (mem_At_iff _ 0x1000_0000#64 _).mp hmem
      simp [u64ToLeBytes] at hi
      exact witness_not_inReg1 a h1 h2 ⟨i, hi, heq⟩
    disjRo₂ := fun a h1 h2 => by
      rw [Std.ExtHashMap.get?_eq_getElem?]
      apply Std.ExtHashMap.getElem?_eq_none
      intro hmem
      obtain ⟨i, hi, heq⟩ := (mem_At_iff _ 0x2000_0000#64 _).mp hmem
      simp [u64ToLeBytes] at hi
      exact witness_not_inReg2 a h1 h2 ⟨i, hi, heq⟩
    disjCross := ⟨
      fun a h1 h2 ⟨h3, h4⟩ => by
        dsimp only [witnessSpLo1, defaultGuestSp, witnessSpLo2, witnessSp2] at h1 h2 h3 h4; omega,
      fun r hr a h1 h2 ⟨off, hoff, heq⟩ => by
        have : r = 0 := by simp [testRoCfg, RelocCfg.numRegions] at hr; omega
        subst this; simp [witnessRho2] at hoff heq
        dsimp only [witnessSpLo1, defaultGuestSp] at h1 h2
        have h := congrArg BitVec.toNat heq
        rw [bv64_add_toNat (by omega), bv64_ofNat_toNat (by omega)] at h; omega,
      fun r hr a h1 h2 ⟨off, hoff, heq⟩ => by
        have : r = 0 := by simp [testRoCfg, RelocCfg.numRegions] at hr; omega
        subst this; simp [witnessRho1] at hoff heq
        dsimp only [witnessSpLo2, witnessSp2] at h1 h2
        have h := congrArg BitVec.toNat heq
        rw [bv64_add_toNat (by omega), bv64_ofNat_toNat (by omega)] at h; omega,
      fun _ p ⟨r₁, hr₁, off₁, hoff₁, hp₁⟩ ⟨r₂, hr₂, off₂, hoff₂, hp₂⟩ => by
        simp [testRoCfg, RelocCfg.numRegions] at hr₁ hr₂
        subst hr₁; subst hr₂
        simp [witnessRho1, witnessRho2] at hoff₁ hoff₂ hp₁ hp₂
        have h : (0x1000_0000#64 + BitVec.ofNat 64 off₁).toNat =
            (0x2000_0000#64 + BitVec.ofNat 64 off₂).toNat := by rw [← hp₁, ← hp₂]
        rw [bv64_add_toNat (by omega), bv64_add_toNat (by omega)] at h; omega⟩
    shiftStkReg := ⟨
      fun r hr a h1 h2 => by
        have : r = 0 := by simp [testRoCfg, RelocCfg.numRegions] at hr; omega
        subst this
        have hd0 : witnessRho1.delta witnessRho2 0 = 0x1000_0000#64 := by decide
        rw [hd0]
        dsimp only [witnessSpLo1, defaultGuestSp] at h1 h2
        refine ⟨?_, fun r₂ hr₂ ⟨off, hoff, heq⟩ => ?_⟩
        · rintro ⟨b, hb1, hb2, heq⟩
          dsimp only [witnessSpLo2, witnessSp2] at hb1 hb2
          have h := congrArg BitVec.toNat heq
          rw [bv64_add_toNat (by omega), bv64_ofNat_toNat (by omega)] at h; omega
        · have : r₂ = 0 := by simp [testRoCfg, RelocCfg.numRegions] at hr₂; omega
          subst this; simp [witnessRho2] at hoff heq
          have h := congrArg BitVec.toNat heq
          rw [bv64_add_toNat (by omega), bv64_add_toNat (by omega)] at h; omega,
      fun r hr r₁ hr₁ p ⟨off, hoff, hp⟩ => by
        simp [testRoCfg, RelocCfg.numRegions] at hr hr₁
        subst hr; subst hr₁
        have hd0 : witnessRho1.delta witnessRho2 0 = 0x1000_0000#64 := by decide
        rw [hd0]
        simp [witnessRho1] at hoff hp; subst hp
        rintro ⟨b, hb1, hb2, heq⟩
        dsimp only [witnessSpLo2, witnessSp2] at hb1 hb2
        have h := congrArg BitVec.toNat heq
        rw [bv64_add3_toNat (by omega), bv64_ofNat_toNat (by omega)] at h; omega,
      fun r₁ hr₁ p ⟨off, hoff, hp⟩ => by
        have : r₁ = 0 := by simp [testRoCfg, RelocCfg.numRegions] at hr₁; omega
        subst this; simp [witnessRho1] at hoff hp; subst hp
        have hds : BitVec.ofNat 64 witnessSp2 - BitVec.ofNat 64 defaultGuestSp =
            0xFFFF_FFFE_0000_0000#64 := by decide
        rw [hds]
        refine ⟨?_, fun r₂ hr₂ ⟨off₂, hoff₂, heq⟩ => ?_⟩
        · rintro ⟨b, hb1, hb2, heq⟩
          dsimp only [witnessSpLo2, witnessSp2] at hb1 hb2
          have h := congrArg BitVec.toNat heq
          rw [bv64_add3_toNat (by omega), bv64_ofNat_toNat (by omega)] at h; omega
        · have : r₂ = 0 := by simp [testRoCfg, RelocCfg.numRegions] at hr₂; omega
          subst this; simp [witnessRho2] at hoff₂ heq
          have h := congrArg BitVec.toNat heq
          rw [bv64_add3_toNat (by omega), bv64_add_toNat (by omega)] at h; omega⟩
  }

theorem witness_stackAllocStepOk :
    StackAllocStepOk testRoCfg goodTbl.lookup witnessFnSigs goodMod
      witnessRho1 witnessRho2 witnessRo1 witnessRo2 witnessCm1 witnessCm2
      witnessSpLo1 defaultGuestSp witnessSpLo2 witnessSp2 :=
  StackAllocStepOk.ofStackArena witness_goodPair witness_roCodeRel
    (fun r hr sd hsd q => by
      have : r = 0 := by simp [testRoCfg, RelocCfg.numRegions] at hr; omega
      subst this
      simp [testRoCfg, RelocCfg.struct?, RelocCfg.regionSpec, listGet?] at hsd
      subst hsd
      by_cases hq : q = 0
      · subst hq; decide
      · have hne : vtableStruct.slotKind q = .scal := by
          unfold StructDesc.slotKind vtableStruct
          split
          · next h => simp only at h; omega
          · rfl
        rw [hne]; rfl)
    (Module.relocCheckRo_calleeChecked goodMod_relocCheckRo_pushStack)
    witness_stackArena

/-- Concrete non-vacuity witness proving `GoodPair`, `RoCodeRel` (with a live `.codePtr` slot in
`.rodata`), and `StackAllocStepOk` (at `defaultGuestSp`) are jointly satisfiable on distinct
relocated placements (`P0-1` & `P0-2`). -/
theorem relocLockstepRo_nonvacuous_witness :
    ∃ (ρ₁ ρ₂ : Placement) (ro₁ ro₂ : RoState) (cm₁ cm₂ : RoCodeMap)
      (spLo₁ spLo₂ sp₂ : Nat),
      ρ₁.base 0 ≠ ρ₂.base 0 ∧
      ρ₁.fnAddr "inc10" ≠ ρ₂.fnAddr "inc10" ∧
      GoodPair testRoCfg.cfg ρ₁ ρ₂ ∧
      RoCodeRel testRoCfg goodTbl.lookup witnessFnSigs ρ₁ ρ₂ ro₁ ro₂ cm₁ cm₂ ∧
      StackAllocStepOk testRoCfg goodTbl.lookup witnessFnSigs goodMod
        ρ₁ ρ₂ ro₁ ro₂ cm₁ cm₂ spLo₁ defaultGuestSp spLo₂ sp₂ :=
  ⟨witnessRho1, witnessRho2, witnessRo1, witnessRo2, witnessCm1, witnessCm2,
    witnessSpLo1, witnessSpLo2, witnessSp2,
    by decide, by decide,
    witness_goodPair, witness_roCodeRel, witness_stackAllocStepOk⟩

private theorem empty_memRel :
    MemRel testRoCfg.cfg witnessRho1 witnessRho2 (∅ : Mem 64) (∅ : Mem 64) where
  dom₁ _ h := by simp [Std.ExtHashMap.get?_eq_getElem?] at h
  dom₂ _ h := by simp [Std.ExtHashMap.get?_eq_getElem?] at h
  mappedEq _ _ _ _ := by simp [Std.ExtHashMap.get?_eq_getElem?]
  scalarBytes _ _ _ _ _ := by simp [Std.ExtHashMap.get?_eq_getElem?]
  ptrSlots _ _ _ _ _ _ _ _ hl₁ _ := by
    obtain ⟨bs, hbs⟩ := loadVal_some_loadBytes hl₁
    obtain ⟨hlen, hget⟩ := loadBytes_eq_some_iff.mp hbs
    have h0 := hget 0 (by decide)
    simp [Std.ExtHashMap.get?_eq_getElem?] at h0
    rw [h0] at hlen; cases hlen
  fieldRanges₁ r hr sd hsd fr hfr := by
    have : r = 0 := by simp [testRoCfg, RelocCfg.numRegions] at hr; omega
    subst this; simp [testRoCfg, RelocCfg.struct?, RelocCfg.regionSpec, listGet?] at hsd
    subst hsd; cases hfr
  fieldRanges₂ r hr sd hsd fr hfr := by
    have : r = 0 := by simp [testRoCfg, RelocCfg.numRegions] at hr; omega
    subst this; simp [testRoCfg, RelocCfg.struct?, RelocCfg.regionSpec, listGet?] at hsd
    subst hsd; cases hfr

private theorem empty_inter_ro (roMem : Mem 64) : (∅ : Mem 64).inter roMem = ∅ := by
  apply Std.ExtHashMap.eq_empty_iff_forall_not_mem.mpr
  intro a ha
  rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at ha
  exact Std.ExtHashMap.not_mem_empty ha.1

private theorem reify_inc10 :
    reifyFunc inc10Body =
      .let_ (op2 (.add i64) (.var 0) (.imm 10#64)) (.ret (.var 0, ())) := rfl

private theorem reify_roVtableCall :
    reifyFunc roVtableCallBody =
      .roAddr "k_vtable"
        (.load i64 (.var 0)
          (.callInd (as := [i64]) (.var 0) [i64] (.var 2, ())
            (.ret (.var 0, ())))) := rfl

private theorem reify_stackAllocFnPtr :
    reifyFunc stackAllocFnPtrBody =
      .stackalloc 8 8 [i64]
        (.store (t := i64) (.var 1) (.var 0)
          (.load i64 (.var 0)
            (.fnAddr "inc10"
              (.callInd (as := [i64]) (.var 0) [i64] (.var 1, ())
                (.jump (ts := [i64]) 0 (.var 0, ()))))))
        (.ret (.var 0, ())) := rfl

private theorem interp_inc10 (ro : RoState) (cm : RoCodeMap) (sp : Nat) (x : BitVec 64)
    (m : Mem 64) :
    interpCoreRo goodMod ro cm sp 2 none [] [⟨i64, x⟩] (reifyFunc inc10Body) m =
      .ok (x + 10#64, ()) m := by
  rw [reify_inc10, interpCoreRo]
  have hop : evalOp [⟨i64, x⟩] (op2 (.add i64) (.var 0) (.imm 10#64)) =
      some (x + 10#64, ()) := rfl
  rw [hop]; dsimp only [pushTup]
  rw [interpCoreRo]; rfl

private theorem bounds_inc10 (ro : RoState) (cm : RoCodeMap) (spLo₁ sp₁ spLo₂ sp₂ : Nat)
    (x : BitVec 64) (m : Mem 64) (allowStk : Bool) :
    CoreStackBounds goodMod ro cm spLo₁ sp₁ spLo₂ sp₂ 2 none [] [⟨i64, x⟩]
      (reifyFunc inc10Body) m allowStk := by
  rw [reify_inc10, CoreStackBounds]
  have hop : evalOp [⟨i64, x⟩] (op2 (.add i64) (.var 0) (.imm 10#64)) =
      some (x + 10#64, ()) := rfl
  rw [hop]; dsimp only [pushTup]
  rw [CoreStackBounds]; trivial

private theorem roVtableCall_eval1 (x : BitVec 64) :
    interpFuncRoFull goodMod witnessRo1 witnessCm1 5 roVtableCallFn.body (x, ()) ∅
      defaultGuestSp = .ok (x + 10#64, ()) ∅ := by
  have hroEq : roLoadMem witnessRo1.mem ∅ = witnessRo1.mem := by
    unfold roLoadMem
    apply Std.ExtHashMap.ext_getElem?; intro k
    rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union, Std.ExtHashMap.getElem?_empty,
      Option.none_or]
  have hld : loadVal (roLoadMem witnessRo1.mem ∅) i64 0x1000_0000#64 =
      some 0x8000_0000_0000_0000#64 := by rw [hroEq]; exact witness_loadVal_ro1
  dsimp only [interpFuncRoFull, interpFlatRoFull, roVtableCallFn, pushTup]
  rw [reify_roVtableCall]
  rw [interpCoreRo, show witnessRo1.addr "k_vtable" = some 0x1000_0000#64 by decide]; dsimp only
  rw [interpCoreRo]; simp only [evalArg, lookupV, listGet?, castTy, ↓reduceDIte, hld]
  rw [interpCoreRo]
  have hfn : lookupFn goodMod "inc10" [i64] [i64] = some inc10Body := rfl
  simp only [evalArg, evalArgs, lookupV, listGet?, castTy, ↓reduceDIte, Bind.bind, Option.bind,
    pushTup]
  rw [show witnessCm1.symOfAddr 0x8000_0000_0000_0000#64 = some "inc10" by decide]; dsimp only
  rw [hfn]; dsimp only
  rw [interp_inc10]; dsimp only [pushTup]
  rw [interpCoreRo]; rfl

private theorem roVtableCall_eval2 (x : BitVec 64) :
    interpFuncRoFull goodMod witnessRo2 witnessCm2 5 roVtableCallFn.body (x, ()) ∅
      witnessSp2 = .ok (x + 10#64, ()) ∅ := by
  have hroEq : roLoadMem witnessRo2.mem ∅ = witnessRo2.mem := by
    unfold roLoadMem
    apply Std.ExtHashMap.ext_getElem?; intro k
    rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union, Std.ExtHashMap.getElem?_empty,
      Option.none_or]
  have hld : loadVal (roLoadMem witnessRo2.mem ∅) i64 0x2000_0000#64 =
      some 0x8000_0000_0000_1000#64 := by rw [hroEq]; exact witness_loadVal_ro2
  dsimp only [interpFuncRoFull, interpFlatRoFull, roVtableCallFn, pushTup]
  rw [reify_roVtableCall]
  rw [interpCoreRo, show witnessRo2.addr "k_vtable" = some 0x2000_0000#64 by decide]; dsimp only
  rw [interpCoreRo]; simp only [evalArg, lookupV, listGet?, castTy, ↓reduceDIte, hld]
  rw [interpCoreRo]
  have hfn : lookupFn goodMod "inc10" [i64] [i64] = some inc10Body := rfl
  simp only [evalArg, evalArgs, lookupV, listGet?, castTy, ↓reduceDIte, Bind.bind, Option.bind,
    pushTup]
  rw [show witnessCm2.symOfAddr 0x8000_0000_0000_1000#64 = some "inc10" by decide]; dsimp only
  rw [hfn]; dsimp only
  rw [interp_inc10]; dsimp only [pushTup]
  rw [interpCoreRo]; rfl

/-- Concrete end-to-end instantiation of `Fn.detOutcomeRo_reloc_goodPair` on `roVtableCallFn`
loading a relocated `.codePtr` from `.rodata` `k_vtable` and invoking `inc10` via `.callInd`. -/
theorem roVtableCall_detOutcomeRo_concrete (x : BitVec 64) :
    detOutcomeRo goodMod witnessRo1 witnessCm1 roVtableCallFn (x, ()) ∅ defaultGuestSp =
      ((x + 10#64, ()), ∅) ∧
    detOutcomeRo goodMod witnessRo2 witnessCm2 roVtableCallFn (x, ()) ∅ witnessSp2 =
      ((x + 10#64, ()), ∅) := by
  have h1 := roVtableCall_eval1 x
  have h2 := roVtableCall_eval2 x
  have hbounds : FnStackBounds goodMod witnessRo1 witnessCm1
      witnessSpLo1 defaultGuestSp witnessSpLo2 witnessSp2 5 roVtableCallFn (x, ()) ∅ true := by
    have hroEq : roLoadMem witnessRo1.mem ∅ = witnessRo1.mem := by
      unfold roLoadMem
      apply Std.ExtHashMap.ext_getElem?; intro k
      rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union, Std.ExtHashMap.getElem?_empty,
        Option.none_or]
    have hld : loadVal (roLoadMem witnessRo1.mem ∅) i64 0x1000_0000#64 =
        some 0x8000_0000_0000_0000#64 := by rw [hroEq]; exact witness_loadVal_ro1
    dsimp only [FnStackBounds, roVtableCallFn, pushTup]
    rw [reify_roVtableCall]
    rw [CoreStackBounds, show witnessRo1.addr "k_vtable" = some 0x1000_0000#64 by decide]
    dsimp only
    rw [CoreStackBounds]; simp only [evalArg, lookupV, listGet?, castTy, ↓reduceDIte, hld]
    rw [CoreStackBounds]
    have hfn : lookupFn goodMod "inc10" [i64] [i64] = some inc10Body := rfl
    simp only [evalArg, evalArgs, lookupV, listGet?, castTy, ↓reduceDIte, Bind.bind, Option.bind,
      pushTup]
    rw [show witnessCm1.symOfAddr 0x8000_0000_0000_0000#64 = some "inc10" by decide]; dsimp only
    rw [hfn]; dsimp only
    rw [interp_inc10]; dsimp only [pushTup]
    refine ⟨bounds_inc10 _ _ _ _ _ _ _ _ _, ?_⟩
    rw [CoreStackBounds]; trivial
  obtain ⟨r₂, m₂', h2', hd1, hd2, _, _, _, _⟩ :=
    Fn.detOutcomeRo_reloc_goodPair roVtableCall_lockstep witness_goodPair witness_roCodeRel
      (fun _ => witness_stackAllocStepOk) (fuel := 5)
      (args₁ := (x, ())) (args₂ := (x, ())) (m₁ := ∅) (m₂ := ∅)
      ⟨⟨rfl, trivial⟩, trivial⟩ empty_memRel
      (empty_inter_ro _) (empty_inter_ro _) hbounds h1
      (by rw [h2]; intro h; cases h) (by rw [h2]; intro h; cases h)
  rw [h2] at h2'
  cases h2'
  exact ⟨hd1, hd2⟩

private theorem memRangeFree_empty (p : BitVec 64) : ∀ n : Nat, memRangeFree ∅ p n = true
  | 0 => rfl
  | n + 1 => by simp [memRangeFree, memRangeFree_empty p n]

private theorem memRangeFree_witnessRo1_stk :
    memRangeFree witnessRo1.mem (BitVec.ofNat 64 0x7FFE_FFFF_FFF0) 8 = true := by
  have hnot : ∀ i < 8, BitVec.ofNat 64 0x7FFE_FFFF_FFF0 + BitVec.ofNat 64 i ∉ witnessRo1.mem := by
    intro i hi hmem
    obtain ⟨j, hj, heq⟩ := (mem_At_iff _ 0x1000_0000#64 _).mp hmem
    simp [u64ToLeBytes] at hj
    have h := congrArg BitVec.toNat heq
    rw [bv64_add_toNat (by omega), bv64_add_toNat (by omega)] at h; omega
  have hgo : ∀ k ≤ 8, memRangeFree witnessRo1.mem (BitVec.ofNat 64 0x7FFE_FFFF_FFF0) k = true := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      unfold memRangeFree
      have hnc : witnessRo1.mem.contains (BitVec.ofNat 64 0x7FFE_FFFF_FFF0 + BitVec.ofNat 64 k) =
          false := by
        cases hc : witnessRo1.mem.contains _ with
        | false => rfl
        | true =>
          exact absurd (Std.ExtHashMap.mem_iff_contains.mpr hc) (hnot k (by omega))
      rw [hnc, ih (by omega)]; rfl
  exact hgo 8 (Nat.le_refl _)

private theorem memRangeFree_witnessRo2_stk :
    memRangeFree witnessRo2.mem (BitVec.ofNat 64 0x7FFC_FFFF_FFF0) 8 = true := by
  have hnot : ∀ i < 8, BitVec.ofNat 64 0x7FFC_FFFF_FFF0 + BitVec.ofNat 64 i ∉ witnessRo2.mem := by
    intro i hi hmem
    obtain ⟨j, hj, heq⟩ := (mem_At_iff _ 0x2000_0000#64 _).mp hmem
    simp [u64ToLeBytes] at hj
    have h := congrArg BitVec.toNat heq
    rw [bv64_add_toNat (by omega), bv64_add_toNat (by omega)] at h; omega
  have hgo : ∀ k ≤ 8, memRangeFree witnessRo2.mem (BitVec.ofNat 64 0x7FFC_FFFF_FFF0) k = true := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      unfold memRangeFree
      have hnc : witnessRo2.mem.contains (BitVec.ofNat 64 0x7FFC_FFFF_FFF0 + BitVec.ofNat 64 k) =
          false := by
        cases hc : witnessRo2.mem.contains _ with
        | false => rfl
        | true =>
          exact absurd (Std.ExtHashMap.mem_iff_contains.mpr hc) (hnot k (by omega))
      rw [hnc, ih (by omega)]; rfl
  exact hgo 8 (Nat.le_refl _)

private theorem stackAlloc_mem_steps (roMem : Mem 64) (p x : BitVec 64) :
    let m0 : Mem 64 := (∅ : Mem 64).union ((List.replicate 8 (0 : UInt8)).At p)
    m0.loadInt p 8 = some 0 ∧
    loadVal (roLoadMem roMem (storeMem m0 i64 p x)) i64 p = some x ∧
    freeMemRange (storeMem m0 i64 p x) p 8 = ∅ := by
  intro m0
  have hm0 : m0 = (List.replicate 8 (0 : UInt8)).At p := by
    apply Std.ExtHashMap.ext_getElem?; intro k
    dsimp only [m0]
    rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union, Std.ExtHashMap.getElem?_empty]
    cases ((List.replicate 8 (0 : UInt8)).At p)[k]? <;> rfl
  have hli : m0.loadInt p 8 = some 0 := by
    rw [hm0, mem_loadInt_def]
    have hbs : Mem.loadBytes ((List.replicate 8 (0 : UInt8)).At p) p 8 =
        some (List.replicate 8 (0 : UInt8)) := by
      rw [loadBytes_eq_some_iff]
      refine ⟨rfl, fun i hi => ?_⟩
      exact get?_At_idx _ p i (by omega) (by decide)
    rw [hbs]; rfl
  have hld : loadVal (roLoadMem roMem (storeMem m0 i64 p x)) i64 p = some x := by
    have hself := loadVal_storeMem_self_i64 (m := m0) (a := p) (v := x)
    obtain ⟨bs, hbs⟩ := loadVal_some_loadBytes hself
    have hbs' : (roLoadMem roMem (storeMem m0 i64 p x)).loadBytes p 8 = some bs := by
      rw [loadBytes_eq_some_iff] at hbs ⊢
      refine ⟨hbs.1, fun i hi => ?_⟩
      have hi_eq := hbs.2 i hi
      unfold roLoadMem
      rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.union_eq,
        Std.ExtHashMap.getElem?_union, ← Std.ExtHashMap.get?_eq_getElem?, hi_eq,
        List.getElem?_eq_getElem (hbs.1 ▸ hi)]
      rfl
    have hlv := loadVal_i64_of_loadBytes hbs'
    have hlv0 := loadVal_i64_of_loadBytes hbs
    rw [hself, Option.some.injEq] at hlv0
    rw [hlv, hlv0]
  have hfree : freeMemRange (storeMem m0 i64 p x) p 8 = ∅ := by
    apply Std.ExtHashMap.ext_getElem?; intro k
    rw [← Std.ExtHashMap.get?_eq_getElem?, get?_freeMemRange_eq, Std.ExtHashMap.getElem?_empty]
    by_cases hex : ∃ i < 8, k = p + BitVec.ofNat 64 i
    · simp only [hex, ↓reduceIte]
    · simp only [hex, ↓reduceIte]
      rw [storeMem_get? (by decide), hm0]
      have hnot0 : ((List.replicate 8 (0 : UInt8)).At p).get? k = none := by
        rw [Std.ExtHashMap.get?_eq_getElem?]
        apply Std.ExtHashMap.getElem?_eq_none
        intro hm; obtain ⟨i, hi, rfl⟩ := (mem_At_iff _ p k).mp hm
        rw [List.length_replicate] at hi; exact hex ⟨i, hi, rfl⟩
      have hge8 : (k - p).toNat ≥ 8 := by
        by_cases hlt : (k - p).toNat < 8
        · exfalso; apply hex
          refine ⟨(k - p).toNat, hlt, ?_⟩
          have hbv : BitVec.ofNat 64 (k - p).toNat = k - p :=
            BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt (BitVec.isLt _))
          rw [hbv, BitVec.add_comm, BitVec.sub_add_cancel]
        · omega
      have hnone : (Int.toBytes i64.bytes ((toBits i64 x).setWidth (8 * i64.bytes)).toInt)[
          (k - p).toNat]? = none :=
        List.getElem?_eq_none (by rw [Int.toBytes_length]; exact hge8)
      rw [hnone, hnot0]; rfl
  exact ⟨hli, hld, hfree⟩

private theorem stackAllocFnPtr_eval1 (x : BitVec 64) :
    interpFuncRoFull goodMod witnessRo1 witnessCm1 7 stackAllocFnPtrFn.body (x, ()) ∅
      defaultGuestSp = .ok (x + 10#64, ()) ∅ := by
  let p1 := BitVec.ofNat 64 0x7FFE_FFFF_FFF0
  have ⟨hli, hld, hfree⟩ := stackAlloc_mem_steps witnessRo1.mem p1 x
  have hsp : nextGuestSp defaultGuestSp 8 = some (0x7FFE_FFFF_FFF0, p1) := by decide
  have hfr : (memRangeFree ∅ p1 8 && memRangeFree witnessRo1.mem p1 8) = true := by
    rw [memRangeFree_empty, memRangeFree_witnessRo1_stk]; rfl
  let m1 := storeMem ((∅ : Mem 64).union ((List.replicate 8 (0 : UInt8)).At p1)) i64 p1 x
  have hfn : lookupFn goodMod "inc10" [i64] [i64] = some inc10Body := rfl
  dsimp only [interpFuncRoFull, interpFlatRoFull, stackAllocFnPtrFn, pushTup]
  rw [reify_stackAllocFnPtr, interpCoreRo]
  rw [show checkStackAllocOk 8 8 = true by decide]
  simp only [↓reduceIte, hsp, hfr]
  have hbody : interpCoreRo (rs := [i64]) goodMod witnessRo1 witnessCm1 0x7FFE_FFFF_FFF0 6
      (some [i64]) [] [⟨i64, p1⟩, ⟨i64, x⟩]
      (TFlat.store (t := i64) (.var 1) (.var 0) <|
        TFlat.load i64 (.var 0) <|
        TFlat.fnAddr "inc10" <|
        TFlat.callInd (as := [i64]) (.var 0) [i64] (.var 1, ()) <|
        TFlat.jump (ts := [i64]) 0 (.var 0, ()))
      ((∅ : Mem 64).union ((List.replicate 8 (0 : UInt8)).At p1)) =
      .done [i64] (x + 10#64, ()) m1 := by
    rw [interpCoreRo]
    simp only [evalArg, lookupV, listGet?, castTy, ↓reduceDIte, show i64.bytes = 8 from rfl, hli]
    rw [interpCoreRo]; simp only [evalArg, lookupV, listGet?, castTy, ↓reduceDIte, hld]
    rw [interpCoreRo, show witnessCm1.addrOfSym "inc10" = some 0x8000_0000_0000_0000#64 by decide]
    dsimp only
    rw [interpCoreRo]
    simp only [evalArg, evalArgs, lookupV, listGet?, castTy, ↓reduceDIte, Bind.bind, Option.bind,
      pushTup]
    rw [show witnessCm1.symOfAddr 0x8000_0000_0000_0000#64 = some "inc10" by decide]; dsimp only
    rw [hfn]; dsimp only
    rw [interp_inc10]; dsimp only [pushTup]
    rw [interpCoreRo]; rfl
  rw [hbody]; dsimp only [listTyDecEq, pushTup]; rw [hfree]
  rw [interpCoreRo]; rfl

private theorem stackAllocFnPtr_eval2 (x : BitVec 64) :
    interpFuncRoFull goodMod witnessRo2 witnessCm2 7 stackAllocFnPtrFn.body (x, ()) ∅
      witnessSp2 = .ok (x + 10#64, ()) ∅ := by
  let p2 := BitVec.ofNat 64 0x7FFC_FFFF_FFF0
  have ⟨hli, hld, hfree⟩ := stackAlloc_mem_steps witnessRo2.mem p2 x
  have hsp : nextGuestSp witnessSp2 8 = some (0x7FFC_FFFF_FFF0, p2) := by decide
  have hfr : (memRangeFree ∅ p2 8 && memRangeFree witnessRo2.mem p2 8) = true := by
    rw [memRangeFree_empty, memRangeFree_witnessRo2_stk]; rfl
  let m2 := storeMem ((∅ : Mem 64).union ((List.replicate 8 (0 : UInt8)).At p2)) i64 p2 x
  have hfn : lookupFn goodMod "inc10" [i64] [i64] = some inc10Body := rfl
  dsimp only [interpFuncRoFull, interpFlatRoFull, stackAllocFnPtrFn, pushTup]
  rw [reify_stackAllocFnPtr, interpCoreRo]
  rw [show checkStackAllocOk 8 8 = true by decide]
  simp only [↓reduceIte, hsp, hfr]
  have hbody : interpCoreRo (rs := [i64]) goodMod witnessRo2 witnessCm2 0x7FFC_FFFF_FFF0 6
      (some [i64]) [] [⟨i64, p2⟩, ⟨i64, x⟩]
      (TFlat.store (t := i64) (.var 1) (.var 0) <|
        TFlat.load i64 (.var 0) <|
        TFlat.fnAddr "inc10" <|
        TFlat.callInd (as := [i64]) (.var 0) [i64] (.var 1, ()) <|
        TFlat.jump (ts := [i64]) 0 (.var 0, ()))
      ((∅ : Mem 64).union ((List.replicate 8 (0 : UInt8)).At p2)) =
      .done [i64] (x + 10#64, ()) m2 := by
    rw [interpCoreRo]
    simp only [evalArg, lookupV, listGet?, castTy, ↓reduceDIte, show i64.bytes = 8 from rfl, hli]
    rw [interpCoreRo]; simp only [evalArg, lookupV, listGet?, castTy, ↓reduceDIte, hld]
    rw [interpCoreRo, show witnessCm2.addrOfSym "inc10" = some 0x8000_0000_0000_1000#64 by decide]
    dsimp only
    rw [interpCoreRo]
    simp only [evalArg, evalArgs, lookupV, listGet?, castTy, ↓reduceDIte, Bind.bind, Option.bind,
      pushTup]
    rw [show witnessCm2.symOfAddr 0x8000_0000_0000_1000#64 = some "inc10" by decide]; dsimp only
    rw [hfn]; dsimp only
    rw [interp_inc10]; dsimp only [pushTup]
    rw [interpCoreRo]; rfl
  rw [hbody]; dsimp only [listTyDecEq, pushTup]; rw [hfree]
  rw [interpCoreRo]; rfl

/-- Concrete end-to-end instantiation of `Fn.detOutcomeRo_reloc_goodPair` on `stackAllocFnPtrFn`
executing `.stackalloc 8 8` at `defaultGuestSp` vs relocated `witnessSp2`, plus
`.fnAddr`/`.callInd`. -/
theorem stackAllocFnPtr_detOutcomeRo_concrete (x : BitVec 64) :
    detOutcomeRo goodMod witnessRo1 witnessCm1 stackAllocFnPtrFn (x, ()) ∅ defaultGuestSp =
      ((x + 10#64, ()), ∅) ∧
    detOutcomeRo goodMod witnessRo2 witnessCm2 stackAllocFnPtrFn (x, ()) ∅ witnessSp2 =
      ((x + 10#64, ()), ∅) := by
  have h1 := stackAllocFnPtr_eval1 x
  have h2 := stackAllocFnPtr_eval2 x
  have hbounds : FnStackBounds goodMod witnessRo1 witnessCm1
      witnessSpLo1 defaultGuestSp witnessSpLo2 witnessSp2 7 stackAllocFnPtrFn (x, ()) ∅ true := by
    let p1 := BitVec.ofNat 64 0x7FFE_FFFF_FFF0
    have ⟨hli, hld, hfree⟩ := stackAlloc_mem_steps witnessRo1.mem p1 x
    have hsp1 : nextGuestSp defaultGuestSp 8 = some (0x7FFE_FFFF_FFF0, p1) := by decide
    have hsp2 : nextGuestSp witnessSp2 8 =
        some (0x7FFC_FFFF_FFF0, BitVec.ofNat 64 0x7FFC_FFFF_FFF0) := by decide
    have hfr : (memRangeFree ∅ p1 8 && memRangeFree witnessRo1.mem p1 8) = true := by
      rw [memRangeFree_empty, memRangeFree_witnessRo1_stk]; rfl
    let m1 := storeMem ((∅ : Mem 64).union ((List.replicate 8 (0 : UInt8)).At p1)) i64 p1 x
    have hfn : lookupFn goodMod "inc10" [i64] [i64] = some inc10Body := rfl
    have hbody : interpCoreRo (rs := [i64]) goodMod witnessRo1 witnessCm1 0x7FFE_FFFF_FFF0 6
        (some [i64]) [] [⟨i64, p1⟩, ⟨i64, x⟩]
        (TFlat.store (t := i64) (.var 1) (.var 0) <|
          TFlat.load i64 (.var 0) <|
          TFlat.fnAddr "inc10" <|
          TFlat.callInd (as := [i64]) (.var 0) [i64] (.var 1, ()) <|
          TFlat.jump (ts := [i64]) 0 (.var 0, ()))
        ((∅ : Mem 64).union ((List.replicate 8 (0 : UInt8)).At p1)) =
        .done [i64] (x + 10#64, ()) m1 := by
      rw [interpCoreRo]
      simp only [evalArg, lookupV, listGet?, castTy, ↓reduceDIte, show i64.bytes = 8 from rfl, hli]
      rw [interpCoreRo]; simp only [evalArg, lookupV, listGet?, castTy, ↓reduceDIte, hld]
      rw [interpCoreRo,
        show witnessCm1.addrOfSym "inc10" = some 0x8000_0000_0000_0000#64 by decide]
      dsimp only
      rw [interpCoreRo]
      simp only [evalArg, evalArgs, lookupV, listGet?, castTy, ↓reduceDIte, Bind.bind, Option.bind,
        pushTup]
      rw [show witnessCm1.symOfAddr 0x8000_0000_0000_0000#64 = some "inc10" by decide]; dsimp only
      rw [hfn]; dsimp only
      rw [interp_inc10]; dsimp only [pushTup]
      rw [interpCoreRo]; rfl
    dsimp only [FnStackBounds, stackAllocFnPtrFn, pushTup]
    rw [reify_stackAllocFnPtr, CoreStackBounds]
    rw [show checkStackAllocOk 8 8 = true by decide]
    simp only [↓reduceIte, hsp1, hsp2, hfr]
    refine ⟨trivial, by simp [witnessSpLo1], by simp [witnessSpLo2], ?_, ?_⟩
    · rw [CoreStackBounds]
      simp only [evalArg, lookupV, listGet?, castTy, ↓reduceDIte, show i64.bytes = 8 from rfl, hli]
      rw [CoreStackBounds]; simp only [evalArg, lookupV, listGet?, castTy, ↓reduceDIte, hld]
      rw [CoreStackBounds,
        show witnessCm1.addrOfSym "inc10" = some 0x8000_0000_0000_0000#64 by decide]
      dsimp only
      rw [CoreStackBounds]
      simp only [evalArg, evalArgs, lookupV, listGet?, castTy, ↓reduceDIte, Bind.bind, Option.bind,
        pushTup]
      rw [show witnessCm1.symOfAddr 0x8000_0000_0000_0000#64 = some "inc10" by decide]; dsimp only
      rw [hfn]; dsimp only
      rw [interp_inc10]; dsimp only [pushTup]
      refine ⟨bounds_inc10 _ _ _ _ _ _ _ _ _, ?_⟩
      rw [CoreStackBounds]; trivial
    · rw [hbody]; dsimp only [listTyDecEq, pushTup]; rw [hfree]
      rw [CoreStackBounds]; trivial
  obtain ⟨r₂, m₂', h2', hd1, hd2, _, _, _, _⟩ :=
    Fn.detOutcomeRo_reloc_goodPair stackAllocFnPtr_lockstep witness_goodPair witness_roCodeRel
      (fun _ => witness_stackAllocStepOk) (fuel := 7)
      (args₁ := (x, ())) (args₂ := (x, ())) (m₁ := ∅) (m₂ := ∅)
      ⟨⟨rfl, trivial⟩, trivial⟩ empty_memRel
      (empty_inter_ro _) (empty_inter_ro _) hbounds h1
      (by rw [h2]; intro h; cases h) (by rw [h2]; intro h; cases h)
  rw [h2] at h2'
  cases h2'
  exact ⟨hd1, hd2⟩

#assert_std3 witness_goodPair
#assert_std3 witness_roCodeRel
#assert_std3 witness_stackAllocStepOk
#assert_std3 relocLockstepRo_nonvacuous_witness
#assert_std3 roVtableCall_detOutcomeRo_concrete
#assert_std3 stackAllocFnPtr_detOutcomeRo_concrete

end LeanQbeTest.T.DetRelocFnPtrTest
