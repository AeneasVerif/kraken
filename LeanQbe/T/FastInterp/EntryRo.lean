/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.Rodata
public import LeanQbe.T.RodataLemmas
public import LeanQbe.T.FlatInterpRo
public import LeanQbe.T.FastInterp.Instr
public import LeanQbe.T.FastInterp.Mem
public import LeanQbe.T.FastInterp.VM
public import LeanQbe.T.FastInterp.MemLemmas
public import LeanQbe.T.FastInterp.VMLemmas
public import LeanQbe.T.FastInterp.Pack64
public import LeanQbe.T.FastInterp.Pack64VM
public import LeanQbe.T.FastInterp.RB64
public import LeanQbe.T.FastInterp.Entry
public import LeanQbe.T.FastInterp.RB64.CompileRoWfLemmas
public import LeanQbe.T.FastInterp.RB64.CompileRoSimLemmas
public import LeanQbe.T.FastInterp.RB64.CompileRoLemmas
public import LeanQbe.T.Logic.Bytes
import LeanQbe.T.FastInterp.Descr
import LeanQbe.T.FastInterp.CompileSoundCommon
import LeanQbe.T.FastInterp.LayoutLemmas
import LeanQbe.T.FastInterp.Pack64Lemmas
import LeanQbe.T.FastInterp.RB64.SlotAllocLemmas
import LeanQbe.T.FastInterp.RB64.BlockOptLemmas
import LeanQbe.T.FastInterp.RB64.ToFILemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Unified SLRO + `fnAddr` + `callInd` + `stackalloc` FastInterp Entry & Pack64VM API (`EntryRo`)

Extends `FastInterp.Entry` (preserving 100% backward compatibility on `Entry.lean`!) with the
unified native `RB64S` + `Pack64VM` execution & soundness stack (`<= std3`, zero `sorry`, zero
`unsafe`, zero `ModuleNoStackAlloc` gate on `wpRoInd`):
1. **Relocated `.rodata`/`.data.rel.ro` Materialization (`materializeRodataBytes`, `initMemRo`):**
   Materializes `.bytes`, `.zero`, `.fnPtr` (high-bit sentinel code handles matching
   `RoCodeMap.ofModule`), and `.roPtr` (position-independent `roBase + off + addend`) into linear
   `ByteArray` memory and proves `materializeRodataBytes_sound` & `initMemRo_refines`.
2. **Unified Compilation & Optimization Soundness (`VerifiedModPropRo`, `compileRo_wf`,
   `compileRo_closed`, `compileRo_roBase`, `compileRo_wpRoInd_avm_sound`,
   `compileRo_wpRoInd_acyclic_avm_sound`, `compileRo_interpRo_avm_sound`, `compileRo_opt_vm_sound`,
   `compileRo_pack64_sound`):** Lifts `QbeToRB64.compileModuleRo` cleanly through
   `RB64.slotAlloc ≫ RB64.optProg ≫ Prog.toFI ≫ VM.runSafe ≫ Pack64VM.runPackedSafe`.
3. **Constructive Proof-Carrying `Pack64VM` Runner (`VM.checkSafeStep`, `VM.checkSafeHalts`,
   `execPack64RoRaw`, `execPack64Ro`, `execPack64RoRaw_sound`):** Executes any module with
   `.rodata`/`.data.rel.ro`, `.fnAddr`, `.callInd`, `.callTable`, `.call`, and `.stackalloc` on
   `Pack64VM` (`runPackedSafe`).
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

open Std Std.ExtHashMap
open LeanQbe.T

/-! ## 1. Runtime `.rodata` / `.data.rel.ro` Materialization & Linear Memory Layout -/

/-- Encode a 64-bit word into an 8-byte little-endian `ByteArray` matching `u64ToLeBytes`. -/
@[expose] public def u64ToLeByteArray (v : UInt64) : ByteArray :=
  ⟨(u64ToLeBytes v.toBitVec).toArray⟩

/-- Materialize one `RodataItem` into `ByteArray`, resolving `.fnPtr` via `fnHandle` and `.roPtr`
via `roBase + off + addend`. -/
@[expose] public def evalRoItemAtBA (roTable : List RoEntry) (fnTable : List FnEntry)
    (roBase : UInt64) : RodataItem → Except String ByteArray
  | .bytes d => .ok d
  | .zero n => .ok (zeroBytes n)
  | .fnPtr sym =>
    match lookupFnNameIdx fnTable sym with
    | some idx => .ok (u64ToLeByteArray (fnHandle (UInt32.ofNat idx)))
    | none => .error s!"materializeRodata: unresolved fnPtr {sym}"
  | .roPtr sym add =>
    match lookupRoOff roTable sym with
    | some off =>
      .ok (u64ToLeByteArray (roBase + UInt64.ofNat off + UInt64.ofBitVec add.toBitVec))
    | none => .error s!"materializeRodata: unresolved roPtr {sym}"

/-- Materialize a list of `RodataItem`s into a contiguous `ByteArray`. -/
@[expose] public def evalRoItemsAtBA (roTable : List RoEntry) (fnTable : List FnEntry)
    (roBase : UInt64) : List RodataItem → Except String ByteArray
  | [] => .ok ByteArray.empty
  | it :: rest => do
    let b1 ← evalRoItemAtBA roTable fnTable roBase it
    let b2 ← evalRoItemsAtBA roTable fnTable roBase rest
    pure (b1 ++ b2)

/-- Linearly pack and relocate `RodataDef`s into a `ByteArray` starting at `buf.size`. -/
@[expose] public def materializeRodataLoop (roTable : List RoEntry) (fnTable : List FnEntry)
    (roBase : UInt64) (buf : ByteArray) : List RodataDef → Except String ByteArray
  | [] => .ok buf
  | d :: ds =>
    if !d.alignOk then
      .error s!"materializeRodata: invalid alignment {d.align} for {d.name}"
    else
      let aligned := alignUp buf.size d.align
      let pad := aligned - buf.size
      match evalRoItemsAtBA roTable fnTable roBase d.items with
      | .error e => .error e
      | .ok bs => materializeRodataLoop roTable fnTable roBase (buf ++ zeroBytes pad ++ bs) ds

/-- Materialize `M.rodata` (including `.fnPtr`/`.roPtr` `.data.rel.ro` relocations) at `roBase`,
returning `(roBytes, roTable, roSize)`. -/
@[expose] public def materializeRodataBytes (M : Module) (roBase : UInt64) :
    Except String (ByteArray × List RoEntry × Nat) := do
  let (roTable, roSize) ← buildRoTable M.rodata
  let fnTable := M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs)
  let roBA ← materializeRodataLoop roTable fnTable roBase ByteArray.empty M.rodata
  pure (roBA, roTable, roSize)

/-- Construct contiguous linear memory `[heap | padToRoBase | roBytes | stackArea]` of size
`spInit.toNat`, placing `heap` at `0`, `roBytes` at `roBase`, and the guest stack region at
`[roBase + roBytes.size, spInit)`. -/
@[expose] public def initMemRo (heap roBytes : ByteArray) (roBase spInit : UInt64) :
    Except String ByteArray :=
  if !(heap.size ≤ roBase.toNat) then
    .error "initMemRo: heap overlaps roBase"
  else if !(roBase.toNat + roBytes.size ≤ spInit.toNat) then
    .error "initMemRo: rodata overlaps stack top"
  else if !(spInit.toNat < USize.size) then
    .error "initMemRo: linear memory exceeds USize"
  else
    let pad1 := zeroBytes (roBase.toNat - heap.size)
    let stackArea := zeroBytes (spInit.toNat - (roBase.toNat + roBytes.size))
    .ok (heap ++ pad1 ++ roBytes ++ stackArea)

private theorem ba_append_toList (a b : ByteArray) :
    (a ++ b).data.toList = a.data.toList ++ b.data.toList := by simp

private theorem u64ToLeByteArray_toList (v : UInt64) :
    (u64ToLeByteArray v).data.toList = u64ToLeBytes v.toBitVec := by
  simp [u64ToLeByteArray]

private theorem u64_add_off_addend_bv (roBase : UInt64) (off : Nat) (add : Int64) :
    (roBase + UInt64.ofNat off + UInt64.ofBitVec add.toBitVec).toBitVec =
      BitVec.ofNat 64 (roBase.toNat + off) + add.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  rw [UInt64.toBitVec_add, UInt64.toBitVec_add]
  simp only [BitVec.toNat_add, UInt64.toNat_toBitVec, UInt64.toNat_ofNat', BitVec.toNat_ofNat]
  rw [Nat.add_mod_mod, Nat.mod_add_mod]

private theorem evalRoItemAtBA_sound {M : Module} {roTable : List RoEntry} {roAddr : RoEnv}
    {roBase : UInt64} (h32 : M.fns.length < 2 ^ 32) (hnd : (M.fns.map Fn.name).Nodup)
    (hagree : ∀ sym, roAddr sym = (lookupRoOff roTable sym).map fun off =>
      BitVec.ofNat 64 (roBase.toNat + off))
    {it : RodataItem} {ba : ByteArray}
    (h : evalRoItemAtBA roTable (M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs))
      roBase it = .ok ba) :
    it.evalBytesAt roAddr (RoCodeMap.ofModule M).addrOfSym = some ba.data.toList ∧
      ba.size = it.byteSize := by
  cases it with
  | bytes d =>
    simp only [evalRoItemAtBA, Except.ok.injEq] at h; subst h
    exact ⟨rfl, rfl⟩
  | zero n =>
    simp only [evalRoItemAtBA, Except.ok.injEq] at h; subst h
    exact ⟨by simp [RodataItem.evalBytesAt, zeroBytes_data_toList], zeroBytes_size n⟩
  | fnPtr sym =>
    dsimp only [evalRoItemAtBA] at h
    cases hlu : lookupFnNameIdx (M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs)) sym with
    | none => rw [hlu] at h; cases h
    | some idx =>
      rw [hlu] at h; injection h with hba; subst hba
      have hmemSym : sym ∈ M.fns.map Fn.name := by
        dsimp only [lookupFnNameIdx] at hlu
        cases hf : (M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs)).find?
            (fun (nm, _, _, _) => nm == sym) with
        | none => rw [hf] at hlu; cases hlu
        | some ent =>
          have hmemE := List.mem_of_find?_eq_some hf
          have hpred := List.find?_some hf
          have hEq : ent.1 = sym := beq_iff_eq.mp hpred
          rcases List.getElem_of_mem hmemE with ⟨j, hj, hjEq⟩
          have hjLt : j < M.fns.length := by simpa using hj
          have hjGet :
              (M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs))[j]? = some ent := by
            rw [← hjEq]; exact List.getElem?_eq_getElem hj
          rw [List.getElem?_mapIdx, List.getElem?_eq_getElem hjLt] at hjGet
          simp only [Option.map_some, Option.some.injEq] at hjGet
          have hnm : M.fns[j].name = sym := by rw [← hEq, ← hjGet]
          exact List.mem_map.mpr ⟨M.fns[j], List.getElem_mem hjLt, hnm⟩
      have hcont : (M.fns.map Fn.name).contains sym = true := by
        simp [List.contains_eq_mem, hmemSym]
      rcases RB64.lookupFnNameIdx_of_contains M sym hcont with ⟨idx', fn, _, hget, hnm, hlu'⟩
      have hidxEq : idx = idx' := Option.some.inj (hlu.symm.trans hlu')
      subst hidxEq
      have hcm := RB64.roCodeMap_ofModule_addrOfSym h32 hnd hget
      rw [hnm] at hcm
      refine ⟨?_, ?_⟩
      · simp only [RodataItem.evalBytesAt, hcm, Option.map_some, u64ToLeByteArray_toList]
      · simp only [u64ToLeByteArray, ByteArray.size, List.size_toArray, u64ToLeBytes_length,
          RodataItem.byteSize]
  | roPtr sym add =>
    dsimp only [evalRoItemAtBA] at h
    cases hlu : lookupRoOff roTable sym with
    | none => rw [hlu] at h; cases h
    | some off =>
      rw [hlu] at h; injection h with hba; subst hba
      refine ⟨?_, ?_⟩
      · simp only [RodataItem.evalBytesAt, hagree sym, hlu, Option.map_some,
          u64ToLeByteArray_toList, u64_add_off_addend_bv]
      · simp only [u64ToLeByteArray, ByteArray.size, List.size_toArray, u64ToLeBytes_length,
          RodataItem.byteSize]

private theorem evalRoItemsAtBA_sound {M : Module} {roTable : List RoEntry} {roAddr : RoEnv}
    {roBase : UInt64} (h32 : M.fns.length < 2 ^ 32) (hnd : (M.fns.map Fn.name).Nodup)
    (hagree : ∀ sym, roAddr sym = (lookupRoOff roTable sym).map fun off =>
      BitVec.ofNat 64 (roBase.toNat + off)) :
    ∀ {its : List RodataItem} {ba : ByteArray},
      evalRoItemsAtBA roTable (M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs))
        roBase its = .ok ba →
      RodataItem.listEvalBytesAt roAddr (RoCodeMap.ofModule M).addrOfSym its = some ba.data.toList ∧
        ba.size = RodataItem.listByteSize its
  | [], ba, h => by
    simp only [evalRoItemsAtBA, Except.ok.injEq] at h; subst h
    exact ⟨rfl, rfl⟩
  | it :: rest, ba, h => by
    dsimp only [evalRoItemsAtBA, bind, Except.bind, pure, Except.pure] at h
    cases h1 : evalRoItemAtBA roTable _ roBase it with
    | error _ => rw [h1] at h; cases h
    | ok b1 =>
      rw [h1] at h
      cases h2 : evalRoItemsAtBA roTable _ roBase rest with
      | error _ => rw [h2] at h; cases h
      | ok b2 =>
        rw [h2] at h; injection h with hba; subst hba
        obtain ⟨he1, hs1⟩ := evalRoItemAtBA_sound h32 hnd hagree h1
        obtain ⟨he2, hs2⟩ := evalRoItemsAtBA_sound h32 hnd hagree h2
        refine ⟨?_, by simp [ByteArray.size_append, hs1, hs2, RodataItem.listByteSize]⟩
        simp only [RodataItem.listEvalBytesAt, he1, he2, Option.bind_eq_bind, Option.bind_some,
          Option.pure_def, ba_append_toList]

/-- Project one-directional `MemRefines` onto the left separating conjunct. -/
public theorem memRefines_of_sep_left {mem : ByteArray} {m1 mFull : Mem 64} {R : Mem 64 → Prop}
    (href : MemRefines mem mFull) (hsep : (Eq m1 ⋆ R) mFull) : MemRefines mem m1 := by
  rcases sep_iff.mp hsep with ⟨_, m2, hu, hdj, rfl, _⟩
  intro p b hp
  apply href p b
  rw [← hu, union_comm_of_disjoint m1 m2 hdj]
  rw [ExtHashMap.get?_eq_getElem?, ExtHashMap.union_eq, ExtHashMap.getElem?_union]
  rw [ExtHashMap.get?_eq_getElem?] at hp
  simp [hp]

private theorem bv64_add_ofNat (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]

private theorem materializeRodataLoop_sound {M : Module} {roTable : List RoEntry}
    {roAddr : RoEnv} {roBase : UInt64}
    (h32 : M.fns.length < 2 ^ 32) (hnd : (M.fns.map Fn.name).Nodup)
    (hagree : ∀ sym, roAddr sym = (lookupRoOff roTable sym).map fun off =>
      BitVec.ofNat 64 (roBase.toNat + off)) :
    ∀ (ds : List RodataDef) (buf outBA : ByteArray) (tblTail : List RoEntry) (endCur : Nat),
      (ds.map RodataDef.name).Nodup →
      buildRoTableAux buf.size ds = .ok (tblTail, endCur) →
      (∀ d ∈ ds, ∀ off, lookupRoOff tblTail d.name = some off →
        roAddr d.name = some (BitVec.ofNat 64 (roBase.toNat + off))) →
      roBase.toNat + endCur < 2 ^ 64 →
      materializeRodataLoop roTable (M.fns.mapIdx fun idx fn => (fn.name, idx, fn.as, fn.rs))
        roBase buf ds = .ok outBA →
      ∃ (tailBA : ByteArray) (roMem mPad : Mem 64),
        outBA = buf ++ tailBA ∧
        outBA.size = endCur ∧
        tailBA.size = endCur - buf.size ∧
        packRodataMemAtAux roAddr (RoCodeMap.ofModule M).addrOfSym ds = .ok roMem ∧
        (Eq roMem ⋆ Eq mPad) (tailBA.data.toList.At (BitVec.ofNat 64 (roBase.toNat + buf.size)))
  | [], buf, outBA, _, endCur, _, hbuild, _, _, hmat => by
    simp only [buildRoTableAux, Except.ok.injEq, Prod.mk.injEq] at hbuild
    rcases hbuild with ⟨_, rfl⟩
    simp only [materializeRodataLoop, Except.ok.injEq] at hmat
    subst hmat
    refine ⟨ByteArray.empty, ∅, ∅, by simp, rfl, by simp, rfl, ?_⟩
    rw [eq_empty_eq_emp, emp_sep, ← eq_empty_eq_emp]
    change (∅ : Mem 64) = ([] : List UInt8).At _
    exact (list_At_nil_eq_empty _).symm
  | d :: ds, buf, outBA, tblTail, endCur, hndDs, hbuild, hlookup, h64, hmat => by
    simp only [List.map_cons, List.nodup_cons] at hndDs
    unfold buildRoTableAux at hbuild; dsimp only at hbuild
    split at hbuild; · cases hbuild
    rename_i hal
    have hal' : d.alignOk = true := by cases hc : d.alignOk <;> simp [hc] at hal ⊢
    split at hbuild; · cases hbuild
    cases hrestB : buildRoTableAux (alignUp buf.size d.align + d.byteSize) ds with
    | error _ => rw [hrestB] at hbuild; cases hbuild
    | ok pair =>
      rcases pair with ⟨restTbl, endCur'⟩
      rw [hrestB] at hbuild
      simp only [Except.ok.injEq, Prod.mk.injEq] at hbuild
      rcases hbuild with ⟨rfl, rfl⟩
      unfold materializeRodataLoop at hmat; dsimp only at hmat
      simp only [hal', Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmat
      cases hev : evalRoItemsAtBA roTable _ roBase d.items with
      | error _ => rw [hev] at hmat; cases hmat
      | ok bs =>
        rw [hev] at hmat
        obtain ⟨hevAt, hbsSz⟩ := evalRoItemsAtBA_sound h32 hnd hagree hev
        have hgeAl : buf.size ≤ alignUp buf.size d.align := by
          unfold alignUp; dsimp only; split; · omega
          · split <;> omega
        let pad := alignUp buf.size d.align - buf.size
        let buf1 := buf ++ zeroBytes pad ++ bs
        have hbuf1Sz : buf1.size = alignUp buf.size d.align + d.byteSize := by
          dsimp only [buf1, pad, RodataDef.byteSize]
          rw [ByteArray.size_append, ByteArray.size_append, zeroBytes_size, hbsSz]; omega
        have hdOff : lookupRoOff ((d.name, alignUp buf.size d.align) :: restTbl) d.name =
            some (alignUp buf.size d.align) := by
          dsimp only [lookupRoOff, List.find?]; simp
        have hdAddr :
            roAddr d.name = some (BitVec.ofNat 64 (roBase.toNat + alignUp buf.size d.align)) :=
          hlookup d List.mem_cons_self _ hdOff
        have hspecRest := RB64.buildRoTableAux_spec _ ds restTbl endCur' hrestB
        have hluRest : ∀ d' ∈ ds, ∀ off, lookupRoOff restTbl d'.name = some off →
            roAddr d'.name = some (BitVec.ofNat 64 (roBase.toNat + off)) := by
          intro d' hd' off hlu'
          have hne : d.name ≠ d'.name := fun hEq =>
            hndDs.1 (hEq ▸ List.mem_map.mpr ⟨d', hd', rfl⟩)
          have hbeq : (d.name == d'.name) = false := beq_false_of_ne hne
          exact hlookup d' (List.mem_cons_of_mem d hd') off (by
            dsimp only [lookupRoOff, List.find?]; simp only [hbeq]; exact hlu')
        obtain ⟨tail1, restMem, padRest, houtEq, houtSz, htail1Sz, hpackRest, hsepRest⟩ :=
          materializeRodataLoop_sound h32 hnd hagree ds buf1 outBA restTbl endCur' hndDs.2
            (by rw [hbuf1Sz]; exact hrestB) hluRest h64 hmat
        let tailAll := zeroBytes pad ++ bs ++ tail1
        have houtAll : outBA = buf ++ tailAll := by
          rw [houtEq]; dsimp only [buf1, tailAll]
          simp [ByteArray.append_assoc]
        have htailAllSz : tailAll.size = endCur' - buf.size := by
          have hleEnd : alignUp buf.size d.align + d.byteSize ≤ endCur' := hspecRest.1
          dsimp only [tailAll, pad, RodataDef.byteSize] at hbuf1Sz hleEnd ⊢
          rw [ByteArray.size_append, ByteArray.size_append, zeroBytes_size, hbsSz, htail1Sz,
            hbuf1Sz]
          omega
        have hlistAll : tailAll.data.toList =
            (zeroBytes pad).data.toList ++ bs.data.toList ++ tail1.data.toList := by
          dsimp only [tailAll]; simp
        have hlen1 : (zeroBytes pad).data.toList.length = pad := by
          rw [zeroBytes_data_toList, List.length_replicate]
        have hlen2 : bs.data.toList.length = d.byteSize := by
          rw [Array.length_toList]; exact hbsSz
        have hlen3 :
            tail1.data.toList.length = endCur' - (alignUp buf.size d.align + d.byteSize) := by
          rw [Array.length_toList]; exact htail1Sz.trans (by rw [hbuf1Sz])
        have hsep12 : Eq (((zeroBytes pad).data.toList ++ bs.data.toList).At
            (BitVec.ofNat 64 (roBase.toNat + buf.size))) =
            (Eq ((zeroBytes pad).data.toList.At (BitVec.ofNat 64 (roBase.toNat + buf.size))) ⋆
              Eq (bs.data.toList.At
                (BitVec.ofNat 64 (roBase.toNat + alignUp buf.size d.align)))) := by
          have hs := Mem.At_append_sep (zeroBytes pad).data.toList bs.data.toList
            (BitVec.ofNat 64 (roBase.toNat + buf.size)) (by omega)
          rw [hlen1, bv64_add_ofNat, show roBase.toNat + buf.size + pad =
            roBase.toNat + alignUp buf.size d.align by dsimp only [pad]; omega] at hs
          exact hs
        have hsep123 : Eq (tailAll.data.toList.At (BitVec.ofNat 64 (roBase.toNat + buf.size))) =
            (Eq (((zeroBytes pad).data.toList ++ bs.data.toList).At
              (BitVec.ofNat 64 (roBase.toNat + buf.size))) ⋆
              Eq (tail1.data.toList.At (BitVec.ofNat 64 (roBase.toNat + buf1.size)))) := by
          rw [hlistAll]
          have hs := Mem.At_append_sep ((zeroBytes pad).data.toList ++ bs.data.toList)
            tail1.data.toList (BitVec.ofNat 64 (roBase.toNat + buf.size))
            (by rw [List.length_append, hlen1, hlen2, hlen3]; dsimp only [pad]; omega)
          rw [List.length_append, hlen1, hlen2, bv64_add_ofNat,
            show roBase.toNat + buf.size + (pad + d.byteSize) = roBase.toNat + buf1.size by
              dsimp only [pad]; rw [hbuf1Sz]; omega] at hs
          exact hs
        have hBig :
            (Eq (bs.data.toList.At (BitVec.ofNat 64 (roBase.toNat + alignUp buf.size d.align))) ⋆
              (Eq restMem ⋆ Eq padRest) ⋆
              Eq ((zeroBytes pad).data.toList.At (BitVec.ofNat 64 (roBase.toNat + buf.size))))
              (tailAll.data.toList.At (BitVec.ofNat 64 (roBase.toNat + buf.size))) := by
          have hm0 : Eq (tailAll.data.toList.At (BitVec.ofNat 64 (roBase.toNat + buf.size)))
              (tailAll.data.toList.At (BitVec.ofNat 64 (roBase.toNat + buf.size))) := rfl
          rw [hsep123, hsep12] at hm0
          have hm1 := sep_mono_r (fun m hm => hm ▸ hsepRest) hm0
          exact sep_cast hm1 (by ac_rfl)
        have hRegroup : ((Eq (bs.data.toList.At
              (BitVec.ofNat 64 (roBase.toNat + alignUp buf.size d.align))) ⋆ Eq restMem) ⋆
            (Eq padRest ⋆
              Eq ((zeroBytes pad).data.toList.At (BitVec.ofNat 64 (roBase.toNat + buf.size)))))
            (tailAll.data.toList.At (BitVec.ofNat 64 (roBase.toNat + buf.size))) :=
          sep_cast hBig (by ac_rfl)
        rcases sep_iff.mp hRegroup with ⟨mRo, mPd, huAll, hdjAll, hmRo, hmPd⟩
        rcases sep_iff.mp hmRo with ⟨_, _, huRo, _, rfl, rfl⟩
        rcases sep_iff.mp hmPd with ⟨_, _, huPd, _, rfl, rfl⟩
        subst huRo; subst huPd
        refine ⟨tailAll,
          (bs.data.toList.At
            (BitVec.ofNat 64 (roBase.toNat + alignUp buf.size d.align))).union restMem,
          padRest.union
            ((zeroBytes pad).data.toList.At (BitVec.ofNat 64 (roBase.toNat + buf.size))),
          houtAll, houtSz, htailAllSz, ?_, sep_iff.mpr ⟨_, _, huAll, hdjAll, rfl, rfl⟩⟩
        unfold packRodataMemAtAux
        rw [hdAddr, show d.evalBytesAt roAddr (RoCodeMap.ofModule M).addrOfSym =
          some bs.data.toList from hevAt, hpackRest]

/-- Soundness of `materializeRodataBytes`: whenever `M.rodata` materializes at `roBase` with
each symbol's alignment dividing `roBase.toNat` (automatic whenever `roBase.toNat % 4096 = 0`!)
and `roBase.toNat + roSize < 2^64`, `packRodataAt` succeeds with the exact relocated `RoState`
contained inside `roBA.data.toList.At roBase.toBitVec`. -/
public theorem materializeRodataBytes_sound {M : Module} {roBase : UInt64}
    {roBA : ByteArray} {roTable : List RoEntry} {roSize : Nat}
    (h32 : M.fns.length < 2 ^ 32) (hnd : (M.fns.map Fn.name).Nodup)
    (hmat : materializeRodataBytes M roBase = .ok (roBA, roTable, roSize))
    (hdvd : ∀ d ∈ M.rodata, d.align ∣ roBase.toNat)
    (h64 : roBase.toNat + roSize < 2 ^ 64) :
    buildRoTable M.rodata = .ok (roTable, roSize) ∧
    roBA.size = roSize ∧
    ∃ ro mPad,
      packRodataAt roBase.toBitVec (RoCodeMap.ofModule M).addrOfSym M.rodata = .ok ro ∧
      RB64.RoLayoutAgree M ro roTable roBase ∧
      (Eq ro.mem ⋆ Eq mPad) (roBA.data.toList.At roBase.toBitVec) := by
  dsimp only [materializeRodataBytes, bind, Except.bind, pure, Except.pure] at hmat
  cases hbuild : buildRoTable M.rodata with
  | error _ => rw [hbuild] at hmat; cases hmat
  | ok pair =>
    rcases pair with ⟨rt, rs⟩
    rw [hbuild] at hmat; dsimp only at hmat
    cases hloop : materializeRodataLoop rt _ roBase ByteArray.empty M.rodata with
    | error _ => rw [hloop] at hmat; cases hmat
    | ok ba =>
      rw [hloop] at hmat; injection hmat with hEq
      have hba : ba = roBA := congrArg Prod.fst hEq
      have hrt : rt = roTable := congrArg (fun p => p.2.1) hEq
      have hrs : rs = roSize := congrArg (fun p => p.2.2) hEq
      subst ba; subst rt; subst rs
      have hspec := RB64.buildRoTable_spec hbuild
      obtain ⟨roAddr, hpackAddrs, hagree⟩ :=
        RB64.buildRoTable_eq_packRodataAddrsAux hbuild hdvd h64
      have hbuildAux : buildRoTableAux (ByteArray.empty).size M.rodata = .ok (roTable, roSize) := by
        unfold buildRoTable at hbuild
        split at hbuild; · cases hbuild
        exact hbuild
      obtain ⟨tailBA, roMem, mPad, houtEq, houtSz, _, hpackMem, hsep⟩ :=
        materializeRodataLoop_sound h32 hnd hagree M.rodata ByteArray.empty roBA roTable roSize
          hspec.1 hbuildAux (fun d _ off hlu => by rw [hagree d.name, hlu]; rfl) h64 hloop
      have htailEq : tailBA = roBA := by
        apply ByteArray.ext
        apply Array.toList_inj.mp
        have h1 := congrArg (fun b => b.data.toList) houtEq
        simpa [ba_append_toList] using h1.symm
      subst htailEq
      have hbvBase : BitVec.ofNat 64 (roBase.toNat + ByteArray.empty.size) = roBase.toBitVec := by
        apply BitVec.eq_of_toNat_eq
        simp [UInt64.toNat_toBitVec]
      rw [hbvBase] at hsep
      have hpackOk : packRodataAt roBase.toBitVec (RoCodeMap.ofModule M).addrOfSym M.rodata =
          .ok { addr := roAddr, mem := roMem, codeAddr := (RoCodeMap.ofModule M).addrOfSym } := by
        unfold packRodataAt
        have hndBool : listNodup (M.rodata.map RodataDef.name) = true := by
          unfold buildRoTable at hbuild
          split at hbuild; · cases hbuild
          rename_i hndB
          cases hc : listNodup (M.rodata.map RodataDef.name) <;> simp [hc] at hndB ⊢
        simp only [hndBool, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          UInt64.toNat_toBitVec, hpackAddrs, hpackMem]
      have hagreeLayout := RB64.roLayoutAgree_of_packRodataAt h32 hnd hbuild hdvd h64 hpackOk
      exact ⟨rfl, houtSz, _, mPad, hpackOk, hagreeLayout, hsep⟩

/-- Separation-logic and `MemRefines` soundness of `initMemRo`. -/
public theorem initMemRo_refines {heap roBA mem0 : ByteArray} {roBase spInit : UInt64}
    {roMem mPad : Mem 64}
    (hinit : initMemRo heap roBA roBase spInit = .ok mem0)
    (hroSep : (Eq roMem ⋆ Eq mPad) (roBA.data.toList.At roBase.toBitVec)) :
    mem0.size = spInit.toNat ∧
    mem0.size < USize.size ∧
    ∃ m_full,
      (Eq roMem ⋆ Eq (heap.data.toList.At 0#64) ⋆
        region (BitVec.ofNat 64 (roBase.toNat + roBA.size))
          (spInit.toNat - (roBase.toNat + roBA.size))) m_full ∧
      MemRefines mem0 m_full := by
  unfold initMemRo at hinit
  split at hinit; · cases hinit
  rename_i h1
  split at hinit; · cases hinit
  rename_i h2
  split at hinit; · cases hinit
  rename_i h3
  injection hinit with hmemEq; subst hmemEq
  have hle1 : heap.size ≤ roBase.toNat :=
    of_decide_eq_true (by cases hc : decide (heap.size ≤ roBase.toNat) <;> simp [hc] at h1 ⊢)
  have hle2 : roBase.toNat + roBA.size ≤ spInit.toNat :=
    of_decide_eq_true (by cases hc : decide (roBase.toNat + roBA.size ≤ spInit.toNat) <;>
      simp [hc] at h2 ⊢)
  have hltU : spInit.toNat < USize.size :=
    of_decide_eq_true (by cases hc : decide (spInit.toNat < USize.size) <;> simp [hc] at h3 ⊢)
  have husize : USize.size ≤ 2 ^ 64 := USize.size_le
  have hsz : (heap ++ zeroBytes (roBase.toNat - heap.size) ++ roBA ++
      zeroBytes (spInit.toNat - (roBase.toNat + roBA.size))).size = spInit.toNat := by
    simp only [ByteArray.size_append, zeroBytes_size]; omega
  refine ⟨hsz, hsz.symm ▸ hltU, ?_⟩
  let L1 := heap.data.toList
  let L2 := (zeroBytes (roBase.toNat - heap.size)).data.toList
  let L3 := roBA.data.toList
  let L4 := (zeroBytes (spInit.toNat - (roBase.toNat + roBA.size))).data.toList
  have hlen1 : L1.length = heap.size := Array.length_toList
  have hlen2 : L2.length = roBase.toNat - heap.size := by
    dsimp only [L2]; rw [zeroBytes_data_toList, List.length_replicate]
  have hlen3 : L3.length = roBA.size := Array.length_toList
  have hlen4 : L4.length = spInit.toNat - (roBase.toNat + roBA.size) := by
    dsimp only [L4]; rw [zeroBytes_data_toList, List.length_replicate]
  have hlistEq : (heap ++ zeroBytes (roBase.toNat - heap.size) ++ roBA ++
      zeroBytes (spInit.toNat - (roBase.toNat + roBA.size))).data.toList =
      L1 ++ L2 ++ L3 ++ L4 := by
    simp [L1, L2, L3, L4]
  have hs12 : Eq ((L1 ++ L2).At 0#64) =
      (Eq (L1.At 0#64) ⋆ Eq (L2.At (BitVec.ofNat 64 heap.size))) := by
    have hs := Mem.At_append_sep L1 L2 0#64 (by omega)
    simpa [hlen1, BitVec.zero_add] using hs
  have hs123 : Eq ((L1 ++ L2 ++ L3).At 0#64) =
      (Eq ((L1 ++ L2).At 0#64) ⋆ Eq (L3.At roBase.toBitVec)) := by
    have hs := Mem.At_append_sep (L1 ++ L2) L3 0#64 (by rw [List.length_append]; omega)
    have hbv : (0#64 : BitVec 64) + BitVec.ofNat 64 (L1 ++ L2).length = roBase.toBitVec := by
      rw [BitVec.zero_add, List.length_append, hlen1, hlen2,
        show heap.size + (roBase.toNat - heap.size) = roBase.toNat by omega]
      apply BitVec.eq_of_toNat_eq
      simp [UInt64.toNat_toBitVec]
    rwa [hbv] at hs
  have hs1234 : Eq ((L1 ++ L2 ++ L3 ++ L4).At 0#64) =
      (Eq ((L1 ++ L2 ++ L3).At 0#64) ⋆
        Eq (L4.At (BitVec.ofNat 64 (roBase.toNat + roBA.size)))) := by
    have hs := Mem.At_append_sep (L1 ++ L2 ++ L3) L4 0#64
      (by simp only [List.length_append]; omega)
    have hbv : (0#64 : BitVec 64) + BitVec.ofNat 64 (L1 ++ L2 ++ L3).length =
        BitVec.ofNat 64 (roBase.toNat + roBA.size) := by
      rw [BitVec.zero_add, List.length_append, List.length_append, hlen1, hlen2, hlen3,
        show heap.size + (roBase.toNat - heap.size) + roBA.size = roBase.toNat + roBA.size by omega]
    rwa [hbv] at hs
  have hAt0 : ((Eq roMem ⋆ Eq (L1.At 0#64) ⋆
      region (BitVec.ofNat 64 (roBase.toNat + roBA.size))
        (spInit.toNat - (roBase.toNat + roBA.size))) ⋆
      (Eq mPad ⋆ Eq (L2.At (BitVec.ofNat 64 heap.size))))
      ((heap ++ zeroBytes (roBase.toNat - heap.size) ++ roBA ++
        zeroBytes (spInit.toNat - (roBase.toNat + roBA.size))).data.toList.At 0#64) := by
    rw [hlistEq]
    have hm0 : Eq ((L1 ++ L2 ++ L3 ++ L4).At 0#64) ((L1 ++ L2 ++ L3 ++ L4).At 0#64) := rfl
    rw [hs1234, hs123, hs12] at hm0
    have hm1 : (((Eq (L1.At 0#64) ⋆ Eq (L2.At (BitVec.ofNat 64 heap.size))) ⋆
        (Eq roMem ⋆ Eq mPad)) ⋆
        region (BitVec.ofNat 64 (roBase.toNat + roBA.size))
          (spInit.toNat - (roBase.toNat + roBA.size))) ((L1 ++ L2 ++ L3 ++ L4).At 0#64) :=
      Std.ExtHashMap.sep_mono
        (fun _ h => Std.ExtHashMap.sep_mono (fun _ h' => h') (fun _ (hm : _ = _) => hm ▸ hroSep) h)
        (fun _ (hm : _ = _) => ⟨L4, hlen4, hm.symm⟩) hm0
    exact sep_cast hm1 (by ac_rfl)
  rcases sep_iff.mp hAt0 with ⟨m_full, mExtra, hu, hdj, hmFull, _⟩
  refine ⟨m_full, hmFull, memRefines_of_sep_left (R := fun _ => True)
    (byteArray_refines_at0 _ (hsz.symm ▸ hltU))
    (sep_iff.mpr ⟨m_full, mExtra, hu, hdj, rfl, trivial⟩)⟩

/-! ## 2. Unified `compileRo` Structural & `RB64S` Pipeline Soundness -/

private theorem optProg_fn_getElem?_ro (P : RB64.Prog) (truncSt4 : Bool)
    (protFn : RB64.Prog → Array (Array Bool) × Array Bool) {idx : Nat} {fn : RB64.FnInfo}
    (hget : P.fns[idx]? = some fn) :
    ∃ fn', (RB64.optProg P truncSt4 protFn).fns[idx]? = some fn' ∧
      fn'.arity = fn.arity ∧ fn'.retCount = fn.retCount := by
  have hi : idx < P.fns.size := (Array.getElem?_eq_some_iff.mp hget).1
  have hfnEq : P.fns[idx]'hi = fn := (Array.getElem?_eq_some_iff.mp hget).2
  obtain ⟨_, hsz, hfnSpec⟩ := RB64.optProg_fn_spec P truncSt4 protFn
  have hi' : idx < (RB64.optProg P truncSt4 protFn).fns.size := hsz.symm ▸ hi
  refine ⟨(RB64.optProg P truncSt4 protFn).fns[idx]'hi', Array.getElem?_eq_getElem hi', ?_⟩
  simpa [hfnEq] using hfnSpec idx hi

/-- Unified multi-entry refinement bundle for `compileRo` (no `ModuleNoStackAlloc` gate!). -/
public structure VerifiedModPropRo (M : Module) (P : Prog) : Prop where
  wf : Prog.wf P = true
  closed : P.closed = true
  fnSpec : ∀ {g : Fn}, g ∈ M.fns →
    ∃ idx info, P.findFn g.name = some idx ∧ P.fns[idx]? = some info ∧
      info.arity.toNat = g.as.length ∧ info.retCount.toNat = g.rs.length

/-- Structural invariants + `RB64.run → AVM.run` transport for `RB64.optRB64 R ... |> Prog.toFI`. -/
public theorem optRB64_toFI_transport {R : RB64.Prog}
    (hRwf : R.wf = true) (hRcl : R.closed = true)
    (useSlotAlloc : Bool := true) (useBlockOpt : Bool := true) (truncSt4 : Bool := true) :
    let P := (RB64.optRB64 R useSlotAlloc useBlockOpt truncSt4).toFI
    Prog.wf P = true ∧
    P.closed = true ∧
    P.roBase = R.roBase ∧
    (∀ nm idx info, R.findFn nm = some idx → R.fns[idx]? = some info →
      ∃ info', P.findFn nm = some idx ∧ P.fns[idx]? = some info' ∧
        info'.arity = info.arity ∧ info'.retCount = info.retCount) ∧
    (∀ entry args m m' res fuel,
      RB64.run R fuel (RB64.init R entry args m) = .done res m' →
      ∃ steps, AVM.run P steps (AVM.init P entry args m) = .done res m') := by
  let r1 := if useSlotAlloc then RB64.slotAlloc R else R
  let r2 := if useBlockOpt then RB64.optProg r1 truncSt4 RB64.fiKernelProt else r1
  have hr1Wf : r1.wf = true := by
    dsimp only [r1]; cases useSlotAlloc
    · exact hRwf
    · exact RB64.slotAlloc_wf R hRwf
  have hr1Cl : r1.closed = true := by
    dsimp only [r1]; cases useSlotAlloc
    · exact hRcl
    · exact RB64.slotAlloc_closed R hRcl
  have hr2Wf : r2.wf = true := by
    dsimp only [r2]; cases useBlockOpt
    · exact hr1Wf
    · exact RB64.optProg_wf r1 hr1Wf truncSt4 RB64.fiKernelProt
  have hr2Cl : r2.closed = true := by
    dsimp only [r2]; cases useBlockOpt
    · exact hr1Cl
    · exact RB64.optProg_closed r1 hr1Cl truncSt4 RB64.fiKernelProt
  have hro1 : r1.roBase = R.roBase := by
    dsimp only [r1]; cases useSlotAlloc
    · rfl
    · exact RB64.slotAlloc_roBase R
  have hro2 : r2.roBase = R.roBase := by
    dsimp only [r2]; cases useBlockOpt
    · exact hro1
    · exact (RB64.optProg_roBase r1 truncSt4 RB64.fiKernelProt).trans hro1
  refine ⟨RB64.prog_toFI_wf hr2Wf, RB64.prog_toFI_closed hr2Cl, hro2, ?_, ?_⟩
  · intro nm idx rInfo hRfind hRget
    have ⟨h1Find, info1, h1Get, h1Ar, h1Rc⟩ :
        r1.findFn nm = some idx ∧
          ∃ info1, r1.fns[idx]? = some info1 ∧ info1.arity = rInfo.arity ∧
            info1.retCount = rInfo.retCount := by
      dsimp only [r1]; cases useSlotAlloc
      · exact ⟨hRfind, rInfo, hRget, rfl, rfl⟩
      · exact RB64.slotAlloc_fn_spec R nm hRfind hRget
    have ⟨h2Find, info2, h2Get, h2Ar, h2Rc⟩ :
        r2.findFn nm = some idx ∧
          ∃ info2, r2.fns[idx]? = some info2 ∧ info2.arity = info1.arity ∧
            info2.retCount = info1.retCount := by
      dsimp only [r2]; cases useBlockOpt
      · exact ⟨h1Find, info1, h1Get, rfl, rfl⟩
      · obtain ⟨i2, hg2, har2, hrc2⟩ := optProg_fn_getElem?_ro r1 truncSt4 RB64.fiKernelProt h1Get
        exact ⟨by
            simp only [↓reduceIte]
            rw [RB64.optProg_findFn _ nm truncSt4 RB64.fiKernelProt, h1Find],
          i2, hg2, har2, hrc2⟩
    exact ⟨info2, h2Find, h2Get, h2Ar.trans h1Ar, h2Rc.trans h1Rc⟩
  · intro entry args m m' res fuel h0
    obtain ⟨s1, h1⟩ : ∃ steps, RB64.run r1 steps (RB64.init r1 entry args m) = .done res m' := by
      dsimp only [r1]; cases useSlotAlloc
      · exact ⟨fuel, h0⟩
      · exact RB64.slotAlloc_sound hRwf hRcl h0
    obtain ⟨s2, h2⟩ : ∃ steps, RB64.run r2 steps (RB64.init r2 entry args m) = .done res m' := by
      dsimp only [r2]; cases useBlockOpt
      · exact ⟨s1, h1⟩
      · exact RB64.optProg_sound hr1Wf truncSt4 RB64.fiKernelProt h1
    exact ⟨s2, (RB64.toFI_run_eq hr2Wf hr2Cl s2 entry args m).trans h2⟩

private theorem compileRo_inv {M : Module} {roBase spInit : UInt64} {P : Prog}
    (hc : compileRo M roBase spInit = .ok P) :
    ∃ R, QbeToRB64.compileModuleRo M roBase spInit = .ok R ∧
      P = (RB64.optRB64 R true true true).toFI := by
  unfold compileRo RB64.compileModuleRoOpt at hc
  cases hC : QbeToRB64.compileModuleRo M roBase spInit with
  | error _ => rw [hC] at hc; cases hc
  | ok R => rw [hC] at hc; injection hc with hP; exact ⟨R, rfl, hP.symm⟩

public theorem compileRo_verifiedModProp {M : Module} {roBase spInit : UInt64} {P : Prog}
    (hc : compileRo M roBase spInit = .ok P) :
    VerifiedModPropRo M P ∧ P.roBase = roBase := by
  obtain ⟨R, hC, rfl⟩ := compileRo_inv hc
  obtain ⟨hRwf, hRcl, _, hRro, _, _, hRfn⟩ := RB64.compileModuleRo_wf hC
  obtain ⟨hPwf, hPcl, hPro, hPfn, _⟩ := optRB64_toFI_transport hRwf hRcl true true true
  refine ⟨⟨hPwf, hPcl, fun hg => ?_⟩, hPro.trans hRro⟩
  obtain ⟨idx, rInfo, hRfind, hRget, hRar, hRrc, _⟩ := hRfn hg
  obtain ⟨pInfo, hPfind, hPget, hPar, hPrc⟩ := hPfn _ idx rInfo hRfind hRget
  exact ⟨idx, pInfo, hPfind, hPget, by rw [hPar]; exact hRar, by rw [hPrc]; exact hRrc⟩

public theorem compileRo_wf {M : Module} {roBase spInit : UInt64} {P : Prog}
    (hc : compileRo M roBase spInit = .ok P) : Prog.wf P = true :=
  (compileRo_verifiedModProp hc).1.wf

public theorem compileRo_closed {M : Module} {roBase spInit : UInt64} {P : Prog}
    (hc : compileRo M roBase spInit = .ok P) : P.closed = true :=
  (compileRo_verifiedModProp hc).1.closed

public theorem compileRo_roBase {M : Module} {roBase spInit : UInt64} {P : Prog}
    (hc : compileRo M roBase spInit = .ok P) : P.roBase = roBase :=
  (compileRo_verifiedModProp hc).2

/-- Unified `wpRoInd` → `AVM.run` soundness through `compileRo` (`RB64S` pipeline, `<= std3`). -/
public theorem compileRo_wpRoInd_acyclic_avm_sound {M : Module} {roBase spInit : UInt64}
    {R : RB64.Prog} (hC : QbeToRB64.compileModuleRo M roBase spInit = .ok R)
    {ro : RoState} {roTable : List RoEntry} {roSize : Nat} {Γ : Env} {Ψ : CodeSpecEnv}
    (hbuild : buildRoTable M.rodata = .ok (roTable, roSize))
    (hRoAgree : RB64.RoLayoutAgree M ro roTable roBase)
    (hAcyc : RB64.AcyclicModuleRoInd M ro Γ Ψ)
    {fnIdx spLo : Nat} {fn : Fn} (hfnIdx : M.fns[fnIdx]? = some fn)
    {args : Tup Val fn.as} {m_heap m_full : Mem 64} {Q : Post fn.rs}
    (hbud : spLo + R.totalStackBytes ≤ spInit.toNat)
    (hmem : (Eq ro.mem ⋆ Eq m_heap ⋆ region (BitVec.ofNat 64 spLo) (spInit.toNat - spLo)) m_full)
    (hspec : Γ fn.name fn.as fn.rs args m_heap Q (fun _ _ _ _ => False)) :
    let P := (RB64.optRB64 R true true true).toFI
    ∃ (steps : Nat) (rets : Tup Val fn.rs) (m_heap' m_full' : Mem 64),
      AVM.run P steps (AVM.init P fn.name (encTup args) m_full) = .done (encTup rets) m_full' ∧
      (Eq ro.mem ⋆ Eq m_heap' ⋆ region (BitVec.ofNat 64 spLo) (spInit.toNat - spLo)) m_full' ∧
      Q rets m_heap' := by
  obtain ⟨hRwf, hRcl, _⟩ := RB64.compileModuleRo_wf hC
  obtain ⟨_, _, _, _, hTrans⟩ := optRB64_toFI_transport hRwf hRcl true true true
  obtain ⟨stepsR, rets, m_heap', m_full', hrunR, hmOut, hQ⟩ :=
    RB64.compileModuleRo_wpRoInd_acyclic hC hbuild hRoAgree hAcyc hfnIdx hbud hmem hspec
  obtain ⟨stepsP, hrunP⟩ := hTrans fn.name (encTup args) m_full m_full' (encTup rets) stepsR hrunR
  exact ⟨stepsP, rets, m_heap', m_full', hrunP, hmOut, hQ⟩

/-- Direct operational `interpFuncRoFull` → `AVM.run` soundness through `compileRo`
(supports arbitrary recursion & mutual indirect recursion for `ModuleNoStackAlloc`, `<= std3`). -/
public theorem compileRo_interpRo_avm_sound {M : Module} {roBase spInit : UInt64} {P : Prog}
    (hc : compileRo M roBase spInit = .ok P) [hno : ModuleNoStackAlloc M]
    {ro : RoState} {roTable : List RoEntry} {roSize : Nat}
    (hbuild : buildRoTable M.rodata = .ok (roTable, roSize))
    (hRoAgree : RB64.RoLayoutAgree M ro roTable roBase)
    {fn : Fn} {fuel : Nat} {args : Tup Val fn.as} {m m' : Mem 64} {res : Tup Val fn.rs}
    {sp : Nat} (hfn : fn ∈ M.fns) (hdisj : m.inter ro.mem = ∅)
    (hinterp : interpFuncRoFull M ro (RoCodeMap.ofModule M) fuel fn.body args m sp = .ok res m') :
    m'.inter ro.mem = ∅ ∧
    ∃ steps, AVM.run P steps (AVM.init P fn.name (encTup args) (roLoadMem ro.mem m)) =
      .done (encTup res) (roLoadMem ro.mem m') := by
  obtain ⟨R, hC, rfl⟩ := compileRo_inv hc
  obtain ⟨hRwf, hRcl, _⟩ := RB64.compileModuleRo_wf hC
  obtain ⟨_, _, _, _, hTrans⟩ := optRB64_toFI_transport hRwf hRcl true true true
  obtain ⟨hdisj', stepsR, hrunR⟩ :=
    RB64.compileModuleRo_interpRo_sound hC hbuild hRoAgree hfn hdisj hinterp
  obtain ⟨stepsP, hrunP⟩ := hTrans fn.name (encTup args) (roLoadMem ro.mem m)
    (roLoadMem ro.mem m') (encTup res) stepsR hrunR
  exact ⟨hdisj', stepsP, hrunP⟩

/-- Fuel-free `VM.SafeHalts`, `VM.runSafe`, and `Pack64VM.runPackedSafe` refinement for
`AcyclicModuleRoInd` compiled via `compileModuleRo` + `optRB64` + `toFI` + `packProg` (`<= std3`).
-/
public theorem compileRo_pack64_sound {M : Module} {roBase spInit : UInt64} {R : RB64.Prog}
    (hC : QbeToRB64.compileModuleRo M roBase spInit = .ok R)
    {ro : RoState} {roTable : List RoEntry} {roSize : Nat} {Γ : Env} {Ψ : CodeSpecEnv}
    (hbuild : buildRoTable M.rodata = .ok (roTable, roSize))
    (hRoAgree : RB64.RoLayoutAgree M ro roTable roBase)
    (hAcyc : RB64.AcyclicModuleRoInd M ro Γ Ψ)
    {fnIdx spLo : Nat} {fn : Fn} (hfnIdx : M.fns[fnIdx]? = some fn)
    (args : Tup Val fn.as) (mem0 : ByteArray) (hmemSz : mem0.size < USize.size)
    (pp : PackedProg) (hchk : checkPacked (RB64.optRB64 R true true true).toFI pp = true)
    {m_heap m_full : Mem 64} {Q : Post fn.rs}
    (hbud : spLo + R.totalStackBytes ≤ spInit.toNat)
    (hmem : (Eq ro.mem ⋆ Eq m_heap ⋆ region (BitVec.ofNat 64 spLo) (spInit.toNat - spLo)) m_full)
    (href0 : MemRefines mem0 m_full)
    (hspec : Γ fn.name fn.as fn.rs args m_heap Q (fun _ _ _ _ => False)) :
    let P := (RB64.optRB64 R true true true).toFI
    let entryIdx := (P.findFn fn.name).getD 0
    let entryInfo := P.fns[entryIdx]?.getD default
    let s0 := initVMState entryInfo (encTup args) mem0
    ∃ (hs : VM.SafeHalts P s0) (rets : Tup Val fn.rs) (m_heap' m_full' : Mem 64),
      let res := runPackedSafe P pp hchk s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs
      res.1 = encTup rets ∧
      res.2.size = mem0.size ∧
      MemRefines res.2 m_full' ∧
      (Eq ro.mem ⋆ Eq m_heap' ⋆ region (BitVec.ofNat 64 spLo) (spInit.toNat - spLo)) m_full' ∧
      Q rets m_heap' := by
  have hfnMem : fn ∈ M.fns := List.mem_of_getElem? hfnIdx
  obtain ⟨hRwf, hRcl, _, _, _, _, hRfn⟩ := RB64.compileModuleRo_wf hC
  obtain ⟨hPwf, hPcl, _, hPfn, _⟩ := optRB64_toFI_transport hRwf hRcl true true true
  obtain ⟨stepsP, rets, m_heap', m_full', hrunP, hmOut, hQ⟩ :=
    compileRo_wpRoInd_acyclic_avm_sound hC hbuild hRoAgree hAcyc hfnIdx hbud hmem hspec
  obtain ⟨idx, rInfo, hRfind, hRget, hRar, _⟩ := hRfn hfnMem
  obtain ⟨pInfo, hPfind, hPget, hPar, _⟩ := hPfn fn.name idx rInfo hRfind hRget
  let P := (RB64.optRB64 R true true true).toFI
  let entryIdx := (P.findFn fn.name).getD 0
  let entryInfo := P.fns[entryIdx]?.getD default
  have hidxEq : entryIdx = idx := by dsimp only [entryIdx, P]; simp [hPfind]
  have hfindP' : P.findFn fn.name = some entryIdx := by rw [hidxEq]; exact hPfind
  have hentryP' : P.fns[entryIdx]? = some entryInfo := by
    dsimp only [entryInfo, P]; rw [hidxEq, hPget]; rfl
  have hinfoEq : entryInfo = pInfo := by dsimp only [entryInfo, P]; rw [hidxEq, hPget]; rfl
  have hargsLen : (encTup args).length ≤ entryInfo.arity.toNat := by
    rw [encTup_length, hinfoEq, hPar, hRar]; exact Nat.le_refl _
  have hrel0 := stateRel_of_init hPwf hPcl hfindP' hentryP' hargsLen hmemSz href0
  obtain ⟨hs, hrsEq, hrefOut⟩ := vm_refines hPwf hrel0 hrunP
  let s0 := initVMState entryInfo (encTup args) mem0
  have hszOut : (VM.runSafe P s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs).2.size =
      mem0.size := runSafe_mem_size hs
  have hpackEq := Pack64VM.runPackedSafe_sound P pp hchk
    s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs
  exact ⟨hs, rets, m_heap', m_full',
    (congrArg Prod.fst hpackEq).trans hrsEq,
    (congrArg (fun p => p.2.size) hpackEq).trans hszOut,
    (congrArg Prod.snd hpackEq) ▸ hrefOut,
    hmOut, hQ⟩

/-! ## 3. Constructive Proof-Carrying `Pack64VM` Runner (`VM.checkSafeHalts`, `execPack64Ro`) -/

private def checkSliceOkRo (hi : ByteArray) (base count : UInt16) :
    Option (PLift (Frame.SliceOk hi base count)) :=
  if h1 : base.toNat + count.toNat ≤ 65536 then
    if h2 : (base.toNat + count.toNat) * 8 ≤ hi.size then
      some ⟨⟨h1, fun i hiLt => by omega⟩⟩
    else none
  else none

private def checkInstrSafeRo (P : Prog) (s : VM.State) (hhi : s.hi.size < USize.size)
    (ins : Instr) : Option (PLift (VM.InstrSafe P s ins)) :=
  let ok1 (a : Slot) : Option (PLift (Frame.SlotOk s.hi a)) :=
    if h : a.toNat * 8 + 7 < s.hi.size then some ⟨h⟩ else none
  let ok2 (a b : Slot) : Option (PLift (Frame.SlotOk s.hi a ∧ Frame.SlotOk s.hi b)) :=
    match ok1 a, ok1 b with
    | some ⟨ha⟩, some ⟨hb⟩ => some ⟨⟨ha, hb⟩⟩
    | _, _ => none
  let ok3 (a b c : Slot) :
      Option (PLift (Frame.SlotOk s.hi a ∧ Frame.SlotOk s.hi b ∧ Frame.SlotOk s.hi c)) :=
    match ok1 a, ok2 b c with
    | some ⟨ha⟩, some ⟨hbc⟩ => some ⟨⟨ha, hbc⟩⟩
    | _, _ => none
  let ok4 (a b c d : Slot) : Option (PLift
      (Frame.SlotOk s.hi a ∧ Frame.SlotOk s.hi b ∧ Frame.SlotOk s.hi c ∧ Frame.SlotOk s.hi d)) :=
    match ok1 a, ok3 b c d with
    | some ⟨ha⟩, some ⟨hbcd⟩ => some ⟨⟨ha, hbcd⟩⟩
    | _, _ => none
  let ok5 (a b c d e : Slot) : Option (PLift (Frame.SlotOk s.hi a ∧ Frame.SlotOk s.hi b ∧
      Frame.SlotOk s.hi c ∧ Frame.SlotOk s.hi d ∧ Frame.SlotOk s.hi e)) :=
    match ok1 a, ok4 b c d e with
    | some ⟨ha⟩, some ⟨hbcde⟩ => some ⟨⟨ha, hbcde⟩⟩
    | _, _ => none
  match ins with
  | .addM d a b _ | .subM d a b _ | .mulM d a b _
  | .and d a b | .or d a b | .xor d a b
  | .shlM d a b _ _ | .lshr d a b _ | .ashr d a b _ _
  | .rotl d a b _ _ | .rotr d a b _ _
  | .cmp _ d a b _ | .udiv0 d a b | .sdiv0 d a b _ _ => ok3 d a b
  | .negM d a _ | .notM d a _ | .addI d a _ _ | .subI d a _ _ | .mulI d a _ _
  | .andI d a _ | .orI d a _ | .xorI d a _
  | .shlI d a _ _ | .lshrI d a _ | .ashrI d a _ _ _
  | .rotlI d a _ _ _ | .rotrI d a _ _ _
  | .mov d a | .cmpI _ d a _ _ | .zext d a | .sext d a _ _ | .trunc d a _
  | .clz d a _ | .ctz d a _ | .popcnt d a | .bswap d a _ => ok2 d a
  | .movI d _ | .stackAddr d _ | .roAddr d _ | .jnz d _
  | .jeqI d _ _ | .jneI d _ _ | .jtst d _ _ | .jntst d _ _ | .jsgt8 d _ | .jslt8 d _ => ok1 d
  | .jeq a b _ | .jne a b _ | .jult a b _ | .juge a b _ | .incjlt a b _ => ok2 a b
  | .select d c a b | .umulw d c a b _ _ | .smulw d c a b _ _ _ => ok4 d c a b
  | .addc d0 d1 a b c _ _ | .subb d0 d1 a b c _ => ok5 d0 d1 a b c
  | .jmp _ => some ⟨trivial⟩
  | .trap => none
  | .udiv d a b | .urem d a b =>
    match ok3 d a b with
    | some ⟨⟨hd, ha, hb⟩⟩ =>
      if hnz : Frame.get s.hi b hb hhi ≠ 0 then some ⟨⟨hd, ha, hb, fun _ _ => hnz⟩⟩ else none
    | none => none
  | .sdiv d a b sh m =>
    match ok3 d a b with
    | some ⟨⟨hd, ha, hb⟩⟩ =>
      if hok : (evalSdiv sh m (Frame.get s.hi a ha hhi) (Frame.get s.hi b hb hhi)).isSome then
        some ⟨⟨hd, ha, hb, fun _ _ _ => hok⟩⟩
      else none
    | none => none
  | .srem d a b sh m =>
    match ok3 d a b with
    | some ⟨⟨hd, ha, hb⟩⟩ =>
      if hok : (evalSrem sh m (Frame.get s.hi a ha hhi) (Frame.get s.hi b hb hhi)).isSome then
        some ⟨⟨hd, ha, hb, fun _ _ _ => hok⟩⟩
      else none
    | none => none
  | .ld1 d a _ | .st1 d a =>
    match ok2 d a with
    | some ⟨⟨hd, ha⟩⟩ =>
      if hm : (Frame.get s.hi a ha hhi).toUSize.toNat < s.mem.size then
        some ⟨⟨hd, ha, fun _ _ => hm⟩⟩
      else none
    | none => none
  | .ld2 d a _ | .st2 d a =>
    match ok2 d a with
    | some ⟨⟨hd, ha⟩⟩ =>
      if hm : (Frame.get s.hi a ha hhi).toUSize.toNat + 1 < s.mem.size then
        some ⟨⟨hd, ha, fun _ _ => hm⟩⟩
      else none
    | none => none
  | .ld4 d a _ | .st4 d a =>
    match ok2 d a with
    | some ⟨⟨hd, ha⟩⟩ =>
      if hm : (Frame.get s.hi a ha hhi).toUSize.toNat + 3 < s.mem.size then
        some ⟨⟨hd, ha, fun _ _ => hm⟩⟩
      else none
    | none => none
  | .ld8 d a _ | .st8 d a =>
    match ok2 d a with
    | some ⟨⟨hd, ha⟩⟩ =>
      if hm : (Frame.get s.hi a ha hhi).toUSize.toNat + 7 < s.mem.size then
        some ⟨⟨hd, ha, fun _ _ => hm⟩⟩
      else none
    | none => none
  | .ldBool d a =>
    match ok2 d a with
    | some ⟨⟨hd, ha⟩⟩ =>
      if hm : (Frame.get s.hi a ha hhi).toUSize.toNat < s.mem.size then
        if hb : ld1 s.mem (Frame.get s.hi a ha hhi).toUSize hm ≤ 1 then
          some ⟨⟨hd, ha, fun _ _ => ⟨hm, hb⟩⟩⟩
        else none
      else none
    | none => none
  | .ld4x d b i disp _ | .st4x d b i disp =>
    match ok3 d b i with
    | some ⟨⟨hd, hb, hi⟩⟩ =>
      if hm : (Frame.get s.hi b hb hhi + (Frame.get s.hi i hi hhi <<< 2) +
          disp).toUSize.toNat + 3 < s.mem.size then
        some ⟨⟨hd, hb, hi, fun _ _ _ => hm⟩⟩
      else none
    | none => none
  | .ld1x d b i disp _ | .st1x d b i disp =>
    match ok3 d b i with
    | some ⟨⟨hd, hb, hi⟩⟩ =>
      if hm : (Frame.get s.hi b hb hhi + Frame.get s.hi i hi hhi + disp).toUSize.toNat <
          s.mem.size then
        some ⟨⟨hd, hb, hi, fun _ _ _ => hm⟩⟩
      else none
    | none => none
  | .ld8d d b disp _ | .st8d d b disp =>
    match ok2 d b with
    | some ⟨⟨hd, hb⟩⟩ =>
      if hm : (Frame.get s.hi b hb hhi + disp).toUSize.toNat + 7 < s.mem.size then
        some ⟨⟨hd, hb, fun _ _ => hm⟩⟩
      else none
    | none => none
  | .ld8x d b i disp _ | .st8x d b i disp =>
    match ok3 d b i with
    | some ⟨⟨hd, hb, hi⟩⟩ =>
      if hm : (Frame.get s.hi b hb hhi + (Frame.get s.hi i hi hhi <<< 3) +
          disp).toUSize.toNat + 7 < s.mem.size then
        some ⟨⟨hd, hb, hi, fun _ _ _ => hm⟩⟩
      else none
    | none => none
  | .ld4d d b disp _ | .st4d d b disp =>
    match ok2 d b with
    | some ⟨⟨hd, hb⟩⟩ =>
      if hm : (Frame.get s.hi b hb hhi + disp).toUSize.toNat + 3 < s.mem.size then
        some ⟨⟨hd, hb, fun _ _ => hm⟩⟩
      else none
    | none => none
  | .ld1d d b disp _ | .st1d d b disp =>
    match ok2 d b with
    | some ⟨⟨hd, hb⟩⟩ =>
      if hm : (Frame.get s.hi b hb hhi + disp).toUSize.toNat < s.mem.size then
        some ⟨⟨hd, hb, fun _ _ => hm⟩⟩
      else none
    | none => none
  | .jvgt b i _ | .jvge b i _ =>
    match ok2 b i with
    | some ⟨⟨hb, hi⟩⟩ =>
      if hm : (Frame.get s.hi b hb hhi + Frame.get s.hi i hi hhi).toUSize.toNat < s.mem.size then
        some ⟨⟨hb, hi, fun _ _ _ => hm⟩⟩
      else none
    | none => none
  | .call fnIdx argBase _ =>
    if hfn : fnIdx.toNat < P.fns.size then
      let callee := P.fns[fnIdx.toNat]'hfn
      if har : callee.arity.toNat ≤ callee.numSlots.toNat then
        match checkSliceOkRo s.hi argBase callee.arity with
        | some ⟨hsl⟩ => some ⟨⟨hfn, fun _ => ⟨hsl, har⟩⟩⟩
        | none => none
      else none
    else none
  | .callTable tblIdx idxSlot argBase _ arity retCount =>
    match ok1 idxSlot with
    | some ⟨hidx⟩ =>
      if htbl : tblIdx.toNat < P.callTables.size then
        let vidx := Frame.get s.hi idxSlot hidx hhi
        let tbl := P.callTables[tblIdx.toNat]'htbl
        if hv32 : vidx.toNat < 2 ^ 32 then
          if hv : vidx.toNat < tbl.size then
            let fnIdx := tbl[vidx.toNat]'hv
            if hfn : fnIdx.toNat < P.fns.size then
              let callee := P.fns[fnIdx.toNat]'hfn
              if hsig : callee.arity = arity ∧ callee.retCount = retCount ∧
                  callee.arity.toNat ≤ callee.numSlots.toNat then
                match checkSliceOkRo s.hi argBase callee.arity with
                | some ⟨hsl⟩ =>
                  some ⟨⟨hidx, htbl, fun _ _ _ =>
                    ⟨hv32, hv, fun _ => ⟨hfn, fun _ => ⟨hsig.1, hsig.2.1, hsl, hsig.2.2⟩⟩⟩⟩⟩
                | none => none
              else none
            else none
          else none
        else none
      else none
    | none => none
  | .callInd ptrSlot argBase _ arity retCount =>
    match ok1 ptrSlot with
    | some ⟨hptr⟩ =>
      let vptr := Frame.get s.hi ptrSlot hptr hhi
      let fnIdx := (vptr >>> 3).toUInt32
      if hdec : decodeFnHandle? vptr = some fnIdx then
        if hfn : fnIdx.toNat < P.fns.size then
          let callee := P.fns[fnIdx.toNat]'hfn
          if hsig : callee.arity = arity ∧ callee.retCount = retCount ∧
              callee.arity.toNat ≤ callee.numSlots.toNat then
            match checkSliceOkRo s.hi argBase callee.arity with
            | some ⟨hsl⟩ =>
              some ⟨⟨hptr, fun _ _ =>
                ⟨hdec, hfn, fun _ => ⟨hsig.1, hsig.2.1, hsl, hsig.2.2⟩⟩⟩⟩
            | none => none
          else none
        else none
      else none
    | none => none
  | .ret resBase =>
    match checkSliceOkRo s.hi resBase s.retCount with
    | some ⟨hsl⟩ =>
      match hs : s.stk with
      | [] => some ⟨⟨hsl, by simp [hs]⟩⟩
      | saved :: _ =>
        if hsh : saved.hi.size < USize.size then
          match checkSliceOkRo saved.hi saved.retBase s.retCount with
          | some ⟨hssl⟩ => some ⟨⟨hsl, by simp [hs]; exact ⟨hsh, hssl⟩⟩⟩
          | none => none
        else none
    | none => none

/-- Constructive single-step `VM.SafeStep` checker on unboxed `ByteArray` `VM.State` (`<= std3`),
covering the full unified ISA including `.roAddr` and `.callInd`. -/
public def VM.checkSafeStep (P : Prog) (s : VM.State) : Option (PLift (VM.SafeStep P s)) :=
  if hpc : s.pc.toNat < P.code.size then
    if hmem : s.mem.size < USize.size then
      if hhi : s.hi.size < USize.size then
        match checkInstrSafeRo P s hhi (P.code.uget s.pc hpc) with
        | some ⟨hins⟩ => some ⟨⟨hpc, hmem, hhi, hins⟩⟩
        | none => none
      else none
    else none
  else none

/-- Constructive bounded `VM.SafeHalts` certificate builder (`<= std3`). -/
public def VM.checkSafeHalts (P : Prog) : Nat → (s : VM.State) → Option (PLift (VM.SafeHalts P s))
  | 0, _ => none
  | fuel + 1, s =>
    match VM.checkSafeStep P s with
    | none => none
    | some ⟨hs⟩ =>
      match hstep : VM.stepSafe P s hs with
      | .done rs m => some ⟨⟨0, .zero hs ⟨rs, m, hstep⟩⟩⟩
      | .next s' =>
        match VM.checkSafeHalts P fuel s' with
        | none => none
        | some ⟨hsh⟩ =>
          some ⟨let ⟨n, hn⟩ := hsh
                ⟨n + 1, .succ hs (fun s1 h1 => by cases hstep.symm.trans h1; exact hn)⟩⟩

/-- Compile `M` via `compileRo M roBase spInit`, pack (`packProg`), validate `checkPacked = true`,
construct `VM.SafeHalts` via `VM.checkSafeHalts`, and execute `Pack64VM.runPackedSafe` on `mem0`. -/
public def execPack64RoRaw (M : Module) (roBase spInit : UInt64) (fnName : String)
    (args : List UInt64) (mem0 : ByteArray) (fuel : Nat) :
    Option (List UInt64 × ByteArray) :=
  match compileRo M roBase spInit with
  | .error _ => none
  | .ok prog =>
    let pp := packProg prog
    if hchk : checkPacked prog pp = true then
      match prog.findFn fnName with
      | none => none
      | some idx =>
        match prog.fns[idx]? with
        | none => none
        | some info =>
          let s0 := initVMState info args mem0
          match VM.checkSafeHalts prog fuel s0 with
          | none => none
          | some ⟨hs⟩ =>
            some (runPackedSafe prog pp hchk s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs)
    else none

/-- High-level end-to-end unified runner: places `M.rodata`/`.data.rel.ro` at 4 KiB-aligned
`roBase := alignUp heap.size 4096`, allocates `stackBytes` above it, compiles via `compileRo`,
packs & validates `Pack64`, and runs `Pack64VM.runPackedSafe`. -/
public def execPack64Ro (M : Module) (fnName : String) (args : List UInt64)
    (heap : ByteArray) (stackBytes fuel : Nat) : Except String (List UInt64 × ByteArray) := do
  let roBaseNat := alignUp heap.size 4096
  let roBase := UInt64.ofNat roBaseNat
  let (roBA, _, roSize) ← materializeRodataBytes M roBase
  let spLo := stackAlignUp (roBaseNat + roSize) 16
  let spInitNat := stackAlignUp (spLo + stackBytes) 16
  let spInit := UInt64.ofNat spInitNat
  let mem0 ← initMemRo heap roBA roBase spInit
  match execPack64RoRaw M roBase spInit fnName args mem0 fuel with
  | some out => .ok out
  | none => .error "execPack64Ro: compileRo / checkPacked / checkSafeHalts failed"

/-- Soundness of `execPack64RoRaw`: whenever `execPack64RoRaw` returns `some (rawRets, memOut)`
on a verified `AcyclicModuleRoInd M ro Γ Ψ`, `(rawRets, memOut)` satisfies `Q rets m_heap'` and
preserves `ro.mem` + the guest stack region `[spLo, spInit.toNat)`. -/
public theorem execPack64RoRaw_sound {M : Module} {roBase spInit : UInt64} {R : RB64.Prog}
    (hC : QbeToRB64.compileModuleRo M roBase spInit = .ok R)
    {ro : RoState} {roTable : List RoEntry} {roSize : Nat} {Γ : Env} {Ψ : CodeSpecEnv}
    (hbuild : buildRoTable M.rodata = .ok (roTable, roSize))
    (hRoAgree : RB64.RoLayoutAgree M ro roTable roBase)
    (hAcyc : RB64.AcyclicModuleRoInd M ro Γ Ψ)
    {fnIdx spLo : Nat} {fn : Fn} (hfnIdx : M.fns[fnIdx]? = some fn)
    (args : Tup Val fn.as) (mem0 : ByteArray) (hmemSz : mem0.size < USize.size) (fuel : Nat)
    {m_heap m_full : Mem 64} {Q : Post fn.rs}
    (hbud : spLo + R.totalStackBytes ≤ spInit.toNat)
    (hmem : (Eq ro.mem ⋆ Eq m_heap ⋆ region (BitVec.ofNat 64 spLo) (spInit.toNat - spLo)) m_full)
    (href0 : MemRefines mem0 m_full)
    (hspec : Γ fn.name fn.as fn.rs args m_heap Q (fun _ _ _ _ => False))
    {rawRets : List UInt64} {memOut : ByteArray}
    (hexec : execPack64RoRaw M roBase spInit fn.name (encTup args) mem0 fuel =
      some (rawRets, memOut)) :
    ∃ (rets : Tup Val fn.rs) (m_heap' m_full' : Mem 64),
      rawRets = encTup rets ∧
      memOut.size = mem0.size ∧
      MemRefines memOut m_full' ∧
      (Eq ro.mem ⋆ Eq m_heap' ⋆ region (BitVec.ofNat 64 spLo) (spInit.toNat - spLo)) m_full' ∧
      Q rets m_heap' := by
  have hcomp : compileRo M roBase spInit = .ok (RB64.optRB64 R true true true).toFI := by
    unfold compileRo RB64.compileModuleRoOpt; rw [hC]
  unfold execPack64RoRaw at hexec
  rw [hcomp] at hexec; dsimp only at hexec
  split at hexec; rotate_left; cases hexec
  next hchk =>
  let P := (RB64.optRB64 R true true true).toFI
  obtain ⟨hs0, rets, m_heap', m_full', hrs, hsz, href, hmOut, hQ⟩ :=
    compileRo_pack64_sound hC hbuild hRoAgree hAcyc hfnIdx args mem0 hmemSz
      (packProg P) hchk hbud hmem href0 hspec
  have hfnMem : fn ∈ M.fns := List.mem_of_getElem? hfnIdx
  obtain ⟨hRwf, hRcl, _, _, _, _, hRfn⟩ := RB64.compileModuleRo_wf hC
  obtain ⟨_, _, _, hPfn, _⟩ := optRB64_toFI_transport hRwf hRcl true true true
  obtain ⟨idx, rInfo, hRfind, hRget, _⟩ := hRfn hfnMem
  obtain ⟨pInfo, hPfind, hPget, _⟩ := hPfn fn.name idx rInfo hRfind hRget
  have hPfind' : P.findFn fn.name = some idx := hPfind
  have hPget' : P.fns[idx]? = some pInfo := hPget
  change (match P.findFn fn.name with
    | none => none
    | some i =>
      match P.fns[i]? with
      | none => none
      | some info =>
        let s0 := initVMState info (encTup args) mem0
        match VM.checkSafeHalts P fuel s0 with
        | none => none
        | some ⟨hs⟩ =>
          some (runPackedSafe P (packProg P) hchk s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs)) =
    some (rawRets, memOut) at hexec
  rw [hPfind'] at hexec; dsimp only at hexec
  rw [hPget'] at hexec; dsimp only at hexec
  let sIdx := initVMState pInfo (encTup args) mem0
  cases hch : VM.checkSafeHalts P fuel sIdx with
  | none =>
    dsimp only [sIdx] at hch; rw [hch] at hexec; cases hexec
  | some pHs =>
    rcases pHs with ⟨hsExec⟩
    dsimp only [sIdx] at hch hsExec
    rw [hch] at hexec; injection hexec with hOutEq
    have hs0Eq : initVMState (P.fns[(P.findFn fn.name).getD 0]?.getD default) (encTup args) mem0 =
        initVMState pInfo (encTup args) mem0 := by
      simp [hPfind', hPget']
    have hPackSame :
        runPackedSafe P (packProg P) hchk
          (initVMState pInfo (encTup args) mem0).pc
          (initVMState pInfo (encTup args) mem0).lo
          (initVMState pInfo (encTup args) mem0).hi
          (initVMState pInfo (encTup args) mem0).mem
          (initVMState pInfo (encTup args) mem0).stk
          (initVMState pInfo (encTup args) mem0).retCount hsExec =
        runPackedSafe P (packProg P) hchk
          (initVMState (P.fns[(P.findFn fn.name).getD 0]?.getD default) (encTup args) mem0).pc
          (initVMState (P.fns[(P.findFn fn.name).getD 0]?.getD default) (encTup args) mem0).lo
          (initVMState (P.fns[(P.findFn fn.name).getD 0]?.getD default) (encTup args) mem0).hi
          (initVMState (P.fns[(P.findFn fn.name).getD 0]?.getD default) (encTup args) mem0).mem
          (initVMState (P.fns[(P.findFn fn.name).getD 0]?.getD default) (encTup args) mem0).stk
          (initVMState (P.fns[(P.findFn fn.name).getD 0]?.getD default) (encTup args) mem0).retCount
          hs0 := by
      rw [Pack64VM.runPackedSafe_sound, Pack64VM.runPackedSafe_sound]
      generalize hsA :
          initVMState (P.fns[(P.findFn fn.name).getD 0]?.getD default) (encTup args) mem0 =
            sA at hs0 hs0Eq ⊢
      subst hs0Eq
      exact runSafe_irrel hsExec hs0
    rw [hPackSame] at hOutEq
    have hmemOutEq :
        (runPackedSafe P (packProg P) hchk
          (initVMState (P.fns[(P.findFn fn.name).getD 0]?.getD default) (encTup args) mem0).pc
          (initVMState (P.fns[(P.findFn fn.name).getD 0]?.getD default) (encTup args) mem0).lo
          (initVMState (P.fns[(P.findFn fn.name).getD 0]?.getD default) (encTup args) mem0).hi
          (initVMState (P.fns[(P.findFn fn.name).getD 0]?.getD default) (encTup args) mem0).mem
          (initVMState (P.fns[(P.findFn fn.name).getD 0]?.getD default) (encTup args) mem0).stk
          (initVMState (P.fns[(P.findFn fn.name).getD 0]?.getD default) (encTup args) mem0).retCount
          hs0).2 = memOut := congrArg Prod.snd hOutEq
    exact ⟨rets, m_heap', m_full',
      (congrArg Prod.fst hOutEq).symm.trans hrs,
      (congrArg (fun p => p.2.size) hOutEq).symm.trans hsz,
      hmemOutEq ▸ href, hmOut, hQ⟩

end LeanQbe.T.FastInterp
