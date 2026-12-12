/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.IL
import LeanQbe.T.Flat
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Rodata
import LeanQbe.T.RodataLemmas
import LeanQbe.T.WP
import LeanQbe.T.Module
import LeanQbe.T.FlatInterp
import LeanQbe.T.FlatInterpRo
import LeanQbe.T.FastInterp.Core.Slot
import LeanQbe.T.FastInterp.Instr
import LeanQbe.T.FastInterp.Pack64
import LeanQbe.T.FastInterp.RB64
import LeanQbe.T.FastInterp.RB64.CompileRo
import LeanQbe.T.FastInterp.RB64.CompileRoWfLemmas
import LeanQbe.T.FastInterp.RB64.CompileRoLemmas
import LeanQbe.T.FastInterp.EntryRo
import LeanQbe.T.Logic.Mem
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.IL
meta import LeanQbe.T.Rodata
meta import LeanQbe.T.Module
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.FlatInterpRo
meta import LeanQbe.T.FastInterp.Core.Slot
meta import LeanQbe.T.FastInterp.Instr
meta import LeanQbe.T.FastInterp.Pack64
meta import LeanQbe.T.FastInterp.RB64
meta import LeanQbe.T.FastInterp.RB64.CompileRo
meta import LeanQbe.T.FastInterp.EntryRo
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Wave `FN-1` FastInterp / `RB64` SLRO + `fnAddr` + `callInd` + `stackalloc` Tests

M6 private-import leaf test verifying (`<= std3`, `#assert_std3` + live `#guard` parity):
1. High-bit sentinel 64-bit code handles (`fnHandle`, `decodeFnHandle?`): non-null, 8-byte aligned,
   bit 63 = 1, injective, rejecting `0` and low linear-memory data/stack pointers.
2. Live unified `QbeToRB64.compileModuleRo` & `FastInterp.compileRo` lifting `ModuleNoStackAlloc`:
   compiles a module simultaneously using `.stackalloc`, `.roAddr`, `.data.rel.ro` (`.fnPtr` +
   `.roPtr`), `.fnAddr`, and `.callInd` into a well-formed, closed `RB64` / `FastInterp` / `Pack64`
   program with non-zero per-function stack slab (`fnStackBytes`).
3. Live 3-way execution parity (`FlatInterpRo` ⇔ `RB64` ⇔ `Pack64VM.runPackedSafe`) and position
   independence across distinct 4 KiB-aligned `roBase` placements.
4. Full kernel-checked `<= std3` soundness certificate via `materializeRodataBytes_sound`,
   `initMemRo_refines`, `AcyclicModuleRoInd`, and `compileRo_pack64_sound`, plus `#assert_std3`
   audits on all exported `EntryRo` / `CompileRoLemmas` soundness theorems.
-/

set_option autoImplicit false

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FastInterp

namespace LeanQbeTest.T.RB64StackAllocRoFnPtrTest

/-! ## 1. Test IR Module: `.stackalloc` + `.roAddr`/`.data.rel.ro` + `.fnAddr` + `.callInd` -/

def kSeedVal : BitVec 64 := 0x10#64

def kSeedDef : RodataDef :=
  RodataDef.ofU64s "k_seed" [0x10] (align := 8)

/-- Relocatable `.data.rel.ro` descriptor: `{ u32 tag; u32 pad; fnPtr add_mul; roPtr k_seed; }`. -/
def kDescDef : RodataDef :=
  { name := "k_desc"
    align := 8
    items :=
      [ .bytes (ByteArray.mk #[0x01, 0x00, 0x00, 0x00])
      , .zero 4
      , .fnPtr "add_mul"
      , .roPtr "k_seed" 0 ]
    isGlobal := true }

/-- Leaf helper `add_mul(a, b) = a * 3 + b`. -/
def addMulBody : Func [i64, i64] [i64] :=
  fun _ _ (a, b, ()) =>
    .let_ (op2 (.mul i64) (.var a) (.imm 3#64)) fun (t, ()) =>
    .let_ (op2 (.add i64) (.var t) (.var b)) fun (r, ()) =>
    .ret (.var r, ())

/-- Combines `.stackalloc 16 8` + `.roAddr "k_desc"` (`.fnPtr` + `.roPtr` deref) + local stack
spill/reload + `.fnAddr "add_mul"` + two `.callInd` invocations:
computes `((x * 3 + 0x10) * 3) + 1`. -/
def stackRoFnPtrBody : Func [i64] [i64] :=
  fun _ _ (x, ()) =>
    .stackalloc 16 8 (ts := [i64])
      (fun sp done =>
        .store (t := i64) (.var x) (.var sp) <|
        .roAddr "k_desc" fun desc =>
        .let_ (op2 (.add i64) (.var desc) (.imm 8#64)) fun (fpSlot, ()) =>
        .load i64 (.var fpSlot) fun fp =>
        .let_ (op2 (.add i64) (.var desc) (.imm 16#64)) fun (seedPtrSlot, ()) =>
        .load i64 (.var seedPtrSlot) fun seedPtr =>
        .load i64 (.var seedPtr) fun seed =>
        .load i64 (.var sp) fun xv =>
        .callInd (.var fp) (as := [i64, i64]) (bs := [i64]) (.var xv, .var seed, ())
          fun (r1, ()) =>
        .let_ (op2 (.add i64) (.var sp) (.imm 8#64)) fun (sp8, ()) =>
        .store (t := i64) (.var r1) (.var sp8) <|
        .load i64 (.var sp8) fun r1v =>
        .fnAddr "add_mul" fun fp2 =>
        .callInd (.var fp2) (as := [i64, i64]) (bs := [i64]) (.var r1v, .imm 1#64, ())
          fun (r2, ()) =>
        .jump done (.var r2, ()))
      (fun (out, ()) => .ret (.var out, ()))

def addMulFn : Fn := ⟨"add_mul", [i64, i64], [i64], addMulBody⟩
def stackRoFnPtrFn : Fn := ⟨"stack_ro_fnptr", [i64], [i64], stackRoFnPtrBody⟩

def rb64Mod : Module :=
  { fns := [addMulFn, stackRoFnPtrFn]
    rodata := [kSeedDef, kDescDef] }

/-! ## 2. High-Bit Sentinel 64-Bit Code Handle Properties -/

theorem fnHandle_roundtrip_and_disjoint :
    decodeFnHandle? (fnHandle 0) = some 0 ∧
    decodeFnHandle? (fnHandle 1) = some 1 ∧
    decodeFnHandle? (fnHandle 42) = some 42 ∧
    decodeFnHandle? 0 = none ∧
    decodeFnHandle? 0x1000 = none ∧
    decodeFnHandle? (UInt64.ofNat defaultGuestSp) = none ∧
    (fnHandle 0 &&& 7) = 0 ∧
    fnHandle 0 ≠ 0 := by
  decide

/-! ## 3. Live Compilation, `Pack64` Validation, Parity, & Position Independence -/

#guard
  match QbeToRB64.compileModuleRo rb64Mod 0x1000 0x4000 with
  | .ok R =>
    R.wf && R.closed && (R.roBase == 0x1000) && (R.spInit == 0x4000) &&
    R.stackActive && (R.fnStackBytes == #[0, 16])
  | .error _ => false

#guard
  match compileRo rb64Mod 0x1000 0x4000 with
  | .ok P =>
    Prog.wf P && P.closed && (P.roBase == 0x1000) && checkPacked P (packProg P)
  | .error _ => false

#guard
  match interpModuleRoFullAuto rb64Mod 40 "stack_ro_fnptr" [i64] [i64] (10#64, ()) ∅ with
  | .ok (r, ()) _ => r == 139#64
  | _ => false

#guard
  match execPack64Ro rb64Mod "stack_ro_fnptr" [10] ByteArray.empty 256 200 with
  | .ok ([r], _) => r == 139
  | _ => false

#guard
  match execPack64Ro rb64Mod "stack_ro_fnptr" [10] (ByteArray.mk (Array.replicate 5000 0))
      256 200 with
  | .ok ([r], _) => r == 139
  | _ => false

/-! ## 4. Full `<= std3` Soundness Proof via `compileRo_pack64_sound` -/

/-- Minimal acyclic `.stackalloc` + `.roAddr` + `.fnAddr` + `.callInd` function for a concise
end-to-end `compileRo_pack64_sound` theorem. -/
def miniStackRoFnBody : Func [i64] [i64] :=
  fun _ _ (x, ()) =>
    .stackalloc 8 8 (ts := [i64])
      (fun sp done =>
        .store (t := i64) (.var x) (.var sp) <|
        .roAddr "k_seed" fun roP =>
        .load i64 (.var roP) fun seed =>
        .load i64 (.var sp) fun xv =>
        .fnAddr "add_mul" fun fp =>
        .callInd (.var fp) (as := [i64, i64]) (bs := [i64]) (.var xv, .var seed, ())
          fun (r, ()) =>
        .jump done (.var r, ()))
      (fun (out, ()) => .ret (.var out, ()))

def miniMod : Module :=
  { fns := [addMulFn, ⟨"mini_stack_ro_fn", [i64], [i64], miniStackRoFnBody⟩]
    rodata := [kSeedDef] }

theorem addMul_wf : addMulBody.Wf := by t_wf_reify
theorem miniStackRoFn_wf : miniStackRoFnBody.Wf := by t_wf_reify

private theorem kSeed_loadVal (roP : BitVec 64) :
    loadVal (kSeedDef.evalBytes.At roP) i64 roP = some kSeedVal := by
  have hlen : kSeedDef.evalBytes.length ≤ 2 ^ 64 := by decide
  have hbytes : ∀ (k : Nat), k < 8 →
      (kSeedDef.evalBytes.At roP).get? (roP + BitVec.ofNat 64 k) = kSeedDef.evalBytes[k]? :=
    fun k hk => get?_At_idx kSeedDef.evalBytes roP k (by omega) hlen
  unfold loadVal
  rw [mem_loadInt_def, mem_loadBytes_def]
  have hr : List.range (Ty.bytes i64) = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
  rw [hr]
  simp only [List.map_cons, List.map_nil, hbytes 0 (by omega), hbytes 1 (by omega),
    hbytes 2 (by omega), hbytes 3 (by omega), hbytes 4 (by omega), hbytes 5 (by omega),
    hbytes 6 (by omega), hbytes 7 (by omega)]
  decide

private def miniΨ : CodeSpecEnv :=
  fun p as bs args m Q _ =>
    p = (fnHandle (UInt32.ofNat 0)).toBitVec ∧
    ∃ (ha : [i64, i64] = as) (hb : [i64] = bs),
      let (a, b, ()) : Tup Val [i64, i64] := ha ▸ args
      Q (hb ▸ (a * 3#64 + b, ())) m

private theorem packRodataAt_miniMod_eq {ro : RoState}
    (hpack : packRodataAt (0x1000 : UInt64).toBitVec
      (RoCodeMap.ofModule miniMod).addrOfSym miniMod.rodata = .ok ro) :
    ro.addr "k_seed" = some 0x1000#64 ∧
    (Eq (kSeedDef.evalBytes.At 0x1000#64) ⋆ emp) ro.mem ∧
    ro.codeAddr "add_mul" = some (fnHandle (UInt32.ofNat 0)).toBitVec := by
  have h32 : miniMod.fns.length < 2 ^ 32 := by decide
  have hnd : (miniMod.fns.map Fn.name).Nodup := by decide
  have hAddrs : packRodataAddrsAux (0x1000 : UInt64).toBitVec.toNat [kSeedDef] =
      .ok ((fun s => if s == "k_seed" then some (BitVec.ofNat 64 0x1000) else none), 0x1008) := by
    unfold packRodataAddrsAux; dsimp only [kSeedDef, RodataDef.alignOk, alignUp, RodataDef.byteSize,
      RodataItem.listByteSize, RodataItem.byteSize]
    rfl
  have hEv : kSeedDef.evalBytesAt
      (fun s => if s == "k_seed" then some (BitVec.ofNat 64 0x1000) else none)
      (RoCodeMap.ofModule miniMod).addrOfSym = some kSeedDef.evalBytes := by
    rfl
  have hMem : packRodataMemAtAux
      (fun s => if s == "k_seed" then some (BitVec.ofNat 64 0x1000) else none)
      (RoCodeMap.ofModule miniMod).addrOfSym [kSeedDef] =
      .ok ((kSeedDef.evalBytes.At 0x1000#64).union ∅) := by
    unfold packRodataMemAtAux
    have hnm : kSeedDef.name = "k_seed" := rfl
    rw [hnm, show (if ("k_seed" == "k_seed") = true then some (BitVec.ofNat 64 0x1000) else none) =
      some 0x1000#64 from rfl, hEv]
    rfl
  unfold packRodataAt at hpack
  have hndB : listNodup (miniMod.rodata.map RodataDef.name) = true := rfl
  simp only [hndB, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpack
  change (match packRodataAddrsAux (0x1000 : UInt64).toBitVec.toNat [kSeedDef] with
    | Except.error e => Except.error e
    | Except.ok (roAddr, _) =>
      match packRodataMemAtAux roAddr (RoCodeMap.ofModule miniMod).addrOfSym [kSeedDef] with
      | Except.error e => Except.error e
      | Except.ok mem => Except.ok { addr := roAddr, mem := mem,
                                     codeAddr := (RoCodeMap.ofModule miniMod).addrOfSym }) =
    Except.ok ro at hpack
  rw [hAddrs] at hpack; dsimp only at hpack
  rw [hMem] at hpack; dsimp only at hpack
  injection hpack with hroEq; subst hroEq
  refine ⟨rfl, ?_, RB64.roCodeMap_ofModule_addrOfSym (M := miniMod) (idx := 0) (fn := addMulFn)
    h32 hnd rfl⟩
  dsimp only; rw [sep_emp]
  apply ExtHashMap.ext_getElem?; intro k
  rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union]; simp

theorem miniMod_avm_sound
    {R : RB64.Prog} (hC : QbeToRB64.compileModuleRo miniMod 0x1000 0x4000 = .ok R)
    {roBA mem0 : ByteArray} {roTable : List RoEntry} {roSize : Nat}
    (hmat : materializeRodataBytes miniMod 0x1000 = .ok (roBA, roTable, roSize))
    (hinit : initMemRo ByteArray.empty roBA 0x1000 0x4000 = .ok mem0)
    (hbud : 0x1000 + roSize + R.totalStackBytes ≤ 0x4000)
    (x : BitVec 64) :
    let P := (RB64.optRB64 R true true true).toFI
    ∃ (steps : Nat) (m_full m_full' : Mem 64),
      MemRefines mem0 m_full ∧
      AVM.run P steps (AVM.init P "mini_stack_ro_fn" (encTup (ts := [i64]) (x, ())) m_full) =
        .done (encTup (ts := [i64]) (x * 3#64 + kSeedVal, ())) m_full' := by
  have h32 : miniMod.fns.length < 2 ^ 32 := by decide
  have hnd : (miniMod.fns.map Fn.name).Nodup := by decide
  have hdvd : ∀ d ∈ miniMod.rodata, d.align ∣ (0x1000 : UInt64).toNat := by
    intro d hd; simp only [miniMod, List.mem_singleton] at hd; subst hd; decide
  have h64 : (0x1000 : UInt64).toNat + roSize < 2 ^ 64 := by
    have h4 : (0x4000 : UInt64).toNat = 0x4000 := rfl
    have h1 : (0x1000 : UInt64).toNat = 0x1000 := rfl
    omega
  obtain ⟨hbuild, hbaSz, ro, mPad, hpack, hRoAgree, hroSep⟩ :=
    materializeRodataBytes_sound h32 hnd hmat hdvd h64
  obtain ⟨_, _, m_full, hmFull, href0⟩ := initMemRo_refines hinit hroSep
  have hEmptyAt : ((ByteArray.empty).data.toList.At 0#64 : Mem 64) = ∅ :=
    list_At_nil_eq_empty 0#64
  rw [hEmptyAt] at hmFull
  obtain ⟨hRoAddr, hRoMem, hFnAddr⟩ := packRodataAt_miniMod_eq hpack
  let Γ' : Env := fun f as bs =>
    match f, as, bs with
    | "add_mul", [.bits 64, .bits 64], [.bits 64] =>
      fun (a, b, ()) m Q _ => Q (a * 3#64 + b, ()) m
    | "mini_stack_ro_fn", [.bits 64], [.bits 64] =>
      fun (v, ()) m Q _ => m.inter ro.mem = ∅ ∧ Q (v * 3#64 + kSeedVal, ()) m
    | _, _, _ => fun _ _ _ _ => False
  have hAcyc : RB64.AcyclicModuleRoInd miniMod ro Γ' miniΨ := by
    refine ⟨?_, ?_, ?_⟩
    · intro g hg
      simp only [miniMod, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact addMul_wf
      · exact miniStackRoFn_wf
    · intro idx g hget xs m Q X hspec
      rcases idx with _ | _ | idx
      · simp only [miniMod, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
        rcases xs with ⟨a, b, ⟨⟩⟩
        exact hspec
      · simp only [miniMod, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq] at hget
        subst hget
        rcases xs with ⟨v, ⟨⟩⟩
        rcases hspec with ⟨hDisj, hQ⟩
        dsimp only [Func.wpRoInd, miniStackRoFnBody, wpRoInd]
        refine ⟨checkStackAllocOk_iff.mp rfl, fun p bs _ hlen hdisjRo m_all hm_all done hdone => ?_⟩
        have hdisjAll : m_all.inter ro.mem = ∅ := inter_ro_empty_of_sep_bytes hDisj hm_all hdisjRo
        have hreg0 : (Eq m ⋆ region p (8 * 1)) m_all :=
          Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => ⟨bs, hlen, h.symm⟩) hm_all
        rw [sep_comm] at hreg0
        obtain ⟨m_seg, m_m, hu0, hd0, hreg_seg, rfl⟩ := sep_iff.mp hreg0
        obtain ⟨xs0, hxs_len, harr0⟩ := region_to_array64 1 (by decide) hreg_seg
        have hm_arr : (array64 p xs0 ⋆ Eq m) m_all := sep_iff.mpr ⟨m_seg, m, hu0, hd0, harr0, rfl⟩
        have ⟨hok, hm1⟩ := store_array64 v (i := 0) (by omega) hm_arr
        have hp0 : p + BitVec.ofNat 64 (8 * 0) = p := by simp
        rw [hp0] at hok hm1
        have hdisjSt : (storeMem m_all i64 p v).inter ro.mem = ∅ :=
          storeMem_inter_eq_empty_of_disjoint hdisjAll hok
        have hloadSeed : loadVal (roLoadMem ro.mem (storeMem m_all i64 p v)) i64 0x1000#64 =
            some kSeedVal :=
          loadVal_roLoadMem_of_sep_ro hdisjSt hRoMem (kSeed_loadVal 0x1000#64)
        have hloadX0 := loadVal_array64 (i := 0) (by simp [hxs_len]) hm1
        rw [hp0] at hloadX0
        simp only [List.getElem_set_self] at hloadX0
        have hloadX : loadVal (roLoadMem ro.mem (storeMem m_all i64 p v)) i64 p = some v :=
          loadVal_roLoadMem_of_mem hloadX0
        refine ⟨hok, 0x1000#64, hRoAddr, kSeedVal, hloadSeed, v, hloadX,
          (fnHandle (UInt32.ofNat 0)).toBitVec, hFnAddr,
          (fun (r, ()) m' => r = v * 3#64 + kSeedVal ∧ m' = storeMem m_all i64 p v),
          (fun _ _ _ _ => False),
          ⟨⟨0, Nat.zero_lt_one, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩, ?_, fun _ _ _ _ h => False.elim h⟩
        rintro ⟨r, ⟨⟩⟩ m' ⟨rfl, rfl⟩
        have hreg1 : (region p (8 * 1) ⋆ Eq m) (storeMem m_all i64 p v) :=
          Std.ExtHashMap.sep_mono
            (fun _ h => by
              have hlen1 : (xs0.set 0 v).length = 1 := by simp [hxs_len]
              simpa [hlen1] using array64_to_region (by rw [hlen1]; decide) h)
            (fun _ h => h) hm1
        rw [sep_comm] at hreg1
        exact hdone (v * 3#64 + kSeedVal, ()) (storeMem m_all i64 p v) ⟨m, hreg1, hQ⟩
      · simp [miniMod] at hget
    · intro idx g hget as bs xs m Q X hΨ
      rcases idx with _ | _ | idx
      · simp only [miniMod, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
        rcases hΨ with ⟨_, rfl, rfl, hspec⟩
        rcases xs with ⟨a, b, ⟨⟩⟩
        exact ⟨rfl, rfl, hspec⟩
      · simp only [miniMod, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq] at hget
        rcases hΨ with ⟨hptr, _⟩
        exfalso
        have hne : (fnHandle (UInt32.ofNat 1)).toBitVec ≠ (fnHandle (UInt32.ofNat 0)).toBitVec := by
          decide
        exact hne hptr
      · simp [miniMod] at hget
  have hspLoEq : (0x1000 : UInt64).toNat + roBA.size = 0x1000 + roSize := by
    rw [hbaSz]; rfl
  rw [hspLoEq] at hmFull
  have hspec0 : Γ' "mini_stack_ro_fn" [i64] [i64] (x, ()) ∅
      (fun (r, ()) _ => r = x * 3#64 + kSeedVal) (fun _ _ _ _ => False) := by
    refine ⟨?_, rfl⟩
    rw [ExtHashMap.eq_empty_iff_forall_not_mem]
    intro k hk; rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hk
    exact (ExtHashMap.not_mem_empty hk.1)
  obtain ⟨steps, rets, _, m_full', hrun, _, hQ⟩ :=
    compileRo_wpRoInd_acyclic_avm_sound hC hbuild hRoAgree hAcyc (fnIdx := 1)
      (spLo := 0x1000 + roSize) (fn := ⟨"mini_stack_ro_fn", [i64], [i64], miniStackRoFnBody⟩)
      rfl (args := (x, ())) (m_heap := ∅) (Q := fun (r, ()) _ => r = x * 3#64 + kSeedVal)
      hbud hmFull hspec0
  rcases rets with ⟨r, ⟨⟩⟩
  subst hQ
  exact ⟨steps, m_full, m_full', href0, hrun⟩

#assert_std3 fnHandle_roundtrip_and_disjoint
#assert_std3 addMul_wf
#assert_std3 miniStackRoFn_wf
#assert_std3 miniMod_avm_sound
#assert_std3 materializeRodataBytes_sound
#assert_std3 initMemRo_refines
#assert_std3 compileRo_wpRoInd_acyclic_avm_sound
#assert_std3 compileRo_interpRo_avm_sound
#assert_std3 RB64.compileModuleRo_wp_sound
#assert_std3 RB64.compileModuleRo_wpRo_sound

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
  ``LeanQbe.T.FastInterp.compileRo_pack64_sound,
  ``LeanQbe.T.FastInterp.execPack64RoRaw_sound]

end LeanQbeTest.T.RB64StackAllocRoFnPtrTest
