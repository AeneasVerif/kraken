/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Rodata
import LeanQbe.T.RodataLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Module
import LeanQbe.T.ModuleLink
import LeanQbe.T.Notation
import LeanQbe.T.FlatInterp
import LeanQbe.T.PrintC
import LeanQbe.T.Logic.Mem
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Rodata
meta import LeanQbe.T.Module
meta import LeanQbe.T.ModuleLink
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.PrintC

/-!
# Core IR First-Class `.rodata` & SLRO Verification Tests (`RO-1`)

M6 private-import leaf test verifying:
1. PIC `RodataDef` constant lookup tables (`.bytes` + `.zero`, alignment checks) and `Expr.roAddr`
   (`tqbe` `roaddr`), `Func.Wf` (`t_wf_reify` and `t_wf_tac`), `TFlat` reification, and
   `ModuleOkRo` + `ModuleOkRo.link`.
2. Charguéraud & Pottier **SLRO Read-Only Frame Rule** (`Func.wpRo_roFrame_pure`): framing a
   disjoint mutable buffer into `ro.mem` alongside module `.rodata` and recovering it untouched.
3. **Write-to-rodata rejection**: formal `¬ Func.wpRo` (`wpRo_store_rodata_false`) and executable
   `FlatInterp` `.ub` rejection on storing to a `.rodata` address.
4. **Zero-rodata 100% compatibility**: defaulted `Module.rodata := []`, `Func.wp_iff_wpRo_empty`,
   `ModuleOkRo.of_moduleOk_empty`, and `ModuleOkRo.to_moduleOk_empty`.
5. **`FlatInterp` SLRO execution & soundness** (`interpModuleRoAuto`, `interpModuleRo_sound`,
   `ModuleOkRo.env_sound`).
6. **`PrintC` C99 emission + live `-std=c99 -Wall -Wextra -Wpedantic -Werror` ASan+UBSan
   binary parity** against `FlatInterp`.
7. **`#assert_std3`** on every theorem (`<= std3`, `0` `sorry`/`unsafe`).
-/

set_option autoImplicit false

open Std Std.ExtHashMap
open LeanQbe.T

namespace LeanQbeTest.T.RodataCoreRo1Test

/-! ## 1. Constant Lookup Tables, `Expr.roAddr`, `Wf`, `ModuleOkRo`, & `ModuleOkRo.link` -/

/-- First 4 SHA-256 round constants as a 4-byte aligned `u32` `.rodata` lookup table. -/
def kMix32Vals : List UInt32 :=
  [0x428A2F98, 0x71374491, 0xB5C0FBCF, 0xE9B5DBA5]

def kMix32Def : RodataDef :=
  RodataDef.ofU32s "k_mix32" kMix32Vals (align := 4)

/-- 16-byte aligned `.rodata` block combining `.bytes` and `.zero` items. -/
def kPadHdrDef : RodataDef :=
  { name := "k_pad_hdr"
    align := 16
    items :=
      [ .bytes (ByteArray.mk #[0x51, 0x42, 0x45, 0x31])
      , .zero 4
      , .bytes (ByteArray.mk #[0xEF, 0xBE, 0xAD, 0xDE, 0x00, 0x00, 0x00, 0x00])
      ] }

example : kMix32Def.byteSize = 16 := rfl
example : kMix32Def.alignOk = true := rfl
example : kPadHdrDef.byteSize = 16 := rfl
example : kPadHdrDef.alignOk = true := rfl

def lookupK : Func [i32] [i32] := tqbe(%idx:w) {
  %base =l roaddr $k_mix32
  %idx64 =l extuw %idx
  %off =l shl %idx64, 2:l
  %ptr =l add %base, %off
  %val =w load %ptr
  ret %val
}

def readMagic : Func [] [i64] := tqbe() {
  %base =l roaddr $k_pad_hdr
  %lo =l load %base
  %p8 =l add %base, 8:l
  %hi =l load %p8
  %out =l xor %lo, %hi
  ret %out
}

def addTableToCell : Func [i32, i64] [i64] := tqbe(%idx:w, %buf:l) {
  %k =w call $lookup_k(%idx)
  %k64 =l extuw %k
  %x =l load %buf
  %sum =l add %k64, %x
  ret %sum
}

def lookupKFn : Fn := ⟨"lookup_k", [i32], [i32], lookupK⟩
def readMagicFn : Fn := ⟨"read_magic", [], [i64], readMagic⟩
def addTableToCellFn : Fn := ⟨"add_table_to_cell", [i32, i64], [i64], addTableToCell⟩

theorem lookupK_wf : lookupK.Wf := by t_wf_reify
theorem lookupK_wf_tac : lookupK.Wf := by t_wf_tac
theorem readMagic_wf : readMagic.Wf := by t_wf_reify
theorem addTableToCell_wf : addTableToCell.Wf := by t_wf_reify

example : lookupK.checkTFlat = true := rfl
example : readMagic.checkTFlat = true := rfl
example : addTableToCell.checkTFlat = true := rfl

/-- Exact `BitVec 32` value of entry `i < 4` in `kMix32Vals`. -/
def kMix32At (i : Nat) : BitVec 32 :=
  BitVec.ofNat 32 (kMix32Vals.getD i 0).toNat

/-- Helper proving `loadVal (kMix32Def.evalBytes.At p) i32 (p + 4*idx) = some (kMix32At idx)`. -/
private theorem loadVal_kMix32_at (p : BitVec 64) {idx : BitVec 32} (hidx : idx.toNat < 4) :
    loadVal (kMix32Def.evalBytes.At p) i32 (p + (idx.setWidth 64 <<< 2)) =
      some (kMix32At idx.toNat) := by
  have hlen : kMix32Def.evalBytes.length ≤ 2 ^ 64 := by decide
  have hbytes : ∀ (k : Nat), k < 4 →
      (kMix32Def.evalBytes.At p).get? (p + BitVec.ofNat 64 (4 * idx.toNat + k)) =
        kMix32Def.evalBytes[4 * idx.toNat + k]? := fun k hk =>
    get?_At_idx kMix32Def.evalBytes p (4 * idx.toNat + k) (by omega) hlen
  have haddr : ∀ (k : Nat),
      p + (idx.setWidth 64 <<< 2) + BitVec.ofNat 64 k =
        p + BitVec.ofNat 64 (4 * idx.toNat + k) := fun k => by
    have hsh : idx.setWidth 64 <<< 2 = BitVec.ofNat 64 (4 * idx.toNat) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq]
      omega
    rw [hsh, BitVec.add_assoc, ← BitVec.ofNat_add]
  unfold loadVal
  rw [mem_loadInt_def, mem_loadBytes_def]
  have hr : List.range (Ty.bytes i32) = [0, 1, 2, 3] := rfl
  rw [hr]
  simp only [List.map_cons, List.map_nil, haddr]
  rw [hbytes 0 (by omega), hbytes 1 (by omega), hbytes 2 (by omega), hbytes 3 (by omega)]
  have h0123 : idx.toNat = 0 ∨ idx.toNat = 1 ∨ idx.toNat = 2 ∨ idx.toNat = 3 := by omega
  rcases h0123 with hi | hi | hi | hi
  · rw [hi]; decide
  · rw [hi]; decide
  · rw [hi]; decide
  · rw [hi]; decide

/-- Helper proving `loadVal (kPadHdrDef.evalBytes.At p) i64` at offsets `0` and `8`. -/
private theorem loadVal_kPadHdr_0 (p : BitVec 64) :
    loadVal (kPadHdrDef.evalBytes.At p) i64 p = some 0x0000000031454251#64 := by
  have hlen : kPadHdrDef.evalBytes.length ≤ 2 ^ 64 := by decide
  have hbytes : ∀ (k : Nat), k < 8 →
      (kPadHdrDef.evalBytes.At p).get? (p + BitVec.ofNat 64 k) = kPadHdrDef.evalBytes[k]? :=
    fun k hk => get?_At_idx kPadHdrDef.evalBytes p k (by omega) hlen
  unfold loadVal
  rw [mem_loadInt_def, mem_loadBytes_def]
  have hr : List.range (Ty.bytes i64) = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
  rw [hr]
  simp only [List.map_cons, List.map_nil, hbytes 0 (by omega), hbytes 1 (by omega),
    hbytes 2 (by omega), hbytes 3 (by omega), hbytes 4 (by omega), hbytes 5 (by omega),
    hbytes 6 (by omega), hbytes 7 (by omega)]
  decide

private theorem loadVal_kPadHdr_8 (p : BitVec 64) :
    loadVal (kPadHdrDef.evalBytes.At p) i64 (p + 8#64) = some 0x00000000DEADBEEF#64 := by
  have hlen : kPadHdrDef.evalBytes.length ≤ 2 ^ 64 := by decide
  have hbytes : ∀ (k : Nat), k < 8 →
      (kPadHdrDef.evalBytes.At p).get? (p + 8#64 + BitVec.ofNat 64 k) =
        kPadHdrDef.evalBytes[8 + k]? := fun k hk => by
    have hadd : p + 8#64 + BitVec.ofNat 64 k = p + BitVec.ofNat 64 (8 + k) := by
      rw [BitVec.add_assoc]
      change p + (BitVec.ofNat 64 8 + BitVec.ofNat 64 k) = p + BitVec.ofNat 64 (8 + k)
      rw [← BitVec.ofNat_add]
    rw [hadd]
    exact get?_At_idx kPadHdrDef.evalBytes p (8 + k) (by omega) hlen
  unfold loadVal
  rw [mem_loadInt_def, mem_loadBytes_def]
  have hr : List.range (Ty.bytes i64) = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
  rw [hr]
  simp only [List.map_cons, List.map_nil, hbytes 0 (by omega), hbytes 1 (by omega),
    hbytes 2 (by omega), hbytes 3 (by omega), hbytes 4 (by omega), hbytes 5 (by omega),
    hbytes 6 (by omega), hbytes 7 (by omega)]
  decide

def roMod1 : Module :=
  { fns := [lookupKFn], rodata := [kMix32Def] }

def roMod2 : Module :=
  { fns := [readMagicFn, addTableToCellFn]
    externs := [⟨"lookup_k", [i32], [i32]⟩]
    rodata := [kPadHdrDef] }

def roMod : Module := roMod1.link roMod2

example : roMod1.checkAcyclicRo = true := rfl
example : roMod2.checkAcyclicRo = true := rfl
example : roMod.checkAcyclicRo = true := rfl

def roEnv1Mono : RoState → Env := fun _ f as bs xs m Q _ =>
  f = "lookup_k" ∧
  ∃ (heqA : as = [i32]) (heqR : bs = [i32]),
    let idx := (heqA ▸ xs).1
    idx.toNat < 4 ∧ m = ∅ ∧ Q (heqR ▸ (kMix32At idx.toNat, ())) m

theorem roEnv1Mono_mono : RoEnvMono roEnv1Mono := fun _ _ _ _ _ _ _ _ _ _ h => h

theorem roMod1_ok : ModuleOkRo roEnv1Mono roMod1 := by
  refine Module.moduleOkRo_of_checkAcyclicRo rfl roEnv1Mono_mono ?_ ?_
  · intro fn hfn
    simp only [roMod1, List.mem_cons, List.not_mem_nil, or_false] at hfn
    rcases hfn with rfl
    exact lookupK_wf
  · intro ro hconf fn hfn xs m Q X hs
    simp only [roMod1, List.mem_cons, List.not_mem_nil, or_false] at hfn
    rcases hfn with rfl
    dsimp only [lookupKFn] at xs hs ⊢
    rcases xs with ⟨idx, ⟨⟩⟩
    rcases hs with ⟨_, _, _, hidx, rfl, hq⟩
    obtain ⟨p, R, hp, _, _, _, hsep⟩ := hconf.lookup (d := kMix32Def) List.mem_cons_self
    dsimp only [lookupKFn, Func.wpRo, lookupK, wpRo, Op.wp, OpCode.wp, vals, Arg.val]
    refine ⟨p, hp, ?_⟩
    have hdisj : (∅ : Mem 64).inter ro.mem = ∅ := by
      rw [ExtHashMap.eq_empty_iff_forall_not_mem]
      intro k hk
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hk
      exact ExtHashMap.not_mem_empty hk.1
    have hload := loadVal_roLoadMem_of_sep_ro hdisj hsep (loadVal_kMix32_at p hidx)
    refine ⟨kMix32At idx.toNat, ?_, hq⟩
    simpa [lift1, lift2, BitVec.toNat_ofNat] using hload

/-- Clean SLRO spec for `roMod2` where `read_magic` reads `k_pad_hdr` (`bytes` + `zero`). -/
def roEnv2Clean : RoState → Env := fun _ f as bs xs m Q _ =>
  (f = "lookup_k" ∧
    ∃ (heqA : as = [i32]) (heqR : bs = [i32]),
      let idx := (heqA ▸ xs).1
      idx.toNat < 4 ∧ m = ∅ ∧ Q (heqR ▸ (kMix32At idx.toNat, ())) m) ∨
  (f = "read_magic" ∧
    ∃ (_ : as = []) (heqR : bs = [i64]),
      m = ∅ ∧ Q (heqR ▸ (0x0000000031454251#64 ^^^ 0x00000000DEADBEEF#64, ())) m)

theorem roEnv2Clean_mono : RoEnvMono roEnv2Clean := fun _ _ _ _ _ _ _ _ _ _ h => h

theorem roMod2_ok : ModuleOkRo roEnv2Clean roMod2 := by
  refine Module.moduleOkRo_of_checkAcyclicRo rfl roEnv2Clean_mono ?_ ?_
  · intro fn hfn
    simp only [roMod2, List.mem_cons, List.not_mem_nil, or_false] at hfn
    rcases hfn with rfl | rfl
    · exact readMagic_wf
    · exact addTableToCell_wf
  · intro ro hconf fn hfn xs m Q X hs
    simp only [roMod2, List.mem_cons, List.not_mem_nil, or_false] at hfn
    rcases hfn with rfl | rfl
    · dsimp only [readMagicFn] at xs hs ⊢
      rcases xs with ⟨⟩
      rcases hs with ⟨hf, _⟩ | ⟨_, _, _, rfl, hq⟩
      · exact absurd hf (by decide)
      · obtain ⟨p, R, hp, _, _, _, hsep⟩ := hconf.lookup (d := kPadHdrDef) List.mem_cons_self
        have hdisj : (∅ : Mem 64).inter ro.mem = ∅ := by
          rw [ExtHashMap.eq_empty_iff_forall_not_mem]
          intro k hk
          rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hk
          exact ExtHashMap.not_mem_empty hk.1
        have h0 := loadVal_roLoadMem_of_sep_ro hdisj hsep (loadVal_kPadHdr_0 p)
        have h8 := loadVal_roLoadMem_of_sep_ro hdisj hsep (loadVal_kPadHdr_8 p)
        dsimp only [readMagicFn, Func.wpRo, readMagic, wpRo, Op.wp, OpCode.wp, vals, Arg.val]
        refine ⟨p, hp, 0x0000000031454251#64, h0, 0x00000000DEADBEEF#64, ?_, ?_⟩
        · simpa [lift2] using h8
        · simpa [lift2] using hq
    · rcases hs with ⟨hf, _⟩ | ⟨hf, _⟩ <;> exact absurd hf (by decide)

/-- Compositional SLRO linking of `roMod1` (`k_mix32`) and `roMod2` (`k_pad_hdr`). -/
theorem roMod_linked_ok :
    ModuleOkRo (EnvRo.linkUnion roMod1 roEnv1Mono roMod2 roEnv2Clean) roMod := by
  refine ModuleOkRo.link roMod1_ok roMod2_ok rfl rfl ?_ ?_ ?_ ?_
  · intro s hs; simp [roMod2, roMod1, readMagicFn, addTableToCellFn, lookupKFn, kMix32Def,
      Module.allNames, Module.names, Module.roNames] at hs ⊢; rcases hs with rfl | rfl <;> decide
  · intro s hs; simp [roMod2, roMod1, lookupKFn, kMix32Def, kPadHdrDef,
      Module.allNames, Module.names, Module.roNames] at hs ⊢; subst hs; decide
  · intro s hs; simp [roMod2, roMod1, lookupKFn, Extern.sig, Fn.sig, Module.sigs] at hs ⊢
    exact hs
  · intro ro _ e he xs m Q X h2
    simp only [roMod2, List.mem_cons, List.not_mem_nil, or_false] at he
    subst he
    rcases h2 with h1 | ⟨hf, _⟩
    · exact h1
    · exact absurd hf (by decide)

/-! ## 2. Charguéraud & Pottier SLRO Read-Only Frame Rule -/

/-- Reads `k_mix32[0]` from module `.rodata`, reads a 64-bit word from `%in_p`, and stores
their sum into `%out_p`. -/
def addRoAndInputToOut : Func [i64, i64] [i64] := tqbe(%in_p:l, %out_p:l) {
  %base =l roaddr $k_mix32
  %k0 =w load %base
  %k0_64 =l extuw %k0
  %x =l load %in_p
  %sum =l add %k0_64, %x
  store %sum, %out_p
  ret %sum
}

theorem addRoAndInputToOut_wf : addRoAndInputToOut.Wf := by t_wf_reify

/-- Proves `addRoAndInputToOut` using the **SLRO Read-Only Frame Rule** (`Func.wpRo_roFrame_pure`):
the input cell `rIn` at `inP` is temporarily framed into `ro.mem` (so `addRoAndInputToOut` can ONLY
read from `inP`, never write to it!), and the postcondition recovers `cell64 outP sum ⋆ Eq rIn`
with the input cell bit-for-bit preserved! -/
theorem addRoAndInputToOut_slro_frame
    {ro : RoState} (hconf : RoState.Conforms roMod1 ro)
    (Γ : Env) (inP outP inVal oldOut : BitVec 64)
    (mOut rIn : Mem 64)
    (hOut : cell64 outP oldOut mOut)
    (hIn : cell64 inP inVal rIn)
    (hDisjOutIn : mOut.inter rIn = ∅)
    (hDisjOutRo : mOut.inter ro.mem = ∅)
    (hDisjInRo : rIn.inter ro.mem = ∅) :
    Func.wpRo ro Γ addRoAndInputToOut (inP, outP, ()) (mOut.union rIn)
      (fun (res, ()) m' =>
        res = (kMix32At 0).setWidth 64 + inVal ∧ (cell64 outP res ⋆ Eq rIn) m')
      (fun _ _ _ _ => False) := by
  have hinner :
      Func.wpRo { ro with mem := ro.mem.union rIn } (fun _ _ _ _ _ _ _ => False)
        addRoAndInputToOut (inP, outP, ()) mOut
        (fun (res, ()) m' => res = (kMix32At 0).setWidth 64 + inVal ∧ cell64 outP res m')
        (fun _ _ _ _ => False) := by
    obtain ⟨p, R, hp, _, _, _, hsep⟩ := hconf.lookup (d := kMix32Def) List.mem_cons_self
    have hk0_at : loadVal (kMix32Def.evalBytes.At p) i32 p = some (kMix32At 0) := by
      have h := loadVal_kMix32_at p (idx := 0#32) (by decide)
      simpa using h
    have hk0_ro : loadVal ro.mem i32 p = some (kMix32At 0) :=
      loadVal_of_sep_eq_at hsep hk0_at
    have hk0_union : loadVal (roLoadMem (ro.mem.union rIn) mOut) i32 p = some (kMix32At 0) := by
      have hsub : ∀ (k : BitVec 64) (b : UInt8), ro.mem[k]? = some b →
          (ro.mem.union rIn)[k]? = some b := fun k b hk => by
        rw [union_comm_of_disjoint ro.mem rIn (disjoint_symm hDisjInRo)]
        simp [ExtHashMap.union_eq, ExtHashMap.getElem?_union, hk]
      have h1 := loadVal_roLoadMem_of_ro hDisjOutRo hk0_ro
      exact loadVal_roLoadMem_mono hsub h1
    have hIn_load : loadVal rIn i64 inP = some inVal :=
      loadVal_cell64 (a := inP) (v := inVal) (R := emp) (by rw [sep_emp]; exact hIn)
    have hIn_union : loadVal (roLoadMem (ro.mem.union rIn) mOut) i64 inP = some inVal := by
      have hdisj' : mOut.inter (ro.mem.union rIn) = ∅ := by
        rw [ExtHashMap.eq_empty_iff_forall_not_mem]
        intro k hk
        rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, ExtHashMap.union_eq,
          ExtHashMap.mem_union_iff] at hk
        rcases hk with ⟨hm, hro | hin⟩
        · have h0 := eq_empty_iff_forall_not_mem.mp hDisjOutRo k
          rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at h0
          exact h0 ⟨hm, hro⟩
        · have h0 := eq_empty_iff_forall_not_mem.mp hDisjOutIn k
          rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at h0
          exact h0 ⟨hm, hin⟩
      have hr : loadVal (ro.mem.union rIn) i64 inP = some inVal := by
        refine loadVal_mono_submap (fun k b hk => ?_) hIn_load
        simp [ExtHashMap.union_eq, ExtHashMap.getElem?_union, hk]
      exact loadVal_roLoadMem_of_ro hdisj' hr
    have hOutSep : (cell64 outP oldOut ⋆ emp) mOut := by rw [sep_emp]; exact hOut
    have hstFull := store_cell64 ((kMix32At 0).setWidth 64 + inVal) hOutSep
    have hok : storeOk mOut i64 outP := hstFull.1
    have hst : cell64 outP ((kMix32At 0).setWidth 64 + inVal)
        (storeMem mOut i64 outP ((kMix32At 0).setWidth 64 + inVal)) := by
      simpa [sep_emp] using hstFull.2
    dsimp only [Func.wpRo, addRoAndInputToOut, wpRo, Op.wp, OpCode.wp, vals, Arg.val]
    refine ⟨p, hp, kMix32At 0, hk0_union, inVal, hIn_union, hok, ?_⟩
    exact ⟨rfl, by simpa [lift2] using hst⟩
  have hframed := Func.wpRo_roFrame_pure (Γ := Γ) addRoAndInputToOut_wf hDisjOutIn hinner
  refine wpRo_mono (fun vs m' h => ?_) (fun _ _ _ _ h => ?_) _ _ hframed
  · rcases vs with ⟨res, ⟨⟩⟩
    rw [sep_iff] at h
    rcases h with ⟨m₁, r', hu, hd, ⟨hr, hm₁⟩, hre⟩
    refine ⟨hr, ?_⟩
    rw [sep_iff]
    exact ⟨m₁, r', hu, hd, hm₁, hre⟩
  · rw [sep_iff] at h
    rcases h with ⟨_, _, _, _, hfalse, _⟩
    exact hfalse

/-! ## 3. Write-to-Rodata Rejection (Formal Proof + `FlatInterp` `.ub`) -/

def badWriteRo : Func [] [] := tqbe() {
  %p =l roaddr $k_mix32
  store 0:w, %p
  ret
}

def badWriteRoFn : Fn := ⟨"bad_write_ro", [], [], badWriteRo⟩

def badWriteMod : Module :=
  { fns := [badWriteRoFn], rodata := [kMix32Def] }

theorem badWriteRo_wf : badWriteRo.Wf := by t_wf_reify

/-- Formal proof that storing to a `.rodata` symbol address is UB (`False`) whenever mutable
memory `m` is disjoint from `ro.mem`. -/
theorem badWriteRo_rejected {ro : RoState} (hconf : RoState.Conforms badWriteMod ro)
    (Γ : Env) (m : Mem 64) (hdisj : m.inter ro.mem = ∅) (Q : Post []) (X : XPost) :
    ¬ Func.wpRo ro Γ badWriteRo () m Q X := by
  intro hwp
  obtain ⟨p, R, hp, _, _, _, hsep⟩ := hconf.lookup (d := kMix32Def) List.mem_cons_self
  dsimp only [Func.wpRo, badWriteRo, wpRo] at hwp
  rcases hwp with ⟨p', hp', hstore⟩
  have hpeq : p' = p := Option.some.inj (hp'.symm.trans hp)
  subst p'
  have hpMem : p ∈ ro.mem := by
    rw [sep_iff] at hsep
    rcases hsep with ⟨m₁, m₂, hu, _, hm₁, _⟩
    rw [← hu, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
    left
    rw [← hm₁, mem_At_iff]
    exact ⟨0, by decide, by simp⟩
  exact storeOk_rodata_false hdisj hpMem (by decide) hstore.1

-- Executable `FlatInterp` confirms storing to `.rodata` deterministically traps as `.ub`.
#guard match interpModuleRoAuto badWriteMod 64 "bad_write_ro" [] [] () ∅ with
  | .ub => true | _ => false

/-! ## 4. Zero-Rodata 100% Compatibility -/

def inc64 : Func [i64] [i64] := tqbe(%x:l) {
  %y =l add %x, 1:l
  ret %y
}

def inc64Fn : Fn := ⟨"inc64", [i64], [i64], inc64⟩

/-- Defaulted `Module.rodata := []` preserves exact `rfl` on existing `Module` literals. -/
def zeroRoMod : Module := { fns := [inc64Fn] }
example : zeroRoMod.rodata = [] := rfl

theorem inc64_wf : inc64.Wf := by t_wf_reify

def inc64Env : Env :=
  fun f as bs xs m Q _ =>
    f = "inc64" ∧
    ∃ (heqA : as = [i64]) (heqR : bs = [i64]),
      let x := (heqA ▸ xs).1
      Q (heqR ▸ (x + 1#64, ())) m

theorem zeroRoMod_ok : ModuleOk inc64Env zeroRoMod := by
  refine Module.moduleOk_of_checkAcyclic rfl ?_ ?_
  · intro fn hfn
    simp only [zeroRoMod, List.mem_cons, List.not_mem_nil, or_false] at hfn
    subst hfn; exact inc64_wf
  · intro fn hfn xs m Q X hs
    simp only [zeroRoMod, List.mem_cons, List.not_mem_nil, or_false] at hfn
    subst hfn
    dsimp only [inc64Fn] at xs hs ⊢
    rcases xs with ⟨x, ⟨⟩⟩
    rcases hs with ⟨_, _, _, hq⟩
    exact hq

theorem zeroRoMod_okRo : ModuleOkRo (fun _ => inc64Env) zeroRoMod :=
  ModuleOkRo.of_moduleOk_empty zeroRoMod_ok rfl (fun fn hfn => by
    simp only [zeroRoMod, List.mem_cons, List.not_mem_nil, or_false] at hfn
    subst hfn; trivial)

theorem zeroRoMod_roundtrip : ModuleOk inc64Env zeroRoMod :=
  ModuleOkRo.to_moduleOk_empty zeroRoMod_okRo rfl

/-! ## 5. `FlatInterp` SLRO Execution & Soundness -/

#guard match interpModuleRoAuto roMod 64 "lookup_k" [i32] [i32] (0#32, ()) ∅ with
  | .ok (v, ()) _ => v == 0x428A2F98#32 | _ => false

#guard match interpModuleRoAuto roMod 64 "lookup_k" [i32] [i32] (1#32, ()) ∅ with
  | .ok (v, ()) _ => v == 0x71374491#32 | _ => false

#guard match interpModuleRoAuto roMod 64 "lookup_k" [i32] [i32] (2#32, ()) ∅ with
  | .ok (v, ()) _ => v == 0xB5C0FBCF#32 | _ => false

#guard match interpModuleRoAuto roMod 64 "lookup_k" [i32] [i32] (3#32, ()) ∅ with
  | .ok (v, ()) _ => v == 0xE9B5DBA5#32 | _ => false

#guard match interpModuleRoAuto roMod 64 "read_magic" [] [i64] () ∅ with
  | .ok (v, ()) _ => v == (0x0000000031454251#64 ^^^ 0x00000000DEADBEEF#64)
  | _ => false

#guard
  let mBuf : Mem 64 := (Int.toBytes 8 (0x1000000000000005 : Int)).At 0x4000#64
  match interpModuleRoAuto roMod 64 "add_table_to_cell"
      [i32, i64] [i64] (2#32, 0x4000#64, ()) mBuf with
  | .ok (v, ()) _ => v == (0x00000000B5C0FBCF#64 + 0x1000000000000005#64)
  | _ => false

/-- Formal `FlatInterp` soundness theorem for `roMod1` via `ModuleOkRo.env_sound`. -/
theorem lookupK_interp_sound {ro : RoState} (hpack : RoState.ofModule 0x1000#64 roMod1 = .ok ro)
    {idx : BitVec 32} (hidx : idx.toNat < 4) (fuel : Nat) :
    InterpOk (fun (vs : Tup Val [i32]) m' => vs.1 = kMix32At idx.toNat ∧ m' = ∅)
      (fun _ _ _ _ => False)
      (interpModuleRo roMod1 ro fuel "lookup_k" [i32] [i32] (idx, ()) ∅) := by
  have hconf : RoState.Conforms roMod1 ro := RoState.ofModule_conforms hpack
  have hEnv := roMod1_ok.env_sound rfl hconf
  have hnodup : roMod1.namesNodup := (List.nodup_append.mp roMod1_ok.allNodup).1
  have hlook : lookupFn roMod1 "lookup_k" [i32] [i32] = some lookupK :=
    lookupFn_of_mem hnodup (fn := lookupKFn) List.mem_cons_self
  have ⟨hwf, hcalls, _, hwp⟩ := roMod1_ok.fnsOk ro hconf [] lookupKFn [] rfl
  have hspec : roEnv1Mono ro "lookup_k" [i32] [i32] (idx, ()) ∅
      (fun (vs : Tup Val [i32]) m' => vs.1 = kMix32At idx.toNat ∧ m' = ∅)
      (fun _ _ _ _ => False) :=
    ⟨rfl, rfl, rfl, hidx, rfl, rfl, rfl⟩
  have hwp_mod : Func.wpRo ro (Env.ofModule roMod1 (roEnv1Mono ro)) lookupK (idx, ()) ∅
      (fun (vs : Tup Val [i32]) m' => vs.1 = kMix32At idx.toNat ∧ m' = ∅)
      (fun _ _ _ _ => False) := by
    refine wpRo_env_agree_of_callsOk
      (hwf Val (fun _ => Unit) Cont (fun _ => Unit) (idx, ()) (Tup.units [i32]))
      hcalls (fun g as' bs' hmem => by simp [roMod1] at hmem) ∅
      (hwp (idx, ()) ∅ _ _ hspec)
  exact interpModuleRo_sound roMod1 ro (Env.ofModule roMod1 (roEnv1Mono ro)) hEnv
    "lookup_k" [i32] [i32] (idx, ()) ∅ _ _ lookupK hlook hwf hwp_mod fuel

/-! ## 6. `PrintC` C99 Emission + Live `-std=c99` ASan+UBSan Parity Against `FlatInterp` -/

private def containsSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

#guard match PrintC.ppTModule roMod with
  | .ok csrc =>
    containsSubstr csrc "TQBE_C_ALIGNAS(4) const uint8_t ro_k_mix32[16]" &&
    containsSubstr csrc "TQBE_C_ALIGNAS(16) const uint8_t ro_k_pad_hdr[16]" &&
    containsSubstr csrc "(uint64_t)(uintptr_t)(&(ro_k_mix32))" &&
    containsSubstr csrc "(uint64_t)(uintptr_t)(&(ro_k_pad_hdr))"
  | .error _ => false

#guard match PrintC.ppTModule zeroRoMod with
  | .ok csrc => !containsSubstr csrc "TQBE_C_ALIGNAS"
  | .error _ => false

#eval show IO Unit from do
  let cSrc ← match PrintC.ppTModule roMod with
    | .ok c => pure c
    | .error e => throw <| IO.userError s!"PrintC.ppTModule failed: {e}"
  let exp0 ← match interpModuleRoAuto roMod 64 "lookup_k" [i32] [i32] (0#32, ()) ∅ with
    | .ok (v, ()) _ => pure v.toNat
    | _ => throw <| IO.userError "FlatInterp lookup_k(0) failed"
  let exp1 ← match interpModuleRoAuto roMod 64 "lookup_k" [i32] [i32] (1#32, ()) ∅ with
    | .ok (v, ()) _ => pure v.toNat
    | _ => throw <| IO.userError "FlatInterp lookup_k(1) failed"
  let exp2 ← match interpModuleRoAuto roMod 64 "lookup_k" [i32] [i32] (2#32, ()) ∅ with
    | .ok (v, ()) _ => pure v.toNat
    | _ => throw <| IO.userError "FlatInterp lookup_k(2) failed"
  let exp3 ← match interpModuleRoAuto roMod 64 "lookup_k" [i32] [i32] (3#32, ()) ∅ with
    | .ok (v, ()) _ => pure v.toNat
    | _ => throw <| IO.userError "FlatInterp lookup_k(3) failed"
  let expMagic ← match interpModuleRoAuto roMod 64 "read_magic" [] [i64] () ∅ with
    | .ok (v, ()) _ => pure v.toNat
    | _ => throw <| IO.userError "FlatInterp read_magic() failed"
  let mBuf : Mem 64 := (Int.toBytes 8 (0x1000000000000005 : Int)).At 0x4000#64
  let expAdd ← match interpModuleRoAuto roMod 64 "add_table_to_cell"
      [i32, i64] [i64] (2#32, 0x4000#64, ()) mBuf with
    | .ok (v, ()) _ => pure v.toNat
    | _ => throw <| IO.userError "FlatInterp add_table_to_cell(2) failed"
  let harness := cSrc ++ s!"
#include <stdio.h>
int main(void) \{
  if (((uintptr_t)ro_k_pad_hdr % 16U) != 0U) return 10;
  if (lookup_k(0U) != {exp0}U) return 1;
  if (lookup_k(1U) != {exp1}U) return 2;
  if (lookup_k(2U) != {exp2}U) return 3;
  if (lookup_k(3U) != {exp3}U) return 4;
  if (read_magic() != {expMagic}ULL) return 5;
  uint64_t buf = 0x1000000000000005ULL;
  if (add_table_to_cell(2U, (uint64_t)(uintptr_t)&buf) != {expAdd}ULL) return 6;
  return 0;
}
"
  IO.FS.withTempDir fun dir => do
    let cPath := dir / "rodata_ro1_printc.c"
    let binPath := dir / "rodata_ro1_printc.bin"
    IO.FS.writeFile cPath harness
    let sanFlags := #[
      "-std=c99", "-O2", "-Wall", "-Wextra", "-Wpedantic", "-Werror",
      "-ILeanQbe/T/Runtime",
      "-fsanitize=address,undefined", "-fno-sanitize-recover=all",
      cPath.toString, "-o", binPath.toString
    ]
    let mut linked := false
    for cc in ["clang", "gcc"] do
      if !linked then
        let comp ← IO.Process.output { cmd := cc, args := sanFlags }
        if comp.exitCode == 0 then linked := true
    if !linked then
      let compGcc ← IO.Process.output { cmd := "gcc", args := sanFlags }
      throw <| IO.userError s!"PrintC C99 ASan+UBSan compile failed:\n{compGcc.stderr}"
    let runOut ← IO.Process.output { cmd := binPath.toString, args := #[] }
    if runOut.exitCode != 0 then
      throw <| IO.userError
        s!"PrintC sanitized binary failed (rc={runOut.exitCode}):\n{runOut.stderr}"

/-! ## 7. `<= std3` Axiom Audit -/

#assert_std3 LeanQbeTest.T.RodataCoreRo1Test.lookupK_wf
#assert_std3 LeanQbeTest.T.RodataCoreRo1Test.lookupK_wf_tac
#assert_std3 LeanQbeTest.T.RodataCoreRo1Test.readMagic_wf
#assert_std3 LeanQbeTest.T.RodataCoreRo1Test.addTableToCell_wf
#assert_std3 LeanQbeTest.T.RodataCoreRo1Test.roEnv1Mono_mono
#assert_std3 LeanQbeTest.T.RodataCoreRo1Test.roMod1_ok
#assert_std3 LeanQbeTest.T.RodataCoreRo1Test.roEnv2Clean_mono
#assert_std3 LeanQbeTest.T.RodataCoreRo1Test.roMod2_ok
#assert_std3 LeanQbeTest.T.RodataCoreRo1Test.roMod_linked_ok
#assert_std3 LeanQbeTest.T.RodataCoreRo1Test.addRoAndInputToOut_wf
#assert_std3 LeanQbeTest.T.RodataCoreRo1Test.addRoAndInputToOut_slro_frame
#assert_std3 LeanQbeTest.T.RodataCoreRo1Test.badWriteRo_wf
#assert_std3 LeanQbeTest.T.RodataCoreRo1Test.badWriteRo_rejected
#assert_std3 LeanQbeTest.T.RodataCoreRo1Test.inc64_wf
#assert_std3 LeanQbeTest.T.RodataCoreRo1Test.zeroRoMod_ok
#assert_std3 LeanQbeTest.T.RodataCoreRo1Test.zeroRoMod_okRo
#assert_std3 LeanQbeTest.T.RodataCoreRo1Test.zeroRoMod_roundtrip
#assert_std3 LeanQbeTest.T.RodataCoreRo1Test.lookupK_interp_sound

end LeanQbeTest.T.RodataCoreRo1Test
