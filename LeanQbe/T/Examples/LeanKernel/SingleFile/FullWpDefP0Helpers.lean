/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL3Plain
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Dec
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Positive Witness #1 (`def P0 : Sort 1 := Sort 0`) Helpers & Phase B Decode
(`SingleFile/FullWpDefP0Helpers`)

Architecture-free (`0` ISA imports, `0` `Core.Cert` / `0` `Env.Cert` imports, `<= std3`, `0`
`sorry`,
`0` `maxHeartbeats`):

1. **Cursor & `bytes` Stepping Helpers (`sf_bytes_split_at`, `sf_cur_u8_of_bytes`,
   `sf_cur_u32_of_bytes`, `sf_bytes_slice_of_bytes`)** + **`SfHeapBudget1` / `AllocMap` Helpers**
   (`sfHeapBudget1_of_addReg`, `sf_allocCap_le_2048`, `sf_allocMap_*`, `sf_liveObjs_add1`).
2. **Reusable `sfDecGenSpec` Freeing & Table-Destroy Combinators:**
   - `sfDecGen_nonFree` (scalar `1#64` or `1 < hdr.rc.toNat < 2^31`)
   - `sfDecGen_free_str` (`tag = 249`, `rc = 1`)
   - `sfDecGen_free_2chain_grow0` (`ngPfx → s_kf`, growing `del_stack: 0 → 16`)
   - `sfDecGen_free_2chain_fast16` (`s2 → lv2` decrementing `lv1`, and `s1' → lv1'` with scalar
   `1#64`)
   - `sfDecGen_free_defP0_decl` (complete 8-node zero-leak drain of `decl → dv → {cval → {nm →
   strP0, s1 → lv1}, s0}`, driving `rm.liveObjs: 8 → 0`!)
   - `sf_exprMap_clear_2slots`, `sf_exprPset_clear_1slot`, `sf_env_destroy_1slot`
3. **Phase B Valid-Stream Decoder Proof (`sf_decode_defP0`):** instantiates `sfDecodeFileOkDefnSpec`
   on `sfStreamDefP0` (`def P0 : Sort 1 := Sort 0`, 71 B) returning `0#32`, `decls` (`[decl]`),
   exact 8-node layout (`SfDefP0Objs`), `rm.liveObjs = 8`, `rm.delCap = 0`, and `SfHeapBudget1 ...
   48`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDefP0Helpers

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclCtors
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.Decode
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDecode
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDecode2
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpPlain
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpBadHdr
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Decode
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env2
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Check
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Check2
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL2Plain
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL3Plain
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Dec
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.FullWpDefP0Helpers leaked arch imports: {arch.toList}"

public section

/-! ## 1. `bytes` / Cursor Helpers, `SfHeapBudget1`, `AllocMap`, & Constants -/

/-- Exact `Level.succ 0` data word. -/
@[expose] def sfLv1Data : BitVec 64 := lkLevelSuccData 2221#64

/-- Exact `Level.succ (Level.succ 0)` data word. -/
@[expose] def sfLv2Data : BitVec 64 := lkLevelSuccData sfLv1Data

/-- Exact `Expr.sort 0` data word. -/
@[expose] def sfSort0Data : BitVec 64 := lkExprSortData 2221#64

/-- Exact `Expr.sort 1` data word. -/
@[expose] def sfSort1Data : BitVec 64 := lkExprSortData sfLv1Data

/-- Exact `Expr.sort 2` data word. -/
@[expose] def sfSort2Data : BitVec 64 := lkExprSortData sfLv2Data

/-- Exact `Name.str .anon "P0"` hash word (`sfHashStrBytes [0x50, 0x30]`). -/
@[expose] def sfNameP0Hash : BitVec 64 := lkMixHash 1723#64 (sfHashStrBytes [0x50, 0x30] 11#64)

/-- Exact `Name.str .anon "_kernel_fresh"` hash word. -/
@[expose] def sfNameKfHash : BitVec 64 :=
  lkMixHash 1723#64 (sfHashStrBytes sfKernelFreshBytes 11#64)

theorem sfSort1Data_hash_ne_sort0 : lkDataHash sfSort1Data ≠ lkDataHash sfSort0Data := by decide
theorem sfSort0Data_noFVar : lkDataHasFVar sfSort0Data = false := by decide
theorem sfSort0Data_noEMVar : lkDataHasExprMVar sfSort0Data = false := by decide
theorem sfSort0Data_noLMVar : lkDataHasLevelMVar sfSort0Data = false := by decide
theorem sfSort0Data_noLParam : lkDataHasLevelParam sfSort0Data = false := by decide
theorem sfSort1Data_noFVar : lkDataHasFVar sfSort1Data = false := by decide
theorem sfSort1Data_noEMVar : lkDataHasExprMVar sfSort1Data = false := by decide
theorem sfSort1Data_noLMVar : lkDataHasLevelMVar sfSort1Data = false := by decide
theorem sfSort1Data_noLParam : lkDataHasLevelParam sfSort1Data = false := by decide
theorem sfSort2Data_noFVar : lkDataHasFVar sfSort2Data = false := by decide
theorem sfSort2Data_noEMVar : lkDataHasExprMVar sfSort2Data = false := by decide
theorem sfSort2Data_noLMVar : lkDataHasLevelMVar sfSort2Data = false := by decide
theorem sfSort2Data_noLParam : lkDataHasLevelParam sfSort2Data = false := by decide
theorem sfSort0Data_loose : lkDataLooseBVarRange sfSort0Data = 0 := by decide
theorem sfSort1Data_loose : lkDataLooseBVarRange sfSort1Data = 0 := by decide
theorem sfSort2Data_loose : lkDataLooseBVarRange sfSort2Data = 0 := by decide

theorem sf_hdr_atPtr_eq_cell64 (p : BitVec 64) (h : LeanObjHdr) :
    LeanObjHdr.bytesRep.atPtr p h = cell64 p h.toWord := rfl

theorem sf_bytes_singleton_eq_cell (a : BitVec 64) (u : UInt8) :
    bytes a [u] = cell (t := i8) a u.toBitVec := by
  have hu : Int.toBytes 1 u.toBitVec.toInt = [u] := by
    have hbv : u.toBitVec.toNat = u.toNat := rfl
    have hmod : u.toBitVec.toInt % (2 : Int) ^ (8 * 1) = (u.toNat : Int) := by
      unfold BitVec.toInt; rw [hbv]; split <;> omega
    unfold Int.toBytes Int.take
    simp only [List.cons.injEq]
    refine ⟨?_, rfl⟩
    have h1 : (u.toBitVec.toInt % 256).toNat = u.toNat := by
      rw [show (256 : Int) = (2 : Int) ^ (8 * 1) from rfl, hmod]; exact Int.toNat_natCast u.toNat
    change (u.toBitVec.toInt % 256).toNat.toUInt8 = u
    rw [h1]; exact UInt8.ofNat_toNat
  unfold cell bytes
  change Eq ([u].At a) = Eq ((Int.toBytes 1 u.toBitVec.toInt).At a)
  rw [hu]

theorem sf_bytes_split_at (base : BitVec 64) (bs : List UInt8) (k : Nat)
    (hk : k ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64) :
    bytes base bs = (bytes base (bs.take k) ⋆ bytes (base + BitVec.ofNat 64 k) (bs.drop k)) := by
  have e := Mem.At_append_sep (bs.take k) (bs.drop k) base (by simp; omega)
  rw [List.take_append_drop, List.length_take_of_le hk] at e
  exact e

theorem sf_bytes_slice_of_bytes {base : BitVec 64} {bs : List UInt8} {pos n : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hbound : pos + n ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (hm : (bytes base bs ⋆ R) m) :
    (bytes (base + BitVec.ofNat 64 pos) ((bs.drop pos).take n) ⋆
     (bytes base (bs.take pos) ⋆
      bytes (base + BitVec.ofNat 64 (pos + n)) (bs.drop (pos + n)) ⋆ R)) m := by
  rw [sf_bytes_split_at base bs pos (by omega) hfit] at hm
  have h2 := sf_bytes_split_at (base + BitVec.ofNat 64 pos) (bs.drop pos) n
    (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)
  rw [List.drop_drop, show pos + n = pos + n from rfl, BitVec.add_assoc, ← BitVec.ofNat_add] at h2
  rw [h2] at hm
  framecalc using hm

theorem sf_bytes_cell8_at {base : BitVec 64} {bs : List UInt8} {pos : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hlt : pos < bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (hm : (bytes base bs ⋆ R) m) :
    ∃ Rb : Mem 64 → Prop, (cell (t := i8) (base + BitVec.ofNat 64 pos) (bs[pos]'hlt).toBitVec ⋆
      Rb) m := by
  have hsp := sf_bytes_slice_of_bytes (pos := pos) (n := 1) (by omega) hfit hm
  have h1 : (bs.drop pos).take 1 = [bs[pos]'hlt] := by
    rw [List.drop_eq_getElem_cons hlt]; rfl
  rw [h1, sf_bytes_singleton_eq_cell] at hsp
  exact ⟨_, hsp⟩

theorem sf_cur_u8_of_bytes {c buf : BitVec 64} {bs : List UInt8} {pos : Nat}
    {pad : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hlt : pos < bs.length) (hfit : bs.length < 2 ^ 64)
    (hm : (sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos) 0#32 pad ⋆
           bytes buf bs ⋆ R) m)
    (hK : ∀ m',
      (sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 (pos + 1)) 0#32 pad ⋆
           bytes buf bs ⋆ R) m' → Q ((bs[pos]'hlt).toBitVec.setWidth 32, ()) m') :
    sfCps sfCurU8Spec (c, ()) Q m := by
  refine ⟨buf, BitVec.ofNat 64 bs.length, BitVec.ofNat 64 pos, 0#32, pad, bytes buf bs ⋆ R,
    by framecalc using hm, ?_⟩
  have hule : (BitVec.ofNat 64 bs.length).ule (BitVec.ofNat 64 pos) = false := by
    unfold BitVec.ule; simp only [BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : bs.length < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : pos < 2 ^ 64), decide_eq_false_iff_not]; omega
  rw [ite_eq_right (by simp [hule])]
  obtain ⟨Rb, hmb⟩ := sf_bytes_cell8_at hlt (by omega) (m := m) (by framecalc using hm)
  refine ⟨(bs[pos]'hlt).toBitVec, Rb, hmb, fun m' hm' => hK m' ?_⟩
  have hadd : BitVec.ofNat 64 pos + 1#64 = BitVec.ofNat 64 (pos + 1) := by
    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
  rw [hadd] at hm'; framecalc using hm'

theorem sf_cur_u32_of_bytes {c buf : BitVec 64} {bs : List UInt8} {pos : Nat}
    {pad : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hbound : pos + 4 ≤ bs.length) (hfit : bs.length < 2 ^ 64)
    (hm : (sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos) 0#32 pad ⋆
           bytes buf bs ⋆ R) m)
    (hK : ∀ m',
      (sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 (pos + 4)) 0#32 pad ⋆
           bytes buf bs ⋆ R) m' →
      Q ((bs[pos]'(by omega)).toBitVec.setWidth 32 |||
         ((bs[pos + 1]'(by omega)).toBitVec.setWidth 32 <<< 8#32) |||
         ((bs[pos + 2]'(by omega)).toBitVec.setWidth 32 <<< 16#32) |||
         ((bs[pos + 3]'(by omega)).toBitVec.setWidth 32 <<< 24#32), ()) m') :
    sfCps sfCurU32Spec (c, ()) Q m := by
  refine ⟨buf, BitVec.ofNat 64 bs.length, BitVec.ofNat 64 pos, 0#32, pad, bytes buf bs ⋆ R,
    by framecalc using hm, ?_⟩
  have hult1 : (BitVec.ofNat 64 bs.length).ult (BitVec.ofNat 64 pos) = false := by
    unfold BitVec.ult; simp only [BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : bs.length < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : pos < 2 ^ 64), decide_eq_false_iff_not]; omega
  have hsub : BitVec.ofNat 64 bs.length - BitVec.ofNat 64 pos =
    BitVec.ofNat 64 (bs.length - pos) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat]; omega)]
    simp only [BitVec.toNat_ofNat]; omega
  have hult2 : (BitVec.ofNat 64 bs.length - BitVec.ofNat 64 pos).ult 4#64 = false := by
    rw [hsub]; unfold BitVec.ult; simp only [BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : bs.length - pos < 2 ^ 64),
      show (4#64 : BitVec 64).toNat = 4 from rfl, decide_eq_false_iff_not]; omega
  rw [ite_eq_right (by simp [hult1, hult2])]
  have hsp := sf_bytes_slice_of_bytes (pos := pos) (n := 4) hbound (by omega) (m := m)
    (by framecalc using hm)
  have h4 : (bs.drop pos).take 4 =
      [bs[pos]'(by omega), bs[pos + 1]'(by omega), bs[pos + 2]'(by omega),
        bs[pos + 3]'(by omega)] := by
    rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons, List.take_zero]
  rw [h4] at hsp
  have hcells : bytes (buf + BitVec.ofNat 64 pos)
      [bs[pos]'(by omega), bs[pos + 1]'(by omega), bs[pos + 2]'(by omega), bs[pos + 3]'(by omega)] =
      (cell (t := i8) (buf + BitVec.ofNat 64 pos) (bs[pos]'(by omega)).toBitVec ⋆
       cell (t := i8) (buf + (BitVec.ofNat 64 pos + 1#64)) (bs[pos + 1]'(by omega)).toBitVec ⋆
       cell (t := i8) (buf + (BitVec.ofNat 64 pos + 2#64)) (bs[pos + 2]'(by omega)).toBitVec ⋆
       cell (t := i8) (buf + (BitVec.ofNat 64 pos + 3#64)) (bs[pos + 3]'(by omega)).toBitVec) := by
    have s1 := sf_bytes_split_at (buf + BitVec.ofNat 64 pos)
      [bs[pos]'(by omega), bs[pos + 1]'(by omega), bs[pos + 2]'(by omega),
        bs[pos + 3]'(by omega)] 1 (by simp) (by simp)
    have s2 := sf_bytes_split_at (buf + BitVec.ofNat 64 pos + 1#64)
      [bs[pos + 1]'(by omega), bs[pos + 2]'(by omega), bs[pos + 3]'(by omega)] 1 (by simp) (by simp)
    have s3 := sf_bytes_split_at (buf + BitVec.ofNat 64 pos + 1#64 + 1#64)
      [bs[pos + 2]'(by omega), bs[pos + 3]'(by omega)] 1 (by simp) (by simp)
    dsimp only [List.take, List.drop] at s1 s2 s3
    rw [s1, s2, s3, sf_bytes_singleton_eq_cell, sf_bytes_singleton_eq_cell,
      sf_bytes_singleton_eq_cell, sf_bytes_singleton_eq_cell]
    simp only [BitVec.add_assoc, sep_assoc]
    rfl
  rw [hcells] at hsp
  refine ⟨(bs[pos]'(by omega)).toBitVec, (bs[pos + 1]'(by omega)).toBitVec,
    (bs[pos + 2]'(by omega)).toBitVec, (bs[pos + 3]'(by omega)).toBitVec, _,
    by framecalc using hsp, fun m' hm' => hK m' ?_⟩
  have hadd : BitVec.ofNat 64 pos + 4#64 = BitVec.ofNat 64 (pos + 4) := by
    rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]
  rw [hadd] at hm'; framecalc using hm'

theorem sfHeapBudget1_of_addReg (r0 : RegionEntry) (hge : 62 ≤ calcNumPages r0.base r0.cap) :
    SfHeapBudget1 [r0] AllocMap.empty 62 :=
  ⟨r0, [], rfl, fun _ _ h => by simp [AllocMap.empty] at h, by simpa using hge⟩

theorem sf_allocCap_le_2048 {n : Nat} (hle : n ≤ 2048) : allocCap n ≤ 2048 := by
  unfold allocCap
  split
  · exact sfSlabStride_le_2048 _
  · exact absurd hle (by omega)

theorem sf_liveObjs_add1 {n : Nat} (hlt : n < 1000) :
    (BitVec.ofNat 64 n + 1#64).toNat = n + 1 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem sf_allocMap_insert_self (live : AllocMap) (p : BitVec 64) (c : Nat) :
    (AllocMap.insert live p c) p = some c := by
  unfold AllocMap.insert; simp

theorem sf_allocMap_insert_ne (live : AllocMap) {p q : BitVec 64} (c : Nat) (hne : q ≠ p) :
    (AllocMap.insert live p c) q = live q := by
  unfold AllocMap.insert; simp [hne]

theorem sf_allocMap_erase_ne (live : AllocMap) {p q : BitVec 64} (hne : q ≠ p) :
    (AllocMap.erase live p) q = live q := by
  unfold AllocMap.erase; simp [hne]

theorem sf_allocMap_erase_insert_self (live : AllocMap) {p : BitVec 64} (c : Nat)
    (hnone : live p = none) :
    AllocMap.erase (AllocMap.insert live p c) p = live := by
  funext q; unfold AllocMap.erase AllocMap.insert
  by_cases h : q = p
  · subst h; simp [hnone]
  · simp [h]

theorem sf_allocMap_ne_of_none_some {live : AllocMap} {p q : BitVec 64} {c : Nat}
    (hn : live p = none) (hs : live q = some c) : p ≠ q := by
  intro heq; subst heq; rw [hn] at hs; cases hs

/-! ## 2. Reusable `sfDecGenSpec` Freeing & Table-Destroy Combinators -/

theorem sfDecGen_nonFree_scalar (rt : BitVec 64) (m : Mem 64) (Q : Post [i32])
    (hq : Q (0#32, ()) m) : sfDecGenSpec (rt, 1#64, ()) m Q (fun _ _ _ _ => False) :=
  Or.inl (by dsimp only [lkDecNonFreeSpec]; rw [ite_eq_left (Or.inr (by decide))]; exact hq)

theorem sfDecGen_nonFree_shared {rt o : BitVec 64} {hdr : LeanObjHdr} {R : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i32]} (hns : isTaggedScalar o = false) (ho0 : o ≠ 0#64)
    (hgt1 : 1 < hdr.rc.toNat) (hlt31 : hdr.rc.toNat < 2 ^ 31)
    (hm : (LeanObjHdr.bytesRep.atPtr o hdr ⋆ R) m)
    (hK : ∀ m', (LeanObjHdr.bytesRep.atPtr o { hdr with rc := hdr.rc - 1#32 } ⋆ R) m' →
      Q (0#32, ()) m') :
    sfDecGenSpec (rt, o, ()) m Q (fun _ _ _ _ => False) := by
  refine Or.inl ?_; dsimp only [lkDecNonFreeSpec]
  rw [ite_eq_right (by simp [ho0, hns])]
  have hnl : lkRcIsLastRef hdr.rc = false := by
    unfold lkRcIsLastRef lkRcLastMt
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    refine ⟨fun h => by have := congrArg BitVec.toNat h; simp at this; omega,
            fun h => by have := congrArg BitVec.toNat h; simp at this; omega⟩
  refine ⟨hdr, R, hnl, hm, fun m' hm' => hK m' (by
    unfold lkDecRc1 at hm'; rwa [ite_eq_left ⟨hgt1,
      hlt31⟩] at hm')⟩

theorem sfDropChild_scalar {rt cur : BitVec 64} {idx : Nat} {rest : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {K : Post [i64]}
    (hm : (cell64 (cur + 8#64 + BitVec.ofNat 64 (idx * 8)) 1#64 ⋆ R) m)
    (hK : ∀ m', (cell64 (cur + 8#64 + BitVec.ofNat 64 (idx * 8)) 1#64 ⋆ R) m' →
      sfDropChildrenLoopSpec rt cur (idx + 1) rest m' K) :
    sfDropChildrenLoopSpec rt cur idx (1#64 :: rest) m K :=
  ⟨⟨R, hm⟩, by
    dsimp only [sfCps, sfDecChildGenSpec]; rw [ite_eq_left (Or.inr (by decide))]
    exact ⟨rfl, R, hm, hK⟩⟩

theorem sfDropChild_push16 {rt cur c : BitVec 64} {idx : Nat} {rest : List (BitVec 64)}
    {hdr : LeanObjHdr} {rm : LkRtMeta} {ds : List (BitVec 64)} {R : Mem 64 → Prop}
    {m : Mem 64} {K : Post [i64]}
    (hc0 : c ≠ 0#64) (hns : isTaggedScalar c = false) (hrc1 : hdr.rc = 1#32)
    (hlt : rm.delLen < 16) (hcap : rm.delCap = 16) (hlen : ds.length = 16)
    (hm : (cell64 (cur + 8#64 + BitVec.ofNat 64 (idx * 8)) c ⋆
           LeanObjHdr.bytesRep.atPtr c hdr ⋆ lkRtMetaMem rt rm ⋆ array64 rm.delStack ds ⋆ R) m)
    (hK : ∀ m', (cell64 (cur + 8#64 + BitVec.ofNat 64 (idx * 8)) 1#64 ⋆
           LeanObjHdr.bytesRep.atPtr c hdr ⋆
           lkRtMetaMem rt { rm with delLen := rm.delLen + 1 } ⋆
           array64 rm.delStack (ds.set rm.delLen c) ⋆ R) m' →
      sfDropChildrenLoopSpec rt cur (idx + 1) rest m' K) :
    sfDropChildrenLoopSpec rt cur idx (c :: rest) m K := by
  refine ⟨⟨_, by framecalc using hm⟩, ?_⟩
  dsimp only [sfCps, sfDecChildGenSpec]; rw [ite_eq_right (by simp [hc0, hns])]
  refine ⟨hdr, _, by framecalc using hm, ?_⟩
  rw [ite_eq_left hrc1]
  refine Or.inr ⟨rm, ds,
    cell64 (cur + 8#64 + BitVec.ofNat 64 (idx * 8)) c ⋆ LeanObjHdr.bytesRep.atPtr c hdr ⋆ R,
    hlt, hcap, hlen, by framecalc using hm, fun m1 hm1 =>
      ⟨rfl, rfl,
       LeanObjHdr.bytesRep.atPtr c hdr ⋆ lkRtMetaMem rt { rm with delLen := rm.delLen + 1 } ⋆
       array64 rm.delStack (ds.set rm.delLen c) ⋆ R,
       by framecalc using hm1, fun m2 hm2 => hK m2 (by framecalc using hm2)⟩⟩

theorem sfDecChild_scalar (rt : BitVec 64) (m : Mem 64) (Q : Post [i64])
    (hq : Q (1#64, ()) m) : sfCps sfDecChildGenSpec (rt, 1#64, ()) Q m := by
  dsimp only [sfCps, sfDecChildGenSpec]; rw [ite_eq_left (Or.inr (by decide))]; exact hq

theorem sfDecChild_shared {rt o : BitVec 64} {hdr : LeanObjHdr} {R : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]} (hns : isTaggedScalar o = false) (ho0 : o ≠ 0#64)
    (hgt1 : 1 < hdr.rc.toNat) (hlt31 : hdr.rc.toNat < 2 ^ 31)
    (hm : (LeanObjHdr.bytesRep.atPtr o hdr ⋆ R) m)
    (hK : ∀ m', (LeanObjHdr.bytesRep.atPtr o { hdr with rc := hdr.rc - 1#32 } ⋆ R) m' →
      Q (1#64, ()) m') :
    sfCps sfDecChildGenSpec (rt, o, ()) Q m := by
  dsimp only [sfCps, sfDecChildGenSpec]; rw [ite_eq_right (by simp [ho0, hns])]
  have hne1 : hdr.rc ≠ 1#32 := fun h => by have := congrArg BitVec.toNat h; simp at this; omega
  refine ⟨hdr, R, hm, ?_⟩; rw [ite_eq_right hne1]
  refine ⟨hgt1, hlt31, fun m' hm' => hK m' ?_⟩
  unfold lkDecRc1 at hm'; rw [ite_eq_left ⟨hgt1, hlt31⟩] at hm'; exact hm'

theorem sfDecChild_push16 {rt c : BitVec 64} {hdr : LeanObjHdr} {rm : LkRtMeta}
    {ds : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hc0 : c ≠ 0#64) (hns : isTaggedScalar c = false) (hrc1 : hdr.rc = 1#32)
    (hlt : rm.delLen < 16) (hcap : rm.delCap = 16) (hlen : ds.length = 16)
    (hm : (LeanObjHdr.bytesRep.atPtr c hdr ⋆ lkRtMetaMem rt rm ⋆ array64 rm.delStack ds ⋆ R) m)
    (hK : ∀ m', (LeanObjHdr.bytesRep.atPtr c hdr ⋆
        lkRtMetaMem rt { rm with delLen := rm.delLen + 1 } ⋆
        array64 rm.delStack (ds.set rm.delLen c) ⋆ R) m' → Q (1#64, ()) m') :
    sfCps sfDecChildGenSpec (rt, c, ()) Q m := by
  dsimp only [sfCps, sfDecChildGenSpec]; rw [ite_eq_right (by simp [hc0, hns])]
  refine ⟨hdr, lkRtMetaMem rt rm ⋆ array64 rm.delStack ds ⋆ R, by framecalc using hm, ?_⟩
  rw [ite_eq_left hrc1]
  exact Or.inr ⟨rm, ds, LeanObjHdr.bytesRep.atPtr c hdr ⋆ R, hlt, hcap, hlen,
    by framecalc using hm, fun m' hm' => ⟨rfl, hK m' (by framecalc using hm')⟩⟩

/-- Convert a heap string layout (`p + 8..p + cap`) into `region (p + 8#64) (cap - 8)`. -/
theorem sf_str_payload_to_region {p sz sc ul : BitVec 64} {bs : List UInt8} {cap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hcap : 32 + bs.length + 1 ≤ cap) (hfit : cap ≤ 2 ^ 64)
    (hm : (cell64 (p + 8#64) sz ⋆ cell64 (p + 16#64) sc ⋆ cell64 (p + 24#64) ul ⋆
           bytes (p + 32#64) (bs ++ [0]) ⋆
           region (p + BitVec.ofNat 64 (32 + bs.length + 1)) (cap - (32 + bs.length + 1)) ⋆ R) m) :
    (region (p + 8#64) (cap - 8) ⋆ R) m := by
  have ha3 : (array64 (p + 8#64) [sz, sc, ul] ⋆
      (bytes (p + 32#64) (bs ++ [0]) ⋆
       region (p + BitVec.ofNat 64 (32 + bs.length + 1)) (cap - (32 + bs.length + 1)) ⋆ R)) m := by
    simp only [array64, BitVec.add_assoc]; framecalc using hm
  have hr24 : (region (p + 8#64) 24 ⋆
      (bytes (p + 32#64) (bs ++ [0]) ⋆
       region (p + BitVec.ofNat 64 (32 + bs.length + 1)) (cap - (32 + bs.length + 1)) ⋆ R)) m :=
    sf_array64_to_region (base := p + 8#64) (vs := [sz, sc, ul]) (by simp) (m := m) ha3
  have hbReg : (region (p + 32#64) (bs.length + 1) ⋆
      (region (p + 8#64) 24 ⋆
       region (p + BitVec.ofNat 64 (32 + bs.length + 1)) (cap - (32 + bs.length + 1)) ⋆ R)) m := by
    have hr24' : (bytes (p + 32#64) (bs ++ [0]) ⋆
        (region (p + 8#64) 24 ⋆
         region (p + BitVec.ofNat 64 (32 + bs.length + 1)) (cap - (32 + bs.length + 1)) ⋆
           R)) m := by
      framecalc using hr24
    have h1 := sep_mono (P := bytes (p + 32#64) (bs ++ [0])) (fun _ h => bytes_to_region h) hr24'
    simpa [List.length_append] using h1
  have hm1 := sf_region_merge (a := p + 8#64) (n₁ := 24) (n₂ := bs.length + 1) (by omega)
    (m := m) (by rw [BitVec.add_assoc]; framecalc using hbReg)
  have haEnd : p + 8#64 + BitVec.ofNat 64 (24 + (bs.length + 1)) =
      p + BitVec.ofNat 64 (32 + bs.length + 1) := by
    rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
      ← BitVec.ofNat_add]; congr 2; omega
  have hm2 := sf_region_merge (a := p + 8#64) (n₁ := 24 + (bs.length + 1))
    (n₂ := cap - (32 + bs.length + 1)) (by omega) (m := m) (by rw [haEnd]; framecalc using hm1)
  rw [show 24 + (bs.length + 1) + (cap - (32 + bs.length + 1)) = cap - 8 by omega] at hm2
  exact hm2

/-- Convert a `k`-field + 1-u64-scalar ctor tail (`p + 8..p + cap`) into `region (p + 8#64) (cap -
8)`. -/
theorem sf_ctor_u64s_to_region {p : BitVec 64} {ws : List (BitVec 64)} {cap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hcap : 8 + ws.length * 8 ≤ cap) (hfit : cap ≤ 2 ^ 64)
    (hm : (array64 (p + 8#64) ws ⋆
           region (p + BitVec.ofNat 64 (8 + ws.length * 8)) (cap - (8 + ws.length * 8)) ⋆ R) m) :
    (region (p + 8#64) (cap - 8) ⋆ R) m := by
  have hr1 := sf_array64_to_region (base := p + 8#64) (vs := ws) (by omega) (m := m)
    (by framecalc using hm)
  have ha : p + 8#64 + BitVec.ofNat 64 (ws.length * 8) = p + BitVec.ofNat 64 (8 + ws.length * 8) :=
    by
    rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
  have hm1 := sf_region_merge (a := p + 8#64) (n₁ := ws.length * 8) (n₂ :=
    cap - (8 + ws.length * 8))
    (by omega) (m := m) (by rw [ha]; framecalc using hr1)
  rw [show ws.length * 8 + (cap - (8 + ws.length * 8)) = cap - 8 by omega] at hm1
  exact hm1

/-- Free a 2-node `Name.str .anon <str>` chain (`parent (tag = 1, other = 2, [1#64, str]) → str`)
starting from `del_cap = 0` (`¬ MultiMayOom regs 128`), growing `del_stack: 0 → 16`! -/
theorem sfDecGen_free_nameStr_grow0 {rt nm s : BitVec 64} {hNm : LeanObjHdr} {nh : BitVec 64}
    {sz sc ul : BitVec 64} {bs : List UInt8} {nmCap sCap : Nat}
    {regs : List RegionEntry} {live : AllocMap} {rm : LkRtMeta} {R : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i32]}
    (hnm0 : nm ≠ 0#64) (hnsNm : isTaggedScalar nm =
      false) (hs0 : s ≠ 0#64) (hnsS : isTaggedScalar s = false)
    (hNmHdr : hNm = lkMkCtorHdr 1 2 8)
    (hnmCap : 32 ≤ nmCap) (hnmFit : nmCap ≤ 2 ^ 64) (hsCap : 32 + bs.length + 1 ≤ sCap) (hsFit :
      sCap ≤ 2 ^ 64)
    (hlvNm : live nm = some nmCap) (hlvS : (AllocMap.erase live nm) s = some sCap)
    (hlo : 2 ≤ rm.liveObjs) (hloLt : rm.liveObjs < 1000)
    (hds0 : rm.delStack = 0#64) (hdl0 : rm.delLen = 0) (hdc0 : rm.delCap = 0)
    (hno128 : ¬ MultiMayOom regs 128)
    (hm : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
           LeanObjHdr.bytesRep.atPtr nm hNm ⋆
           cell64 (nm + 8#64) 1#64 ⋆ cell64 (nm + 16#64) s ⋆ cell64 (nm + 24#64) nh ⋆
           region (nm + 32#64) (nmCap - 32) ⋆
           LeanObjHdr.bytesRep.atPtr s lkStrHdr ⋆
           cell64 (s + 8#64) sz ⋆ cell64 (s + 16#64) sc ⋆ cell64 (s + 24#64) ul ⋆
           bytes (s + 32#64) (bs ++ [0]) ⋆
           region (s + BitVec.ofNat 64 (32 + bs.length + 1)) (sCap - (32 + bs.length + 1)) ⋆ R) m)
    (hK : ∀ (dsPtr : BitVec 64) (dsCap : Nat) (ds : List (BitVec 64))
            (regs' : List RegionEntry) (m' : Mem 64),
      SameRegionsGeom regs regs' →
      dsPtr ≠ 0#64 → dsPtr.toNat % 16 = 0 → 128 ≤ dsCap → dsCap = allocCap 128 → dsCap ≤ 2 ^ 64 →
      live dsPtr = none → ds.length = 16 →
      (MultiHeapInv rt regs' (AllocMap.erase (AllocMap.erase (AllocMap.insert live dsPtr dsCap) nm)
        s) ⋆
       lkRtMetaMem rt
         { rm with delStack := dsPtr, delLen := 0, delCap := 16, liveObjs := rm.liveObjs - 2 } ⋆
       array64 dsPtr ds ⋆ region (dsPtr + 128#64) (dsCap - 128) ⋆ R) m' →
      Q (1#32, ()) m') :
    sfDecGenSpec (rt, nm, ()) m Q (fun _ _ _ _ => False) := by
  subst hNmHdr
  refine Or.inr ⟨hnm0, hnsNm, lkMkCtorHdr 1 2 8, _, 2, rfl, by framecalc using hm, ?_⟩
  -- Drain step 1: `cur = nm` (`tag = 1`, `other = 2`, children `[1#64, s]`)
  refine ⟨lkMkCtorHdr 1 2 8, _, by framecalc using hm, ?_⟩
  rw [ite_eq_right (by decide)]
  refine ⟨by decide, [1#64, s], rfl, ?_⟩
  -- Child 0: `1#64` (scalar no-op)
  refine ⟨⟨_,
    by rw [show nm + 8#64 + BitVec.ofNat 64 (0 * 8) = nm + 8#64 by simp]; framecalc using hm⟩,
    sfDecChild_scalar rt m _ ⟨rfl, _,
      by rw [show nm + 8#64 + BitVec.ofNat 64 (0 * 8) = nm + 8#64 by simp]; framecalc using hm,
      fun m1 hm1 => ?_⟩⟩
  rw [show nm + 8#64 + BitVec.ofNat 64 (0 * 8) = nm + 8#64 by simp] at hm1
  -- Child 1: `s` (`rc = 1`, calls `sfDelPushGrow0Spec`!)
  have ha16 : nm + 8#64 + BitVec.ofNat 64 (1 * 8) = nm + 16#64 := by rw [BitVec.add_assoc]; rfl
  refine ⟨⟨_, by rw [ha16]; framecalc using hm1⟩, ?_⟩
  dsimp only [sfCps, sfDecChildGenSpec]; rw [ite_eq_right (by simp [hs0, hnsS])]
  refine ⟨lkStrHdr, _, by framecalc using hm1, ?_⟩
  rw [ite_eq_left (by decide : lkStrHdr.rc = 1#32)]
  refine Or.inl ⟨regs, live, rm, _, hds0, hdl0, hdc0, hno128, by framecalc using hm1,
    fun dsPtr regs1 dsCap rest m2 hgeom1 hdsNe hdsAl hge128 hcapDs hfitDs hnoneDs hrestLen hm2 =>
      ?_⟩
  refine ⟨rfl, rfl, _, by rw [ha16]; framecalc using hm2, fun m3 hm3 => ?_⟩
  rw [ha16] at hm3
  -- End of `nm` children loop -> free `nm`, decrement `liveObjs`, pop `s`!
  have hnmReg : (region (nm + 8#64) (nmCap - 8) ⋆
      (LeanObjHdr.bytesRep.atPtr nm (lkMkCtorHdr 1 2 8) ⋆
       MultiHeapInv rt regs1 (AllocMap.insert live dsPtr dsCap) ⋆
       lkRtMetaMem rt { rm with delStack := dsPtr, delLen := 1, delCap := 16 } ⋆
       array64 dsPtr (s :: rest) ⋆ region (dsPtr + 128#64) (dsCap - 128) ⋆
       LeanObjHdr.bytesRep.atPtr s lkStrHdr ⋆
       cell64 (s + 8#64) sz ⋆ cell64 (s + 16#64) sc ⋆ cell64 (s + 24#64) ul ⋆
       bytes (s + 32#64) (bs ++ [0]) ⋆
       region (s + BitVec.ofNat 64 (32 + bs.length + 1)) (sCap - (32 + bs.length + 1)) ⋆ R)) m3 :=
    sf_ctor_u64s_to_region (p := nm) (ws := [1#64, 1#64, nh]) (cap := nmCap) (by omega) hnmFit
      (by simp only [array64, BitVec.add_assoc]; framecalc using hm3)
  have hnmRegW : (cell64 nm (lkMkCtorHdr 1 2 8).toWord ⋆ region (nm + 8#64) (nmCap - 8) ⋆
      MultiHeapInv rt regs1 (AllocMap.insert live dsPtr dsCap) ⋆
      lkRtMetaMem rt { rm with delStack := dsPtr, delLen := 1, delCap := 16 } ⋆
      (array64 dsPtr (s :: rest) ⋆ region (dsPtr + 128#64) (dsCap - 128) ⋆
       LeanObjHdr.bytesRep.atPtr s lkStrHdr ⋆
       cell64 (s + 8#64) sz ⋆ cell64 (s + 16#64) sc ⋆ cell64 (s + 24#64) ul ⋆
       bytes (s + 32#64) (bs ++ [0]) ⋆
       region (s + BitVec.ofNat 64 (32 + bs.length + 1)) (sCap - (32 + bs.length + 1)) ⋆
         R)) m3 := by
    rw [← sf_hdr_atPtr_eq_cell64]; framecalc using hnmReg
  have hdsNeNm : nm ≠ dsPtr := (sf_allocMap_ne_of_none_some hnoneDs hlvNm).symm
  have hlvNm1 : (AllocMap.insert live dsPtr dsCap) nm = some nmCap := by
    rw [sf_allocMap_insert_ne _ _ hdsNeNm, hlvNm]
  refine ⟨rfl, (lkMkCtorHdr 1 2 8).toWord, nmCap, regs1, AllocMap.insert live dsPtr dsCap,
    { rm with delStack := dsPtr, delLen := 1, delCap := 16 }, _,
    hnm0, by omega, hnmFit, hlvNm1, by dsimp only; omega, by dsimp only; omega, hnmRegW,
    fun regs2 m4 hgeom2 => ?_⟩
  rw [dite_eq_right (by decide : (1 : Nat) ≠ 0)]
  refine ⟨by dsimp only; omega, fun hm4 => ?_⟩
  refine ⟨s :: rest, _, by dsimp only; rw [List.length_cons, hrestLen]; omega,
    by rw [List.length_cons, hrestLen]; omega, by framecalc using hm4, ?_⟩
  -- Drain step 2: `cur = s` (`tag = 249` string, 0 children -> free `s`, `delLen = 0` -> done!)
  dsimp only
  change sfDecDrainLoopSpec rt 1 s m4 Q
  refine ⟨lkStrHdr, _, by framecalc using hm4, ?_⟩
  rw [ite_eq_left (by decide : lkStrHdr.tag = 249#8)]
  have hsReg := sf_str_payload_to_region (p := s) (cap := sCap) hsCap hsFit (m := m4)
    (by framecalc using hm4)
  have hsRegW : (cell64 s lkStrHdr.toWord ⋆ region (s + 8#64) (sCap - 8) ⋆
      MultiHeapInv rt regs2 (AllocMap.erase (AllocMap.insert live dsPtr dsCap) nm) ⋆
      lkRtMetaMem rt
        { rm with delStack := dsPtr, delLen := 0, delCap := 16, liveObjs := rm.liveObjs - 1 } ⋆
      (array64 dsPtr (s :: rest) ⋆ region (dsPtr + 128#64) (dsCap - 128) ⋆ R)) m4 := by
    rw [← sf_hdr_atPtr_eq_cell64]; framecalc using hsReg
  have hnmNeS : s ≠ nm := by
    intro h; subst h; unfold AllocMap.erase at hlvS; simp at hlvS
  have hlvS0 : live s = some sCap := by
    rwa [sf_allocMap_erase_ne _ hnmNeS] at hlvS
  have hdsNeS : s ≠ dsPtr := (sf_allocMap_ne_of_none_some hnoneDs hlvS0).symm
  have hlvS2 : (AllocMap.erase (AllocMap.insert live dsPtr dsCap) nm) s = some sCap := by
    rw [sf_allocMap_erase_ne _ hnmNeS, sf_allocMap_insert_ne _ _ hdsNeS, hlvS0]
  refine ⟨rfl, lkStrHdr.toWord, sCap, regs2, AllocMap.erase (AllocMap.insert live dsPtr dsCap) nm,
    { rm with delStack := dsPtr, delLen := 0, delCap := 16, liveObjs := rm.liveObjs - 1 }, _,
    hs0, by omega, hsFit, hlvS2, by dsimp only; omega, by dsimp only; omega, hsRegW,
    fun regs3 m5 hgeom3 => ?_⟩
  rw [dite_eq_left rfl]
  intro hm5
  refine hK dsPtr dsCap (s :: rest) regs3 m5 (sf_geom_trans hgeom1 (sf_geom_trans hgeom2 hgeom3))
    hdsNe hdsAl hge128 hcapDs hfitDs hnoneDs (by simp [hrestLen]) ?_
  rw [show rm.liveObjs - 1 - 1 = rm.liveObjs - 2 by omega] at hm5
  framecalc using hm5

/-- Free a 2-node `Sort (Succ u)` chain (`parent (tag = 3, other = 1, [lv], ed) → lv (tag = 1, other
= 1, [u], ld)`)
when `del_cap = 16, del_len = 0` (`u` is handled by `sfDecChildGenSpec` — either scalar `1#64` or
shared `rc ≥ 2`)! -/
theorem sfDecGen_free_sortSucc_fast16 {rt s lv u : BitVec 64} {ed ld : BitVec 64}
    {sCap lvCap : Nat} {regs : List RegionEntry} {live : AllocMap} {rm : LkRtMeta}
    {ds : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hs0 : s ≠ 0#64) (hnsS : isTaggedScalar s = false)
    (hlv0 : lv ≠ 0#64) (hnsLv : isTaggedScalar lv = false)
    (hsCap : 24 ≤ sCap) (hsFit : sCap ≤ 2 ^ 64)
    (hlvCap : 24 ≤ lvCap) (hlvFit : lvCap ≤ 2 ^ 64)
    (hlvS : live s = some sCap) (hlvLv : (AllocMap.erase live s) lv = some lvCap)
    (hlo : 2 ≤ rm.liveObjs) (hloLt : rm.liveObjs < 1000)
    (hdl0 : rm.delLen = 0) (hdc16 : rm.delCap = 16) (hdsLen : ds.length = 16)
    (hm : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ array64 rm.delStack ds ⋆
           LeanObjHdr.bytesRep.atPtr s (lkMkCtorHdr 3 1 8) ⋆
           cell64 (s + 8#64) lv ⋆ cell64 (s + 16#64) ed ⋆ region (s + 24#64) (sCap - 24) ⋆
           LeanObjHdr.bytesRep.atPtr lv (lkMkCtorHdr 1 1 8) ⋆
           cell64 (lv + 8#64) u ⋆ cell64 (lv + 16#64) ld ⋆ region (lv + 24#64) (lvCap - 24) ⋆ R) m)
    (hK : ∀ (regs1 : List RegionEntry) (m1 : Mem 64), SameRegionsGeom regs regs1 →
      (MultiHeapInv rt regs1 (AllocMap.erase live s) ⋆
       lkRtMetaMem rt { rm with delLen := 0, liveObjs := rm.liveObjs - 1 } ⋆
       array64 rm.delStack (ds.set 0 lv) ⋆
       LeanObjHdr.bytesRep.atPtr lv (lkMkCtorHdr 1 1 8) ⋆
       cell64 (lv + 8#64) u ⋆ cell64 (lv + 16#64) ld ⋆ region (lv + 24#64) (lvCap - 24) ⋆ R) m1 →
      sfCps sfDecChildGenSpec (rt, u, ()) (fun (ok, ()) m2 =>
        ok = 1#64 ∧
        ∃ (R2 : Mem 64 → Prop),
          (MultiHeapInv rt regs1 (AllocMap.erase live s) ⋆
           lkRtMetaMem rt { rm with delLen := 0, liveObjs := rm.liveObjs - 1 } ⋆
           array64 rm.delStack (ds.set 0 lv) ⋆
           LeanObjHdr.bytesRep.atPtr lv (lkMkCtorHdr 1 1 8) ⋆
           cell64 (lv + 8#64) u ⋆ cell64 (lv + 16#64) ld ⋆ region (lv + 24#64) (lvCap - 24) ⋆
             R2) m2 ∧
          ∀ (regs2 : List RegionEntry) (m3 : Mem 64), SameRegionsGeom regs1 regs2 →
            (MultiHeapInv rt regs2 (AllocMap.erase (AllocMap.erase live s) lv) ⋆
             lkRtMetaMem rt { rm with delLen := 0, liveObjs := rm.liveObjs - 2 } ⋆
             array64 rm.delStack (ds.set 0 lv) ⋆ R2) m3 →
            Q (1#32, ()) m3) m1) :
    sfDecGenSpec (rt, s, ()) m Q (fun _ _ _ _ => False) := by
  refine Or.inr ⟨hs0, hnsS, lkMkCtorHdr 3 1 8, _, 2, rfl, by framecalc using hm, ?_⟩
  -- Drain step 1: `cur = s` (`tag = 3`, `other = 1`, `[lv]`)
  refine ⟨lkMkCtorHdr 3 1 8, _, by framecalc using hm, ?_⟩
  rw [ite_eq_right (by decide)]
  refine ⟨by decide, [lv], rfl, ?_⟩
  refine sfDropChild_push16 hlv0 hnsLv rfl (by omega) hdc16 hdsLen (m := m)
    (by rw [show s + 8#64 + BitVec.ofNat 64 (0 * 8) = s + 8#64 by simp]; framecalc using hm)
    fun m2 hm2 => ?_
  rw [show s + 8#64 + BitVec.ofNat 64 (0 * 8) = s + 8#64 by simp, hdl0] at hm2
  have hsReg := sf_ctor_u64s_to_region (p := s) (ws := [1#64, ed]) (cap := sCap) (by omega) hsFit
    (m := m2) (by simp only [array64, BitVec.add_assoc]; framecalc using hm2)
  have hsRegW : (cell64 s (lkMkCtorHdr 3 1 8).toWord ⋆ region (s + 8#64) (sCap - 8) ⋆
      MultiHeapInv rt regs live ⋆ lkRtMetaMem rt { rm with delLen := 1 } ⋆
      (array64 rm.delStack (ds.set 0 lv) ⋆ LeanObjHdr.bytesRep.atPtr lv (lkMkCtorHdr 1 1 8) ⋆
       cell64 (lv + 8#64) u ⋆ cell64 (lv + 16#64) ld ⋆ region (lv + 24#64) (lvCap - 24) ⋆
         R)) m2 := by
    rw [← sf_hdr_atPtr_eq_cell64]; framecalc using hsReg
  refine ⟨rfl, (lkMkCtorHdr 3 1 8).toWord, sCap, regs, live, { rm with delLen := 1 }, _,
    hs0, by omega, hsFit, hlvS, by dsimp only; omega, by dsimp only; omega, hsRegW,
    fun regs1 m3 hgeom1 => ?_⟩
  rw [dite_eq_right (by decide : (1 : Nat) ≠ 0)]
  refine ⟨by dsimp only; omega, fun hm3 => ?_⟩
  refine ⟨ds.set 0 lv, _, by simp [hdsLen], by simp [hdsLen], by framecalc using hm3, ?_⟩
  -- Drain step 2: `cur = (ds.set 0 lv)[0] = lv` (`tag = 1`, `other = 1`, `[u]`)
  dsimp only
  have hget0 : (ds.set 0 lv)[0]'(by simp [hdsLen]) = lv := List.getElem_set_self (by simp [hdsLen])
  rw [hget0]
  refine ⟨lkMkCtorHdr 1 1 8, _, by framecalc using hm3, ?_⟩
  rw [ite_eq_right (by decide)]
  refine ⟨by decide, [u], rfl, ?_⟩
  refine ⟨⟨_,
    by rw [show lv + 8#64 + BitVec.ofNat 64 (0 * 8) = lv + 8#64 by simp]; framecalc using hm3⟩,
    sfCps_mono sfDecChildGenSpec_mono (hK regs1 m3 hgeom1 (by framecalc using hm3))
      fun ⟨ok, ⟨⟩⟩ m4 ⟨hok, R2, hm4, hk3⟩ => ⟨hok,
        MultiHeapInv rt regs1 (AllocMap.erase live s) ⋆
        lkRtMetaMem rt { rm with delLen := 0, liveObjs := rm.liveObjs - 1 } ⋆
        array64 rm.delStack (ds.set 0 lv) ⋆
        LeanObjHdr.bytesRep.atPtr lv (lkMkCtorHdr 1 1 8) ⋆
        cell64 (lv + 16#64) ld ⋆ region (lv + 24#64) (lvCap - 24) ⋆ R2,
        by rw [show lv + 8#64 + BitVec.ofNat 64 (0 * 8) = lv + 8#64 by simp]; framecalc using hm4,
        fun m5 hm5 => ?_⟩⟩
  rw [show lv + 8#64 + BitVec.ofNat 64 (0 * 8) = lv + 8#64 by simp] at hm5
  have hlvReg := sf_ctor_u64s_to_region (p := lv) (ws := [1#64,
    ld]) (cap := lvCap) (by omega) hlvFit
    (m := m5) (by simp only [array64, BitVec.add_assoc]; framecalc using hm5)
  have hlvRegW : (cell64 lv (lkMkCtorHdr 1 1 8).toWord ⋆ region (lv + 8#64) (lvCap - 8) ⋆
      MultiHeapInv rt regs1 (AllocMap.erase live s) ⋆
      lkRtMetaMem rt { rm with delLen := 0, liveObjs := rm.liveObjs - 1 } ⋆
      (array64 rm.delStack (ds.set 0 lv) ⋆ R2)) m5 := by
    rw [← sf_hdr_atPtr_eq_cell64]; framecalc using hlvReg
  refine ⟨rfl, (lkMkCtorHdr 1 1 8).toWord, lvCap, regs1, AllocMap.erase live s,
    { rm with delLen := 0, liveObjs := rm.liveObjs - 1 }, _,
    hlv0, by omega, hlvFit, hlvLv, by dsimp only; omega, by dsimp only; omega, hlvRegW,
    fun regs2 m6 hgeom2 => ?_⟩
  rw [dite_eq_left rfl]; intro hm6
  rw [show rm.liveObjs - 1 - 1 = rm.liveObjs - 2 by omega] at hm6
  exact hk3 regs2 m6 hgeom2 (by framecalc using hm6)

/-- Complete decoded 8-object bundle for `def P0 : Sort 1 := Sort 0` (`sfStreamDefP0`). -/
structure SfDefP0Objs where
  decl : BitVec 64
  dv : BitVec 64
  cval : BitVec 64
  nm : BitVec 64
  strP0 : BitVec 64
  lv1 : BitVec 64
  s1 : BitVec 64
  s0 : BitVec 64
  declCap : Nat
  dvCap : Nat
  cvalCap : Nat
  nmCap : Nat
  strCap : Nat
  lv1Cap : Nat
  s1Cap : Nat
  s0Cap : Nat

/-- Validity of all 8 pointers & capacities in `SfDefP0Objs`. -/
@[expose] def SfDefP0Objs.Wf (o : SfDefP0Objs) : Prop :=
  o.decl ≠ 0#64 ∧ isTaggedScalar o.decl = false ∧ 16 ≤ o.declCap ∧ o.declCap ≤ 2048 ∧
  o.dv ≠ 0#64 ∧ isTaggedScalar o.dv = false ∧ 48 ≤ o.dvCap ∧ o.dvCap ≤ 2048 ∧
  o.cval ≠ 0#64 ∧ isTaggedScalar o.cval = false ∧ 32 ≤ o.cvalCap ∧ o.cvalCap ≤ 2048 ∧
  o.nm ≠ 0#64 ∧ isTaggedScalar o.nm = false ∧ 32 ≤ o.nmCap ∧ o.nmCap ≤ 2048 ∧
  o.strP0 ≠ 0#64 ∧ isTaggedScalar o.strP0 = false ∧ 35 ≤ o.strCap ∧ o.strCap ≤ 2048 ∧
  o.lv1 ≠ 0#64 ∧ isTaggedScalar o.lv1 = false ∧ 24 ≤ o.lv1Cap ∧ o.lv1Cap ≤ 2048 ∧
  o.s1 ≠ 0#64 ∧ isTaggedScalar o.s1 = false ∧ 24 ≤ o.s1Cap ∧ o.s1Cap ≤ 2048 ∧
  o.s0 ≠ 0#64 ∧ isTaggedScalar o.s0 = false ∧ 24 ≤ o.s0Cap ∧ o.s0Cap ≤ 2048

/-- All 8 objects of `SfDefP0Objs` are distinct and live in `live`. -/
@[expose] def SfDefP0Objs.LiveIn (o : SfDefP0Objs) (live : AllocMap) : Prop :=
  live o.decl = some o.declCap ∧
  (AllocMap.erase live o.decl) o.dv = some o.dvCap ∧
  (AllocMap.erase (AllocMap.erase live o.decl) o.dv) o.s0 = some o.s0Cap ∧
  (AllocMap.erase (AllocMap.erase (AllocMap.erase live o.decl) o.dv) o.s0) o.cval = some o.cvalCap ∧
  (AllocMap.erase (AllocMap.erase (AllocMap.erase (AllocMap.erase live o.decl) o.dv) o.s0) o.cval)
    o.s1 = some o.s1Cap ∧
  (AllocMap.erase (AllocMap.erase (AllocMap.erase (AllocMap.erase (AllocMap.erase live o.decl)
    o.dv) o.s0) o.cval) o.s1) o.lv1 = some o.lv1Cap ∧
  (AllocMap.erase (AllocMap.erase (AllocMap.erase (AllocMap.erase (AllocMap.erase (AllocMap.erase
    live o.decl) o.dv) o.s0) o.cval) o.s1) o.lv1) o.nm = some o.nmCap ∧
  (AllocMap.erase (AllocMap.erase (AllocMap.erase (AllocMap.erase (AllocMap.erase (AllocMap.erase
    (AllocMap.erase live o.decl) o.dv) o.s0) o.cval) o.s1) o.lv1) o.nm) o.strP0 = some o.strCap

/-- Resulting `AllocMap` after draining all 8 objects of `SfDefP0Objs`. -/
@[expose] def SfDefP0Objs.eraseAll (o : SfDefP0Objs) (live : AllocMap) : AllocMap :=
  AllocMap.erase (AllocMap.erase (AllocMap.erase (AllocMap.erase
    (AllocMap.erase (AllocMap.erase (AllocMap.erase (AllocMap.erase
      live o.decl) o.dv) o.s0) o.cval) o.s1) o.lv1) o.nm) o.strP0

/-- Spatial footprint of all 8 objects of `SfDefP0Objs` at `rc = 1`. -/
@[expose] def SfDefP0Objs.mem (o : SfDefP0Objs) : Mem 64 → Prop :=
  -- 1. decl = Decl.defn dv (tag 1, 1 obj, 0 scalar)
  LeanObjHdr.bytesRep.atPtr o.decl (lkMkCtorHdr 1 1 0) ⋆
  cell64 (o.decl + 8#64) o.dv ⋆ region (o.decl + 16#64) (o.declCap - 16) ⋆
  -- 2. dv = DefnVal cval s0 1#64 1#64 [1#8] (tag 0, 4 objs, 1 scalar)
  LeanObjHdr.bytesRep.atPtr o.dv (lkMkCtorHdr 0 4 1) ⋆
  cell64 (o.dv + 8#64) o.cval ⋆ cell64 (o.dv + 16#64) o.s0 ⋆
  cell64 (o.dv + 24#64) 1#64 ⋆ cell64 (o.dv + 32#64) 1#64 ⋆
  cell (t := i8) (o.dv + 40#64) 1#8 ⋆ region (o.dv + 41#64) (o.dvCap - 41) ⋆
  -- 3. cval = ConstantVal nm 1#64 s1 (tag 0, 3 objs, 0 scalar)
  LeanObjHdr.bytesRep.atPtr o.cval (lkMkCtorHdr 0 3 0) ⋆
  cell64 (o.cval + 8#64) o.nm ⋆ cell64 (o.cval + 16#64) 1#64 ⋆ cell64 (o.cval + 24#64) o.s1 ⋆
  region (o.cval + 32#64) (o.cvalCap - 32) ⋆
  -- 4. nm = Name.str .anon strP0 (tag 1, 2 objs, 8 scalar)
  LeanObjHdr.bytesRep.atPtr o.nm (lkMkCtorHdr 1 2 8) ⋆
  cell64 (o.nm + 8#64) 1#64 ⋆ cell64 (o.nm + 16#64) o.strP0 ⋆
  cell64 (o.nm + 24#64) sfNameP0Hash ⋆ region (o.nm + 32#64) (o.nmCap - 32) ⋆
  -- 5. strP0 = "P0" (tag 249)
  LeanObjHdr.bytesRep.atPtr o.strP0 lkStrHdr ⋆
  cell64 (o.strP0 + 8#64) 3#64 ⋆ cell64 (o.strP0 + 16#64) 3#64 ⋆ cell64 (o.strP0 + 24#64) 2#64 ⋆
  bytes (o.strP0 + 32#64) ([0x50, 0x30] ++ [0]) ⋆ region (o.strP0 + 35#64) (o.strCap - 35) ⋆
  -- 6. lv1 = Level.succ 0 (tag 1, 1 obj, 8 scalar)
  LeanObjHdr.bytesRep.atPtr o.lv1 (lkMkCtorHdr 1 1 8) ⋆
  cell64 (o.lv1 + 8#64) 1#64 ⋆ cell64 (o.lv1 + 16#64) sfLv1Data ⋆
  region (o.lv1 + 24#64) (o.lv1Cap - 24) ⋆
  -- 7. s1 = Expr.sort lv1 (tag 3, 1 obj, 8 scalar)
  LeanObjHdr.bytesRep.atPtr o.s1 (lkMkCtorHdr 3 1 8) ⋆
  cell64 (o.s1 + 8#64) o.lv1 ⋆ cell64 (o.s1 + 16#64) sfSort1Data ⋆
  region (o.s1 + 24#64) (o.s1Cap - 24) ⋆
  -- 8. s0 = Expr.sort 0 (tag 3, 1 obj, 8 scalar)
  LeanObjHdr.bytesRep.atPtr o.s0 (lkMkCtorHdr 3 1 8) ⋆
  cell64 (o.s0 + 8#64) 1#64 ⋆ cell64 (o.s0 + 16#64) sfSort0Data ⋆
  region (o.s0 + 24#64) (o.s0Cap - 24)

theorem sf_defP0_liveIn_of_insert {o : SfDefP0Objs} {live : AllocMap} {p : BitVec 64} {c : Nat}
    (hl : o.LiveIn live) (hnone : live p = none) :
    o.LiveIn (AllocMap.insert live p c) := by
  rcases hl with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  have hn : ∀ q cq,
    live q = some cq → q ≠ p := fun q cq hq heq => by subst heq; rw [hnone] at hq; cases hq
  have hd : ∀ (f : AllocMap) q x cq, (AllocMap.erase f x) q = some cq → q ≠ x ∧ f q = some cq := by
    intro f q x cq h; unfold AllocMap.erase at h; split at h
    · cases h
    · exact ⟨by assumption, h⟩
  have h1p : o.decl ≠ p := hn _ _ h1
  have ⟨h2a, h20⟩ := hd _ _ _ _ h2; have h2p := hn _ _ h20
  have ⟨h3a, h31⟩ := hd _ _ _ _ h3; have ⟨h3b, h30⟩ := hd _ _ _ _ h31; have h3p := hn _ _ h30
  have ⟨h4a, h42⟩ := hd _ _ _ _ h4; have ⟨h4b, h41⟩ := hd _ _ _ _ h42; have ⟨h4c,
    h40⟩ := hd _ _ _ _ h41; have h4p := hn _ _ h40
  have ⟨h5a, h53⟩ := hd _ _ _ _ h5; have ⟨h5b, h52⟩ := hd _ _ _ _ h53; have ⟨h5c,
    h51⟩ := hd _ _ _ _ h52; have ⟨h5d, h50⟩ := hd _ _ _ _ h51; have h5p := hn _ _ h50
  have ⟨h6a, h64⟩ := hd _ _ _ _ h6; have ⟨h6b, h63⟩ := hd _ _ _ _ h64; have ⟨h6c,
    h62⟩ := hd _ _ _ _ h63; have ⟨h6d, h61⟩ := hd _ _ _ _ h62; have ⟨h6e,
      h60⟩ := hd _ _ _ _ h61; have h6p := hn _ _ h60
  have ⟨h7a, h75⟩ := hd _ _ _ _ h7; have ⟨h7b, h74⟩ := hd _ _ _ _ h75; have ⟨h7c,
    h73⟩ := hd _ _ _ _ h74; have ⟨h7d, h72⟩ := hd _ _ _ _ h73; have ⟨h7e,
      h71⟩ := hd _ _ _ _ h72; have ⟨h7f, h70⟩ := hd _ _ _ _ h71; have h7p := hn _ _ h70
  have ⟨h8a, h86⟩ := hd _ _ _ _ h8; have ⟨h8b, h85⟩ := hd _ _ _ _ h86; have ⟨h8c,
    h84⟩ := hd _ _ _ _ h85; have ⟨h8d, h83⟩ := hd _ _ _ _ h84; have ⟨h8e,
      h82⟩ := hd _ _ _ _ h83; have ⟨h8f, h81⟩ := hd _ _ _ _ h82; have ⟨h8g,
        h80⟩ := hd _ _ _ _ h81; have h8p := hn _ _ h80
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [AllocMap.erase, AllocMap.insert, h1p, h2a, h2p, h3a, h3b, h3p, h4a, h4b, h4c, h4p,
      h5a, h5b, h5c, h5d, h5p, h6a, h6b, h6c, h6d, h6e, h6p, h7a, h7b, h7c, h7d, h7e, h7f, h7p,
      h8a, h8b, h8c, h8d, h8e, h8f, h8g, h8p, h1, h20, h30, h40, h50, h60, h70, h80]

private theorem sfDrainFreePop {rt cur : BitVec 64} {n cap : Nat} {hdr : LeanObjHdr}
    {regs : List RegionEntry} {live : AllocMap} {rm : LkRtMeta}
    {ds : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hcur : cur ≠ 0#64) (h8 : 8 ≤ cap) (hfit : cap ≤ 2 ^ 64) (hlv : live cur = some cap)
    (hlo : 1 ≤ rm.liveObjs) (hloLt : rm.liveObjs < 1000)
    (hdlPos : 0 < rm.delLen) (hdsLen : ds.length = 16) (hdlLe : rm.delLen ≤ 16)
    (hm : (LeanObjHdr.bytesRep.atPtr cur hdr ⋆ region (cur + 8#64) (cap - 8) ⋆
           MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ array64 rm.delStack ds ⋆ R) m)
    (hNext : ∀ (regs' : List RegionEntry) (m' : Mem 64), SameRegionsGeom regs regs' →
      (MultiHeapInv rt regs' (AllocMap.erase live cur) ⋆
       lkRtMetaMem rt { rm with liveObjs := rm.liveObjs - 1, delLen := rm.delLen - 1 } ⋆
       array64 rm.delStack ds ⋆ R) m' →
      sfDecDrainLoopSpec rt n (ds[rm.delLen - 1]'(by omega)) m' Q) :
    (1#64 : BitVec 64) = 1#64 ∧
    ∃ (w0' : BitVec 64) (cap' : Nat) (regs' : List RegionEntry) (live' : AllocMap)
      (rm' : LkRtMeta) (R' : Mem 64 → Prop),
      cur ≠ 0#64 ∧ 8 ≤ cap' ∧ cap' ≤ 2 ^ 64 ∧ live' cur = some cap' ∧
      1 ≤ rm'.liveObjs ∧ rm'.liveObjs < 2 ^ 64 ∧
      (cell64 cur w0' ⋆ region (cur + 8#64) (cap' - 8) ⋆
       MultiHeapInv rt regs' live' ⋆ lkRtMetaMem rt rm' ⋆ R') m ∧
      ∀ (regs2 : List RegionEntry) (m2 : Mem 64), SameRegionsGeom regs' regs2 →
        if hd0 : rm'.delLen = 0 then
          (MultiHeapInv rt regs2 (AllocMap.erase live' cur) ⋆
           lkRtMetaMem rt { rm' with liveObjs := rm'.liveObjs - 1 } ⋆ R') m2 →
          Q (1#32, ()) m2
        else
          rm'.delLen < 2 ^ 64 ∧
          ((MultiHeapInv rt regs2 (AllocMap.erase live' cur) ⋆
            lkRtMetaMem rt { rm' with liveObjs := rm'.liveObjs - 1, delLen := rm'.delLen - 1 } ⋆
              R') m2 →
           ∃ (ds' : List (BitVec 64)) (Rd : Mem 64 → Prop) (hle : rm'.delLen ≤ ds'.length),
             ds'.length * 8 ≤ 2 ^ 64 ∧
             (array64 rm'.delStack ds' ⋆ Rd) m2 ∧
             sfDecDrainLoopSpec rt n (ds'[rm'.delLen - 1]'(by omega)) m2 Q) := by
  have hmW : (cell64 cur hdr.toWord ⋆ region (cur + 8#64) (cap - 8) ⋆
      MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ (array64 rm.delStack ds ⋆ R)) m := by
    rw [← sf_hdr_atPtr_eq_cell64]; framecalc using hm
  refine ⟨rfl, hdr.toWord, cap, regs, live, rm, array64 rm.delStack ds ⋆ R,
    hcur, h8, hfit, hlv, hlo, by omega, hmW, fun regs2 m2 hg => ?_⟩
  rw [dite_eq_right (by omega : rm.delLen ≠ 0)]
  refine ⟨by omega, fun hm2 =>
    ⟨ds, MultiHeapInv rt regs2 (AllocMap.erase live cur) ⋆
         lkRtMetaMem rt { rm with liveObjs := rm.liveObjs - 1, delLen := rm.delLen - 1 } ⋆ R,
     by omega, by omega, by framecalc using hm2, hNext regs2 m2 hg (by framecalc using hm2)⟩⟩

/-- Free all 8 objects of `SfDefP0Objs` via `sfDecGenSpec` when `del_cap = 16, del_len = 0`
(exact LIFO order: `decl → dv → s0 → cval → s1 → lv1 → nm → strP0`, driving `rm.liveObjs: 8 → 0`!).
-/
theorem sfDecGen_free_defP0_decl {rt : BitVec 64} {o : SfDefP0Objs}
    {regs : List RegionEntry} {live : AllocMap} {rm : LkRtMeta}
    {ds : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hwf : o.Wf) (hlv : o.LiveIn live)
    (hlo : rm.liveObjs = 8) (hdl0 : rm.delLen = 0) (hdc16 : rm.delCap = 16) (hdsLen : ds.length =
      16)
    (hm : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ array64 rm.delStack ds ⋆ o.mem ⋆ R) m)
    (hK : ∀ (regs' : List RegionEntry) (ds' : List (BitVec 64)) (m' : Mem 64),
      SameRegionsGeom regs regs' → ds'.length = 16 →
      (MultiHeapInv rt regs' (o.eraseAll live) ⋆
       lkRtMetaMem rt { rm with delLen := 0, liveObjs := 0 } ⋆
       array64 rm.delStack ds' ⋆ R) m' →
      Q (1#32, ()) m') :
    sfDecGenSpec (rt, o.decl, ()) m Q (fun _ _ _ _ => False) := by
  rcases hwf with ⟨hd0, hnsD, hdc1, hdc2, hdv0, hnsDv, hdvc1, hdvc2, hcv0, hnsCv, hcvc1, hcvc2,
    hnm0, hnsNm, hnmc1, hnmc2, hst0, hnsSt, hstc1, hstc2, hlv0, hnsLv, hlvc1, hlvc2,
    hs10, hnsS1, hs1c1, hs1c2, hs00, hnsS0, hs0c1, hs0c2⟩
  rcases hlv with ⟨hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8⟩
  let Mdecl : Mem 64 → Prop :=
    LeanObjHdr.bytesRep.atPtr o.decl (lkMkCtorHdr 1 1 0) ⋆
    cell64 (o.decl + 8#64) o.dv ⋆ region (o.decl + 16#64) (o.declCap - 16)
  let Mdv : Mem 64 → Prop :=
    LeanObjHdr.bytesRep.atPtr o.dv (lkMkCtorHdr 0 4 1) ⋆
    cell64 (o.dv + 8#64) o.cval ⋆ cell64 (o.dv + 16#64) o.s0 ⋆
    cell64 (o.dv + 24#64) 1#64 ⋆ cell64 (o.dv + 32#64) 1#64 ⋆
    cell (t := i8) (o.dv + 40#64) 1#8 ⋆ region (o.dv + 41#64) (o.dvCap - 41)
  let Mcval : Mem 64 → Prop :=
    LeanObjHdr.bytesRep.atPtr o.cval (lkMkCtorHdr 0 3 0) ⋆
    cell64 (o.cval + 8#64) o.nm ⋆ cell64 (o.cval + 16#64) 1#64 ⋆ cell64 (o.cval + 24#64) o.s1 ⋆
    region (o.cval + 32#64) (o.cvalCap - 32)
  let Mnm : Mem 64 → Prop :=
    LeanObjHdr.bytesRep.atPtr o.nm (lkMkCtorHdr 1 2 8) ⋆
    cell64 (o.nm + 8#64) 1#64 ⋆ cell64 (o.nm + 16#64) o.strP0 ⋆
    cell64 (o.nm + 24#64) sfNameP0Hash ⋆ region (o.nm + 32#64) (o.nmCap - 32)
  let Mstr : Mem 64 → Prop :=
    LeanObjHdr.bytesRep.atPtr o.strP0 lkStrHdr ⋆
    cell64 (o.strP0 + 8#64) 3#64 ⋆ cell64 (o.strP0 + 16#64) 3#64 ⋆ cell64 (o.strP0 + 24#64) 2#64 ⋆
    bytes (o.strP0 + 32#64) ([0x50, 0x30] ++ [0]) ⋆ region (o.strP0 + 35#64) (o.strCap - 35)
  let Mlv1 : Mem 64 → Prop :=
    LeanObjHdr.bytesRep.atPtr o.lv1 (lkMkCtorHdr 1 1 8) ⋆
    cell64 (o.lv1 + 8#64) 1#64 ⋆ cell64 (o.lv1 + 16#64) sfLv1Data ⋆
    region (o.lv1 + 24#64) (o.lv1Cap - 24)
  let Ms1 : Mem 64 → Prop :=
    LeanObjHdr.bytesRep.atPtr o.s1 (lkMkCtorHdr 3 1 8) ⋆
    cell64 (o.s1 + 8#64) o.lv1 ⋆ cell64 (o.s1 + 16#64) sfSort1Data ⋆
    region (o.s1 + 24#64) (o.s1Cap - 24)
  let Ms0 : Mem 64 → Prop :=
    LeanObjHdr.bytesRep.atPtr o.s0 (lkMkCtorHdr 3 1 8) ⋆
    cell64 (o.s0 + 8#64) 1#64 ⋆ cell64 (o.s0 + 16#64) sfSort0Data ⋆
    region (o.s0 + 24#64) (o.s0Cap - 24)
  have hmB : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ array64 rm.delStack ds ⋆
      Mdecl ⋆ Mdv ⋆ Mcval ⋆ Mnm ⋆ Mstr ⋆ Mlv1 ⋆ Ms1 ⋆ Ms0 ⋆ R) m := by
    unfold SfDefP0Objs.mem at hm; dsimp only [Mdecl, Mdv, Mcval, Mnm, Mstr, Mlv1, Ms1, Ms0]
    framecalc using hm
  clear hm
  have hm0d : (LeanObjHdr.bytesRep.atPtr o.decl (lkMkCtorHdr 1 1 0) ⋆
      cell64 (o.decl + 8#64) o.dv ⋆ region (o.decl + 16#64) (o.declCap - 16) ⋆
      LeanObjHdr.bytesRep.atPtr o.dv (lkMkCtorHdr 0 4 1) ⋆
      (cell64 (o.dv + 8#64) o.cval ⋆ cell64 (o.dv + 16#64) o.s0 ⋆
       cell64 (o.dv + 24#64) 1#64 ⋆ cell64 (o.dv + 32#64) 1#64 ⋆
       cell (t := i8) (o.dv + 40#64) 1#8 ⋆ region (o.dv + 41#64) (o.dvCap - 41)) ⋆
      MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ array64 rm.delStack ds ⋆
      (Mcval ⋆ Mnm ⋆ Mstr ⋆ Mlv1 ⋆ Ms1 ⋆ Ms0 ⋆ R)) m := by
    dsimp only [Mdecl, Mdv] at hmB; framecalc using hmB
  refine Or.inr ⟨hd0, hnsD, lkMkCtorHdr 1 1 0, _, 8, rfl, by framecalc using hm0d, ?_⟩
  -- Step 1 (n=8): `cur = decl` -> push `dv`, free `decl`, pop `dv`.
  refine ⟨lkMkCtorHdr 1 1 0, _, by framecalc using hm0d, ?_⟩
  rw [ite_eq_right (by decide)]; refine ⟨by decide, [o.dv], rfl, ?_⟩
  refine sfDropChild_push16 hdv0 hnsDv rfl (by omega) hdc16 hdsLen (m := m)
    (by
      rw [show o.decl + 8#64 + BitVec.ofNat 64 (0 * 8) =
        o.decl + 8#64 by simp]; framecalc using hm0d)
    fun m2 hm2 => ?_
  rw [show o.decl + 8#64 + BitVec.ofNat 64 (0 * 8) = o.decl + 8#64 by simp, hdl0] at hm2
  have hr1 := sf_ctor_u64s_to_region (p := o.decl) (ws := [1#64]) (cap :=
    o.declCap) (by omega) (by omega)
    (m := m2) (by simp only [array64]; framecalc using hm2)
  let ds1 := ds.set 0 o.dv
  have hds1 : ds1.length = 16 := by simp [ds1, hdsLen]
  refine sfDrainFreePop (n := 7) (rm := { rm with delLen := 1 }) (ds := ds1)
    hd0 (by omega) (by omega) hl1 (by dsimp only; omega) (by dsimp only; omega)
    (by dsimp only; omega) hds1 (by dsimp only; omega) (by framecalc using hr1) fun regs1 m3 hg1
      hm3 => ?_
  dsimp only; rw [show ds1[0]'(by omega) = o.dv from List.getElem_set_self (by simp [hdsLen])]
  -- Step 2 (n=7): `cur = dv` -> push `cval`, push `s0`, free `dv`, pop `s0`.
  have hm3u : (LeanObjHdr.bytesRep.atPtr o.dv (lkMkCtorHdr 0 4 1) ⋆
      cell64 (o.dv + 8#64) o.cval ⋆ cell64 (o.dv + 16#64) o.s0 ⋆
      cell64 (o.dv + 24#64) 1#64 ⋆ cell64 (o.dv + 32#64) 1#64 ⋆
      cell (t := i8) (o.dv + 40#64) 1#8 ⋆ region (o.dv + 41#64) (o.dvCap - 41) ⋆
      LeanObjHdr.bytesRep.atPtr o.cval (lkMkCtorHdr 0 3 0) ⋆
      (cell64 (o.cval + 8#64) o.nm ⋆ cell64 (o.cval + 16#64) 1#64 ⋆ cell64 (o.cval + 24#64) o.s1 ⋆
       region (o.cval + 32#64) (o.cvalCap - 32)) ⋆
      LeanObjHdr.bytesRep.atPtr o.s0 (lkMkCtorHdr 3 1 8) ⋆
      (cell64 (o.s0 + 8#64) 1#64 ⋆ cell64 (o.s0 + 16#64) sfSort0Data ⋆
        region (o.s0 + 24#64) (o.s0Cap - 24)) ⋆
      MultiHeapInv rt regs1 (AllocMap.erase live o.decl) ⋆
      lkRtMetaMem rt { rm with delLen := 0, liveObjs := rm.liveObjs - 1 } ⋆
      array64 rm.delStack ds1 ⋆ (Mnm ⋆ Mstr ⋆ Mlv1 ⋆ Ms1 ⋆ R)) m3 := by
    dsimp only [Mcval, Ms0, Mnm, Mstr, Mlv1, Ms1] at hm3 ⊢; framecalc using hm3
  clear hmB hm0d hm2 hr1 hm3
  refine ⟨lkMkCtorHdr 0 4 1, _, by framecalc using hm3u, ?_⟩
  rw [ite_eq_right (by decide)]; refine ⟨by decide, [o.cval, o.s0, 1#64, 1#64], rfl, ?_⟩
  refine sfDropChild_push16 (rm := { rm with delLen := 0, liveObjs := rm.liveObjs - 1 })
    hcv0 hnsCv rfl (by dsimp only; omega) (by dsimp only; exact hdc16) hds1 (m := m3)
    (by rw [show o.dv + 8#64 + BitVec.ofNat 64 (0 * 8) = o.dv + 8#64 by simp]; framecalc using hm3u)
    fun m5 hm5 => ?_
  rw [show o.dv + 8#64 + BitVec.ofNat 64 (0 * 8) = o.dv + 8#64 by simp] at hm5
  let ds2 := ds1.set 0 o.cval
  have hds2 : ds2.length = 16 := by simp [ds2, hds1]
  have ha16dv : o.dv + 8#64 + BitVec.ofNat 64 (1 * 8) = o.dv + 16#64 :=
    by rw [BitVec.add_assoc]; rfl
  refine sfDropChild_push16 (rm := { rm with delLen := 1, liveObjs := rm.liveObjs - 1 })
    hs00 hnsS0 rfl (by dsimp only; omega) (by dsimp only; exact hdc16) hds2 (m := m5)
    (by rw [ha16dv]; framecalc using hm5) fun m7 hm7 => ?_
  rw [ha16dv] at hm7
  let ds3 := ds2.set 1 o.s0
  have hds3 : ds3.length = 16 := by simp [ds3, hds2]
  have ha24dv : o.dv + 8#64 + BitVec.ofNat 64 (2 * 8) = o.dv + 24#64 :=
    by rw [BitVec.add_assoc]; rfl
  have ha32dv : o.dv + 8#64 + BitVec.ofNat 64 (3 * 8) = o.dv + 32#64 :=
    by rw [BitVec.add_assoc]; rfl
  refine sfDropChild_scalar (m := m7) (by rw [ha24dv]; framecalc using hm7) fun m8 hm8 => ?_
  rw [ha24dv] at hm8
  refine sfDropChild_scalar (m := m8) (by rw [ha32dv]; framecalc using hm8) fun m9 hm9 => ?_
  rw [ha32dv] at hm9
  have hr2a : (region (o.dv + 40#64) (o.dvCap - 40) ⋆
      (array64 (o.dv + 8#64) [1#64, 1#64, 1#64, 1#64] ⋆
       LeanObjHdr.bytesRep.atPtr o.dv (lkMkCtorHdr 0 4 1) ⋆
       MultiHeapInv rt regs1 (AllocMap.erase live o.decl) ⋆
       lkRtMetaMem rt { rm with delLen := 2, liveObjs := rm.liveObjs - 1 } ⋆
       array64 rm.delStack ds3 ⋆ (Mcval ⋆ Ms0 ⋆ Mnm ⋆ Mstr ⋆ Mlv1 ⋆ Ms1 ⋆ R))) m9 := by
    have hm9' : (cell (t := i8) (o.dv + 40#64) 1#8 ⋆ region (o.dv + 41#64) (o.dvCap - 41) ⋆
        (array64 (o.dv + 8#64) [1#64, 1#64, 1#64, 1#64] ⋆
         LeanObjHdr.bytesRep.atPtr o.dv (lkMkCtorHdr 0 4 1) ⋆
         MultiHeapInv rt regs1 (AllocMap.erase live o.decl) ⋆
         lkRtMetaMem rt { rm with delLen := 2, liveObjs := rm.liveObjs - 1 } ⋆
         array64 rm.delStack ds3 ⋆ (Mcval ⋆ Ms0 ⋆ Mnm ⋆ Mstr ⋆ Mlv1 ⋆ Ms1 ⋆ R))) m9 := by
      dsimp only [Mcval, Ms0, Mnm, Mstr, Mlv1, Ms1] at hm9 ⊢; simp only [array64,
        BitVec.add_assoc]; framecalc using hm9
    have hb1 : (region (o.dv + 40#64) 1 ⋆ (region (o.dv + 41#64) (o.dvCap - 41) ⋆ _)) m9 :=
      sep_mono (P := cell (t := i8) (o.dv + 40#64) 1#8) (fun _ h => cell_to_region h)
        (by framecalc using hm9')
    have hmg := sf_region_merge (a := o.dv + 40#64) (n₁ := 1) (n₂ := o.dvCap - 41) (by omega)
      (m := m9) (by rw [BitVec.add_assoc]; framecalc using hb1)
    rw [show 1 + (o.dvCap - 41) = o.dvCap - 40 by omega] at hmg
    dsimp only [Mcval, Ms0, Mnm, Mstr, Mlv1, Ms1]; framecalc using hmg
  have hr2 := sf_ctor_u64s_to_region (p := o.dv) (ws := [1#64, 1#64, 1#64, 1#64]) (cap := o.dvCap)
    (by simp; omega) (by omega) (m := m9) (by framecalc using hr2a)
  refine sfDrainFreePop (n := 6)
    (rm := { rm with delLen := 2, liveObjs := rm.liveObjs - 1 }) (ds := ds3)
    hdv0 (by omega) (by omega) hl2 (by dsimp only; omega) (by dsimp only; omega)
    (by dsimp only; omega) hds3 (by dsimp only; omega) (by framecalc using hr2) fun regs2 m10 hg2
      hm10 => ?_
  dsimp only; rw [show ds3[1]'(by omega) = o.s0 from List.getElem_set_self (by simp [hds2])]
  -- Step 3 (n=6): `cur = s0` -> scalar no-op, free `s0`, pop `cval`.
  have hm10u : (LeanObjHdr.bytesRep.atPtr o.s0 (lkMkCtorHdr 3 1 8) ⋆
      cell64 (o.s0 + 8#64) 1#64 ⋆ cell64 (o.s0 + 16#64) sfSort0Data ⋆
        region (o.s0 + 24#64) (o.s0Cap - 24) ⋆
      MultiHeapInv rt regs2 (AllocMap.erase (AllocMap.erase live o.decl) o.dv) ⋆
      lkRtMetaMem rt { rm with delLen := 1, liveObjs := rm.liveObjs - 1 - 1 } ⋆
      array64 rm.delStack ds3 ⋆ (Mcval ⋆ Mnm ⋆ Mstr ⋆ Mlv1 ⋆ Ms1 ⋆ R)) m10 := by
    dsimp only [Mcval, Ms0, Mnm, Mstr, Mlv1, Ms1] at hm10 ⊢; framecalc using hm10
  clear hm3u hm5 hm7 hm8 hm9 hr2a hr2 hm10
  refine ⟨lkMkCtorHdr 3 1 8, _, by framecalc using hm10u, ?_⟩
  rw [ite_eq_right (by decide)]; refine ⟨by decide, [1#64], rfl, ?_⟩
  refine sfDropChild_scalar (m := m10)
    (by
      rw [show o.s0 + 8#64 + BitVec.ofNat 64 (0 * 8) =
        o.s0 + 8#64 by simp]; framecalc using hm10u)
    fun m11 hm11 => ?_
  rw [show o.s0 + 8#64 + BitVec.ofNat 64 (0 * 8) = o.s0 + 8#64 by simp] at hm11
  have hr3 := sf_ctor_u64s_to_region (p := o.s0) (ws := [1#64, sfSort0Data]) (cap := o.s0Cap)
    (by omega) (by omega) (m := m11) (by
      simp only [array64,
        BitVec.add_assoc]; framecalc using hm11)
  refine sfDrainFreePop (n := 5)
    (rm := { rm with delLen := 1, liveObjs := rm.liveObjs - 1 - 1 }) (ds := ds3)
    hs00 (by omega) (by omega) hl3 (by dsimp only; omega) (by dsimp only; omega)
    (by dsimp only; omega) hds3 (by dsimp only; omega) (by framecalc using hr3) fun regs3 m12 hg3
      hm12 => ?_
  dsimp only
  have hds3_0 : ds3[0]'(by omega) = o.cval := by
    dsimp only [ds3, ds2]; rw [List.getElem_set_ne (by decide),
      List.getElem_set_self (by simp [hds1])]
  rw [hds3_0]
  -- Step 4 (n=5): `cur = cval` -> push `nm`, scalar `1`, push `s1`, free `cval`, pop `s1`.
  have hm12u : (LeanObjHdr.bytesRep.atPtr o.cval (lkMkCtorHdr 0 3 0) ⋆
      cell64 (o.cval + 8#64) o.nm ⋆ cell64 (o.cval + 16#64) 1#64 ⋆ cell64 (o.cval + 24#64) o.s1 ⋆
      region (o.cval + 32#64) (o.cvalCap - 32) ⋆
      LeanObjHdr.bytesRep.atPtr o.nm (lkMkCtorHdr 1 2 8) ⋆
      (cell64 (o.nm + 8#64) 1#64 ⋆ cell64 (o.nm + 16#64) o.strP0 ⋆
       cell64 (o.nm + 24#64) sfNameP0Hash ⋆ region (o.nm + 32#64) (o.nmCap - 32)) ⋆
      LeanObjHdr.bytesRep.atPtr o.s1 (lkMkCtorHdr 3 1 8) ⋆
      (cell64 (o.s1 + 8#64) o.lv1 ⋆ cell64 (o.s1 + 16#64) sfSort1Data ⋆
        region (o.s1 + 24#64) (o.s1Cap - 24)) ⋆
      MultiHeapInv rt regs3 (AllocMap.erase (AllocMap.erase (AllocMap.erase live o.decl) o.dv)
        o.s0) ⋆
      lkRtMetaMem rt { rm with delLen := 0, liveObjs := rm.liveObjs - 1 - 1 - 1 } ⋆
      array64 rm.delStack ds3 ⋆ (Mstr ⋆ Mlv1 ⋆ R)) m12 := by
    dsimp only [Mcval, Mnm, Ms1, Mstr, Mlv1] at hm12 ⊢; framecalc using hm12
  clear hm10u hm11 hr3 hm12
  refine ⟨lkMkCtorHdr 0 3 0, _, by framecalc using hm12u, ?_⟩
  rw [ite_eq_right (by decide)]; refine ⟨by decide, [o.nm, 1#64, o.s1], rfl, ?_⟩
  refine sfDropChild_push16 (rm := { rm with delLen := 0, liveObjs := rm.liveObjs - 1 - 1 - 1 })
    hnm0 hnsNm rfl (by dsimp only; omega) (by dsimp only; exact hdc16) hds3 (m := m12)
    (by
      rw [show o.cval + 8#64 + BitVec.ofNat 64 (0 * 8) =
        o.cval + 8#64 by simp]; framecalc using hm12u)
    fun m14 hm14 => ?_
  rw [show o.cval + 8#64 + BitVec.ofNat 64 (0 * 8) = o.cval + 8#64 by simp] at hm14
  let ds4 := ds3.set 0 o.nm
  have hds4 : ds4.length = 16 := by simp [ds4, hds3]
  have ha16cv : o.cval + 8#64 + BitVec.ofNat 64 (1 * 8) = o.cval + 16#64 :=
    by rw [BitVec.add_assoc]; rfl
  have ha24cv : o.cval + 8#64 + BitVec.ofNat 64 (2 * 8) = o.cval + 24#64 :=
    by rw [BitVec.add_assoc]; rfl
  refine sfDropChild_scalar (m := m14) (by rw [ha16cv]; framecalc using hm14) fun m15 hm15 => ?_
  rw [ha16cv] at hm15
  refine sfDropChild_push16 (rm := { rm with delLen := 1, liveObjs := rm.liveObjs - 1 - 1 - 1 })
    hs10 hnsS1 rfl (by dsimp only; omega) (by dsimp only; exact hdc16) hds4 (m := m15)
    (by rw [ha24cv]; framecalc using hm15) fun m17 hm17 => ?_
  rw [ha24cv] at hm17
  let ds5 := ds4.set 1 o.s1
  have hds5 : ds5.length = 16 := by simp [ds5, hds4]
  have hr4 := sf_ctor_u64s_to_region (p := o.cval) (ws := [1#64, 1#64, 1#64]) (cap := o.cvalCap)
    (by omega) (by omega) (m := m17) (by
      simp only [array64,
        BitVec.add_assoc]; framecalc using hm17)
  refine sfDrainFreePop (n := 4)
    (rm := { rm with delLen := 2, liveObjs := rm.liveObjs - 1 - 1 - 1 }) (ds := ds5)
    hcv0 (by omega) (by omega) hl4 (by dsimp only; omega) (by dsimp only; omega)
    (by dsimp only; omega) hds5 (by dsimp only; omega) (by framecalc using hr4) fun regs4 m18 hg4
      hm18 => ?_
  dsimp only; rw [show ds5[1]'(by omega) = o.s1 from List.getElem_set_self (by simp [hds4])]
  -- Step 5 (n=4): `cur = s1` -> push `lv1`, free `s1`, pop `lv1`.
  have hm18u : (LeanObjHdr.bytesRep.atPtr o.s1 (lkMkCtorHdr 3 1 8) ⋆
      cell64 (o.s1 + 8#64) o.lv1 ⋆ cell64 (o.s1 + 16#64) sfSort1Data ⋆
        region (o.s1 + 24#64) (o.s1Cap - 24) ⋆
      LeanObjHdr.bytesRep.atPtr o.lv1 (lkMkCtorHdr 1 1 8) ⋆
      (cell64 (o.lv1 + 8#64) 1#64 ⋆ cell64 (o.lv1 + 16#64) sfLv1Data ⋆
        region (o.lv1 + 24#64) (o.lv1Cap - 24)) ⋆
      MultiHeapInv rt regs4 (AllocMap.erase (AllocMap.erase (AllocMap.erase (AllocMap.erase live
        o.decl) o.dv) o.s0) o.cval) ⋆
      lkRtMetaMem rt { rm with delLen := 1, liveObjs := rm.liveObjs - 1 - 1 - 1 - 1 } ⋆
      array64 rm.delStack ds5 ⋆ (Mnm ⋆ Mstr ⋆ R)) m18 := by
    dsimp only [Mnm, Mlv1, Mstr] at hm18 ⊢; framecalc using hm18
  clear hm12u hm14 hm15 hm17 hr4 hm18
  refine ⟨lkMkCtorHdr 3 1 8, _, by framecalc using hm18u, ?_⟩
  rw [ite_eq_right (by decide)]; refine ⟨by decide, [o.lv1], rfl, ?_⟩
  refine sfDropChild_push16 (rm := { rm with delLen := 1, liveObjs := rm.liveObjs - 1 - 1 - 1 - 1 })
    hlv0 hnsLv rfl (by dsimp only; omega) (by dsimp only; exact hdc16) hds5 (m := m18)
    (by
      rw [show o.s1 + 8#64 + BitVec.ofNat 64 (0 * 8) =
        o.s1 + 8#64 by simp]; framecalc using hm18u)
    fun m20 hm20 => ?_
  rw [show o.s1 + 8#64 + BitVec.ofNat 64 (0 * 8) = o.s1 + 8#64 by simp] at hm20
  let ds6 := ds5.set 1 o.lv1
  have hds6 : ds6.length = 16 := by simp [ds6, hds5]
  have hr5 := sf_ctor_u64s_to_region (p := o.s1) (ws := [1#64, sfSort1Data]) (cap := o.s1Cap)
    (by omega) (by omega) (m := m20) (by
      simp only [array64,
        BitVec.add_assoc]; framecalc using hm20)
  refine sfDrainFreePop (n := 3)
    (rm := { rm with delLen := 2, liveObjs := rm.liveObjs - 1 - 1 - 1 - 1 }) (ds := ds6)
    hs10 (by omega) (by omega) hl5 (by dsimp only; omega) (by dsimp only; omega)
    (by dsimp only; omega) hds6 (by dsimp only; omega) (by framecalc using hr5) fun regs5 m21 hg5
      hm21 => ?_
  dsimp only; rw [show ds6[1]'(by omega) = o.lv1 from List.getElem_set_self (by simp [hds5])]
  -- Step 6 (n=3): `cur = lv1` -> scalar no-op, free `lv1`, pop `nm`.
  clear hm18u hm20 hr5
  refine ⟨lkMkCtorHdr 1 1 8, _, by framecalc using hm21, ?_⟩
  rw [ite_eq_right (by decide)]; refine ⟨by decide, [1#64], rfl, ?_⟩
  refine sfDropChild_scalar (m := m21)
    (by
      rw [show o.lv1 + 8#64 + BitVec.ofNat 64 (0 * 8) =
        o.lv1 + 8#64 by simp]; framecalc using hm21)
    fun m22 hm22 => ?_
  rw [show o.lv1 + 8#64 + BitVec.ofNat 64 (0 * 8) = o.lv1 + 8#64 by simp] at hm22
  have hr6 := sf_ctor_u64s_to_region (p := o.lv1) (ws := [1#64, sfLv1Data]) (cap := o.lv1Cap)
    (by omega) (by omega) (m := m22) (by
      simp only [array64,
        BitVec.add_assoc]; framecalc using hm22)
  refine sfDrainFreePop (n := 2)
    (rm := { rm with delLen := 1, liveObjs := rm.liveObjs - 1 - 1 - 1 - 1 - 1 }) (ds := ds6)
    hlv0 (by omega) (by omega) hl6 (by dsimp only; omega) (by dsimp only; omega)
    (by dsimp only; omega) hds6 (by dsimp only; omega) (by framecalc using hr6) fun regs6 m23 hg6
      hm23 => ?_
  dsimp only
  have hds6_0 : ds6[0]'(by omega) = o.nm := by
    dsimp only [ds6, ds5, ds4]
    rw [List.getElem_set_ne (by decide), List.getElem_set_ne (by decide),
      List.getElem_set_self (by simp [hds3])]
  rw [hds6_0]
  -- Step 7 (n=2): `cur = nm` -> scalar `1`, push `strP0`, free `nm`, pop `strP0`.
  have hm23u : (LeanObjHdr.bytesRep.atPtr o.nm (lkMkCtorHdr 1 2 8) ⋆
      cell64 (o.nm + 8#64) 1#64 ⋆ cell64 (o.nm + 16#64) o.strP0 ⋆
      cell64 (o.nm + 24#64) sfNameP0Hash ⋆ region (o.nm + 32#64) (o.nmCap - 32) ⋆
      LeanObjHdr.bytesRep.atPtr o.strP0 lkStrHdr ⋆
      (cell64 (o.strP0 + 8#64) 3#64 ⋆ cell64 (o.strP0 + 16#64) 3#64 ⋆
        cell64 (o.strP0 + 24#64) 2#64 ⋆
       bytes (o.strP0 + 32#64) ([0x50, 0x30] ++ [0]) ⋆ region (o.strP0 + 35#64) (o.strCap - 35)) ⋆
      MultiHeapInv rt regs6 (AllocMap.erase (AllocMap.erase (AllocMap.erase (AllocMap.erase
        (AllocMap.erase (AllocMap.erase live o.decl) o.dv) o.s0) o.cval) o.s1) o.lv1) ⋆
      lkRtMetaMem rt { rm with delLen := 0, liveObjs := rm.liveObjs - 1 - 1 - 1 - 1 - 1 - 1 } ⋆
      array64 rm.delStack ds6 ⋆ R) m23 := by
    dsimp only [Mnm, Mstr] at hm23 ⊢; framecalc using hm23
  clear hm21 hm22 hr6 hm23
  refine ⟨lkMkCtorHdr 1 2 8, _, by framecalc using hm23u, ?_⟩
  rw [ite_eq_right (by decide)]; refine ⟨by decide, [1#64, o.strP0], rfl, ?_⟩
  refine sfDropChild_scalar (m := m23)
    (by
      rw [show o.nm + 8#64 + BitVec.ofNat 64 (0 * 8) =
        o.nm + 8#64 by simp]; framecalc using hm23u)
    fun m24 hm24 => ?_
  rw [show o.nm + 8#64 + BitVec.ofNat 64 (0 * 8) = o.nm + 8#64 by simp] at hm24
  have ha16nm : o.nm + 8#64 + BitVec.ofNat 64 (1 * 8) = o.nm + 16#64 :=
    by rw [BitVec.add_assoc]; rfl
  refine sfDropChild_push16
    (rm := { rm with delLen := 0, liveObjs := rm.liveObjs - 1 - 1 - 1 - 1 - 1 - 1 })
    hst0 hnsSt (by decide : lkStrHdr.rc =
      1#32) (by dsimp only; omega) (by dsimp only; exact hdc16) hds6 (m := m24)
    (by rw [ha16nm]; framecalc using hm24) fun m26 hm26 => ?_
  rw [ha16nm] at hm26
  let ds7 := ds6.set 0 o.strP0
  have hds7 : ds7.length = 16 := by simp [ds7, hds6]
  have hr7 := sf_ctor_u64s_to_region (p := o.nm) (ws := [1#64, 1#64, sfNameP0Hash]) (cap := o.nmCap)
    (by omega) (by omega) (m := m26) (by
      simp only [array64,
        BitVec.add_assoc]; framecalc using hm26)
  refine sfDrainFreePop (n := 1)
    (rm := { rm with delLen := 1, liveObjs := rm.liveObjs - 1 - 1 - 1 - 1 - 1 - 1 }) (ds := ds7)
    hnm0 (by omega) (by omega) hl7 (by dsimp only; omega) (by dsimp only; omega)
    (by dsimp only; omega) hds7 (by dsimp only; omega) (by framecalc using hr7) fun regs7 m27 hg7
      hm27 => ?_
  dsimp only; rw [show ds7[0]'(by omega) = o.strP0 from List.getElem_set_self (by simp [hds6])]
  -- Step 8 (n=1): `cur = strP0` (`tag=249`) -> free `strP0` (`liveObjs=0`, `delLen=0`) -> DONE!
  clear hm23u hm24 hm26 hr7
  refine ⟨lkStrHdr, _, by framecalc using hm27, ?_⟩
  rw [ite_eq_left (by decide : lkStrHdr.tag = 249#8)]
  have hr8 := sf_str_payload_to_region (p := o.strP0) (bs := [0x50, 0x30]) (cap := o.strCap)
    (by omega) (by omega) (m := m27) (by framecalc using hm27)
  have hr8W : (cell64 o.strP0 lkStrHdr.toWord ⋆ region (o.strP0 + 8#64) (o.strCap - 8) ⋆
      MultiHeapInv rt regs7 (AllocMap.erase (AllocMap.erase (AllocMap.erase (AllocMap.erase
        (AllocMap.erase (AllocMap.erase (AllocMap.erase live o.decl) o.dv) o.s0) o.cval) o.s1)
          o.lv1) o.nm) ⋆
      lkRtMetaMem rt { rm with delLen := 0, liveObjs := rm.liveObjs - 1 - 1 - 1 - 1 - 1 - 1 - 1 } ⋆
      (array64 rm.delStack ds7 ⋆ R)) m27 := by
    rw [← sf_hdr_atPtr_eq_cell64]; framecalc using hr8
  refine ⟨rfl, lkStrHdr.toWord, o.strCap, regs7,
    AllocMap.erase (AllocMap.erase (AllocMap.erase (AllocMap.erase (AllocMap.erase (AllocMap.erase
      (AllocMap.erase live o.decl) o.dv) o.s0) o.cval) o.s1) o.lv1) o.nm,
    { rm with delLen := 0, liveObjs := rm.liveObjs - 1 - 1 - 1 - 1 - 1 - 1 - 1 }, _,
    hst0, by omega, by omega, hl8, by dsimp only; omega, by dsimp only; omega, hr8W,
    fun regs8 m28 hg8 => ?_⟩
  rw [dite_eq_left rfl]; intro hm28
  rw [show rm.liveObjs - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 = 0 by omega] at hm28
  exact hK regs8 ds7 m28 (sf_geom_trans hg1 (sf_geom_trans hg2 (sf_geom_trans hg3
    (sf_geom_trans hg4 (sf_geom_trans hg5 (sf_geom_trans hg6 (sf_geom_trans hg7 hg8)))))))
    hds7 (by unfold SfDefP0Objs.eraseAll; framecalc using hm28)

/-! ## 3. Table-Clearing Combinators (`ExprMap` 2-slot, `ExprPset` 1-slot, `Env` 1-slot) -/

/-- Skip any list of empty `LkExprMapEntryVal` slots in `sfExprMapClearSlotsGenSpec`. -/
theorem sf_exprMap_clear_empty_slots (rt es : BitVec 64) (Fc : Mem 64 → Prop) :
    ∀ done rest m K, (∀ e ∈ rest, e.state ≠ 1#32) → K m →
      sfExprMapClearSlotsGenSpec rt es Fc done rest m K
  | _, [], _, _, _, hK => hK
  | done, e :: rest, m, K, hall, hK => by
    dsimp only [sfExprMapClearSlotsGenSpec]
    rw [ite_eq_right (hall e List.mem_cons_self)]
    exact sf_exprMap_clear_empty_slots rt es Fc (done ++ [e]) rest m K
      (fun x hx => hall x (List.mem_cons_of_mem _ hx)) hK

/-- Clear a 1-occupied-slot `LkExprMapEntryVal` list (`slots.set j ent`) over `sfDecGenSpec`. -/
theorem sf_exprMap_clear_1slot (rt es : BitVec 64) (Fc : Mem 64 → Prop)
    (slots : List LkExprMapEntryVal) (j : Nat) (hj : j < slots.length)
    (ent : LkExprMapEntryVal) (he1 : ent.state = 1#32)
    (hother : ∀ idx (h : idx < slots.length), idx ≠ j → (slots[idx]'h).state ≠ 1#32)
    (m : Mem 64) (K : Mem 64 → Prop)
    (hStep : sfDecGenSpec (rt, ent.key, ()) m (fun _ m1 =>
      ∃ F1, (Fc ⋆ lkExprMapEntriesMem es (slots.set j ent) ⋆ F1) m1 ∧
      sfDecGenSpec (rt, ent.val, ()) m1 (fun _ m2 =>
        ∃ F2, (Fc ⋆ lkExprMapEntriesMem es (slots.set j ent) ⋆ F2) m2 ∧
        ∀ m3, (Fc ⋆ lkExprMapEntriesMem es (slots.set j LkExprMapEntryVal.empty) ⋆ F2) m3 → K m3)
        (fun _ _ _ _ => False)) (fun _ _ _ _ => False)) :
    sfExprMapClearSlotsGenSpec rt es Fc [] (slots.set j ent) m K := by
  have hAux : ∀ (pre suf : List LkExprMapEntryVal) (done : List LkExprMapEntryVal),
      (∀ e ∈ pre, e.state ≠ 1#32) → (∀ e ∈ suf, e.state ≠ 1#32) →
      sfDecGenSpec (rt, ent.key, ()) m (fun _ m1 =>
        ∃ F1, (Fc ⋆ lkExprMapEntriesMem es (done ++ pre ++ ent :: suf) ⋆ F1) m1 ∧
        sfDecGenSpec (rt, ent.val, ()) m1 (fun _ m2 =>
          ∃ F2, (Fc ⋆ lkExprMapEntriesMem es (done ++ pre ++ ent :: suf) ⋆ F2) m2 ∧
          ∀ m3, (Fc ⋆ lkExprMapEntriesMem es (done ++ pre ++ LkExprMapEntryVal.empty :: suf) ⋆
            F2) m3 →
            K m3) (fun _ _ _ _ => False)) (fun _ _ _ _ => False) →
      sfExprMapClearSlotsGenSpec rt es Fc done (pre ++ ent :: suf) m K := by
    intro pre; induction pre with
    | nil =>
      intro suf done _ hsuf hS
      dsimp only [List.nil_append, List.append_nil, sfExprMapClearSlotsGenSpec] at hS ⊢
      rw [ite_eq_left he1]
      refine sfDecGenSpec_mono _ _ _ _ _ _ hS fun _ m1 ⟨F1, hm1, h2⟩ =>
        ⟨F1, by simpa only [List.nil_append, List.append_nil] using hm1,
          sfDecGenSpec_mono _ _ _ _ _ _ h2 fun _ m2 ⟨F2, hm2, hk3⟩ =>
            ⟨F2, by simpa only [List.nil_append, List.append_nil] using hm2, fun m3 hm3 =>
              sf_exprMap_clear_empty_slots rt es Fc (done ++ [LkExprMapEntryVal.empty]) suf m3 K
                hsuf (hk3 m3 (by simpa only [List.nil_append, List.append_nil] using hm3))⟩⟩
    | cons x xs ih =>
      intro suf done hpre hsuf hS
      dsimp only [List.cons_append, sfExprMapClearSlotsGenSpec]
      rw [ite_eq_right (hpre x List.mem_cons_self)]
      exact ih suf (done ++ [x]) (fun y hy => hpre y (List.mem_cons_of_mem _ hy)) hsuf
        (by simpa [List.append_assoc] using hS)
  have hset : slots.set j ent = slots.take j ++ ent :: slots.drop (j + 1) := by
    rw [List.set_eq_take_append_cons_drop, ite_eq_left hj]
  have hsetE : slots.set j LkExprMapEntryVal.empty =
      slots.take j ++ LkExprMapEntryVal.empty :: slots.drop (j + 1) := by
    rw [List.set_eq_take_append_cons_drop, ite_eq_left hj]
  rw [hset] at hStep ⊢; rw [hsetE] at hStep
  refine hAux (slots.take j) (slots.drop (j + 1)) [] ?_ ?_ (by simpa using hStep)
  · intro e he; obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp he
    rw [List.getElem_take]; exact hother idx (by rw [List.length_take] at hidx; omega) (by
      rw
        [List.length_take] at hidx; omega)
  · intro e he; obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp he
    rw [List.getElem_drop]; exact hother (j + 1 + idx) (by rw [List.length_drop] at hidx; omega)
      (by omega)

/-- Clear a 2-occupied-slot `LkExprMapEntryVal` list (ANY two distinct indices `i1 ≠ i2 < 16`!)
over `sfDecGenSpec`! -/
theorem sf_exprMap_clear_2slots (rt es : BitVec 64) (Fc : Mem 64 → Prop)
    (slots : List LkExprMapEntryVal) (i1 i2 : Nat)
    (h1 : i1 < slots.length) (h2 : i2 < slots.length) (hne : i1 ≠ i2)
    (e1 e2 : LkExprMapEntryVal) (he1 : e1.state = 1#32) (he2 : e2.state = 1#32)
    (hother : ∀ idx (h : idx < slots.length), idx ≠ i1 → idx ≠ i2 → (slots[idx]'h).state ≠ 1#32)
    (m : Mem 64) (K : Mem 64 → Prop)
    (hStep12 : ∀ (a b : Nat) (ea eb : LkExprMapEntryVal),
      ((a = i1 ∧ b = i2 ∧ ea = e1 ∧ eb = e2) ∨ (a = i2 ∧ b = i1 ∧ ea = e2 ∧ eb = e1)) →
      let cur0 := (slots.set a ea).set b eb
      let cur1 := (slots.set a LkExprMapEntryVal.empty).set b eb
      let cur2 := (slots.set a LkExprMapEntryVal.empty).set b LkExprMapEntryVal.empty
      sfDecGenSpec (rt, ea.key, ()) m (fun _ m1 =>
        ∃ F1, (Fc ⋆ lkExprMapEntriesMem es cur0 ⋆ F1) m1 ∧
        sfDecGenSpec (rt, ea.val, ()) m1 (fun _ m2 =>
          ∃ F2, (Fc ⋆ lkExprMapEntriesMem es cur0 ⋆ F2) m2 ∧
          ∀ m3, (Fc ⋆ lkExprMapEntriesMem es cur1 ⋆ F2) m3 →
            sfDecGenSpec (rt, eb.key, ()) m3 (fun _ m4 =>
              ∃ F3, (Fc ⋆ lkExprMapEntriesMem es cur1 ⋆ F3) m4 ∧
              sfDecGenSpec (rt, eb.val, ()) m4 (fun _ m5 =>
                ∃ F4, (Fc ⋆ lkExprMapEntriesMem es cur1 ⋆ F4) m5 ∧
                ∀ m6, (Fc ⋆ lkExprMapEntriesMem es cur2 ⋆ F4) m6 → K m6)
                (fun _ _ _ _ => False)) (fun _ _ _ _ => False))
          (fun _ _ _ _ => False)) (fun _ _ _ _ => False)) :
    sfExprMapClearSlotsGenSpec rt es Fc [] ((slots.set i1 e1).set i2 e2) m K := by
  have hOrdered : ∀ (a b : Nat) (ha : a < slots.length) (hb : b < slots.length) (hab : a < b)
      (ea eb : LkExprMapEntryVal) (hea : ea.state = 1#32) (heb : eb.state = 1#32)
      (ho : ∀ idx (h : idx < slots.length), idx ≠ a → idx ≠ b → (slots[idx]'h).state ≠ 1#32),
      let cur0 := (slots.set a ea).set b eb
      let cur1 := (slots.set a LkExprMapEntryVal.empty).set b eb
      let cur2 := (slots.set a LkExprMapEntryVal.empty).set b LkExprMapEntryVal.empty
      sfDecGenSpec (rt, ea.key, ()) m (fun _ m1 =>
        ∃ F1, (Fc ⋆ lkExprMapEntriesMem es cur0 ⋆ F1) m1 ∧
        sfDecGenSpec (rt, ea.val, ()) m1 (fun _ m2 =>
          ∃ F2, (Fc ⋆ lkExprMapEntriesMem es cur0 ⋆ F2) m2 ∧
          ∀ m3, (Fc ⋆ lkExprMapEntriesMem es cur1 ⋆ F2) m3 →
            sfDecGenSpec (rt, eb.key, ()) m3 (fun _ m4 =>
              ∃ F3, (Fc ⋆ lkExprMapEntriesMem es cur1 ⋆ F3) m4 ∧
              sfDecGenSpec (rt, eb.val, ()) m4 (fun _ m5 =>
                ∃ F4, (Fc ⋆ lkExprMapEntriesMem es cur1 ⋆ F4) m5 ∧
                ∀ m6, (Fc ⋆ lkExprMapEntriesMem es cur2 ⋆ F4) m6 → K m6)
                (fun _ _ _ _ => False)) (fun _ _ _ _ => False))
          (fun _ _ _ _ => False)) (fun _ _ _ _ => False) →
      sfExprMapClearSlotsGenSpec rt es Fc [] cur0 m K := by
    intro a b ha hb hab ea eb hea heb ho cur0 cur1 cur2 hS
    have hpreEq : ∀ (x y : LkExprMapEntryVal),
        (slots.set a x).set b y =
          slots.take a ++ x :: ((slots.drop (a + 1)).take (b - a - 1) ++
            y :: slots.drop (b + 1)) := by
      intro x y
      apply List.ext_getElem
      · simp only [List.length_set, List.length_append, List.length_cons, List.length_take,
          List.length_drop]; omega
      · intro k hk1 hk2
        simp only [List.length_set] at hk1
        by_cases hka : k < a
        · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
            List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take]
        · by_cases hkea : k = a
          · subst hkea
            rw [List.getElem_set_ne (by omega), List.getElem_set_self (by simp; omega),
              List.getElem_append_right (by rw [List.length_take]; omega)]
            simp [List.length_take_of_le (Nat.le_of_lt ha)]
          · have hlenT : (slots.take a).length = a := List.length_take_of_le (Nat.le_of_lt ha)
            rw [List.getElem_append_right (by omega)]
            have hsub : k - (slots.take a).length = (k - a - 1) + 1 := by omega
            simp only [hsub, List.getElem_cons_succ]
            by_cases hkb : k < b
            · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
                List.getElem_append_left (by rw [List.length_take, List.length_drop]; omega),
                List.getElem_take, List.getElem_drop]; congr 1; omega
            · by_cases hkeb : k = b
              · subst hkeb
                rw [List.getElem_set_self (by simp; omega),
                  List.getElem_append_right (by rw [List.length_take, List.length_drop]; omega)]
                have h0 : k - a - 1 - ((slots.drop (a + 1)).take (k - a - 1)).length = 0 := by
                  rw [List.length_take, List.length_drop]; omega
                simp only [h0, List.getElem_cons_zero]
              · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
                  List.getElem_append_right (by rw [List.length_take, List.length_drop]; omega)]
                have hlenM : ((slots.drop (a + 1)).take (b - a - 1)).length = b - a - 1 := by
                  rw [List.length_take, List.length_drop]; omega
                have hsub2 : k - a - 1 - ((slots.drop (a + 1)).take (b - a - 1)).length =
                  (k - b - 1) + 1 := by omega
                simp only [hsub2, List.getElem_cons_succ, List.getElem_drop]; congr 1; omega
    let p1 := slots.take a
    let p2 := (slots.drop (a + 1)).take (b - a - 1)
    let p3 := slots.drop (b + 1)
    have hskip : ∀ (xs rest done : List LkExprMapEntryVal) (mx : Mem 64),
        (∀ e ∈ xs, e.state ≠ 1#32) →
        sfExprMapClearSlotsGenSpec rt es Fc (done ++ xs) rest mx K →
        sfExprMapClearSlotsGenSpec rt es Fc done (xs ++ rest) mx K := by
      intro xs; induction xs with
      | nil => intro rest done mx _ h; simpa using h
      | cons z zs ih =>
        intro rest done mx hz h
        dsimp only [List.cons_append, sfExprMapClearSlotsGenSpec]
        rw [ite_eq_right (hz z List.mem_cons_self)]
        exact ih rest (done ++ [z]) mx (fun w hw => hz w (List.mem_cons_of_mem _ hw))
          (by simpa [List.append_assoc] using h)
    have hp1 : ∀ e ∈ p1, e.state ≠ 1#32 := by
      intro e he; obtain ⟨idx, hi, rfl⟩ := List.mem_iff_getElem.mp he
      rw [List.getElem_take]; exact ho idx (by simp [p1] at hi; omega) (by simp [p1] at hi; omega)
        (by simp [p1] at hi; omega)
    have hp2 : ∀ e ∈ p2, e.state ≠ 1#32 := by
      intro e he; obtain ⟨idx, hi, rfl⟩ := List.mem_iff_getElem.mp he
      rw [List.getElem_take, List.getElem_drop]
      exact ho (a + 1 + idx) (by simp [p2] at hi; omega) (by omega) (by simp [p2] at hi; omega)
    have hp3 : ∀ e ∈ p3, e.state ≠ 1#32 := by
      intro e he; obtain ⟨idx, hi, rfl⟩ := List.mem_iff_getElem.mp he
      rw [List.getElem_drop]; exact ho (b + 1 + idx) (by simp [p3] at hi; omega) (by omega) (by
        omega)
    dsimp only [cur0, cur1, cur2] at hS ⊢
    rw [hpreEq ea eb] at hS ⊢; rw [hpreEq LkExprMapEntryVal.empty eb] at hS
    rw [hpreEq LkExprMapEntryVal.empty LkExprMapEntryVal.empty] at hS
    refine hskip p1 (ea :: (p2 ++ eb :: p3)) [] m hp1 ?_
    dsimp only [List.nil_append, sfExprMapClearSlotsGenSpec]; rw [ite_eq_left hea]
    refine sfDecGenSpec_mono _ _ _ _ _ _ hS fun _ m1 ⟨F1, hm1, h2'⟩ =>
      ⟨F1, hm1, sfDecGenSpec_mono _ _ _ _ _ _ h2' fun _ m2 ⟨F2, hm2, hk3⟩ =>
        ⟨F2, hm2, fun m3 hm3 => ?_⟩⟩
    refine hskip p2 (eb :: p3) (p1 ++ [LkExprMapEntryVal.empty]) m3 hp2 ?_
    dsimp only [sfExprMapClearSlotsGenSpec]; rw [ite_eq_left heb]
    have hS2 := hk3 m3 hm3
    refine sfDecGenSpec_mono _ _ _ _ _ _ hS2 fun _ m4 ⟨F3, hm4, h4'⟩ =>
      ⟨F3, by simpa [List.append_assoc] using hm4,
        sfDecGenSpec_mono _ _ _ _ _ _ h4' fun _ m5 ⟨F4, hm5, hk6⟩ =>
          ⟨F4, by simpa [List.append_assoc] using hm5, fun m6 hm6 =>
            sf_exprMap_clear_empty_slots rt es Fc _ p3 m6 K hp3
              (hk6 m6 (by simpa [List.append_assoc] using hm6))⟩⟩
  by_cases hlt : i1 < i2
  · exact hOrdered i1 i2 h1 h2 hlt e1 e2 he1 he2 hother (hStep12 i1 i2 e1 e2 (Or.inl ⟨rfl, rfl,
      rfl, rfl⟩))
  · have hgt : i2 < i1 := by omega
    have hcomm : (slots.set i1 e1).set i2 e2 = (slots.set i2 e2).set i1 e1 :=
      List.set_comm e1 e2 (by omega)
    rw [hcomm]
    exact hOrdered i2 i1 h2 h1 hgt e2 e1 he2 he1 (fun idx hi hna hnb => hother idx hi hnb hna)
      (hStep12 i2 i1 e2 e1 (Or.inr ⟨rfl, rfl, rfl, rfl⟩))

/-- Skip any list of empty `LkExprPairEntryVal` slots in `sfExprPsetClearSlotsGenSpec`. -/
theorem sf_exprPset_clear_empty_slots (rt es : BitVec 64) (Fc : Mem 64 → Prop) :
    ∀ done rest m K, (∀ e ∈ rest, e.state ≠ 1#64) → K m →
      sfExprPsetClearSlotsGenSpec rt es Fc done rest m K
  | _, [], _, _, _, hK => hK
  | done, e :: rest, m, K, hall, hK => by
    dsimp only [sfExprPsetClearSlotsGenSpec]
    rw [ite_eq_right (hall e List.mem_cons_self)]
    exact sf_exprPset_clear_empty_slots rt es Fc (done ++ [e]) rest m K
      (fun x hx => hall x (List.mem_cons_of_mem _ hx)) hK

/-- Clear a 1-occupied-slot `LkExprPairEntryVal` list (`slots.set j ent`) over `sfDecGenSpec`. -/
theorem sf_exprPset_clear_1slot (rt es : BitVec 64) (Fc : Mem 64 → Prop)
    (slots : List LkExprPairEntryVal) (j : Nat) (hj : j < slots.length)
    (ent : LkExprPairEntryVal) (he1 : ent.state = 1#64)
    (hother : ∀ idx (h : idx < slots.length), idx ≠ j → (slots[idx]'h).state ≠ 1#64)
    (m : Mem 64) (K : Mem 64 → Prop)
    (hStep : sfDecGenSpec (rt, ent.a, ()) m (fun _ m1 =>
      ∃ F1, (Fc ⋆ lkExprPsetEntriesMem es (slots.set j ent) ⋆ F1) m1 ∧
      sfDecGenSpec (rt, ent.b, ()) m1 (fun _ m2 =>
        ∃ F2, (Fc ⋆ lkExprPsetEntriesMem es (slots.set j ent) ⋆ F2) m2 ∧
        ∀ m3, (Fc ⋆ lkExprPsetEntriesMem es (slots.set j LkExprPairEntryVal.empty) ⋆ F2) m3 → K m3)
        (fun _ _ _ _ => False)) (fun _ _ _ _ => False)) :
    sfExprPsetClearSlotsGenSpec rt es Fc [] (slots.set j ent) m K := by
  have hAux : ∀ (pre suf : List LkExprPairEntryVal) (done : List LkExprPairEntryVal),
      (∀ e ∈ pre, e.state ≠ 1#64) → (∀ e ∈ suf, e.state ≠ 1#64) →
      sfDecGenSpec (rt, ent.a, ()) m (fun _ m1 =>
        ∃ F1, (Fc ⋆ lkExprPsetEntriesMem es (done ++ pre ++ ent :: suf) ⋆ F1) m1 ∧
        sfDecGenSpec (rt, ent.b, ()) m1 (fun _ m2 =>
          ∃ F2, (Fc ⋆ lkExprPsetEntriesMem es (done ++ pre ++ ent :: suf) ⋆ F2) m2 ∧
          ∀ m3, (Fc ⋆ lkExprPsetEntriesMem es (done ++ pre ++ LkExprPairEntryVal.empty :: suf) ⋆
            F2) m3 →
            K m3) (fun _ _ _ _ => False)) (fun _ _ _ _ => False) →
      sfExprPsetClearSlotsGenSpec rt es Fc done (pre ++ ent :: suf) m K := by
    intro pre; induction pre with
    | nil =>
      intro suf done _ hsuf hS
      dsimp only [List.nil_append, List.append_nil, sfExprPsetClearSlotsGenSpec] at hS ⊢
      rw [ite_eq_left he1]
      refine sfDecGenSpec_mono _ _ _ _ _ _ hS fun _ m1 ⟨F1, hm1, h2⟩ =>
        ⟨F1, by simpa only [List.nil_append, List.append_nil] using hm1,
          sfDecGenSpec_mono _ _ _ _ _ _ h2 fun _ m2 ⟨F2, hm2, hk3⟩ =>
            ⟨F2, by simpa only [List.nil_append, List.append_nil] using hm2, fun m3 hm3 =>
              sf_exprPset_clear_empty_slots rt es Fc (done ++ [LkExprPairEntryVal.empty]) suf m3 K
                hsuf (hk3 m3 (by simpa only [List.nil_append, List.append_nil] using hm3))⟩⟩
    | cons x xs ih =>
      intro suf done hpre hsuf hS
      dsimp only [List.cons_append, sfExprPsetClearSlotsGenSpec]
      rw [ite_eq_right (hpre x List.mem_cons_self)]
      exact ih suf (done ++ [x]) (fun y hy => hpre y (List.mem_cons_of_mem _ hy)) hsuf
        (by simpa [List.append_assoc] using hS)
  have hset : slots.set j ent = slots.take j ++ ent :: slots.drop (j + 1) := by
    rw [List.set_eq_take_append_cons_drop, ite_eq_left hj]
  have hsetE : slots.set j LkExprPairEntryVal.empty =
      slots.take j ++ LkExprPairEntryVal.empty :: slots.drop (j + 1) := by
    rw [List.set_eq_take_append_cons_drop, ite_eq_left hj]
  rw [hset] at hStep ⊢; rw [hsetE] at hStep
  refine hAux (slots.take j) (slots.drop (j + 1)) [] ?_ ?_ (by simpa using hStep)
  · intro e he; obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp he
    rw [List.getElem_take]; exact hother idx (by rw [List.length_take] at hidx; omega) (by
      rw
        [List.length_take] at hidx; omega)
  · intro e he; obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp he
    rw [List.getElem_drop]; exact hother (j + 1 + idx) (by rw [List.length_drop] at hidx; omega)
      (by omega)

/-- Destroy a 1-occupied-slot `LkEnvSlot` list (`(List.replicate 16 LkEnvSlot.empty).set j slot`)
where `slot.name` and `slot.cinfo` are non-freeing (`lkDecCoreSpec`). -/
theorem sf_env_destroy_1slot (rt : BitVec 64) (Keep : Mem 64 → Prop)
    (j : Nat) (hj : j < 16) (slot : LkEnvSlot) (hs1 : (slot.state &&& 3#64) = 1#64)
    (m : Mem 64) (K : Mem 64 → Prop) (hKeep0 : Keep m)
    (hStep : lkDecCoreSpec (rt, slot.name, ()) m (fun _ m1 =>
      Keep m1 ∧
      lkDecCoreSpec (rt, slot.cinfo, ()) m1 (fun _ m2 => Keep m2 ∧ K m2) (fun _ _ _ _ => False))
      (fun _ _ _ _ => False)) :
    lkEnvDestroySlotsSpec rt Keep ((List.replicate 16 LkEnvSlot.empty).set j slot) m K := by
  have hEmpty : ∀ (ss : List LkEnvSlot) (mx : Mem 64), (∀ s ∈ ss, (s.state &&& 3#64) ≠ 1#64) →
      Keep mx → K mx → lkEnvDestroySlotsSpec rt Keep ss mx K := by
    intro ss; induction ss with
    | nil => intro mx _ hkp hk; exact ⟨hkp, hk⟩
    | cons x xs ih =>
      intro mx hall hkp hk
      refine ⟨hkp, ?_⟩; rw [ite_eq_right (hall x List.mem_cons_self)]
      exact ih mx (fun y hy => hall y (List.mem_cons_of_mem _ hy)) hkp hk
  have hAux : ∀ (pre suf : List LkEnvSlot),
      (∀ s ∈ pre, (s.state &&& 3#64) ≠ 1#64) → (∀ s ∈ suf, (s.state &&& 3#64) ≠ 1#64) →
      lkEnvDestroySlotsSpec rt Keep (pre ++ slot :: suf) m K := by
    intro pre; induction pre with
    | nil =>
      intro suf _ hsuf
      dsimp only [List.nil_append, lkEnvDestroySlotsSpec]
      refine ⟨hKeep0, ?_⟩; rw [ite_eq_left hs1]
      exact LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevel.lkDecCoreSpec_mono hStep
        fun _ m1 ⟨hkp1, h2⟩ => ⟨hkp1,
          LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevel.lkDecCoreSpec_mono h2
            fun _ m2 ⟨hkp2, hk2⟩ => hEmpty suf m2 hsuf hkp2 hk2⟩
    | cons x xs ih =>
      intro suf hpre hsuf
      dsimp only [List.cons_append, lkEnvDestroySlotsSpec]
      refine ⟨hKeep0, ?_⟩; rw [ite_eq_right (hpre x List.mem_cons_self)]
      exact ih suf (fun y hy => hpre y (List.mem_cons_of_mem _ hy)) hsuf
  rw [List.set_eq_take_append_cons_drop, ite_eq_left (by simp [hj])]
  refine hAux _ _ (fun s hs => ?_) (fun s hs => ?_)
  · have := List.mem_of_mem_take hs; rw [List.mem_replicate] at this; rw [this.2]; decide
  · have := List.mem_of_mem_drop hs; rw [List.mem_replicate] at this; rw [this.2]; decide

end

private theorem lkSfFullWpDefP0Helpers_std3_bundle : True := by
  let _ := @sf_cur_u8_of_bytes
  let _ := @sf_cur_u32_of_bytes
  let _ := @sfDecGen_free_nameStr_grow0
  let _ := @sfDecGen_free_sortSucc_fast16
  let _ := @sfDecGen_free_defP0_decl
  let _ := @sf_exprMap_clear_2slots
  let _ := @sf_exprPset_clear_1slot
  let _ := @sf_env_destroy_1slot
  trivial

#assert_std3 lkSfFullWpDefP0Helpers_std3_bundle

end LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDefP0Helpers
