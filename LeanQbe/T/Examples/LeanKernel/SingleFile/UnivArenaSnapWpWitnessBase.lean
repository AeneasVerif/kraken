/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpAll
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpTable
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpBadHdr
import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Check
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# `0`-Hypothesis Witness Heap & Invariant Base (`SingleFile/UnivArenaSnapWpWitnessBase`)

Strictly architecture-free (`0` X64 / Amd64 / Arm64 / AArch64 imports `#eval` guard, `<= std3`,
`100%` direct `#assert_std3`, `0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`)
concrete 1-page slab `MultiHeapInv`, 29 live `LkHeapObj`s (`axDecl`, non-`Sort 0/1` `defnDecl`
with `forallE`/`lam`/`bvar`/`const`, `thmDecl` with `app`/`const`, and `inductDecl`), initial
`Mem 64` construction (`wit_m0_exists`), and per-step `SfDeclStepWfAt` / `lkIncSpec` /
`sfExprCheckStructuralGenSpec` helpers for `SingleFile/UnivArenaSnapWpWitness.lean`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpWitnessBase

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj
open Core.Name Core.Level Core.Expr Core.Spec Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsUpstreamBase Env.ProofsEnv Env.ProofsEnvMut Env.QuotProofs
open Env.AddDeclProofs
open SingleFile.Wp SingleFile.FullWpBadHdr SingleFile.FullWpL1Check
open SingleFile.UnivHeapDen SingleFile.UnivAddDeclOwned
open SingleFile.UnivAddDeclCoreWpBase SingleFile.UnivAddDeclCoreWpTable
open SingleFile.UnivArenaDriverWpBase SingleFile.UnivArenaSnapWpStruct
open SingleFile.UnivArenaSnapWpExprBase
open SingleFile.UnivArenaSnapWpCleanCore SingleFile.UnivArenaSnapWpInd
open SingleFile.UnivArenaSnapWpAll SingleFile.UnivTcCicRuntimeWpBase SingleFile.UnivTcCicEnvWpBase
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivArenaSnapWpWitnessBase leaked arch imports: {arch.toList}"

/-! ## 1. Concrete Declarations, `witRo`, `witPsi`, & Slab Addresses -/

public section

@[expose] def witNmA : LkName := .str .anonymous [65]
@[expose] def witNmD : LkName := .str .anonymous [68]
@[expose] def witNmT : LkName := .str .anonymous [84]
@[expose] def witNmX : LkName := .str .anonymous [120]
@[expose] def witNmI : LkName := .str .anonymous [73]

@[expose] def witExProp : LkExpr := .sort .zero
@[expose] def witExBvar0 : LkExpr := .bvar 0
@[expose] def witExConstA : LkExpr := .const witNmA []
@[expose] def witExConstD : LkExpr := .const witNmD []
@[expose] def witExForall : LkExpr := .forallE witNmX witExConstA witExConstA .default
@[expose] def witExLam : LkExpr := .lam witNmX witExConstA witExBvar0 .default
@[expose] def witExApp : LkExpr := .app witExConstD witExConstA

@[expose] def witAxVal : LkAxiomVal := ⟨⟨witNmA, [], witExProp⟩, false⟩
@[expose] def witDefVal : LkDefinitionVal :=
  ⟨⟨witNmD, [], witExForall⟩, witExLam, .opaqueHint, .safeDef, []⟩
@[expose] def witThmVal : LkTheoremVal := ⟨⟨witNmT, [], witExConstA⟩, witExApp, []⟩
@[expose] def witIndTy : LkInductiveType :=
  ⟨witNmI, witExProp, [], false, false, false, false, false⟩

@[expose] def witDeclAx : LkDecl := .axDecl witAxVal
@[expose] def witDeclDef : LkDecl := .defnDecl witDefVal
@[expose] def witDeclThm : LkDecl := .thmDecl witThmVal
@[expose] def witDeclInd : LkDecl := .inductDecl [] 0 [witIndTy] false

/-- Non-empty 3-declaration stream containing an `axDecl`, a non-`Sort 0/1` `defnDecl`
(`forallE`/`lam`/`bvar`/`const`), and a `thmDecl` (`app`/`const`). -/
@[expose] def witStream3 : List LkDecl := [witDeclAx, witDeclDef, witDeclThm]

@[expose] def witChkFn : BitVec 64 := 0x0000000100000000#64
@[expose] def witEsFn  : BitVec 64 := 0x0000000200000000#64
@[expose] def witIpFn  : BitVec 64 := 0x0000000300000000#64
@[expose] def witDeFn  : BitVec 64 := 0x0000000400000000#64
@[expose] def witAiFn  : BitVec 64 := 0x0000000500000000#64
@[expose] def witMvCb  : BitVec 64 := 0x0000000600000000#64
@[expose] def witExCb  : BitVec 64 := 0x0000000700000000#64

/-- Concrete `RoState` resolving all 5 add-decl TC callbacks plus Mode-V / CoreVM callbacks. -/
@[expose] def witRo : RoState :=
  { addr := fun _ => none
    mem := ∅
    codeAddr := fun s =>
      if s = "lk_sf_ad_check" then some witChkFn
      else if s = "lk_sf_ad_ensure_sort" then some witEsFn
      else if s = "lk_sf_ad_is_prop" then some witIpFn
      else if s = "lk_sf_ad_is_def_eq" then some witDeFn
      else if s = "lk_sf_ad_add_inductive" then some witAiFn
      else if s = "lk_sf_mode_v_cb" then some witMvCb
      else if s = "lk_sf_corevm_exec_cb" then some witExCb
      else none }

/-- Concrete `CodeSpecEnv` accepting the 5 concrete callback addresses of `witRo`. -/
@[expose] def witPsi : CodeSpecEnv :=
  fun fn _as bs _xs m Q _ =>
    if fn = witChkFn ∨ fn = witEsFn then
      ∃ (hb : bs = [i64]), Q (hb ▸ (1#64, ())) m
    else if fn = witIpFn ∨ fn = witDeFn then
      ∃ (hb : bs = [i32]), Q (hb ▸ (1#32, ())) m
    else if fn = witAiFn then
      ∃ (hb : bs = [i32]), Q (hb ▸ (0#32, ())) m
    else False

@[expose] def witBase : BitVec 64 := 0x0001000000000000#64
@[expose] def witPoolCap : Nat := heapBytes + pageStride
@[expose] def witDataBase : BitVec 64 := witBase + BitVec.ofNat 64 (heapBytes + metaBytes)
@[expose] def witDataEnd : BitVec 64 := witBase + BitVec.ofNat 64 (heapBytes + pageStride)
@[expose] def witRt : BitVec 64 := 0x0001000000010000#64
@[expose] def witSt : BitVec 64 := 0x0001000000020000#64
@[expose] def witDeclsPtr : BitVec 64 := 0x0001000000030000#64
@[expose] def witSlot (k : Nat) : BitVec 64 := witDataBase + BitVec.ofNat 64 (k * 64)

theorem witSlot_toNat (k : Nat) (hk : k < 64) :
    (witSlot k).toNat = 0x0001000000000000 + 320 + k * 64 := by
  have hdb : witDataBase.toNat = 0x0001000000000000 + 320 := by
    dsimp only [witDataBase, witBase, heapBytes, metaBytes]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; rfl
  dsimp only [witSlot]
  rw [BitVec.toNat_add, hdb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

@[expose] def witPm0 : C0PageMeta :=
  { bm := ⟨[0#64, 0#64, 0#64, 0#64], rfl⟩
    next_page := nilPage
    prev_page := nilPage
    run_pages := 0#32
    free_cnt := 0#16
    state := pageSlab
    sc_or_ord := 3#8 }

@[expose] def witHdr : C0HeapHdr :=
  { pool_base := witBase
    pool_cap := BitVec.ofNat 64 witPoolCap
    meta_ptr := witBase + BitVec.ofNat 64 heapBytes
    data_base := witDataBase
    data_end := witDataEnd
    buddy_nonempty := 0#64
    slab_nonempty := 0#64
    live_allocs := 64#64
    live_bytes := 4096#64
    num_pages := 1#32
    free_pages := 0#32 }

@[expose] def witHeapState : HeapState :=
  { poolBase := witBase
    poolCap := witPoolCap
    hdr := witHdr
    buddyHeads := List.replicate numOrders nilPage
    slabHeads := List.replicate numClasses nilPage
    flags := 0#32
    pages := [witPm0]
    buddyLists := fun _ => []
    slabLists := fun _ => [] }

@[expose] def witLive : AllocMap := witHeapState.liveAt

@[expose] def witReg0 : RegionEntry :=
  { h := witBase, base := witBase, cap := witPoolCap, live := witLive }

@[expose] def witMhState : MultiHeapState :=
  { active := 0
    heaps := witBase :: List.replicate (mheapMaxRegions - 1) 0#64
    bases := witBase :: List.replicate (mheapMaxRegions - 1) 0#64
    ends := (witBase + BitVec.ofNat 64 witPoolCap) :: List.replicate (mheapMaxRegions - 1) 0#64
    regs := [witReg0] }

@[expose] def witRm0 : LkRtMeta :=
  { delStack := 0#64, delLen := 0, delCap := 0, liveObjs := 0, liveMpzLimbs := 0, oomDrops := 0 }

@[expose] def witMkCtor (tag other csSz : Nat) (objs : List (BitVec 64)) (sc : List UInt8) :
    LkHeapObj :=
  { hdr := { rc := 1#32, csSz := BitVec.ofNat 16 csSz, other := BitVec.ofNat 8 other,
             tag := BitVec.ofNat 8 tag }
    cap := 64
    pay := .ctor objs sc }

@[expose] def witMkStr (ch : UInt8) : LkHeapObj :=
  { hdr := { rc := 1#32, csSz := 0#16, other := 0#8, tag := 249#8 }
    cap := 64
    pay := .string 2 2 1 [ch, 0] }

@[expose] def witObjOfIdx : Nat → Option LkHeapObj
  | 1  => some (witMkCtor 0 1 16 [witSlot 5] [])
  | 2  => some (witMkCtor 1 1 16 [witSlot 6] [])
  | 3  => some (witMkCtor 2 1 16 [witSlot 7] [])
  | 4  => some (witMkCtor 6 3 40 [1#64, 1#64, witSlot 28] [0])
  | 5  => some (witMkCtor 0 1 24 [witSlot 8] [0])
  | 6  => some (witMkCtor 0 4 48 [witSlot 9, witSlot 25, 1#64, 1#64] [1])
  | 7  => some (witMkCtor 0 3 32 [witSlot 10, witSlot 26, 1#64] [])
  | 8  => some (witMkCtor 0 3 32 [witSlot 11, 1#64, witSlot 21] [])
  | 9  => some (witMkCtor 0 3 32 [witSlot 12, 1#64, witSlot 24] [])
  | 10 => some (witMkCtor 0 3 32 [witSlot 13, 1#64, witSlot 22] [])
  | 11 => some (witMkCtor 1 2 32 [1#64, witSlot 16] (scalarToBytes i64 witNmA.hash))
  | 12 => some (witMkCtor 1 2 32 [1#64, witSlot 17] (scalarToBytes i64 witNmD.hash))
  | 13 => some (witMkCtor 1 2 32 [1#64, witSlot 18] (scalarToBytes i64 witNmT.hash))
  | 14 => some (witMkCtor 1 2 32 [1#64, witSlot 19] (scalarToBytes i64 witNmX.hash))
  | 15 => some (witMkCtor 1 2 32 [1#64, witSlot 20] (scalarToBytes i64 witNmI.hash))
  | 16 => some (witMkStr 65)
  | 17 => some (witMkStr 68)
  | 18 => some (witMkStr 84)
  | 19 => some (witMkStr 120)
  | 20 => some (witMkStr 73)
  | 21 => some (witMkCtor 3 1 24 [1#64] (scalarToBytes i64 witExProp.data))
  | 22 => some (witMkCtor 4 2 32 [witSlot 11, 1#64] (scalarToBytes i64 witExConstA.data))
  | 23 => some (witMkCtor 4 2 32 [witSlot 12, 1#64] (scalarToBytes i64 witExConstD.data))
  | 24 => some (witMkCtor 7 3 48 [witSlot 14, witSlot 22, witSlot 22]
            (scalarToBytes i64 witExForall.data ++ [0]))
  | 25 => some (witMkCtor 6 3 48 [witSlot 14, witSlot 22, witSlot 27]
            (scalarToBytes i64 witExLam.data ++ [0]))
  | 26 => some (witMkCtor 5 2 32 [witSlot 23, witSlot 22] (scalarToBytes i64 witExApp.data))
  | 27 => some (witMkCtor 0 1 24 [1#64] (scalarToBytes i64 witExBvar0.data))
  | 28 => some (witMkCtor 1 2 24 [witSlot 29, 1#64] [])
  | 29 => some (witMkCtor 0 3 40 [witSlot 15, witSlot 21, 1#64] [0, 0, 0, 0, 0])
  | _  => none

@[expose] def witH0 : LkHeapMap := fun p =>
  if witDataBase.toNat ≤ p.toNat ∧ p.toNat < witDataEnd.toNat ∧
     (p.toNat - witDataBase.toNat) % 64 = 0 then
    witObjOfIdx ((p.toNat - witDataBase.toNat) / 64)
  else none

@[expose] def witAddrsH : List (BitVec 64) :=
  (List.range 29).map fun i => witSlot (i + 1)

end

/-! ## 2. Concrete 1-Page Slab `MultiHeapInv`, `witH0` WF, & `wit_m0_exists` -/

private theorem witBase_toNat : witBase.toNat = 0x0001000000000000 := rfl
private theorem witRt_toNat : witRt.toNat = 0x0001000000010000 := rfl
private theorem witSt_toNat : witSt.toNat = 0x0001000000020000 := rfl
private theorem witDeclsPtr_toNat : witDeclsPtr.toNat = 0x0001000000030000 := rfl
private theorem witPoolCap_val : witPoolCap = 4416 := rfl

private theorem witDataBase_toNat : witDataBase.toNat = 0x0001000000000000 + 320 := by
  dsimp only [witDataBase, witBase, heapBytes, metaBytes]
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; rfl

private theorem witDataEnd_toNat : witDataEnd.toNat = 0x0001000000000000 + 4416 := by
  dsimp only [witDataEnd, witBase, heapBytes, pageStride]
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; rfl

public theorem witH0_slot (k : Nat) (hk : k < 64) : witH0 (witSlot k) = witObjOfIdx k := by
  unfold witH0
  rw [witSlot_toNat k hk, witDataBase_toNat, witDataEnd_toNat]
  rw [ite_eq_left ⟨by omega, by omega, by omega⟩]
  congr 1; omega

public theorem witH0_some_idx {p : BitVec 64} {o : LkHeapObj} (h : witH0 p = some o) :
    ∃ k, 1 ≤ k ∧ k ≤ 29 ∧ p = witSlot k ∧ witObjOfIdx k = some o := by
  unfold witH0 at h
  by_cases hc : witDataBase.toNat ≤ p.toNat ∧ p.toNat < witDataEnd.toNat ∧
      (p.toNat - witDataBase.toNat) % 64 = 0
  · rw [ite_eq_left hc] at h
    have hdb := witDataBase_toNat; have hde := witDataEnd_toNat
    generalize hkEq : (p.toNat - witDataBase.toNat) / 64 = k at h
    have hk64 : k < 64 := by omega
    have h129 : 1 ≤ k ∧ k ≤ 29 := by
      by_cases h0 : k = 0
      · subst h0; cases h
      by_cases hgt : 29 < k
      · have hnone : witObjOfIdx k = none := by
          match k, hgt with | k + 30, _ => rfl
        rw [hnone] at h; cases h
      omega
    refine ⟨k, h129.1, h129.2, ?_, h⟩
    apply BitVec.eq_of_toNat_eq; rw [witSlot_toNat k hk64]; omega
  · rw [ite_eq_right hc] at h; cases h

public theorem witAddrsH_nodup : witAddrsH.Nodup := by
  unfold witAddrsH List.Nodup
  rw [List.pairwise_map]
  have hlt : (List.range 29).Pairwise (fun a b => a < b ∧ a < 29 ∧ b < 29) := by decide
  exact List.Pairwise.imp (fun {a b} ⟨hab, ha, hb⟩ heq => by
    have := congrArg BitVec.toNat heq
    rw [witSlot_toNat (a + 1) (by omega), witSlot_toNat (b + 1) (by omega)] at this; omega) hlt

private def InRange (lo hi : Nat) (m : Mem 64) : Prop :=
  ∀ k, k ∈ m → lo ≤ k.toNat ∧ k.toNat < hi

private theorem sep_adj {A B : Mem 64 → Prop} {lo1 hi1 lo2 hi2 : Nat} {ma mb : Mem 64}
    (ha : A ma) (hb : B mb) (hra : InRange lo1 hi1 ma) (hrb : InRange lo2 hi2 mb)
    (h1 : lo1 ≤ hi1) (h2 : hi1 ≤ lo2) (h3 : lo2 ≤ hi2) :
    (A ⋆ B) (ma.union mb) ∧ InRange lo1 hi2 (ma.union mb) := by
  have hd : ma.inter mb = ∅ := by
    rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]
    intro k hk; rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hk
    have := hra k hk.1; have := hrb k hk.2; omega
  refine ⟨sep_iff.mpr ⟨ma, mb, rfl, hd, ha, hb⟩, fun k hk => ?_⟩
  rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hk
  rcases hk with hA | hB
  · have := hra k hA; omega
  · have := hrb k hB; omega

private theorem listAt_nil_eq_empty (p : BitVec 64) : ([] : List UInt8).At p = ∅ := by
  apply Std.ExtHashMap.ext_getElem?; intro k
  have hnot : k ∉ ([] : List UInt8).At p := fun hk => by
    obtain ⟨_, hi, _⟩ := (mem_At_iff [] p k).mp hk; cases hi
  rw [Std.ExtHashMap.getElem?_eq_none hnot, Std.ExtHashMap.getElem?_empty]

public theorem wit_region_zero_eq_emp (p : BitVec 64) : region p 0 = emp := by
  funext m; apply propext; rw [emp_iff]
  constructor
  · rintro ⟨bs, hl, hm⟩; rw [List.eq_nil_of_length_eq_zero hl, listAt_nil_eq_empty] at hm; exact hm
  · intro hm; exact ⟨[], rfl, by rw [listAt_nil_eq_empty]; exact hm⟩

private theorem bytes_exists_inRange (p : BitVec 64) (bs : List UInt8)
    (hfit : p.toNat + bs.length < 2 ^ 64) :
    ∃ m : Mem 64, bytes p bs m ∧ InRange p.toNat (p.toNat + bs.length) m := by
  refine ⟨bs.At p, rfl, fun k hk => ?_⟩
  obtain ⟨i, hi, rfl⟩ := (mem_At_iff bs p k).mp hk
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]; omega

private theorem region_exists_inRange (p : BitVec 64) (n : Nat) (hfit : p.toNat + n < 2 ^ 64) :
    ∃ m : Mem 64, region p n m ∧ InRange p.toNat (p.toNat + n) m := by
  obtain ⟨m, hm, hr⟩ := bytes_exists_inRange p (List.replicate n 0) (by simpa using hfit)
  exact ⟨m, ⟨List.replicate n 0, List.length_replicate .., hm.symm⟩, by simpa using hr⟩

private theorem cell64_exists_inRange (p v : BitVec 64) (hfit : p.toNat + 8 < 2 ^ 64) :
    ∃ m : Mem 64, cell64 p v m ∧ InRange p.toNat (p.toNat + 8) m := by
  have hl : (scalarToBytes i64 v).length = 8 := by
    unfold scalarToBytes; exact Int.toBytes_length _ _
  obtain ⟨m, hm, hr⟩ := bytes_exists_inRange p (scalarToBytes i64 v) (by omega)
  exact ⟨m, hm, by rwa [hl] at hr⟩

private theorem cell32_exists_inRange (p : BitVec 64) (v : BitVec 32)
    (hfit : p.toNat + 4 < 2 ^ 64) :
    ∃ m : Mem 64, cell (t := i32) p v m ∧ InRange p.toNat (p.toNat + 4) m := by
  have hl : (scalarToBytes i32 v).length = 4 := by
    unfold scalarToBytes; exact Int.toBytes_length _ _
  obtain ⟨m, hm, hr⟩ := bytes_exists_inRange p (scalarToBytes i32 v) (by omega)
  exact ⟨m, hm, by rwa [hl] at hr⟩

private theorem array64_exists_inRange :
    ∀ (xs : List (BitVec 64)) (p : BitVec 64), p.toNat + xs.length * 8 < 2 ^ 64 →
      ∃ m : Mem 64, array64 p xs m ∧ InRange p.toNat (p.toNat + xs.length * 8) m
  | [], p, _ => ⟨∅, emp_iff.mpr rfl, fun _ hk => absurd hk Std.ExtHashMap.not_mem_empty⟩
  | x :: rest, p, hfit => by
    have hfit' : p.toNat + (rest.length + 1) * 8 < 2 ^ 64 := by
      simpa only [List.length_cons] using hfit
    have hp8 : (p + 8#64).toNat = p.toNat + 8 := by
      rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨m1, hm1, hr1⟩ := cell64_exists_inRange p x (by omega)
    obtain ⟨m2, hm2, hr2⟩ := array64_exists_inRange rest (p + 8#64) (by rw [hp8]; omega)
    rw [hp8] at hr2
    obtain ⟨hm, hr⟩ := sep_adj hm1 hm2 hr1 hr2 (by omega) (by omega) (by omega)
    exact ⟨m1.union m2, hm, fun k hk => by have := hr k hk; simp only [List.length_cons]; omega⟩

private theorem array32_exists_inRange :
    ∀ (xs : List (BitVec 32)) (p : BitVec 64), p.toNat + xs.length * 4 < 2 ^ 64 →
      ∃ m : Mem 64, array (t := i32) p xs m ∧ InRange p.toNat (p.toNat + xs.length * 4) m
  | [], p, _ => ⟨∅, emp_iff.mpr rfl, fun _ hk => absurd hk Std.ExtHashMap.not_mem_empty⟩
  | x :: rest, p, hfit => by
    have hfit' : p.toNat + (rest.length + 1) * 4 < 2 ^ 64 := by
      simpa only [List.length_cons] using hfit
    have hp4 : (p + 4#64).toNat = p.toNat + 4 := by
      rw [BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 from rfl, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨m1, hm1, hr1⟩ := cell32_exists_inRange p x (by omega)
    obtain ⟨m2, hm2, hr2⟩ := array32_exists_inRange rest (p + 4#64) (by rw [hp4]; omega)
    rw [hp4] at hr2
    obtain ⟨hm, hr⟩ := sep_adj hm1 hm2 hr1 hr2 (by omega) (by omega) (by omega)
    exact ⟨m1.union m2, hm, fun k hk => by have := hr k hk; simp only [List.length_cons]; omega⟩

private theorem bv_add_ofNat_toNat {p : BitVec 64} {d : Nat} (hfit : p.toNat + d < 2 ^ 64) :
    (p + BitVec.ofNat 64 d).toNat = p.toNat + d := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

private theorem witLive_of_parts (st : HeapState) (q : BitVec 64) (db de : Nat)
    (hdb : st.dataBase.toNat = db) (hde : st.dataEnd.toNat = de)
    (hpg : st.pages = [witPm0])
    (hlo : db ≤ q.toNat) (hhi : q.toNat < de) (hspan : de - db = 4096) :
    st.liveAt q =
      if (q.toNat - db) % 64 = 0 ∧ (q.toNat - db) / 64 < 64 then some 64 else none := by
  have hbm0 : bmTo256 witPm0.bm = 0#256 := by decide
  unfold HeapState.liveAt
  rw [hdb, hde, hpg, ite_eq_left ⟨hlo, hhi⟩]; dsimp only
  have hpidx : (q.toNat - db) >>> pageShift = 0 := by
    rw [Nat.shiftRight_eq_div_pow]; dsimp only [pageShift]; omega
  have hpo : (q.toNat - db) &&& pageMask = q.toNat - db := by
    dsimp only [pageMask]
    rw [show (4095 : Nat) = 2 ^ 12 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  rw [hpidx, hpo]; simp only [List.getElem?_cons_zero]
  have hneL : witPm0.state ≠ pageLarge := by decide
  have heqS : witPm0.state = pageSlab := rfl
  have hscEq : witPm0.sc_or_ord.toNat = 3 := rfl
  have hFree : witPm0.isSlotFree ((q.toNat - db) / 64) = false := by
    dsimp only [C0PageMeta.isSlotFree]; rw [hbm0]; exact BitVec.getLsbD_zero
  rw [ite_eq_right (fun h => hneL h.1), ite_eq_left heqS, hscEq,
    show slabStride 3 = 64 from rfl, show slabCount 3 = 64 from rfl]
  by_cases hcond : (q.toNat - db) % 64 = 0 ∧ (q.toNat - db) / 64 < 64
  · rw [ite_eq_left ⟨hcond.1, hcond.2, by rw [hFree]; rfl⟩, ite_eq_left hcond]
  · rw [ite_eq_right (fun h => hcond ⟨h.1, h.2.1⟩), ite_eq_right hcond]

private theorem witLive_slot (k : Nat) (hk : k < 64) : witLive (witSlot k) = some 64 := by
  have hslot := witSlot_toNat k hk
  have hdb : witHeapState.dataBase.toNat = 0x0001000000000000 + 320 := witDataBase_toNat
  have hde : witHeapState.dataEnd.toNat = 0x0001000000000000 + 4416 := witDataEnd_toNat
  have h := witLive_of_parts witHeapState (witSlot k)
    (0x0001000000000000 + 320) (0x0001000000000000 + 4416) hdb hde rfl (by omega) (by omega) rfl
  dsimp only [witLive]; rw [h]; exact ite_eq_left ⟨by omega, by omega⟩

private theorem witLive_of_some {q : BitVec 64} {c : Nat} (h : witLive q = some c) :
    ∃ k < 64, q = witSlot k ∧ c = 64 := by
  have hdb : witHeapState.dataBase.toNat = 0x0001000000000000 + 320 := witDataBase_toNat
  have hde : witHeapState.dataEnd.toNat = 0x0001000000000000 + 4416 := witDataEnd_toNat
  by_cases hrange : 0x0001000000000000 + 320 ≤ q.toNat ∧ q.toNat < 0x0001000000000000 + 4416
  · have hEq := witLive_of_parts witHeapState q
      (0x0001000000000000 + 320) (0x0001000000000000 + 4416) hdb hde rfl hrange.1 hrange.2 rfl
    change witHeapState.liveAt q = some c at h; rw [hEq] at h
    by_cases hc : (q.toNat - (0x0001000000000000 + 320)) % 64 = 0 ∧
        (q.toNat - (0x0001000000000000 + 320)) / 64 < 64
    · rw [ite_eq_left hc] at h; injection h with hce
      let k := (q.toNat - (0x0001000000000000 + 320)) / 64
      have hk : k < 64 := hc.2
      have hq : q = witSlot k := by
        apply BitVec.eq_of_toNat_eq; rw [witSlot_toNat k hk]; dsimp only [k]; omega
      exact ⟨k, hk, hq, hce.symm⟩
    · rw [ite_eq_right hc] at h; cases h
  · exfalso; unfold witLive HeapState.liveAt at h
    rw [hdb, hde, ite_eq_right hrange] at h; cases h

private theorem witInitPad_zero : initPad witBase = 0 := by
  unfold initPad
  have hne : witBase ≠ 0#64 := fun h => by
    have := congrArg BitVec.toNat h
    rw [witBase_toNat, show (0#64 : BitVec 64).toNat = 0 from rfl] at this; omega
  rw [ite_eq_right hne, witBase_toNat]

private theorem witHeapState_allocWf : AllocWf witHeapState witBase witBase witPoolCap := by
  have hbm0 : bmTo256 witPm0.bm = 0#256 := by decide
  have hb0 := witBase_toNat; have hpc := witPoolCap_val; have hpad := witInitPad_zero
  have hcalc : calcNumPages witBase witPoolCap = 1 := by
    unfold calcNumPages; rw [hpad, hpc]; decide
  have hLay : witHeapState.LayoutWf witBase witBase witPoolCap := by
    refine ⟨rfl, rfl, by omega, by rw [hpad, hpc]; decide, ?_, rfl, rfl,
      by dsimp only [HeapState.numPages, witHeapState, witHdr]; rw [hcalc]; rfl,
      by decide, by decide, rfl, ?_, ?_, rfl, List.length_replicate .., List.length_replicate ..⟩
    · dsimp only [HeapState.hdrAddr, HeapState.prefixPad, witHeapState]
      rw [hpad, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    · dsimp only [HeapState.numPages, witHeapState, witHdr, witDataBase]
      rw [show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mul_one]
    · dsimp only [HeapState.numPages, witHeapState, witHdr, witDataEnd]
      rw [show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mul_one]
  have hBlock : PagesBlockWf witHeapState.pages := by
    intro i hi; have hi0 : i = 0 := by simp [witHeapState] at hi; omega
    subst hi0
    simp only [witHeapState, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
      pageFree, pageLarge, pageSlab]
    have hstEq : witPm0.state = 3#8 := rfl
    refine ⟨by rw [hstEq]; decide, fun h => absurd (hstEq.symm.trans h) (by decide),
      fun h => absurd (hstEq.symm.trans h) (by decide), fun _ => ?_⟩
    dsimp only [SlabPageWf]
    exact ⟨by decide, by decide, ⟨0, by decide, by rw [hbm0]; exact BitVec.getLsbD_zero⟩,
      fun _ _ _ => by rw [hbm0]; exact BitVec.getLsbD_zero⟩
  have hSlab : witHeapState.SlabMetaWf := by
    refine ⟨fun sc => ⟨?_, List.nodup_nil, by simp [witHeapState, witHdr], fun i => ?_⟩,
      fun _ _ _ => by simp [witHeapState, witHdr]⟩
    · dsimp only [PageDll, witHeapState]; have hlt : sc.val < numClasses := sc.isLt
      simp [List.getD_eq_getElem?_getD, hlt]
    · simp only [witHeapState, List.not_mem_nil, false_iff, not_and]; intro hi _ _
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0; simp [witPm0]
  have hBuddy : witHeapState.BuddyMetaWf := by
    refine ⟨hBlock, fun k => ⟨?_, List.nodup_nil, by simp [witHeapState, witHdr], fun i => ?_⟩,
      fun _ _ _ => by simp [witHeapState, witHdr], hSlab⟩
    · dsimp only [PageDll, witHeapState]; have hlt : k.val < numOrders := k.isLt
      simp [List.getD_eq_getElem?_getD, hlt]
    · simp only [witHeapState, List.not_mem_nil, false_iff, not_and]; intro hi hs _
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0; exact absurd hs (by decide)
  have hCov : AllPagesCovered witHeapState.pages := by
    intro j hj
    have hj0 : j = 0 := by simp [witHeapState] at hj; omega
    subst hj0
    exact Or.inr ⟨0, Nat.le_refl 0, by decide, by decide, by decide⟩
  have hNoB : NoFreeBuddies witHeapState.pages := by
    intro i hi hs
    have hi0 : i = 0 := by simp [witHeapState] at hi; omega
    subst hi0; exact absurd hs (by decide)
  have hSFB : SlabFreeBitWf witHeapState.pages := by
    intro i hi _
    have hi0 : i = 0 := by simp [witHeapState] at hi; omega
    subst hi0
    simp only [witHeapState, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
    rw [hbm0]; simp [witPm0]
  have hLD : LargeDyadicWf witHeapState.pages := by
    intro i hi hs
    have hi0 : i = 0 := by simp [witHeapState] at hi; omega
    subst hi0; exact absurd hs (by decide)
  exact ⟨⟨hLay, hBuddy, hCov, hNoB, by decide⟩, hSFB, hLD⟩

private theorem witMultiHeap_exists :
    ∃ mMH : Mem 64,
      MultiHeapInv witRt [witReg0] witLive mMH ∧
      ∀ k, k ∈ mMH →
        (witRt.toNat ≤ k.toNat ∧ k.toNat < witRt.toNat + 1552) ∨
        (witBase.toNat ≤ k.toNat ∧ k.toNat < witBase.toNat + 320) := by
  have hDataEmp : dataPagesMem witHeapState.dataBase witHeapState.pages
      witHeapState.pages.length = emp := by
    have hbm0 : bmTo256 witPm0.bm = 0#256 := by decide
    have hSlEmp : ∀ (base : BitVec 64) (n : Nat), slabSlots base 64 0#256 n = emp := by
      intro base n; induction n with
      | zero => rfl | succ _ ih => simp [slabSlots, ih, sep_emp]
    change (emp ⋆ pageMem witDataBase 0 witPm0) = emp; dsimp only [pageMem]
    have hstEq : witPm0.state = 3#8 := rfl
    have hscEq : witPm0.sc_or_ord.toNat = 3 := rfl
    have hne31 : (3#8 : BitVec 8) ≠ pageFree := by decide
    have h3eq : (3#8 : BitVec 8) = pageSlab := rfl
    rw [hstEq, ite_eq_right hne31, ite_eq_left h3eq, hscEq, hbm0,
      show slabStride 3 = 64 from rfl, show slabCount 3 = 64 from rfl, hSlEmp,
      show pageSize - 64 * 64 = 0 from rfl, wit_region_zero_eq_emp, sep_emp, sep_emp]
  have hb0 := witBase_toNat
  have hHdrLen : witHdr.toBytes.length = 80 := C0HeapHdr.toBytes_length witHdr
  have hPmLen : witPm0.toBytes.length = 48 := C0PageMeta.toBytes_length witPm0
  have hEq80 := bv_add_ofNat_toNat (p := witBase) (d := 80) (by omega)
  have hEq176 := bv_add_ofNat_toNat (p := witBase) (d := 176) (by omega)
  have hEq268 := bv_add_ofNat_toNat (p := witBase) (d := 268) (by omega)
  have hEq272 := bv_add_ofNat_toNat (p := witBase) (d := 272) (by omega)
  obtain ⟨mH0, hmH0, hrH0⟩ := bytes_exists_inRange witBase witHdr.toBytes (by omega)
  obtain ⟨mH1, hmH1, hrH1⟩ := array32_exists_inRange witHeapState.buddyHeads (witBase + 80#64)
    (by rw [show witHeapState.buddyHeads.length = 24 from List.length_replicate .., hEq80]; omega)
  obtain ⟨mH2, hmH2, hrH2⟩ := array32_exists_inRange witHeapState.slabHeads (witBase + 176#64)
    (by rw [show witHeapState.slabHeads.length = 23 from List.length_replicate .., hEq176]; omega)
  obtain ⟨mH3, hmH3, hrH3⟩ := cell32_exists_inRange (witBase + 268#64) 0#32 (by rw [hEq268]; omega)
  obtain ⟨mH4, hmH4, hrH4⟩ := bytes_exists_inRange (witBase + 272#64) witPm0.toBytes
    (by rw [hEq272]; omega)
  rw [hHdrLen] at hrH0
  rw [hEq80, show witHeapState.buddyHeads.length = 24 from List.length_replicate ..] at hrH1
  rw [hEq176, show witHeapState.slabHeads.length = 23 from List.length_replicate ..] at hrH2
  rw [hEq268] at hrH3; rw [hEq272, hPmLen] at hrH4
  obtain ⟨hm01, hr01⟩ := sep_adj hmH0 hmH1 hrH0 hrH1 (by omega) (by omega) (by omega)
  obtain ⟨hm02, hr02⟩ := sep_adj hm01 hmH2 hr01 hrH2 (by omega) (by omega) (by omega)
  obtain ⟨hm03, hr03⟩ := sep_adj hm02 hmH3 hr02 hrH3 (by omega) (by omega) (by omega)
  obtain ⟨hm04, hr04⟩ := sep_adj hm03 hmH4 hr03 hrH4 (by omega) (by omega) (by omega)
  have hmHeap : heapMem witHeapState ((((mH0.union mH1).union mH2).union mH3).union mH4) := by
    dsimp only [heapMem, HeapState.prefixPad, HeapState.hdrAddr, HeapState.metaAddr,
      HeapState.tailSlack, pageMetaArray, pageMetaCell]
    have hts : witHeapState.poolCap -
        (initPad witHeapState.poolBase + heapBytes + pageStride * witHeapState.numPages) = 0 := by
      dsimp only [witHeapState, HeapState.numPages, witHdr]; rw [witInitPad_zero]; decide
    rw [hts, hDataEmp]
    dsimp only [witHeapState, witHdr, pageMetaArray, pageMetaCell]
    rw [witInitPad_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
      wit_region_zero_eq_emp, wit_region_zero_eq_emp, emp_sep, sep_emp, sep_emp, sep_emp]
    exact hm04
  have hAlloc : AllocHeapInv witBase witBase witPoolCap witLive
      ((((mH0.union mH1).union mH2).union mH3).union mH4) :=
    ⟨witHeapState, witHeapState_allocWf, rfl, hmHeap⟩
  have hrt0 := witRt_toNat
  have hR8 := bv_add_ofNat_toNat (p := witRt) (d := 8) (by omega)
  have hR16 := bv_add_ofNat_toNat (p := witRt) (d := 16) (by omega)
  have hR528 := bv_add_ofNat_toNat (p := witRt) (d := 528) (by omega)
  have hR1040 := bv_add_ofNat_toNat (p := witRt) (d := 1040) (by omega)
  have hMhHL : witMhState.heaps.length = 64 := by decide
  have hMhBL : witMhState.bases.length = 64 := by decide
  have hMhEL : witMhState.ends.length = 64 := by decide
  obtain ⟨mM0, hmM0, hrM0⟩ := cell64_exists_inRange witRt 1#64 (by omega)
  obtain ⟨mM1, hmM1, hrM1⟩ := cell64_exists_inRange (witRt + 8#64) 0#64 (by rw [hR8]; omega)
  obtain ⟨mM2, hmM2, hrM2⟩ := array64_exists_inRange witMhState.heaps (witRt + 16#64)
    (by rw [hMhHL, hR16]; omega)
  obtain ⟨mM3, hmM3, hrM3⟩ := array64_exists_inRange witMhState.bases (witRt + 528#64)
    (by rw [hMhBL, hR528]; omega)
  obtain ⟨mM4, hmM4, hrM4⟩ := array64_exists_inRange witMhState.ends (witRt + 1040#64)
    (by rw [hMhEL, hR1040]; omega)
  rw [hR8] at hrM1; rw [hR16, hMhHL] at hrM2; rw [hR528, hMhBL] at hrM3; rw [hR1040, hMhEL] at hrM4
  obtain ⟨hmM01, hrM01⟩ := sep_adj hmM0 hmM1 hrM0 hrM1 (by omega) (by omega) (by omega)
  obtain ⟨hmM02, hrM02⟩ := sep_adj hmM01 hmM2 hrM01 hrM2 (by omega) (by omega) (by omega)
  obtain ⟨hmM03, hrM03⟩ := sep_adj hmM02 hmM3 hrM02 hrM3 (by omega) (by omega) (by omega)
  obtain ⟨hmM04, hrM04⟩ := sep_adj hmM03 hmM4 hrM03 hrM4 (by omega) (by omega) (by omega)
  have hRegsMem : regionsMem witMhState.regs ((((mH0.union mH1).union mH2).union mH3).union mH4) :=
    by dsimp only [regionsMem, witMhState, witReg0]; rw [sep_emp]; exact hAlloc
  have hDisjMH : ((((mM0.union mM1).union mM2).union mM3).union mM4).inter
      ((((mH0.union mH1).union mH2).union mH3).union mH4) = ∅ := by
    rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]; intro k hk
    rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hk
    have := hrM04 k hk.1; have := hr04 k hk.2; omega
  let mMH := ((((mM0.union mM1).union mM2).union mM3).union mM4).union
    ((((mH0.union mH1).union mH2).union mH3).union mH4)
  have hMhWf : witMhState.Wf := by
    refine ⟨by decide, hMhHL, hMhBL, hMhEL, (fun h => by cases h), (fun _ => by decide),
      fun i j hi hj _ => ?_, fun i hi => ?_⟩
    · simp only [witMhState, List.length_singleton] at hi hj; omega
    · have hi0 : i = 0 := by simp only [witMhState, List.length_singleton] at hi; omega
      subst hi0
      have hpc := witPoolCap_val; have hpad := witInitPad_zero
      simp only [witMhState, List.getElem_cons_zero, witReg0, RegionEntry.Wf, RegionEntry.contains]
      refine ⟨⟨fun h => by
          have := congrArg BitVec.toNat h
          rw [hb0, show (0#64 : BitVec 64).toNat = 0 from rfl] at this; omega,
        by rw [hpad, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero],
        by omega, by omega, by rw [hpad, hpc]; decide, fun q c hlv => ?_⟩, rfl, rfl, rfl⟩
      obtain ⟨k, hk, rfl, rfl⟩ := witLive_of_some hlv; have hsk := witSlot_toNat k hk
      exact ⟨by omega, by omega⟩
  have hMLive : multiLive [witReg0] = witLive := by
    funext q; dsimp only [multiLive, witReg0]; cases witLive q <;> rfl
  refine ⟨mMH, ⟨witMhState, hMhWf, rfl, hMLive, sep_iff.mpr ⟨_, _, rfl, hDisjMH, hmM04, hRegsMem⟩⟩,
    fun k hk => ?_⟩
  dsimp only [mMH] at hk; rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hk
  rcases hk with h1 | h2
  · exact Or.inl (hrM04 k h1)
  · exact Or.inr (hr04 k h2)

private theorem witObj_exists_inRange (k : Nat) (hk : k < 64) (o : LkHeapObj)
    (hcap : o.cap = 64)
    (hkind : (∃ objs sc, o.pay = .ctor objs sc ∧ 8 + objs.length * 8 + sc.length ≤ 64) ∨
      (∃ ch : UInt8, o.pay = .string 2 2 1 [ch, 0])) :
    ∃ m : Mem 64, o.atPtr (witSlot k) m ∧
      InRange (witSlot k).toNat ((witSlot k).toNat + 64) m := by
  have hs := witSlot_toNat k hk
  obtain ⟨mH, hmH0, hrH⟩ := cell64_exists_inRange (witSlot k) o.hdr.toWord (by omega)
  have hmH : LeanObjHdr.bytesRep.atPtr (witSlot k) o.hdr mH := hmH0
  rcases hkind with ⟨objs, sc, hpay, hle⟩ | ⟨ch, hpay⟩
  · have h8 := bv_add_ofNat_toNat (p := witSlot k) (d := 8) (by omega)
    have hscA : (witSlot k + BitVec.ofNat 64 (8 + objs.length * 8)).toNat =
        (witSlot k).toNat + 8 + objs.length * 8 := by rw [bv_add_ofNat_toNat (by omega)]; omega
    have hpadA : (witSlot k + BitVec.ofNat 64 (8 + objs.length * 8 + sc.length)).toNat =
        (witSlot k).toNat + 8 + objs.length * 8 + sc.length := by
      rw [bv_add_ofNat_toNat (by omega)]; omega
    obtain ⟨mO, hmO, hrO⟩ := array64_exists_inRange objs (witSlot k + 8#64) (by rw [h8]; omega)
    obtain ⟨mS, hmS, hrS⟩ := bytes_exists_inRange
      (witSlot k + BitVec.ofNat 64 (8 + objs.length * 8)) sc (by rw [hscA]; omega)
    obtain ⟨mP, hmP, hrP⟩ := region_exists_inRange
      (witSlot k + BitVec.ofNat 64 (8 + objs.length * 8 + sc.length))
      (64 - (8 + objs.length * 8 + sc.length)) (by rw [hpadA]; omega)
    rw [h8] at hrO; rw [hscA] at hrS; rw [hpadA] at hrP
    obtain ⟨h1, r1⟩ := sep_adj hmH hmO hrH hrO (by omega) (by omega) (by omega)
    obtain ⟨h2, r2⟩ := sep_adj h1 hmS r1 hrS (by omega) (by omega) (by omega)
    obtain ⟨h3, r3⟩ := sep_adj h2 hmP r2 hrP (by omega) (by omega) (by omega)
    refine ⟨_, ?_, by simpa [show (witSlot k).toNat + 8 + objs.length * 8 + sc.length +
        (64 - (8 + objs.length * 8 + sc.length)) = (witSlot k).toNat + 64 by omega] using r3⟩
    dsimp only [LkHeapObj.atPtr]; rw [hpay, hcap]; dsimp only [LkObjPayload.atPtr]; fperm h3
  · have h8 := bv_add_ofNat_toNat (p := witSlot k) (d := 8) (by omega)
    have h16 := bv_add_ofNat_toNat (p := witSlot k) (d := 16) (by omega)
    have h24 := bv_add_ofNat_toNat (p := witSlot k) (d := 24) (by omega)
    have h32 := bv_add_ofNat_toNat (p := witSlot k) (d := 32) (by omega)
    have h34 : (witSlot k + BitVec.ofNat 64 (32 + 2)).toNat = (witSlot k).toNat + 34 := by
      rw [bv_add_ofNat_toNat (by omega)]
    obtain ⟨m1, hm1, hr1⟩ := cell64_exists_inRange (witSlot k + 8#64) (BitVec.ofNat 64 2)
      (by rw [h8]; omega)
    obtain ⟨m2, hm2, hr2⟩ := cell64_exists_inRange (witSlot k + 16#64) (BitVec.ofNat 64 2)
      (by rw [h16]; omega)
    obtain ⟨m3, hm3, hr3⟩ := cell64_exists_inRange (witSlot k + 24#64) (BitVec.ofNat 64 1)
      (by rw [h24]; omega)
    obtain ⟨m4, hm4, hr4⟩ := bytes_exists_inRange (witSlot k + 32#64) [ch, 0]
      (by rw [h32]; simp; omega)
    obtain ⟨m5, hm5, hr5⟩ := region_exists_inRange (witSlot k + BitVec.ofNat 64 (32 + 2))
      (64 - (32 + 2)) (by rw [h34]; omega)
    rw [h8] at hr1; rw [h16] at hr2; rw [h24] at hr3; rw [h32] at hr4; rw [h34] at hr5
    simp only [List.length_cons, List.length_nil] at hr4
    obtain ⟨h1, r1⟩ := sep_adj hmH hm1 hrH hr1 (by omega) (by omega) (by omega)
    obtain ⟨h2, r2⟩ := sep_adj h1 hm2 r1 hr2 (by omega) (by omega) (by omega)
    obtain ⟨h3, r3⟩ := sep_adj h2 hm3 r2 hr3 (by omega) (by omega) (by omega)
    obtain ⟨h4, r4⟩ := sep_adj h3 hm4 r3 hr4 (by omega) (by omega) (by omega)
    obtain ⟨h5, r5⟩ := sep_adj h4 hm5 r4 hr5 (by omega) (by omega) (by omega)
    refine ⟨_, ?_, by simpa [show (witSlot k).toNat + 34 + (64 - (32 + 2)) =
        (witSlot k).toNat + 64 by omega] using r5⟩
    dsimp only [LkHeapObj.atPtr]; rw [hpay, hcap]; dsimp only [LkObjPayload.atPtr]
    rw [show (32 + [ch, 0].length) = 32 + 2 by rfl]; fperm h5

public theorem witH0_wf_and_objs :
    (∀ p, (∃ o, witH0 p = some o) ↔ p ∈ witAddrsH) ∧
    (∀ p o, witH0 p = some o →
      p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p.toNat % 16 = 0 ∧
      o.hdr.rc ≠ 0#32 ∧ o.hdr.rc.toNat ≤ 1 ∧ witLive p = some o.cap ∧
      o.pay.Wf o.hdr o.cap ∧ LkObjCsSzWf o ∧ o.pay.mpzBuf? = none) ∧
    (∃ mObjs : Mem 64, lkHeapObjsMem witH0 witAddrsH mObjs ∧
      ∀ k, k ∈ mObjs →
        witDataBase.toNat + 64 ≤ k.toNat ∧ k.toNat < witDataBase.toNat + 30 * 64) := by
  have hLen8 : ∀ v : BitVec 64, (scalarToBytes i64 v).length = 8 := fun _ => by
    unfold scalarToBytes; exact Int.toBytes_length _ _
  have hDom : ∀ p, (∃ o, witH0 p = some o) ↔ p ∈ witAddrsH := by
    intro p; constructor
    · rintro ⟨o, ho⟩; obtain ⟨k, h1, h29, rfl, _⟩ := witH0_some_idx ho
      unfold witAddrsH; rw [List.mem_map]
      exact ⟨k - 1, List.mem_range.mpr (by omega), by congr 1; omega⟩
    · intro hm; unfold witAddrsH at hm; rw [List.mem_map] at hm
      obtain ⟨i, hi, rfl⟩ := hm; rw [List.mem_range] at hi; rw [witH0_slot (i + 1) (by omega)]
      have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨
          i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨
          i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨
          i = 28 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  have hObjProps : ∀ k, 1 ≤ k → k ≤ 29 → ∀ o, witObjOfIdx k = some o →
      o.cap = 64 ∧ o.hdr.rc = 1#32 ∧ o.pay.Wf o.hdr o.cap ∧ LkObjCsSzWf o ∧
      o.pay.mpzBuf? = none ∧
      ((∃ objs sc, o.pay = .ctor objs sc ∧ 8 + objs.length * 8 + sc.length ≤ 64) ∨
       (∃ ch : UInt8, o.pay = .string 2 2 1 [ch, 0])) := by
    intro k hk1 hk29 o ho
    have hcases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨
        k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨
        k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨
        k = 28 ∨ k = 29 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;> (
      simp only [witObjOfIdx, Option.some.injEq] at ho; subst ho
      first
      | exact ⟨rfl, rfl,
          ⟨by decide, by decide, by decide,
           by simp only [witMkCtor, List.length_cons, List.length_nil, List.length_append, hLen8]
              omega,
           by decide⟩,
          fun _ _ h => by
            injection h with h1 h2; subst h1 h2
            simp only [List.length_cons, List.length_nil, List.length_append, hLen8]
            exact ⟨by decide, by decide⟩,
          rfl, Or.inl ⟨_, _, rfl, by
            simp only [List.length_cons, List.length_nil, List.length_append, hLen8]; omega⟩⟩
      | exact ⟨rfl, rfl, ⟨by decide, by decide, by decide, rfl, by decide, by decide⟩,
          (fun _ _ h => by cases h), rfl, Or.inr ⟨_, rfl⟩⟩)
  have hWf : ∀ p o, witH0 p = some o →
      p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p.toNat % 16 = 0 ∧
      o.hdr.rc ≠ 0#32 ∧ o.hdr.rc.toNat ≤ 1 ∧ witLive p = some o.cap ∧
      o.pay.Wf o.hdr o.cap ∧ LkObjCsSzWf o ∧ o.pay.mpzBuf? = none := by
    intro p o ho; obtain ⟨k, h1, h29, rfl, hok⟩ := witH0_some_idx ho
    obtain ⟨hcap, hrc, hwfO, hcs, hmp, _⟩ := hObjProps k h1 h29 o hok
    have hs := witSlot_toNat k (by omega)
    refine ⟨(fun h => by
        have := congrArg BitVec.toNat h
        rw [hs, show (0#64 : BitVec 64).toNat = 0 from rfl] at this; omega), ?_,
      (by omega), (by rw [hrc]; decide), (by rw [hrc]; decide),
      hcap ▸ witLive_slot k (by omega), hwfO, hcs, hmp⟩
    unfold isTaggedScalar
    have hand : (witSlot k &&& 1#64) = 0#64 := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_and, hs]; change _ &&& 1 = 0
      rw [show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
    rw [hand]; rfl
  have hSeg : ∀ (n : Nat) (hn : n ≤ 29),
      ∃ m : Mem 64,
        lkHeapObjsMem witH0 ((List.range n).map fun i => witSlot (i + 1)) m ∧
        InRange (witDataBase.toNat + 64) (witDataBase.toNat + (n + 1) * 64) m := by
    intro n; induction n with
    | zero => intro _
              exact ⟨∅, emp_iff.mpr rfl, fun _ hk => absurd hk Std.ExtHashMap.not_mem_empty⟩
    | succ k ih =>
      intro hk; obtain ⟨m1, hm1, hr1⟩ := ih (by omega)
      obtain ⟨o, ho⟩ := (hDom _).mpr (by
        unfold witAddrsH; exact List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩)
      have hok : witObjOfIdx (k + 1) = some o := by rwa [witH0_slot (k + 1) (by omega)] at ho
      obtain ⟨hcap, _, _, _, _, hkind⟩ := hObjProps (k + 1) (by omega) (by omega) o hok
      obtain ⟨m2, hm2, hr2⟩ := witObj_exists_inRange (k + 1) (by omega) o hcap hkind
      have hs := witSlot_toNat (k + 1) (by omega); have hdb := witDataBase_toNat
      rw [hs] at hr2
      obtain ⟨hm12, hr12⟩ := sep_adj hm1 hm2 hr1 hr2 (by omega) (by omega) (by omega)
      have hApp : ∀ (xs : List (BitVec 64)) (a : BitVec 64) (oa : LkHeapObj),
          witH0 a = some oa →
          lkHeapObjsMem witH0 (xs ++ [a]) = (lkHeapObjsMem witH0 xs ⋆ oa.atPtr a) := by
        intro xs a oa hoa; induction xs with
        | nil => funext mx; simp only [List.nil_append, lkHeapObjsMem, hoa, sep_emp, emp_sep]
        | cons x tl iht =>
          funext mx; simp only [List.cons_append, lkHeapObjsMem]
          cases hx : witH0 x with
          | none =>
            apply propext; constructor
            · intro h; obtain ⟨_, _, _, _, hF, _⟩ := sep_iff.mp h; exact False.elim hF
            · intro h; obtain ⟨_, _, _, _, h1, _⟩ := sep_iff.mp h
              obtain ⟨_, _, _, _, hF, _⟩ := sep_iff.mp h1; exact False.elim hF
          | some ox => rw [iht]; apply propext; constructor <;> (intro h; fperm h)
      refine ⟨m1.union m2, ?_, fun q hq => by have := hr12 q hq; omega⟩
      rw [List.range_succ, List.map_append, List.map_singleton, hApp _ _ o ho]; exact hm12
  exact ⟨hDom, hWf, hSeg 29 (Nat.le_refl _)⟩

public section

/-- Simultaneous two-zone realization of all 4 witness declarations (`axDecl`, non-`Sort 0/1`
`defnDecl`, `thmDecl`, `inductDecl`) and their subexpressions for ANY `H ≥ witH0`. -/
theorem witH0_realizes_all {H : LkHeapMap} (hLe : LkHeapLe witH0 H) :
    LiveNameIn H (witSlot 11) witNmA ∧ LiveNameIn H (witSlot 12) witNmD ∧
    LiveNameIn H (witSlot 13) witNmT ∧ LiveNameIn H (witSlot 14) witNmX ∧
    LiveNameIn H (witSlot 15) witNmI ∧
    LiveExprIn H (witSlot 21) witExProp ∧ LiveExprIn H (witSlot 22) witExConstA ∧
    LiveExprIn H (witSlot 23) witExConstD ∧ LiveExprIn H (witSlot 24) witExForall ∧
    LiveExprIn H (witSlot 25) witExLam ∧ LiveExprIn H (witSlot 26) witExApp ∧
    LiveExprIn H (witSlot 27) witExBvar0 ∧
    LiveDeclIn H (witSlot 1) witDeclAx ∧ LiveDeclIn H (witSlot 2) witDeclDef ∧
    LiveDeclIn H (witSlot 3) witDeclThm ∧ LiveDeclIn H (witSlot 4) witDeclInd ∧
    LiveCInfoIn H (witSlot 1) (.axInfo witAxVal) ∧
    LiveCInfoIn H (witSlot 2) (.defnInfo witDefVal) ∧
    LiveCInfoIn H (witSlot 3) (.thmInfo witThmVal) := by
  have hWf := witH0_wf_and_objs.2.1
  have mkC : ∀ (k : Nat) (hk : k < 64) {tag other csSz : Nat}
      {objs : List (BitVec 64)} {sc : List UInt8},
      witObjOfIdx k = some (witMkCtor tag other csSz objs sc) → tag < 256 → other = objs.length →
      other < 256 → LkTwoZoneCtor H LkPersistMap.empty (witSlot k) tag objs sc := by
    intro k hk tag other csSz objs sc hok hlt ho hlo
    have ho0 : witH0 (witSlot k) = some (witMkCtor tag other csSz objs sc) := by
      rw [witH0_slot k hk]; exact hok
    have hw := hWf _ _ ho0
    obtain ⟨o', ho', hpay, htag, hoth, _⟩ := hLe _ _ trivial ho0
    refine ⟨hw.1, hw.2.1, Or.inl ⟨o', ho', ?_, ?_, hpay⟩⟩
    · rw [htag]; dsimp only [witMkCtor]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    · rw [hoth]; dsimp only [witMkCtor]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlo, ho]
  have mkStr : ∀ (k : Nat) (hk : k < 64) {ch : UInt8},
      witObjOfIdx k = some (witMkStr ch) →
      LkStringRealizes H LkPersistMap.empty (witSlot k) [ch] := by
    intro k hk ch hok
    have ho0 : witH0 (witSlot k) = some (witMkStr ch) := by rw [witH0_slot k hk]; exact hok
    have hw := hWf _ _ ho0
    obtain ⟨o', ho', hpay, htag, _, _⟩ := hLe _ _ trivial ho0
    refine ⟨hw.1, hw.2.1, (by simp), Or.inl ⟨o', 2, 2, 1, ho', ?_, hpay, rfl⟩⟩
    rw [htag]; dsimp only [witMkStr, lkTagString]; decide
  have hNmA : LiveNameIn H (witSlot 11) witNmA :=
    ⟨1#64, witSlot 16, mkC 11 (by decide) rfl (by decide) rfl (by decide), rfl,
      mkStr 16 (by decide) rfl⟩
  have hNmD : LiveNameIn H (witSlot 12) witNmD :=
    ⟨1#64, witSlot 17, mkC 12 (by decide) rfl (by decide) rfl (by decide), rfl,
      mkStr 17 (by decide) rfl⟩
  have hNmT : LiveNameIn H (witSlot 13) witNmT :=
    ⟨1#64, witSlot 18, mkC 13 (by decide) rfl (by decide) rfl (by decide), rfl,
      mkStr 18 (by decide) rfl⟩
  have hNmX : LiveNameIn H (witSlot 14) witNmX :=
    ⟨1#64, witSlot 19, mkC 14 (by decide) rfl (by decide) rfl (by decide), rfl,
      mkStr 19 (by decide) rfl⟩
  have hNmI : LiveNameIn H (witSlot 15) witNmI :=
    ⟨1#64, witSlot 20, mkC 15 (by decide) rfl (by decide) rfl (by decide), rfl,
      mkStr 20 (by decide) rfl⟩
  have hExProp : LiveExprIn H (witSlot 21) witExProp :=
    ⟨1#64, mkC 21 (by decide) rfl (by decide) rfl (by decide), rfl,
      by unfold LkLevel.DepthBounded LkLevel.structDepth lkLevelMaxDepth; decide⟩
  have hExCA : LiveExprIn H (witSlot 22) witExConstA :=
    ⟨witSlot 11, 1#64, mkC 22 (by decide) rfl (by decide) rfl (by decide), hNmA, rfl,
      fun _ h => by cases h⟩
  have hExCD : LiveExprIn H (witSlot 23) witExConstD :=
    ⟨witSlot 12, 1#64, mkC 23 (by decide) rfl (by decide) rfl (by decide), hNmD, rfl,
      fun _ h => by cases h⟩
  have hExBv : LiveExprIn H (witSlot 27) witExBvar0 :=
    ⟨1#64, mkC 27 (by decide) rfl (by decide) rfl (by decide),
      Or.inl (Or.inl ⟨by decide, by decide⟩), by unfold lkExprMaxBvr; decide⟩
  have hExForall : LiveExprIn H (witSlot 24) witExForall :=
    ⟨witSlot 14, witSlot 22, witSlot 22, mkC 24 (by decide) rfl (by decide) rfl (by decide),
      hNmX, hExCA, hExCA⟩
  have hExLam : LiveExprIn H (witSlot 25) witExLam :=
    ⟨witSlot 14, witSlot 22, witSlot 27, mkC 25 (by decide) rfl (by decide) rfl (by decide),
      hNmX, hExCA, hExBv⟩
  have hExApp : LiveExprIn H (witSlot 26) witExApp :=
    ⟨witSlot 23, witSlot 22, mkC 26 (by decide) rfl (by decide) rfl (by decide), hExCD, hExCA⟩
  have hAxV : witAxVal.Realizes H LkPersistMap.empty (witSlot 5) :=
    ⟨witSlot 8, mkC 5 (by decide) rfl (by decide) rfl (by decide),
      witSlot 11, 1#64, witSlot 21, mkC 8 (by decide) rfl (by decide) rfl (by decide),
      hNmA, rfl, hExProp⟩
  have hDefV : witDefVal.Realizes H LkPersistMap.empty (witSlot 6) :=
    ⟨witSlot 9, witSlot 25, 1#64, 1#64, mkC 6 (by decide) rfl (by decide) rfl (by decide),
      ⟨witSlot 12, 1#64, witSlot 24, mkC 9 (by decide) rfl (by decide) rfl (by decide),
        hNmD, rfl, hExForall⟩,
      hExLam, rfl, rfl⟩
  have hThmV : witThmVal.Realizes H LkPersistMap.empty (witSlot 7) :=
    ⟨witSlot 10, witSlot 26, 1#64, mkC 7 (by decide) rfl (by decide) rfl (by decide),
      ⟨witSlot 13, 1#64, witSlot 22, mkC 10 (by decide) rfl (by decide) rfl (by decide),
        hNmT, rfl, hExCA⟩,
      hExApp, rfl⟩
  have hIndTy : witIndTy.Realizes H LkPersistMap.empty (witSlot 29) :=
    ⟨witSlot 15, witSlot 21, 1#64, mkC 29 (by decide) rfl (by decide) rfl (by decide),
      hNmI, hExProp, rfl⟩
  have hInd : LiveDeclIn H (witSlot 4) witDeclInd :=
    ⟨1#64, 1#64, witSlot 28, mkC 4 (by decide) rfl (by decide) rfl (by decide), rfl,
      Or.inl (Or.inl ⟨by decide, by decide⟩),
      witSlot 29, 1#64, mkC 28 (by decide) rfl (by decide) rfl (by decide), hIndTy, rfl⟩
  have hDAx : LiveDeclIn H (witSlot 1) witDeclAx :=
    ⟨witSlot 5, mkC 1 (by decide) rfl (by decide) rfl (by decide), hAxV⟩
  have hDDef : LiveDeclIn H (witSlot 2) witDeclDef :=
    ⟨witSlot 6, mkC 2 (by decide) rfl (by decide) rfl (by decide), hDefV⟩
  have hDThm : LiveDeclIn H (witSlot 3) witDeclThm :=
    ⟨witSlot 7, mkC 3 (by decide) rfl (by decide) rfl (by decide), hThmV⟩
  exact ⟨hNmA, hNmD, hNmT, hNmX, hNmI, hExProp, hExCA, hExCD, hExForall, hExLam, hExApp, hExBv,
    hDAx, hDDef, hDThm, hInd, hDAx, hDDef, hDThm⟩

/-- Loop-carried concrete witness state invariant across `axDecl` / `defnDecl` / `thmDecl`. -/
@[expose] def WitEnvState (H : LkHeapMap) (regs : List RegionEntry) (live : AllocMap)
    (es cap len ver : BitVec 64) (slots : List LkEnvSlot) (seen : List LkName)
    (m : Mem 64) : Prop :=
  LkHeapLe witH0 H ∧
  (∀ p, (∃ o, H p = some o) ↔ p ∈ witAddrsH) ∧
  (∀ p o, H p = some o →
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p.toNat % 16 = 0 ∧
    o.hdr.rc ≠ 0#32 ∧ o.hdr.rc.toNat ≤ 1 + 2 * len.toNat ∧ live p = some o.cap ∧
    o.pay.Wf o.hdr o.cap ∧ LkObjCsSzWf o ∧ o.pay.mpzBuf? = none) ∧
  ((cap = 0#64 ∧ es = 0#64 ∧ len = 0#64 ∧ slots = [] ∧ seen = []) ∨
   (cap = 16#64 ∧ es ≠ 0#64 ∧ slots.length = 16 ∧ len.toNat ≤ 3 ∧ live es = some 512 ∧
    lkEnvCountUsed slots = len.toNat ∧ LkEnvProbeWf slots ∧
    (∀ ent ∈ slots, (ent.state &&& 3#64) ≠ 1#64 → ent.name = 0#64))) ∧
  (∀ ent ∈ slots, (ent.state &&& 3#64) ≠ 2#64) ∧
  (∀ ent ∈ slots, (ent.state &&& 3#64) = 1#64 →
    ∃ nm, LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧ nm ∈ seen) ∧
  (MultiHeapInv witRt regs live ⋆ lkRtMetaMem witRt witRm0 ⋆ lkHeapObjsMem H witAddrsH ⋆
   lkEnvFullMem (witSlot 0) es cap len 0#64 0#32 0#32 ver 0#64 0#64 ⋆
   (if cap = 0#64 then emp else lkEnvSlots es slots) ⋆
   cell64 (witSt + 16#64) (witSlot 0) ⋆
   array64 witDeclsPtr [witSlot 1, witSlot 2, witSlot 3]) m

theorem witEnvState_liveHeapCore {H regs live es cap len ver slots seen m}
    (h : WitEnvState H regs live es cap len ver slots seen m) :
    (LkLiveHeapInvCore witRt H ⋆
      (lkEnvFullMem (witSlot 0) es cap len 0#64 0#32 0#32 ver 0#64 0#64 ⋆
       (if cap = 0#64 then emp else lkEnvSlots es slots) ⋆
       cell64 (witSt + 16#64) (witSlot 0) ⋆
       array64 witDeclsPtr [witSlot 1, witSlot 2, witSlot 3])) m := by
  rcases h with ⟨_, hdom, hwf, _, _, _, hm⟩
  have h1 : ((MultiHeapInv witRt regs live ⋆ lkRtMetaMem witRt witRm0 ⋆
      lkHeapObjsMem H witAddrsH) ⋆
      (lkEnvFullMem (witSlot 0) es cap len 0#64 0#32 0#32 ver 0#64 0#64 ⋆
       (if cap = 0#64 then emp else lkEnvSlots es slots) ⋆
       cell64 (witSt + 16#64) (witSlot 0) ⋆
       array64 witDeclsPtr [witSlot 1, witSlot 2, witSlot 3])) m := by fperm hm
  exact sep_mono (P' := LkLiveHeapInvCore witRt H)
    (fun _ hc => ⟨regs, live, witRm0, witAddrsH, witAddrsH_nodup, hdom,
      fun p o hp => let w := hwf p o hp
        ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.2.1, w.2.2.2.2.2.2.1,
         w.2.2.2.2.2.2.2.1, fun _ _ hmp => by rw [w.2.2.2.2.2.2.2.2] at hmp; cases hmp⟩, hc⟩) h1

/-- Explicit finite-`Mem 64` initial state inhabiting `WitEnvState` on empty `LkEnv = {}`. -/
theorem wit_m0_exists :
    ∃ m0 : Mem 64, WitEnvState witH0 [witReg0] witLive 0#64 0#64 0#64 0#64 [] [] m0 := by
  obtain ⟨mMH, hMH, hrMH⟩ := witMultiHeap_exists
  obtain ⟨hDom, hWf0, mObjs, hObjs, hrObjs⟩ := witH0_wf_and_objs
  have hrt0 := witRt_toNat; have hb0 := witBase_toNat; have hdb := witDataBase_toNat
  have hst0 := witSt_toNat; have hdp0 := witDeclsPtr_toNat
  have h0s := witSlot_toNat 0 (by decide)
  obtain ⟨mm1, hmm1, rmm1⟩ := cell64_exists_inRange (witRt + 1552#64) 0#64
    (by rw [bv_add_ofNat_toNat (by omega)]; omega)
  obtain ⟨mm2, hmm2, rmm2⟩ := cell64_exists_inRange (witRt + 1560#64) 0#64
    (by rw [bv_add_ofNat_toNat (by omega)]; omega)
  obtain ⟨mm3, hmm3, rmm3⟩ := cell64_exists_inRange (witRt + 1568#64) 0#64
    (by rw [bv_add_ofNat_toNat (by omega)]; omega)
  obtain ⟨mm4, hmm4, rmm4⟩ := cell64_exists_inRange (witRt + 1576#64) 0#64
    (by rw [bv_add_ofNat_toNat (by omega)]; omega)
  obtain ⟨mm5, hmm5, rmm5⟩ := cell64_exists_inRange (witRt + 1584#64) 0#64
    (by rw [bv_add_ofNat_toNat (by omega)]; omega)
  obtain ⟨mm6, hmm6, rmm6⟩ := cell64_exists_inRange (witRt + 1592#64) 0#64
    (by rw [bv_add_ofNat_toNat (by omega)]; omega)
  rw [bv_add_ofNat_toNat (by omega)] at rmm1 rmm2 rmm3 rmm4 rmm5 rmm6
  obtain ⟨hm12, rm12⟩ := sep_adj hmm1 hmm2 rmm1 rmm2 (by omega) (by omega) (by omega)
  obtain ⟨hm13, rm13⟩ := sep_adj hm12 hmm3 rm12 rmm3 (by omega) (by omega) (by omega)
  obtain ⟨hm14, rm14⟩ := sep_adj hm13 hmm4 rm13 rmm4 (by omega) (by omega) (by omega)
  obtain ⟨hm15, rm15⟩ := sep_adj hm14 hmm5 rm14 rmm5 (by omega) (by omega) (by omega)
  obtain ⟨hMeta, rMeta⟩ := sep_adj hm15 hmm6 rm15 rmm6 (by omega) (by omega) (by omega)
  obtain ⟨me1, hme1, rme1⟩ := cell64_exists_inRange (witSlot 0) 0#64 (by omega)
  obtain ⟨me2, hme2, rme2⟩ := cell64_exists_inRange (witSlot 0 + 8#64) 0#64
    (by rw [bv_add_ofNat_toNat (by omega)]; omega)
  obtain ⟨me3, hme3, rme3⟩ := cell64_exists_inRange (witSlot 0 + 16#64) 0#64
    (by rw [bv_add_ofNat_toNat (by omega)]; omega)
  obtain ⟨me4, hme4, rme4⟩ := cell64_exists_inRange (witSlot 0 + 24#64) 0#64
    (by rw [bv_add_ofNat_toNat (by omega)]; omega)
  obtain ⟨me5, hme5, rme5⟩ := cell32_exists_inRange (witSlot 0 + 32#64) 0#32
    (by rw [bv_add_ofNat_toNat (by omega)]; omega)
  obtain ⟨me6, hme6, rme6⟩ := cell32_exists_inRange (witSlot 0 + 36#64) 0#32
    (by rw [bv_add_ofNat_toNat (by omega)]; omega)
  obtain ⟨me7, hme7, rme7⟩ := cell64_exists_inRange (witSlot 0 + 40#64) 0#64
    (by rw [bv_add_ofNat_toNat (by omega)]; omega)
  obtain ⟨me8, hme8, rme8⟩ := cell64_exists_inRange (witSlot 0 + 48#64) 0#64
    (by rw [bv_add_ofNat_toNat (by omega)]; omega)
  obtain ⟨me9, hme9, rme9⟩ := cell64_exists_inRange (witSlot 0 + 56#64) 0#64
    (by rw [bv_add_ofNat_toNat (by omega)]; omega)
  rw [bv_add_ofNat_toNat (by omega)] at rme2 rme3 rme4 rme5 rme6 rme7 rme8 rme9
  obtain ⟨he12, re12⟩ := sep_adj hme1 hme2 rme1 rme2 (by omega) (by omega) (by omega)
  obtain ⟨he13, re13⟩ := sep_adj he12 hme3 re12 rme3 (by omega) (by omega) (by omega)
  obtain ⟨he14, re14⟩ := sep_adj he13 hme4 re13 rme4 (by omega) (by omega) (by omega)
  obtain ⟨he15, re15⟩ := sep_adj he14 hme5 re14 rme5 (by omega) (by omega) (by omega)
  obtain ⟨he16, re16⟩ := sep_adj he15 hme6 re15 rme6 (by omega) (by omega) (by omega)
  obtain ⟨he17, re17⟩ := sep_adj he16 hme7 re16 rme7 (by omega) (by omega) (by omega)
  obtain ⟨he18, re18⟩ := sep_adj he17 hme8 re17 rme8 (by omega) (by omega) (by omega)
  obtain ⟨hEnv, rEnv⟩ := sep_adj he18 hme9 re18 rme9 (by omega) (by omega) (by omega)
  obtain ⟨mSt, hStC, rStC⟩ := cell64_exists_inRange (witSt + 16#64) (witSlot 0)
    (by rw [bv_add_ofNat_toNat (by omega)]; omega)
  obtain ⟨mArr, hArr, rArr⟩ := array64_exists_inRange [witSlot 1, witSlot 2, witSlot 3] witDeclsPtr
    (by simp; omega)
  rw [bv_add_ofNat_toNat (by omega)] at rStC; simp only [List.length_cons, List.length_nil] at rArr
  obtain ⟨hEO, rEO⟩ := sep_adj hEnv hObjs rEnv hrObjs (by omega) (by omega) (by omega)
  obtain ⟨hSA, rSA⟩ := sep_adj hStC hArr rStC rArr (by omega) (by omega) (by omega)
  have hdMHMeta :
      mMH.inter (((((mm1.union mm2).union mm3).union mm4).union mm5).union mm6) = ∅ := by
    rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]; intro k hk
    rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hk
    have := hrMH k hk.1; have := rMeta k hk.2; omega
  let m1 := mMH.union (((((mm1.union mm2).union mm3).union mm4).union mm5).union mm6)
  have h1 : (MultiHeapInv witRt [witReg0] witLive ⋆ lkRtMetaMem witRt witRm0) m1 :=
    sep_iff.mpr ⟨_, _, rfl, hdMHMeta, hMH, by unfold lkRtMetaMem witRm0; fperm hMeta⟩
  have hd1EO : m1.inter (((((((((me1.union me2).union me3).union me4).union me5).union me6).union
      me7).union me8).union me9).union mObjs) = ∅ := by
    rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]; intro k hk
    rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hk
    have h2 := rEO k hk.2
    dsimp only [m1] at hk; rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hk
    rcases hk.1 with hA | hB
    · have := hrMH k hA; omega
    · have := rMeta k hB; omega
  let m2 := m1.union (((((((((me1.union me2).union me3).union me4).union me5).union me6).union
      me7).union me8).union me9).union mObjs)
  have h2 : ((MultiHeapInv witRt [witReg0] witLive ⋆ lkRtMetaMem witRt witRm0) ⋆
      (lkEnvFullMem (witSlot 0) 0#64 0#64 0#64 0#64 0#32 0#32 0#64 0#64 0#64 ⋆
       lkHeapObjsMem witH0 witAddrsH)) m2 :=
    sep_iff.mpr ⟨_, _, rfl, hd1EO, h1, by unfold lkEnvFullMem lkEnvStructMem; fperm hEO⟩
  have hd2SA : m2.inter (mSt.union mArr) = ∅ := by
    rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]; intro k hk
    rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hk
    have hSAk := rSA k hk.2
    dsimp only [m2, m1] at hk; rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hk
    rcases hk.1 with hA | hC
    · rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hA
      rcases hA with hM | hMt
      · have := hrMH k hM; omega
      · have := rMeta k hMt; omega
    · have := rEO k hC; omega
  refine ⟨m2.union (mSt.union mArr), LkHeapLe.refl witH0, hDom, hWf0,
    Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩, (fun _ h => by cases h), (fun _ h => by cases h), ?_⟩
  have hAll : (((MultiHeapInv witRt [witReg0] witLive ⋆ lkRtMetaMem witRt witRm0) ⋆
      (lkEnvFullMem (witSlot 0) 0#64 0#64 0#64 0#64 0#32 0#32 0#64 0#64 0#64 ⋆
       lkHeapObjsMem witH0 witAddrsH)) ⋆
      (cell64 (witSt + 16#64) (witSlot 0) ⋆
       array64 witDeclsPtr [witSlot 1, witSlot 2, witSlot 3])) (m2.union (mSt.union mArr)) :=
    sep_iff.mpr ⟨m2, mSt.union mArr, rfl, hd2SA, h2, hSA⟩
  simp only [↓reduceIte]; fperm hAll

/-! ## 3. Shared Region, `SfDeclStepWfAt`, `lkIncSpec`, Table & Structural-Check Helpers -/

theorem wit_region40_to_ctx {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 40 ⋆ R) m) :
    ∃ (c0 c1 c2 c3 : BitVec 64) (c4 c5 : BitVec 32), (lkSfCtxMem p c0 c1 c2 c3 c4 c5 ⋆ R) m := by
  have s1 := sf_region_split (a := p) (n₁ := 32) (n₂ := 8) (by decide) hm
  have s2 := sf_region_split (a := p + 32#64) (n₁ := 4) (n₂ := 4) (by decide) (m := m)
    (by fperm s1)
  obtain ⟨c4, h4⟩ := sep_ex_l.mp (sep_mono (P := region (p + 32#64) 4)
    (fun _ h => region_to_cell_bits (b := 4) h) (by simp only [BitVec.add_assoc] at s2; fperm s2))
  obtain ⟨c5, h5⟩ := sep_ex_l.mp (sep_mono (P := region (p + 36#64) 4)
    (fun _ h => region_to_cell_bits (b := 4) h) (by fperm h4))
  obtain ⟨xs, hxl, hxm⟩ := sf_region_split_u64s (base := p) (n := 4) (m := m) (by decide)
    (by fperm h5)
  rcases xs with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | _⟩⟩⟩⟩ <;> try (simp at hxl)
  refine ⟨c0, c1, c2, c3, c4, c5, ?_⟩
  unfold lkSfCtxMem; simp only [array64, sep_emp, BitVec.add_assoc] at hxm ⊢; framecalc using hxm

theorem wit_region56_to_ops {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 56 ⋆ R) m) :
    ∃ (o0 o1 o2 o3 o4 o5 : BitVec 64) (o6 o7 : BitVec 32),
      (lkAddDeclTcOpsMem p o0 o1 o2 o3 o4 o5 o6 o7 ⋆ R) m := by
  have s1 := sf_region_split (a := p) (n₁ := 48) (n₂ := 8) (by decide) hm
  have s2 := sf_region_split (a := p + 48#64) (n₁ := 4) (n₂ := 4) (by decide) (m := m)
    (by fperm s1)
  obtain ⟨o6, h6⟩ := sep_ex_l.mp (sep_mono (P := region (p + 48#64) 4)
    (fun _ h => region_to_cell_bits (b := 4) h) (by simp only [BitVec.add_assoc] at s2; fperm s2))
  obtain ⟨o7, h7⟩ := sep_ex_l.mp (sep_mono (P := region (p + 52#64) 4)
    (fun _ h => region_to_cell_bits (b := 4) h) (by fperm h6))
  obtain ⟨xs, hxl, hxm⟩ := sf_region_split_u64s (base := p) (n := 6) (m := m) (by decide)
    (by fperm h7)
  rcases xs with _ | ⟨o0, _ | ⟨o1, _ | ⟨o2, _ | ⟨o3, _ | ⟨o4, _ | ⟨o5, _ | _⟩⟩⟩⟩⟩⟩ <;>
    try (simp at hxl)
  refine ⟨o0, o1, o2, o3, o4, o5, o6, o7, ?_⟩
  unfold lkAddDeclTcOpsMem; simp only [array64, sep_emp, BitVec.add_assoc] at hxm ⊢
  framecalc using hxm

end

private theorem wit_cell64_det {a v1 v2 : BitVec 64} {m : Mem 64}
    (h1 : ∃ R1, (cell64 a v1 ⋆ R1) m) (h2 : ∃ R2, (cell64 a v2 ⋆ R2) m) : v1 = v2 := by
  obtain ⟨_, hm1⟩ := h1; obtain ⟨_, hm2⟩ := h2
  exact Option.some.inj ((loadVal_cell64 hm1).symm.trans (loadVal_cell64 hm2))

private theorem wit_cell32_det {a : BitVec 64} {v1 v2 : BitVec 32} {m : Mem 64}
    (h1 : ∃ R1, (cell (t := i32) a v1 ⋆ R1) m) (h2 : ∃ R2, (cell (t := i32) a v2 ⋆ R2) m) :
    v1 = v2 := by
  obtain ⟨_, hm1⟩ := h1; obtain ⟨_, hm2⟩ := h2
  exact Option.some.inj ((loadVal_cell (by decide) hm1).symm.trans (loadVal_cell (by decide) hm2))

private theorem wit_entries_slots_det {es : BitVec 64} :
    ∀ {s1 : List LkEnvEntryVal} {s2 : List LkEnvSlot} {R1 R2 : Mem 64 → Prop} {m : Mem 64},
      s1.length = s2.length → (lkEnvEntriesMem es s1 ⋆ R1) m → (lkEnvSlots es s2 ⋆ R2) m →
      s1 = s2.map (fun s => ⟨s.name, s.hash, s.cinfo, s.state⟩) ∧
      lkEnvEntriesMem es s1 = lkEnvSlots es s2
  | [], [], _, _, _, _, _, _ => ⟨rfl, rfl⟩
  | a :: t1, b :: t2, R1, R2, m, hlen, hm1, hm2 => by
    simp only [lkEnvEntriesMem, LkEnvEntryVal.atPtr] at hm1
    simp only [lkEnvSlots, LkEnvSlot.atPtr] at hm2
    have h1 : a.name = b.name := wit_cell64_det ⟨_, by fperm hm1⟩ ⟨_, by fperm hm2⟩
    have h2 : a.hash = b.hash := wit_cell64_det ⟨_, by fperm hm1⟩ ⟨_, by fperm hm2⟩
    have h3 : a.cinfo = b.cinfo := wit_cell64_det ⟨_, by fperm hm1⟩ ⟨_, by fperm hm2⟩
    have h4 : a.state = b.state := wit_cell64_det ⟨_, by fperm hm1⟩ ⟨_, by fperm hm2⟩
    have hab : a = ⟨b.name, b.hash, b.cinfo, b.state⟩ := by
      cases a; simp only [LkEnvEntryVal.mk.injEq]; exact ⟨h1, h2, h3, h4⟩
    obtain ⟨ht, hmt⟩ := wit_entries_slots_det (es := es + 32#64) (Nat.succ.inj hlen)
      (by fperm hm1) (by fperm hm2)
    refine ⟨by rw [hab, ht]; rfl, ?_⟩
    funext mx; simp only [lkEnvEntriesMem, lkEnvSlots, LkEnvEntryVal.atPtr, LkEnvSlot.atPtr,
      hab, hmt]

public section

theorem wit_stepWfAt {decl opsRaw : BitVec 64} {regs : List RegionEntry} {live : AllocMap}
    {es cap len ver : BitVec 64} {slots : List LkEnvSlot} {Rext : Mem 64 → Prop} {m3 : Mem 64}
    (hne9 : decl ≠ 9#64)
    (hCap : (cap = 0#64 ∧ es = 0#64 ∧ len = 0#64 ∧ slots = []) ∨
      (cap = 16#64 ∧ es ≠ 0#64 ∧ slots.length = 16 ∧ len.toNat ≤ 3 ∧ live es = some 512 ∧
       lkEnvCountUsed slots = len.toNat ∧ LkEnvProbeWf slots ∧
       (∀ ent ∈ slots, (ent.state &&& 3#64) ≠ 1#64 → ent.name = 0#64)))
    (hm3 : (MultiHeapInv witRt regs live ⋆ lkRtMetaMem witRt witRm0 ⋆
      lkEnvFullMem (witSlot 0) es cap len 0#64 0#32 0#32 ver 0#64 0#64 ⋆
      (if cap = 0#64 then emp else lkEnvSlots es slots) ⋆ Rext) m3) :
    SfDeclStepWfAt witRt (witSlot 0) decl opsRaw m3 := by
  intro H' lkenv' p1 p2 p3 p4 p5 ctx' Frame F0 hSep
  refine ⟨?_, fun h9 => absurd h9 hne9⟩
  have h1 : (LkLiveHeapInvCore witRt H' ⋆ (lkEnvLiveMem H' (witSlot 0) lkenv' ⋆
      (lkAddDeclTcOpsMem opsRaw p1 p2 p3 p4 p5 ctx' 0#32 0#32 ⋆ Frame ⋆ F0))) m3 := by fperm hSep
  obtain ⟨mCore, mRest1, hu1, hd1, ⟨rgA, lvA, rmA, addrsA, hndA, hdomA, hwfA, hmCoreA⟩, hRest1⟩ :=
    sep_iff.mp h1
  obtain ⟨mEnv, mTail, hu2, hd2, hEnvA, hTail⟩ := sep_iff.mp hRest1
  rcases hEnvA with ⟨hneE, esA, capA, lenA, tombA, verA, upGA, qiA, tlA, slA, hqiA, htlA, hslA,
    _, hSndA, hCmpA, hmEnvA⟩
  obtain ⟨_, hT1, _⟩ := sep_tighten_r (by fperm hm3 : (MultiHeapInv witRt regs live ⋆ _) m3)
  have hmCoreFull : (MultiHeapInv witRt rgA lvA ⋆
      (lkRtMetaMem witRt rmA ⋆ lkHeapObjsMem H' addrsA ⋆ Eq mRest1)) m3 := by
    have t : ((MultiHeapInv witRt rgA lvA ⋆ lkRtMetaMem witRt rmA ⋆ lkHeapObjsMem H' addrsA) ⋆
        Eq mRest1) m3 := sep_iff.mpr ⟨mCore, mRest1, hu1, hd1, hmCoreA, rfl⟩
    fperm t
  obtain ⟨_, hT2, _⟩ := sep_tighten_r hmCoreFull
  obtain ⟨hRgEq, hLvEq, _⟩ := multiHeapInv_det_split hT2 hT1
  subst rgA; subst lvA
  have hmCoreWitRm : (MultiHeapInv witRt regs live ⋆ lkRtMetaMem witRt witRm0 ⋆
      lkHeapObjsMem H' addrsA) mCore := by
    have hCoreFlip : (lkRtMetaMem witRt rmA ⋆
        (MultiHeapInv witRt regs live ⋆ lkHeapObjsMem H' addrsA)) mCore := by fperm hmCoreA
    obtain ⟨mRmA, mOtherA, huC, hdC, hRmA, hOtherA⟩ := sep_iff.mp hCoreFlip
    obtain ⟨mRm0, mF1, hu1R, hd1R, hRm0, _⟩ := sep_iff.mp
      (by fperm hm3 : (lkRtMetaMem witRt witRm0 ⋆ _) m3)
    have hRm2Sep : (Eq mRmA ⋆ (Eq mOtherA ⋆ Eq mRest1)) m3 := by
      have t : ((Eq mRmA ⋆ Eq mOtherA) ⋆ Eq mRest1) m3 :=
        sep_iff.mpr ⟨mCore, mRest1, hu1, hd1, sep_iff.mpr ⟨mRmA, mOtherA, huC, hdC, rfl, rfl⟩, rfl⟩
      fperm t
    obtain ⟨a1, a2, hua, hda, ha1, ha2⟩ := sep_iff.mp hRm2Sep
    change mRmA = a1 at ha1; subst ha1
    have hdom := fun k => (hasFixedDom_lkRtMetaMem witRt rmA mRmA hRmA k).trans
      (hasFixedDom_lkRtMetaMem witRt witRm0 mRm0 hRm0 k).symm
    have hEqRm : mRmA = mRm0 :=
      (sep_dom_eq_cancel (sep_iff.mpr ⟨mRmA, a2, hua, hda, rfl, rfl⟩)
        (sep_iff.mpr ⟨mRm0, mF1, hu1R, hd1R, rfl, rfl⟩) hdom).1
    have hRm0A : lkRtMetaMem witRt witRm0 mRmA := hEqRm ▸ hRm0
    have hBack : (lkRtMetaMem witRt witRm0 ⋆
        (MultiHeapInv witRt regs live ⋆ lkHeapObjsMem H' addrsA)) mCore :=
      sep_iff.mpr ⟨mRmA, mOtherA, huC, hdC, hRm0A, hOtherA⟩
    fperm hBack
  have hmEnvFull : (lkEnvStructMem (witSlot 0) esA capA lenA tombA qiA tlA ⋆
      cell64 (witSlot 0 + 40#64) verA ⋆ cell64 (witSlot 0 + 48#64) 0#64 ⋆
      cell64 (witSlot 0 + 56#64) upGA ⋆
      (if capA = 0#64 then emp else lkEnvEntriesMem esA slA) ⋆ Eq mTail ⋆ Eq mCore) m3 := by
    have t : (Eq mCore ⋆ ((lkEnvStructMem (witSlot 0) esA capA lenA tombA qiA tlA ⋆
        cell64 (witSlot 0 + 40#64) verA ⋆ cell64 (witSlot 0 + 48#64) 0#64 ⋆
        cell64 (witSlot 0 + 56#64) upGA ⋆
        (if capA = 0#64 then emp else lkEnvEntriesMem esA slA)) ⋆ Eq mTail)) m3 :=
      sep_iff.mpr ⟨mCore, mRest1, hu1, hd1, rfl, sep_iff.mpr ⟨mEnv, mTail, hu2, hd2, hmEnvA, rfl⟩⟩
    fperm t
  unfold lkEnvFullMem lkEnvStructMem at hm3; unfold lkEnvStructMem at hmEnvFull
  have hesE : esA = es := wit_cell64_det ⟨_, by fperm hmEnvFull⟩ ⟨_, by fperm hm3⟩
  have hcapE : capA = cap := wit_cell64_det ⟨_, by fperm hmEnvFull⟩ ⟨_, by fperm hm3⟩
  have hlenE : lenA = len := wit_cell64_det ⟨_, by fperm hmEnvFull⟩ ⟨_, by fperm hm3⟩
  have htmbE : tombA = 0#64 := wit_cell64_det ⟨_, by fperm hmEnvFull⟩ ⟨_, by fperm hm3⟩
  have hqiE : qiA = 0#32 := wit_cell32_det ⟨_, by fperm hmEnvFull⟩ ⟨_, by fperm hm3⟩
  have htlE : tlA = 0#32 := wit_cell32_det ⟨_, by fperm hmEnvFull⟩ ⟨_, by fperm hm3⟩
  have hverE : verA = ver := wit_cell64_det ⟨_, by fperm hmEnvFull⟩ ⟨_, by fperm hm3⟩
  have hugE : upGA = 0#64 := wit_cell64_det ⟨_, by fperm hmEnvFull⟩ ⟨_, by fperm hm3⟩
  subst esA; subst capA; subst lenA; subst tombA; subst qiA; subst tlA; subst verA; subst upGA
  have hslRel : slA = slots.map (fun s => ⟨s.name, s.hash, s.cinfo, s.state⟩) ∧
      (if cap = 0#64 then emp else lkEnvEntriesMem es slA) =
      (if cap = 0#64 then emp else lkEnvSlots es slots) := by
    rcases hCap with ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, hsl16, _, _, _, _, _⟩
    · exact ⟨List.eq_nil_of_length_eq_zero hslA, rfl⟩
    · rw [ite_eq_right (by decide)] at hmEnvFull hm3 ⊢
      exact wit_entries_slots_det (hslA.trans hsl16.symm) (by fperm hmEnvFull) (by fperm hm3)
  have hSndS : ∀ ent ∈ slots, (ent.state &&& 3#64) = 1#64 →
      ∃ nm ci, LiveNameIn H' ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H' ent.cinfo ci ∧ ci.name = nm ∧ lkenv'.find? nm = some ci := fun ent hmE hu =>
    hSndA ⟨ent.name, ent.hash, ent.cinfo, ent.state⟩
      (hslRel.1 ▸ List.mem_map_of_mem hmE) hu
  have hCmpS : ∀ nm ci, lkenv'.find? nm = some ci →
      ∃ ent ∈ slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H' ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H' ent.cinfo ci := by
    intro nm ci hf
    obtain ⟨e, heM, hu, h1, h2, h3⟩ := hCmpA nm ci hf
    rw [hslRel.1, List.mem_map] at heM
    obtain ⟨s, hsM, rfl⟩ := heM
    exact ⟨s, hsM, hu, h1, h2, h3⟩
  have hDel0 : LkDelStackIdleMem witRm0 live ∅ :=
    ⟨rfl, fun _ => ⟨rfl, emp_iff.mpr rfl⟩, fun h => by cases h⟩
  have hCoreEnv : (SfEnvLiveCoreAt witRt H' (witSlot 0) lkenv' es cap len 0#64 ver 0#64 0#32 0#32
      slots ⋆ Eq mTail) m3 := by
    have hPack : ((MultiHeapInv witRt regs live ⋆ lkRtMetaMem witRt witRm0 ⋆
        lkHeapObjsMem H' addrsA ⋆ LkDelStackIdleMem witRm0 live ⋆
        (lkEnvFullMem (witSlot 0) es cap len 0#64 0#32 0#32 ver 0#64 0#64 ⋆
         if cap = 0#64 then emp
         else lkEnvSlots es slots ⋆
              region (es + BitVec.ofNat 64 (cap.toNat * 32))
                (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆ Eq mTail) m3 := by
      have hBase : (emp ⋆ ((MultiHeapInv witRt regs live ⋆ lkRtMetaMem witRt witRm0 ⋆
          lkHeapObjsMem H' addrsA) ⋆
          (lkEnvFullMem (witSlot 0) es cap len 0#64 0#32 0#32 ver 0#64 0#64 ⋆
           (if cap = 0#64 then emp else lkEnvSlots es slots)) ⋆ Eq mTail)) m3 := by
        rw [emp_sep]
        have hmEnvSlot : (lkEnvFullMem (witSlot 0) es cap len 0#64 0#32 0#32 ver 0#64 0#64 ⋆
            (if cap = 0#64 then emp else lkEnvSlots es slots)) mEnv := by
          rw [← hslRel.2]; unfold lkEnvFullMem lkEnvStructMem; unfold lkEnvStructMem at hmEnvA
          fperm hmEnvA
        have t : ((MultiHeapInv witRt regs live ⋆ lkRtMetaMem witRt witRm0 ⋆
            lkHeapObjsMem H' addrsA) ⋆
            ((lkEnvFullMem (witSlot 0) es cap len 0#64 0#32 0#32 ver 0#64 0#64 ⋆
              (if cap = 0#64 then emp else lkEnvSlots es slots)) ⋆ Eq mTail)) m3 :=
          sep_iff.mpr ⟨mCore, mRest1, hu1, hd1, hmCoreWitRm,
            sep_iff.mpr ⟨mEnv, mTail, hu2, hd2, hmEnvSlot, rfl⟩⟩
        fperm t
      have hD := sep_mono (P' := LkDelStackIdleMem witRm0 live)
        (fun _ he => by rw [emp_iff] at he; subst he; exact hDel0) hBase
      rcases hCap with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _, _, _, _, _⟩
      · simp only [↓reduceIte] at hD ⊢; fperm hD
      · rw [ite_eq_right (by decide : (16#64 : BitVec 64) ≠ 0#64)] at hD ⊢
        rw [show allocCap ((16#64 : BitVec 64).toNat * 32) - (16#64 : BitVec 64).toNat * 32 = 0
          by decide, wit_region_zero_eq_emp, sep_emp]; fperm hD
    refine sep_mono (P' := SfEnvLiveCoreAt witRt H' (witSlot 0) lkenv' es cap len 0#64 ver 0#64
      0#32 0#32 slots) (fun _ hc => ?_) hPack
    rcases hCap with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, hes0, hsl16, _, hlvEs, hcnt, hpwf, hUnu⟩
    · exact ⟨regs, live, witRm0, addrsA, hndA, hdomA, hwfA, hneE, hqiA, htlA, rfl,
        fun _ => ⟨rfl, rfl⟩, fun h => absurd rfl h, rfl, lkEnvProbeWf_nil, hSndS, hCmpS,
        (fun _ hm => by cases hm), hc⟩
    · exact ⟨regs, live, witRm0, addrsA, hndA, hdomA, hwfA, hneE, hqiA, htlA, hsl16,
        fun h => absurd h (by decide),
        fun _ => ⟨hes0, by decide, by decide, by decide, by decide, hlvEs⟩,
        hcnt, hpwf, hSndS, hCmpS, hUnu, hc⟩
  refine ⟨F0, ?_⟩
  have hFin : (SfEnvLiveCore witRt H' (witSlot 0) lkenv' ⋆
      (lkAddDeclTcOpsMem opsRaw p1 p2 p3 p4 p5 ctx' 0#32 0#32 ⋆ Frame ⋆ F0)) m3 :=
    sep_mono_r (fun _ h => h ▸ hTail)
      (sep_mono (P' := SfEnvLiveCore witRt H' (witSlot 0) lkenv')
        (fun _ hs => ⟨es, cap, len, 0#64, ver, 0#64, 0#32, 0#32, slots, hs⟩) hCoreEnv)
  fperm hFin

theorem wit_inc_step {H : LkHeapMap} {p : BitVec 64} {o : LkHeapObj}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hp : H p = some o) (hrc : o.hdr.rc ≠ 0#32) (hlt : o.hdr.rc.toNat < 2 ^ 30)
    (hdom : ∀ q, (∃ ox, H q = some ox) ↔ q ∈ witAddrsH)
    (hns : isTaggedScalar p = false) (hp0 : p ≠ 0#64)
    (hm : (lkHeapObjsMem H witAddrsH ⋆ R) m)
    (hQ : ∀ m',
      let H' := H.insert p { o with hdr := lkIncRcN o.hdr 1 }
      LkHeapLe H H' →
      (∀ q, (∃ ox, H' q = some ox) ↔ q ∈ witAddrsH) →
      (lkHeapObjsMem H' witAddrsH ⋆ R) m' → Q () m') :
    lkIncSpec (p, ()) m Q (fun _ _ _ _ => False) := by
  have hmem : p ∈ witAddrsH := (hdom p).mp ⟨o, hp⟩
  have hPull : ∀ (xs : List (BitVec 64)), xs.Nodup → p ∈ xs →
      ∃ R0 : Mem 64 → Prop,
        (∀ m', (o.atPtr p ⋆ R0) m' ↔ (lkHeapObjsMem H xs ⋆ R) m') ∧
        (∀ m', ({ o with hdr := lkIncRcN o.hdr 1 }.atPtr p ⋆ R0) m' →
          (lkHeapObjsMem (H.insert p { o with hdr := lkIncRcN o.hdr 1 }) xs ⋆ R) m') := by
    intro xs; induction xs with
    | nil => intro _ hm0; cases hm0
    | cons a tl ih =>
      intro hnd hmx; obtain ⟨hnot, hndTl⟩ := List.nodup_cons.mp hnd
      have hUnch : ∀ (ys : List (BitVec 64)), p ∉ ys →
          lkHeapObjsMem (H.insert p { o with hdr := lkIncRcN o.hdr 1 }) ys =
          lkHeapObjsMem H ys := by
        intro ys hny; induction ys with
        | nil => rfl
        | cons y yt ihy =>
          have hne : y ≠ p := fun h => hny (h ▸ List.mem_cons_self)
          funext mx; simp only [lkHeapObjsMem, LkHeapMap.insert, ite_eq_right hne,
            ihy (fun hy => hny (List.mem_cons_of_mem _ hy))]
      rcases List.mem_cons.mp hmx with rfl | htl
      · refine ⟨lkHeapObjsMem H tl ⋆ R, fun mx => ?_, fun mx hmx => ?_⟩
        · simp only [lkHeapObjsMem, hp]; constructor <;> (intro h; fperm h)
        · simp only [lkHeapObjsMem, LkHeapMap.insert, ↓reduceIte, hUnch tl hnot]; fperm hmx
      · obtain ⟨R0, hiff, hupd⟩ := ih hndTl htl
        have hne : a ≠ p := fun h => hnot (h ▸ htl)
        cases ha : H a with
        | none =>
          refine ⟨fun _ => False, fun mx => ?_, fun mx hmx => ?_⟩
          · constructor
            · intro h; obtain ⟨_, _, _, _, _, hF⟩ := sep_iff.mp h; exact False.elim hF
            · intro h; simp only [lkHeapObjsMem, ha] at h
              obtain ⟨_, _, _, _, h1, _⟩ := sep_iff.mp h
              obtain ⟨_, _, _, _, h2, _⟩ := sep_iff.mp h1; exact False.elim h2
          · obtain ⟨_, _, _, _, _, hF⟩ := sep_iff.mp hmx; exact False.elim hF
        | some oa =>
          refine ⟨oa.atPtr a ⋆ R0, fun mx => ?_, fun mx hmx => ?_⟩
          · simp only [lkHeapObjsMem, ha]; constructor
            · intro h; have h1 : (oa.atPtr a ⋆ (o.atPtr p ⋆ R0)) mx := by fperm h
              have h2 : (oa.atPtr a ⋆ (lkHeapObjsMem H tl ⋆ R)) mx :=
                sep_mono_r (Q' := lkHeapObjsMem H tl ⋆ R) (fun _ hx => (hiff _).mp hx) h1
              fperm h2
            · intro h; have h1 : (oa.atPtr a ⋆ (lkHeapObjsMem H tl ⋆ R)) mx := by fperm h
              have h2 : (oa.atPtr a ⋆ (o.atPtr p ⋆ R0)) mx :=
                sep_mono_r (Q' := o.atPtr p ⋆ R0) (fun _ hx => (hiff _).mpr hx) h1
              fperm h2
          · simp only [lkHeapObjsMem, LkHeapMap.insert, ite_eq_right hne, ha]
            have h1 : (oa.atPtr a ⋆ ({ o with hdr := lkIncRcN o.hdr 1 }.atPtr p ⋆ R0)) mx := by
              fperm hmx
            have h2 : (oa.atPtr a ⋆ (lkHeapObjsMem
                (H.insert p { o with hdr := lkIncRcN o.hdr 1 }) tl ⋆ R)) mx :=
              sep_mono_r (Q' :=
                lkHeapObjsMem (H.insert p { o with hdr := lkIncRcN o.hdr 1 }) tl ⋆ R)
                (fun _ hx => hupd _ hx) h1
            fperm h2
  obtain ⟨R0, hiff, hupd⟩ := hPull witAddrsH witAddrsH_nodup hmem
  have hm0 : (o.atPtr p ⋆ R0) m := (hiff m).mpr hm
  dsimp only [lkIncSpec]
  rw [ite_eq_right (by rintro (rfl | h); exact hp0 rfl; rw [hns] at h; cases h)]
  refine ⟨o.hdr, o.pay.atPtr p o.cap ⋆ R0, by dsimp only [LkHeapObj.atPtr] at hm0; fperm hm0,
    fun m' hm' => ?_⟩
  let H' := H.insert p { o with hdr := lkIncRcN o.hdr 1 }
  have hLe : LkHeapLe H H' := by
    intro q oq _ hq; by_cases hqp : q = p
    · subst hqp; rw [hp] at hq; injection hq with hEq; subst hEq
      have hF : (lkIncRcN o.hdr 1).tag = o.hdr.tag ∧ (lkIncRcN o.hdr 1).other = o.hdr.other ∧
          (lkIncRcN o.hdr 1).csSz = o.hdr.csSz := by
        unfold lkIncRcN; rw [ite_eq_right (by rintro (h | h); cases h; exact hrc h),
          ite_eq_left (by omega), ite_eq_left (by omega)]; exact ⟨rfl, rfl, rfl⟩
      exact ⟨{ o with hdr := lkIncRcN o.hdr 1 }, (by simp [H', LkHeapMap.insert]),
        rfl, hF.1, hF.2.1, hF.2.2⟩
    · exact ⟨oq, (by simp [H', LkHeapMap.insert, hqp, hq]), rfl, rfl, rfl, rfl⟩
  have hdom' : ∀ q, (∃ ox, H' q = some ox) ↔ q ∈ witAddrsH := by
    intro q; by_cases hqp : q = p
    · subst hqp; exact ⟨fun _ => hmem,
        fun _ => ⟨{ o with hdr := lkIncRcN o.hdr 1 }, by simp [H', LkHeapMap.insert]⟩⟩
    · simp only [H', LkHeapMap.insert, ite_eq_right hqp]; exact hdom q
  exact hQ m' hLe hdom' (hupd m' (by dsimp only [LkHeapObj.atPtr]; fperm hm'))

theorem wit_findSlot_none {slots : List LkEnvSlot} {kns : Nat → Option LkName}
    {seen : List LkName} {h : BitVec 64} {qnm : LkName} {mask : BitVec 64}
    (hSeen : ∀ i (hi : i < slots.length), (slots[i].state &&& 3#64) = 1#64 →
      ∃ nm ∈ seen, kns i = some nm)
    (hFresh : qnm ∉ seen) :
    ∀ (fuel : Nat) (idx : BitVec 64), lkEnvFindSlot slots kns h qnm mask idx fuel = none
  | 0, _ => rfl
  | fuel + 1, idx => by
    unfold lkEnvFindSlot
    cases hget : slots[idx.toNat]? with
    | none => rfl
    | some s =>
      dsimp only
      by_cases h0 : (s.state &&& 3#64) = 0#64
      · rw [ite_eq_left h0]
      rw [ite_eq_right h0]
      have hne : ¬ ((s.state &&& 3#64) = 1#64 ∧ s.hash = h ∧ kns idx.toNat = some qnm) := by
        rintro ⟨hu, _, hk⟩
        have hlt : idx.toNat < slots.length := by
          cases Decidable.em (idx.toNat < slots.length) with
          | inl h => exact h
          | inr h => rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hget; cases hget
        rw [List.getElem?_eq_getElem hlt] at hget; injection hget with hs; subst hs
        obtain ⟨nm, hmem, hkn⟩ := hSeen idx.toNat hlt hu
        rw [hkn] at hk; injection hk with hEq; subst hEq; exact hFresh hmem
      rw [ite_eq_right hne]
      exact wit_findSlot_none hSeen hFresh fuel ((idx + 1#64) &&& mask)

theorem wit_findInsertSlot_noTomb {slots : List LkEnvSlot} {mask cap : BitVec 64}
    (hNoT : ∀ ent ∈ slots, (ent.state &&& 3#64) ≠ 2#64) :
    ∀ (fuel : Nat) (idx dst : BitVec 64) (rt : Bool),
      lkEnvFindInsertSlot slots mask idx cap cap fuel = some (dst, rt) → rt = false
  | 0, _, _, _, h => by
    dsimp only [lkEnvFindInsertSlot] at h; rw [ite_eq_right (Nat.lt_irrefl _)] at h; cases h
  | fuel + 1, idx, dst, rt, h => by
    dsimp only [lkEnvFindInsertSlot] at h
    cases hget : slots[idx.toNat]? with
    | none => simp only [hget] at h; cases h
    | some s =>
      simp only [hget] at h
      by_cases h0 : (s.state &&& 3#64) = 0#64
      · rw [ite_eq_left h0, ite_eq_right (Nat.lt_irrefl _)] at h
        injection h with hP; injection hP with _ hrt; exact hrt.symm
      · rw [ite_eq_right h0] at h
        rw [ite_eq_right (fun hx => hNoT s (List.mem_of_getElem? hget) hx.1)] at h
        exact wit_findInsertSlot_noTomb hNoT fuel ((idx + 1#64) &&& mask) dst rt h

theorem wit_slots_meta_of_env {H : LkHeapMap} {slots : List LkEnvSlot}
    {seen : List LkName} {m : Mem 64}
    (hinv : LkLiveHeapInv witRt H m)
    (hMpzB : LkHeapMpzBounded H)
    (hUsed : ∀ ent ∈ slots, (ent.state &&& 3#64) = 1#64 →
      ∃ nm, LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧ nm ∈ seen) :
    ∃ kns : Nat → Option LkName,
      LkEnvSlotsMeta m slots kns ∧
      (∀ i (hi : i < slots.length), (slots[i].state &&& 3#64) = 1#64 →
        ∃ nm ∈ seen, kns i = some nm) := by
  classical
  let kns : Nat → Option LkName := fun i =>
    if h : i < slots.length then
      if hu : (slots[i]'h).state &&& 3#64 = 1#64 then
        some (Classical.choose (hUsed (slots[i]'h) (List.getElem_mem h) hu))
      else none
    else none
  refine ⟨kns, fun i hi hu => ?_, fun i hi hu => ?_⟩
  · let nm := Classical.choose (hUsed (slots[i]'hi) (List.getElem_mem hi) hu)
    have hSpec := Classical.choose_spec (hUsed (slots[i]'hi) (List.getElem_mem hi) hu)
    have hUp : UpNameAt m (slots[i]'hi).name nm := liveNameIn_to_upNameAt hinv hMpzB hSpec.1
    have hne : (slots[i]'hi).name ≠ 0#64 := by
      have hR : LiveNameIn H (slots[i]'hi).name nm := hSpec.1
      cases hnm : nm with
      | anonymous => rw [hnm] at hR; change (slots[i]'hi).name = 1#64 at hR; rw [hR]; decide
      | str _ _ => rw [hnm] at hR; rcases hR with ⟨_, _, hc1, _, _⟩; exact hc1.1
      | num _ _ => rw [hnm] at hR; rcases hR with ⟨_, _, hc1, _, _⟩; exact hc1.1
    exact ⟨nm, by simp only [kns, dite_eq_left hi, dite_eq_left hu]; rfl, hne, hUp⟩
  · let nm := Classical.choose (hUsed (slots[i]'hi) (List.getElem_mem hi) hu)
    have hSpec := Classical.choose_spec (hUsed (slots[i]'hi) (List.getElem_mem hi) hu)
    exact ⟨nm, hSpec.2.2, by simp only [kns, dite_eq_left hi, dite_eq_left hu]; rfl⟩

theorem wit_mpzBounded_of_wf {H : LkHeapMap}
    (hNoMpz : ∀ p o, H p = some o → o.pay.Wf o.hdr o.cap ∧ o.pay.mpzBuf? = none) :
    LkHeapMpzBounded H := by
  intro p o mpA mpS mpD ls lc hp hpay
  obtain ⟨hwf, hbuf⟩ := hNoMpz p o hp
  rw [hpay] at hwf hbuf
  dsimp only [LkObjPayload.mpzBuf?] at hbuf
  by_cases hmd : mpD = 0#64
  · obtain ⟨hl, _⟩ := hwf.2.2.2.1 hmd; rw [hl]; unfold lkMaxMpzLimbs; decide
  · rw [ite_eq_right hmd] at hbuf; cases hbuf

@[expose] def witExprTag : LkExpr → Nat
  | .bvar _ => 0 | .fvar _ => 1 | .mvar _ => 2 | .sort _ => 3 | .const _ _ => 4
  | .app _ _ => 5 | .lam _ _ _ _ => 6 | .forallE _ _ _ _ => 7 | .letE _ _ _ _ _ => 8
  | .lit _ => 9 | .mdata _ _ => 10 | .proj _ _ _ => 11

theorem wit_checkExpr_step {H : LkHeapMap} {regs : List RegionEntry} {live : AllocMap}
    {ex : LkExpr} {ep : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    {errQ : BitVec 32 → Mem 64 → Prop} {K : Mem 64 → Prop}
    (hinv : LkLiveHeapInv witRt H m) (he : LiveExprIn H ep ex)
    (hm : (MultiHeapInv witRt regs live ⋆ R) m)
    (hnoMVar : lkDataHasExprMVar ex.data = false ∧ lkDataHasLevelMVar ex.data = false ∧
      lkDataHasFVar ex.data = false ∧ lkDataLooseBVarRange ex.data = 0)
    (hTagOk : witExprTag ex ≠ 0 ∧ witExprTag ex ≠ 1 ∧ witExprTag ex ≠ 2 ∧ witExprTag ex ≤ 11)
    (hErr : ∀ e rg1 m1, e ≠ 0#32 → SameRegionsGeom regs rg1 →
      (MultiHeapInv witRt rg1 live ⋆ R) m1 → errQ e m1)
    (hK : ∀ rg1 m1, SameRegionsGeom regs rg1 → (MultiHeapInv witRt rg1 live ⋆ R) m1 →
      LkLiveHeapInv witRt H m1 → K m1) :
    lkCps sfExprCheckStructuralGenSpec (witRt, ep, ()) (fun (e3s, ()) =>
      lkExpVoidCps lkExpectOkRcSpec (witRt, e3s, ()) errQ
      (lkCps lkCheckNoMVarNoFVarSpec (ep, ()) (fun (e3, ()) =>
      lkExpVoidCps lkExpectOkRcSpec (witRt, e3, ()) errQ
      (lkCps lkCheckNoLooseBVarsSpec (ep, ()) (fun (e4, ()) =>
      lkExpVoidCps lkExpectOkRcSpec (witRt, e4, ()) errQ K))))) m := by
  obtain ⟨mMh, mR, hu, hd, hMh, hR⟩ := sep_iff.mp hm
  have hFr : SfLiveHeapInFrame witRt H live mR :=
    sfLiveHeapInFrame_of_inv hinv (sep_iff.mpr ⟨mMh, mR, hu, hd, hMh, rfl⟩)
  refine ⟨by decide, H, ex, regs, live, mR, hinv, he, sep_iff.mpr ⟨mMh, mR, hu, hd, hMh, rfl⟩,
    fun rc rg1 m1 hg1 hm1 => ?_⟩
  have hm1R : (MultiHeapInv witRt rg1 live ⋆ R) m1 := sep_mono_r (fun _ h => h ▸ hR) hm1
  dsimp only [lkExpVoidCps, lkExpectOkRcSpec, lkCps]
  by_cases hrc : rc ≠ 0#32
  · rw [ite_eq_left hrc]; exact hErr rc rg1 m1 hrc hg1 hm1R
  rw [ite_eq_right hrc]; simp only [Bool.true_eq_false, ↓reduceIte]
  have hinv1 : LkLiveHeapInv witRt H m1 :=
    sfLiveHeapInFrame_to_inv hFr (fun _ _ h => h) (Extra := emp) (by simpa [sep_emp] using hm1)
  obtain ⟨hep0, hepns, hdr, objs, sc, Re, _, htle, hoth, hcs, hsc8, hmE⟩ :=
    liveExpr_base_e hinv1 he
  have hEqOfCtor : ∀ {t : Nat} {os : List (BitVec 64)} {sb : List UInt8},
      LkTwoZoneCtor H LkPersistMap.empty ep t os sb → hdr.tag.toNat = t := fun {t os sb} hc => by
    obtain ⟨hdr', F', ht', _, _, hm'⟩ := liveCtor_sep hinv1 hc
    have c1 : (cell64 ep hdr.toWord ⋆
        (array64 (ep + 8#64) objs ⋆
         cell64 (ep + 8#64 + (hdr.other.setWidth 64 <<< 3)) ex.data ⋆ Re)) m1 := by
      have hmE' : (cell64 ep hdr.toWord ⋆ array64 (ep + 8#64) objs ⋆
          cell64 (ep + 8#64 + (hdr.other.setWidth 64 <<< 3)) ex.data ⋆ Re) m1 := hmE
      fperm hmE'
    have c2 : (cell64 ep hdr'.toWord ⋆
        (array64 (ep + 8#64) os ⋆
         bytes (ep + BitVec.ofNat 64 (8 + os.length * 8)) sb ⋆ F')) m1 := by
      have hm'' : (cell64 ep hdr'.toWord ⋆ array64 (ep + 8#64) os ⋆
          bytes (ep + BitVec.ofNat 64 (8 + os.length * 8)) sb ⋆ F') m1 := hm'
      fperm hm''
    have hw := Option.some.inj ((loadVal_cell64 c1).symm.trans (loadVal_cell64 c2))
    have hEq : hdr = hdr' := by
      have := congrArg LeanObjHdr.fromWord hw
      rwa [LeanObjHdr.fromWord_toWord, LeanObjHdr.fromWord_toWord] at this
    rw [hEq, ht']
  have htagEq : hdr.tag.toNat = witExprTag ex := by
    cases ex with
    | bvar _ => rcases he with ⟨_, hc, _⟩; exact hEqOfCtor hc
    | fvar _ => rcases he with ⟨_, hc, _⟩; exact hEqOfCtor hc
    | mvar _ => rcases he with ⟨_, hc, _⟩; exact hEqOfCtor hc
    | sort _ => rcases he with ⟨_, hc, _⟩; exact hEqOfCtor hc
    | const _ _ => rcases he with ⟨_, _, hc, _⟩; exact hEqOfCtor hc
    | app _ _ => rcases he with ⟨_, _, hc, _⟩; exact hEqOfCtor hc
    | lam _ _ _ _ => rcases he with ⟨_, _, _, hc, _⟩; exact hEqOfCtor hc
    | forallE _ _ _ _ => rcases he with ⟨_, _, _, hc, _⟩; exact hEqOfCtor hc
    | letE _ _ _ _ _ => rcases he with ⟨_, _, _, _, hc, _⟩; exact hEqOfCtor hc
    | lit _ => rcases he with ⟨_, hc, _⟩; exact hEqOfCtor hc
    | mdata _ _ => rcases he with ⟨_, _, hc, _⟩; exact hEqOfCtor hc
    | proj _ _ _ => rcases he with ⟨_, _, _, hc, _⟩; exact hEqOfCtor hc
  have htag32 : (hdr.tag.setWidth 32).toNat = witExprTag ex := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega), htagEq]
  have hne0 : hdr.tag.setWidth 32 ≠ 0#32 := fun h => hTagOk.1 (by
    have := congrArg BitVec.toNat h; rw [htag32] at this; exact this)
  have hne1 : hdr.tag.setWidth 32 ≠ 1#32 := fun h => hTagOk.2.1 (by
    have := congrArg BitVec.toNat h; rw [htag32] at this; exact this)
  have hne2 : hdr.tag.setWidth 32 ≠ 2#32 := fun h => hTagOk.2.2.1 (by
    have := congrArg BitVec.toNat h; rw [htag32] at this; exact this)
  have hnlt : ¬ ((11#32 : BitVec 32).ult (hdr.tag.setWidth 32) = true) := by
    rw [BitVec.ult]; simp only [decide_eq_true_eq, htag32]
    have := hTagOk.2.2.2; show ¬ (11 < witExprTag ex); omega
  have hcsOk : ¬ (hdr.csSz.toNat < 16 + hdr.other.toNat * 8) := by omega
  dsimp only [lkCheckNoMVarNoFVarSpec]
  rw [ite_eq_right (by rintro (rfl | h); exact hep0 rfl; rw [hepns] at h; cases h)]
  refine ⟨hdr, _, by fperm hmE, ?_⟩
  rw [ite_eq_right hne2, ite_eq_right hnlt, ite_eq_right hcsOk]
  refine ⟨ex.data, _, by fperm hmE, ?_⟩
  rw [hnoMVar.1, hnoMVar.2.1, decide_eq_false hne1, hnoMVar.2.2.1]
  simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  dsimp only [lkExpVoidCps, lkExpectOkRcSpec, lkCps]
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, Bool.true_eq_false]
  dsimp only [lkCheckNoLooseBVarsSpec]
  rw [ite_eq_right (by rintro (rfl | h); exact hep0 rfl; rw [hepns] at h; cases h)]
  refine ⟨hdr, _, by fperm hmE, ?_⟩
  rw [ite_eq_right (by rintro (h | h); exact hne0 h; exact hnlt h), ite_eq_right hcsOk]
  refine ⟨ex.data, _, by fperm hmE, ?_⟩
  rw [hnoMVar.2.2.2]
  simp only [ne_eq, not_true_eq_false, ↓reduceIte]
  dsimp only [lkExpVoidCps, lkExpectOkRcSpec, lkCps]
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, Bool.true_eq_false]
  exact hK rg1 m1 hg1 hm1R hinv1

end

#assert_std3 witNmA
#assert_std3 witNmD
#assert_std3 witNmT
#assert_std3 witNmX
#assert_std3 witNmI
#assert_std3 witExProp
#assert_std3 witExBvar0
#assert_std3 witExConstA
#assert_std3 witExConstD
#assert_std3 witExForall
#assert_std3 witExLam
#assert_std3 witExApp
#assert_std3 witAxVal
#assert_std3 witDefVal
#assert_std3 witThmVal
#assert_std3 witIndTy
#assert_std3 witDeclAx
#assert_std3 witDeclDef
#assert_std3 witDeclThm
#assert_std3 witDeclInd
#assert_std3 witStream3
#assert_std3 witChkFn
#assert_std3 witEsFn
#assert_std3 witIpFn
#assert_std3 witDeFn
#assert_std3 witAiFn
#assert_std3 witMvCb
#assert_std3 witExCb
#assert_std3 witRo
#assert_std3 witPsi
#assert_std3 witBase
#assert_std3 witPoolCap
#assert_std3 witDataBase
#assert_std3 witDataEnd
#assert_std3 witRt
#assert_std3 witSt
#assert_std3 witDeclsPtr
#assert_std3 witSlot
#assert_std3 witSlot_toNat
#assert_std3 witPm0
#assert_std3 witHdr
#assert_std3 witHeapState
#assert_std3 witLive
#assert_std3 witReg0
#assert_std3 witMhState
#assert_std3 witRm0
#assert_std3 witMkCtor
#assert_std3 witMkStr
#assert_std3 witObjOfIdx
#assert_std3 witH0
#assert_std3 witAddrsH
#assert_std3 witH0_slot
#assert_std3 witH0_some_idx
#assert_std3 witAddrsH_nodup
#assert_std3 wit_region_zero_eq_emp
#assert_std3 witH0_wf_and_objs
#assert_std3 witH0_realizes_all
#assert_std3 WitEnvState
#assert_std3 witEnvState_liveHeapCore
#assert_std3 wit_m0_exists
#assert_std3 wit_region40_to_ctx
#assert_std3 wit_region56_to_ops
#assert_std3 wit_stepWfAt
#assert_std3 wit_inc_step
#assert_std3 wit_findSlot_none
#assert_std3 wit_findInsertSlot_noTomb
#assert_std3 wit_slots_meta_of_env
#assert_std3 wit_mpzBounded_of_wf
#assert_std3 witExprTag
#assert_std3 wit_checkExpr_step

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpWitnessBase
