/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpDet
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpTable
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotDrop
public import LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridgeCore
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Concrete `CValHeapFaithful` & Core Heap Transitions (`UnivAddDeclCoreWpEnv`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `<= std3`, `#assert_std3` on
100% of public declarations, `0` `sorry`, `0` `maxHeartbeats`) instantiation of `CValHeapFaithful`
directly on `UnivAddDeclOwned.sfOpsLkHeapDenFramedWf`:

- **ZERO `StickyHeap` / `StickySubPinned`**: supports normal ST refcounts (`rc = 1`, `rc ≥ 2`) and
  genuine freeing `rc = 1` temporary drops via `OwnedDropChain.freeTemp` +
  `UnivAddDeclCoreWpQuotDrop.sfEnvLiveCoreAt_drop_free_step`.
- **ZERO `IntervalNotInLive`**: `opsPtr`, `envPtr`, `ctx_raw`, `st_raw`, `decls` may all live in
  `rt->mh` via `ExtFrame` + `KeepMetaOnFrame`.
- **One-way real-C0-realizable `AddDeclCoreExtCompat`**: `struct_faithful` uses one-way
  `hExt.struct_preserves` (no mock `lkExprCheckStructuralSpec`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpEnv

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnvMut
open LeanQbe.T.Examples.LeanKernel.Env.Std3CleanCacheWp
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp2
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclOwned
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpDet
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpTable
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotPin
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotDrop

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAddDeclCoreWpEnv leaked arch imports: {arch.toList}"

private theorem sep_here {P : Mem 64 → Prop} {m : Mem 64} (h : P m) : ∃ F, (P ⋆ F) m :=
  ⟨emp, by rwa [sep_emp]⟩

private theorem sep_in_l {A B P : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B) m) (k : ∀ {m'}, A m' → ∃ F, (P ⋆ F) m') : ∃ F, (P ⋆ F) m := by
  obtain ⟨m1, m2, hu, hd, hA, _⟩ := sep_iff.mp h
  obtain ⟨F, hF⟩ := k hA
  have t : ((P ⋆ F) ⋆ Eq m2) m := sep_iff.mpr ⟨m1, m2, hu, hd, hF, rfl⟩
  rw [sep_assoc] at t; exact ⟨F ⋆ Eq m2, t⟩

private theorem sep_in_r {A B P : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B) m) (k : ∀ {m'}, B m' → ∃ F, (P ⋆ F) m') : ∃ F, (P ⋆ F) m :=
  sep_in_l (sep_comm A B ▸ h) k

local syntax "sep_pick " ident : tactic
local macro_rules
  | `(tactic| sep_pick $h) =>
    `(tactic| first
      | exact sep_here $h
      | (refine sep_in_r $h fun $h => ?_; sep_pick $h)
      | (refine sep_in_l $h fun $h => ?_; sep_pick $h))

private theorem slabStride_mod16 (n : Nat) : slabStride n % 16 = 0 := by
  unfold slabStride; split <;> rfl

private theorem allocHeapInv_live_mod16 {h base q : BitVec 64} {cap c : Nat}
    {live : AllocMap} {m : Mem 64} (hh16 : h.toNat % 16 = 0)
    (hinv : AllocHeapInv h base cap live m) (hlv : live q = some c) :
    q.toNat % 16 = 0 := by
  rcases hinv with ⟨st, hwf, rfl, _⟩
  have hlay := hwf.1.1
  have hdb : st.dataBase = h + BitVec.ofNat 64 (heapBytes + metaBytes * st.numPages) := by
    dsimp only [HeapState.dataBase]; exact hlay.2.2.2.2.2.2.2.2.2.2.2.1
  have hdb16 : st.dataBase.toNat % 16 = 0 := by
    rw [hdb, BitVec.toNat_add, BitVec.toNat_ofNat]
    have hm16 : (heapBytes + metaBytes * st.numPages) % 16 = 0 := by
      simp only [heapBytes, metaBytes]; omega
    omega
  dsimp only [HeapState.liveAt] at hlv
  by_cases hrange : st.dataBase.toNat ≤ q.toNat ∧ q.toNat < st.dataEnd.toNat
  · rw [ite_eq_left hrange] at hlv
    cases hpm : st.pages[(q.toNat - st.dataBase.toNat) >>> pageShift]? with
    | none => rw [hpm] at hlv; cases hlv
    | some pm =>
      rw [hpm] at hlv
      let off := q.toNat - st.dataBase.toNat
      let po := off &&& pageMask
      have hpoMod : po = off % 4096 := by
        dsimp only [po, pageMask]; exact Nat.and_two_pow_sub_one_eq_mod off 12
      change (if pm.state = pageLarge ∧ po = 0 then some (pm.run_pages.toNat * pageSize)
        else if pm.state = pageSlab then
          if po % slabStride pm.sc_or_ord.toNat = 0 ∧
             po / slabStride pm.sc_or_ord.toNat < slabCount pm.sc_or_ord.toNat ∧
             (!pm.isSlotFree (po / slabStride pm.sc_or_ord.toNat)) = true then
            some (slabStride pm.sc_or_ord.toNat)
          else none
        else none) = some c at hlv
      by_cases hlg : pm.state = pageLarge ∧ po = 0
      · have hpo0 : off % 4096 = 0 := hpoMod ▸ hlg.2
        have hoff : q.toNat = st.dataBase.toNat + off := by dsimp only [off]; omega
        omega
      · rw [ite_eq_right hlg] at hlv
        by_cases hslab : pm.state = pageSlab
        · rw [ite_eq_left hslab] at hlv
          by_cases hsl : po % slabStride pm.sc_or_ord.toNat = 0 ∧
              po / slabStride pm.sc_or_ord.toNat < slabCount pm.sc_or_ord.toNat ∧
              (!pm.isSlotFree (po / slabStride pm.sc_or_ord.toNat)) = true
          · have hst16 := slabStride_mod16 pm.sc_or_ord.toNat
            have hpo16 : po % 16 = 0 :=
              Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hst16)
                (Nat.dvd_of_mod_eq_zero hsl.1))
            have hoff : q.toNat = st.dataBase.toNat + off := by dsimp only [off]; omega
            omega
          · rw [ite_eq_right hsl] at hlv; cases hlv
        · rw [ite_eq_right hslab] at hlv; cases hlv
  · rw [ite_eq_right hrange] at hlv; cases hlv

private theorem regionsMem_live_mod16 :
    ∀ {regs : List RegionEntry} {q : BitVec 64} {c : Nat} {m : Mem 64},
      (∀ r ∈ regs, r.h.toNat % 16 = 0) →
      regionsMem regs m → multiLive regs q = some c → q.toNat % 16 = 0
  | [], _, _, _, _, _, hlv => by cases hlv
  | r :: rs, q, c, m, hall, hrm, hlv => by
    obtain ⟨m1, m2, _, _, h1, h2⟩ := sep_iff.mp hrm
    dsimp only [multiLive] at hlv
    cases hr : r.live q with
    | some c0 => exact allocHeapInv_live_mod16 (hall r List.mem_cons_self) h1 hr
    | none =>
      rw [hr] at hlv
      exact regionsMem_live_mod16 (fun r' hr' => hall r' (List.mem_cons_of_mem _ hr')) h2 hlv

private theorem lkAddDeclTcOpsMem_split_err_env (ops : BitVec 64) (addrs : LkTcCallbackAddrs)
    (errBuf pad : BitVec 32) :
    lkAddDeclTcOpsMem ops addrs.checkFn addrs.ensureSortFn addrs.isPropFn addrs.isDefEqFn
      addrs.addIndFn addrs.tcCtx errBuf pad =
    ((cell64 ops addrs.checkFn ⋆ cell64 (ops + 8#64) addrs.ensureSortFn ⋆
      cell64 (ops + 16#64) addrs.isPropFn ⋆ cell64 (ops + 24#64) addrs.isDefEqFn ⋆
      cell64 (ops + 32#64) addrs.addIndFn ⋆ cell64 (ops + 40#64) addrs.tcCtx ⋆
      cell (t := i32) (ops + 52#64) pad) ⋆ cell (t := i32) (ops + 48#64) errBuf) := by
  dsimp only [lkAddDeclTcOpsMem]
  rw [sep_assoc _ (cell (t := i32) (ops + 48#64) errBuf),
    sep_comm (cell (t := i32) (ops + 48#64) errBuf), ← sep_assoc]

private theorem lkEnvSlots_getElem_cells :
    ∀ (slots : List LkEnvSlot) (base : BitVec 64) (F : Mem 64 → Prop) (m : Mem 64),
      (lkEnvSlots base slots ⋆ F) m →
      ∀ (i : Nat) (hi : i < slots.length),
        let p := base + BitVec.ofNat 64 (i * 32)
        UpCell64 m p slots[i].name ∧ UpCell64 m (p + 8#64) slots[i].hash ∧
        UpCell64 m (p + 16#64) slots[i].cinfo ∧ UpCell64 m (p + 24#64) slots[i].state
  | [], _, _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | s :: ss, base, F, m, hm, i, hi => by
    dsimp only [lkEnvSlots] at hm; rw [sep_assoc] at hm
    cases i with
    | zero =>
      dsimp only [LkEnvSlot.atPtr] at hm
      simp only [Nat.zero_mul, BitVec.add_zero, List.getElem_cons_zero]
      exact ⟨by sep_pick hm, by sep_pick hm, by sep_pick hm, by sep_pick hm⟩
    | succ k =>
      rw [sep_comm (s.atPtr base), sep_assoc] at hm
      have ih := lkEnvSlots_getElem_cells ss (base + 32#64) (F ⋆ s.atPtr base) m hm k
        (Nat.lt_of_succ_lt_succ hi)
      have haddr : base + 32#64 + BitVec.ofNat 64 (k * 32) =
          base + BitVec.ofNat 64 ((k + 1) * 32) := by
        rw [BitVec.add_assoc, show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl,
          ← BitVec.ofNat_add]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat]; omega
      simpa [haddr] using ih

private theorem lkEnvSlots_det {base : BitVec 64} {s1 s2 : List LkEnvSlot}
    {F1 F2 : Mem 64 → Prop} {m : Mem 64} (hlen : s1.length = s2.length)
    (h1 : (lkEnvSlots base s1 ⋆ F1) m) (h2 : (lkEnvSlots base s2 ⋆ F2) m) : s1 = s2 := by
  apply List.ext_getElem hlen; intro i h1i h2i
  have g1 := lkEnvSlots_getElem_cells s1 base F1 m h1 i h1i
  have g2 := lkEnvSlots_getElem_cells s2 base F2 m h2 i h2i
  cases hs1 : s1[i] with | mk n1 h1' c1 st1 =>
  cases hs2 : s2[i] with | mk n2 h2' c2 st2 =>
  rw [hs1] at g1; rw [hs2] at g2; dsimp only at g1 g2
  rw [upCell64_det g1.1 g2.1, upCell64_det g1.2.1 g2.2.1,
    upCell64_det g1.2.2.1 g2.2.2.1, upCell64_det g1.2.2.2 g2.2.2.2]

private theorem lkRtMetaMem_isSing (rt : BitVec 64) (rm : LkRtMeta) :
    ∀ x y, lkRtMetaMem rt rm x → lkRtMetaMem rt rm y → x = y := by
  dsimp only [lkRtMetaMem]
  have eqS : ∀ (a v : BitVec 64) (x y : Mem 64), cell64 a v x → cell64 a v y → x = y :=
    fun _ _ _ _ h1 h2 => h1.symm.trans h2
  have spS : ∀ {A B : Mem 64 → Prop}, (∀ x y, A x → A y → x = y) →
      (∀ x y, B x → B y → x = y) → ∀ x y, (A ⋆ B) x → (A ⋆ B) y → x = y := by
    intro A B hA hB x y hx hy
    obtain ⟨a1, b1, hu1, _, ha1, hb1⟩ := sep_iff.mp hx
    obtain ⟨a2, b2, hu2, _, ha2, hb2⟩ := sep_iff.mp hy
    rw [← hu1, ← hu2, hA a1 a2 ha1 ha2, hB b1 b2 hb1 hb2]
  exact spS (spS (spS (spS (spS (eqS _ _) (eqS _ _)) (eqS _ _)) (eqS _ _)) (eqS _ _)) (eqS _ _)

/-- Transfer `(MultiHeapInv rt regs1 live1 ⋆ lkRtMetaMem rt rm1 ⋆ R1) m1` back to `m` whenever both
`m` and `m1` contain the same `(MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm)` inside a shared
frame `P`. -/
private theorem transfer_mh_rm_back {rt : BitVec 64} {regs regs1 : List RegionEntry}
    {live live1 : AllocMap} {rm rm1 : LkRtMeta} {P0 P1 R1 : Mem 64 → Prop} {m m1 : Mem 64}
    (hmPre : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ P0) m)
    (hmPost : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ P1) m1)
    (hM1 : (MultiHeapInv rt regs1 live1 ⋆ lkRtMetaMem rt rm1 ⋆ R1) m1) :
    regs1 = regs ∧ live1 = live ∧
    ∃ R0, (MultiHeapInv rt regs1 live1 ⋆ lkRtMetaMem rt rm1 ⋆ R0) m := by
  have hP1 : (MultiHeapInv rt regs live ⋆ (lkRtMetaMem rt rm ⋆ P1)) m1 := by
    rwa [sep_assoc] at hmPost
  have hQ1 : (MultiHeapInv rt regs1 live1 ⋆ (lkRtMetaMem rt rm1 ⋆ R1)) m1 := by
    rwa [sep_assoc] at hM1
  obtain ⟨_, hmA, _⟩ := sep_tighten_r hP1
  obtain ⟨_, hmB, _⟩ := sep_tighten_r hQ1
  obtain ⟨rfl, rfl, _⟩ := multiHeapInv_det_split hmB hmA
  have hRmIn : (lkRtMetaMem rt rm ⋆ (MultiHeapInv rt regs1 live1 ⋆ P1)) m1 := by
    have e : (MultiHeapInv rt regs1 live1 ⋆ lkRtMetaMem rt rm ⋆ P1) =
      (lkRtMetaMem rt rm ⋆ (MultiHeapInv rt regs1 live1 ⋆ P1)) := by ac_rfl
    exact e ▸ hmPost
  have hRm1In : (lkRtMetaMem rt rm1 ⋆ (MultiHeapInv rt regs1 live1 ⋆ R1)) m1 := by
    have e : (MultiHeapInv rt regs1 live1 ⋆ lkRtMetaMem rt rm1 ⋆ R1) =
      (lkRtMetaMem rt rm1 ⋆ (MultiHeapInv rt regs1 live1 ⋆ R1)) := by ac_rfl
    exact e ▸ hM1
  obtain ⟨mA, mB, huA, hdA, hA, _⟩ := sep_iff.mp hRmIn
  obtain ⟨mA1, mB1, huA1, hdA1, hA1, _⟩ := sep_iff.mp hRm1In
  have hmAeq : mA = mA1 := by
    apply Std.ExtHashMap.ext_getElem?; intro k
    by_cases hk : k ∈ mA
    · have hk1 : k ∈ mA1 := by
        rw [hasFixedDom_lkRtMetaMem rt rm1 mA1 hA1 k,
          ← hasFixedDom_lkRtMetaMem rt rm mA hA k]; exact hk
      have e1 : m1[k]? = mA[k]? := by
        have hnb : k ∉ mB := fun hb =>
          (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hdA k)
            (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hk, hb⟩)
        rw [← huA, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
          Std.ExtHashMap.getElem?_eq_none hnb]; rfl
      have e2 : m1[k]? = mA1[k]? := by
        have hnb1 : k ∉ mB1 := fun hb =>
          (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hdA1 k)
            (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hk1, hb⟩)
        rw [← huA1, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
          Std.ExtHashMap.getElem?_eq_none hnb1]; rfl
      rw [← e1, e2]
    · have hk1 : k ∉ mA1 := fun h => hk (by
        rw [hasFixedDom_lkRtMetaMem rt rm mA hA k,
          ← hasFixedDom_lkRtMetaMem rt rm1 mA1 hA1 k]; exact h)
      rw [Std.ExtHashMap.getElem?_eq_none hk, Std.ExtHashMap.getElem?_eq_none hk1]
  have hPreR : (lkRtMetaMem rt rm ⋆ (MultiHeapInv rt regs1 live1 ⋆ P0)) m := by
    have e : (MultiHeapInv rt regs1 live1 ⋆ lkRtMetaMem rt rm ⋆ P0) =
      (lkRtMetaMem rt rm ⋆ (MultiHeapInv rt regs1 live1 ⋆ P0)) := by ac_rfl
    exact e ▸ hmPre
  obtain ⟨mX, mY, huX, hdX, hX, hY⟩ := sep_iff.mp hPreR
  have hXeq : mX = mA := lkRtMetaMem_isSing rt rm mX mA hX hA
  have hRm1Pre : (lkRtMetaMem rt rm1 ⋆ (MultiHeapInv rt regs1 live1 ⋆ P0)) m :=
    sep_iff.mpr ⟨mX, mY, huX, hdX, (hXeq.trans hmAeq) ▸ hA1, hY⟩
  have e : (lkRtMetaMem rt rm1 ⋆ (MultiHeapInv rt regs1 live1 ⋆ P0)) =
    (MultiHeapInv rt regs1 live1 ⋆ lkRtMetaMem rt rm1 ⋆ P0) := by ac_rfl
  exact ⟨rfl, rfl, P0, e ▸ hRm1Pre⟩

private def eraseRange (m : Mem 64) (a : BitVec 64) : Nat → Mem 64
  | 0 => m
  | n + 1 => (eraseRange m a n).erase (a + BitVec.ofNat 64 n)

private theorem getElem?_eraseRange (m : Mem 64) (a k : BitVec 64) :
    ∀ n, (eraseRange m a n)[k]? =
      if ∃ j < n, k = a + BitVec.ofNat 64 j then none else m[k]?
  | 0 => by simp [eraseRange]
  | n + 1 => by
    dsimp only [eraseRange]
    rw [Std.ExtHashMap.getElem?_erase]
    by_cases hkn : a + BitVec.ofNat 64 n = k
    · subst hkn; simp only [↓reduceIte, beq_self_eq_true]
      rw [ite_eq_left ⟨n, Nat.lt_succ_self n, rfl⟩]
    · simp only [beq_eq_false_iff_ne.mpr hkn, Bool.false_eq_true, ↓reduceIte]
      rw [getElem?_eraseRange m a k n]
      by_cases hlt : ∃ j < n, k = a + BitVec.ofNat 64 j
      · obtain ⟨j, hj, rfl⟩ := hlt
        rw [ite_eq_left ⟨j, hj, rfl⟩, ite_eq_left ⟨j, Nat.lt_succ_of_lt hj, rfl⟩]
      · rw [ite_eq_right hlt, ite_eq_right fun ⟨j, hj, heq⟩ => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt' | rfl
          · exact hlt ⟨j, hlt', heq⟩
          · exact hkn heq.symm]

/-- Transfer `(MultiHeapInv rt regsQ live ⋆ lkRtMetaMem rt rmQ ⋆ LeanObjHdr.bytesRep.atPtr q hdr ⋆
Rq) m'`
back to `m` whenever `m` and `m'` only differ on an 8-byte-aligned patch `[a, a + len)` (`len ≤ 8`)
that is separated from `MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm` in `m'`, and `q ≠ a` is
8-byte-aligned! -/
private theorem mh_rm_hdr_transfer_disj_aligned {rt q a : BitVec 64} {len : Nat}
    {regs regsQ : List RegionEntry} {live : AllocMap} {rm rmQ : LkRtMeta}
    {P1 P2 P1' Rq : Mem 64 → Prop} {hdr : LeanObjHdr} {m m' mR : Mem 64}
    (hq8 : q.toNat % 8 = 0) (ha8 : a.toNat % 8 = 0) (hqa : q ≠ a) (hlen : len ≤ 8)
    (hD1 : HasFixedDom P1 (fun k => ∃ i < len, k = a + BitVec.ofNat 64 i))
    (hD2 : HasFixedDom P2 (fun k => ∃ i < len, k = a + BitVec.ofNat 64 i))
    (hm1 : (P1 ⋆ Eq mR) m) (hm2 : (P2 ⋆ Eq mR) m')
    (hmDisj : (P2 ⋆ (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ P1')) m')
    (hAll : (MultiHeapInv rt regsQ live ⋆ lkRtMetaMem rt rmQ ⋆
      LeanObjHdr.bytesRep.atPtr q hdr ⋆ Rq) m') :
    ∃ R0, (MultiHeapInv rt regsQ live ⋆ lkRtMetaMem rt rmQ ⋆
      LeanObjHdr.bytesRep.atPtr q hdr ⋆ R0) m := by
  obtain ⟨mP1, _, hu1, hd1, hP1, rfl⟩ := sep_iff.mp hm1
  obtain ⟨mP2, _, hu2, hd2, hP2, rfl⟩ := sep_iff.mp hm2
  obtain ⟨mA, mB, huA, hdA, hA, _⟩ := sep_iff.mp hAll
  -- Show every `k ∈ mA` lies outside `[a, a + len)` (`k ∉ mP1 ∧ k ∉ mP2`)!
  have hMRInR : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ P1') mR := by
    obtain ⟨mR0, hmR0, hP0⟩ := sep_tighten_r hmDisj
    have rflR : mR0 = mR := sep_fixedDom_cancel hD2 hD2 hmR0 hm2
    exact rflR ▸ hP0
  have hDisjKey : ∀ k, k ∈ mA → ¬ ∃ j < len, k = a + BitVec.ofNat 64 j := by
    intro k hk hInRange
    have hkP2 : k ∈ mP2 := (hD2 mP2 hP2 k).mpr hInRange
    have hkNotR : k ∉ mR := fun hkR =>
      (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd2 k)
        (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hkP2, hkR⟩)
    obtain ⟨mMR, mH, huMR, hdMRH, hMR, hH⟩ := sep_iff.mp hA
    rw [← huMR, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hk
    rcases hk with hkMR | hkH
    · obtain ⟨mMH, mRm, huMH, hdMHR, hMH, hRm⟩ := sep_iff.mp hMR
      rw [← huMH, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hkMR
      rcases hkMR with hkMH | hkRm
      · -- `mMH` equals the `MultiHeapInv` sub-memory inside `mR`!
        obtain ⟨mMH0, mRest0, hu0, hd0, hMH0, _⟩ := sep_iff.mp (show (MultiHeapInv rt regs live ⋆
            (lkRtMetaMem rt rm ⋆ P1')) mR by rwa [sep_assoc] at hMRInR)
        have hSplit0 : (MultiHeapInv rt regs live ⋆ Eq (mP2.union mRest0)) m' := by
          have t : (Eq mP2 ⋆ (MultiHeapInv rt regs live ⋆ Eq mRest0)) m' :=
            sep_iff.mpr ⟨mP2, mR, hu2, hd2, rfl, sep_iff.mpr ⟨mMH0, mRest0, hu0, hd0, hMH0, rfl⟩⟩
          have e : (Eq mP2 ⋆ (MultiHeapInv rt regs live ⋆ Eq mRest0)) =
            (MultiHeapInv rt regs live ⋆ (Eq mP2 ⋆ Eq mRest0)) := by ac_rfl
          have t' := e ▸ t
          obtain ⟨m1', m2', hu', hd', h1', h2'⟩ := sep_iff.mp t'
          obtain ⟨_, _, hu2', _, rfl, rfl⟩ := sep_iff.mp h2'
          exact sep_iff.mpr ⟨m1', m2', hu', hd', h1', hu2'⟩
        have hSplit1 : (MultiHeapInv rt regsQ live ⋆ Eq ((mRm.union mH).union mB)) m' := by
          have t : (((MultiHeapInv rt regsQ live ⋆ Eq mRm) ⋆ Eq mH) ⋆ Eq mB) m' :=
            sep_iff.mpr ⟨mA, mB, huA, hdA,
              sep_iff.mpr ⟨mMR, mH, huMR, hdMRH,
                sep_iff.mpr ⟨mMH, mRm, huMH, hdMHR, hMH, rfl⟩, rfl⟩, rfl⟩
          have e : (((MultiHeapInv rt regsQ live ⋆ Eq mRm) ⋆ Eq mH) ⋆ Eq mB) =
            (MultiHeapInv rt regsQ live ⋆ ((Eq mRm ⋆ Eq mH) ⋆ Eq mB)) := by ac_rfl
          obtain ⟨m1', m2', hu', hd', h1', h2'⟩ := sep_iff.mp (e ▸ t)
          obtain ⟨m2a, _, hu2a, _, h2a, rfl⟩ := sep_iff.mp h2'
          obtain ⟨_, _, hu2b, _, rfl, rfl⟩ := sep_iff.mp h2a
          exact sep_iff.mpr ⟨m1', m2', hu', hd', h1', by rw [← hu2a, ← hu2b]⟩
        have hEqRem := (multiHeapInv_det_split hSplit1 hSplit0).2.2
        have hkNotB : k ∉ (mRm.union mH).union mB := fun hkb => by
          rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hkb
          rcases hkb with h12 | hb
          · rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at h12
            rcases h12 with hrm | hh
            · exact (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hdMHR k)
                (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hkMH, hrm⟩)
            · exact (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hdMRH k)
                (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]
                    exact ⟨by rw [← huMH, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
                              exact Or.inl hkMH, hh⟩)
          · exact (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hdA k)
              (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]
                  exact ⟨by rw [← huMR, ← huMH, Std.ExtHashMap.union_eq, Std.ExtHashMap.union_eq,
                              Std.ExtHashMap.mem_union_iff, Std.ExtHashMap.mem_union_iff]
                            exact Or.inl (Or.inl hkMH), hb⟩)
        rw [hEqRem] at hkNotB
        exact hkNotB (by rw [Std.ExtHashMap.union_eq,
          Std.ExtHashMap.mem_union_iff]; exact Or.inl hkP2)
      · -- `k ∈ mRm`, which has the EXACT same fixed dom as `lkRtMetaMem rt rm` inside `mR`!
        obtain ⟨mRm0, mRest0, hu0, _, hRm0, _⟩ := sep_iff.mp (show (lkRtMetaMem rt rm ⋆
            (MultiHeapInv rt regs live ⋆ P1')) mR by
          have e : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ P1') =
            (lkRtMetaMem rt rm ⋆ (MultiHeapInv rt regs live ⋆ P1')) := by ac_rfl
          exact e ▸ hMRInR)
        have hkRm0 : k ∈ mRm0 := by
          rw [hasFixedDom_lkRtMetaMem rt rm mRm0 hRm0 k,
            ← hasFixedDom_lkRtMetaMem rt rmQ mRm hRm k]; exact hkRm
        exact hkNotR (by rw [← hu0, Std.ExtHashMap.union_eq,
          Std.ExtHashMap.mem_union_iff]; exact Or.inl hkRm0)
    · rw [hasFixedDom_cell64 q hdr.toWord mH hH k] at hkH
      obtain ⟨i, hi, rfl⟩ := hkH; obtain ⟨j, hj, heq⟩ := hInRange
      have hmod : (q + BitVec.ofNat 64 i).toNat % 8 = (a + BitVec.ofNat 64 j).toNat % 8 :=
        congrArg (fun x => x.toNat % 8) heq
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hmod
      have hij : i = j := by omega
      subst hij
      have hsub := congrArg (fun x => x - BitVec.ofNat 64 i) heq
      simp only [BitVec.add_sub_cancel] at hsub; exact hqa hsub
  let mB' := eraseRange mB a len
  let mComp := mP1.union mB'
  refine ⟨Eq mComp, sep_iff.mpr ⟨mA, mComp, ?_, ?_, hA, rfl⟩⟩
  · apply Std.ExtHashMap.ext_getElem?; intro k
    rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union]
    by_cases hInR : ∃ j < len, k = a + BitVec.ofNat 64 j
    · have hkP1 : k ∈ mP1 := (hD1 mP1 hP1 k).mpr hInR
      have hkNotA : k ∉ mA := fun ha => hDisjKey k ha hInR
      have hkNotB' : k ∉ mB' := fun hb => by
        have h0 := getElem?_eraseRange mB a k len
        rw [ite_eq_left hInR, Std.ExtHashMap.getElem?_eq_some_getElem hb] at h0; cases h0
      have hkNotR : k ∉ mR := fun hr =>
        (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd1 k)
          (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hkP1, hr⟩)
      rw [Std.ExtHashMap.getElem?_eq_none hkNotA, Option.or_none]
      dsimp only [mComp]
      rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
        Std.ExtHashMap.getElem?_eq_none hkNotB', Option.none_or]
      rw [← hu1, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
        Std.ExtHashMap.getElem?_eq_none hkNotR, Option.none_or]
    · have hkNotP1 : k ∉ mP1 := fun h => hInR ((hD1 mP1 hP1 k).mp h)
      have hkNotP2 : k ∉ mP2 := fun h => hInR ((hD2 mP2 hP2 k).mp h)
      have hB'eq : mB'[k]? = mB[k]? := by
        dsimp only [mB']; rw [getElem?_eraseRange, ite_eq_right hInR]
      have hCompEq : mComp[k]? = mB[k]? := by
        dsimp only [mComp]
        rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
          Std.ExtHashMap.getElem?_eq_none hkNotP1, Option.or_none, hB'eq]
      rw [hCompEq]
      have e1 : m[k]? = mR[k]? := by
        rw [← hu1, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
          Std.ExtHashMap.getElem?_eq_none hkNotP1, Option.or_none]
      have e2 : m'[k]? = mR[k]? := by
        rw [← hu2, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
          Std.ExtHashMap.getElem?_eq_none hkNotP2, Option.or_none]
      rw [e1, ← e2, ← huA, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union]
  · apply Std.ExtHashMap.eq_empty_iff_forall_not_mem.mpr; intro k hk
    rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hk
    dsimp only [mComp] at hk
    rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hk
    rcases hk.2 with hkP1 | hkB'
    · exact hDisjKey k hk.1 ((hD1 mP1 hP1 k).mp hkP1)
    · have hkB : k ∈ mB := by
        have h0 := getElem?_eraseRange mB a k len
        rw [ite_eq_right (hDisjKey k hk.1)] at h0
        have hne : mB'[k]? ≠ none := by rw [Std.ExtHashMap.getElem?_eq_some_getElem hkB']; simp
        rw [h0] at hne; exact Std.ExtHashMap.mem_iff_isSome_getElem?.mpr
          (Option.isSome_iff_ne_none.mpr hne)
      exact (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hdA k)
        (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hk.1, hkB⟩)

/-- Reading a 32-bit `0#32` cell at the base `q` of a `LeanObjHdr` forces `hdr.rc = 0#32`. -/
private theorem hdr_rc_eq_zero_of_cell32_zero {q : BitVec 64} {hdr : LeanObjHdr}
    {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (cell (t := i32) q 0#32 ⋆ R1) m)
    (h2 : (LeanObjHdr.bytesRep.atPtr q hdr ⋆ R2) m) : hdr.rc = 0#32 := by
  have hBytesEq : Int.toBytes 4 hdr.toWord.toInt =
      Int.toBytes 4 ((toBits i32 hdr.rc).setWidth 32).toInt := by
    have hrc32 : ((toBits i32 hdr.rc).setWidth 32) = hdr.rc := rfl
    rw [hrc32]
    have hlow : hdr.toWord.setWidth 32 = hdr.rc := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_setWidth, LeanObjHdr.toWord, BitVec.getLsbD_or,
        BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
      have h64 : i < 64 := by omega
      have h48 : i < 48 := by omega
      have h56 : i < 56 := by omega
      simp [h64, h48, h56]
    have hnat : hdr.toWord.toNat % 2 ^ 32 = hdr.rc.toNat := by
      simpa [BitVec.toNat_setWidth] using congrArg BitVec.toNat hlow
    have hltW := hdr.toWord.isLt
    have hltR := hdr.rc.isLt
    have hmod32 : hdr.toWord.toInt % 2 ^ 32 = hdr.rc.toInt % 2 ^ 32 := by
      rw [BitVec.toInt, BitVec.toInt]; split <;> split <;> omega
    have b0 : hdr.toWord.toInt % 2 ^ 8 = hdr.rc.toInt % 2 ^ 8 := by omega
    have b1 : hdr.toWord.toInt / 256 % 2 ^ 8 = hdr.rc.toInt / 256 % 2 ^ 8 := by omega
    have b2 : hdr.toWord.toInt / 256 / 256 % 2 ^ 8 = hdr.rc.toInt / 256 / 256 % 2 ^ 8 := by omega
    have b3 : hdr.toWord.toInt / 256 / 256 / 256 % 2 ^ 8 =
        hdr.rc.toInt / 256 / 256 / 256 % 2 ^ 8 := by omega
    simp only [Int.toBytes, Int.take, b0, b1, b2, b3]
  have hSplit : LeanObjHdr.bytesRep.atPtr q hdr =
      (cell (t := i32) q hdr.rc ⋆
       Eq (((Int.toBytes 8 hdr.toWord.toInt).drop 4).At (q + 4#64))) := by
    rw [LeanObjHdr.bytesRep_atPtr_eq_cell64]
    dsimp only [cell64, cell, Ty.bytes, Ty.size]
    have h4 : (Int.toBytes 8 hdr.toWord.toInt).take 4 = Int.toBytes 4 hdr.toWord.toInt := rfl
    have hlen : (Int.toBytes 4 hdr.toWord.toInt).length +
        ((Int.toBytes 8 hdr.toWord.toInt).drop 4).length ≤ 2 ^ 64 := by
      simp [Int.toBytes_length]
    have happ := eq_append_At q (Int.toBytes 4 hdr.toWord.toInt)
      ((Int.toBytes 8 hdr.toWord.toInt).drop 4) hlen
    rw [← h4, List.take_append_drop] at happ
    rw [happ, h4, Int.toBytes_length, hBytesEq]
  rw [hSplit, sep_assoc] at h2
  exact upCell32_det ⟨_, h2⟩ ⟨R1, h1⟩

private theorem lkHeapObjsMem_replace_hdr_aux {H : LkHeapMap} {p : BitVec 64} {o : LkHeapObj}
    {rc' : BitVec 32} :
    ∀ {addrs : List (BitVec 64)} {F : Mem 64 → Prop} {m mw mR : Mem 64},
      addrs.Nodup → p ∈ addrs → H p = some o →
      (lkHeapObjsMem H addrs ⋆ F) m →
      (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ Eq mR) m →
      (LeanObjHdr.bytesRep.atPtr p { o.hdr with rc := rc' } ⋆ Eq mR) mw →
      (lkHeapObjsMem (H.insert p { o with hdr := { o.hdr with rc := rc' } }) addrs ⋆ F) mw
  | [], _, _, _, _, _, hmem, _, _, _, _ => by cases hmem
  | a :: as, F, m, mw, mR, hnd, hmem, ho, hsep, hm, hmw => by
    have hnd' := List.nodup_cons.mp hnd
    dsimp only [lkHeapObjsMem] at hsep ⊢
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · rw [ho] at hsep
      have hneList : ∀ q ∈ as, q ≠ p := fun q hq heq => hnd'.1 (heq ▸ hq)
      have hRestEq : lkHeapObjsMem (H.insert p { o with hdr := { o.hdr with rc := rc' } }) as =
          lkHeapObjsMem H as := by
        clear hsep hm hmw hnd hmem hnd'
        induction as with
        | nil => rfl
        | cons x xs ih =>
          dsimp only [lkHeapObjsMem]
          rw [LkHeapMap.insert, ite_eq_right (hneList x List.mem_cons_self),
            ih (fun q hq => hneList q (List.mem_cons_of_mem _ hq))]
      rw [LkHeapMap.insert, ite_eq_left rfl, hRestEq]
      dsimp only [LkHeapObj.atPtr] at hsep ⊢
      have h1 : (((o.pay.atPtr p o.cap ⋆ lkHeapObjsMem H as) ⋆ F) ⋆
          LeanObjHdr.bytesRep.atPtr p o.hdr) m := by
        rw [sep_comm _ (LeanObjHdr.bytesRep.atPtr p o.hdr)]
        simpa only [sep_assoc] using hsep
      have h2 := sep_hdr_replace h1 hm hmw
      rw [sep_comm _ (LeanObjHdr.bytesRep.atPtr p { o.hdr with rc := rc' })] at h2
      simpa only [sep_assoc] using h2
    · have hne : a ≠ p := fun heq => hnd'.1 (heq ▸ hmem')
      rw [LkHeapMap.insert, ite_eq_right hne]
      let Pa := match H a with | some o => o.atPtr a | none => fun _ => False
      have hsep' : (lkHeapObjsMem H as ⋆ (Pa ⋆ F)) m := by
        change ((Pa ⋆ lkHeapObjsMem H as) ⋆ F) m at hsep
        rw [sep_comm Pa (lkHeapObjsMem H as), sep_assoc] at hsep; exact hsep
      have hsub := lkHeapObjsMem_replace_hdr_aux hnd'.2 hmem' ho hsep' hm hmw
      rw [← sep_assoc, sep_comm (lkHeapObjsMem _ as) Pa] at hsub; exact hsub

private theorem lkTwoZoneInv_decSharedAt_hdr {rt p : BitVec 64} {H_heap : LkHeapMap}
    {H_persist : LkPersistMap} {eo : LkHeapObj} {m mw mR mF2 : Mem 64}
    (hp : H_heap p = some eo)
    (htz : (LkTwoZoneInv rt H_heap H_persist ⋆ Eq mF2) m)
    (hm : (LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ Eq mR) m)
    (hmw : (LeanObjHdr.bytesRep.atPtr p (lkDecRc1 eo.hdr) ⋆ Eq mR) mw) :
    (LkTwoZoneInv rt (H_heap.decSharedAt p) H_persist ⋆ Eq mF2) mw ∧
    (∀ k, LkHasDelCap rt k m → LkHasDelCap rt k mw) := by
  obtain ⟨mTZ, _, huTZ, hdTZ, ⟨hdisj, hZ⟩, rfl⟩ := sep_iff.mp htz
  obtain ⟨mHz, mP, huZ, hdZ, ⟨regs, live, rm, addrs, dsRest, dsCapBytes, hnd, hndQ, _,
    hdom, hdomQ, hdl, hdlc, hlo, hdc0, hdcP, hwf, hliveIff, hmHz⟩, hPers⟩ := sep_iff.mp hZ
  have hmem : p ∈ addrs := (hdom p).mp ⟨eo, hp⟩
  have hrc' : (lkDecRc1 eo.hdr).rc ≠ 0#32 :=
    lkDecRc1_never_zero (hwf p eo (Or.inl hp)).2.2.2.1
  have hhdrEq : lkDecRc1 eo.hdr = { eo.hdr with rc := (lkDecRc1 eo.hdr).rc } := by
    unfold lkDecRc1; split
    · rfl
    · split <;> rfl
  have hDecEq : H_heap.decSharedAt p =
      H_heap.insert p { eo with hdr := { eo.hdr with rc := (lkDecRc1 eo.hdr).rc } } := by
    unfold LkHeapMap.decSharedAt; rw [hp, ← hhdrEq]
  let Ppre := MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
    (if rm.delCap = 0 then emp
     else array64 rm.delStack ([] ++ dsRest) ⋆
          region (rm.delStack + BitVec.ofNat 64 (rm.delCap * 8)) (dsCapBytes - rm.delCap * 8))
  let Ppost := lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mP ⋆ Eq mF2
  have h1 : (lkHeapObjsMem H_heap addrs ⋆ (Ppre ⋆ Ppost)) m := by
    have t : (((Ppre ⋆ lkHeapObjsMem H_heap addrs ⋆ lkHeapObjsMem LkHeapMap.empty []) ⋆ Eq mP) ⋆
        Eq mF2) m :=
      sep_iff.mpr ⟨mTZ, mF2, huTZ, hdTZ, sep_iff.mpr ⟨mHz, mP, huZ, hdZ, hmHz, rfl⟩, rfl⟩
    dsimp only [Ppost]
    have e : (((Ppre ⋆ lkHeapObjsMem H_heap addrs ⋆ lkHeapObjsMem LkHeapMap.empty []) ⋆ Eq mP) ⋆
        Eq mF2) =
      (lkHeapObjsMem H_heap addrs ⋆
        (Ppre ⋆ (lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mP ⋆ Eq mF2))) := by ac_rfl
    exact e ▸ t
  have h2 := lkHeapObjsMem_replace_hdr_aux (rc' := (lkDecRc1 eo.hdr).rc) hnd hmem hp h1 hm
    (hhdrEq ▸ hmw)
  have h2' : (((Ppre ⋆ lkHeapObjsMem (H_heap.decSharedAt p) addrs ⋆
      lkHeapObjsMem LkHeapMap.empty []) ⋆ Eq mP) ⋆ Eq mF2) mw := by
    rw [hDecEq]; dsimp only [Ppost] at h2
    have e : (lkHeapObjsMem (H_heap.insert p { eo with
        hdr := { eo.hdr with rc := (lkDecRc1 eo.hdr).rc } }) addrs ⋆
        (Ppre ⋆ (lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mP ⋆ Eq mF2))) =
      (((Ppre ⋆ lkHeapObjsMem (H_heap.insert p { eo with
          hdr := { eo.hdr with rc := (lkDecRc1 eo.hdr).rc } }) addrs ⋆
        lkHeapObjsMem LkHeapMap.empty []) ⋆ Eq mP) ⋆ Eq mF2) := by ac_rfl
    exact e ▸ h2
  refine ⟨?_, ?_⟩
  · obtain ⟨mTZ', _, hu1, hd1, hTZ', rfl⟩ := sep_iff.mp h2'
    obtain ⟨mHz', _, hu2, hd2, hmHz', rfl⟩ := sep_iff.mp hTZ'
    refine sep_iff.mpr ⟨mTZ', mF2, hu1, hd1, ⟨?_, sep_iff.mpr ⟨mHz', mP, hu2, hd2, ?_, hPers⟩⟩, rfl⟩
    · intro q; by_cases hqp : q = p
      · subst hqp; right
        rcases hdisj q with hnone | hpn
        · rw [hp] at hnone; cases hnone
        · exact hpn
      · rw [hDecEq, LkHeapMap.insert, ite_eq_right hqp]; exact hdisj q
    · refine ⟨regs, live, rm, addrs, dsRest, dsCapBytes, hnd, hndQ, fun _ => Or.inr rfl, ?_,
        hdomQ, hdl, hdlc, hlo, hdc0, hdcP, ?_, ?_, hmHz'⟩
      · intro q; rw [hDecEq]; by_cases hqp : q = p
        · subst hqp; simp [LkHeapMap.insert, hmem]
        · simp [LkHeapMap.insert, hqp, hdom q]
      · intro q oq hq; rcases hq with hq | hq
        · rw [hDecEq] at hq; by_cases hqp : q = p
          · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
            have w := hwf q eo (Or.inl hp)
            have hpayWf : eo.pay.Wf { eo.hdr with rc := (lkDecRc1 eo.hdr).rc } eo.cap := by
              cases hp' : eo.pay <;> rw [hp'] at w <;> exact w.2.2.2.2.2.1
            exact ⟨w.1, w.2.1, w.2.2.1, hrc', w.2.2.2.2.1, hpayWf, w.2.2.2.2.2.2⟩
          · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hwf q oq (Or.inl hq)
        · cases hq
      · intro q; rw [hliveIff q]
        constructor <;> rintro (hA | hB | hC | ⟨r, or_, lcap, hr, hmp⟩)
        · exact Or.inl hA
        · exact Or.inr (Or.inl hB)
        · exact Or.inr (Or.inr (Or.inl hC))
        · refine Or.inr (Or.inr (Or.inr ?_))
          rcases hr with hr | hr
          · by_cases hrp : r = p
            · subst hrp; rw [hp] at hr; cases hr
              exact ⟨r, { eo with hdr := { eo.hdr with rc := (lkDecRc1 eo.hdr).rc } }, lcap,
                Or.inl (by rw [hDecEq]; simp [LkHeapMap.insert]), hmp⟩
            · exact ⟨r, or_, lcap, Or.inl (by rw [hDecEq]; simp [LkHeapMap.insert, hrp, hr]), hmp⟩
          · cases hr
        · exact Or.inl hA
        · exact Or.inr (Or.inl hB)
        · exact Or.inr (Or.inr (Or.inl hC))
        · refine Or.inr (Or.inr (Or.inr ?_))
          rcases hr with hr | hr
          · rw [hDecEq] at hr; by_cases hrp : r = p
            · subst hrp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hr; subst hr
              exact ⟨r, eo, lcap, Or.inl hp, hmp⟩
            · simp only [LkHeapMap.insert, hrp, ↓reduceIte] at hr
              exact ⟨r, or_, lcap, Or.inl hr, hmp⟩
          · cases hr
  · intro k ⟨cap0, hld0, hle0⟩
    have hrmPre : ∃ R, (lkRtMetaMem rt rm ⋆ R) m := by
      have t : (((Ppre ⋆ lkHeapObjsMem H_heap addrs ⋆ lkHeapObjsMem LkHeapMap.empty []) ⋆ Eq mP) ⋆
          Eq mF2) m :=
        sep_iff.mpr ⟨mTZ, mF2, huTZ, hdTZ, sep_iff.mpr ⟨mHz, mP, huZ, hdZ, hmHz, rfl⟩, rfl⟩
      dsimp only [Ppre] at t; sep_pick t
    have hrmPost : ∃ R, (lkRtMetaMem rt rm ⋆ R) mw := by
      dsimp only [Ppre] at h2'; sep_pick h2'
    obtain ⟨Ra, hra⟩ := hrmPre; obtain ⟨Rb, hrb⟩ := hrmPost
    have hCapPre : UpCell64 m (rt + 1568#64) (BitVec.ofNat 64 rm.delCap) := by
      dsimp only [lkRtMetaMem] at hra
      rw [sep_assoc, sep_assoc, sep_assoc,
        sep_comm (cell64 (rt + 1552#64) rm.delStack ⋆
          cell64 (rt + 1560#64) (BitVec.ofNat 64 rm.delLen)), sep_assoc] at hra
      exact ⟨_, hra⟩
    have hCapPost : UpCell64 mw (rt + 1568#64) (BitVec.ofNat 64 rm.delCap) := by
      dsimp only [lkRtMetaMem] at hrb
      rw [sep_assoc, sep_assoc, sep_assoc,
        sep_comm (cell64 (rt + 1552#64) rm.delStack ⋆
          cell64 (rt + 1560#64) (BitVec.ofNat 64 rm.delLen)), sep_assoc] at hrb
      exact ⟨_, hrb⟩
    obtain ⟨R1, h1⟩ := hCapPre; obtain ⟨R2, h2⟩ := hCapPost
    have hEqC : cap0 = BitVec.ofNat 64 rm.delCap :=
      Option.some.inj (hld0.symm.trans (loadVal_cell64 h1))
    exact ⟨BitVec.ofNat 64 rm.delCap, loadVal_cell64 h2, hEqC ▸ hle0⟩

public section

/-! ## 1. `MultiHeapInv` Alignment & `sfOpsDenEnvFramedWf` Extraction -/

theorem multiHeapInv_live_mod16 {rt q : BitVec 64} {regs : List RegionEntry} {live : AllocMap}
    {c : Nat} {m : Mem 64} (h : MultiHeapInv rt regs live m) (hlv : live q = some c) :
    q.toNat % 16 = 0 := by
  rcases h with ⟨st, hwf, rfl, rfl, hm⟩
  dsimp only [mheapMem] at hm
  obtain ⟨_, mR, _, _, _, hR⟩ := sep_iff.mp hm
  have hall : ∀ r ∈ st.regs, r.h.toNat % 16 = 0 := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    exact (hwf.2.2.2.2.2.2.2 i hi).1.2.2.1
  exact regionsMem_live_mod16 hall hR hlv

theorem lkHeapObjsMem_replace_hdr_env {H : LkHeapMap} {p : BitVec 64} {o : LkHeapObj}
    {rc' : BitVec 32} {addrs : List (BitVec 64)} {F : Mem 64 → Prop} {m mw mR : Mem 64}
    (hnd : addrs.Nodup) (hmem : p ∈ addrs) (ho : H p = some o)
    (hsep : (lkHeapObjsMem H addrs ⋆ F) m)
    (hm : (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ Eq mR) m)
    (hmw : (LeanObjHdr.bytesRep.atPtr p { o.hdr with rc := rc' } ⋆ Eq mR) mw) :
    (lkHeapObjsMem (H.insert p { o with hdr := { o.hdr with rc := rc' } }) addrs ⋆ F) mw :=
  lkHeapObjsMem_replace_hdr_aux hnd hmem ho hsep hm hmw

/-- Extract `LkLiveHeapInvCore rt H`, `(lkConcreteHeapDen rt).cvalHeapOf opsPtr m H`,
`LkLiveHeapInv rt H m`, and `SfEnvLiveCoreAt` directly from `sfOpsDenEnvFramedWf`. -/
theorem sfOpsDenEnvFramedWf_to_core {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr : BitVec 64} {H0 : LkHeapMap} {Roots : BitVec 64 → Prop}
    {ExtFrame KeepMeta : Mem 64 → Prop} {pinOn : Bool} {lkenv : LkEnv} {m : Mem 64}
    (h : sfOpsDenEnvFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta pinOn m envPtr lkenv) :
    ∃ (H : LkHeapMap) (errBuf pad : BitVec 32) (F : Mem 64 → Prop)
      (es cap len tomb ver upGen : BitVec 64) (qi tl : BitVec 32) (slots : List LkEnvSlot),
      LkHeapLeOn (HeapReach H0 Roots) H0 H ∧ KeepMeta m ∧
      (lkConcreteHeapDen rt).cvalHeapOf opsPtr m H ∧
      LkLiveHeapInv rt H m ∧
      (SfEnvLiveCoreAt rt H envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
       lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
         addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
       ExtFrame ⋆ F) m := by
  rcases h with ⟨H, errBuf, pad, F, es, cap, len, tomb, ver, upGen, qi, tl, slots,
    hLe, hKm, hsep, _⟩
  have hHeapOf : (lkConcreteHeapDen rt).cvalHeapOf opsPtr m H := by
    let opsNoErr : Mem 64 → Prop :=
      cell64 opsPtr addrs.checkFn ⋆ cell64 (opsPtr + 8#64) addrs.ensureSortFn ⋆
      cell64 (opsPtr + 16#64) addrs.isPropFn ⋆ cell64 (opsPtr + 24#64) addrs.isDefEqFn ⋆
      cell64 (opsPtr + 32#64) addrs.addIndFn ⋆ cell64 (opsPtr + 40#64) addrs.tcCtx ⋆
      cell (t := i32) (opsPtr + 52#64) pad
    have h1 : (SfEnvLiveCoreAt rt H envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
        ((opsNoErr ⋆ cell (t := i32) (opsPtr + 48#64) errBuf) ⋆ ExtFrame ⋆ F)) m := by
      have h' := hsep; rw [lkAddDeclTcOpsMem_split_err_env] at h'
      have e : (SfEnvLiveCoreAt rt H envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
          (opsNoErr ⋆ cell (t := i32) (opsPtr + 48#64) errBuf) ⋆ ExtFrame ⋆ F) =
        (SfEnvLiveCoreAt rt H envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
          ((opsNoErr ⋆ cell (t := i32) (opsPtr + 48#64) errBuf) ⋆ ExtFrame ⋆ F)) := by ac_rfl
      exact e ▸ h'
    obtain ⟨mS, mR, hu, hd, hS, hR⟩ := sep_iff.mp h1
    rcases hS with ⟨regs, live, rm, addrsH, hnd, hdom, hwf, _, _, _, _, _, _, _, _, _, _, _, hmS⟩
    obtain ⟨mCD, mE, huS, hdS, hCD, _⟩ := sep_iff.mp hmS
    obtain ⟨mC, mD, huC, hdC, hC, _⟩ := sep_iff.mp hCD
    have hCore : LkLiveHeapInvCore rt H mC := ⟨regs, live, rm, addrsH, hnd, hdom, hwf, hC⟩
    have t : (((LkLiveHeapInvCore rt H ⋆ Eq mD) ⋆ Eq mE) ⋆
        ((opsNoErr ⋆ cell (t := i32) (opsPtr + 48#64) errBuf) ⋆ ExtFrame ⋆ F)) m :=
      sep_iff.mpr ⟨mS, mR, hu, hd, sep_iff.mpr ⟨mCD, mE, huS, hdS,
        sep_iff.mpr ⟨mC, mD, huC, hdC, hCore, rfl⟩, rfl⟩, hR⟩
    have e2 : (((LkLiveHeapInvCore rt H ⋆ Eq mD) ⋆ Eq mE) ⋆
        ((opsNoErr ⋆ cell (t := i32) (opsPtr + 48#64) errBuf) ⋆ ExtFrame ⋆ F)) =
      (LkLiveHeapInvCore rt H ⋆ cell (t := i32) (opsPtr + 48#64) errBuf ⋆
        (Eq mD ⋆ Eq mE ⋆ opsNoErr ⋆ ExtFrame ⋆ F)) := by ac_rfl
    exact ⟨errBuf, _, e2 ▸ t⟩
  have hInv : LkLiveHeapInv rt H m := by
    obtain ⟨_, F', hf'⟩ := hHeapOf; rw [sep_assoc] at hf'; exact ⟨_, hf'⟩
  exact ⟨H, errBuf, pad, F, es, cap, len, tomb, ver, upGen, qi, tl, slots,
    hLe, hKm, hHeapOf, hInv, hsep⟩

/-! ## 2. Refcount Helpers & Non-Last-Ref / Scalar `lk_dec` Transitions -/

theorem lkIncRcN_ne_zero {hdr : LeanObjHdr} {n : Nat} (hne : hdr.rc ≠ 0#32) :
    (lkIncRcN hdr n).rc ≠ 0#32 := by
  unfold lkIncRcN
  by_cases h1 : n = 0 ∨ hdr.rc = 0#32
  · rw [ite_eq_left h1]; exact hne
  rw [ite_eq_right h1]
  by_cases h2 : hdr.rc.toNat < 2 ^ 31
  · rw [ite_eq_left h2]
    by_cases h3 : hdr.rc.toNat + n < 2 ^ 31
    · rw [ite_eq_left h3]; dsimp only
      intro hz; have ht := congrArg BitVec.toNat hz
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        show (0#32 : BitVec 32).toNat = 0 from rfl] at ht
      have hpos : 0 < hdr.rc.toNat := by
        by_cases hz0 : hdr.rc.toNat = 0
        · exact absurd (BitVec.eq_of_toNat_eq hz0) hne
        · omega
      omega
    · rw [ite_eq_right h3]; dsimp only; decide
  rw [ite_eq_right h2]
  by_cases h4 : hdr.rc.toNat ≤ lkRcSticky.toNat
  · rw [ite_eq_left h4]; exact hne
  rw [ite_eq_right h4]
  have hsk : lkRcSticky.toNat = 0x90000000 := rfl
  by_cases h5 : n < hdr.rc.toNat - lkRcSticky.toNat
  · rw [ite_eq_left h5]; dsimp only
    intro hz; have ht := congrArg BitVec.toNat hz
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      show (0#32 : BitVec 32).toNat = 0 from rfl] at ht
    omega
  · rw [ite_eq_right h5]; dsimp only; decide

theorem lkIncRcN_fields_env (h : LeanObjHdr) (n : Nat) :
    (lkIncRcN h n).tag = h.tag ∧ (lkIncRcN h n).other = h.other ∧
    (lkIncRcN h n).csSz = h.csSz := by
  unfold lkIncRcN; split
  · exact ⟨rfl, rfl, rfl⟩
  · split
    · split <;> exact ⟨rfl, rfl, rfl⟩
    · split
      · exact ⟨rfl, rfl, rfl⟩
      · split <;> exact ⟨rfl, rfl, rfl⟩

theorem lkHeapLe_of_inc {H : LkHeapMap} {p : BitVec 64} {o : LkHeapObj} (ho : H p = some o) :
    H ⊆_heap (H.insert p { o with hdr := lkIncRcN o.hdr 1 }) := by
  intro q o0 _ hq
  by_cases hqp : q = p
  · subst hqp; rw [ho] at hq; cases hq
    obtain ⟨ht, hoth, hcs⟩ := lkIncRcN_fields_env o.hdr 1
    exact ⟨{ o with hdr := lkIncRcN o.hdr 1 }, by simp [LkHeapMap.insert], rfl, ht, hoth, hcs⟩
  · exact ⟨o0, by simp [LkHeapMap.insert, hqp, hq], rfl, rfl, rfl, rfl⟩

theorem lkHeapLe_of_dec {H : LkHeapMap} {p : BitVec 64} {o : LkHeapObj} (ho : H p = some o) :
    H ⊆_heap (H.insert p { o with hdr := lkDecRc1 o.hdr }) := by
  intro q o0 _ hq
  by_cases hqp : q = p
  · subst hqp; rw [ho] at hq; cases hq
    have hfl : (lkDecRc1 o.hdr).tag = o.hdr.tag ∧ (lkDecRc1 o.hdr).other = o.hdr.other ∧
        (lkDecRc1 o.hdr).csSz = o.hdr.csSz := by
      unfold lkDecRc1; split
      · exact ⟨rfl, rfl, rfl⟩
      · split <;> exact ⟨rfl, rfl, rfl⟩
    exact ⟨{ o with hdr := lkDecRc1 o.hdr }, by simp [LkHeapMap.insert],
      rfl, hfl.1, hfl.2.1, hfl.2.2⟩
  · exact ⟨o0, by simp [LkHeapMap.insert, hqp, hq], rfl, rfl, rfl, rfl⟩

/-- Unified non-last-ref `lk_dec` step: for ANY object `p` in `H` with `lkRcIsLastRef o.hdr.rc =
false` (covering BOTH normal ST `rc ≥ 2` and immortal/sticky objects), `lkDecCoreSpec` transitions
via `lkDecNonFreeSpec` updating ONLY `p`'s header to `lkDecRc1 o.hdr`! -/
theorem lkDecCoreSpec_nonLastRef_step {rt p : BitVec 64} {H : LkHeapMap} {o : LkHeapObj}
    {P : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (ho : H p = some o) (hnl : lkRcIsLastRef o.hdr.rc = false)
    (hcore : (LkLiveHeapInvCore rt H ⋆ P) m)
    (hDec : lkDecCoreSpec (rt, p, ()) m Q (fun _ _ _ _ => False)) :
    lkDecCoreSpec (rt, p, ()) m
      (fun r m' =>
        Q r m' ∧ r = (0#32, ()) ∧
        (LkLiveHeapInvCore rt (H.insert p { o with hdr := lkDecRc1 o.hdr }) ⋆ P) m' ∧
        (lkRcIsStickyDrop o.hdr.rc = true → m' = m) ∧
        ∃ mR, (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ Eq mR) m ∧
          (LeanObjHdr.bytesRep.atPtr p (lkDecRc1 o.hdr) ⋆ Eq mR) m')
      (fun _ _ _ _ => False) := by
  have hinv : LkLiveHeapInv rt H m := ⟨P, hcore⟩
  have hwfP := lkLiveHeapInv_wf hinv p o ho
  have hbad : ¬ (p = 0#64 ∨ isTaggedScalar p = true) := fun h => by
    rcases h with h0 | hs
    · exact hwfP.1 h0
    · rw [hwfP.2] at hs; cases hs
  obtain ⟨Fobj, hobj⟩ := lkLiveHeapInv_obj_sep hinv ho
  have hHdrUp : UpHdrAt m p o.hdr := by
    dsimp only [LkHeapObj.atPtr] at hobj; rw [sep_assoc] at hobj; exact ⟨_, hobj⟩
  obtain ⟨R0, hR0⟩ := hHdrUp
  obtain ⟨mR, hmR, _⟩ := sep_tighten_r hR0
  have hrcNe : o.hdr.rc ≠ 0#32 := by
    obtain ⟨_, _, _, _, ⟨_, _, _, _, _, _, hwfC, _⟩, _⟩ := sep_iff.mp hcore
    exact (hwfC p o ho).2.2.2.1
  have hPersistAbs : ∀ {H_heap : LkHeapMap} {H_persist : LkPersistMap} {F2 : Mem 64 → Prop}
      {po : LkPersistObj}, (LkTwoZoneInv rt H_heap H_persist ⋆ F2) m →
      H_persist p = some po → False := by
    intro H_heap H_persist F2 po htz hpo
    obtain ⟨mTZ, mF2', hu1, hd1, ⟨_, hZ'⟩, _⟩ := sep_iff.mp htz
    obtain ⟨mHz, mP', hu2, hd2, _, ⟨pA, _, hdp, hwfP', hpm⟩⟩ := sep_iff.mp hZ'
    have hrc0 : po.hdr.rc = 0#32 := (hwfP' p po hpo).2.2
    have aux : ∀ {ps : List (BitVec 64)} {m0 : Mem 64},
        p ∈ ps → lkPersistObjsMem H_persist ps m0 → ∃ R, (po.atPtr p ⋆ R) m0 := by
      intro ps; induction ps with
      | nil => intro _ hm; cases hm
      | cons a as ih =>
        intro m0 hm hpm0; dsimp only [lkPersistObjsMem] at hpm0
        rcases List.mem_cons.mp hm with rfl | hm'
        · rw [hpo] at hpm0; exact ⟨_, hpm0⟩
        · obtain ⟨ma, mb, hu, hd, _, hmb⟩ := sep_iff.mp hpm0
          obtain ⟨R, hR⟩ := ih hm' hmb
          have t : (Eq ma ⋆ (po.atPtr p ⋆ R)) m0 := sep_iff.mpr ⟨ma, mb, hu, hd, rfl, hR⟩
          rw [← sep_assoc, sep_comm (Eq ma), sep_assoc] at t; exact ⟨_, t⟩
    obtain ⟨Rp, hRp⟩ := aux ((hdp p).mp ⟨po, hpo⟩) hpm
    dsimp only [LkPersistObj.atPtr] at hRp; rw [sep_assoc, sep_assoc] at hRp
    have t : ((Eq mHz ⋆ (LeanObjHdr.bytesRep.atPtr p po.hdr ⋆ _)) ⋆ Eq mF2') m :=
      sep_iff.mpr ⟨mTZ, mF2', hu1, hd1, sep_iff.mpr ⟨mHz, mP', hu2, hd2, rfl, hRp⟩, rfl⟩
    have hpoUp : UpHdrAt m p po.hdr := by sep_pick t
    have := upHdrAt_det ⟨R0, hR0⟩ hpoUp; rw [this, hrc0] at hrcNe; exact hrcNe rfl
  have hHeapHdrEq : ∀ {H_heap : LkHeapMap} {H_persist : LkPersistMap} {F2 : Mem 64 → Prop}
      {eo2 : LkHeapObj}, (LkTwoZoneInv rt H_heap H_persist ⋆ F2) m →
      H_heap p = some eo2 → eo2.hdr = o.hdr := by
    intro H_heap H_persist F2 eo2 htz hhp
    obtain ⟨mTZ, mF2', hu1, hd1, ⟨_, hZ'⟩, _⟩ := sep_iff.mp htz
    obtain ⟨mHz, mP', hu2, hd2, hHz, _⟩ := sep_iff.mp hZ'
    rcases hHz with ⟨_, _, _, addrs, _, _, _, _, _, hdom, _, _, _, _, _, _, _, _, hmHz⟩
    have aux : ∀ {as : List (BitVec 64)} {m0 : Mem 64},
        p ∈ as → lkHeapObjsMem H_heap as m0 → ∃ R, (eo2.atPtr p ⋆ R) m0 := by
      intro as; induction as with
      | nil => intro _ hm; cases hm
      | cons a as ih =>
        intro m0 hm hpm0; dsimp only [lkHeapObjsMem] at hpm0
        rcases List.mem_cons.mp hm with rfl | hm'
        · rw [hhp] at hpm0; exact ⟨_, hpm0⟩
        · obtain ⟨ma, mb, hu, hd, _, hmb⟩ := sep_iff.mp hpm0
          obtain ⟨R, hR⟩ := ih hm' hmb
          have t : (Eq ma ⋆ (eo2.atPtr p ⋆ R)) m0 := sep_iff.mpr ⟨ma, mb, hu, hd, rfl, hR⟩
          rw [← sep_assoc, sep_comm (Eq ma), sep_assoc] at t; exact ⟨_, t⟩
    obtain ⟨mL, mQ, huQ, hdQ, hL, _⟩ := sep_iff.mp hmHz
    obtain ⟨mP0, mO0, huO, hdO, _, hO0⟩ := sep_iff.mp hL
    obtain ⟨Ro, hRo⟩ := aux ((hdom p).mp ⟨eo2, hhp⟩) hO0
    have t : (((((Eq mP0 ⋆ (eo2.atPtr p ⋆ Ro)) ⋆ Eq mQ) ⋆ Eq mP') ⋆ Eq mF2')) m :=
      sep_iff.mpr ⟨mTZ, mF2', hu1, hd1,
        sep_iff.mpr ⟨mHz, mP', hu2, hd2,
          sep_iff.mpr ⟨mL, mQ, huQ, hdQ,
            sep_iff.mpr ⟨mP0, mO0, huO, hdO, rfl, hRo⟩, rfl⟩, rfl⟩, rfl⟩
    have h2 : ∃ R, (eo2.atPtr p ⋆ R) m := by sep_pick t
    obtain ⟨R2, hR2⟩ := h2; dsimp only [LkHeapObj.atPtr] at hR2
    exact upHdrAt_det (by sep_pick hR2) ⟨R0, hR0⟩
  have hQstep : ∀ m', (LeanObjHdr.bytesRep.atPtr p (lkDecRc1 o.hdr) ⋆ Eq mR) m' →
      Q (0#32, ()) m' := by
    intro m' hm'
    rcases hDec with (hSpec | hUnc) | hNf
    · rcases hSpec with ⟨H_heap, H_persist, F2, htz, hbr⟩
      obtain ⟨mF2, htzT, hF2⟩ := sep_tighten_r htz
      rcases hbr with ⟨po, hpo, _⟩ | ⟨hcond, hcont⟩ | ⟨eo2, _, _, hhp, hlr, _⟩
      · exact False.elim (hPersistAbs htz hpo)
      · rcases hcond with h0 | hs | ⟨eo2, hhp, _⟩
        · exact absurd (Or.inl h0) hbad
        · exact absurd (Or.inr hs) hbad
        · have heo2 := hHeapHdrEq htz hhp
          obtain ⟨htz', hdel'⟩ := lkTwoZoneInv_decSharedAt_hdr hhp htzT (heo2 ▸ hmR) (heo2 ▸ hm')
          obtain ⟨ma, _, hu, hd, ha, rfl⟩ := sep_iff.mp htz'
          exact hcont m' hdel' (sep_iff.mpr ⟨ma, mF2, hu, hd, ha, hF2⟩)
      · have heo2 := hHeapHdrEq htz hhp; rw [heo2, hnl] at hlr; cases hlr
    · rcases hUnc with ⟨H_heap, H_persist, F2, htz, hbr⟩
      obtain ⟨mF2, htzT, hF2⟩ := sep_tighten_r htz
      rcases hbr with ⟨po, hpo, _⟩ | ⟨hcond, hcont⟩ | ⟨eo2, _, _, hhp, hlr, _⟩
      · exact False.elim (hPersistAbs htz hpo)
      · rcases hcond with h0 | hs | ⟨eo2, hhp, _⟩
        · exact absurd (Or.inl h0) hbad
        · exact absurd (Or.inr hs) hbad
        · have heo2 := hHeapHdrEq htz hhp
          obtain ⟨htz', _⟩ := lkTwoZoneInv_decSharedAt_hdr hhp htzT (heo2 ▸ hmR) (heo2 ▸ hm')
          obtain ⟨ma, _, hu, hd, ha, rfl⟩ := sep_iff.mp htz'
          exact hcont m' (sep_iff.mpr ⟨ma, mF2, hu, hd, ha, hF2⟩)
      · have heo2 := hHeapHdrEq htz hhp; rw [heo2, hnl] at hlr; cases hlr
    · dsimp only [lkDecNonFreeSpec] at hNf; rw [ite_eq_right hbad] at hNf
      rcases hNf with ⟨hdr2, R2, _, hm2, hk2⟩
      have heqH : hdr2 = o.hdr := upHdrAt_det ⟨R2, hm2⟩ ⟨R0, hR0⟩; subst heqH
      have h1 : (R2 ⋆ LeanObjHdr.bytesRep.atPtr p o.hdr) m := by rwa [sep_comm] at hm2
      have h2 := sep_hdr_replace h1 hmR hm'
      exact hk2 m' (by rwa [sep_comm] at h2)
  refine Or.inr ?_; dsimp only [lkDecNonFreeSpec]; rw [ite_eq_right hbad]
  refine ⟨o.hdr, Eq mR, hnl, hmR, fun m' hm' => ?_⟩
  have hrcNe' : (lkDecRc1 o.hdr).rc ≠ 0#32 := lkDecRc1_never_zero hrcNe
  have hhdrEq : lkDecRc1 o.hdr = { o.hdr with rc := (lkDecRc1 o.hdr).rc } := by
    unfold lkDecRc1; split
    · rfl
    · split <;> rfl
  have hcore' := lkLiveHeapInvCore_update_rc ho hrcNe' hcore hmR (hhdrEq ▸ hm')
  rw [← hhdrEq] at hcore'
  refine ⟨hQstep m' hm', rfl, hcore', fun hst => ?_, ⟨mR, hmR, hm'⟩⟩
  rw [lkRcIsStickyDrop_decRc1_eq hst] at hm'
  obtain ⟨mA, _, hu1, _, hA1, rfl⟩ := sep_iff.mp hmR
  obtain ⟨mB, _, hu2, _, hB2, rfl⟩ := sep_iff.mp hm'
  rw [← hu1, ← hu2, hA1.symm.trans hB2]

/-- Scalar / null `lk_dec` no-op transition across all 3 branches of `lkDecCoreSpec`. -/
theorem lkDecCoreSpec_scalar_noop {rt p : BitVec 64} {m : Mem 64} {Q : Post [i32]}
    (hsc : p = 0#64 ∨ isTaggedScalar p = true)
    (hDec : lkDecCoreSpec (rt, p, ()) m Q (fun _ _ _ _ => False)) :
    lkDecCoreSpec (rt, p, ()) m (fun r m' => Q r m' ∧ m' = m) (fun _ _ _ _ => False) := by
  have hQ0 : Q (0#32, ()) m := by
    rcases hDec with (hSpec | hUnc) | hNf
    · rcases hSpec with ⟨H_heap, H_persist, F2, htz, hbr⟩
      obtain ⟨_, _, _, _, ⟨_, hZ⟩, _⟩ := sep_iff.mp htz
      obtain ⟨_, _, _, _, hHz, ⟨_, _, _, hwfP, _⟩⟩ := sep_iff.mp hZ
      rcases hbr with ⟨po, hpo, _⟩ | ⟨_, hcont⟩ | ⟨eo, _, _, hhp, _⟩
      · have hw := hwfP p po hpo
        rcases hsc with rfl | hs
        · exact absurd rfl hw.1
        · rw [hw.2.1] at hs; cases hs
      · rcases hHz with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwfZ, _, _⟩
        have hnone : H_heap p = none := by
          cases hp : H_heap p with
          | none => rfl
          | some eo =>
            have hw := hwfZ p eo (Or.inl hp)
            rcases hsc with rfl | hs
            · exact absurd rfl hw.1
            · rw [hw.2.1] at hs; cases hs
        have heq : H_heap.decSharedAt p = H_heap := by unfold LkHeapMap.decSharedAt; rw [hnone]
        exact hcont m (fun _ h => h) (heq.symm ▸ htz)
      · rcases hHz with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwfZ, _, _⟩
        have hw := hwfZ p eo (Or.inl hhp)
        rcases hsc with rfl | hs
        · exact absurd rfl hw.1
        · rw [hw.2.1] at hs; cases hs
    · rcases hUnc with ⟨H_heap, H_persist, F2, htz, hbr⟩
      obtain ⟨_, _, _, _, ⟨_, hZ⟩, _⟩ := sep_iff.mp htz
      obtain ⟨_, _, _, _, hHz, ⟨_, _, _, hwfP, _⟩⟩ := sep_iff.mp hZ
      rcases hbr with ⟨po, hpo, _⟩ | ⟨_, hcont⟩ | ⟨eo, _, _, hhp, _⟩
      · have hw := hwfP p po hpo
        rcases hsc with rfl | hs
        · exact absurd rfl hw.1
        · rw [hw.2.1] at hs; cases hs
      · rcases hHz with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwfZ, _, _⟩
        have hnone : H_heap p = none := by
          cases hp : H_heap p with
          | none => rfl
          | some eo =>
            have hw := hwfZ p eo (Or.inl hp)
            rcases hsc with rfl | hs
            · exact absurd rfl hw.1
            · rw [hw.2.1] at hs; cases hs
        have heq : H_heap.decSharedAt p = H_heap := by unfold LkHeapMap.decSharedAt; rw [hnone]
        exact hcont m (heq.symm ▸ htz)
      · rcases hHz with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwfZ, _, _⟩
        have hw := hwfZ p eo (Or.inl hhp)
        rcases hsc with rfl | hs
        · exact absurd rfl hw.1
        · rw [hw.2.1] at hs; cases hs
    · dsimp only [lkDecNonFreeSpec] at hNf; rwa [ite_eq_left hsc] at hNf
  refine Or.inr ?_; dsimp only [lkDecNonFreeSpec]; rw [ite_eq_left hsc]; exact ⟨hQ0, rfl⟩

/-! ## 3. Same-`live` Preservation on `sfOpsDenEnvFramedWf` -/

theorem cvalHeapOf_same_live {rt opsPtr : BitVec 64} {H : LkHeapMap}
    {regs regs' : List RegionEntry} {live : AllocMap} {mR m m' : Mem 64}
    (hH : (lkConcreteHeapDen rt).cvalHeapOf opsPtr m H)
    (hm : (MultiHeapInv rt regs live ⋆ Eq mR) m)
    (hm' : (MultiHeapInv rt regs' live ⋆ Eq mR) m') :
    (lkConcreteHeapDen rt).cvalHeapOf opsPtr m' H := by
  rcases hH with ⟨errBuf, F, hsep⟩
  have h1 : (LkLiveHeapInvCore rt H ⋆ (cell (t := i32) (opsPtr + 48#64) errBuf ⋆ F)) m := by
    rwa [sep_assoc] at hsep
  have h2 := lkLiveHeapInvCore_same_live h1 hm hm'
  rw [← sep_assoc] at h2; exact ⟨errBuf, F, h2⟩

theorem sfOpsDenEnvFramedWf_same_live {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr : BitVec 64} {H0 : LkHeapMap} {Roots : BitVec 64 → Prop}
    {ExtFrame KeepMeta : Mem 64 → Prop} {lkenv : LkEnv}
    {regs regs' : List RegionEntry} {live : AllocMap} {mR m m' : Mem 64}
    (hKmF : KeepMetaOnFrame rt ExtFrame KeepMeta)
    (hEnv : sfOpsDenEnvFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta false m envPtr lkenv)
    (hm : (MultiHeapInv rt regs live ⋆ Eq mR) m)
    (hm' : (MultiHeapInv rt regs' live ⋆ Eq mR) m') :
    sfOpsDenEnvFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta false m' envPtr lkenv := by
  rcases hEnv with ⟨H, errBuf, pad, F, es, cap, len, tomb, ver, upGen, qi, tl, slots,
    hLe, hKm, hsep, _⟩
  have hSep1 : (SfEnvLiveCoreAt rt H envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
      (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) m := by
    have e : (SfEnvLiveCoreAt rt H envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
        lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F) =
      (SfEnvLiveCoreAt rt H envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) := by ac_rfl
    exact e ▸ hsep
  obtain ⟨mS, mRest, hu, hd, hS, hRest⟩ := sep_iff.mp hSep1
  rcases hS with ⟨regs0, live0, rm0, addrsH0, hnd, hdom, hwf, hne, hqi, htl, hsl, hc0, hcne,
    hcnt, hpwf, hsnd, hcmp, hunu, hmS⟩
  let Ptail := (lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrsH0 ⋆ LkDelStackIdleMem rm0 live0 ⋆
    (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
     (if cap = 0#64 then emp
      else lkEnvSlots es slots ⋆
           region (es + BitVec.ofNat 64 (cap.toNat * 32))
             (allocCap (cap.toNat * 32) - cap.toNat * 32)))) ⋆
    (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
      addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)
  have hM0 : (MultiHeapInv rt regs0 live0 ⋆ Ptail) m := by
    have t : ((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrsH0 ⋆
        LkDelStackIdleMem rm0 live0 ⋆
        (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
         (if cap = 0#64 then emp
          else lkEnvSlots es slots ⋆
               region (es + BitVec.ofNat 64 (cap.toNat * 32))
                 (allocCap (cap.toNat * 32) - cap.toNat * 32)))) ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) m :=
      sep_iff.mpr ⟨mS, mRest, hu, hd, hmS, hRest⟩
    have e : ((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrsH0 ⋆
        LkDelStackIdleMem rm0 live0 ⋆
        (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
         (if cap = 0#64 then emp
          else lkEnvSlots es slots ⋆
               region (es + BitVec.ofNat 64 (cap.toNat * 32))
                 (allocCap (cap.toNat * 32) - cap.toNat * 32)))) ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) =
      (MultiHeapInv rt regs0 live0 ⋆ Ptail) := by dsimp only [Ptail]; ac_rfl
    exact e ▸ t
  obtain ⟨mR0, hmR0, hP0⟩ := sep_tighten_r hM0
  obtain ⟨rfl, rfl, rfl⟩ := multiHeapInv_det_split hmR0 hm
  obtain ⟨mMH', _, hu', hd', hMH', rfl⟩ := sep_iff.mp hm'
  have hKm' : KeepMeta m' := by
    have hP0F : (ExtFrame ⋆
        (lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrsH0 ⋆ LkDelStackIdleMem rm0 live0 ⋆
         (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
          (if cap = 0#64 then emp
           else lkEnvSlots es slots ⋆
                region (es + BitVec.ofNat 64 (cap.toNat * 32))
                  (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆
         lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
           addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ F)) mR0 := by
      have e : Ptail = (ExtFrame ⋆
          (lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrsH0 ⋆ LkDelStackIdleMem rm0 live0 ⋆
           (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
            (if cap = 0#64 then emp
             else lkEnvSlots es slots ⋆
                  region (es + BitVec.ofNat 64 (cap.toNat * 32))
                    (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆
           lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
             addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ F)) := by
        dsimp only [Ptail]; ac_rfl
      exact e ▸ hP0
    obtain ⟨mF, mTail, huF, hdF, hFm, _⟩ := sep_iff.mp hP0F
    have hPre : (MultiHeapInv rt regs0 live0 ⋆ Eq mF ⋆ Eq mTail) m := by
      obtain ⟨mMH0, _, hu0, hd0, hMH0, rfl⟩ := sep_iff.mp hmR0
      have t : (MultiHeapInv rt regs0 live0 ⋆ (Eq mF ⋆ Eq mTail)) m :=
        sep_iff.mpr ⟨mMH0, mR0, hu0, hd0, hMH0, sep_iff.mpr ⟨mF, mTail, huF, hdF, rfl, rfl⟩⟩
      rwa [← sep_assoc] at t
    have hPost : (MultiHeapInv rt regs' live0 ⋆ Eq mF ⋆ Eq mTail) m' := by
      have t : (MultiHeapInv rt regs' live0 ⋆ (Eq mF ⋆ Eq mTail)) m' :=
        sep_iff.mpr ⟨mMH', mR0, hu', hd', hMH', sep_iff.mpr ⟨mF, mTail, huF, hdF, rfl, rfl⟩⟩
      rwa [← sep_assoc] at t
    exact hKmF.same_live hFm hPre hPost hKm
  have hM' : (MultiHeapInv rt regs' live0 ⋆ Ptail) m' :=
    sep_iff.mpr ⟨mMH', mR0, hu', hd', hMH', hP0⟩
  have hsep' : (SfEnvLiveCoreAt rt H envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
      lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F) m' := by
    have h2 : (((MultiHeapInv rt regs' live0 ⋆ lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrsH0 ⋆
        LkDelStackIdleMem rm0 live0 ⋆
        (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
         (if cap = 0#64 then emp
          else lkEnvSlots es slots ⋆
               region (es + BitVec.ofNat 64 (cap.toNat * 32))
                 (allocCap (cap.toNat * 32) - cap.toNat * 32))))) ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) m' := by
      have e : (MultiHeapInv rt regs' live0 ⋆ Ptail) =
        (((MultiHeapInv rt regs' live0 ⋆ lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrsH0 ⋆
          LkDelStackIdleMem rm0 live0 ⋆
          (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
           (if cap = 0#64 then emp
            else lkEnvSlots es slots ⋆
                 region (es + BitVec.ofNat 64 (cap.toNat * 32))
                   (allocCap (cap.toNat * 32) - cap.toNat * 32))))) ⋆
          (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
            addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) := by
        dsimp only [Ptail]; ac_rfl
      exact e ▸ hM'
    have h3 := sep_mono (P' := SfEnvLiveCoreAt rt H envPtr lkenv es cap len tomb ver upGen qi tl
      slots) (fun _ hc => ⟨regs', live0, rm0, addrsH0, hnd, hdom, hwf, hne, hqi, htl, hsl, hc0,
        hcne, hcnt, hpwf, hsnd, hcmp, hunu, hc⟩) h2
    have e3 : (SfEnvLiveCoreAt rt H envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) =
      (SfEnvLiveCoreAt rt H envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
        lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F) := by ac_rfl
    exact e3 ▸ h3
  exact ⟨H, errBuf, pad, F, es, cap, len, tomb, ver, upGen, qi, tl, slots,
    hLe, hKm', hsep', fun h => absurd h (by decide)⟩

/-! ## 4. Factored `CValHeapFaithful` Components & Complete 11/11 Instantiation -/

/-- Fast kernel-verified non-membership helper for `lkAddDeclIndFullFns.map Fn.name`. -/
theorem notin_lkAddDeclIndFullFns_of_any_false (f : Sym)
    (h : lkAddDeclIndFullFns.any (fun fn => fn.name == f) = false) :
    f ∉ lkAddDeclIndFullFns.map Fn.name := by
  intro hm
  obtain ⟨fn, hfn, hnm⟩ := List.mem_map.mp hm
  have ht : lkAddDeclIndFullFns.any (fun fn => fn.name == f) = true :=
    List.any_eq_true.mpr ⟨fn, hfn, beq_iff_eq.mpr hnm⟩
  rw [ht] at h; cases h

private theorem sfOpsDen_err_zero_core {rt opsPtr envPtr : BitVec 64} {addrs : LkTcCallbackAddrs}
    {H : LkHeapMap} {ExtFrame KeepMeta F : Mem 64 → Prop} {lkenv : LkEnv}
    {errBuf pad oldE : BitVec 32} {es cap len tomb ver upGen : BitVec 64}
    {qi tl : BitVec 32} {slots : List LkEnvSlot} {m mw mR : Mem 64}
    (hKmF : KeepMetaOnFrame rt ExtFrame KeepMeta)
    (hKm : KeepMeta m)
    (hsep : (SfEnvLiveCoreAt rt H envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
       lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
         addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
       ExtFrame ⋆ F) m)
    (hm : (cell (t := i32) (opsPtr + 48#64) oldE ⋆ Eq mR) m)
    (hmw : (cell (t := i32) (opsPtr + 48#64) 0#32 ⋆ Eq mR) mw) :
    KeepMeta mw ∧
    (SfEnvLiveCoreAt rt H envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
       lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
         addrs.isDefEqFn addrs.addIndFn addrs.tcCtx 0#32 pad ⋆
       ExtFrame ⋆ F) mw ∧
    ∃ regs live rm P0 P1 P2,
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ P0) m ∧
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ P1) mw ∧
      (cell (t := i32) (opsPtr + 48#64) 0#32 ⋆
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ P2)) mw := by
  let opsNoErr : Mem 64 → Prop :=
    cell64 opsPtr addrs.checkFn ⋆ cell64 (opsPtr + 8#64) addrs.ensureSortFn ⋆
    cell64 (opsPtr + 16#64) addrs.isPropFn ⋆ cell64 (opsPtr + 24#64) addrs.isDefEqFn ⋆
    cell64 (opsPtr + 32#64) addrs.addIndFn ⋆ cell64 (opsPtr + 40#64) addrs.tcCtx ⋆
    cell (t := i32) (opsPtr + 52#64) pad
  let Prest := SfEnvLiveCoreAt rt H envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
    opsNoErr ⋆ ExtFrame ⋆ F
  have h1 : (Prest ⋆ cell (t := i32) (opsPtr + 48#64) errBuf) m := by
    have h' := hsep; rw [lkAddDeclTcOpsMem_split_err_env] at h'
    have e : (SfEnvLiveCoreAt rt H envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
        (opsNoErr ⋆ cell (t := i32) (opsPtr + 48#64) errBuf) ⋆ ExtFrame ⋆ F) =
      (Prest ⋆ cell (t := i32) (opsPtr + 48#64) errBuf) := by dsimp only [Prest]; ac_rfl
    exact e ▸ h'
  have h2 := sep_cell32_replace h1 hm hmw
  have hsepW : (SfEnvLiveCoreAt rt H envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
      lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx 0#32 pad ⋆ ExtFrame ⋆ F) mw := by
    rw [lkAddDeclTcOpsMem_split_err_env]
    have e : (Prest ⋆ cell (t := i32) (opsPtr + 48#64) 0#32) =
      (SfEnvLiveCoreAt rt H envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
       (opsNoErr ⋆ cell (t := i32) (opsPtr + 48#64) 0#32) ⋆ ExtFrame ⋆ F) := by
      dsimp only [Prest]; ac_rfl
    exact e ▸ h2
  obtain ⟨mP, mC1, hu1, hd1, hP, hC1⟩ := sep_iff.mp h1
  have h2' := sep_cell32_replace (sep_iff.mpr ⟨mP, mC1, hu1, hd1, rfl, hC1⟩) hm hmw
  obtain ⟨_, mC2, hu2, hd2, rfl, hC2⟩ := sep_iff.mp h2'
  have hP' : (SfEnvLiveCoreAt rt H envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
      (ExtFrame ⋆ (opsNoErr ⋆ F))) mP := by
    have e : Prest = (SfEnvLiveCoreAt rt H envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
        (ExtFrame ⋆ (opsNoErr ⋆ F))) := by dsimp only [Prest]; ac_rfl
    exact e ▸ hP
  obtain ⟨mS, mEF, huS, hdS, hS, hEF⟩ := sep_iff.mp hP'
  rcases hS with ⟨regs, live, rm, addrsH, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmS⟩
  obtain ⟨mExt, mOF, huE, hdE, hExt, _⟩ := sep_iff.mp hEF
  obtain ⟨mMHRm, mSrest, huM, hdM, hMHRm, _⟩ := sep_iff.mp (show ((MultiHeapInv rt regs live ⋆
      lkRtMetaMem rt rm) ⋆
      (lkHeapObjsMem H addrsH ⋆ LkDelStackIdleMem rm live ⋆
       (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
        (if cap = 0#64 then emp
         else lkEnvSlots es slots ⋆
              region (es + BitVec.ofNat 64 (cap.toNat * 32))
                (allocCap (cap.toNat * 32) - cap.toNat * 32))))) mS by
    have e : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆
        LkDelStackIdleMem rm live ⋆
        (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
         (if cap = 0#64 then emp
          else lkEnvSlots es slots ⋆
               region (es + BitVec.ofNat 64 (cap.toNat * 32))
                 (allocCap (cap.toNat * 32) - cap.toNat * 32)))) =
      ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm) ⋆
        (lkHeapObjsMem H addrsH ⋆ LkDelStackIdleMem rm live ⋆
         (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
          (if cap = 0#64 then emp
           else lkEnvSlots es slots ⋆
                region (es + BitVec.ofNat 64 (cap.toNat * 32))
                  (allocCap (cap.toNat * 32) - cap.toNat * 32))))) := by ac_rfl
    exact e ▸ hmS)
  obtain ⟨mMH, mRm, huMR, hdMR, hMH, hRm⟩ := sep_iff.mp hMHRm
  have hPre : (MultiHeapInv rt regs live ⋆ Eq mExt ⋆ (Eq mRm ⋆ Eq mSrest ⋆ Eq mOF ⋆ Eq mC1)) m := by
    have t : ((((MultiHeapInv rt regs live ⋆ Eq mRm) ⋆ Eq mSrest) ⋆ (Eq mExt ⋆ Eq mOF)) ⋆
      Eq mC1) m :=
      sep_iff.mpr ⟨mP, mC1, hu1, hd1,
        sep_iff.mpr ⟨mS, mEF, huS, hdS,
          sep_iff.mpr ⟨mMHRm, mSrest, huM, hdM, sep_iff.mpr ⟨mMH, mRm, huMR, hdMR, hMH, rfl⟩, rfl⟩,
          sep_iff.mpr ⟨mExt, mOF, huE, hdE, rfl, rfl⟩⟩, rfl⟩
    have e : ((((MultiHeapInv rt regs live ⋆ Eq mRm) ⋆ Eq mSrest) ⋆ (Eq mExt ⋆ Eq mOF)) ⋆ Eq mC1) =
      (MultiHeapInv rt regs live ⋆ Eq mExt ⋆ (Eq mRm ⋆ Eq mSrest ⋆ Eq mOF ⋆ Eq mC1)) := by ac_rfl
    exact e ▸ t
  have hPost : (MultiHeapInv rt regs live ⋆ Eq mExt ⋆ (Eq mRm ⋆ Eq mSrest ⋆ Eq mOF ⋆ Eq mC2)) mw :=
    by
    have t : ((((MultiHeapInv rt regs live ⋆ Eq mRm) ⋆ Eq mSrest) ⋆ (Eq mExt ⋆ Eq mOF)) ⋆
      Eq mC2) mw :=
      sep_iff.mpr ⟨mP, mC2, hu2, hd2,
        sep_iff.mpr ⟨mS, mEF, huS, hdS,
          sep_iff.mpr ⟨mMHRm, mSrest, huM, hdM, sep_iff.mpr ⟨mMH, mRm, huMR, hdMR, hMH, rfl⟩, rfl⟩,
          sep_iff.mpr ⟨mExt, mOF, huE, hdE, rfl, rfl⟩⟩, rfl⟩
    have e : ((((MultiHeapInv rt regs live ⋆ Eq mRm) ⋆ Eq mSrest) ⋆ (Eq mExt ⋆ Eq mOF)) ⋆ Eq mC2) =
      (MultiHeapInv rt regs live ⋆ Eq mExt ⋆ (Eq mRm ⋆ Eq mSrest ⋆ Eq mOF ⋆ Eq mC2)) := by ac_rfl
    exact e ▸ t
  have hKmW : KeepMeta mw := hKmF hExt hPre hPost (fun _ _ hlv _ => hlv) hKm
  have hMHPre : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
      (Eq mSrest ⋆ Eq mEF ⋆ Eq mC1)) m := by
    have t : (((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm) ⋆ Eq mSrest) ⋆ Eq mEF ⋆ Eq mC1) m :=
      by
      have t0 : ((((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm) ⋆ Eq mSrest) ⋆ Eq mEF) ⋆
        Eq mC1) m :=
        sep_iff.mpr ⟨mP, mC1, hu1, hd1,
          sep_iff.mpr ⟨mS, mEF, huS, hdS,
            sep_iff.mpr ⟨mMHRm, mSrest, huM, hdM,
              sep_iff.mpr ⟨mMH, mRm, huMR, hdMR, hMH, hRm⟩, rfl⟩, rfl⟩, rfl⟩
      have e : ((((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm) ⋆ Eq mSrest) ⋆ Eq mEF) ⋆ Eq mC1) =
        (((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm) ⋆ Eq mSrest) ⋆ Eq mEF ⋆ Eq mC1) :=
          by ac_rfl
      exact e ▸ t0
    have e : (((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm) ⋆ Eq mSrest) ⋆ Eq mEF ⋆ Eq mC1) =
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ (Eq mSrest ⋆ Eq mEF ⋆ Eq mC1)) := by ac_rfl
    exact e ▸ t
  have hMHPost : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
      (Eq mSrest ⋆ Eq mEF ⋆ Eq mC2)) mw := by
    have t0 : ((((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm) ⋆ Eq mSrest) ⋆ Eq mEF) ⋆
      Eq mC2) mw :=
      sep_iff.mpr ⟨mP, mC2, hu2, hd2,
        sep_iff.mpr ⟨mS, mEF, huS, hdS,
          sep_iff.mpr ⟨mMHRm, mSrest, huM, hdM,
            sep_iff.mpr ⟨mMH, mRm, huMR, hdMR, hMH, hRm⟩, rfl⟩, rfl⟩, rfl⟩
    have e : ((((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm) ⋆ Eq mSrest) ⋆ Eq mEF) ⋆ Eq mC2) =
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ (Eq mSrest ⋆ Eq mEF ⋆ Eq mC2)) := by ac_rfl
    exact e ▸ t0
  have hDisjPost : (cell (t := i32) (opsPtr + 48#64) 0#32 ⋆
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ (Eq mSrest ⋆ Eq mEF))) mw := by
    have t0 : ((((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm) ⋆ Eq mSrest) ⋆ Eq mEF) ⋆
        cell (t := i32) (opsPtr + 48#64) 0#32) mw :=
      sep_iff.mpr ⟨mP, mC2, hu2, hd2,
        sep_iff.mpr ⟨mS, mEF, huS, hdS,
          sep_iff.mpr ⟨mMHRm, mSrest, huM, hdM,
            sep_iff.mpr ⟨mMH, mRm, huMR, hdMR, hMH, hRm⟩, rfl⟩, rfl⟩, hC2⟩
    have e : ((((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm) ⋆ Eq mSrest) ⋆ Eq mEF) ⋆
        cell (t := i32) (opsPtr + 48#64) 0#32) =
      (cell (t := i32) (opsPtr + 48#64) 0#32 ⋆
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ (Eq mSrest ⋆ Eq mEF))) := by ac_rfl
    exact e ▸ t0
  exact ⟨hKmW, hsepW, regs, live, rm, _, _, _, hMHPre, hMHPost, hDisjPost⟩

private theorem sfOpsDen_dec_nonLast {rt opsPtr envPtr o : BitVec 64} {addrs : LkTcCallbackAddrs}
    {H0 H : LkHeapMap} {obj : LkHeapObj} {Roots : BitVec 64 → Prop}
    {ExtFrame KeepMeta F : Mem 64 → Prop} {lkenv : LkEnv}
    {errBuf pad : BitVec 32} {es cap len tomb ver upGen : BitVec 64}
    {qi tl : BitVec 32} {slots : List LkEnvSlot} {rest : List (BitVec 64)}
    {m : Mem 64} {Q : Post [i32]}
    (hKmF : KeepMetaOnFrame rt ExtFrame KeepMeta)
    (hLe : LkHeapLeOn (HeapReach H0 Roots) H0 H) (hKm : KeepMeta m)
    (hsep : (SfEnvLiveCoreAt rt H envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
       lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
         addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
       ExtFrame ⋆ F) m)
    (hPinOwn : ∀ regs live rm R, rm.delCap < 2 ^ 64 →
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m → ExtraLivePinSafe rt H rm live m)
    (ho : H o = some obj) (hnl : lkRcIsLastRef obj.hdr.rc = false)
    (hRest : OwnedDropChain (SfProtected H0 Roots H slots)
      (H.insert o { obj with hdr := lkDecRc1 obj.hdr }) rest)
    (hDec : lkDecCoreSpec (rt, o, ()) m Q (fun _ _ _ _ => False)) :
    lkDecCoreSpec (rt, o, ()) m
      (fun r m1 => Q r m1 ∧
        sfOpsDenEnvFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta false m1 envPtr lkenv ∧
        sfOpsDenOwnFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta false m1 envPtr lkenv rest)
      (fun _ _ _ _ => False) := by
  have hSep1 : (SfEnvLiveCoreAt rt H envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
      (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) m := by
    have e : (SfEnvLiveCoreAt rt H envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
        lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F) =
      (SfEnvLiveCoreAt rt H envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) := by ac_rfl
    exact e ▸ hsep
  obtain ⟨mS, mRest, huS, hdS, hS, hRestM⟩ := sep_iff.mp hSep1
  rcases hS with ⟨regs, live, rm, addrsH, hnd, hdom, hwf, hne, hqi, htl, hsl, hc0, hcne,
    hcnt, hpwf, hsnd, hcmp, hunu, hmS⟩
  let Pouter := LkDelStackIdleMem rm live ⋆
    (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
     (if cap = 0#64 then emp
      else lkEnvSlots es slots ⋆
           region (es + BitVec.ofNat 64 (cap.toNat * 32))
             (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆
    (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
      addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)
  have hCoreM : (LkLiveHeapInvCore rt H ⋆ Pouter) m := by
    obtain ⟨mCD, mE, hu1, hd1, hCD, hE⟩ := sep_iff.mp hmS
    obtain ⟨mC, mD, hu2, hd2, hC, hD⟩ := sep_iff.mp hCD
    have hCore : LkLiveHeapInvCore rt H mC := ⟨regs, live, rm, addrsH, hnd, hdom, hwf, hC⟩
    have t : (((LkLiveHeapInvCore rt H ⋆ LkDelStackIdleMem rm live) ⋆
        (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
         (if cap = 0#64 then emp
          else lkEnvSlots es slots ⋆
               region (es + BitVec.ofNat 64 (cap.toNat * 32))
                 (allocCap (cap.toNat * 32) - cap.toNat * 32)))) ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) m :=
      sep_iff.mpr ⟨mS, mRest, huS, hdS,
        sep_iff.mpr ⟨mCD, mE, hu1, hd1, sep_iff.mpr ⟨mC, mD, hu2, hd2, hCore, hD⟩, hE⟩, hRestM⟩
    have e : (((LkLiveHeapInvCore rt H ⋆ LkDelStackIdleMem rm live) ⋆
        (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
         (if cap = 0#64 then emp
          else lkEnvSlots es slots ⋆
               region (es + BitVec.ofNat 64 (cap.toNat * 32))
                 (allocCap (cap.toNat * 32) - cap.toNat * 32)))) ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) =
      (LkLiveHeapInvCore rt H ⋆ Pouter) := by dsimp only [Pouter]; ac_rfl
    exact e ▸ t
  have hStep := lkDecCoreSpec_nonLastRef_step ho hnl hCoreM hDec
  exact lkDecCoreSpec_mono _ _ _ _ _ _ hStep fun r m1 ⟨hq, _, _, _, mR, hmR, hm1⟩ => by
    let H' := H.insert o { obj with hdr := lkDecRc1 obj.hdr }
    have hLeStep : H ⊆_heap H' := lkHeapLe_of_dec ho
    have hhdrEq : lkDecRc1 obj.hdr = { obj.hdr with rc := (lkDecRc1 obj.hdr).rc } := by
      unfold lkDecRc1; split
      · rfl
      · split <;> rfl
    have hrcNe' : (lkDecRc1 obj.hdr).rc ≠ 0#32 := lkDecRc1_never_zero (hwf o obj ho).2.2.2.1
    have hmemO : o ∈ addrsH := (hdom o).mp ⟨obj, ho⟩
    let Pout := MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ Pouter
    have h1 : (lkHeapObjsMem H addrsH ⋆ Pout) m := by
      have t : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆
          LkDelStackIdleMem rm live ⋆
          (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
           (if cap = 0#64 then emp
            else lkEnvSlots es slots ⋆
                 region (es + BitVec.ofNat 64 (cap.toNat * 32))
                   (allocCap (cap.toNat * 32) - cap.toNat * 32)))) ⋆
          (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
            addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) m :=
        sep_iff.mpr ⟨mS, mRest, huS, hdS, hmS, hRestM⟩
      have e : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆
          LkDelStackIdleMem rm live ⋆
          (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
           (if cap = 0#64 then emp
            else lkEnvSlots es slots ⋆
                 region (es + BitVec.ofNat 64 (cap.toNat * 32))
                   (allocCap (cap.toNat * 32) - cap.toNat * 32)))) ⋆
          (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
            addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) =
        (lkHeapObjsMem H addrsH ⋆ Pout) := by dsimp only [Pout, Pouter]; ac_rfl
      exact e ▸ t
    have h2 := lkHeapObjsMem_replace_hdr_env (rc' := (lkDecRc1 obj.hdr).rc) hnd hmemO ho h1
      hmR (hhdrEq ▸ hm1)
    rw [← hhdrEq] at h2
    have hKm1 : KeepMeta m1 := by
      obtain ⟨mO1, mP, huP, hdP, hO1, hP⟩ := sep_iff.mp h1
      have h2' := lkHeapObjsMem_replace_hdr_env (rc' := (lkDecRc1 obj.hdr).rc) hnd hmemO ho
        (sep_iff.mpr ⟨mO1, mP, huP, hdP, hO1, rfl⟩) hmR (hhdrEq ▸ hm1)
      obtain ⟨mO2, _, huP2, hdP2, _, rfl⟩ := sep_iff.mp h2'
      have hPm : (MultiHeapInv rt regs live ⋆ ExtFrame ⋆
          (lkRtMetaMem rt rm ⋆ LkDelStackIdleMem rm live ⋆
           (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
            (if cap = 0#64 then emp
             else lkEnvSlots es slots ⋆
                  region (es + BitVec.ofNat 64 (cap.toNat * 32))
                    (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆
           lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
             addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ F)) mP := by
        have e : Pout = (MultiHeapInv rt regs live ⋆ ExtFrame ⋆
            (lkRtMetaMem rt rm ⋆ LkDelStackIdleMem rm live ⋆
             (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
              (if cap = 0#64 then emp
               else lkEnvSlots es slots ⋆
                    region (es + BitVec.ofNat 64 (cap.toNat * 32))
                      (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆
             lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
               addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ F)) := by
          dsimp only [Pout, Pouter]; ac_rfl
        exact e ▸ hP
      obtain ⟨mMF, mTail, huMT, hdMT, hMF, _⟩ := sep_iff.mp hPm
      obtain ⟨mMH, mExt, huME, hdME, hMH, hExt⟩ := sep_iff.mp hMF
      have hPre : (MultiHeapInv rt regs live ⋆ Eq mExt ⋆ (Eq mTail ⋆ Eq mO1)) m := by
        have t : (Eq mO1 ⋆ ((MultiHeapInv rt regs live ⋆ Eq mExt) ⋆ Eq mTail)) m :=
          sep_iff.mpr ⟨mO1, mP, huP, hdP, rfl,
            sep_iff.mpr ⟨mMF, mTail, huMT, hdMT,
              sep_iff.mpr ⟨mMH, mExt, huME, hdME, hMH, rfl⟩, rfl⟩⟩
        have e : (Eq mO1 ⋆ ((MultiHeapInv rt regs live ⋆ Eq mExt) ⋆ Eq mTail)) =
          (MultiHeapInv rt regs live ⋆ Eq mExt ⋆ (Eq mTail ⋆ Eq mO1)) := by ac_rfl
        exact e ▸ t
      have hPost : (MultiHeapInv rt regs live ⋆ Eq mExt ⋆ (Eq mTail ⋆ Eq mO2)) m1 := by
        have t : (Eq mO2 ⋆ ((MultiHeapInv rt regs live ⋆ Eq mExt) ⋆ Eq mTail)) m1 :=
          sep_iff.mpr ⟨mO2, mP, huP2, hdP2, rfl,
            sep_iff.mpr ⟨mMF, mTail, huMT, hdMT,
              sep_iff.mpr ⟨mMH, mExt, huME, hdME, hMH, rfl⟩, rfl⟩⟩
        have e : (Eq mO2 ⋆ ((MultiHeapInv rt regs live ⋆ Eq mExt) ⋆ Eq mTail)) =
          (MultiHeapInv rt regs live ⋆ Eq mExt ⋆ (Eq mTail ⋆ Eq mO2)) := by ac_rfl
        exact e ▸ t
      exact hKmF hExt hPre hPost (fun _ _ hlv _ => hlv) hKm
    have hsep1 : (SfEnvLiveCoreAt rt H' envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
        lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F) m1 := by
      have h3 : (((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H' addrsH ⋆
          LkDelStackIdleMem rm live ⋆
          (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
           (if cap = 0#64 then emp
            else lkEnvSlots es slots ⋆
                 region (es + BitVec.ofNat 64 (cap.toNat * 32))
                   (allocCap (cap.toNat * 32) - cap.toNat * 32))))) ⋆
          (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
            addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) m1 := by
        have e : (lkHeapObjsMem H' addrsH ⋆ Pout) =
          (((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H' addrsH ⋆
            LkDelStackIdleMem rm live ⋆
            (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
             (if cap = 0#64 then emp
              else lkEnvSlots es slots ⋆
                   region (es + BitVec.ofNat 64 (cap.toNat * 32))
                     (allocCap (cap.toNat * 32) - cap.toNat * 32))))) ⋆
            (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
              addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) := by
          dsimp only [Pout, Pouter]; ac_rfl
        exact e ▸ h2
      have h4 : (SfEnvLiveCoreAt rt H' envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
          (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
            addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) m1 := by
        refine sep_mono (P' := SfEnvLiveCoreAt rt H' envPtr lkenv es cap len tomb ver upGen qi
          tl slots) (fun _ hc => ⟨regs, live, rm, addrsH, hnd, ?_, ?_, hne, hqi, htl, hsl, hc0,
          hcne, hcnt, hpwf, ?_, ?_, hunu, hc⟩) h3
        · intro q; by_cases hqo : q = o
          · subst hqo; simp [H', LkHeapMap.insert, hmemO]
          · simp [H', LkHeapMap.insert, hqo, hdom q]
        · intro q oq hq; by_cases hqo : q = o
          · subst hqo; simp only [H', LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
            subst hq
            have w := hwf q obj ho
            have hpayWf : obj.pay.Wf (lkDecRc1 obj.hdr) obj.cap := by
              rw [hhdrEq]; cases hp : obj.pay <;> rw [hp] at w <;> exact w.2.2.2.2.2.1
            have hcsWf : LkObjCsSzWf { obj with hdr := lkDecRc1 obj.hdr } := by
              rw [hhdrEq]; exact fun objs sc hp => w.2.2.2.2.2.2.1 objs sc hp
            exact ⟨w.1, w.2.1, w.2.2.1, hrcNe', w.2.2.2.2.1, hpayWf, hcsWf, w.2.2.2.2.2.2.2⟩
          · simp only [H', LkHeapMap.insert, hqo, ↓reduceIte] at hq; exact hwf q oq hq
        · intro ent hent hst
          obtain ⟨nm, ci, hnm, hh, hci, hcnm, hf⟩ := hsnd ent hent hst
          exact ⟨nm, ci, liveNameIn_mono hLeStep hnm, hh, liveCInfoIn_mono hLeStep hci, hcnm, hf⟩
        · intro nm ci hf
          obtain ⟨ent, hent, hst, hnm, hh, hci⟩ := hcmp nm ci hf
          exact ⟨ent, hent, hst, liveNameIn_mono hLeStep hnm, hh, liveCInfoIn_mono hLeStep hci⟩
      have e4 : (SfEnvLiveCoreAt rt H' envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
          (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
            addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) =
        (SfEnvLiveCoreAt rt H' envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
          lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
            addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F) := by ac_rfl
      exact e4 ▸ h4
    have hEnv1 : sfOpsDenEnvFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta false m1
        envPtr lkenv :=
      ⟨H', errBuf, pad, F, es, cap, len, tomb, ver, upGen, qi, tl, slots,
        hLe.trans hLeStep.to_on, hKm1, hsep1, fun h => absurd h (by decide)⟩
    refine ⟨hq, hEnv1, H', errBuf, pad, F, es, cap, len, tomb, ver, upGen, qi, tl, slots,
      hLe.trans hLeStep.to_on, hKm1, hsep1, fun h => absurd h (by decide),
      fun _ regs1 live1 rm1 R1 hDc1 hM1 => ?_,
      hRest.mono_prot (fun p hp => (sfProtected_eq_of_decAt ho p).mp hp)⟩
    have hmPre : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
        (Pouter ⋆ lkHeapObjsMem H addrsH)) m := by
      have e : (lkHeapObjsMem H addrsH ⋆ Pout) =
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ (Pouter ⋆ lkHeapObjsMem H addrsH)) := by
        dsimp only [Pout]; ac_rfl
      exact e ▸ h1
    have hmPost : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
        (Pouter ⋆ lkHeapObjsMem H' addrsH)) m1 := by
      have e : (lkHeapObjsMem H' addrsH ⋆ Pout) =
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ (Pouter ⋆ lkHeapObjsMem H' addrsH)) := by
        dsimp only [Pout]; ac_rfl
      exact e ▸ h2
    obtain ⟨_, _, R0, hR0⟩ := transfer_mh_rm_back hmPre hmPost hM1
    have hPinPre := hPinOwn regs1 live1 rm1 R0 hDc1 hR0
    obtain ⟨_, _, _, _, hMH1, _⟩ := sep_iff.mp (show (MultiHeapInv rt regs1 live1 ⋆
        (lkRtMetaMem rt rm1 ⋆ R1)) m1 by rwa [sep_assoc] at hM1)
    refine ⟨?_, ?_⟩
    · intro q c ⟨hlvQ, hNotH', hNotDel, hNotMpz'⟩ hdr regsQ rmQ Rq hHdrQ hrcNeQ
      have hqo : q ≠ o := fun heq => by subst heq; simp [H', LkHeapMap.insert] at hNotH'
      have hNotH : H q = none := by
        simp only [H', LkHeapMap.insert, hqo, ↓reduceIte] at hNotH'; exact hNotH'
      have hNotMpz : ∀ p oH, H p = some oH → oH.pay.mpzBuf? ≠ some (q, c) := by
        intro p oH hp
        by_cases hpo : p = o
        · subst hpo; rw [ho] at hp; cases hp
          exact hNotMpz' p { obj with hdr := lkDecRc1 obj.hdr } (by simp [H', LkHeapMap.insert])
        · exact hNotMpz' p oH (by simp [H', LkHeapMap.insert, hpo, hp])
      have hq16 := multiHeapInv_live_mod16 hMH1 hlvQ
      have ho16 := (hwf o obj ho).2.2.1
      have hDisjO : (LeanObjHdr.bytesRep.atPtr o (lkDecRc1 obj.hdr) ⋆
          (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
            (obj.pay.atPtr o obj.cap ⋆ lkHeapObjsMem (H'.erase o) (addrsH.erase o) ⋆ Pouter))) m1 :=
              by
        have hho' : H' o = some { obj with hdr := lkDecRc1 obj.hdr } := by
          simp [H', LkHeapMap.insert]
        obtain ⟨mO', mP', hu', hd', hO', hP'⟩ := sep_iff.mp h2
        have hsp := lkHeapObjsMem_split_elem hho' hnd hmemO hO'
        dsimp only [LkHeapObj.atPtr] at hsp
        have t : ((LeanObjHdr.bytesRep.atPtr o (lkDecRc1 obj.hdr) ⋆ obj.pay.atPtr o obj.cap ⋆
            lkHeapObjsMem (H'.erase o) (addrsH.erase o)) ⋆
            (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ Pouter)) m1 :=
          sep_iff.mpr ⟨mO', mP', hu', hd', hsp, hP'⟩
        have e : ((LeanObjHdr.bytesRep.atPtr o (lkDecRc1 obj.hdr) ⋆ obj.pay.atPtr o obj.cap ⋆
            lkHeapObjsMem (H'.erase o) (addrsH.erase o)) ⋆
            (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ Pouter)) =
          (LeanObjHdr.bytesRep.atPtr o (lkDecRc1 obj.hdr) ⋆
            (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
              (obj.pay.atPtr o obj.cap ⋆ lkHeapObjsMem (H'.erase o) (addrsH.erase o) ⋆ Pouter))) :=
                by
          ac_rfl
        exact e ▸ t
      obtain ⟨Rq0, hRq0⟩ := mh_rm_hdr_transfer_disj_aligned (len := 8) (by omega) (by omega) hqo
        (Nat.le_refl 8) (hasFixedDom_cell64 o obj.hdr.toWord)
        (hasFixedDom_cell64 o (lkDecRc1 obj.hdr).toWord) hmR hm1 hDisjO
        (by rcases transfer_mh_rm_back hmPre hmPost hM1 with ⟨_, rfl, _⟩; exact hHdrQ)
      exact hPinPre.1 q c ⟨hlvQ, hNotH, hNotDel, hNotMpz⟩ hdr regsQ rmQ Rq0
        (by rcases transfer_mh_rm_back hmPre hmPost hM1 with ⟨_, rfl, _⟩; exact hRq0) hrcNeQ
    · intro p oNew mpD lcap hoNew hmpNew
      by_cases hpo : p = o
      · subst hpo; simp only [H', LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hoNew
        subst hoNew; exact hPinPre.2 p obj mpD lcap ho hmpNew
      · simp only [H', LkHeapMap.insert, hpo, ↓reduceIte] at hoNew
        exact hPinPre.2 p oNew mpD lcap hoNew hmpNew

private theorem sfOpsDen_check_name_faithful {rt pool envPtr opsPtr nmP : BitVec 64}
    {addrs : LkTcCallbackAddrs} {H0 : LkHeapMap} {Roots : BitVec 64 → Prop}
    {ExtFrame KeepMeta : Mem 64 → Prop} {lkenv : LkEnv} {nm : LkName}
    {m : Mem 64} {Q : Post [i32]}
    (hEnv : sfOpsDenEnvFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta false m envPtr lkenv)
    (hNm : ∃ H, (lkConcreteHeapDen rt).cvalHeapOf opsPtr m H ∧ LiveNameIn H nmP nm)
    (hSpec : lkCheckNameSpec (pool, envPtr, nmP, ()) m Q (fun _ _ _ _ => False)) :
    lkCheckNameSpec (pool, envPtr, nmP, ()) m
      (fun (rc, ()) m1 => Q (rc, ()) m1 ∧ (rc = 0#32 → lkenv.find? nm = none ∧
        sfOpsDenEnvFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta false m1 envPtr lkenv ∧
        (∀ p l, (∃ H, (lkConcreteHeapDen rt).cvalHeapOf opsPtr m H ∧ LiveLpsIn H p l) →
          ∃ H, (lkConcreteHeapDen rt).cvalHeapOf opsPtr m1 H ∧ LiveLpsIn H p l) ∧
        (∀ p e, (∃ H, (lkConcreteHeapDen rt).cvalHeapOf opsPtr m H ∧ LiveExprIn H p e) →
          ∃ H, (lkConcreteHeapDen rt).cvalHeapOf opsPtr m1 H ∧ LiveExprIn H p e)))
      (fun _ _ _ _ => False) := by
  dsimp only [lkCheckNameSpec] at hSpec ⊢
  by_cases hb : envPtr = 0#64 ∨ nmP = 0#64
  · rw [ite_eq_left hb] at hSpec ⊢; exact ⟨hSpec, fun h => absurd h (by decide)⟩
  rw [ite_eq_right hb] at hSpec ⊢
  dsimp only [lkCps, lkEnvContainsSpec, lkEnvFindRawSpec] at hSpec ⊢
  rw [ite_eq_right hb] at hSpec ⊢
  rcases hSpec with ⟨es, cap, upEnv, R1, hm1, hbr⟩
  refine ⟨es, cap, upEnv, R1, hm1, ?_⟩
  obtain ⟨H, errBuf, pad, F, es0, cap0, len0, tomb0, ver0, upGen0, qi0, tl0, slots0,
    _, _, _, hInvH, hsep0⟩ := sfOpsDenEnvFramedWf_to_core hEnv
  have hSep1 : (SfEnvLiveCoreAt rt H envPtr lkenv es0 cap0 len0 tomb0 ver0 upGen0 qi0 tl0 slots0 ⋆
      (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) m := by
    have e : (SfEnvLiveCoreAt rt H envPtr lkenv es0 cap0 len0 tomb0 ver0 upGen0 qi0 tl0 slots0 ⋆
        lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F) =
      (SfEnvLiveCoreAt rt H envPtr lkenv es0 cap0 len0 tomb0 ver0 upGen0 qi0 tl0 slots0 ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) := by ac_rfl
    exact e ▸ hsep0
  obtain ⟨mS0, mR0, huS0, hdS0, hS0, _⟩ := sep_iff.mp hSep1
  rcases hS0 with ⟨regs0, live0, rm0, addrsH0, _, _, _, _, _, _, hsl0, _, hcne0,
    _, hpwf0, hsnd0, hcmp0, _, hmS0⟩
  have hEnvM : (lkEnvFullMem envPtr es0 cap0 len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆
      (if cap0 = 0#64 then emp
       else lkEnvSlots es0 slots0 ⋆
            region (es0 + BitVec.ofNat 64 (cap0.toNat * 32))
              (allocCap (cap0.toNat * 32) - cap0.toNat * 32)) ⋆
      (MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrsH0 ⋆
       LkDelStackIdleMem rm0 live0 ⋆ Eq mR0)) m := by
    have t : ((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrsH0 ⋆
        LkDelStackIdleMem rm0 live0 ⋆
        (lkEnvFullMem envPtr es0 cap0 len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆
         (if cap0 = 0#64 then emp
          else lkEnvSlots es0 slots0 ⋆
               region (es0 + BitVec.ofNat 64 (cap0.toNat * 32))
                 (allocCap (cap0.toNat * 32) - cap0.toNat * 32)))) ⋆ Eq mR0) m :=
      sep_iff.mpr ⟨mS0, mR0, huS0, hdS0, hmS0, rfl⟩
    have e : ((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrsH0 ⋆
        LkDelStackIdleMem rm0 live0 ⋆
        (lkEnvFullMem envPtr es0 cap0 len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆
         (if cap0 = 0#64 then emp
          else lkEnvSlots es0 slots0 ⋆
               region (es0 + BitVec.ofNat 64 (cap0.toNat * 32))
                 (allocCap (cap0.toNat * 32) - cap0.toNat * 32)))) ⋆ Eq mR0) =
      (lkEnvFullMem envPtr es0 cap0 len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆
       (if cap0 = 0#64 then emp
        else lkEnvSlots es0 slots0 ⋆
             region (es0 + BitVec.ofNat 64 (cap0.toNat * 32))
               (allocCap (cap0.toNat * 32) - cap0.toNat * 32)) ⋆
       (MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrsH0 ⋆
        LkDelStackIdleMem rm0 live0 ⋆ Eq mR0)) := by ac_rfl
    exact e ▸ t
  have hEC : es = es0 ∧ cap = cap0 ∧ upEnv = 0#64 := by
    have hEF : ∃ F0,
        (lkEnvFullMem envPtr es0 cap0 len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆ F0) m := by
      sep_pick hEnvM
    obtain ⟨F0, hF0⟩ := hEF; dsimp only [lkEnvFullMem, lkEnvStructMem] at hF0
    exact ⟨upCell64_det (by sep_pick hm1) (by sep_pick hF0),
      upCell64_det (by sep_pick hm1) (by sep_pick hF0),
      upCell64_det (by sep_pick hm1) (by sep_pick hF0)⟩
  obtain ⟨rfl, rfl, rfl⟩ := hEC
  by_cases hloc : cap ≠ 0#64 ∧ es ≠ 0#64
  · rw [ite_eq_left hloc] at hbr ⊢
    rcases hbr with ⟨slots, kns, qnm, Rs, hpow, hclt, hsl, hms, hqnm, hmeta, hres⟩
    refine ⟨slots, kns, qnm, Rs, hpow, hclt, hsl, hms, hqnm, hmeta, ?_⟩
    cases hfs : lkEnvFindSlot slots kns qnm.hash qnm (cap - 1#64) (qnm.hash &&& (cap - 1#64))
        cap.toNat with
    | some j =>
      rw [hfs] at hres; dsimp only at hres ⊢
      by_cases hcj : (slots[j]!).cinfo ≠ 0#64
      · have h1 : (if (slots[j]!).cinfo ≠ 0#64 then (1#32 : BitVec 32) else 0#32) ≠ 0#32 := by
          rw [ite_eq_left hcj]; decide
        rw [ite_eq_left h1] at hres ⊢; exact ⟨hres, fun h => absurd h (by decide)⟩
      · have hcj0 : (slots[j]!).cinfo = 0#64 := Classical.not_not.mp hcj
        exfalso; obtain ⟨hj, hstj, _, _⟩ := lkEnvFindSlot_some_props hfs
        have hsEq : slots = slots0 := by
          have hS0 : ∃ F0, (lkEnvSlots es slots0 ⋆ F0) m := by
            rw [ite_eq_right hloc.1] at hEnvM; sep_pick hEnvM
          obtain ⟨F0, hF0⟩ := hS0; exact lkEnvSlots_det (hsl.trans hsl0.symm) hms hF0
        subst hsEq
        obtain ⟨_, ci, _, _, hci, _, _⟩ := hsnd0 (slots[j]'hj) (List.getElem_mem hj) hstj
        have hciNe0 : (slots[j]'hj).cinfo ≠ 0#64 := by cases ci <;> exact hci.choose_spec.1.1
        have hget : slots[j]! = slots[j]'hj := by
          simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj]
        rw [hget] at hcj0; exact hciNe0 hcj0
    | none =>
      rw [hfs] at hres; dsimp only at hres ⊢
      rw [ite_eq_left rfl] at hres ⊢
      simp only [ne_eq, not_true_eq_false, ↓reduceIte] at hres ⊢
      refine ⟨hres, fun _ => ⟨?_, hEnv, fun _ _ h => h, fun _ _ h => h⟩⟩
      obtain ⟨Hn, ⟨_, Fn, hfn⟩, hLiveNm⟩ := hNm
      rw [sep_assoc] at hfn
      have hqEq : nm = qnm := liveNameIn_eq_of_upNameAt ⟨_, hfn⟩ hLiveNm hqnm
      subst hqEq
      have hsEq : slots = slots0 := by
        have hS0 : ∃ F0, (lkEnvSlots es slots0 ⋆ F0) m := by
          rw [ite_eq_right hloc.1] at hEnvM; sep_pick hEnvM
        obtain ⟨F0, hF0⟩ := hS0; exact lkEnvSlots_det (hsl.trans hsl0.symm) hms hF0
      subst hsEq
      cases hfd : lkenv.find? nm with
      | none => rfl
      | some ci =>
        exfalso
        obtain ⟨ent, hent, hst, hnmE, hhE, _⟩ := hcmp0 nm ci hfd
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hent
        have hknsj : kns j = some nm := by
          have hmJ := hmeta j hj
          cases hkj : kns j with
          | none => exfalso; obtain ⟨nm', hkn, _⟩ := hmJ hst; rw [hkj] at hkn; cases hkn
          | some kn =>
            obtain ⟨nm', hkn, _, hup⟩ := hmJ hst
            rw [hkj] at hkn; injection hkn with heqNm; subst heqNm
            rw [liveNameIn_eq_of_upNameAt hInvH hnmE hup]
        exact lkEnvFindSlot_ne_none_of_probeWf hloc.1 hpow hsl hpwf0 hj hst hhE hknsj hfs
  · rw [ite_eq_right hloc, ite_eq_left rfl] at hbr ⊢
    simp only [ne_eq, not_true_eq_false, ↓reduceIte] at hbr ⊢
    refine ⟨hbr, fun _ => ⟨?_, hEnv, fun _ _ h => h, fun _ _ h => h⟩⟩
    have hcap0 : cap = 0#64 :=
      Classical.byContradiction fun hneC => hloc ⟨hneC, (hcne0 hneC).1⟩
    have hnil : slots0 = [] := List.eq_nil_of_length_eq_zero (by rw [hsl0, hcap0]; rfl)
    cases hfd : lkenv.find? nm with
    | none => rfl
    | some ci => obtain ⟨ent, hent, _⟩ := hcmp0 nm ci hfd; rw [hnil] at hent; cases hent

/-- Discharges ALL 11 fields of `DeclCicBridgeCore.CValHeapFaithful` directly on
`sfOpsLkHeapDenFramedWf ... false` with ZERO `StickyHeap`, ZERO `IntervalNotInLive`, real one-way
`AddDeclCoreExtCompat`, and genuine freeing ST `lk_dec` via `OwnedDropChain` +
`sfEnvLiveCoreAt_drop_free_step`! -/
theorem sfOpsDen_cvalHeapFaithful
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt pool envPtr cvalPtr opsPtr : BitVec 64} {addrs : LkTcCallbackAddrs}
    {H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame KeepMeta : Mem 64 → Prop}
    {env : Spec.VEnv} {lkenv : LkEnv} {cv : LkConstantVal}
    (hExt : AddDeclCoreExtCompat Γext)
    (hKmF : KeepMetaOnFrame rt ExtFrame KeepMeta)
    (hOpsAl : opsPtr.toNat % 8 = 0)
    (hCVal0 : cv.Realizes H0 LkPersistMap.empty cvalPtr)
    (hReachCv : HeapReach H0 Roots cvalPtr) :
    CValHeapFaithful
      (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv cv.levelParams
        false)
      addrs
      (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_expr_check_structural" t2 [i32])
      rt pool envPtr cvalPtr opsPtr env lkenv cv where
  ops_slot := by
    intro m off fnPtr R hEnv hCell
    obtain ⟨_, errBuf, pad, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsep⟩ :=
      sfOpsDenEnvFramedWf_to_core hEnv
    dsimp only [lkAddDeclTcOpsMem] at hsep
    have h1 : UpCell64 m (opsPtr + off) fnPtr := ⟨R, hCell⟩
    have h0 : UpCell64 m opsPtr addrs.checkFn := by sep_pick hsep
    have h8 : UpCell64 m (opsPtr + 8#64) addrs.ensureSortFn := by sep_pick hsep
    have h16 : UpCell64 m (opsPtr + 16#64) addrs.isPropFn := by sep_pick hsep
    have h24 : UpCell64 m (opsPtr + 24#64) addrs.isDefEqFn := by sep_pick hsep
    have h32 : UpCell64 m (opsPtr + 32#64) addrs.addIndFn := by sep_pick hsep
    have h40 : UpCell64 m (opsPtr + 40#64) addrs.tcCtx := by sep_pick hsep
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · subst h; rw [BitVec.add_zero] at h1; exact upCell64_det h1 h0
    · subst h; exact upCell64_det h1 h8
    · subst h; exact upCell64_det h1 h16
    · subst h; exact upCell64_det h1 h24
    · subst h; exact upCell64_det h1 h32
    · subst h; exact upCell64_det h1 h40
  own_nil := fun hEnv => sfOpsDenEnvFramedWf_own_nil hEnv
  err_zero_stable := by
    intro m mw mR oldE hEnv hm hmw
    have hRep : ∀ H, (lkConcreteHeapDen rt).cvalHeapOf opsPtr m H →
        (lkConcreteHeapDen rt).cvalHeapOf opsPtr mw H := by
      intro H ⟨errB, F0, hsep⟩
      have h1 : ((LkLiveHeapInvCore rt H ⋆ F0) ⋆ cell (t := i32) (opsPtr + 48#64) errB) m := by
        have e : (LkLiveHeapInvCore rt H ⋆ cell (t := i32) (opsPtr + 48#64) errB ⋆ F0) =
          ((LkLiveHeapInvCore rt H ⋆ F0) ⋆ cell (t := i32) (opsPtr + 48#64) errB) := by ac_rfl
        exact e ▸ hsep
      have h2 := sep_cell32_replace h1 hm hmw
      have e2 : ((LkLiveHeapInvCore rt H ⋆ F0) ⋆ cell (t := i32) (opsPtr + 48#64) 0#32) =
        (LkLiveHeapInvCore rt H ⋆ cell (t := i32) (opsPtr + 48#64) 0#32 ⋆ F0) := by ac_rfl
      exact ⟨0#32, F0, e2 ▸ h2⟩
    refine ⟨?_, ?_, fun p e ⟨H, hH, he⟩ => ⟨H, hRep H hH, he⟩,
      fun p v ⟨H, eE, hH, he, htr⟩ => ⟨H, eE, hRep H hH, he, htr⟩,
      fun p l ⟨H, hH, hl⟩ => ⟨H, hRep H hH, hl⟩⟩
    · rcases hEnv with ⟨H, errBuf, pad, F, es, cap, len, tomb, ver, upGen, qi, tl, slots,
        hLe, hKm, hsep, _⟩
      obtain ⟨hKmW, hsepW, _⟩ := sfOpsDen_err_zero_core hKmF hKm hsep hm hmw
      exact ⟨H, 0#32, pad, F, es, cap, len, tomb, ver, upGen, qi, tl, slots,
        hLe, hKmW, hsepW, fun h => absurd h (by decide)⟩
    · intro os hOwn
      rcases hOwn with ⟨H, errBuf, pad, F, es, cap, len, tomb, ver, upGen, qi, tl, slots,
        hLe, hKm, hsep, _, hPinOwn, hChain⟩
      obtain ⟨hKmW, hsepW, regs, live, rm, P0, P1, P2, hMHPre, hMHPost, hDisjPost⟩ :=
        sfOpsDen_err_zero_core hKmF hKm hsep hm hmw
      refine ⟨H, 0#32, pad, F, es, cap, len, tomb, ver, upGen, qi, tl, slots,
        hLe, hKmW, hsepW, fun h => absurd h (by decide), fun hne regs1 live1 rm1 R1 hDc1 hM1 => ?_,
        hChain⟩
      obtain ⟨_, hLvEq, R0, hR0⟩ := transfer_mh_rm_back hMHPre hMHPost hM1
      have hPinPre := hPinOwn hne regs1 live1 rm1 R0 hDc1 hR0
      obtain ⟨_, _, _, _, hMH1, _⟩ := sep_iff.mp (show (MultiHeapInv rt regs1 live1 ⋆
          (lkRtMetaMem rt rm1 ⋆ R1)) mw by rwa [sep_assoc] at hM1)
      refine ⟨?_, hPinPre.2⟩
      intro q c hEx hdr regsQ rmQ Rq hHdrQ hrcNeQ
      by_cases hqOps : q = opsPtr + 48#64
      · subst hqOps
        have hHdrOnly : (LeanObjHdr.bytesRep.atPtr (opsPtr + 48#64) hdr ⋆
            (MultiHeapInv rt regsQ live1 ⋆ lkRtMetaMem rt rmQ ⋆ Rq)) mw := by
          have e : (MultiHeapInv rt regsQ live1 ⋆ lkRtMetaMem rt rmQ ⋆
              LeanObjHdr.bytesRep.atPtr (opsPtr + 48#64) hdr ⋆ Rq) =
            (LeanObjHdr.bytesRep.atPtr (opsPtr + 48#64) hdr ⋆
              (MultiHeapInv rt regsQ live1 ⋆ lkRtMetaMem rt rmQ ⋆ Rq)) := by ac_rfl
          exact e ▸ hHdrQ
        exact absurd (hdr_rc_eq_zero_of_cell32_zero hmw hHdrOnly) hrcNeQ
      · have hq16 := multiHeapInv_live_mod16 hMH1 hEx.1
        have ha8 : (opsPtr + 48#64).toNat % 8 = 0 := by
          rw [BitVec.toNat_add, show (48#64 : BitVec 64).toNat = 48 from rfl]; omega
        obtain ⟨Rq0, hRq0⟩ := mh_rm_hdr_transfer_disj_aligned (len := 4) (by omega) ha8 hqOps
          (by decide) (hasFixedDom_cell (t := i32) (opsPtr + 48#64) oldE)
          (hasFixedDom_cell (t := i32) (opsPtr + 48#64) 0#32) hm hmw hDisjPost
          (hLvEq ▸ hHdrQ)
        exact hPinPre.1 q c hEx hdr regsQ rmQ Rq0 (hLvEq.symm ▸ hRq0) hrcNeQ
  cval_fields := by
    intro m nmP lpsP tyP R0 R1 R2 hEnv h0 h1 h2
    obtain ⟨H, _, _, _, _, _, _, _, _, _, _, _, _, hLe, _, hHeapOf, hInv, _⟩ :=
      sfOpsDenEnvFramedWf_to_core hEnv
    have hcv : cv.Realizes H LkPersistMap.empty cvalPtr :=
      liveCValIn_mono_on hLe (heapClosed_reach H0 Roots) hReachCv hCVal0
    rcases cv with ⟨nm, lps, ty⟩
    rcases hcv with ⟨np, lp, tp, hc, hnm, hlps, hty⟩
    obtain ⟨_, _, _, _, hobjs⟩ := liveCtor_extract_hdr_objs hInv hc
    have en : nmP = np := upCell64_det ⟨R0, h0⟩ (by simpa using hobjs 0 (by simp))
    have el : lpsP = lp := upCell64_det ⟨R1, h1⟩
      (by have h := hobjs 1 (by simp); rwa [BitVec.add_assoc] at h)
    have et : tyP = tp := upCell64_det ⟨R2, h2⟩
      (by have h := hobjs 2 (by simp); rwa [BitVec.add_assoc] at h)
    subst en; subst el; subst et
    exact ⟨⟨H, hHeapOf, hnm⟩, ⟨H, hHeapOf, hlps⟩, ⟨H, hHeapOf, hty⟩⟩
  cval_lps_ty := by
    intro m lpsP tyP R1 R2 hEnv h1 h2
    obtain ⟨H, _, _, _, _, _, _, _, _, _, _, _, _, hLe, _, hHeapOf, hInv, _⟩ :=
      sfOpsDenEnvFramedWf_to_core hEnv
    have hcv : cv.Realizes H LkPersistMap.empty cvalPtr :=
      liveCValIn_mono_on hLe (heapClosed_reach H0 Roots) hReachCv hCVal0
    rcases cv with ⟨nm, lps, ty⟩
    rcases hcv with ⟨np, lp, tp, hc, _, hlps, hty⟩
    obtain ⟨_, _, _, _, hobjs⟩ := liveCtor_extract_hdr_objs hInv hc
    have el : lpsP = lp := upCell64_det ⟨R1, h1⟩
      (by have h := hobjs 1 (by simp); rwa [BitVec.add_assoc] at h)
    have et : tyP = tp := upCell64_det ⟨R2, h2⟩
      (by have h := hobjs 2 (by simp); rwa [BitVec.add_assoc] at h)
    subst el; subst et
    exact ⟨⟨H, hHeapOf, hlps⟩, ⟨H, hHeapOf, hty⟩⟩
  check_name_faithful := fun hEnv hNm hSpec => sfOpsDen_check_name_faithful hEnv hNm hSpec
  check_dup_faithful := by
    intro lpsP xs m ⟨H, ⟨_, F0, hsep⟩, hlps⟩ hup
    rw [sep_assoc] at hsep
    exact (liveLpsIn_eq_of_lkUpNameListAt ⟨_, hsep⟩ hlps hup).symm
  struct_faithful := by
    intro eP eE m Q hEnv hExpr hCall
    obtain ⟨Q', hExtCall, hQ'⟩ := lkFullLayer3Base_unwrap_extern
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hCall
    obtain ⟨He, hHe, hLiveE⟩ := hExpr
    obtain ⟨ebE, Fe, hFe⟩ := hHe
    rw [sep_assoc] at hFe
    obtain ⟨Hs, ebS, padS, Fs, esS, capS, lenS, tombS, verS, upGenS, qiS, tlS, slotsS,
      _, _, _, _, hsep⟩ := sfOpsDenEnvFramedWf_to_core hEnv
    have hMH : ∃ regs live mR, (MultiHeapInv rt regs live ⋆ Eq mR) m := by
      have h1 : (SfEnvLiveCoreAt rt Hs envPtr lkenv esS capS lenS tombS verS upGenS qiS tlS slotsS ⋆
          (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
            addrs.isDefEqFn addrs.addIndFn addrs.tcCtx ebS padS ⋆ ExtFrame ⋆ Fs)) m := by
        have e :
          (SfEnvLiveCoreAt rt Hs envPtr lkenv esS capS lenS tombS verS upGenS qiS tlS slotsS ⋆
            lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
              addrs.isDefEqFn addrs.addIndFn addrs.tcCtx ebS padS ⋆ ExtFrame ⋆ Fs) =
          (SfEnvLiveCoreAt rt Hs envPtr lkenv esS capS lenS tombS verS upGenS qiS tlS slotsS ⋆
            (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
              addrs.isDefEqFn addrs.addIndFn addrs.tcCtx ebS padS ⋆ ExtFrame ⋆ Fs)) := by ac_rfl
        exact e ▸ hsep
      obtain ⟨mS, mR0, hu, hd, hS, _⟩ := sep_iff.mp h1
      rcases hS with ⟨regs, live, rmS, addrsHS, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmS⟩
      have h2 : (MultiHeapInv rt regs live ⋆
          (lkRtMetaMem rt rmS ⋆ lkHeapObjsMem Hs addrsHS ⋆ LkDelStackIdleMem rmS live ⋆
           (lkEnvFullMem envPtr esS capS lenS tombS qiS tlS verS 0#64 upGenS ⋆
            (if capS = 0#64 then emp
             else lkEnvSlots esS slotsS ⋆
                  region (esS + BitVec.ofNat 64 (capS.toNat * 32))
                    (allocCap (capS.toNat * 32) - capS.toNat * 32))) ⋆ Eq mR0)) m := by
        have t : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rmS ⋆ lkHeapObjsMem Hs addrsHS ⋆
            LkDelStackIdleMem rmS live ⋆
            (lkEnvFullMem envPtr esS capS lenS tombS qiS tlS verS 0#64 upGenS ⋆
             (if capS = 0#64 then emp
              else lkEnvSlots esS slotsS ⋆
                   region (esS + BitVec.ofNat 64 (capS.toNat * 32))
                     (allocCap (capS.toNat * 32) - capS.toNat * 32)))) ⋆ Eq mR0) m :=
          sep_iff.mpr ⟨mS, mR0, hu, hd, hmS, rfl⟩
        have e : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rmS ⋆ lkHeapObjsMem Hs addrsHS ⋆
            LkDelStackIdleMem rmS live ⋆
            (lkEnvFullMem envPtr esS capS lenS tombS qiS tlS verS 0#64 upGenS ⋆
             (if capS = 0#64 then emp
              else lkEnvSlots esS slotsS ⋆
                   region (esS + BitVec.ofNat 64 (capS.toNat * 32))
                     (allocCap (capS.toNat * 32) - capS.toNat * 32)))) ⋆ Eq mR0) =
          (MultiHeapInv rt regs live ⋆
            (lkRtMetaMem rt rmS ⋆ lkHeapObjsMem Hs addrsHS ⋆ LkDelStackIdleMem rmS live ⋆
             (lkEnvFullMem envPtr esS capS lenS tombS qiS tlS verS 0#64 upGenS ⋆
              (if capS = 0#64 then emp
               else lkEnvSlots esS slotsS ⋆
                    region (esS + BitVec.ofNat 64 (capS.toNat * 32))
                      (allocCap (capS.toNat * 32) - capS.toNat * 32))) ⋆ Eq mR0)) := by ac_rfl
        exact e ▸ t
      obtain ⟨mR, hmR, _⟩ := sep_tighten_r h2
      exact ⟨regs, live, mR, hmR⟩
    obtain ⟨regs, live, mR, hmR⟩ := hMH
    have hPres := hExt.struct_preserves ⟨cell (t := i32) (opsPtr + 48#64) ebE ⋆ Fe, hFe⟩ hLiveE hmR
      hExtCall
    have hniSt : "lk_expr_check_structural" ∉ lkAddDeclIndFullFns.map Fn.name :=
      notin_lkAddDeclIndFullFns_of_any_false "lk_expr_check_structural" (by t_kernel_rfl)
    have hEnter := lkFullLayer3Base_enter_extern (Γext := Γext) (Ψ := Ψ) (ro := ro) hniSt hPres
    rcases hEnter with ⟨Q0, h0, hq0⟩
    refine ⟨Q0, h0, fun (rc, ()) m1 h => ?_⟩
    obtain ⟨hq', hrc⟩ := hq0 (rc, ()) m1 h
    refine ⟨hQ' (rc, ()) m1 hq', fun hrc0 => ?_⟩
    obtain ⟨regs', _, hm1⟩ := hrc hrc0
    exact ⟨liveExprIn_bvarBounded hLiveE,
      sfOpsDenEnvFramedWf_same_live hKmF hEnv hmR hm1,
      ⟨He, cvalHeapOf_same_live ⟨ebE, Fe, by rwa [← sep_assoc] at hFe⟩ hmR hm1, hLiveE⟩,
      fun p l ⟨H1, hH1, hL1⟩ => ⟨H1, cvalHeapOf_same_live hH1 hmR hm1, hL1⟩,
      fun p e ⟨H1, hH1, hE1⟩ => ⟨H1, cvalHeapOf_same_live hH1 hmR hm1, hE1⟩,
      fun p v ⟨H1, e0, hH1, hE1, htr⟩ => ⟨H1, e0, cvalHeapOf_same_live hH1 hmR hm1, hE1, htr⟩⟩
  expr_data_faithful := by
    intro eP eE hdr d R m ⟨H, ⟨_, F0, hsep⟩, hE⟩ hm
    rw [sep_assoc] at hsep; exact liveExprIn_data_eq ⟨_, hsep⟩ hE hm
  dec_preserves_env := by
    intro o rest m Q hEnv hOwn hDec
    rcases hOwn with ⟨H, errBuf, pad, F, es, cap, len, tomb, ver, upGen, qi, tl, slots,
      hLe, hKm, hsep, _, hPinOwn, hChain⟩
    cases hChain with
    | scalar hsc hRest =>
      exact lkDecCoreSpec_mono _ _ _ _ _ _ (lkDecCoreSpec_scalar_noop hsc hDec)
        fun r m1 ⟨hq, hm1⟩ => by
          subst hm1
          exact ⟨hq, hEnv, H, errBuf, pad, F, es, cap, len, tomb, ver, upGen, qi, tl, slots,
            hLe, hKm, hsep, fun h => absurd h (by decide),
            fun _ => hPinOwn (List.cons_ne_nil o rest), hRest⟩
    | @nonLast _ _ obj _ ho hnl hRest =>
      exact sfOpsDen_dec_nonLast hKmF hLe hKm hsep (hPinOwn (List.cons_ne_nil o rest))
        ho hnl hRest hDec
    | @freeTemp _ _ obj D B parent _ ho hlast hDo hDInH hDNotProt hDag hCont =>
      have hCoreIn : (SfEnvLiveCoreAt rt H envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
          (ExtFrame ⋆
           (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
             addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ F))) m := by
        have e : (SfEnvLiveCoreAt rt H envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
            lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
              addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F) =
          (SfEnvLiveCoreAt rt H envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
            (ExtFrame ⋆
             (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
               addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ F))) := by ac_rfl
        exact e ▸ hsep
      have hStep := sfEnvLiveCoreAt_drop_free_step hCoreIn hKmF hKm
        (hPinOwn (List.cons_ne_nil o rest)) ho hlast hDo hDInH
        (fun x hx hE => hDNotProt x hx (Or.inr hE)) hDag hDec
      exact lkDecCoreSpec_mono _ _ _ _ _ _ hStep fun r m1 ⟨hq, H_new, hPost, hKm1, hCore1, hEx1⟩ =>
        by
        have hsep1 : (SfEnvLiveCoreAt rt H_new envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
            lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
              addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F) m1 := by
          have e : (SfEnvLiveCoreAt rt H_new envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
              (ExtFrame ⋆
               (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
                 addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ F))) =
            (SfEnvLiveCoreAt rt H_new envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
              lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
                addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F) := by ac_rfl
          exact e ▸ hCore1
        have hLeNew : LkHeapLeOn (HeapReach H0 Roots) H0 H_new :=
          hLe.trans (tempDagPost_lkHeapLeOn (fun x hx hR => hDNotProt x hx (Or.inl hR)) hPost)
        exact ⟨hq,
          ⟨H_new, errBuf, pad, F, es, cap, len, tomb, ver, upGen, qi, tl, slots,
            hLeNew, hKm1, hsep1, fun h => absurd h (by decide)⟩,
          ⟨H_new, errBuf, pad, F, es, cap, len, tomb, ver, upGen, qi, tl, slots,
            hLeNew, hKm1, hsep1, fun h => absurd h (by decide), fun _ => hEx1,
            (hCont H_new hPost).mono_prot (sfProtected_sub_of_tempDagPost hPost)⟩⟩
  ty_denV := fun _ ⟨H, hH, hE⟩ htr => ⟨H, cv.type, hH, hE, htr⟩

end

/-! ## `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 multiHeapInv_live_mod16
#assert_std3 lkHeapObjsMem_replace_hdr_env
#assert_std3 sfOpsDenEnvFramedWf_to_core
#assert_std3 lkIncRcN_ne_zero
#assert_std3 lkIncRcN_fields_env
#assert_std3 lkHeapLe_of_inc
#assert_std3 lkHeapLe_of_dec
#assert_std3 lkDecCoreSpec_nonLastRef_step
#assert_std3 lkDecCoreSpec_scalar_noop
#assert_std3 cvalHeapOf_same_live
#assert_std3 sfOpsDenEnvFramedWf_same_live
#assert_std3 notin_lkAddDeclIndFullFns_of_any_false
#assert_std3 sfOpsDen_cvalHeapFaithful

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpEnv
