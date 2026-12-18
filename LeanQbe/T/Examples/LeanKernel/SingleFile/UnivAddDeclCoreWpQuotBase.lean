/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpMut
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# `UnivEnvAt`, Fresh Allocation, & Temporary-DAG `lk_dec` Drops (`UnivAddDeclCoreWpQuotBase`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `<= std3`, `#assert_std3` on
100% of public declarations, `0` `sorry`, `0` `maxHeartbeats`) foundation for
`SingleFile/UnivAddDeclCoreWpQuot.lean`:

1. **`UnivEnvAt` & Universal Allocation / RC Combinators:**
   - `UnivEnvAt`: unwrapped `univAddDeclDenEnv` exposing the exact tracked heap `H`,
   - `univEnvAt_to_denEnv`, `denEnv_to_univEnvAt`,
   - `univEnvAt_alloc_obj`: fresh `.ctor` / `.string` allocation preserving `IntervalNotInLive`,
     `delStack`, and `entries`, extending `H` via `LkHeapLeSticky`,
   - `univEnvAt_inc_step`, `univEnvAt_dec_nonLastRef_step`.
2. **Scoped Temporary-DAG `LkWorklistDrop` / `LkWorklistDropOomSafe` Preservation:**
   - `lkWorklistDrop_preserves_outside_D_B` & `lkWorklistDropOomSafe_preserves_outside_D_B`:
     for a closed temporary DAG `D` with boundary `B` (each `b ∈ B` referenced at most once from
     `D` and having `lkRcIsLastRef = false`), proves every `x ∉ D ∪ B` is untouched and every
     `b ∈ B` is decremented at most once (`H_end b = H0 b ∨ H_end b = (H0.decSharedAt b) b`),
   - `univEnvAt_drop_temp_step`: lifts temporary-DAG drops through `lkDecCoreSpec` directly on
     `UnivEnvAt` (preserving `opsPtr`, `envPtr`, `entries`, and all objects outside `D ∪ B`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotBase

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclCtors
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnvMut
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpDet
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpTable
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpMut

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAddDeclCoreWpQuotBase leaked arch imports: {arch.toList}"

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

private theorem sep_disjoint_mem_q {P1 P2 : Mem 64 → Prop} {m : Mem 64} {k : BitVec 64}
    (h : (P1 ⋆ P2) m) (h1 : ∀ m1, P1 m1 → k ∈ m1) (h2 : ∀ m2, P2 m2 → k ∈ m2) : False := by
  obtain ⟨m1, m2, _, hd, hm1, hm2⟩ := sep_iff.mp h
  exact (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd k)
    (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨h1 m1 hm1, h2 m2 hm2⟩)

private theorem mem_in_array64_reg {base : BitVec 64} {xs : List (BitVec 64)}
    {cap : Nat} {m : Mem 64}
    (hle : xs.length * 8 ≤ cap)
    (hm : (array64 base xs ⋆ region (base + BitVec.ofNat 64 (xs.length * 8))
      (cap - xs.length * 8)) m)
    {i : Nat} (hi : i < cap) : base + BitVec.ofNat 64 i ∈ m := by
  have hD := hasFixedDom_sep (hasFixedDom_array64 base xs)
    (hasFixedDom_region (base + BitVec.ofNat 64 (xs.length * 8)) (cap - xs.length * 8))
    m hm (base + BitVec.ofNat 64 i)
  rw [hD]
  by_cases hlt : i < xs.length * 8
  · left; refine ⟨i / 8, by omega, i % 8, Nat.mod_lt _ (by decide), ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show (i / 8) * 8 + i % 8 = i by omega]
  · right; refine ⟨i - xs.length * 8, by omega, ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add,
      show xs.length * 8 + (i - xs.length * 8) = i by omega]

private theorem mem_in_lkEnvSlots_reg_q {base : BitVec 64} {slots : List LkEnvSlot}
    {alloc : Nat} {m : Mem 64} (hle : slots.length * 32 ≤ alloc)
    (hm : (lkEnvSlots base slots ⋆
      region (base + BitVec.ofNat 64 (slots.length * 32)) (alloc - slots.length * 32)) m)
    {i : Nat} (hi : i < alloc) : base + BitVec.ofNat 64 i ∈ m := by
  have hD := hasFixedDom_sep (hasFixedDom_lkEnvSlots base slots)
    (hasFixedDom_region (base + BitVec.ofNat 64 (slots.length * 32)) (alloc - slots.length * 32))
    m hm (base + BitVec.ofNat 64 i)
  rw [hD]
  by_cases hlt : i < slots.length * 32
  · left; refine ⟨i / 32, by omega, ?_⟩
    have hq : i = (i / 32) * 32 + i % 32 := by omega
    have hr : i % 32 < 32 := Nat.mod_lt _ (by decide)
    by_cases r1 : i % 32 < 8
    · left; left; left; refine ⟨i % 32, r1, ?_⟩
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← hq]
    · by_cases r2 : i % 32 < 16
      · left; left; right; refine ⟨i % 32 - 8, by omega, ?_⟩
        rw [BitVec.add_assoc, BitVec.add_assoc,
          show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
          ← BitVec.ofNat_add, ← BitVec.ofNat_add,
          show (i / 32) * 32 + (8 + (i % 32 - 8)) = i by omega]
      · by_cases r3 : i % 32 < 24
        · left; right; refine ⟨i % 32 - 16, by omega, ?_⟩
          rw [BitVec.add_assoc, BitVec.add_assoc,
            show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
            ← BitVec.ofNat_add, ← BitVec.ofNat_add,
            show (i / 32) * 32 + (16 + (i % 32 - 16)) = i by omega]
        · right; refine ⟨i % 32 - 24, by omega, ?_⟩
          rw [BitVec.add_assoc, BitVec.add_assoc,
            show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl,
            ← BitVec.ofNat_add, ← BitVec.ofNat_add,
            show (i / 32) * 32 + (24 + (i % 32 - 24)) = i by omega]
  · right; refine ⟨i - slots.length * 32, by omega, ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add,
      show slots.length * 32 + (i - slots.length * 32) = i by omega]

private theorem mem_in_ops_q {ops : BitVec 64} {addrs : LkTcCallbackAddrs}
    {errBuf pad : BitVec 32} {m : Mem 64}
    (hm : lkAddDeclTcOpsMem ops addrs.checkFn addrs.ensureSortFn addrs.isPropFn addrs.isDefEqFn
      addrs.addIndFn addrs.tcCtx errBuf pad m)
    {j : Nat} (hj : j < 56) : ops + BitVec.ofNat 64 j ∈ m := by
  dsimp only [lkAddDeclTcOpsMem] at hm
  have hD := hasFixedDom_sep (hasFixedDom_sep (hasFixedDom_sep (hasFixedDom_sep (hasFixedDom_sep
    (hasFixedDom_sep (hasFixedDom_sep
      (hasFixedDom_cell64 ops addrs.checkFn) (hasFixedDom_cell64 (ops + 8#64) addrs.ensureSortFn))
      (hasFixedDom_cell64 (ops + 16#64) addrs.isPropFn))
      (hasFixedDom_cell64 (ops + 24#64) addrs.isDefEqFn))
      (hasFixedDom_cell64 (ops + 32#64) addrs.addIndFn))
      (hasFixedDom_cell64 (ops + 40#64) addrs.tcCtx))
      (hasFixedDom_cell (t := i32) (ops + 48#64) errBuf))
      (hasFixedDom_cell (t := i32) (ops + 52#64) pad) m hm (ops + BitVec.ofNat 64 j)
  rw [hD]; dsimp only [Ty.bytes, Ty.size]
  by_cases h0 : j < 8
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨j, h0, rfl⟩))))))
  by_cases h1 : j < 16
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨j - 8, by omega, by
      rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
        ← BitVec.ofNat_add, show 8 + (j - 8) = j by omega]⟩))))))
  by_cases h2 : j < 24
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨j - 16, by omega, by
      rw [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
        ← BitVec.ofNat_add, show 16 + (j - 16) = j by omega]⟩)))))
  by_cases h3 : j < 32
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨j - 24, by omega, by
      rw [BitVec.add_assoc, show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl,
        ← BitVec.ofNat_add, show 24 + (j - 24) = j by omega]⟩))))
  by_cases h4 : j < 40
  · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨j - 32, by omega, by
      rw [BitVec.add_assoc, show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl,
        ← BitVec.ofNat_add, show 32 + (j - 32) = j by omega]⟩)))
  by_cases h5 : j < 48
  · exact Or.inl (Or.inl (Or.inr ⟨j - 40, by omega, by
      rw [BitVec.add_assoc, show (40#64 : BitVec 64) = BitVec.ofNat 64 40 from rfl,
        ← BitVec.ofNat_add, show 40 + (j - 40) = j by omega]⟩))
  by_cases h6 : j < 52
  · exact Or.inl (Or.inr ⟨j - 48, by omega, by
      rw [BitVec.add_assoc, show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl,
        ← BitVec.ofNat_add, show 48 + (j - 48) = j by omega]⟩)
  · exact Or.inr ⟨j - 52, by omega, by
      rw [BitVec.add_assoc, show (52#64 : BitVec 64) = BitVec.ofNat 64 52 from rfl,
        ← BitVec.ofNat_add, show 52 + (j - 52) = j by omega]⟩

private theorem mem_in_envFull_q {p es cap len tombs ver upEnv upGen : BitVec 64}
    {qi tl : BitVec 32} {m : Mem 64}
    (hm : lkEnvFullMem p es cap len tombs qi tl ver upEnv upGen m)
    {j : Nat} (hj : j < 64) : p + BitVec.ofNat 64 j ∈ m := by
  have hD := hasFixedDom_lkEnvFullMem p es cap len tombs qi tl ver upEnv upGen m hm
    (p + BitVec.ofNat 64 j)
  rw [hD]
  by_cases h0 : j < 8
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨j, h0, rfl⟩)))))))
  by_cases h1 : j < 16
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨j - 8, by omega, by
      rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
        ← BitVec.ofNat_add, show 8 + (j - 8) = j by omega]⟩)))))))
  by_cases h2 : j < 24
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨j - 16, by omega, by
      rw [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
        ← BitVec.ofNat_add, show 16 + (j - 16) = j by omega]⟩))))))
  by_cases h3 : j < 32
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨j - 24, by omega, by
      rw [BitVec.add_assoc, show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl,
        ← BitVec.ofNat_add, show 24 + (j - 24) = j by omega]⟩)))))
  by_cases h4 : j < 36
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨j - 32, by omega, by
      rw [BitVec.add_assoc, show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl,
        ← BitVec.ofNat_add, show 32 + (j - 32) = j by omega]⟩))))
  by_cases h5 : j < 40
  · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨j - 36, by omega, by
      rw [BitVec.add_assoc, show (36#64 : BitVec 64) = BitVec.ofNat 64 36 from rfl,
        ← BitVec.ofNat_add, show 36 + (j - 36) = j by omega]⟩)))
  by_cases h6 : j < 48
  · exact Or.inl (Or.inl (Or.inr ⟨j - 40, by omega, by
      rw [BitVec.add_assoc, show (40#64 : BitVec 64) = BitVec.ofNat 64 40 from rfl,
        ← BitVec.ofNat_add, show 40 + (j - 40) = j by omega]⟩))
  by_cases h7 : j < 56
  · exact Or.inl (Or.inr ⟨j - 48, by omega, by
      rw [BitVec.add_assoc, show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl,
        ← BitVec.ofNat_add, show 48 + (j - 48) = j by omega]⟩)
  · exact Or.inr ⟨j - 56, by omega, by
      rw [BitVec.add_assoc, show (56#64 : BitVec 64) = BitVec.ofNat 64 56 from rfl,
        ← BitVec.ofNat_add, show 56 + (j - 56) = j by omega]⟩

public section

/-- Every well-formed `LkHeapObj` covers all `o.cap` bytes `[p, p + o.cap)` (plus `mpzBuf` bytes).
-/
theorem lkHeapObj_atPtr_has_byte {p : BitVec 64} {o : LkHeapObj} {m : Mem 64}
    (hm : o.atPtr p m) {i : Nat} (hi : i < o.cap) :
    p + BitVec.ofNat 64 i ∈ m := by
  dsimp only [LkHeapObj.atPtr] at hm
  obtain ⟨mH, mP, hu, _, hH, hP⟩ := sep_iff.mp hm
  rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
  by_cases h8 : i < 8
  · left; rw [hasFixedDom_cell64 p _ mH hH (p + BitVec.ofNat 64 i)]
    exact ⟨i, h8, rfl⟩
  right
  cases hpay : o.pay with
  | ctor objs sc =>
    rw [hpay] at hP; dsimp only [LkObjPayload.atPtr] at hP
    have hD := hasFixedDom_sep (hasFixedDom_sep (hasFixedDom_array64 (p + 8#64) objs)
      (hasFixedDom_bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) sc))
      (hasFixedDom_region (p + BitVec.ofNat 64 (8 + objs.length * 8 + sc.length))
        (o.cap - (8 + objs.length * 8 + sc.length))) mP hP (p + BitVec.ofNat 64 i)
    rw [hD]
    by_cases h1 : i < 8 + objs.length * 8
    · left; left; refine ⟨(i - 8) / 8, by omega, (i - 8) % 8, Nat.mod_lt _ (by decide), ?_⟩
      rw [BitVec.add_assoc, BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
        ← BitVec.ofNat_add, ← BitVec.ofNat_add,
        show 8 + ((i - 8) / 8 * 8 + (i - 8) % 8) = i by omega]
    · by_cases h2 : i < 8 + objs.length * 8 + sc.length
      · left; right; refine ⟨i - (8 + objs.length * 8), by omega, ?_⟩
        rw [BitVec.add_assoc, ← BitVec.ofNat_add,
          show 8 + objs.length * 8 + (i - (8 + objs.length * 8)) = i by omega]
      · right; refine ⟨i - (8 + objs.length * 8 + sc.length), by omega, ?_⟩
        rw [BitVec.add_assoc, ← BitVec.ofNat_add,
          show 8 + objs.length * 8 + sc.length + (i - (8 + objs.length * 8 + sc.length)) = i by
            omega]
  | closure fn ar nf pad objs =>
    rw [hpay] at hP; dsimp only [LkObjPayload.atPtr] at hP
    have hD := hasFixedDom_sep (hasFixedDom_sep (hasFixedDom_sep (hasFixedDom_sep (hasFixedDom_sep
      (hasFixedDom_cell64 (p + 8#64) fn) (hasFixedDom_cell (t := i16) (p + 16#64) ar))
      (hasFixedDom_cell (t := i16) (p + 18#64) nf)) (hasFixedDom_cell (t := i32) (p + 20#64) pad))
      (hasFixedDom_array64 (p + 24#64) objs))
      (hasFixedDom_region (p + BitVec.ofNat 64 (24 + objs.length * 8))
        (o.cap - (24 + objs.length * 8))) mP hP (p + BitVec.ofNat 64 i)
    rw [hD]; dsimp only [Ty.bytes, Ty.size]
    by_cases h1 : i < 16
    · left; left; left; left; left; refine ⟨i - 8, by omega, ?_⟩
      rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
        ← BitVec.ofNat_add, show 8 + (i - 8) = i by omega]
    by_cases h2 : i < 18
    · left; left; left; left; right; refine ⟨i - 16, by omega, ?_⟩
      rw [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
        ← BitVec.ofNat_add, show 16 + (i - 16) = i by omega]
    by_cases h3 : i < 20
    · left; left; left; right; refine ⟨i - 18, by omega, ?_⟩
      rw [BitVec.add_assoc, show (18#64 : BitVec 64) = BitVec.ofNat 64 18 from rfl,
        ← BitVec.ofNat_add, show 18 + (i - 18) = i by omega]
    by_cases h4 : i < 24
    · left; left; right; refine ⟨i - 20, by omega, ?_⟩
      rw [BitVec.add_assoc, show (20#64 : BitVec 64) = BitVec.ofNat 64 20 from rfl,
        ← BitVec.ofNat_add, show 20 + (i - 20) = i by omega]
    by_cases h5 : i < 24 + objs.length * 8
    · left; right; refine ⟨(i - 24) / 8, by omega, (i - 24) % 8, Nat.mod_lt _ (by decide), ?_⟩
      rw [BitVec.add_assoc, BitVec.add_assoc,
        show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl,
        ← BitVec.ofNat_add, ← BitVec.ofNat_add,
        show 24 + ((i - 24) / 8 * 8 + (i - 24) % 8) = i by omega]
    · right; refine ⟨i - (24 + objs.length * 8), by omega, ?_⟩
      rw [BitVec.add_assoc, ← BitVec.ofNat_add,
        show 24 + objs.length * 8 + (i - (24 + objs.length * 8)) = i by omega]
  | array ac elems =>
    rw [hpay] at hP; dsimp only [LkObjPayload.atPtr] at hP
    have hD := hasFixedDom_sep (hasFixedDom_sep (hasFixedDom_sep
      (hasFixedDom_cell64 (p + 8#64) _) (hasFixedDom_cell64 (p + 16#64) _))
      (hasFixedDom_array64 (p + 24#64) elems))
      (hasFixedDom_region (p + BitVec.ofNat 64 (24 + elems.length * 8))
        (o.cap - (24 + elems.length * 8))) mP hP (p + BitVec.ofNat 64 i)
    rw [hD]
    by_cases h1 : i < 16
    · left; left; left; refine ⟨i - 8, by omega, ?_⟩
      rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
        ← BitVec.ofNat_add, show 8 + (i - 8) = i by omega]
    by_cases h2 : i < 24
    · left; left; right; refine ⟨i - 16, by omega, ?_⟩
      rw [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
        ← BitVec.ofNat_add, show 16 + (i - 16) = i by omega]
    by_cases h3 : i < 24 + elems.length * 8
    · left; right; refine ⟨(i - 24) / 8, by omega, (i - 24) % 8, Nat.mod_lt _ (by decide), ?_⟩
      rw [BitVec.add_assoc, BitVec.add_assoc,
        show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl,
        ← BitVec.ofNat_add, ← BitVec.ofNat_add,
        show 24 + ((i - 24) / 8 * 8 + (i - 24) % 8) = i by omega]
    · right; refine ⟨i - (24 + elems.length * 8), by omega, ?_⟩
      rw [BitVec.add_assoc, ← BitVec.ofNat_add,
        show 24 + elems.length * 8 + (i - (24 + elems.length * 8)) = i by omega]
  | sarray sz ac data =>
    rw [hpay] at hP; dsimp only [LkObjPayload.atPtr] at hP
    have hD := hasFixedDom_sep (hasFixedDom_sep (hasFixedDom_sep
      (hasFixedDom_cell64 (p + 8#64) _) (hasFixedDom_cell64 (p + 16#64) _))
      (hasFixedDom_bytes (p + 24#64) data))
      (hasFixedDom_region (p + BitVec.ofNat 64 (24 + data.length))
        (o.cap - (24 + data.length))) mP hP (p + BitVec.ofNat 64 i)
    rw [hD]
    by_cases h1 : i < 16
    · left; left; left; refine ⟨i - 8, by omega, ?_⟩
      rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
        ← BitVec.ofNat_add, show 8 + (i - 8) = i by omega]
    by_cases h2 : i < 24
    · left; left; right; refine ⟨i - 16, by omega, ?_⟩
      rw [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
        ← BitVec.ofNat_add, show 16 + (i - 16) = i by omega]
    by_cases h3 : i < 24 + data.length
    · left; right; refine ⟨i - 24, by omega, ?_⟩
      rw [BitVec.add_assoc, show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl,
        ← BitVec.ofNat_add, show 24 + (i - 24) = i by omega]
    · right; refine ⟨i - (24 + data.length), by omega, ?_⟩
      rw [BitVec.add_assoc, ← BitVec.ofNat_add,
        show 24 + data.length + (i - (24 + data.length)) = i by omega]
  | string sz ac ulen data =>
    rw [hpay] at hP; dsimp only [LkObjPayload.atPtr] at hP
    have hD := hasFixedDom_sep (hasFixedDom_sep (hasFixedDom_sep (hasFixedDom_sep
      (hasFixedDom_cell64 (p + 8#64) _) (hasFixedDom_cell64 (p + 16#64) _))
      (hasFixedDom_cell64 (p + 24#64) _)) (hasFixedDom_bytes (p + 32#64) data))
      (hasFixedDom_region (p + BitVec.ofNat 64 (32 + data.length))
        (o.cap - (32 + data.length))) mP hP (p + BitVec.ofNat 64 i)
    rw [hD]
    by_cases h1 : i < 16
    · left; left; left; left; refine ⟨i - 8, by omega, ?_⟩
      rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
        ← BitVec.ofNat_add, show 8 + (i - 8) = i by omega]
    by_cases h2 : i < 24
    · left; left; left; right; refine ⟨i - 16, by omega, ?_⟩
      rw [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
        ← BitVec.ofNat_add, show 16 + (i - 16) = i by omega]
    by_cases h3 : i < 32
    · left; left; right; refine ⟨i - 24, by omega, ?_⟩
      rw [BitVec.add_assoc, show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl,
        ← BitVec.ofNat_add, show 24 + (i - 24) = i by omega]
    by_cases h4 : i < 32 + data.length
    · left; right; refine ⟨i - 32, by omega, ?_⟩
      rw [BitVec.add_assoc, show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl,
        ← BitVec.ofNat_add, show 32 + (i - 32) = i by omega]
    · right; refine ⟨i - (32 + data.length), by omega, ?_⟩
      rw [BitVec.add_assoc, ← BitVec.ofNat_add,
        show 32 + data.length + (i - (32 + data.length)) = i by omega]
  | mpz mpA mpS mpD limbs lcap =>
    rw [hpay] at hP; dsimp only [LkObjPayload.atPtr] at hP
    obtain ⟨m1, m2, hu1, _, h1, _⟩ := sep_iff.mp hP
    rw [← hu1, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; left
    have hD := hasFixedDom_sep (hasFixedDom_sep (hasFixedDom_sep
      (hasFixedDom_cell (t := i32) (p + 8#64) mpA) (hasFixedDom_cell (t := i32) (p + 12#64) mpS))
      (hasFixedDom_cell64 (p + 16#64) mpD))
      (hasFixedDom_region (p + 24#64) (o.cap - 24)) m1 h1 (p + BitVec.ofNat 64 i)
    rw [hD]; dsimp only [Ty.bytes, Ty.size]
    by_cases h1' : i < 12
    · left; left; left; refine ⟨i - 8, by omega, ?_⟩
      rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
        ← BitVec.ofNat_add, show 8 + (i - 8) = i by omega]
    by_cases h2' : i < 16
    · left; left; right; refine ⟨i - 12, by omega, ?_⟩
      rw [BitVec.add_assoc, show (12#64 : BitVec 64) = BitVec.ofNat 64 12 from rfl,
        ← BitVec.ofNat_add, show 12 + (i - 12) = i by omega]
    by_cases h3' : i < 24
    · left; right; refine ⟨i - 16, by omega, ?_⟩
      rw [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
        ← BitVec.ofNat_add, show 16 + (i - 16) = i by omega]
    · right; refine ⟨i - 24, by omega, ?_⟩
      rw [BitVec.add_assoc, show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl,
        ← BitVec.ofNat_add, show 24 + (i - 24) = i by omega]
  | thunk v f | task v f | ref v | external v f | promise v =>
    rw [hpay] at hP; dsimp only [LkObjPayload.atPtr] at hP
    -- Note: `thunk`/`task` have `cell64 (p+8) ⋆ cell64 (p+16) ⋆ region (p+24) (cap-24)`;
    -- `ref`/`promise` have `cell64 (p+8) ⋆ region (p+16) (cap-16)`!
    all_goals
      first
      | (have hD := hasFixedDom_sep (hasFixedDom_sep
            (hasFixedDom_cell64 (p + 8#64) _) (hasFixedDom_cell64 (p + 16#64) _))
            (hasFixedDom_region (p + 24#64) (o.cap - 24)) mP hP (p + BitVec.ofNat 64 i)
         rw [hD]
         by_cases h1 : i < 16
         · left; left; refine ⟨i - 8, by omega, ?_⟩
           rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
             ← BitVec.ofNat_add, show 8 + (i - 8) = i by omega]
         by_cases h2 : i < 24
         · left; right; refine ⟨i - 16, by omega, ?_⟩
           rw [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
             ← BitVec.ofNat_add, show 16 + (i - 16) = i by omega]
         · right; refine ⟨i - 24, by omega, ?_⟩
           rw [BitVec.add_assoc, show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl,
             ← BitVec.ofNat_add, show 24 + (i - 24) = i by omega])
      | (have hD := hasFixedDom_sep (hasFixedDom_cell64 (p + 8#64) _)
            (hasFixedDom_region (p + 16#64) (o.cap - 16)) mP hP (p + BitVec.ofNat 64 i)
         rw [hD]
         by_cases h1 : i < 16
         · left; refine ⟨i - 8, by omega, ?_⟩
           rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
             ← BitVec.ofNat_add, show 8 + (i - 8) = i by omega]
         · right; refine ⟨i - 16, by omega, ?_⟩
           rw [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
             ← BitVec.ofNat_add, show 16 + (i - 16) = i by omega])

/-! ## 1. `UnivEnvAt` & Universal Allocation / RC Combinators -/

/-- Unwrapped `univAddDeclDenEnvCore` exposing the exact tracked `LkHeapMap` `H` (for composable
multi-step allocation/RC proofs such as `lk_env_add_quot`). When `exactQuot = true`, also carries
`slots[0].name < 2^48` and exact `live` accounting for temporary-DAG `LkTwoZoneInv` drops. -/
@[expose] def UnivEnvAt (rt : BitVec 64) (addrs : LkTcCallbackAddrs)
    (opsPtr envPtr : BitVec 64) (lkenv : LkEnv) (exactQuot : Bool) (H : LkHeapMap)
    (m : Mem 64) : Prop :=
  ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta)
    (addrsH : List (BitVec 64)) (errBuf pad : BitVec 32)
    (entries cap len tomb ver upGen : BitVec 64) (qi tl : BitVec 32)
    (slots : List LkEnvSlot) (entAlloc : Nat) (F : Mem 64 → Prop),
    addrsH.Nodup ∧ (∀ p, (∃ o, H p = some o) ↔ p ∈ addrsH) ∧
    (∀ p o, H p = some o →
      p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p.toNat % 16 = 0 ∧
      o.hdr.rc ≠ 0#32 ∧ live p = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
      LkObjCsSzWf o ∧
      (∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
        mpD ≠ 0#64 ∧ mpD ≠ p ∧ live mpD = some lcap)) ∧
    envPtr ≠ 0#64 ∧
    ((qi &&& 1#32) != 0#32) = lkenv.quotInit ∧ tl.toNat = lkenv.trustLevel ∧
    slots.length = cap.toNat ∧
    (cap = 0#64 → entries = 0#64 ∧ len = 0#64) ∧
    (cap ≠ 0#64 → entries ≠ 0#64 ∧ (cap &&& (cap - 1#64)) = 0#64 ∧ cap.toNat < 2 ^ 59 ∧
      cap.toNat * 32 ≤ entAlloc ∧ entAlloc ≤ 2 ^ 64) ∧
    lkEnvCountUsed slots = len.toNat ∧
    LkEnvProbeWf slots ∧
    (∀ ent ∈ slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci) ∧
    (∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H ent.cinfo ci) ∧
    (∀ ent ∈ slots, (ent.state &&& 3#64) ≠ 1#64 → ent.name = 0#64) ∧
    IntervalNotInLive live opsPtr 56 ∧
    IntervalNotInLive live envPtr 64 ∧
    (0 < rm.delCap → ∃ dcap, live rm.delStack = some dcap) ∧
    (cap ≠ 0#64 →
      IntervalNotInLive live entries entAlloc ∨
      (live entries = some entAlloc ∧ (0 < rm.delCap → entries ≠ rm.delStack))) ∧
    (exactQuot = true →
      (∀ s0, slots[0]? = some s0 → s0.name.toNat < 2 ^ 48) ∧
      (∀ p o, H p = some o → o.pay.mpzBuf? = none) ∧
      rm.delCap < 2 ^ 64 ∧ (0 < rm.delCap → rm.delStack ∉ addrsH) ∧
      (∀ p, (∃ c, live p = some c) ↔
        p ∈ addrsH ∨ (0 < rm.delCap ∧ p = rm.delStack) ∨
        (cap ≠ 0#64 ∧ live entries = some entAlloc ∧ p = entries))) ∧
    ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH) ⋆
     lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
       addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
     (lkEnvFullMem envPtr entries cap len tomb qi tl ver 0#64 upGen ⋆
      (if cap = 0#64 then emp
       else lkEnvSlots entries slots ⋆
            region (entries + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc - cap.toNat * 32))) ⋆
     F) m

theorem denEnv_to_univEnvAt_exact {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr : BitVec 64} {pinned : LkHeapMap → Prop} {lkenv : LkEnv} {m : Mem 64}
    (hqif : lkenv.quotInit = false)
    (h : univAddDeclDenEnv rt addrs opsPtr pinned m envPtr lkenv) :
    ∃ H, pinned H ∧ UnivEnvAt rt addrs opsPtr envPtr lkenv true H m := by
  rcases h with ⟨H, regs, live, rm, addrsH, errBuf, pad, es, cap, len, tomb, ver, upGen, qi, tl,
    slots, entAlloc, F, hpin, hnd, hdom, hwf, hne, hqi, htl, hsl, hc0, hcne, hcnt, hpwf, hsnd,
    hcmp, hun0, hopsNi, henvNi, hdelL, hentNi, hqg, hmem⟩
  obtain ⟨h48, hdcLt, hdsNi, hLiveEq⟩ := hqg rfl hqif
  refine ⟨H, hpin, regs, live, rm, addrsH, errBuf, pad, es, cap, len, tomb, ver, upGen, qi, tl,
    slots, entAlloc, F, hnd, hdom, hwf, hne, hqi, htl, hsl, hc0, hcne, hcnt, hpwf, hsnd, hcmp,
    hun0, hopsNi, henvNi, hdelL, hentNi, ?_, hmem⟩
  refine fun _ => ⟨fun s0 hs0 => ?_, fun p o ho => (h48 p o ho).2, hdcLt, hdsNi, hLiveEq⟩
  have hmem0 : s0 ∈ slots := List.mem_of_getElem? hs0
  by_cases hu : (s0.state &&& 3#64) = 1#64
  · obtain ⟨nm, _, hnm, _, _, _, _⟩ := hsnd s0 hmem0 hu
    rcases liveNameIn_in_heap_or_scalar hnm with h0 | hsc | ⟨o, ho⟩
    · rw [h0]; decide
    · cases nm with
      | anonymous => rw [hnm]; decide
      | str _ _ =>
        rcases hnm with ⟨_, _, ⟨_, hns, _⟩, _⟩
        rw [hns] at hsc; cases hsc
      | num _ _ =>
        rcases hnm with ⟨_, _, ⟨_, hns, _⟩, _⟩
        rw [hns] at hsc; cases hsc
    · exact (h48 s0.name o ho).1
  · rw [hun0 s0 hmem0 hu]; decide

theorem univEnvAt_drop_exact {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr : BitVec 64} {lkenv : LkEnv} {H : LkHeapMap} {m : Mem 64}
    (h : UnivEnvAt rt addrs opsPtr envPtr lkenv true H m) :
    UnivEnvAt rt addrs opsPtr envPtr lkenv false H m := by
  rcases h with ⟨regs, live, rm, addrsH, errBuf, pad, es, cap, len, tomb, ver, upGen, qi, tl,
    slots, entAlloc, F, hnd, hdom, hwf, hne, hqi, htl, hsl, hc0, hcne, hcnt, hpwf, hsnd, hcmp,
    hun0, hopsNi, henvNi, hdelL, hentNi, _, hmem⟩
  exact ⟨regs, live, rm, addrsH, errBuf, pad, es, cap, len, tomb, ver, upGen, qi, tl, slots,
    entAlloc, F, hnd, hdom, hwf, hne, hqi, htl, hsl, hc0, hcne, hcnt, hpwf, hsnd, hcmp, hun0,
    hopsNi, henvNi, hdelL, hentNi, fun hc => Bool.noConfusion hc, hmem⟩

theorem univEnvAt_iff_denEnvCore_false {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr : BitVec 64} {pinned : LkHeapMap → Prop} {lkenv : LkEnv} {m : Mem 64} :
    univAddDeclDenEnvCore rt addrs opsPtr pinned false m envPtr lkenv ↔
    ∃ H, pinned H ∧ UnivEnvAt rt addrs opsPtr envPtr lkenv false H m := by
  constructor
  · rintro ⟨H, regs, live, rm, addrsH, errBuf, pad, es, cap, len, tomb, ver, upGen, qi, tl,
      slots, entAlloc, F, hpin, hnd, hdom, hwf, hne, hqi, htl, hsl, hc0, hcne, hcnt, hpwf, hsnd,
      hcmp, hun0, hopsNi, henvNi, hdelL, hentNi, _, hmem⟩
    exact ⟨H, hpin, regs, live, rm, addrsH, errBuf, pad, es, cap, len, tomb, ver, upGen, qi, tl,
      slots, entAlloc, F, hnd, hdom, hwf, hne, hqi, htl, hsl, hc0, hcne, hcnt, hpwf, hsnd, hcmp,
      hun0, hopsNi, henvNi, hdelL, hentNi, fun hc => Bool.noConfusion hc, hmem⟩
  · rintro ⟨H, hpin, regs, live, rm, addrsH, errBuf, pad, es, cap, len, tomb, ver, upGen, qi, tl,
      slots, entAlloc, F, hnd, hdom, hwf, hne, hqi, htl, hsl, hc0, hcne, hcnt, hpwf, hsnd, hcmp,
      hun0, hopsNi, henvNi, hdelL, hentNi, _, hmem⟩
    exact ⟨H, regs, live, rm, addrsH, errBuf, pad, es, cap, len, tomb, ver, upGen, qi, tl, slots,
      entAlloc, F, hpin, hnd, hdom, hwf, hne, hqi, htl, hsl, hc0, hcne, hcnt, hpwf, hsnd, hcmp,
      hun0, hopsNi, henvNi, hdelL, hentNi, fun hc => Bool.noConfusion hc, hmem⟩

theorem denEnvCore_false_to_denEnv_of_quotInit {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr : BitVec 64} {pinned : LkHeapMap → Prop} {lkenv : LkEnv} {m : Mem 64}
    (hqit : lkenv.quotInit = true)
    (h : univAddDeclDenEnvCore rt addrs opsPtr pinned false m envPtr lkenv) :
    univAddDeclDenEnv rt addrs opsPtr pinned m envPtr lkenv := by
  rcases h with ⟨H, regs, live, rm, addrsH, errBuf, pad, es, cap, len, tomb, ver, upGen, qi, tl,
    slots, entAlloc, F, hpin, hnd, hdom, hwf, hne, hqi, htl, hsl, hc0, hcne, hcnt, hpwf, hsnd,
    hcmp, hun0, hopsNi, henvNi, hdelL, hentNi, _, hmem⟩
  exact ⟨H, regs, live, rm, addrsH, errBuf, pad, es, cap, len, tomb, ver, upGen, qi, tl, slots,
    entAlloc, F, hpin, hnd, hdom, hwf, hne, hqi, htl, hsl, hc0, hcne, hcnt, hpwf, hsnd, hcmp,
    hun0, hopsNi, henvNi, hdelL, hentNi,
    fun _ hqif => Bool.noConfusion (hqit.symm.trans hqif), hmem⟩

theorem univEnvAt_to_liveHeapInv {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr : BitVec 64} {lkenv : LkEnv} {eqQ : Bool} {H : LkHeapMap} {m : Mem 64}
    (h : UnivEnvAt rt addrs opsPtr envPtr lkenv eqQ H m) : LkLiveHeapInv rt H m := by
  rcases h with ⟨regs, live, rm, addrsH, errBuf, pad, es, cap, len, tomb, ver, upGen, qi, tl,
    slots, entAlloc, F, hnd, hdom, hwf, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩
  obtain ⟨m123, mF, hu1, hd1, h123, _⟩ := sep_iff.mp hmem
  obtain ⟨m12, mE, hu2, hd2, h12, _⟩ := sep_iff.mp h123
  obtain ⟨mC, mO, hu3, hd3, hC, _⟩ := sep_iff.mp h12
  have hCore : LkLiveHeapInvCore rt H mC := ⟨regs, live, rm, addrsH, hnd, hdom, hwf, hC⟩
  have s : (((LkLiveHeapInvCore rt H ⋆ Eq mO) ⋆ Eq mE) ⋆ Eq mF) m :=
    sep_iff.mpr ⟨m123, mF, hu1, hd1,
      sep_iff.mpr ⟨m12, mE, hu2, hd2, sep_iff.mpr ⟨mC, mO, hu3, hd3, hCore, rfl⟩, rfl⟩, rfl⟩
  rw [sep_assoc, sep_assoc] at s; exact ⟨_, s⟩

private theorem lkRtMetaMem_liveObjs_eq {rt : BitVec 64} {rm0 rm : LkRtMeta}
    {F0 F1 : Mem 64 → Prop} {m : Mem 64} (k : Nat)
    (h0 : (lkRtMetaMem rt rm0 ⋆ F0) m) (h1 : (lkRtMetaMem rt rm ⋆ F1) m) :
    lkRtMetaMem rt { rm with liveObjs := k } = lkRtMetaMem rt { rm0 with liveObjs := k } := by
  dsimp only [lkRtMetaMem] at h0 h1 ⊢
  have p0 : ∀ {A B C D E G F : Mem 64 → Prop},
      ((((((A ⋆ B) ⋆ C) ⋆ D) ⋆ E) ⋆ G) ⋆ F) m →
      (∃ R, (A ⋆ R) m) ∧ (∃ R, (B ⋆ R) m) ∧ (∃ R, (C ⋆ R) m) ∧
      (∃ R, (E ⋆ R) m) ∧ (∃ R, (G ⋆ R) m) := by
    intro A B C D E G F h
    exact ⟨⟨_, (by ac_rfl : ((((((A ⋆ B) ⋆ C) ⋆ D) ⋆ E) ⋆ G) ⋆ F) =
        (A ⋆ (B ⋆ C ⋆ D ⋆ E ⋆ G ⋆ F))) ▸ h⟩,
     ⟨_, (by ac_rfl : ((((((A ⋆ B) ⋆ C) ⋆ D) ⋆ E) ⋆ G) ⋆ F) =
        (B ⋆ (A ⋆ C ⋆ D ⋆ E ⋆ G ⋆ F))) ▸ h⟩,
     ⟨_, (by ac_rfl : ((((((A ⋆ B) ⋆ C) ⋆ D) ⋆ E) ⋆ G) ⋆ F) =
        (C ⋆ (A ⋆ B ⋆ D ⋆ E ⋆ G ⋆ F))) ▸ h⟩,
     ⟨_, (by ac_rfl : ((((((A ⋆ B) ⋆ C) ⋆ D) ⋆ E) ⋆ G) ⋆ F) =
        (E ⋆ (A ⋆ B ⋆ C ⋆ D ⋆ G ⋆ F))) ▸ h⟩,
     ⟨_, (by ac_rfl : ((((((A ⋆ B) ⋆ C) ⋆ D) ⋆ E) ⋆ G) ⋆ F) =
        (G ⋆ (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F))) ▸ h⟩⟩
  obtain ⟨a0, b0, c0, e0, g0⟩ := p0 h0
  obtain ⟨a1, b1, c1, e1, g1⟩ := p0 h1
  have h1' : rm.delStack = rm0.delStack := upCell64_det a1 a0
  have h2' : BitVec.ofNat 64 rm.delLen = BitVec.ofNat 64 rm0.delLen := upCell64_det b1 b0
  have h3' : BitVec.ofNat 64 rm.delCap = BitVec.ofNat 64 rm0.delCap := upCell64_det c1 c0
  have h5' : BitVec.ofNat 64 rm.liveMpzLimbs = BitVec.ofNat 64 rm0.liveMpzLimbs :=
    upCell64_det e1 e0
  have h6' : BitVec.ofNat 64 rm.oomDrops = BitVec.ofNat 64 rm0.oomDrops := upCell64_det g1 g0
  rw [h1', h2', h3', h5', h6']

private theorem lkHeapObjsMem_insert_fresh_q {H : LkHeapMap} {p : BitVec 64} {o : LkHeapObj}
    {addrs : List (BitVec 64)} (hni : p ∉ addrs) :
    lkHeapObjsMem (H.insert p o) (p :: addrs) = (o.atPtr p ⋆ lkHeapObjsMem H addrs) := by
  dsimp only [lkHeapObjsMem]; rw [LkHeapMap.insert, ite_eq_left rfl]; congr 1
  induction addrs with
  | nil => rfl
  | cons x xs ih =>
    have hne : x ≠ p := fun h => hni (h ▸ List.mem_cons_self)
    dsimp only [lkHeapObjsMem]
    rw [LkHeapMap.insert, ite_eq_right hne, ih (fun h => hni (List.mem_cons_of_mem _ h))]

/-- Universal fresh-object allocation step on `UnivEnvAt`: inserts `o` at `p` (`live p = none`,
`liveObjs` bumped to `k`), preserving ALL `UnivEnvAt` invariants including `IntervalNotInLive`,
`delStack`, `entries`, and exact `live` accounting, with `H p = none` and
`LkHeapLeSticky H (H.insert p o)`. -/
theorem univEnvAt_alloc_obj {rt p : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr : BitVec 64} {lkenv : LkEnv} {eqQ : Bool} {H : LkHeapMap} {o : LkHeapObj}
    {regs regs' : List RegionEntry} {live : AllocMap} {rm : LkRtMeta} {k : Nat}
    {m m' mR : Mem 64}
    (hp0 : p ≠ 0#64) (hpns : isTaggedScalar p = false) (hpal : p.toNat % 16 = 0)
    (hrc : o.hdr.rc ≠ 0#32) (hwfO : o.pay.Wf o.hdr o.cap) (hcsO : LkObjCsSzWf o)
    (hmpz : o.pay.mpzBuf? = none) (hfresh : live p = none)
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr lkenv eqQ H m)
    (hm : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ Eq mR) m)
    (hm' : (MultiHeapInv rt regs' (live.insert p o.cap) ⋆
      lkRtMetaMem rt { rm with liveObjs := k } ⋆ o.atPtr p ⋆ Eq mR) m') :
    H p = none ∧ LkHeapLeSticky H (H.insert p o) ∧
    UnivEnvAt rt addrs opsPtr envPtr lkenv eqQ (H.insert p o) m' := by
  rcases hEnv with ⟨regs0, live0, rm0, addrsH, errBuf, pad, es, cap, len, tomb, ver, upGen, qi,
    tl, slots, entAlloc, F, hnd, hdom, hwf, hne, hqi, htl, hsl, hc0, hcne, hcnt, hpwf, hsnd, hcmp,
    hun0, hopsNi, henvNi, hdelL, hentNi, hexQ, hmem⟩
  let Ptail := lkHeapObjsMem H addrsH ⋆
    lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
      addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
    (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
     (if cap = 0#64 then emp
      else lkEnvSlots es slots ⋆
           region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc - cap.toNat * 32))) ⋆ F
  have h1 : (MultiHeapInv rt regs0 live0 ⋆ (lkRtMetaMem rt rm0 ⋆ Ptail)) m := by
    have e : ((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrsH) ⋆
        lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
        (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
         (if cap = 0#64 then emp
          else lkEnvSlots es slots ⋆
               region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc - cap.toNat * 32))) ⋆ F) =
      (MultiHeapInv rt regs0 live0 ⋆ (lkRtMetaMem rt rm0 ⋆ Ptail)) := by dsimp only [Ptail]; ac_rfl
    exact e ▸ hmem
  have hmS : (MultiHeapInv rt regs live ⋆ (lkRtMetaMem rt rm ⋆ Eq mR)) m := by
    simpa only [sep_assoc] using hm
  obtain ⟨mA0, hmA0, hPA0⟩ := sep_tighten_r h1
  obtain ⟨mA1, hmA1, hPA1⟩ := sep_tighten_r hmS
  obtain ⟨rfl, rfl, rfl⟩ := multiHeapInv_det_split hmA1 hmA0
  obtain ⟨mR0, hmR0, hPR0⟩ := sep_tighten_r hPA0
  have rflR : mR0 = mR := lkRtMetaMem_det_split hmR0 hPA1
  subst rflR
  have hRmEq := lkRtMetaMem_liveObjs_eq k hmR0 hPA1
  rw [hRmEq] at hm'
  let rm0' : LkRtMeta := { rm0 with liveObjs := k }
  have hHnone : H p = none := by
    cases hhp : H p with
    | none => rfl
    | some o0 => have hl := (hwf p o0 hhp).2.2.2.2.1; rw [hfresh] at hl; cases hl
  have hni : p ∉ addrsH := fun hm_ => by
    obtain ⟨o0, ho0⟩ := (hdom p).mpr hm_; rw [hHnone] at ho0; cases ho0
  have hLeSt : LkHeapLeSticky H (H.insert p o) := by
    refine ⟨fun q oq _ hq => ?_, fun q oq hq hs => ?_⟩
    · have hne' : q ≠ p := fun he => by rw [he, hHnone] at hq; cases hq
      exact ⟨oq, by simp [LkHeapMap.insert, hne', hq], rfl, rfl, rfl, rfl⟩
    · have hne' : q ≠ p := fun he => by rw [he, hHnone] at hq; cases hq
      exact ⟨oq, by simp [LkHeapMap.insert, hne', hq], hs⟩
  have hmem' : ((MultiHeapInv rt regs' (live.insert p o.cap) ⋆ lkRtMetaMem rt rm0' ⋆
      lkHeapObjsMem (H.insert p o) (p :: addrsH)) ⋆
      lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
      (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
       (if cap = 0#64 then emp
        else lkEnvSlots es slots ⋆
             region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc - cap.toNat * 32))) ⋆
      F) m' := by
    rw [lkHeapObjsMem_insert_fresh_q hni]
    have hm'P : (MultiHeapInv rt regs' (live.insert p o.cap) ⋆
        lkRtMetaMem rt rm0' ⋆ o.atPtr p ⋆ Ptail) m' := by
      obtain ⟨ma, _, hu, hd, ha, rfl⟩ := sep_iff.mp hm'
      exact sep_iff.mpr ⟨ma, mR0, hu, hd, ha, hPR0⟩
    have e : (MultiHeapInv rt regs' (live.insert p o.cap) ⋆
        lkRtMetaMem rt rm0' ⋆ o.atPtr p ⋆ Ptail) =
      ((MultiHeapInv rt regs' (live.insert p o.cap) ⋆ lkRtMetaMem rt rm0' ⋆
        (o.atPtr p ⋆ lkHeapObjsMem H addrsH)) ⋆
       lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
         addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
       (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
        (if cap = 0#64 then emp
         else lkEnvSlots es slots ⋆
              region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc - cap.toNat * 32))) ⋆
       F) := by dsimp only [Ptail]; ac_rfl
    exact e ▸ hm'P
  have hNotAtP : ∀ {P : Mem 64 → Prop} {base : BitVec 64} {n : Nat},
      (∀ mP, P mP → ∀ j < n, base + BitVec.ofNat 64 j ∈ mP) →
      (∃ R1, (o.atPtr p ⋆ P ⋆ R1) m') →
      IntervalNotInLive live base n →
      IntervalNotInLive (live.insert p o.cap) base n := by
    intro P base n hIn ⟨R1, hSep⟩ hOld j hj q c hq i hi heq
    by_cases hqp : q = p
    · subst hqp; rw [AllocMap.insert_self] at hq
      have hc : c = o.cap := (Option.some.inj hq).symm; subst hc
      rw [sep_assoc] at hSep
      exact sep_disjoint_mem_q hSep
        (fun m1 hm1 => heq ▸ lkHeapObj_atPtr_has_byte hm1 hi)
        (fun m2 hm2 => by
          obtain ⟨ma, _, hu, _, ha, _⟩ := sep_iff.mp hm2
          rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
          exact Or.inl (hIn ma ha j hj))
    · rw [AllocMap.insert_ne _ hqp] at hq
      exact hOld j hj q c hq i hi heq
  have hSepOps : ∃ R1, (o.atPtr p ⋆
      lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ R1) m' := by
    rw [lkHeapObjsMem_insert_fresh_q hni] at hmem'
    refine ⟨(MultiHeapInv rt regs' (live.insert p o.cap) ⋆ lkRtMetaMem rt rm0' ⋆
      lkHeapObjsMem H addrsH) ⋆
      (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
       (if cap = 0#64 then emp
        else lkEnvSlots es slots ⋆
             region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc - cap.toNat * 32))) ⋆ F, ?_⟩
    have e : ((MultiHeapInv rt regs' (live.insert p o.cap) ⋆ lkRtMetaMem rt rm0' ⋆
        (o.atPtr p ⋆ lkHeapObjsMem H addrsH)) ⋆
        lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
        (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
         (if cap = 0#64 then emp
          else lkEnvSlots es slots ⋆
               region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc - cap.toNat * 32))) ⋆ F) =
      (o.atPtr p ⋆
        lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
        ((MultiHeapInv rt regs' (live.insert p o.cap) ⋆ lkRtMetaMem rt rm0' ⋆
          lkHeapObjsMem H addrsH) ⋆
         (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
          (if cap = 0#64 then emp
           else lkEnvSlots es slots ⋆
                region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc - cap.toNat * 32))) ⋆
         F)) := by ac_rfl
    exact e ▸ hmem'
  have hSepEnv : ∃ R1, (o.atPtr p ⋆
      lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆ R1) m' := by
    rw [lkHeapObjsMem_insert_fresh_q hni] at hmem'
    refine ⟨(MultiHeapInv rt regs' (live.insert p o.cap) ⋆ lkRtMetaMem rt rm0' ⋆
      lkHeapObjsMem H addrsH) ⋆
      lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
      (if cap = 0#64 then emp
       else lkEnvSlots es slots ⋆
            region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc - cap.toNat * 32)) ⋆ F, ?_⟩
    have e : ((MultiHeapInv rt regs' (live.insert p o.cap) ⋆ lkRtMetaMem rt rm0' ⋆
        (o.atPtr p ⋆ lkHeapObjsMem H addrsH)) ⋆
        lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
        (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
         (if cap = 0#64 then emp
          else lkEnvSlots es slots ⋆
               region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc - cap.toNat * 32))) ⋆ F) =
      (o.atPtr p ⋆
        lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
        ((MultiHeapInv rt regs' (live.insert p o.cap) ⋆ lkRtMetaMem rt rm0' ⋆
          lkHeapObjsMem H addrsH) ⋆
         lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
           addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
         (if cap = 0#64 then emp
          else lkEnvSlots es slots ⋆
               region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc - cap.toNat * 32)) ⋆
         F)) := by ac_rfl
    exact e ▸ hmem'
  refine ⟨hHnone, hLeSt, regs', live.insert p o.cap, rm0', p :: addrsH, errBuf, pad, es, cap, len,
    tomb, ver, upGen, qi, tl, slots, entAlloc, F, List.nodup_cons.mpr ⟨hni, hnd⟩, ?_, ?_, hne, hqi,
    htl, hsl, hc0, hcne, hcnt, hpwf, ?_, ?_, hun0,
    hNotAtP (fun _ h _ hj => mem_in_ops_q h hj) hSepOps hopsNi,
    hNotAtP (fun _ h _ hj => mem_in_envFull_q h hj) hSepEnv henvNi,
    ?_, ?_, ?_, hmem'⟩
  · intro q; by_cases hqp : q = p
    · subst hqp; simp [LkHeapMap.insert]
    · simp [LkHeapMap.insert, hqp, hdom q]
  · intro q oq hq; by_cases hqp : q = p
    · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
      exact ⟨hp0, hpns, hpal, hrc, AllocMap.insert_self live q o.cap, hwfO, hcsO,
        fun _ _ h => by rw [hmpz] at h; cases h⟩
    · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq
      have w := hwf q oq hq
      exact ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, by rw [AllocMap.insert_ne _ hqp]; exact w.2.2.2.2.1,
        w.2.2.2.2.2.1, w.2.2.2.2.2.2.1, fun mpD lcap hmp =>
          let hm0 := w.2.2.2.2.2.2.2 mpD lcap hmp
          have hmpNe : mpD ≠ p := fun he => by rw [he, hfresh] at hm0; cases hm0.2.2
          ⟨hm0.1, hm0.2.1, by rw [AllocMap.insert_ne _ hmpNe]; exact hm0.2.2⟩⟩
  · intro ent hent hst
    obtain ⟨nm, ci, hnm, hh, hci, hcnm, hf⟩ := hsnd ent hent hst
    exact ⟨nm, ci, liveNameIn_mono hLeSt.1 hnm, hh, liveCInfoIn_mono hLeSt.1 hci, hcnm, hf⟩
  · intro nm ci hf
    obtain ⟨ent, hent, hst, hnm, hh, hci⟩ := hcmp nm ci hf
    exact ⟨ent, hent, hst, liveNameIn_mono hLeSt.1 hnm, hh, liveCInfoIn_mono hLeSt.1 hci⟩
  · intro hdc; obtain ⟨dcap, hdcap⟩ := hdelL hdc
    have hneDs : rm0.delStack ≠ p := fun he => by rw [he, hfresh] at hdcap; cases hdcap
    exact ⟨dcap, by rw [AllocMap.insert_ne _ hneDs]; exact hdcap⟩
  · intro hcapNe
    rcases hentNi hcapNe with hNi | ⟨hlvE, hneDs⟩
    · left
      have hSepEnt : ∃ R1, (o.atPtr p ⋆
          (lkEnvSlots es slots ⋆
           region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc - cap.toNat * 32)) ⋆
          R1) m' := by
        rw [lkHeapObjsMem_insert_fresh_q hni, ite_eq_right hcapNe] at hmem'
        refine ⟨(MultiHeapInv rt regs' (live.insert p o.cap) ⋆ lkRtMetaMem rt rm0' ⋆
          lkHeapObjsMem H addrsH) ⋆
          lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
            addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
          lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆ F, ?_⟩
        have e : ((MultiHeapInv rt regs' (live.insert p o.cap) ⋆ lkRtMetaMem rt rm0' ⋆
            (o.atPtr p ⋆ lkHeapObjsMem H addrsH)) ⋆
            lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
              addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
            (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
             (lkEnvSlots es slots ⋆
              region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc - cap.toNat * 32))) ⋆ F) =
          (o.atPtr p ⋆
            (lkEnvSlots es slots ⋆
             region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc - cap.toNat * 32)) ⋆
            ((MultiHeapInv rt regs' (live.insert p o.cap) ⋆ lkRtMetaMem rt rm0' ⋆
              lkHeapObjsMem H addrsH) ⋆
             lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
               addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
             lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆ F)) := by ac_rfl
        exact e ▸ hmem'
      exact hNotAtP (fun _ h _ hj => mem_in_lkEnvSlots_reg_q (hsl.symm ▸ (hcne hcapNe).2.2.2.1)
        (hsl.symm ▸ h) hj) hSepEnt hNi
    · right
      have hneE : es ≠ p := fun he => by rw [he, hfresh] at hlvE; cases hlvE
      exact ⟨by rw [AllocMap.insert_ne _ hneE]; exact hlvE, hneDs⟩
  · intro heqT
    obtain ⟨hs0, hNoMpz, hdcLt, hdsNi, hLiveEq⟩ := hexQ heqT
    refine ⟨hs0, fun q oq hq => ?_, hdcLt, fun hdc hmem => ?_, fun q => ?_⟩
    · by_cases hqp : q = p
      · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
        subst hq; exact hmpz
      · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hNoMpz q oq hq
    · rcases List.mem_cons.mp hmem with hpeq | hmold
      · obtain ⟨dcap, hdcap⟩ := hdelL hdc; rw [hpeq, hfresh] at hdcap; cases hdcap
      · exact hdsNi hdc hmold
    · have hEntEq : (cap ≠ 0#64 ∧ (live.insert p o.cap) es = some entAlloc ∧ q = es) ↔
          (cap ≠ 0#64 ∧ live es = some entAlloc ∧ q = es) := by
        by_cases hep : es = p
        · subst hep; simp only [hfresh, reduceCtorEq, false_and, and_false, iff_false]
          rintro ⟨hcn, hlv', _⟩
          rcases hentNi hcn with hNi | ⟨hlv0, _⟩
          · have h0lt : 0 < entAlloc := by
              have hcp : 0 < cap.toNat := by
                by_cases hz : cap.toNat = 0
                · exact absurd (BitVec.eq_of_toNat_eq hz) hcn
                · omega
              have := (hcne hcn).2.2.2.1; omega
            have hSepEnt : ∃ R1, (o.atPtr es ⋆
                (lkEnvSlots es slots ⋆
                 region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc - cap.toNat * 32)) ⋆
                R1) m' := by
              rw [lkHeapObjsMem_insert_fresh_q hni, ite_eq_right hcn] at hmem'
              refine ⟨(MultiHeapInv rt regs' (live.insert es o.cap) ⋆ lkRtMetaMem rt rm0' ⋆
                lkHeapObjsMem H addrsH) ⋆
                lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
                  addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
                lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆ F, ?_⟩
              have e : ((MultiHeapInv rt regs' (live.insert es o.cap) ⋆ lkRtMetaMem rt rm0' ⋆
                  (o.atPtr es ⋆ lkHeapObjsMem H addrsH)) ⋆
                  lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
                    addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
                  (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
                   (lkEnvSlots es slots ⋆
                    region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc - cap.toNat * 32))) ⋆
                  F) =
                (o.atPtr es ⋆
                  (lkEnvSlots es slots ⋆
                   region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc - cap.toNat * 32)) ⋆
                  ((MultiHeapInv rt regs' (live.insert es o.cap) ⋆ lkRtMetaMem rt rm0' ⋆
                    lkHeapObjsMem H addrsH) ⋆
                   lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
                     addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
                   lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆ F)) := by ac_rfl
              exact e ▸ hmem'
            obtain ⟨R1, hSep⟩ := hSepEnt
            rw [sep_assoc] at hSep
            have hoCap : o.cap = entAlloc :=
              Option.some.inj (by rw [AllocMap.insert_self] at hlv'; exact hlv')
            exact sep_disjoint_mem_q hSep
              (fun m1 hm1 => lkHeapObj_atPtr_has_byte hm1 (hoCap.symm ▸ h0lt))
              (fun m2 hm2 => by
                obtain ⟨ma, _, hu, _, ha, _⟩ := sep_iff.mp hm2
                rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
                exact Or.inl (mem_in_lkEnvSlots_reg_q (hsl.symm ▸ (hcne hcn).2.2.2.1)
                  (hsl.symm ▸ ha) h0lt))
          · rw [hfresh] at hlv0; cases hlv0
        · rw [AllocMap.insert_ne _ hep]
      by_cases hqp : q = p
      · subst hqp; simp [AllocMap.insert_self]
      · simp only [AllocMap.insert_ne _ hqp, List.mem_cons, hqp, false_or, hEntEq]
        exact hLiveEq q

private theorem lkIncRcN_fields_q (h : LeanObjHdr) (n : Nat) :
    (lkIncRcN h n).tag = h.tag ∧ (lkIncRcN h n).other = h.other ∧
    (lkIncRcN h n).csSz = h.csSz := by
  unfold lkIncRcN
  split
  · exact ⟨rfl, rfl, rfl⟩
  · split
    · split <;> exact ⟨rfl, rfl, rfl⟩
    · split
      · exact ⟨rfl, rfl, rfl⟩
      · split <;> exact ⟨rfl, rfl, rfl⟩

private theorem lkDecRc1_fields_q (h : LeanObjHdr) :
    (lkDecRc1 h).tag = h.tag ∧ (lkDecRc1 h).other = h.other ∧
    (lkDecRc1 h).csSz = h.csSz := by
  unfold lkDecRc1
  split
  · exact ⟨rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl⟩

private theorem lkHeapObjsMem_replace_hdr_q {H : LkHeapMap} {p : BitVec 64} {o : LkHeapObj}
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
        rw [sep_comm Pa (lkHeapObjsMem H as), sep_assoc] at hsep
        exact hsep
      have hsub := lkHeapObjsMem_replace_hdr_q hnd'.2 hmem' ho hsep' hm hmw
      rw [← sep_assoc, sep_comm (lkHeapObjsMem _ as) Pa] at hsub
      exact hsub

private theorem univEnvAt_update_rc_aux {rt p : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr : BitVec 64} {lkenv : LkEnv} {eqQ : Bool} {H : LkHeapMap} {o : LkHeapObj}
    {rc' : BitVec 32} {m mw mR : Mem 64}
    (ho : H p = some o) (hrc' : rc' ≠ 0#32)
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr lkenv eqQ H m)
    (hm : (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ Eq mR) m)
    (hmw : (LeanObjHdr.bytesRep.atPtr p { o.hdr with rc := rc' } ⋆ Eq mR) mw) :
    UnivEnvAt rt addrs opsPtr envPtr lkenv eqQ
      (H.insert p { o with hdr := { o.hdr with rc := rc' } }) mw := by
  rcases hEnv with ⟨regs, live, rm, addrsH, errBuf, pad, es, cap, len, tomb, ver, upGen, qi, tl,
    slots, entAlloc, F, hnd, hdom, hwf, hne, hqi, htl, hsl, hc0, hcne, hcnt, hpwf, hsnd, hcmp,
    hun0, hopsNi, henvNi, hdelL, hentNi, hexQ, hmem⟩
  let H' := H.insert p { o with hdr := { o.hdr with rc := rc' } }
  have hLe : H ⊆_heap H' := fun q oq _ hq => by
    by_cases hqp : q = p
    · subst hqp; rw [ho] at hq; injection hq with he; subst he
      exact ⟨{ o with hdr := { o.hdr with rc := rc' } }, by simp [H', LkHeapMap.insert],
        rfl, rfl, rfl, rfl⟩
    · exact ⟨oq, by simp [H', LkHeapMap.insert, hqp, hq], rfl, rfl, rfl, rfl⟩
  have hmemP : p ∈ addrsH := (hdom p).mp ⟨o, ho⟩
  let Pout := (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm) ⋆
    lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
      addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
    (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
     (if cap = 0#64 then emp
      else lkEnvSlots es slots ⋆
           region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc - cap.toNat * 32))) ⋆ F
  have h1 : (lkHeapObjsMem H addrsH ⋆ Pout) m := by
    have e : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH) ⋆
        lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
        (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
         (if cap = 0#64 then emp
          else lkEnvSlots es slots ⋆
               region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc - cap.toNat * 32))) ⋆ F) =
      (lkHeapObjsMem H addrsH ⋆ Pout) := by dsimp only [Pout]; ac_rfl
    exact e ▸ hmem
  have h2 := lkHeapObjsMem_replace_hdr_q (rc' := rc') hnd hmemP ho h1 hm hmw
  have hmem' : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H' addrsH) ⋆
      lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
      (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
       (if cap = 0#64 then emp
        else lkEnvSlots es slots ⋆
             region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc - cap.toNat * 32))) ⋆
      F) mw := by
    have e : (lkHeapObjsMem H' addrsH ⋆ Pout) =
      ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H' addrsH) ⋆
       lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
         addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
       (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
        (if cap = 0#64 then emp
         else lkEnvSlots es slots ⋆
              region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc - cap.toNat * 32))) ⋆
       F) := by dsimp only [Pout]; ac_rfl
    exact e ▸ h2
  refine ⟨regs, live, rm, addrsH, errBuf, pad, es, cap, len, tomb, ver, upGen, qi, tl, slots,
    entAlloc, F, hnd, ?_, ?_, hne, hqi, htl, hsl, hc0, hcne, hcnt, hpwf, ?_, ?_, hun0, hopsNi,
    henvNi, hdelL, hentNi, ?_, hmem'⟩
  · intro q; by_cases hqp : q = p
    · subst hqp; simp [LkHeapMap.insert, hmemP]
    · simp [LkHeapMap.insert, hqp, hdom q]
  · intro q oq hq; by_cases hqp : q = p
    · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
      have w := hwf q o ho
      have hpayWf : o.pay.Wf { o.hdr with rc := rc' } o.cap := by
        cases hp : o.pay <;> rw [hp] at w <;> exact w.2.2.2.2.2.1
      exact ⟨w.1, w.2.1, w.2.2.1, hrc', w.2.2.2.2.1, hpayWf,
        fun objs sc hp => w.2.2.2.2.2.2.1 objs sc hp, w.2.2.2.2.2.2.2⟩
    · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hwf q oq hq
  · intro ent hent hst
    obtain ⟨nm, ci, hnm, hh, hci, hcnm, hf⟩ := hsnd ent hent hst
    exact ⟨nm, ci, liveNameIn_mono hLe hnm, hh, liveCInfoIn_mono hLe hci, hcnm, hf⟩
  · intro nm ci hf
    obtain ⟨ent, hent, hst, hnm, hh, hci⟩ := hcmp nm ci hf
    exact ⟨ent, hent, hst, liveNameIn_mono hLe hnm, hh, liveCInfoIn_mono hLe hci⟩
  · intro heqT
    obtain ⟨hs0, hNoMpz, hdcLt, hdsNi, hLiveEq⟩ := hexQ heqT
    refine ⟨hs0, fun q oq hq => ?_, hdcLt, hdsNi, hLiveEq⟩
    by_cases hqp : q = p
    · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
      subst hq; exact hNoMpz q o ho
    · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hNoMpz q oq hq

/-- `lkIncSpec` step on `UnivEnvAt` exposing exact `H.incAtN o 1` and `LkHeapLeSticky`. -/
theorem univEnvAt_inc_step {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr o : BitVec 64} {lkenv : LkEnv} {eqQ : Bool} {H : LkHeapMap}
    {m : Mem 64} {Q : Post []}
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr lkenv eqQ H m)
    (hIn : o = 0#64 ∨ isTaggedScalar o = true ∨ ∃ eo, H o = some eo)
    (hInc : lkIncSpec (o, ()) m Q (fun _ _ _ _ => False)) :
    lkIncSpec (o, ()) m
      (fun () m' =>
        Q () m' ∧ LkHeapLeSticky H (H.incAtN o 1) ∧
        UnivEnvAt rt addrs opsPtr envPtr lkenv eqQ (H.incAtN o 1) m')
      (fun _ _ _ _ => False) := by
  dsimp only [lkIncSpec] at hInc ⊢
  by_cases htriv : o = 0#64 ∨ isTaggedScalar o = true
  · rw [ite_eq_left htriv] at hInc ⊢
    have hNone : H o = none := by
      cases hho : H o with
      | none => rfl
      | some eo =>
        rcases hEnv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwf, _⟩
        have w := hwf o eo hho
        rcases htriv with rfl | hsc
        · exact absurd rfl w.1
        · rw [w.2.1] at hsc; cases hsc
    have hEq : H.incAtN o 1 = H := by unfold LkHeapMap.incAtN; rw [hNone]
    rw [hEq]; exact ⟨hInc, LkHeapLeSticky.refl H, hEnv⟩
  rw [ite_eq_right htriv] at hInc ⊢
  obtain ⟨eo, heo⟩ := (hIn.resolve_left (fun h => htriv (Or.inl h))).resolve_left
    (fun h => htriv (Or.inr h))
  rcases hInc with ⟨hdr, R, hm, hk⟩
  obtain ⟨mR, hmR, hR⟩ := sep_tighten_r hm
  refine ⟨hdr, Eq mR, hmR, fun m' hm' => ?_⟩
  have hQ' : Q () m' := by
    obtain ⟨ma, _, hu, hd, ha, rfl⟩ := sep_iff.mp hm'
    exact hk m' (sep_iff.mpr ⟨ma, mR, hu, hd, ha, hR⟩)
  have hHdrEq : hdr = eo.hdr := by
    obtain ⟨Fo, hoSep⟩ := lkLiveHeapInv_obj_sep (univEnvAt_to_liveHeapInv hEnv) heo
    dsimp only [LkHeapObj.atPtr] at hoSep; rw [sep_assoc] at hoSep
    exact upHdrAt_det ⟨R, hm⟩ ⟨_, hoSep⟩
  subst hHdrEq
  have hrcNe : (lkIncRcN eo.hdr 1).rc ≠ 0#32 := by
    rcases hEnv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwf, _⟩
    exact lkIncRcN_ne_zero (hwf o eo heo).2.2.2.1
  have hhdrForm : lkIncRcN eo.hdr 1 = { eo.hdr with rc := (lkIncRcN eo.hdr 1).rc } := by
    obtain ⟨ht, hoth, hcs⟩ := lkIncRcN_fields_q eo.hdr 1
    cases h1 : lkIncRcN eo.hdr 1
    rw [h1] at ht hoth hcs; dsimp only at ht hoth hcs; subst ht hoth hcs; rfl
  have hIncEq : H.incAtN o 1 =
      H.insert o { eo with hdr := { eo.hdr with rc := (lkIncRcN eo.hdr 1).rc } } := by
    unfold LkHeapMap.incAtN; rw [heo]; dsimp only; rw [hhdrForm]
  rw [hIncEq]
  refine ⟨hQ', ?_, univEnvAt_update_rc_aux heo hrcNe hEnv hmR (hhdrForm ▸ hm')⟩
  have := lkHeapLeSticky_of_inc heo; rwa [hhdrForm] at this

/-- Non-last-ref `lkDecCoreSpec` step on `UnivEnvAt`: for any `o` with `H o = some eo` and
`lkRcIsLastRef eo.hdr.rc = false` (covering BOTH sticky-drop and shared `rc ≥ 2` objects like all
15 objects in `lkQuotRbUnwind`), decrements `o` in place via `lkDecCoreSpec_nonLastRef_step`! -/
theorem univEnvAt_dec_nonLastRef_step {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr o : BitVec 64} {lkenv : LkEnv} {eqQ : Bool} {H : LkHeapMap} {eo : LkHeapObj}
    {m : Mem 64} {Q : Post [i32]}
    (ho : H o = some eo) (hnl : lkRcIsLastRef eo.hdr.rc = false)
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr lkenv eqQ H m)
    (hDec : lkDecCoreSpec (rt, o, ()) m Q (fun _ _ _ _ => False)) :
    lkDecCoreSpec (rt, o, ()) m
      (fun r m' =>
        Q r m' ∧ LkHeapLeSticky H (H.decSharedAt o) ∧
        UnivEnvAt rt addrs opsPtr envPtr lkenv eqQ (H.decSharedAt o) m')
      (fun _ _ _ _ => False) := by
  obtain ⟨F0, hF0⟩ := univEnvAt_to_liveHeapInv hEnv
  have hStep := lkDecCoreSpec_nonLastRef_step ho hnl hF0 hDec
  refine lkDecCoreSpec_mono _ _ _ _ _ _ hStep fun r m' ⟨hq, _, _, _, mR, hm, hm'⟩ => ?_
  have hrc0 : eo.hdr.rc ≠ 0#32 := by
    rcases hEnv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwf, _⟩
    exact (hwf o eo ho).2.2.2.1
  have hrc' : (lkDecRc1 eo.hdr).rc ≠ 0#32 := lkDecRc1_never_zero hrc0
  have hhdrForm : lkDecRc1 eo.hdr = { eo.hdr with rc := (lkDecRc1 eo.hdr).rc } := by
    obtain ⟨ht, hoth, hcs⟩ := lkDecRc1_fields_q eo.hdr
    cases h1 : lkDecRc1 eo.hdr
    rw [h1] at ht hoth hcs; dsimp only at ht hoth hcs; subst ht hoth hcs; rfl
  have hDecEq : H.decSharedAt o =
      H.insert o { eo with hdr := { eo.hdr with rc := (lkDecRc1 eo.hdr).rc } } := by
    unfold LkHeapMap.decSharedAt; rw [ho]; dsimp only; rw [hhdrForm]
  rw [hDecEq]
  refine ⟨hq, ?_, univEnvAt_update_rc_aux ho hrc' hEnv hm (hhdrForm ▸ hm')⟩
  have := lkHeapLeSticky_of_dec ho; rwa [hhdrForm] at this

theorem univEnvAt_same_live {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr : BitVec 64} {lkenv : LkEnv} {eqQ : Bool} {H : LkHeapMap}
    {regs regs' : List RegionEntry} {live : AllocMap} {mR m m' : Mem 64}
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr lkenv eqQ H m)
    (hm : (MultiHeapInv rt regs live ⋆ Eq mR) m)
    (hm' : (MultiHeapInv rt regs' live ⋆ Eq mR) m') :
    UnivEnvAt rt addrs opsPtr envPtr lkenv eqQ H m' := by
  rcases hEnv with ⟨regs0, live0, rm, addrsH, errBuf, pad, es, cap, len, tomb, ver, upGen, qi, tl,
    slots, entAlloc, F, hnd, hdom, hwf, hne, hqi, htl, hsl, hc0, hcne, hcnt, hpwf, hsnd, hcmp,
    hun0, hopsNi, henvNi, hdelL, hentNi, hexQ, hmem⟩
  let Ptail := (lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH) ⋆
    lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
      addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
    (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
     (if cap = 0#64 then emp
      else lkEnvSlots es slots ⋆
           region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc - cap.toNat * 32))) ⋆ F
  have h1 : (MultiHeapInv rt regs0 live0 ⋆ Ptail) m := by
    have e : ((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH) ⋆
        lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
        (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
         (if cap = 0#64 then emp
          else lkEnvSlots es slots ⋆
               region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc - cap.toNat * 32))) ⋆ F) =
      (MultiHeapInv rt regs0 live0 ⋆ Ptail) := by dsimp only [Ptail]; ac_rfl
    exact e ▸ hmem
  obtain ⟨mR0, hmR0, hP0⟩ := sep_tighten_r h1
  obtain ⟨rfl, rfl, rfl⟩ := multiHeapInv_det_split hmR0 hm
  obtain ⟨mMH', _, hu', hd', hMH', rfl⟩ := sep_iff.mp hm'
  have h2 : (MultiHeapInv rt regs' live0 ⋆ Ptail) m' :=
    sep_iff.mpr ⟨mMH', mR0, hu', hd', hMH', hP0⟩
  have hmem' : ((MultiHeapInv rt regs' live0 ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH) ⋆
      lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
      (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
       (if cap = 0#64 then emp
        else lkEnvSlots es slots ⋆
             region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc - cap.toNat * 32))) ⋆
      F) m' := by
    have e : (MultiHeapInv rt regs' live0 ⋆ Ptail) =
      ((MultiHeapInv rt regs' live0 ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH) ⋆
       lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
         addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
       (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
        (if cap = 0#64 then emp
         else lkEnvSlots es slots ⋆
              region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc - cap.toNat * 32))) ⋆
       F) := by dsimp only [Ptail]; ac_rfl
    exact e ▸ h2
  exact ⟨regs', live0, rm, addrsH, errBuf, pad, es, cap, len, tomb, ver, upGen, qi, tl, slots,
    entAlloc, F, hnd, hdom, hwf, hne, hqi, htl, hsl, hc0, hcne, hcnt, hpwf, hsnd, hcmp, hun0,
    hopsNi, henvNi, hdelL, hentNi, hexQ, hmem'⟩

/-! ## 2. Scoped Temporary-DAG `LkWorklistDrop` / `OomSafe` & Exact-Byte Pinning -/

/-- Incrementing any non-zero `rc` by `1` produces a non-last-ref header (`rc ≠ 1, 0xFFFFFFFF`). -/
theorem lkIncRcN_one_not_lastRef {h : LeanObjHdr} (hne : h.rc ≠ 0#32) :
    lkRcIsLastRef (lkIncRcN h 1).rc = false := by
  have h1 : (1#32 : BitVec 32).toNat = 1 := rfl
  have hlm : lkRcLastMt.toNat = 0xFFFFFFFF := rfl
  have hst : lkRcStuckSt.toNat = 0x80010000 := rfl
  have hsk : lkRcSticky.toNat = 0x90000000 := rfl
  have hpos : 0 < h.rc.toNat := by
    by_cases hz : h.rc.toNat = 0
    · exact absurd (BitVec.eq_of_toNat_eq hz) hne
    · omega
  unfold lkRcIsLastRef lkIncRcN
  rw [ite_eq_right (fun hc => hc.elim Nat.one_ne_zero hne)]
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  by_cases hlt : h.rc.toNat < 2 ^ 31
  · rw [ite_eq_left hlt]
    by_cases hlt2 : h.rc.toNat + 1 < 2 ^ 31
    · rw [ite_eq_left hlt2]; dsimp only
      have htn : (BitVec.ofNat 32 (h.rc.toNat + 1)).toNat = h.rc.toNat + 1 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact ⟨fun he => by have := congrArg BitVec.toNat he; omega,
        fun he => by have := congrArg BitVec.toNat he; omega⟩
    · rw [ite_eq_right hlt2]; dsimp only
      exact ⟨fun he => by have := congrArg BitVec.toNat he; omega,
        fun he => by have := congrArg BitVec.toNat he; omega⟩
  · rw [ite_eq_right hlt]
    by_cases hle : h.rc.toNat ≤ lkRcSticky.toNat
    · rw [ite_eq_left hle]
      exact ⟨fun he => by have := congrArg BitVec.toNat he; omega,
        fun he => by have := congrArg BitVec.toNat he; omega⟩
    · rw [ite_eq_right hle]
      by_cases hsub : 1 < h.rc.toNat - lkRcSticky.toNat
      · rw [ite_eq_left hsub]; dsimp only
        have hlt32 : h.rc.toNat < 2 ^ 32 := h.rc.isLt
        have htn : (BitVec.ofNat 32 (h.rc.toNat - 1)).toNat = h.rc.toNat - 1 := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        exact ⟨fun he => by have := congrArg BitVec.toNat he; omega,
          fun he => by have := congrArg BitVec.toNat he; omega⟩
      · rw [ite_eq_right hsub]; dsimp only
        exact ⟨fun he => by have := congrArg BitVec.toNat he; omega,
          fun he => by have := congrArg BitVec.toNat he; omega⟩

/-- Closed temporary DAG `D` with boundary `B` (disjoint from `D`), where each boundary node `b`
has `lkRcIsLastRef = false` and at most one incoming edge from `D` (at unique `parent b`). -/
structure TempDagWf (H0 : LkHeapMap) (D B : BitVec 64 → Prop)
    (parent : BitVec 64 → BitVec 64) : Prop where
  disj : ∀ x, D x → ¬ B x
  closed : ∀ x o, D x → H0 x = some o → ∀ c ∈ o.pay.children,
    c ≠ 0#64 → isTaggedScalar c = false → D c ∨ B c
  b_not_last : ∀ b, B b → ∃ o, H0 b = some o ∧ lkRcIsLastRef o.hdr.rc = false
  b_unique_parent : ∀ b x o, B b → D x → H0 x = some o → b ∈ o.pay.children → x = parent b
  b_count_le_one : ∀ b o, B b → H0 (parent b) = some o → o.pay.children.count b ≤ 1

/-- Read-only witness that the current `LkEnv` slots at `envPtr` are realized in `H_ref`. -/
@[expose] def EnvSlotsIn (H_ref : LkHeapMap) (envPtr : BitVec 64) (lkenv : LkEnv)
    (m : Mem 64) : Prop :=
  ∃ (es cap len tomb ver upGen : BitVec 64) (qi tl : BitVec 32)
    (slots : List LkEnvSlot) (R : Mem 64 → Prop),
    slots.length = cap.toNat ∧
    (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
     (if cap = 0#64 then emp else lkEnvSlots es slots) ⋆ R) m ∧
    (∀ ent ∈ slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H_ref ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H_ref ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci) ∧
    (∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H_ref ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H_ref ent.cinfo ci)

theorem univEnvAt_to_envSlotsIn {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr : BitVec 64} {lkenv : LkEnv} {eqQ : Bool} {H : LkHeapMap} {m : Mem 64}
    (h : UnivEnvAt rt addrs opsPtr envPtr lkenv eqQ H m) :
    EnvSlotsIn H envPtr lkenv m := by
  rcases h with ⟨regs, live, rm, addrsH, errBuf, pad, es, cap, len, tomb, ver, upGen, qi, tl,
    slots, entAlloc, F, _, _, _, _, _, _, hsl, _, _, _, _, hsnd, hcmp, _, _, _, _, _, _, hmem⟩
  refine ⟨es, cap, len, tomb, ver, upGen, qi, tl, slots,
    (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH) ⋆
    lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
      addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
    (if cap = 0#64 then emp
     else region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc - cap.toNat * 32)) ⋆ F,
    hsl, ?_, hsnd, hcmp⟩
  by_cases hc : cap = 0#64
  · subst hc; simp only [↓reduceIte, sep_emp] at hmem ⊢
    have e : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH) ⋆
        lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
        lkEnvFullMem envPtr es 0#64 len tomb qi tl ver 0#64 upGen ⋆ F) =
      (lkEnvFullMem envPtr es 0#64 len tomb qi tl ver 0#64 upGen ⋆
        ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH) ⋆
         lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
           addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ F)) := by ac_rfl
    exact e ▸ hmem
  · simp only [hc, ↓reduceIte] at hmem ⊢
    have e : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH) ⋆
        lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
        (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
         (lkEnvSlots es slots ⋆
          region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc - cap.toNat * 32))) ⋆ F) =
      (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆ lkEnvSlots es slots ⋆
        ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH) ⋆
         lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
           addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
         region (es + BitVec.ofNat 64 (cap.toNat * 32)) (entAlloc - cap.toNat * 32) ⋆ F)) := by
      ac_rfl
    exact e ▸ hmem

theorem envSlotsIn_mono {H1 H2 : LkHeapMap} {envPtr : BitVec 64} {lkenv : LkEnv} {m : Mem 64}
    (hle : H1 ⊆_heap H2) (h : EnvSlotsIn H1 envPtr lkenv m) : EnvSlotsIn H2 envPtr lkenv m := by
  rcases h with ⟨es, cap, len, tomb, ver, upGen, qi, tl, slots, R, hsl, hm, hsnd, hcmp⟩
  refine ⟨es, cap, len, tomb, ver, upGen, qi, tl, slots, R, hsl, hm, ?_, ?_⟩
  · intro ent hent hst
    obtain ⟨nm, ci, hnm, hh, hci, hcnm, hf⟩ := hsnd ent hent hst
    exact ⟨nm, ci, liveNameIn_mono hle hnm, hh, liveCInfoIn_mono hle hci, hcnm, hf⟩
  · intro nm ci hf
    obtain ⟨ent, hent, hst, hnm, hh, hci⟩ := hcmp nm ci hf
    exact ⟨ent, hent, hst, liveNameIn_mono hle hnm, hh, liveCInfoIn_mono hle hci⟩

theorem envSlotsIn_of_eq_frame {H_ref : LkHeapMap} {envPtr : BitVec 64} {lkenv : LkEnv}
    {P1 P2 : Mem 64 → Prop} {m m' mR : Mem 64}
    (h1 : (P1 ⋆ Eq mR) m) (h2 : (P2 ⋆ Eq mR) m')
    (hSub : ∃ (es cap len tomb ver upGen : BitVec 64) (qi tl : BitVec 32)
      (slots : List LkEnvSlot) (R0 : Mem 64 → Prop),
      slots.length = cap.toNat ∧
      (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
       (if cap = 0#64 then emp else lkEnvSlots es slots) ⋆ R0) mR ∧
      (∀ ent ∈ slots, (ent.state &&& 3#64) = 1#64 →
        ∃ (nm : LkName) (ci : LkConstInfo),
          LiveNameIn H_ref ent.name nm ∧ ent.hash = nm.hash ∧
          LiveCInfoIn H_ref ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci) ∧
      (∀ nm ci, lkenv.find? nm = some ci →
        ∃ ent ∈ slots, (ent.state &&& 3#64) = 1#64 ∧
          LiveNameIn H_ref ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H_ref ent.cinfo ci)) :
    EnvSlotsIn H_ref envPtr lkenv m' := by
  have _ := h1
  rcases hSub with ⟨es, cap, len, tomb, ver, upGen, qi, tl, slots, R0, hsl, hmR, hsnd, hcmp⟩
  obtain ⟨m2, _, hu, hd, hP2, rfl⟩ := sep_iff.mp h2
  refine ⟨es, cap, len, tomb, ver, upGen, qi, tl, slots, R0 ⋆ P2, hsl, ?_, hsnd, hcmp⟩
  have t : (P2 ⋆ ((lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
      (if cap = 0#64 then emp else lkEnvSlots es slots)) ⋆ R0)) m' :=
    sep_iff.mpr ⟨m2, mR, hu, hd, hP2, by simpa only [sep_assoc] using hmR⟩
  have e : (P2 ⋆ ((lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
      (if cap = 0#64 then emp else lkEnvSlots es slots)) ⋆ R0)) =
    (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
      (if cap = 0#64 then emp else lkEnvSlots es slots) ⋆ (R0 ⋆ P2)) := by ac_rfl
  exact e ▸ t

private theorem lkEnvFullMem_det_q {env e1 c1 l1 t1 v1 u1 g1 e2 c2 l2 t2 v2 u2 g2 : BitVec 64}
    {q1 tl1 q2 tl2 : BitVec 32} {F1 F2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (lkEnvFullMem env e1 c1 l1 t1 q1 tl1 v1 u1 g1 ⋆ F1) m)
    (h2 : (lkEnvFullMem env e2 c2 l2 t2 q2 tl2 v2 u2 g2 ⋆ F2) m) :
    e1 = e2 ∧ c1 = c2 ∧ l1 = l2 ∧ t1 = t2 ∧ q1 = q2 ∧ tl1 = tl2 ∧ v1 = v2 ∧ u1 = u2 ∧ g1 = g2 := by
  dsimp only [lkEnvFullMem, lkEnvStructMem] at h1 h2
  have p : ∀ {A B C D E G H I J F : Mem 64 → Prop},
      (((((A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ G) ⋆ H ⋆ I ⋆ J) ⋆ F))) m →
      (∃ R, (A ⋆ R) m) ∧ (∃ R, (B ⋆ R) m) ∧ (∃ R, (C ⋆ R) m) ∧ (∃ R, (D ⋆ R) m) ∧
      (∃ R, (E ⋆ R) m) ∧ (∃ R, (G ⋆ R) m) ∧ (∃ R, (H ⋆ R) m) ∧ (∃ R, (I ⋆ R) m) ∧
      (∃ R, (J ⋆ R) m) := by
    intro A B C D E G H I J F h
    exact ⟨⟨_, (by ac_rfl : (((((A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ G) ⋆ H ⋆ I ⋆ J) ⋆ F))) =
        (A ⋆ (B ⋆ C ⋆ D ⋆ E ⋆ G ⋆ H ⋆ I ⋆ J ⋆ F))) ▸ h⟩,
      ⟨_, (by ac_rfl : (((((A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ G) ⋆ H ⋆ I ⋆ J) ⋆ F))) =
        (B ⋆ (A ⋆ C ⋆ D ⋆ E ⋆ G ⋆ H ⋆ I ⋆ J ⋆ F))) ▸ h⟩,
      ⟨_, (by ac_rfl : (((((A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ G) ⋆ H ⋆ I ⋆ J) ⋆ F))) =
        (C ⋆ (A ⋆ B ⋆ D ⋆ E ⋆ G ⋆ H ⋆ I ⋆ J ⋆ F))) ▸ h⟩,
      ⟨_, (by ac_rfl : (((((A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ G) ⋆ H ⋆ I ⋆ J) ⋆ F))) =
        (D ⋆ (A ⋆ B ⋆ C ⋆ E ⋆ G ⋆ H ⋆ I ⋆ J ⋆ F))) ▸ h⟩,
      ⟨_, (by ac_rfl : (((((A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ G) ⋆ H ⋆ I ⋆ J) ⋆ F))) =
        (E ⋆ (A ⋆ B ⋆ C ⋆ D ⋆ G ⋆ H ⋆ I ⋆ J ⋆ F))) ▸ h⟩,
      ⟨_, (by ac_rfl : (((((A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ G) ⋆ H ⋆ I ⋆ J) ⋆ F))) =
        (G ⋆ (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ H ⋆ I ⋆ J ⋆ F))) ▸ h⟩,
      ⟨_, (by ac_rfl : (((((A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ G) ⋆ H ⋆ I ⋆ J) ⋆ F))) =
        (H ⋆ (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ G ⋆ I ⋆ J ⋆ F))) ▸ h⟩,
      ⟨_, (by ac_rfl : (((((A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ G) ⋆ H ⋆ I ⋆ J) ⋆ F))) =
        (I ⋆ (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ G ⋆ H ⋆ J ⋆ F))) ▸ h⟩,
      ⟨_, (by ac_rfl : (((((A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ G) ⋆ H ⋆ I ⋆ J) ⋆ F))) =
        (J ⋆ (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ G ⋆ H ⋆ I ⋆ F))) ▸ h⟩⟩
  obtain ⟨a1, b1, c1', d1, e1', g1', h1', i1, j1⟩ := p (by simpa only [sep_assoc] using h1)
  obtain ⟨a2, b2, c2', d2, e2', g2', h2', i2, j2⟩ := p (by simpa only [sep_assoc] using h2)
  have eq32 : ∀ {addr : BitVec 64} {x y : BitVec 32},
      (∃ R, (cell (t := i32) addr x ⋆ R) m) → (∃ R, (cell (t := i32) addr y ⋆ R) m) → x = y := by
    intro addr x y ⟨R1, hx⟩ ⟨R2, hy⟩
    exact Option.some.inj ((loadVal_cell (by decide) hx).symm.trans (loadVal_cell (by decide) hy))
  exact ⟨upCell64_det a1 a2, upCell64_det b1 b2, upCell64_det c1' c2', upCell64_det d1 d2,
    eq32 e1' e2', eq32 g1' g2', upCell64_det h1' h2', upCell64_det i1 i2, upCell64_det j1 j2⟩

private theorem lkEnvSlots_det_q :
    ∀ {base : BitVec 64} {s1 s2 : List LkEnvSlot} {F1 F2 : Mem 64 → Prop} {m : Mem 64},
      s1.length = s2.length → (lkEnvSlots base s1 ⋆ F1) m → (lkEnvSlots base s2 ⋆ F2) m → s1 = s2
  | _, [], [], _, _, _, _, _, _ => rfl
  | _, _ :: _, [], _, _, _, hlen, _, _ => by cases hlen
  | _, [], _ :: _, _, _, _, hlen, _, _ => by cases hlen
  | base, a :: as, b :: bs, F1, F2, m, hlen, h1, h2 => by
    dsimp only [lkEnvSlots, LkEnvSlot.atPtr] at h1 h2
    have p4 : ∀ {A B C D E F : Mem 64 → Prop},
        ((((A ⋆ B ⋆ C ⋆ D) ⋆ E) ⋆ F)) m →
        (∃ R, (A ⋆ R) m) ∧ (∃ R, (B ⋆ R) m) ∧ (∃ R, (C ⋆ R) m) ∧ (∃ R, (D ⋆ R) m) ∧
        (E ⋆ (A ⋆ B ⋆ C ⋆ D ⋆ F)) m := by
      intro A B C D E F h
      exact ⟨⟨_, (by ac_rfl : (((A ⋆ B ⋆ C ⋆ D) ⋆ E) ⋆ F) = (A ⋆ (B ⋆ C ⋆ D ⋆ E ⋆ F))) ▸ h⟩,
        ⟨_, (by ac_rfl : (((A ⋆ B ⋆ C ⋆ D) ⋆ E) ⋆ F) = (B ⋆ (A ⋆ C ⋆ D ⋆ E ⋆ F))) ▸ h⟩,
        ⟨_, (by ac_rfl : (((A ⋆ B ⋆ C ⋆ D) ⋆ E) ⋆ F) = (C ⋆ (A ⋆ B ⋆ D ⋆ E ⋆ F))) ▸ h⟩,
        ⟨_, (by ac_rfl : (((A ⋆ B ⋆ C ⋆ D) ⋆ E) ⋆ F) = (D ⋆ (A ⋆ B ⋆ C ⋆ E ⋆ F))) ▸ h⟩,
        (by ac_rfl : (((A ⋆ B ⋆ C ⋆ D) ⋆ E) ⋆ F) = (E ⋆ (A ⋆ B ⋆ C ⋆ D ⋆ F))) ▸ h⟩
    obtain ⟨n1, ha1, c1, s1', hr1⟩ := p4 h1
    obtain ⟨n2, ha2, c2, s2', hr2⟩ := p4 h2
    have hab : a = b := by
      cases a; cases b; dsimp only at n1 ha1 c1 s1' n2 ha2 c2 s2'
      rw [upCell64_det n1 n2, upCell64_det ha1 ha2, upCell64_det c1 c2, upCell64_det s1' s2']
    rw [hab, lkEnvSlots_det_q (by simpa using hlen) hr1 hr2]

/-- Extracting `EnvSlotsIn H_ref` inside `mR` whenever `P1` is `MultiHeapInv ⋆ lkRtMetaMem` (or
`MultiHeapInv`, or an object header `o`) separated from `envPtr`/`entries` inside `UnivEnvAt`. -/
theorem envSlotsIn_preserve_alloc {rt p : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr : BitVec 64} {lkenv : LkEnv} {eqQ : Bool} {H H_ref : LkHeapMap}
    {regs regs' : List RegionEntry} {live : AllocMap} {rm : LkRtMeta} {k : Nat}
    {o : LkHeapObj} {m m' mR : Mem 64}
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr lkenv eqQ H m)
    (hRef : EnvSlotsIn H_ref envPtr lkenv m)
    (hm : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ Eq mR) m)
    (hm' : (MultiHeapInv rt regs' (live.insert p o.cap) ⋆
      lkRtMetaMem rt { rm with liveObjs := k } ⋆ o.atPtr p ⋆ Eq mR) m') :
    EnvSlotsIn H_ref envPtr lkenv m' := by
  rcases hEnv with ⟨regs0, live0, rm0, addrsH, errBuf, pad, es0, cap0, len0, tomb0, ver0, upGen0,
    qi0, tl0, slots0, entAlloc0, F, _, _, _, _, _, _, hsl0, hc0, hcne, _, _, _, _, _, _, _, _, _,
    _, hmem0⟩
  rcases hRef with ⟨es1, cap1, len1, tomb1, ver1, upGen1, qi1, tl1, slots1, R1, hsl1, hm1, hsnd1,
    hcmp1⟩
  have hDet : es1 = es0 ∧ cap1 = cap0 ∧ len1 = len0 ∧ tomb1 = tomb0 ∧ qi1 = qi0 ∧ tl1 = tl0 ∧
      ver1 = ver0 ∧ (0#64 : BitVec 64) = 0#64 ∧ upGen1 = upGen0 := by
    have h2 : ∃ F2,
        (lkEnvFullMem envPtr es0 cap0 len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆ F2) m := by
      sep_pick hmem0
    obtain ⟨F2, hf2⟩ := h2
    exact lkEnvFullMem_det_q (by rwa [sep_assoc] at hm1) hf2
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, _, rfl⟩ := hDet
  have hSlEq : slots1 = slots0 := by
    by_cases hc : cap1 = 0#64
    · have h1 : slots1.length = 0 := by rw [hsl1, hc]; rfl
      have h2 : slots0.length = 0 := by rw [hsl0, hc]; rfl
      rw [List.eq_nil_of_length_eq_zero h1, List.eq_nil_of_length_eq_zero h2]
    · rw [ite_eq_right hc] at hm1 hmem0
      have hA : (lkEnvSlots es1 slots1 ⋆
          (lkEnvFullMem envPtr es1 cap1 len1 tomb1 qi1 tl1 ver1 0#64 upGen1 ⋆ R1)) m := by
        have e : ((lkEnvFullMem envPtr es1 cap1 len1 tomb1 qi1 tl1 ver1 0#64 upGen1 ⋆
            lkEnvSlots es1 slots1) ⋆ R1) =
          (lkEnvSlots es1 slots1 ⋆
            (lkEnvFullMem envPtr es1 cap1 len1 tomb1 qi1 tl1 ver1 0#64 upGen1 ⋆ R1)) := by ac_rfl
        exact e ▸ hm1
      have hB : ∃ F0, (lkEnvSlots es1 slots0 ⋆ F0) m := by sep_pick hmem0
      obtain ⟨F0, hf0⟩ := hB
      exact lkEnvSlots_det_q (hsl1.trans hsl0.symm) hA hf0
  subst hSlEq
  let Ptail := lkHeapObjsMem H addrsH ⋆
    lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
      addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
    (lkEnvFullMem envPtr es1 cap1 len1 tomb1 qi1 tl1 ver1 0#64 upGen1 ⋆
     (if cap1 = 0#64 then emp
      else lkEnvSlots es1 slots1 ⋆
           region (es1 + BitVec.ofNat 64 (cap1.toNat * 32)) (entAlloc0 - cap1.toNat * 32))) ⋆ F
  have hA0 : (MultiHeapInv rt regs0 live0 ⋆ (lkRtMetaMem rt rm0 ⋆ Ptail)) m := by
    have e : ((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrsH) ⋆
        lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
        (lkEnvFullMem envPtr es1 cap1 len1 tomb1 qi1 tl1 ver1 0#64 upGen1 ⋆
         (if cap1 = 0#64 then emp
          else lkEnvSlots es1 slots1 ⋆
               region (es1 + BitVec.ofNat 64 (cap1.toNat * 32)) (entAlloc0 - cap1.toNat * 32))) ⋆
        F) = (MultiHeapInv rt regs0 live0 ⋆ (lkRtMetaMem rt rm0 ⋆ Ptail)) := by
      dsimp only [Ptail]; ac_rfl
    exact e ▸ hmem0
  obtain ⟨mA0, hmA0, hPA0⟩ := sep_tighten_r hA0
  obtain ⟨mA1, hmA1, hPA1⟩ := sep_tighten_r (by simpa only [sep_assoc] using hm)
  obtain ⟨rfl, rfl, rfl⟩ := multiHeapInv_det_split hmA1 hmA0
  obtain ⟨mR0, hmR0, hPR0⟩ := sep_tighten_r hPA0
  have rflR : mR0 = mR := lkRtMetaMem_det_split hmR0 hPA1
  subst rflR
  refine envSlotsIn_of_eq_frame hm hm' ⟨es1, cap1, len1, tomb1, ver1, upGen1, qi1, tl1, slots1,
    lkHeapObjsMem H addrsH ⋆
    lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
      addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
    (if cap1 = 0#64 then emp
     else region (es1 + BitVec.ofNat 64 (cap1.toNat * 32)) (entAlloc0 - cap1.toNat * 32)) ⋆ F,
    hsl1, ?_, hsnd1, hcmp1⟩
  dsimp only [Ptail] at hPR0
  by_cases hc : cap1 = 0#64
  · subst hc; simp only [↓reduceIte, sep_emp] at hPR0 ⊢
    have e : (lkHeapObjsMem H addrsH ⋆
        lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
        lkEnvFullMem envPtr es1 0#64 len1 tomb1 qi1 tl1 ver1 0#64 upGen1 ⋆ F) =
      (lkEnvFullMem envPtr es1 0#64 len1 tomb1 qi1 tl1 ver1 0#64 upGen1 ⋆
        (lkHeapObjsMem H addrsH ⋆
         lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
           addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ F)) := by ac_rfl
    exact e ▸ hPR0
  · simp only [hc, ↓reduceIte] at hPR0 ⊢
    have e : (lkHeapObjsMem H addrsH ⋆
        lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
        (lkEnvFullMem envPtr es1 cap1 len1 tomb1 qi1 tl1 ver1 0#64 upGen1 ⋆
         (lkEnvSlots es1 slots1 ⋆
          region (es1 + BitVec.ofNat 64 (cap1.toNat * 32)) (entAlloc0 - cap1.toNat * 32))) ⋆ F) =
      (lkEnvFullMem envPtr es1 cap1 len1 tomb1 qi1 tl1 ver1 0#64 upGen1 ⋆ lkEnvSlots es1 slots1 ⋆
        (lkHeapObjsMem H addrsH ⋆
         lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
           addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
         region (es1 + BitVec.ofNat 64 (cap1.toNat * 32)) (entAlloc0 - cap1.toNat * 32) ⋆ F)) := by
      ac_rfl
    exact e ▸ hPR0

theorem envSlotsIn_preserve_hdr {rt p : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr : BitVec 64} {lkenv : LkEnv} {eqQ : Bool} {H H_ref : LkHeapMap}
    {o : LkHeapObj} {hdr' : LeanObjHdr} {m mw mR : Mem 64}
    (ho : H p = some o)
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr lkenv eqQ H m)
    (hRef : EnvSlotsIn H_ref envPtr lkenv m)
    (hm : (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ Eq mR) m)
    (hmw : (LeanObjHdr.bytesRep.atPtr p hdr' ⋆ Eq mR) mw) :
    EnvSlotsIn H_ref envPtr lkenv mw := by
  rcases hEnv with ⟨regs0, live0, rm0, addrsH, errBuf, pad, es0, cap0, len0, tomb0, ver0, upGen0,
    qi0, tl0, slots0, entAlloc0, F, hnd, hdom, _, _, _, _, hsl0, _, _, _, _, _, _, _, _, _, _, _,
    _, hmem0⟩
  rcases hRef with ⟨es1, cap1, len1, tomb1, ver1, upGen1, qi1, tl1, slots1, R1, hsl1, hm1, hsnd1,
    hcmp1⟩
  have hDet : es1 = es0 ∧ cap1 = cap0 ∧ len1 = len0 ∧ tomb1 = tomb0 ∧ qi1 = qi0 ∧ tl1 = tl0 ∧
      ver1 = ver0 ∧ (0#64 : BitVec 64) = 0#64 ∧ upGen1 = upGen0 := by
    have h2 : ∃ F2,
        (lkEnvFullMem envPtr es0 cap0 len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆ F2) m := by
      sep_pick hmem0
    obtain ⟨F2, hf2⟩ := h2
    exact lkEnvFullMem_det_q (by rwa [sep_assoc] at hm1) hf2
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, _, rfl⟩ := hDet
  have hSlEq : slots1 = slots0 := by
    by_cases hc : cap1 = 0#64
    · have h1 : slots1.length = 0 := by rw [hsl1, hc]; rfl
      have h2 : slots0.length = 0 := by rw [hsl0, hc]; rfl
      rw [List.eq_nil_of_length_eq_zero h1, List.eq_nil_of_length_eq_zero h2]
    · rw [ite_eq_right hc] at hm1 hmem0
      have hA : (lkEnvSlots es1 slots1 ⋆
          (lkEnvFullMem envPtr es1 cap1 len1 tomb1 qi1 tl1 ver1 0#64 upGen1 ⋆ R1)) m := by
        have e : ((lkEnvFullMem envPtr es1 cap1 len1 tomb1 qi1 tl1 ver1 0#64 upGen1 ⋆
            lkEnvSlots es1 slots1) ⋆ R1) =
          (lkEnvSlots es1 slots1 ⋆
            (lkEnvFullMem envPtr es1 cap1 len1 tomb1 qi1 tl1 ver1 0#64 upGen1 ⋆ R1)) := by ac_rfl
        exact e ▸ hm1
      have hB : ∃ F0, (lkEnvSlots es1 slots0 ⋆ F0) m := by sep_pick hmem0
      obtain ⟨F0, hf0⟩ := hB
      exact lkEnvSlots_det_q (hsl1.trans hsl0.symm) hA hf0
  subst hSlEq
  have hmemP : p ∈ addrsH := (hdom p).mp ⟨o, ho⟩
  have hExtractObj : ∀ (as : List (BitVec 64)), p ∈ as →
      ∃ Frest : Mem 64 → Prop, ∀ mx, lkHeapObjsMem H as mx → (o.atPtr p ⋆ Frest) mx := by
    intro as hpa
    induction as with
    | nil => cases hpa
    | cons a bs ih =>
      rcases List.mem_cons.mp hpa with rfl | hb
      · refine ⟨lkHeapObjsMem H bs, fun mx hmx => ?_⟩
        dsimp only [lkHeapObjsMem] at hmx; rwa [ho] at hmx
      · obtain ⟨Fr, hFr⟩ := ih hb
        refine ⟨(match H a with | some oa => oa.atPtr a | none => fun _ => False) ⋆ Fr,
          fun mx hmx => ?_⟩
        dsimp only [lkHeapObjsMem] at hmx
        obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hmx
        have t : ((match H a with | some oa => oa.atPtr a | none => fun _ => False) ⋆
            (o.atPtr p ⋆ Fr)) mx := sep_iff.mpr ⟨m1, m2, hu, hd, h1, hFr m2 h2⟩
        have e : ((match H a with | some oa => oa.atPtr a | none => fun _ => False) ⋆
            (o.atPtr p ⋆ Fr)) =
          (o.atPtr p ⋆
            ((match H a with | some oa => oa.atPtr a | none => fun _ => False) ⋆ Fr)) := by ac_rfl
        exact e ▸ t
  obtain ⟨Fobj, hFobj⟩ := hExtractObj addrsH hmemP
  let PEnv := lkEnvFullMem envPtr es1 cap1 len1 tomb1 qi1 tl1 ver1 0#64 upGen1 ⋆
    (if cap1 = 0#64 then emp
     else lkEnvSlots es1 slots1 ⋆
          region (es1 + BitVec.ofNat 64 (cap1.toNat * 32)) (entAlloc0 - cap1.toNat * 32))
  let Prest := o.pay.atPtr p o.cap ⋆ Fobj ⋆ (MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0) ⋆
    lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
      addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ PEnv ⋆ F
  have hH0 : (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ Prest) m := by
    have t0 : (lkHeapObjsMem H addrsH ⋆
        ((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0) ⋆
         lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
           addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ PEnv ⋆ F)) m := by
      have e : ((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrsH) ⋆
          lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
            addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ PEnv ⋆ F) =
        (lkHeapObjsMem H addrsH ⋆
          ((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0) ⋆
           lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
             addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ PEnv ⋆ F)) := by ac_rfl
      exact e ▸ hmem0
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp t0
    have t1 : ((LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ o.pay.atPtr p o.cap) ⋆ Fobj) m1 := hFobj m1 h1
    have t2 : (((LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ o.pay.atPtr p o.cap) ⋆ Fobj) ⋆
        ((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0) ⋆
         lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
           addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ PEnv ⋆ F)) m :=
      sep_iff.mpr ⟨m1, m2, hu, hd, t1, h2⟩
    have e : (((LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ o.pay.atPtr p o.cap) ⋆ Fobj) ⋆
        ((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0) ⋆
         lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
           addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ PEnv ⋆ F)) =
      (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ Prest) := by dsimp only [Prest]; ac_rfl
    exact e ▸ t2
  have h1' : (Prest ⋆ LeanObjHdr.bytesRep.atPtr p o.hdr) m := by rwa [sep_comm] at hH0
  have h2' := sep_hdr_replace h1' hm hmw
  refine ⟨es1, cap1, len1, tomb1, ver1, upGen1, qi1, tl1, slots1,
    LeanObjHdr.bytesRep.atPtr p hdr' ⋆ o.pay.atPtr p o.cap ⋆ Fobj ⋆
    (MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0) ⋆
    lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
      addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
    (if cap1 = 0#64 then emp
     else region (es1 + BitVec.ofNat 64 (cap1.toNat * 32)) (entAlloc0 - cap1.toNat * 32)) ⋆ F,
    hsl1, ?_, hsnd1, hcmp1⟩
  dsimp only [Prest, PEnv] at h2'
  by_cases hc : cap1 = 0#64
  · subst hc; simp only [↓reduceIte, sep_emp] at h2' ⊢
    have e : ((o.pay.atPtr p o.cap ⋆ Fobj ⋆ (MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0) ⋆
        lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
        lkEnvFullMem envPtr es1 0#64 len1 tomb1 qi1 tl1 ver1 0#64 upGen1 ⋆ F) ⋆
        LeanObjHdr.bytesRep.atPtr p hdr') =
      (lkEnvFullMem envPtr es1 0#64 len1 tomb1 qi1 tl1 ver1 0#64 upGen1 ⋆
        (LeanObjHdr.bytesRep.atPtr p hdr' ⋆ o.pay.atPtr p o.cap ⋆ Fobj ⋆
         (MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0) ⋆
         lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
           addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ F)) := by ac_rfl
    exact e ▸ h2'
  · simp only [hc, ↓reduceIte] at h2' ⊢
    have e : ((o.pay.atPtr p o.cap ⋆ Fobj ⋆ (MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0) ⋆
        lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
        (lkEnvFullMem envPtr es1 cap1 len1 tomb1 qi1 tl1 ver1 0#64 upGen1 ⋆
         (lkEnvSlots es1 slots1 ⋆
          region (es1 + BitVec.ofNat 64 (cap1.toNat * 32)) (entAlloc0 - cap1.toNat * 32))) ⋆ F) ⋆
        LeanObjHdr.bytesRep.atPtr p hdr') =
      (lkEnvFullMem envPtr es1 cap1 len1 tomb1 qi1 tl1 ver1 0#64 upGen1 ⋆ lkEnvSlots es1 slots1 ⋆
        (LeanObjHdr.bytesRep.atPtr p hdr' ⋆ o.pay.atPtr p o.cap ⋆ Fobj ⋆
         (MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0) ⋆
         lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
           addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
         region (es1 + BitVec.ofNat 64 (cap1.toNat * 32)) (entAlloc0 - cap1.toNat * 32) ⋆ F)) := by
      ac_rfl
    exact e ▸ h2'

/-! ### 2a. Scoped `LkWorklistDrop` & `LkWorklistDropOomSafe` Preservation Outside `D ∪ B` -/

private structure WlInv (H0 : LkHeapMap) (D B : BitVec 64 → Prop)
    (parent : BitVec 64 → BitVec 64) (H_cur : LkHeapMap) (Q : List (BitVec 64))
    (Hq : LkHeapMap) : Prop where
  qNd : Q.Nodup
  disjHq : ∀ p, H_cur p = none ∨ Hq p = none
  qDom : ∀ q, q ∈ Q ↔ ∃ o, Hq q = some o
  outside : ∀ x, ¬ D x → ¬ B x → H_cur x = H0 x
  hSubD : ∀ x o, D x → H_cur x = some o → ∃ o0, H0 x = some o0 ∧ o.pay = o0.pay
  hqSubD : ∀ q o, Hq q = some o → D q ∧ ∃ o0, H0 q = some o0 ∧ o.pay = o0.pay
  bState : ∀ b, B b →
    if H_cur (parent b) ≠ none ∨ Hq (parent b) ≠ none then H_cur b = H0 b
    else H_cur b = H0 b ∨ H_cur b = (H0.decSharedAt b) b

private theorem lkDecChildStep_wlInv {H0 : LkHeapMap} {D B : BitVec 64 → Prop}
    {parent : BitVec 64 → BitVec 64} {Hp : LkPersistMap} {cur c : BitVec 64}
    {H_cur Hq H' Hq' : LkHeapMap} {Q Q' : List (BitVec 64)}
    (hdag : TempDagWf H0 D B parent) (hInv : WlInv H0 D B parent H_cur Q Hq)
    (_hCurD : D cur) (hCurH : H_cur cur = none) (hCurHq : Hq cur = none)
    (hCmem : c ≠ 0#64 → isTaggedScalar c = false → D c ∨ B c)
    (hCB : B c → cur = parent c ∧ H_cur c = H0 c)
    (hstep : lkDecChildStep H_cur Hq Hp Q c = some (H', Q', Hq')) :
    WlInv H0 D B parent H' Q' Hq' ∧ H' cur = none ∧ Hq' cur = none ∧
    (∀ b, B b → b ≠ c → H' b = H_cur b) := by
  unfold lkDecChildStep at hstep
  by_cases h0 : c = 0#64 ∨ isTaggedScalar c = true
  · rw [ite_eq_left h0] at hstep; injection hstep with hp; cases hp
    exact ⟨hInv, hCurH, hCurHq, fun _ _ _ => rfl⟩
  rw [ite_eq_right h0] at hstep
  have ⟨hc0, hcns⟩ := not_or.mp h0
  have hcnsF : isTaggedScalar c = false := Bool.eq_false_iff.mpr hcns
  cases hpc : Hp c with
  | some _ =>
    rw [hpc] at hstep; injection hstep with hp; cases hp
    exact ⟨hInv, hCurH, hCurHq, fun _ _ _ => rfl⟩
  | none =>
    rw [hpc] at hstep
    cases hhc : H_cur c with
    | none => rw [hhc] at hstep; cases hstep
    | some eo =>
      rw [hhc] at hstep; dsimp only at hstep
      have hcNeCur : c ≠ cur := fun he => by rw [he, hCurH] at hhc; cases hhc
      rcases hCmem hc0 hcnsF with hDc | hBc
      · have hNotBc : ¬ B c := hdag.disj c hDc
        by_cases hlr : lkRcIsLastRef eo.hdr.rc = true
        · rw [ite_eq_left hlr] at hstep; injection hstep with hp; cases hp
          have hHqNone : Hq c = none := (hInv.disjHq c).resolve_left (by simp [hhc])
          have hCnotQ : c ∉ Q := fun hm => by
            obtain ⟨o', ho'⟩ := (hInv.qDom c).mp hm; rw [hHqNone] at ho'; cases ho'
          refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
          · exact List.nodup_append.mpr ⟨hInv.qNd, by simp,
              fun x hx y hy he => by
                simp only [List.mem_singleton] at hy; subst hy; subst he; exact hCnotQ hx⟩
          · intro p; by_cases hpc' : p = c
            · subst hpc'; left; simp [LkHeapMap.erase]
            · simp only [LkHeapMap.erase, LkHeapMap.insert, hpc', ↓reduceIte]; exact hInv.disjHq p
          · intro q; simp only [List.mem_append, List.mem_singleton]
            by_cases hqc : q = c
            · subst hqc; simp [LkHeapMap.insert]
            · simp [LkHeapMap.insert, hqc, hInv.qDom q]
          · intro x hnd hnb
            have hne : x ≠ c := fun he => hnd (he ▸ hDc)
            simp only [LkHeapMap.erase, hne, ↓reduceIte]; exact hInv.outside x hnd hnb
          · intro x ox hDx hx; by_cases hxc : x = c
            · subst hxc; simp [LkHeapMap.erase] at hx
            · simp only [LkHeapMap.erase, hxc, ↓reduceIte] at hx; exact hInv.hSubD x ox hDx hx
          · intro q oq hq; by_cases hqc : q = c
            · subst hqc; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
              subst hq; exact ⟨hDc, hInv.hSubD q eo hDc hhc⟩
            · simp only [LkHeapMap.insert, hqc, ↓reduceIte] at hq; exact hInv.hqSubD q oq hq
          · intro b hBb
            have hbc : b ≠ c := fun he => hNotBc (he ▸ hBb)
            have hHb : (H_cur.erase c) b = H_cur b := by simp [LkHeapMap.erase, hbc]
            rw [hHb]
            have hParEq : ((H_cur.erase c) (parent b) ≠ none ∨ (Hq.insert c eo) (parent b) ≠ none) ↔
                (H_cur (parent b) ≠ none ∨ Hq (parent b) ≠ none) := by
              by_cases hpbc : parent b = c
              · rw [hpbc]; simp [LkHeapMap.insert, hhc]
              · simp [LkHeapMap.erase, LkHeapMap.insert, hpbc]
            have hbS := hInv.bState b hBb
            by_cases hpre : H_cur (parent b) ≠ none ∨ Hq (parent b) ≠ none
            · rw [ite_eq_left (hParEq.mpr hpre)]; rwa [ite_eq_left hpre] at hbS
            · rw [ite_eq_right (fun h => hpre (hParEq.mp h))]; rwa [ite_eq_right hpre] at hbS
          · simp [LkHeapMap.erase, hcNeCur.symm, hCurH]
          · simp [LkHeapMap.insert, hcNeCur.symm, hCurHq]
          · intro b _ hbc; simp [LkHeapMap.erase, hbc]
        · rw [ite_eq_right hlr] at hstep; injection hstep with hp; cases hp
          have hDecDef : H_cur.decSharedAt c =
              H_cur.insert c { eo with hdr := lkDecRc1 eo.hdr } := by
            unfold LkHeapMap.decSharedAt; rw [hhc]
          rw [hDecDef]
          refine ⟨⟨hInv.qNd, ?_, hInv.qDom, ?_, ?_, hInv.hqSubD, ?_⟩, ?_, hCurHq, ?_⟩
          · intro p; by_cases hpc' : p = c
            · subst hpc'; right; exact (hInv.disjHq p).resolve_left (by simp [hhc])
            · simp only [LkHeapMap.insert, hpc', ↓reduceIte]; exact hInv.disjHq p
          · intro x hnd hnb
            have hne : x ≠ c := fun he => hnd (he ▸ hDc)
            simp only [LkHeapMap.insert, hne, ↓reduceIte]; exact hInv.outside x hnd hnb
          · intro x ox hDx hx; by_cases hxc : x = c
            · subst hxc; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hx
              subst hx; exact hInv.hSubD x eo hDc hhc
            · simp only [LkHeapMap.insert, hxc, ↓reduceIte] at hx; exact hInv.hSubD x ox hDx hx
          · intro b hBb
            have hbc : b ≠ c := fun he => hNotBc (he ▸ hBb)
            have hHb : (H_cur.insert c { eo with hdr := lkDecRc1 eo.hdr }) b = H_cur b := by
              simp [LkHeapMap.insert, hbc]
            rw [hHb]
            have hParEq : ((H_cur.insert c { eo with hdr := lkDecRc1 eo.hdr }) (parent b) ≠ none ∨
                Hq (parent b) ≠ none) ↔ (H_cur (parent b) ≠ none ∨ Hq (parent b) ≠ none) := by
              by_cases hpbc : parent b = c
              · rw [hpbc]; simp [LkHeapMap.insert, hhc]
              · simp [LkHeapMap.insert, hpbc]
            have hbS := hInv.bState b hBb
            by_cases hpre : H_cur (parent b) ≠ none ∨ Hq (parent b) ≠ none
            · rw [ite_eq_left (hParEq.mpr hpre)]; rwa [ite_eq_left hpre] at hbS
            · rw [ite_eq_right (fun h => hpre (hParEq.mp h))]; rwa [ite_eq_right hpre] at hbS
          · simp [LkHeapMap.insert, hcNeCur.symm, hCurH]
          · intro b _ hbc; simp [LkHeapMap.insert, hbc]
      · -- `B c`: `H_cur c = H0 c`, so `lkRcIsLastRef eo.hdr.rc = false`!
        obtain ⟨hParCur, hHcEq⟩ := hCB hBc
        obtain ⟨oB, hoB, hnlB⟩ := hdag.b_not_last c hBc
        have heoEq : eo = oB := Option.some.inj (hhc.symm.trans (hHcEq.trans hoB))
        subst heoEq
        rw [ite_eq_right (by rw [hnlB]; decide)] at hstep; injection hstep with hp; cases hp
        have hDecDef : H_cur.decSharedAt c =
            H_cur.insert c { eo with hdr := lkDecRc1 eo.hdr } := by
          unfold LkHeapMap.decSharedAt; rw [hhc]
        have hNotDc : ¬ D c := fun h => hdag.disj c h hBc
        rw [hDecDef]
        refine ⟨⟨hInv.qNd, ?_, hInv.qDom, ?_, ?_, hInv.hqSubD, ?_⟩, ?_, hCurHq, ?_⟩
        · intro p; by_cases hpc' : p = c
          · subst hpc'; right; exact (hInv.disjHq p).resolve_left (by simp [hhc])
          · simp only [LkHeapMap.insert, hpc', ↓reduceIte]; exact hInv.disjHq p
        · intro x hnd hnb
          have hne : x ≠ c := fun he => hnb (he ▸ hBc)
          simp only [LkHeapMap.insert, hne, ↓reduceIte]; exact hInv.outside x hnd hnb
        · intro x ox hDx hx
          have hxc : x ≠ c := fun he => hNotDc (he ▸ hDx)
          simp only [LkHeapMap.insert, hxc, ↓reduceIte] at hx; exact hInv.hSubD x ox hDx hx
        · intro b hBb
          by_cases hbc : b = c
          · subst hbc
            have hParNone : ¬ ((H_cur.insert b { eo with hdr := lkDecRc1 eo.hdr }) (parent b) ≠ none
                ∨ Hq (parent b) ≠ none) := by
              rw [← hParCur, LkHeapMap.insert, ite_eq_right hcNeCur.symm, hCurH, hCurHq]; simp
            rw [ite_eq_right hParNone]; right
            unfold LkHeapMap.decSharedAt; rw [hoB]; simp [LkHeapMap.insert]
          · have hHb : (H_cur.insert c { eo with hdr := lkDecRc1 eo.hdr }) b = H_cur b := by
              simp [LkHeapMap.insert, hbc]
            rw [hHb]
            have hParEq : ((H_cur.insert c { eo with hdr := lkDecRc1 eo.hdr }) (parent b) ≠ none ∨
                Hq (parent b) ≠ none) ↔ (H_cur (parent b) ≠ none ∨ Hq (parent b) ≠ none) := by
              by_cases hpbc : parent b = c
              · rw [hpbc]; simp [LkHeapMap.insert, hhc]
              · simp [LkHeapMap.insert, hpbc]
            have hbS := hInv.bState b hBb
            by_cases hpre : H_cur (parent b) ≠ none ∨ Hq (parent b) ≠ none
            · rw [ite_eq_left (hParEq.mpr hpre)]; rwa [ite_eq_left hpre] at hbS
            · rw [ite_eq_right (fun h => hpre (hParEq.mp h))]; rwa [ite_eq_right hpre] at hbS
        · simp [LkHeapMap.insert, hcNeCur.symm, hCurH]
        · intro b _ hbc; simp [LkHeapMap.insert, hbc]

private theorem lkDecChildrenSteps_wlInv {H0 : LkHeapMap} {D B : BitVec 64 → Prop}
    {parent : BitVec 64 → BitVec 64} {Hp : LkPersistMap} {cur : BitVec 64}
    (hdag : TempDagWf H0 D B parent) (hCurD : D cur) :
    ∀ {cs : List (BitVec 64)} {H_cur Hq H' Hq' : LkHeapMap} {Q Q' : List (BitVec 64)},
      WlInv H0 D B parent H_cur Q Hq →
      H_cur cur = none → Hq cur = none →
      (∀ c ∈ cs, c ≠ 0#64 → isTaggedScalar c = false → D c ∨ B c) →
      (∀ b, B b → b ∈ cs → cur = parent b ∧ H_cur b = H0 b ∧ cs.count b ≤ 1) →
      lkDecChildrenSteps Hp H_cur Q Hq cs = some (H', Q', Hq') →
      WlInv H0 D B parent H' Q' Hq'
  | [], _, _, _, _, _, _, hInv, _, _, _, _, h => by
    unfold lkDecChildrenSteps at h; injection h with hp; cases hp; exact hInv
  | c :: cs, H_cur, Hq, H', Hq', Q, Q', hInv, hCurH, hCurHq, hMem, hBs, h => by
    unfold lkDecChildrenSteps at h
    cases hs : lkDecChildStep H_cur Hq Hp Q c with
    | none => rw [hs] at h; cases h
    | some st =>
      rcases st with ⟨H1, Q1, Hq1⟩; rw [hs] at h
      obtain ⟨hInv1, hCurH1, hCurHq1, hPresB⟩ := lkDecChildStep_wlInv hdag hInv hCurD hCurH hCurHq
        (hMem c List.mem_cons_self)
        (fun hBc => let ⟨hp, heq, _⟩ := hBs c hBc List.mem_cons_self; ⟨hp, heq⟩) hs
      refine lkDecChildrenSteps_wlInv hdag hCurD hInv1 hCurH1 hCurHq1
        (fun x hx => hMem x (List.mem_cons_of_mem _ hx)) (fun b hBb hmb => ?_) h
      obtain ⟨hp, heq, hcnt⟩ := hBs b hBb (List.mem_cons_of_mem _ hmb)
      have hbc : b ≠ c := by
        intro he; subst he
        have h1 : 1 ≤ cs.count b := List.count_pos_iff.mpr hmb
        simp only [List.count_cons_self] at hcnt; omega
      have hcnt' : cs.count b ≤ 1 := by
        simp only [List.count_cons, beq_eq_false_iff_ne.mpr hbc.symm] at hcnt; omega
      exact ⟨hp, (hPresB b hBb hbc).trans heq, hcnt'⟩

private theorem lkWorklistDropN_wlInv {H0 : LkHeapMap} {D B : BitVec 64 → Prop}
    {parent : BitVec 64 → BitVec 64} {Hp : LkPersistMap} (hdag : TempDagWf H0 D B parent) :
    ∀ {steps : Nat} {cur : BitVec 64} {o_cur : LkHeapObj} {H_cur Hq H_end : LkHeapMap}
      {Q : List (BitVec 64)} {maxStack : Nat},
      WlInv H0 D B parent H_cur Q Hq →
      D cur → H_cur cur = none → Hq cur = none →
      (∃ o0, H0 cur = some o0 ∧ o_cur.pay = o0.pay) →
      (∀ b, B b → cur = parent b → H_cur b = H0 b) →
      LkWorklistDropN Hp steps cur o_cur H_cur Q Hq maxStack H_end →
      (∀ x, ¬ D x → ¬ B x → H_end x = H0 x) ∧
      (∀ b, B b → H_end b = H0 b ∨ H_end b = (H0.decSharedAt b) b)
  | _, cur, o_cur, H_cur, _, H_end, _, maxStack, hInv, hCurD, hCurH, hCurHq, ⟨o0, ho0, hpay⟩,
      hCurB, .done hcs => by
    have hInv1 := lkDecChildrenSteps_wlInv hdag hCurD hInv hCurH hCurHq
      (fun c hc => hdag.closed cur o0 hCurD ho0 c (hpay ▸ hc))
      (fun b hBb hmb =>
        have hp : cur = parent b := hdag.b_unique_parent b cur o0 hBb hCurD ho0 (hpay ▸ hmb)
        ⟨hp, hCurB b hBb hp, by rw [hpay]; exact hdag.b_count_le_one b o0 hBb (hp ▸ ho0)⟩) hcs
    refine ⟨hInv1.outside, fun b hBb => ?_⟩
    have hb := hInv1.bState b hBb
    by_cases hp : H_end (parent b) ≠ none ∨ LkHeapMap.empty (parent b) ≠ none
    · rw [ite_eq_left hp] at hb; exact Or.inl hb
    · rw [ite_eq_right hp] at hb; exact hb
  | _, cur, o_cur, H_cur, Hq, H_end, Q, maxStack, hInv, hCurD, hCurH, hCurHq, ⟨o0, ho0, hpay⟩,
      hCurB, .step (nxt := nxt) (o_nxt := o_nxt) (Q1 := Q1) (H_heap1 := H1) (H_queued1 := Hq1)
        hcs _ hNxt hrest => by
    have hInv1 := lkDecChildrenSteps_wlInv hdag hCurD hInv hCurH hCurHq
      (fun c hc => hdag.closed cur o0 hCurD ho0 c (hpay ▸ hc))
      (fun b hBb hmb =>
        have hp : cur = parent b := hdag.b_unique_parent b cur o0 hBb hCurD ho0 (hpay ▸ hmb)
        ⟨hp, hCurB b hBb hp, by rw [hpay]; exact hdag.b_count_le_one b o0 hBb (hp ▸ ho0)⟩) hcs
    obtain ⟨hNxtD, hNxtSub⟩ := hInv1.hqSubD nxt o_nxt hNxt
    have hNxtH1 : H1 nxt = none := (hInv1.disjHq nxt).resolve_right (by simp [hNxt])
    have hNdSplit := List.nodup_append.mp hInv1.qNd
    have hNxtNotQ1 : nxt ∉ Q1 := fun hm =>
      hNdSplit.2.2 nxt hm nxt List.mem_cons_self rfl
    have hInvNext : WlInv H0 D B parent H1 Q1 (Hq1.erase nxt) := by
      refine ⟨hNdSplit.1, fun p => ?_, fun q => ?_, hInv1.outside, hInv1.hSubD, fun q oq hq => ?_,
        fun b hBb => ?_⟩
      · by_cases hpn : p = nxt
        · subst hpn; right; simp [LkHeapMap.erase]
        · simp only [LkHeapMap.erase, hpn, ↓reduceIte]; exact hInv1.disjHq p
      · by_cases hqn : q = nxt
        · subst hqn; simp [LkHeapMap.erase, hNxtNotQ1]
        · simp only [LkHeapMap.erase, hqn, ↓reduceIte]
          have hd := hInv1.qDom q; simp only [List.mem_append, List.mem_singleton, hqn,
            or_false] at hd
          exact hd
      · by_cases hqn : q = nxt
        · subst hqn; simp [LkHeapMap.erase] at hq
        · simp only [LkHeapMap.erase, hqn, ↓reduceIte] at hq; exact hInv1.hqSubD q oq hq
      · have hb1 := hInv1.bState b hBb
        by_cases hpbn : parent b = nxt
        · rw [hpbn] at hb1 ⊢
          have hpre : H1 nxt ≠ none ∨ Hq1 nxt ≠ none := Or.inr (by simp [hNxt])
          rw [ite_eq_left hpre] at hb1
          by_cases hpost : H1 nxt ≠ none ∨ (Hq1.erase nxt) nxt ≠ none
          · rw [ite_eq_left hpost]; exact hb1
          · rw [ite_eq_right hpost]; exact Or.inl hb1
        · have heqP : (H1 (parent b) ≠ none ∨ (Hq1.erase nxt) (parent b) ≠ none) ↔
              (H1 (parent b) ≠ none ∨ Hq1 (parent b) ≠ none) := by
            simp [LkHeapMap.erase, hpbn]
          by_cases hpre : H1 (parent b) ≠ none ∨ Hq1 (parent b) ≠ none
          · rw [ite_eq_left (heqP.mpr hpre)]; rwa [ite_eq_left hpre] at hb1
          · rw [ite_eq_right (fun h => hpre (heqP.mp h))]; rwa [ite_eq_right hpre] at hb1
    have hNxtB : ∀ b, B b → nxt = parent b → H1 b = H0 b := by
      intro b hBb hp; have hb1 := hInv1.bState b hBb
      rw [← hp, ite_eq_left (Or.inr (by simp [hNxt]))] at hb1; exact hb1
    exact lkWorklistDropN_wlInv hdag hInvNext hNxtD hNxtH1 (by simp [LkHeapMap.erase]) hNxtSub
      hNxtB hrest

/-- Scoped temporary-DAG preservation for `LkWorklistDrop`: every `x ∉ D ∪ B` is UNCHANGED and
every `b ∈ B` is decremented at most once (`H_end b = H0 b ∨ H_end b = (H0.decSharedAt b) b`). -/
theorem lkWorklistDrop_preserves_outside_D_B {H0 H_end : LkHeapMap} {Hp : LkPersistMap}
    {D B : BitVec 64 → Prop} {parent : BitVec 64 → BitVec 64} {root : BitVec 64}
    {eo : LkHeapObj} {maxStack : Nat}
    (hRoot : H0 root = some eo) (hRootD : D root) (hdag : TempDagWf H0 D B parent)
    (hdrop : LkWorklistDrop Hp root eo (H0.erase root) [] LkHeapMap.empty maxStack H_end) :
    (∀ x, ¬ D x → ¬ B x → H_end x = H0 x) ∧
    (∀ b, B b → H_end b = H0 b ∨ H_end b = (H0.decSharedAt b) b) := by
  obtain ⟨steps, hdn⟩ := hdrop
  have hInv0 : WlInv H0 D B parent (H0.erase root) [] LkHeapMap.empty := by
    refine ⟨List.nodup_nil, fun _ => Or.inr rfl, fun _ => (by simp [LkHeapMap.empty]),
      fun x hnd _ => (by simp [LkHeapMap.erase, show x ≠ root from fun he => hnd (he ▸ hRootD)]),
      fun x ox _ hx => ?_, fun _ _ h => (by cases h), fun b hBb => ?_⟩
    · by_cases hxr : x = root
      · subst hxr; simp [LkHeapMap.erase] at hx
      · simp only [LkHeapMap.erase, hxr, ↓reduceIte] at hx; exact ⟨ox, hx, rfl⟩
    · have hbr : b ≠ root := fun he => hdag.disj root hRootD (he ▸ hBb)
      by_cases hpre : (H0.erase root) (parent b) ≠ none ∨ LkHeapMap.empty (parent b) ≠ none
      · rw [ite_eq_left hpre]; simp [LkHeapMap.erase, hbr]
      · rw [ite_eq_right hpre]; left; simp [LkHeapMap.erase, hbr]
  have hCurB : ∀ b, B b → root = parent b → (H0.erase root) b = H0 b := fun b hBb _ => by
    have hbr : b ≠ root := fun he => hdag.disj root hRootD (he ▸ hBb)
    simp [LkHeapMap.erase, hbr]
  exact lkWorklistDropN_wlInv hdag hInv0 hRootD (by simp [LkHeapMap.erase]) rfl ⟨eo, hRoot, rfl⟩
    hCurB hdn

private theorem lkDecChildOomPost_wlInv {H0 : LkHeapMap} {D B : BitVec 64 → Prop}
    {parent : BitVec 64 → BitVec 64} {Hp : LkPersistMap} {cur c : BitVec 64}
    {H_cur Hq : LkHeapMap} {Q : List (BitVec 64)}
    {P1 P2 : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop}
    (hdag : TempDagWf H0 D B parent) (hInv : WlInv H0 D B parent H_cur Q Hq)
    (hCurD : D cur) (hCurH : H_cur cur = none) (hCurHq : Hq cur = none)
    (hCmem : c ≠ 0#64 → isTaggedScalar c = false → D c ∨ B c)
    (hCB : B c → cur = parent c ∧ H_cur c = H0 c)
    (h : LkDecChildOomPost H_cur Hq Hp Q c P1)
    (himp : ∀ H1 Q1 Hq1, WlInv H0 D B parent H1 Q1 Hq1 → H1 cur = none → Hq1 cur = none →
      (∀ b, B b → b ≠ c → H1 b = H_cur b) → P1 H1 Q1 Hq1 → P2 H1 Q1 Hq1) :
    LkDecChildOomPost H_cur Hq Hp Q c P2 := by
  unfold LkDecChildOomPost at h ⊢
  by_cases h0 : c = 0#64 ∨ isTaggedScalar c = true
  · rw [ite_eq_left h0] at h ⊢; exact himp H_cur Q Hq hInv hCurH hCurHq (fun _ _ _ => rfl) h
  rw [ite_eq_right h0] at h ⊢
  have ⟨hc0, hcns⟩ := not_or.mp h0
  have hcnsF : isTaggedScalar c = false := Bool.eq_false_iff.mpr hcns
  cases hpc : Hp c with
  | some _ =>
    simp only [hpc] at h ⊢; exact himp H_cur Q Hq hInv hCurH hCurHq (fun _ _ _ => rfl) h
  | none =>
    simp only [hpc] at h ⊢
    cases hhc : H_cur c with
    | none => simp only [hhc] at h ⊢
    | some eo =>
      simp only [hhc] at h ⊢
      have hcNeCur : c ≠ cur := fun he => by rw [he, hCurH] at hhc; cases hhc
      rcases hCmem hc0 hcnsF with hDc | hBc
      · have hNotBc : ¬ B c := hdag.disj c hDc
        by_cases hlr : lkRcIsLastRef eo.hdr.rc = true
        · rw [ite_eq_left hlr] at h ⊢
          have hstep1 : lkDecChildStep H_cur Hq Hp Q c =
              some (H_cur.erase c, Q ++ [c], Hq.insert c eo) := by
            unfold lkDecChildStep; rw [ite_eq_right h0, hpc, hhc]; dsimp only; rw [ite_eq_left hlr]
          obtain ⟨hInv1, hCH1, hCHq1, hPres1⟩ :=
            lkDecChildStep_wlInv hdag hInv hCurD hCurH hCurHq hCmem hCB hstep1
          refine ⟨himp _ _ _ hInv1 hCH1 hCHq1 hPres1 h.1, himp _ _ _ ?_ ?_ hCurHq ?_ h.2⟩
          · -- OOM-freeze branch (`H_cur.insert c { eo with rc := lkRcStuckSt }`)
            refine ⟨hInv.qNd, fun p => ?_, hInv.qDom, fun x hnd hnb => ?_, fun x ox hDx hx => ?_,
              hInv.hqSubD, fun b hBb => ?_⟩
            · by_cases hpc' : p = c
              · subst hpc'; right; exact (hInv.disjHq p).resolve_left (by simp [hhc])
              · simp only [LkHeapMap.insert, hpc', ↓reduceIte]; exact hInv.disjHq p
            · have hne : x ≠ c := fun he => hnd (he ▸ hDc)
              simp only [LkHeapMap.insert, hne, ↓reduceIte]; exact hInv.outside x hnd hnb
            · by_cases hxc : x = c
              · subst hxc; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hx
                subst hx; exact hInv.hSubD x eo hDc hhc
              · simp only [LkHeapMap.insert, hxc, ↓reduceIte] at hx; exact hInv.hSubD x ox hDx hx
            · have hbc : b ≠ c := fun he => hNotBc (he ▸ hBb)
              rw [show (H_cur.insert c { eo with hdr := { eo.hdr with rc := lkRcStuckSt } }) b =
                  H_cur b by simp [LkHeapMap.insert, hbc]]
              have hParEq : ((H_cur.insert c { eo with hdr := { eo.hdr with rc := lkRcStuckSt } })
                  (parent b) ≠ none ∨ Hq (parent b) ≠ none) ↔
                  (H_cur (parent b) ≠ none ∨ Hq (parent b) ≠ none) := by
                by_cases hpbc : parent b = c
                · rw [hpbc]; simp [LkHeapMap.insert, hhc]
                · simp [LkHeapMap.insert, hpbc]
              have hbS := hInv.bState b hBb
              by_cases hpre : H_cur (parent b) ≠ none ∨ Hq (parent b) ≠ none
              · rw [ite_eq_left (hParEq.mpr hpre)]; rwa [ite_eq_left hpre] at hbS
              · rw [ite_eq_right (fun h => hpre (hParEq.mp h))]; rwa [ite_eq_right hpre] at hbS
          · simp [LkHeapMap.insert, hcNeCur.symm, hCurH]
          · intro b _ hbc; simp [LkHeapMap.insert, hbc]
        · rw [ite_eq_right hlr] at h ⊢
          have hstep1 : lkDecChildStep H_cur Hq Hp Q c = some (H_cur.decSharedAt c, Q, Hq) := by
            unfold lkDecChildStep; rw [ite_eq_right h0, hpc, hhc]; dsimp only; rw [ite_eq_right hlr]
          obtain ⟨hInv1, hCH1, hCHq1, hPres1⟩ :=
            lkDecChildStep_wlInv hdag hInv hCurD hCurH hCurHq hCmem hCB hstep1
          exact himp _ _ _ hInv1 hCH1 hCHq1 hPres1 h
      · obtain ⟨_, hHcEq⟩ := hCB hBc
        obtain ⟨oB, hoB, hnlB⟩ := hdag.b_not_last c hBc
        have heoEq : eo = oB := Option.some.inj (hhc.symm.trans (hHcEq.trans hoB))
        subst heoEq
        have hnlF : ¬ lkRcIsLastRef eo.hdr.rc = true := by rw [hnlB]; decide
        rw [ite_eq_right hnlF] at h ⊢
        have hstep1 : lkDecChildStep H_cur Hq Hp Q c = some (H_cur.decSharedAt c, Q, Hq) := by
          unfold lkDecChildStep; rw [ite_eq_right h0, hpc, hhc]; dsimp only; rw [ite_eq_right hnlF]
        obtain ⟨hInv1, hCH1, hCHq1, hPres1⟩ :=
          lkDecChildStep_wlInv hdag hInv hCurD hCurH hCurHq hCmem hCB hstep1
        exact himp _ _ _ hInv1 hCH1 hCHq1 hPres1 h

private theorem lkDecChildrenOomPost_wlInv {H0 : LkHeapMap} {D B : BitVec 64 → Prop}
    {parent : BitVec 64 → BitVec 64} {Hp : LkPersistMap} {cur : BitVec 64}
    (hdag : TempDagWf H0 D B parent) (hCurD : D cur) :
    ∀ {cs : List (BitVec 64)} {H_cur Hq : LkHeapMap} {Q : List (BitVec 64)}
      {P1 P2 : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop},
      WlInv H0 D B parent H_cur Q Hq →
      H_cur cur = none → Hq cur = none →
      (∀ c ∈ cs, c ≠ 0#64 → isTaggedScalar c = false → D c ∨ B c) →
      (∀ b, B b → b ∈ cs → cur = parent b ∧ H_cur b = H0 b ∧ cs.count b ≤ 1) →
      LkDecChildrenOomPost Hp H_cur Q Hq cs P1 →
      (∀ H1 Q1 Hq1, WlInv H0 D B parent H1 Q1 Hq1 → P1 H1 Q1 Hq1 → P2 H1 Q1 Hq1) →
      LkDecChildrenOomPost Hp H_cur Q Hq cs P2
  | [], _, _, _, _, _, hInv, _, _, _, _, h, himp => himp _ _ _ hInv h
  | c :: cs, H_cur, Hq, Q, P1, P2, hInv, hCurH, hCurHq, hMem, hBs, h, himp =>
    lkDecChildOomPost_wlInv hdag hInv hCurD hCurH hCurHq (hMem c List.mem_cons_self)
      (fun hBc => let ⟨hp, heq, _⟩ := hBs c hBc List.mem_cons_self; ⟨hp, heq⟩) h
      fun H1 Q1 Hq1 hInv1 hCH1 hCHq1 hPres1 hrest =>
        lkDecChildrenOomPost_wlInv hdag hCurD hInv1 hCH1 hCHq1
          (fun x hx => hMem x (List.mem_cons_of_mem _ hx))
          (fun b hBb hmb => by
            obtain ⟨hp, heq, hcnt⟩ := hBs b hBb (List.mem_cons_of_mem _ hmb)
            have hbc : b ≠ c := by
              intro he; subst he
              have h1 : 1 ≤ cs.count b := List.count_pos_iff.mpr hmb
              simp only [List.count_cons_self] at hcnt; omega
            have hcnt' : cs.count b ≤ 1 := by
              simp only [List.count_cons, beq_eq_false_iff_ne.mpr hbc.symm] at hcnt; omega
            exact ⟨hp, (hPres1 b hBb hbc).trans heq, hcnt'⟩)
          hrest himp

private theorem lkWorklistDropOomSafe_wlInv {H0 : LkHeapMap} {D B : BitVec 64 → Prop}
    {parent : BitVec 64 → BitVec 64} {Hp : LkPersistMap} (hdag : TempDagWf H0 D B parent) :
    ∀ {steps : Nat} {PostH : LkHeapMap → Prop} {cur : BitVec 64} {o_cur : LkHeapObj}
      {H_cur Hq : LkHeapMap} {Q : List (BitVec 64)},
      WlInv H0 D B parent H_cur Q Hq →
      D cur → H_cur cur = none → Hq cur = none →
      (∃ o0, H0 cur = some o0 ∧ o_cur.pay = o0.pay) →
      (∀ b, B b → cur = parent b → H_cur b = H0 b) →
      LkWorklistDropOomSafe Hp PostH steps cur o_cur H_cur Q Hq →
      LkWorklistDropOomSafe Hp
        (fun H_end => PostH H_end ∧
          (∀ x, ¬ D x → ¬ B x → H_end x = H0 x) ∧
          (∀ b, B b → H_end b = H0 b ∨ H_end b = (H0.decSharedAt b) b))
        steps cur o_cur H_cur Q Hq
  | 0, _, cur, o_cur, H_cur, Hq, Q, hInv, hCurD, hCurH, hCurHq, ⟨o0, ho0, hpay⟩, hCurB, h =>
    lkDecChildrenOomPost_wlInv hdag hCurD hInv hCurH hCurHq
      (fun c hc => hdag.closed cur o0 hCurD ho0 c (hpay ▸ hc))
      (fun b hBb hmb =>
        have hp : cur = parent b := hdag.b_unique_parent b cur o0 hBb hCurD ho0 (hpay ▸ hmb)
        ⟨hp, hCurB b hBb hp, by rw [hpay]; exact hdag.b_count_le_one b o0 hBb (hp ▸ ho0)⟩) h
      fun H1 Q1 Hq1 hInv1 ⟨hq1, hqe1, hp1⟩ => by
        refine ⟨hq1, hqe1, hp1, hInv1.outside, fun b hBb => ?_⟩
        have hb := hInv1.bState b hBb
        by_cases hpre : H1 (parent b) ≠ none ∨ Hq1 (parent b) ≠ none
        · rw [ite_eq_left hpre] at hb; exact Or.inl hb
        · rw [ite_eq_right hpre] at hb; exact hb
  | k + 1, _, cur, o_cur, H_cur, Hq, Q, hInv, hCurD, hCurH, hCurHq, ⟨o0, ho0, hpay⟩, hCurB, h =>
    lkDecChildrenOomPost_wlInv hdag hCurD hInv hCurH hCurHq
      (fun c hc => hdag.closed cur o0 hCurD ho0 c (hpay ▸ hc))
      (fun b hBb hmb =>
        have hp : cur = parent b := hdag.b_unique_parent b cur o0 hBb hCurD ho0 (hpay ▸ hmb)
        ⟨hp, hCurB b hBb hp, by rw [hpay]; exact hdag.b_count_le_one b o0 hBb (hp ▸ ho0)⟩) h
      fun H1 Q1 Hq1 hInv1 hbr => by
        rcases hbr with ⟨hq1, hqe1, hp1⟩ | ⟨Q1', nxt, o_nxt, hQeq, hNxt, hrest⟩
        · left; refine ⟨hq1, hqe1, hp1, hInv1.outside, fun b hBb => ?_⟩
          have hb := hInv1.bState b hBb
          by_cases hpre : H1 (parent b) ≠ none ∨ Hq1 (parent b) ≠ none
          · rw [ite_eq_left hpre] at hb; exact Or.inl hb
          · rw [ite_eq_right hpre] at hb; exact hb
        · right; refine ⟨Q1', nxt, o_nxt, hQeq, hNxt, ?_⟩
          subst hQeq
          obtain ⟨hNxtD, hNxtSub⟩ := hInv1.hqSubD nxt o_nxt hNxt
          have hNxtH1 : H1 nxt = none := (hInv1.disjHq nxt).resolve_right (by simp [hNxt])
          have hNdSplit := List.nodup_append.mp hInv1.qNd
          have hNxtNotQ1 : nxt ∉ Q1' := fun hm =>
            hNdSplit.2.2 nxt hm nxt List.mem_cons_self rfl
          have hInvNext : WlInv H0 D B parent H1 Q1' (Hq1.erase nxt) := by
            refine ⟨hNdSplit.1, fun p => ?_, fun q => ?_, hInv1.outside, hInv1.hSubD,
              fun q oq hq => ?_, fun b hBb => ?_⟩
            · by_cases hpn : p = nxt
              · subst hpn; right; simp [LkHeapMap.erase]
              · simp only [LkHeapMap.erase, hpn, ↓reduceIte]; exact hInv1.disjHq p
            · by_cases hqn : q = nxt
              · subst hqn; simp [LkHeapMap.erase, hNxtNotQ1]
              · simp only [LkHeapMap.erase, hqn, ↓reduceIte]
                have hd := hInv1.qDom q; simp only [List.mem_append, List.mem_singleton, hqn,
                  or_false] at hd
                exact hd
            · by_cases hqn : q = nxt
              · subst hqn; simp [LkHeapMap.erase] at hq
              · simp only [LkHeapMap.erase, hqn, ↓reduceIte] at hq; exact hInv1.hqSubD q oq hq
            · have hb1 := hInv1.bState b hBb
              by_cases hpbn : parent b = nxt
              · rw [hpbn] at hb1 ⊢
                have hpre : H1 nxt ≠ none ∨ Hq1 nxt ≠ none := Or.inr (by simp [hNxt])
                rw [ite_eq_left hpre] at hb1
                by_cases hpost : H1 nxt ≠ none ∨ (Hq1.erase nxt) nxt ≠ none
                · rw [ite_eq_left hpost]; exact hb1
                · rw [ite_eq_right hpost]; exact Or.inl hb1
              · have heqP : (H1 (parent b) ≠ none ∨ (Hq1.erase nxt) (parent b) ≠ none) ↔
                    (H1 (parent b) ≠ none ∨ Hq1 (parent b) ≠ none) := by
                  simp [LkHeapMap.erase, hpbn]
                by_cases hpre : H1 (parent b) ≠ none ∨ Hq1 (parent b) ≠ none
                · rw [ite_eq_left (heqP.mpr hpre)]; rwa [ite_eq_left hpre] at hb1
                · rw [ite_eq_right (fun h => hpre (heqP.mp h))]; rwa [ite_eq_right hpre] at hb1
          have hNxtB : ∀ b, B b → nxt = parent b → H1 b = H0 b := by
            intro b hBb hp; have hb1 := hInv1.bState b hBb
            rw [← hp, ite_eq_left (Or.inr (by simp [hNxt]))] at hb1; exact hb1
          exact lkWorklistDropOomSafe_wlInv hdag hInvNext hNxtD hNxtH1 (by simp [LkHeapMap.erase])
            hNxtSub hNxtB hrest

/-- Scoped temporary-DAG preservation for `LkWorklistDropOomSafe`. -/
theorem lkWorklistDropOomSafe_preserves_outside_D_B {H0 : LkHeapMap} {Hp : LkPersistMap}
    {PostH : LkHeapMap → Prop} {D B : BitVec 64 → Prop} {parent : BitVec 64 → BitVec 64}
    {steps : Nat} {root : BitVec 64} {eo : LkHeapObj}
    (hRoot : H0 root = some eo) (hRootD : D root) (hdag : TempDagWf H0 D B parent)
    (hdrop : LkWorklistDropOomSafe Hp PostH steps root eo (H0.erase root) [] LkHeapMap.empty) :
    LkWorklistDropOomSafe Hp
      (fun H_end => PostH H_end ∧
        (∀ x, ¬ D x → ¬ B x → H_end x = H0 x) ∧
        (∀ b, B b → H_end b = H0 b ∨ H_end b = (H0.decSharedAt b) b))
      steps root eo (H0.erase root) [] LkHeapMap.empty := by
  have hInv0 : WlInv H0 D B parent (H0.erase root) [] LkHeapMap.empty := by
    refine ⟨List.nodup_nil, fun _ => Or.inr rfl, fun _ => (by simp [LkHeapMap.empty]),
      fun x hnd _ => (by simp [LkHeapMap.erase, show x ≠ root from fun he => hnd (he ▸ hRootD)]),
      fun x ox _ hx => ?_, fun _ _ h => (by cases h), fun b hBb => ?_⟩
    · by_cases hxr : x = root
      · subst hxr; simp [LkHeapMap.erase] at hx
      · simp only [LkHeapMap.erase, hxr, ↓reduceIte] at hx; exact ⟨ox, hx, rfl⟩
    · have hbr : b ≠ root := fun he => hdag.disj root hRootD (he ▸ hBb)
      by_cases hpre : (H0.erase root) (parent b) ≠ none ∨ LkHeapMap.empty (parent b) ≠ none
      · rw [ite_eq_left hpre]; simp [LkHeapMap.erase, hbr]
      · rw [ite_eq_right hpre]; left; simp [LkHeapMap.erase, hbr]
  have hCurB : ∀ b, B b → root = parent b → (H0.erase root) b = H0 b := fun b hBb _ => by
    have hbr : b ≠ root := fun he => hdag.disj root hRootD (he ▸ hBb)
    simp [LkHeapMap.erase, hbr]
  exact lkWorklistDropOomSafe_wlInv hdag hInv0 hRootD (by simp [LkHeapMap.erase]) rfl
    ⟨eo, hRoot, rfl⟩ hCurB hdrop

end

/-! ## `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 lkHeapObj_atPtr_has_byte
#assert_std3 UnivEnvAt
#assert_std3 denEnv_to_univEnvAt_exact
#assert_std3 univEnvAt_drop_exact
#assert_std3 univEnvAt_iff_denEnvCore_false
#assert_std3 denEnvCore_false_to_denEnv_of_quotInit
#assert_std3 univEnvAt_to_liveHeapInv
#assert_std3 univEnvAt_alloc_obj
#assert_std3 univEnvAt_inc_step
#assert_std3 univEnvAt_dec_nonLastRef_step
#assert_std3 univEnvAt_same_live
#assert_std3 lkIncRcN_one_not_lastRef
#assert_std3 TempDagWf
#assert_std3 EnvSlotsIn
#assert_std3 univEnvAt_to_envSlotsIn
#assert_std3 envSlotsIn_mono
#assert_std3 envSlotsIn_of_eq_frame
#assert_std3 envSlotsIn_preserve_alloc
#assert_std3 envSlotsIn_preserve_hdr
#assert_std3 lkWorklistDrop_preserves_outside_D_B
#assert_std3 lkWorklistDropOomSafe_preserves_outside_D_B

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotBase
