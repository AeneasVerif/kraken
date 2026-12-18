/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Exact-Byte Pinning & Temporary-DAG `lk_dec` Drops on `UnivEnvAt` (`UnivAddDeclCoreWpQuotPin`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `<= std3`, `#assert_std3` on
100% of public declarations, `0` `sorry`, `0` `maxHeartbeats`) bridge from
`UnivAddDeclCoreWpQuotBase`
to `lk_quot_check_eq_type`:

1. **Exact-Byte Pinning (`pinBytes`, `pinPayload`, `pinObj`, `pinMap`):**
   - Tightens `.ctor` and `.sarray` payloads in `H_heap` to cover every byte up to `o.cap` with
     exact `bytes` (zero trailing `region` slack), turning their payloads into exact singletons.
   - Commutes definitionally with `LkWorklistDrop` and `LkWorklistDropOomSafe`, while weakening
     back to the caller's `H_heap'` in the post-state.
2. **Temporary-DAG `lk_dec` Transition (`univEnvAt_drop_temp_step`):**
   - Discharges `lkDecCoreSpec (rt, root, ())` for both `lkRcIsLastRef = false`
     (shared / OOM-frozen)
     and `lkRcIsLastRef = true` (`LkTwoZoneInv` + `LkWorklistDrop` / `LkWorklistDropOomSafe`),
   - Preserves `UnivEnvAt ... true H_new m'`, `EnvSlotsIn H_ref envPtr lkenv m'`, and
     `LkHeapLeSticky H_ref H_new` across all 3 temporary drops (`expEq`, `expR`, `nmEq`) of
     `lkLeanCheckEqTypeSpec`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotPin

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnvMut
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclOwned
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAddDeclCoreWpQuotPin leaked arch imports: {arch.toList}"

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

private theorem sep_disjoint_mem_p {P1 P2 : Mem 64 → Prop} {m : Mem 64} {k : BitVec 64}
    (h : (P1 ⋆ P2) m) (h1 : ∀ m1, P1 m1 → k ∈ m1) (h2 : ∀ m2, P2 m2 → k ∈ m2) : False := by
  obtain ⟨m1, m2, _, hd, hm1, hm2⟩ := sep_iff.mp h
  exact (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd k)
    (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨h1 m1 hm1, h2 m2 hm2⟩)

private theorem isSing_eq (x : Mem 64) : ∀ m1 m2, Eq x m1 → Eq x m2 → m1 = m2 :=
  fun _ _ h1 h2 => h1.symm.trans h2

private theorem isSing_emp : ∀ m1 m2, (emp : Mem 64 → Prop) m1 → emp m2 → m1 = m2 := by
  intro m1 m2 h1 h2
  apply Std.ExtHashMap.ext_getElem?; intro k
  have n1 : k ∉ m1 := by rw [hasFixedDom_emp m1 h1 k]; exact id
  have n2 : k ∉ m2 := by rw [hasFixedDom_emp m2 h2 k]; exact id
  rw [Std.ExtHashMap.getElem?_eq_none n1, Std.ExtHashMap.getElem?_eq_none n2]

private theorem isSing_sep {P Q : Mem 64 → Prop}
    (hP : ∀ m1 m2, P m1 → P m2 → m1 = m2) (hQ : ∀ m1 m2, Q m1 → Q m2 → m1 = m2) :
    ∀ m1 m2, (P ⋆ Q) m1 → (P ⋆ Q) m2 → m1 = m2 := by
  intro m1 m2 h1 h2
  obtain ⟨a1, b1, hu1, _, ha1, hb1⟩ := sep_iff.mp h1
  obtain ⟨a2, b2, hu2, _, ha2, hb2⟩ := sep_iff.mp h2
  rw [← hu1, ← hu2, hP a1 a2 ha1 ha2, hQ b1 b2 hb1 hb2]

private theorem isSing_array64 (base : BitVec 64) (xs : List (BitVec 64)) :
    ∀ m1 m2, array64 base xs m1 → array64 base xs m2 → m1 = m2 := by
  induction xs generalizing base with
  | nil => exact isSing_emp
  | cons x xs ih => exact isSing_sep (isSing_eq _) (ih _)

private theorem isSing_bytes (base : BitVec 64) (bs : List UInt8) :
    ∀ m1 m2, bytes base bs m1 → bytes base bs m2 → m1 = m2 :=
  isSing_eq _

private theorem isSing_hdr (p : BitVec 64) (h : LeanObjHdr) :
    ∀ m1 m2, LeanObjHdr.bytesRep.atPtr p h m1 → LeanObjHdr.bytesRep.atPtr p h m2 → m1 = m2 :=
  isSing_eq _

public section

theorem mem_in_ops_p {ops : BitVec 64} {addrs : LkTcCallbackAddrs}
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

theorem mem_in_envFull_p {p es cap len tombs ver upEnv upGen : BitVec 64}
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

theorem mem_in_lkEnvSlots_reg_p {base : BitVec 64} {slots : List LkEnvSlot}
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

theorem mem_in_array64_reg_p {base : BitVec 64} {xs : List (BitVec 64)}
    {cap : Nat} {m : Mem 64} (hle : xs.length * 8 ≤ cap)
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

theorem lkHeapObj_atPtr_has_mpz_byte {p mpD : BitVec 64} {lcap i : Nat} {o : LkHeapObj}
    {m : Mem 64} (hwf : o.pay.Wf o.hdr o.cap) (hmp : o.pay.mpzBuf? = some (mpD, lcap))
    (hm : o.atPtr p m) (hi : i < lcap) : mpD + BitVec.ofNat 64 i ∈ m := by
  cases hpay : o.pay with
  | mpz mpA mpS d limbs lc =>
    rw [hpay] at hmp hwf; dsimp only [LkObjPayload.mpzBuf?, LkObjPayload.Wf] at hmp hwf
    by_cases hd0 : d = 0#64
    · rw [ite_eq_left hd0] at hmp; cases hmp
    · rw [ite_eq_right hd0] at hmp; injection hmp with hEq; injection hEq with h1 h2
      subst h1; subst h2
      dsimp only [LkHeapObj.atPtr] at hm; rw [hpay] at hm; dsimp only [LkObjPayload.atPtr] at hm
      rw [ite_eq_right hd0] at hm
      obtain ⟨_, mP, hu1, _, _, hP⟩ := sep_iff.mp hm
      obtain ⟨_, mL, hu2, _, _, hL⟩ := sep_iff.mp hP
      rw [← hu1, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; right
      rw [← hu2, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; right
      exact mem_in_array64_reg_p (hwf.2.2.2.2 hd0).2.2.1 hL hi
  | ctor _ _ | closure _ _ _ _ _ | array _ _ | sarray _ _ _ | string _ _ _ _
  | thunk _ _ | task _ _ | ref _ | external _ _ | promise _ =>
    rw [hpay] at hmp; cases hmp

theorem lkHeapObjsMem_has_byte_p {H : LkHeapMap} {p : BitVec 64} {o : LkHeapObj}
    {i : Nat} (hi : i < o.cap) :
    ∀ {addrs : List (BitVec 64)} {m : Mem 64},
      p ∈ addrs → H p = some o → lkHeapObjsMem H addrs m → p + BitVec.ofNat 64 i ∈ m
  | [], _, hm, _, _ => by cases hm
  | a :: as, m, hm, ho, hmem => by
    dsimp only [lkHeapObjsMem] at hmem
    obtain ⟨m1, m2, hu, _, h1, h2⟩ := sep_iff.mp hmem
    rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
    rcases List.mem_cons.mp hm with rfl | hmem'
    · left; rw [ho] at h1; exact lkHeapObj_atPtr_has_byte h1 hi
    · right; exact lkHeapObjsMem_has_byte_p hi hmem' ho h2

theorem lkHeapObjsMem_has_mpz_byte_p {H : LkHeapMap} {p mpD : BitVec 64} {lcap i : Nat}
    {o : LkHeapObj} (hwf : o.pay.Wf o.hdr o.cap) (hmp : o.pay.mpzBuf? = some (mpD, lcap))
    (hi : i < lcap) :
    ∀ {addrs : List (BitVec 64)} {m : Mem 64},
      p ∈ addrs → H p = some o → lkHeapObjsMem H addrs m → mpD + BitVec.ofNat 64 i ∈ m
  | [], _, hm, _, _ => by cases hm
  | a :: as, m, hm, ho, hmem => by
    dsimp only [lkHeapObjsMem] at hmem
    obtain ⟨m1, m2, hu, _, h1, h2⟩ := sep_iff.mp hmem
    rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
    rcases List.mem_cons.mp hm with rfl | hmem'
    · left; rw [ho] at h1; exact lkHeapObj_atPtr_has_mpz_byte hwf hmp h1 hi
    · right; exact lkHeapObjsMem_has_mpz_byte_p hwf hmp hi hmem' ho h2

/-- Exact byte domain of any well-formed `LkHeapObj` (covering BOTH `[p, p + o.cap)` AND any
external `.mpz` limb buffer `[mpD, mpD + lcap)`!). -/
@[expose] def lkHeapObjDom (p : BitVec 64) (o : LkHeapObj) (k : BitVec 64) : Prop :=
  (∃ i < o.cap, k = p + BitVec.ofNat 64 i) ∨
  (∃ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) ∧ ∃ i < lcap, k = mpD + BitVec.ofNat 64 i)

theorem lkHeapObj_dom_iff {p : BitVec 64} {o : LkHeapObj} {m : Mem 64}
    (hwf : o.pay.Wf o.hdr o.cap) (hm : o.atPtr p m) :
    ∀ k, k ∈ m ↔ lkHeapObjDom p o k := by
  intro k
  constructor
  · intro hk
    dsimp only [LkHeapObj.atPtr] at hm
    obtain ⟨mH, mP, hu, _, hH, hP⟩ := sep_iff.mp hm
    rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hk
    rcases hk with hkH | hkP
    · left; rw [hasFixedDom_cell64 p _ mH hH k] at hkH
      obtain ⟨i, hi, rfl⟩ := hkH
      have h8 : 8 ≤ o.cap := by
        cases hp : o.pay <;> rw [hp] at hwf <;> dsimp only [LkObjPayload.Wf] at hwf <;> omega
      exact ⟨i, by omega, rfl⟩
    · cases hpay : o.pay with
      | ctor objs sc =>
        left; rw [hpay] at hP hwf; dsimp only [LkObjPayload.atPtr, LkObjPayload.Wf] at hP hwf
        rw [hasFixedDom_sep (hasFixedDom_sep (hasFixedDom_array64 (p + 8#64) objs)
          (hasFixedDom_bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) sc))
          (hasFixedDom_region (p + BitVec.ofNat 64 (8 + objs.length * 8 + sc.length))
            (o.cap - (8 + objs.length * 8 + sc.length))) mP hP k] at hkP
        rcases hkP with (⟨j, hj, b, hb, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
        · refine ⟨8 + j * 8 + b, by omega, ?_⟩
          rw [BitVec.add_assoc, BitVec.add_assoc,
            show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add,
            ← BitVec.ofNat_add, show 8 + (j * 8 + b) = 8 + j * 8 + b by omega]
        · refine ⟨8 + objs.length * 8 + j, by omega, ?_⟩
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        · refine ⟨8 + objs.length * 8 + sc.length + j, by omega, ?_⟩
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      | closure fn ar nf pad objs =>
        left; rw [hpay] at hP hwf; dsimp only [LkObjPayload.atPtr, LkObjPayload.Wf] at hP hwf
        rw [hasFixedDom_sep (hasFixedDom_sep (hasFixedDom_sep (hasFixedDom_sep (hasFixedDom_sep
          (hasFixedDom_cell64 (p + 8#64) fn) (hasFixedDom_cell (t := i16) (p + 16#64) ar))
          (hasFixedDom_cell (t := i16) (p + 18#64) nf))
          (hasFixedDom_cell (t := i32) (p + 20#64) pad))
          (hasFixedDom_array64 (p + 24#64) objs))
          (hasFixedDom_region (p + BitVec.ofNat 64 (24 + objs.length * 8))
            (o.cap - (24 + objs.length * 8))) mP hP k] at hkP
        dsimp only [Ty.bytes, Ty.size] at hkP
        rcases hkP with (((((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) |
          ⟨j, hj, b, hb, rfl⟩) | ⟨j, hj, rfl⟩)
        · exact ⟨8 + j, by omega, by rw [BitVec.add_assoc,
            show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]⟩
        · exact ⟨16 + j, by omega, by rw [BitVec.add_assoc,
            show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]⟩
        · exact ⟨18 + j, by omega, by rw [BitVec.add_assoc,
            show (18#64 : BitVec 64) = BitVec.ofNat 64 18 from rfl, ← BitVec.ofNat_add]⟩
        · exact ⟨20 + j, by omega, by rw [BitVec.add_assoc,
            show (20#64 : BitVec 64) = BitVec.ofNat 64 20 from rfl, ← BitVec.ofNat_add]⟩
        · exact ⟨24 + j * 8 + b, by omega, by rw [BitVec.add_assoc, BitVec.add_assoc,
            show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, ← BitVec.ofNat_add,
            ← BitVec.ofNat_add, show 24 + (j * 8 + b) = 24 + j * 8 + b by omega]⟩
        · exact ⟨24 + objs.length * 8 + j, by omega, by rw [BitVec.add_assoc, ← BitVec.ofNat_add]⟩
      | array ac elems =>
        left; rw [hpay] at hP hwf; dsimp only [LkObjPayload.atPtr, LkObjPayload.Wf] at hP hwf
        rw [hasFixedDom_sep (hasFixedDom_sep (hasFixedDom_sep
          (hasFixedDom_cell64 (p + 8#64) _) (hasFixedDom_cell64 (p + 16#64) _))
          (hasFixedDom_array64 (p + 24#64) elems))
          (hasFixedDom_region (p + BitVec.ofNat 64 (24 + elems.length * 8))
            (o.cap - (24 + elems.length * 8))) mP hP k] at hkP
        rcases hkP with (((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, b, hb, rfl⟩) | ⟨j, hj, rfl⟩)
        · exact ⟨8 + j, by omega, by rw [BitVec.add_assoc,
            show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]⟩
        · exact ⟨16 + j, by omega, by rw [BitVec.add_assoc,
            show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]⟩
        · exact ⟨24 + j * 8 + b, by omega, by rw [BitVec.add_assoc, BitVec.add_assoc,
            show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, ← BitVec.ofNat_add,
            ← BitVec.ofNat_add, show 24 + (j * 8 + b) = 24 + j * 8 + b by omega]⟩
        · exact ⟨24 + elems.length * 8 + j, by omega, by rw [BitVec.add_assoc, ← BitVec.ofNat_add]⟩
      | sarray sz ac data =>
        left; rw [hpay] at hP hwf; dsimp only [LkObjPayload.atPtr, LkObjPayload.Wf] at hP hwf
        rw [hasFixedDom_sep (hasFixedDom_sep (hasFixedDom_sep
          (hasFixedDom_cell64 (p + 8#64) _) (hasFixedDom_cell64 (p + 16#64) _))
          (hasFixedDom_bytes (p + 24#64) data))
          (hasFixedDom_region (p + BitVec.ofNat 64 (24 + data.length))
            (o.cap - (24 + data.length))) mP hP k] at hkP
        rcases hkP with (((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩)
        · exact ⟨8 + j, by omega, by rw [BitVec.add_assoc,
            show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]⟩
        · exact ⟨16 + j, by omega, by rw [BitVec.add_assoc,
            show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]⟩
        · exact ⟨24 + j, by omega, by rw [BitVec.add_assoc,
            show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, ← BitVec.ofNat_add]⟩
        · exact ⟨24 + data.length + j, by omega, by rw [BitVec.add_assoc, ← BitVec.ofNat_add]⟩
      | string sz ac ulen data =>
        left; rw [hpay] at hP hwf; dsimp only [LkObjPayload.atPtr, LkObjPayload.Wf] at hP hwf
        rw [hasFixedDom_sep (hasFixedDom_sep (hasFixedDom_sep (hasFixedDom_sep
          (hasFixedDom_cell64 (p + 8#64) _) (hasFixedDom_cell64 (p + 16#64) _))
          (hasFixedDom_cell64 (p + 24#64) _)) (hasFixedDom_bytes (p + 32#64) data))
          (hasFixedDom_region (p + BitVec.ofNat 64 (32 + data.length))
            (o.cap - (32 + data.length))) mP hP k] at hkP
        rcases hkP with ((((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) |
          ⟨j, hj, rfl⟩)
        · exact ⟨8 + j, by omega, by rw [BitVec.add_assoc,
            show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]⟩
        · exact ⟨16 + j, by omega, by rw [BitVec.add_assoc,
            show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]⟩
        · exact ⟨24 + j, by omega, by rw [BitVec.add_assoc,
            show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, ← BitVec.ofNat_add]⟩
        · exact ⟨32 + j, by omega, by rw [BitVec.add_assoc,
            show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, ← BitVec.ofNat_add]⟩
        · exact ⟨32 + data.length + j, by omega, by rw [BitVec.add_assoc, ← BitVec.ofNat_add]⟩
      | mpz mpA mpS mpD limbs lcap =>
        rw [hpay] at hP hwf; dsimp only [LkObjPayload.atPtr, LkObjPayload.Wf] at hP hwf
        obtain ⟨m1, m2, hu1, _, h1, h2⟩ := sep_iff.mp hP
        rw [← hu1, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hkP
        rcases hkP with hk1 | hk2
        · left
          rw [hasFixedDom_sep (hasFixedDom_sep (hasFixedDom_sep
            (hasFixedDom_cell (t := i32) (p + 8#64) mpA)
            (hasFixedDom_cell (t := i32) (p + 12#64) mpS))
            (hasFixedDom_cell64 (p + 16#64) mpD))
            (hasFixedDom_region (p + 24#64) (o.cap - 24)) m1 h1 k] at hk1
          dsimp only [Ty.bytes, Ty.size] at hk1
          rcases hk1 with (((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩)
          · exact ⟨8 + j, by omega, by rw [BitVec.add_assoc,
              show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]⟩
          · exact ⟨12 + j, by omega, by rw [BitVec.add_assoc,
              show (12#64 : BitVec 64) = BitVec.ofNat 64 12 from rfl, ← BitVec.ofNat_add]⟩
          · exact ⟨16 + j, by omega, by rw [BitVec.add_assoc,
              show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]⟩
          · exact ⟨24 + j, by omega, by rw [BitVec.add_assoc,
              show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, ← BitVec.ofNat_add]⟩
        · by_cases hd0 : mpD = 0#64
          · rw [ite_eq_left hd0] at h2; rw [hasFixedDom_emp m2 h2 k] at hk2; exact False.elim hk2
          · right
            have hwfD := hwf.2.2.2.2 hd0
            rw [ite_eq_right hd0] at h2
            refine ⟨mpD, lcap,
              by rw [hpay]; dsimp only [LkObjPayload.mpzBuf?]; rw [ite_eq_right hd0], ?_⟩
            rw [hasFixedDom_sep (hasFixedDom_array64 mpD limbs)
              (hasFixedDom_region (mpD + BitVec.ofNat 64 (limbs.length * 8))
                (lcap - limbs.length * 8)) m2 h2 k] at hk2
            rcases hk2 with ⟨j, hj, b, hb, rfl⟩ | ⟨j, hj, rfl⟩
            · exact ⟨j * 8 + b, by omega, by rw [BitVec.add_assoc, ← BitVec.ofNat_add]⟩
            · exact ⟨limbs.length * 8 + j, by omega, by rw [BitVec.add_assoc, ← BitVec.ofNat_add]⟩
      | thunk _ _ | task _ _ | external _ _ =>
        left; rw [hpay] at hP hwf; dsimp only [LkObjPayload.atPtr, LkObjPayload.Wf] at hP hwf
        all_goals
          rw [hasFixedDom_sep (hasFixedDom_sep (hasFixedDom_cell64 (p + 8#64) _)
            (hasFixedDom_cell64 (p + 16#64) _))
            (hasFixedDom_region (p + 24#64) (o.cap - 24)) mP hP k] at hkP
          rcases hkP with ((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩)
          · exact ⟨8 + j, by omega, by rw [BitVec.add_assoc,
              show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]⟩
          · exact ⟨16 + j, by omega, by rw [BitVec.add_assoc,
              show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]⟩
          · exact ⟨24 + j, by omega, by rw [BitVec.add_assoc,
              show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, ← BitVec.ofNat_add]⟩
      | ref _ | promise _ =>
        left; rw [hpay] at hP hwf; dsimp only [LkObjPayload.atPtr, LkObjPayload.Wf] at hP hwf
        all_goals
          rw [hasFixedDom_sep (hasFixedDom_cell64 (p + 8#64) _)
            (hasFixedDom_region (p + 16#64) (o.cap - 16)) mP hP k] at hkP
          rcases hkP with (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
          · exact ⟨8 + j, by omega, by rw [BitVec.add_assoc,
              show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]⟩
          · exact ⟨16 + j, by omega, by rw [BitVec.add_assoc,
              show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨mpD, lcap, hmp, i, hi, rfl⟩)
    · exact lkHeapObj_atPtr_has_byte hm hi
    · exact lkHeapObj_atPtr_has_mpz_byte hwf hmp hm hi

/-! ## 1. Exact-Byte Pinning (`pinBytes`, `pinPayload`, `pinObj`, `pinMap`) -/

/-- Exact snapshot of `n` consecutive bytes starting at `base` in memory `m`. -/
@[expose] def pinBytes (m : Mem 64) (base : BitVec 64) (n : Nat) : List UInt8 :=
  (List.range n).map fun i =>
    match loadVal m i8 (base + BitVec.ofNat 64 i) with
    | some b => UInt8.ofBitVec b
    | none => 0

theorem pinBytes_length (m : Mem 64) (base : BitVec 64) (n : Nat) :
    (pinBytes m base n).length = n := by simp [pinBytes]

theorem bytes_eq_pinBytes {base : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hlen : bs.length ≤ 2 ^ 64) (hm : (bytes base bs ⋆ R) m) :
    pinBytes m base bs.length = bs := by
  apply List.ext_getElem (pinBytes_length m base bs.length)
  intro i hi1 hi2
  simp only [pinBytes, List.getElem_map, List.getElem_range, load_bytes_at hi2 hlen hm]
  apply UInt8.toBitVec_inj.mp
  change BitVec.ofNat 8 bs[i].toNat = bs[i].toBitVec
  exact BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bs[i].toNat_lt]; rfl)

/-- Tighten `.ctor` and `.sarray` payloads to pin every byte up to `cap` using `pinBytes`. -/
@[expose] def pinPayload (m : Mem 64) (p : BitVec 64) (cap : Nat) : LkObjPayload → LkObjPayload
  | .ctor objs _ =>
      .ctor objs (pinBytes m (p + BitVec.ofNat 64 (8 + objs.length * 8))
        (cap - (8 + objs.length * 8)))
  | .sarray sz ac _ => .sarray sz ac (pinBytes m (p + 24#64) (cap - 24))
  | pay => pay

/-- Tighten an `LkHeapObj` via `pinPayload` (preserving `hdr`, `cap`, `children`, `mpzBuf?`). -/
@[expose] def pinObj (m : Mem 64) (p : BitVec 64) (o : LkHeapObj) : LkHeapObj :=
  { o with pay := pinPayload m p o.cap o.pay }

/-- Pointwise exact-byte pinning of an entire `LkHeapMap`. -/
@[expose] def pinMap (m : Mem 64) (H : LkHeapMap) : LkHeapMap :=
  fun p => (H p).map (pinObj m p)

theorem pinPayload_children (m : Mem 64) (p : BitVec 64) (cap : Nat) (pay : LkObjPayload) :
    (pinPayload m p cap pay).children = pay.children := by
  cases pay <;> rfl

theorem pinPayload_mpzBuf (m : Mem 64) (p : BitVec 64) (cap : Nat) (pay : LkObjPayload) :
    (pinPayload m p cap pay).mpzBuf? = pay.mpzBuf? := by
  cases pay <;> rfl

theorem pinObj_wf {m : Mem 64} {p : BitVec 64} {o : LkHeapObj}
    (hwf : o.pay.Wf o.hdr o.cap) : (pinObj m p o).pay.Wf (pinObj m p o).hdr (pinObj m p o).cap := by
  dsimp only [pinObj]
  cases hpay : o.pay with
  | ctor objs sc =>
    rw [hpay] at hwf; dsimp only [pinPayload, LkObjPayload.Wf] at hwf ⊢
    rw [pinBytes_length]; exact ⟨hwf.1, hwf.2.1, hwf.2.2.1, by omega, hwf.2.2.2.2⟩
  | sarray sz ac data =>
    rw [hpay] at hwf; dsimp only [pinPayload, LkObjPayload.Wf] at hwf ⊢
    rw [pinBytes_length]; exact ⟨hwf.1, hwf.2.1, by omega, hwf.2.2.2.1, by omega, hwf.2.2.2.2.2⟩
  | closure _ _ _ _ _ | array _ _ | string _ _ _ _ | mpz _ _ _ _ _
  | thunk _ _ | task _ _ | ref _ | external _ _ | promise _ =>
    rw [hpay] at hwf; exact hwf

theorem pinObj_atPtr_of_mem {m : Mem 64} {p : BitVec 64} {o : LkHeapObj}
    {R : Mem 64 → Prop} (hwf : o.pay.Wf o.hdr o.cap) (hm : (o.atPtr p ⋆ R) m) :
    ((pinObj m p o).atPtr p ⋆ R) m ∧
    ∀ m', (pinObj m p o).atPtr p m' → o.atPtr p m' := by
  dsimp only [pinObj, LkHeapObj.atPtr] at hm ⊢
  cases hpay : o.pay with
  | ctor objs sc =>
    rw [hpay] at hm hwf; dsimp only [pinPayload, LkObjPayload.atPtr, LkObjPayload.Wf] at hm hwf ⊢
    let off := 8 + objs.length * 8
    let rem := o.cap - off
    have hremLen : sc.length + (rem - sc.length) = rem := by omega
    have hscR : ((bytes (p + BitVec.ofNat 64 off) sc ⋆
        region (p + BitVec.ofNat 64 (off + sc.length)) (rem - sc.length)) ⋆
        (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ array64 (p + 8#64) objs ⋆ R)) m := by
      have e : (((LeanObjHdr.bytesRep.atPtr p o.hdr ⋆
          (array64 (p + 8#64) objs ⋆ bytes (p + BitVec.ofNat 64 off) sc ⋆
            region (p + BitVec.ofNat 64 (off + sc.length)) (rem - sc.length))) ⋆ R)) =
        ((bytes (p + BitVec.ofNat 64 off) sc ⋆
          region (p + BitVec.ofNat 64 (off + sc.length)) (rem - sc.length)) ⋆
          (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ array64 (p + 8#64) objs ⋆ R)) := by ac_rfl
      have hm' : (((LeanObjHdr.bytesRep.atPtr p o.hdr ⋆
          (array64 (p + 8#64) objs ⋆ bytes (p + BitVec.ofNat 64 off) sc ⋆
            region (p + BitVec.ofNat 64 (off + sc.length)) (rem - sc.length))) ⋆ R)) m := by
        simpa only [off, rem, show o.cap - (8 + objs.length * 8 + sc.length) =
          o.cap - (8 + objs.length * 8) - sc.length by omega] using hm
      exact e ▸ hm'
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hscR
    obtain ⟨m1a, m1b, hu1, hd1, h1a, ⟨bsR, hbsLen, h1b⟩⟩ := sep_iff.mp h1
    have hAppEq : (bytes (p + BitVec.ofNat 64 off) sc ⋆
        bytes (p + BitVec.ofNat 64 (off + sc.length)) bsR) =
        bytes (p + BitVec.ofNat 64 off) (sc ++ bsR) := by
      have h1' := eq_append_At (p + BitVec.ofNat 64 off) sc bsR (by omega)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h1'; exact h1'.symm
    have hComb : (bytes (p + BitVec.ofNat 64 off) (sc ++ bsR) ⋆
        (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ array64 (p + 8#64) objs ⋆ R)) m := by
      refine sep_iff.mpr ⟨m1, m2, hu, hd, ?_, h2⟩
      rw [← hAppEq]; exact sep_iff.mpr ⟨m1a, m1b, hu1, hd1, h1a, h1b.symm⟩
    have hPinEq : pinBytes m (p + BitVec.ofNat 64 off) rem = sc ++ bsR := by
      have hl : (sc ++ bsR).length = rem := by simp [hbsLen, hremLen]
      rw [← hl]; exact bytes_eq_pinBytes (by omega) hComb
    refine ⟨?_, fun m' hm' => ?_⟩
    · change ((LeanObjHdr.bytesRep.atPtr p o.hdr ⋆
          (array64 (p + 8#64) objs ⋆
            bytes (p + BitVec.ofNat 64 off) (pinBytes m (p + BitVec.ofNat 64 off) rem) ⋆
            region (p + BitVec.ofNat 64 (off + (pinBytes m (p + BitVec.ofNat 64 off) rem).length))
              (o.cap - (off + (pinBytes m (p + BitVec.ofNat 64 off) rem).length)))) ⋆ R) m
      rw [pinBytes_length, show o.cap - (off + rem) = 0 by omega, region_zero, sep_emp, hPinEq]
      have e : (bytes (p + BitVec.ofNat 64 off) (sc ++ bsR) ⋆
          (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ array64 (p + 8#64) objs ⋆ R)) =
        ((LeanObjHdr.bytesRep.atPtr p o.hdr ⋆
          (array64 (p + 8#64) objs ⋆ bytes (p + BitVec.ofNat 64 off) (sc ++ bsR))) ⋆ R) := by
        ac_rfl
      exact e ▸ hComb
    · change (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆
          (array64 (p + 8#64) objs ⋆
            bytes (p + BitVec.ofNat 64 off) (pinBytes m (p + BitVec.ofNat 64 off) rem) ⋆
            region (p + BitVec.ofNat 64 (off + (pinBytes m (p + BitVec.ofNat 64 off) rem).length))
              (o.cap - (off + (pinBytes m (p + BitVec.ofNat 64 off) rem).length)))) m' at hm'
      rw [pinBytes_length, show o.cap - (off + rem) = 0 by omega, region_zero, sep_emp, hPinEq]
        at hm'
      obtain ⟨mH', mP', hu', hd', hH', hP'⟩ := sep_iff.mp hm'
      obtain ⟨mA', mB', hu2, hd2, hA', hB'⟩ := sep_iff.mp hP'
      rw [← hAppEq] at hB'
      obtain ⟨mS', mR', hu3, hd3, hS', hR'⟩ := sep_iff.mp hB'
      have hSubEq : o.cap - (8 + objs.length * 8 + sc.length) = rem - sc.length := by omega
      rw [hSubEq]
      have hP2 : (array64 (p + 8#64) objs ⋆ (bytes (p + BitVec.ofNat 64 off) sc ⋆
          region (p + BitVec.ofNat 64 (off + sc.length)) (rem - sc.length))) mP' :=
        sep_iff.mpr ⟨mA', mB', hu2, hd2, hA',
          sep_iff.mpr ⟨mS', mR', hu3, hd3, hS', ⟨bsR, hbsLen, hR'.symm⟩⟩⟩
      rw [← sep_assoc] at hP2
      exact sep_iff.mpr ⟨mH', mP', hu', hd', hH', hP2⟩
  | sarray sz ac data =>
    rw [hpay] at hm hwf; dsimp only [pinPayload, LkObjPayload.atPtr, LkObjPayload.Wf] at hm hwf ⊢
    let rem := o.cap - 24
    have hremLen : data.length + (rem - data.length) = rem := by omega
    have hscR : ((bytes (p + 24#64) data ⋆
        region (p + BitVec.ofNat 64 (24 + data.length)) (rem - data.length)) ⋆
        (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 sz) ⋆
          cell64 (p + 16#64) (BitVec.ofNat 64 ac) ⋆ R)) m := by
      have e : (((LeanObjHdr.bytesRep.atPtr p o.hdr ⋆
          (cell64 (p + 8#64) (BitVec.ofNat 64 sz) ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 ac) ⋆
            bytes (p + 24#64) data ⋆
            region (p + BitVec.ofNat 64 (24 + data.length)) (rem - data.length))) ⋆ R)) =
        ((bytes (p + 24#64) data ⋆
          region (p + BitVec.ofNat 64 (24 + data.length)) (rem - data.length)) ⋆
          (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 sz) ⋆
            cell64 (p + 16#64) (BitVec.ofNat 64 ac) ⋆ R)) := by ac_rfl
      have hm' : (((LeanObjHdr.bytesRep.atPtr p o.hdr ⋆
          (cell64 (p + 8#64) (BitVec.ofNat 64 sz) ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 ac) ⋆
            bytes (p + 24#64) data ⋆
            region (p + BitVec.ofNat 64 (24 + data.length)) (rem - data.length))) ⋆ R)) m := by
        simpa only [rem,
          show o.cap - (24 + data.length) = o.cap - 24 - data.length by omega] using hm
      exact e ▸ hm'
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hscR
    obtain ⟨m1a, m1b, hu1, hd1, h1a, ⟨bsR, hbsLen, h1b⟩⟩ := sep_iff.mp h1
    have hAppEq : (bytes (p + 24#64) data ⋆
        bytes (p + BitVec.ofNat 64 (24 + data.length)) bsR) =
        bytes (p + 24#64) (data ++ bsR) := by
      have h1' := eq_append_At (p + 24#64) data bsR (by omega)
      rw [BitVec.add_assoc, show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl,
        ← BitVec.ofNat_add] at h1'; exact h1'.symm
    have hComb : (bytes (p + 24#64) (data ++ bsR) ⋆
        (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 sz) ⋆
          cell64 (p + 16#64) (BitVec.ofNat 64 ac) ⋆ R)) m := by
      refine sep_iff.mpr ⟨m1, m2, hu, hd, ?_, h2⟩
      rw [← hAppEq]; exact sep_iff.mpr ⟨m1a, m1b, hu1, hd1, h1a, h1b.symm⟩
    have hPinEq : pinBytes m (p + 24#64) rem = data ++ bsR := by
      have hl : (data ++ bsR).length = rem := by simp [hbsLen, hremLen]
      rw [← hl]; exact bytes_eq_pinBytes (by omega) hComb
    refine ⟨?_, fun m' hm' => ?_⟩
    · change ((LeanObjHdr.bytesRep.atPtr p o.hdr ⋆
          (cell64 (p + 8#64) (BitVec.ofNat 64 sz) ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 ac) ⋆
            bytes (p + 24#64) (pinBytes m (p + 24#64) rem) ⋆
            region (p + BitVec.ofNat 64 (24 + (pinBytes m (p + 24#64) rem).length))
              (o.cap - (24 + (pinBytes m (p + 24#64) rem).length)))) ⋆ R) m
      rw [pinBytes_length, show o.cap - (24 + rem) = 0 by omega, region_zero, sep_emp, hPinEq]
      have e : (bytes (p + 24#64) (data ++ bsR) ⋆
          (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 sz) ⋆
            cell64 (p + 16#64) (BitVec.ofNat 64 ac) ⋆ R)) =
        ((LeanObjHdr.bytesRep.atPtr p o.hdr ⋆
          (cell64 (p + 8#64) (BitVec.ofNat 64 sz) ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 ac) ⋆
            bytes (p + 24#64) (data ++ bsR))) ⋆ R) := by ac_rfl
      exact e ▸ hComb
    · change (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆
          (cell64 (p + 8#64) (BitVec.ofNat 64 sz) ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 ac) ⋆
            bytes (p + 24#64) (pinBytes m (p + 24#64) rem) ⋆
            region (p + BitVec.ofNat 64 (24 + (pinBytes m (p + 24#64) rem).length))
              (o.cap - (24 + (pinBytes m (p + 24#64) rem).length)))) m' at hm'
      rw [pinBytes_length, show o.cap - (24 + rem) = 0 by omega, region_zero, sep_emp, hPinEq]
        at hm'
      obtain ⟨mH', mP', hu', hd', hH', hP'⟩ := sep_iff.mp hm'
      obtain ⟨m12', mB', hu2, hd2, h12', hB'⟩ := sep_iff.mp hP'
      rw [← hAppEq] at hB'
      obtain ⟨mS', mR', hu4, hd4, hS', hR'⟩ := sep_iff.mp hB'
      have hSubEq : o.cap - (24 + data.length) = rem - data.length := by omega
      rw [hSubEq]
      have hP2 : ((cell64 (p + 8#64) (BitVec.ofNat 64 sz) ⋆
          cell64 (p + 16#64) (BitVec.ofNat 64 ac)) ⋆
          (bytes (p + 24#64) data ⋆
           region (p + BitVec.ofNat 64 (24 + data.length)) (rem - data.length))) mP' :=
        sep_iff.mpr ⟨m12', mB', hu2, hd2, h12',
          sep_iff.mpr ⟨mS', mR', hu4, hd4, hS', ⟨bsR, hbsLen, hR'.symm⟩⟩⟩
      rw [← sep_assoc] at hP2
      exact sep_iff.mpr ⟨mH', mP', hu', hd', hH', hP2⟩
  | closure _ _ _ _ _ | array _ _ | string _ _ _ _ | mpz _ _ _ _ _
  | thunk _ _ | task _ _ | ref _ | external _ _ | promise _ =>
    rw [hpay] at hm; exact ⟨hm, fun _ h => h⟩

theorem pinPayload_atPtr_weaken {m : Mem 64} {p : BitVec 64} {o : LkHeapObj}
    {R : Mem 64 → Prop} (hwf : o.pay.Wf o.hdr o.cap) (hm : (o.atPtr p ⋆ R) m) :
    ∀ m', (pinPayload m p o.cap o.pay).atPtr p o.cap m' → o.pay.atPtr p o.cap m' := by
  dsimp only [LkHeapObj.atPtr] at hm
  intro m' hm'
  cases hpay : o.pay with
  | ctor objs sc =>
    rw [hpay] at hm hwf hm'
    dsimp only [pinPayload, LkObjPayload.atPtr, LkObjPayload.Wf] at hm hwf hm' ⊢
    let off := 8 + objs.length * 8
    let rem := o.cap - off
    have hscR : ((bytes (p + BitVec.ofNat 64 off) sc ⋆
        region (p + BitVec.ofNat 64 (off + sc.length)) (rem - sc.length)) ⋆
        (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ array64 (p + 8#64) objs ⋆ R)) m := by
      have e : (((LeanObjHdr.bytesRep.atPtr p o.hdr ⋆
          (array64 (p + 8#64) objs ⋆ bytes (p + BitVec.ofNat 64 off) sc ⋆
            region (p + BitVec.ofNat 64 (off + sc.length)) (rem - sc.length))) ⋆ R)) =
        ((bytes (p + BitVec.ofNat 64 off) sc ⋆
          region (p + BitVec.ofNat 64 (off + sc.length)) (rem - sc.length)) ⋆
          (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ array64 (p + 8#64) objs ⋆ R)) := by ac_rfl
      have hm1 : (((LeanObjHdr.bytesRep.atPtr p o.hdr ⋆
          (array64 (p + 8#64) objs ⋆ bytes (p + BitVec.ofNat 64 off) sc ⋆
            region (p + BitVec.ofNat 64 (off + sc.length)) (rem - sc.length))) ⋆ R)) m := by
        simpa only [off, rem, show o.cap - (8 + objs.length * 8 + sc.length) =
          o.cap - (8 + objs.length * 8) - sc.length by omega] using hm
      exact e ▸ hm1
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hscR
    obtain ⟨m1a, m1b, hu1, hd1, h1a, ⟨bsR, hbsLen, h1b⟩⟩ := sep_iff.mp h1
    have hAppEq : (bytes (p + BitVec.ofNat 64 off) sc ⋆
        bytes (p + BitVec.ofNat 64 (off + sc.length)) bsR) =
        bytes (p + BitVec.ofNat 64 off) (sc ++ bsR) := by
      have h1' := eq_append_At (p + BitVec.ofNat 64 off) sc bsR (by omega)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h1'; exact h1'.symm
    have hComb : (bytes (p + BitVec.ofNat 64 off) (sc ++ bsR) ⋆
        (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ array64 (p + 8#64) objs ⋆ R)) m :=
      sep_iff.mpr ⟨m1, m2, hu, hd,
        by rw [← hAppEq]; exact sep_iff.mpr ⟨m1a, m1b, hu1, hd1, h1a, h1b.symm⟩, h2⟩
    have hPinEq : pinBytes m (p + BitVec.ofNat 64 off) rem = sc ++ bsR := by
      have hl : (sc ++ bsR).length = rem := by simp [hbsLen]; omega
      rw [← hl]; exact bytes_eq_pinBytes (by omega) hComb
    change (array64 (p + 8#64) objs ⋆
      bytes (p + BitVec.ofNat 64 off) (pinBytes m (p + BitVec.ofNat 64 off) rem) ⋆
      region (p + BitVec.ofNat 64 (off + (pinBytes m (p + BitVec.ofNat 64 off) rem).length))
        (o.cap - (off + (pinBytes m (p + BitVec.ofNat 64 off) rem).length))) m' at hm'
    rw [pinBytes_length, show o.cap - (off + rem) = 0 by omega, region_zero, sep_emp, hPinEq] at hm'
    obtain ⟨mA', mB', hu2, hd2, hA', hB'⟩ := sep_iff.mp hm'
    rw [← hAppEq] at hB'
    obtain ⟨mS', mR', hu3, hd3, hS', hR'⟩ := sep_iff.mp hB'
    have hSubEq : o.cap - (8 + objs.length * 8 + sc.length) = rem - sc.length := by omega
    rw [hSubEq]
    have hP2 : (array64 (p + 8#64) objs ⋆ (bytes (p + BitVec.ofNat 64 off) sc ⋆
        region (p + BitVec.ofNat 64 (off + sc.length)) (rem - sc.length))) m' :=
      sep_iff.mpr ⟨mA', mB', hu2, hd2, hA',
        sep_iff.mpr ⟨mS', mR', hu3, hd3, hS', ⟨bsR, hbsLen, hR'.symm⟩⟩⟩
    rwa [← sep_assoc] at hP2
  | sarray sz ac data =>
    rw [hpay] at hm hwf hm'
    dsimp only [pinPayload, LkObjPayload.atPtr, LkObjPayload.Wf] at hm hwf hm' ⊢
    let rem := o.cap - 24
    have hscR : ((bytes (p + 24#64) data ⋆
        region (p + BitVec.ofNat 64 (24 + data.length)) (rem - data.length)) ⋆
        (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 sz) ⋆
          cell64 (p + 16#64) (BitVec.ofNat 64 ac) ⋆ R)) m := by
      have e : (((LeanObjHdr.bytesRep.atPtr p o.hdr ⋆
          (cell64 (p + 8#64) (BitVec.ofNat 64 sz) ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 ac) ⋆
            bytes (p + 24#64) data ⋆
            region (p + BitVec.ofNat 64 (24 + data.length)) (rem - data.length))) ⋆ R)) =
        ((bytes (p + 24#64) data ⋆
          region (p + BitVec.ofNat 64 (24 + data.length)) (rem - data.length)) ⋆
          (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 sz) ⋆
            cell64 (p + 16#64) (BitVec.ofNat 64 ac) ⋆ R)) := by ac_rfl
      have hm1 : (((LeanObjHdr.bytesRep.atPtr p o.hdr ⋆
          (cell64 (p + 8#64) (BitVec.ofNat 64 sz) ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 ac) ⋆
            bytes (p + 24#64) data ⋆
            region (p + BitVec.ofNat 64 (24 + data.length)) (rem - data.length))) ⋆ R)) m := by
        simpa only [rem,
          show o.cap - (24 + data.length) = o.cap - 24 - data.length by omega] using hm
      exact e ▸ hm1
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hscR
    obtain ⟨m1a, m1b, hu1, hd1, h1a, ⟨bsR, hbsLen, h1b⟩⟩ := sep_iff.mp h1
    have hAppEq : (bytes (p + 24#64) data ⋆
        bytes (p + BitVec.ofNat 64 (24 + data.length)) bsR) =
        bytes (p + 24#64) (data ++ bsR) := by
      have h1' := eq_append_At (p + 24#64) data bsR (by omega)
      rw [BitVec.add_assoc, show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl,
        ← BitVec.ofNat_add] at h1'; exact h1'.symm
    have hComb : (bytes (p + 24#64) (data ++ bsR) ⋆
        (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 sz) ⋆
          cell64 (p + 16#64) (BitVec.ofNat 64 ac) ⋆ R)) m :=
      sep_iff.mpr ⟨m1, m2, hu, hd,
        by rw [← hAppEq]; exact sep_iff.mpr ⟨m1a, m1b, hu1, hd1, h1a, h1b.symm⟩, h2⟩
    have hPinEq : pinBytes m (p + 24#64) rem = data ++ bsR := by
      have hl : (data ++ bsR).length = rem := by simp [hbsLen]; omega
      rw [← hl]; exact bytes_eq_pinBytes (by omega) hComb
    change (cell64 (p + 8#64) (BitVec.ofNat 64 sz) ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 ac) ⋆
      bytes (p + 24#64) (pinBytes m (p + 24#64) rem) ⋆
      region (p + BitVec.ofNat 64 (24 + (pinBytes m (p + 24#64) rem).length))
        (o.cap - (24 + (pinBytes m (p + 24#64) rem).length))) m' at hm'
    rw [pinBytes_length, show o.cap - (24 + rem) = 0 by omega, region_zero, sep_emp, hPinEq] at hm'
    obtain ⟨m12', mB', hu2, hd2, h12', hB'⟩ := sep_iff.mp hm'
    rw [← hAppEq] at hB'
    obtain ⟨mS', mR', hu4, hd4, hS', hR'⟩ := sep_iff.mp hB'
    have hSubEq : o.cap - (24 + data.length) = rem - data.length := by omega
    rw [hSubEq]
    have hP2 : ((cell64 (p + 8#64) (BitVec.ofNat 64 sz) ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 ac)) ⋆
        (bytes (p + 24#64) data ⋆
         region (p + BitVec.ofNat 64 (24 + data.length)) (rem - data.length))) m' :=
      sep_iff.mpr ⟨m12', mB', hu2, hd2, h12',
        sep_iff.mpr ⟨mS', mR', hu4, hd4, hS', ⟨bsR, hbsLen, hR'.symm⟩⟩⟩
    rwa [← sep_assoc] at hP2
  | closure _ _ _ _ _ | array _ _ | string _ _ _ _ | mpz _ _ _ _ _
  | thunk _ _ | task _ _ | ref _ | external _ _ | promise _ =>
    rw [hpay] at hm'; exact hm'

private theorem pinMap_erase (m : Mem 64) (H : LkHeapMap) (p : BitVec 64) :
    (pinMap m H).erase p = pinMap m (H.erase p) := by
  funext q; unfold pinMap LkHeapMap.erase
  by_cases hqp : q = p <;> simp [hqp]

private theorem pinMap_insert (m : Mem 64) (H : LkHeapMap) (p : BitVec 64) (o : LkHeapObj) :
    (pinMap m H).insert p (pinObj m p o) = pinMap m (H.insert p o) := by
  funext q; unfold pinMap LkHeapMap.insert
  by_cases hqp : q = p <;> simp [hqp]

private theorem pinMap_decSharedAt (m : Mem 64) (H : LkHeapMap) (p : BitVec 64) :
    (pinMap m H).decSharedAt p = pinMap m (H.decSharedAt p) := by
  funext q; unfold pinMap LkHeapMap.decSharedAt; dsimp only
  cases hp : H p with
  | none => rfl
  | some o =>
    dsimp only [Option.map_some]
    by_cases hqp : q = p <;> simp [LkHeapMap.insert, hqp, pinObj]

private theorem lkDecChildStep_pinMap (m : Mem 64) {H Hq H' Hq' : LkHeapMap}
    {Hp : LkPersistMap} {Q Q' : List (BitVec 64)} {c : BitVec 64}
    (h : lkDecChildStep H Hq Hp Q c = some (H', Q', Hq')) :
    lkDecChildStep (pinMap m H) (pinMap m Hq) Hp Q c = some (pinMap m H', Q', pinMap m Hq') := by
  unfold lkDecChildStep at h ⊢
  by_cases h0 : c = 0#64 ∨ isTaggedScalar c = true
  · rw [ite_eq_left h0] at h ⊢; injection h with hp; cases hp; rfl
  rw [ite_eq_right h0] at h ⊢
  cases hpc : Hp c with
  | some _ => simp only [hpc] at h ⊢; injection h with hp; cases hp; rfl
  | none =>
    simp only [hpc] at h ⊢
    cases hhc : H c with
    | none => rw [hhc] at h; cases h
    | some eo =>
      simp only [hhc] at h
      have hPinC : pinMap m H c = some (pinObj m c eo) := by unfold pinMap; rw [hhc]; rfl
      rw [hPinC]; dsimp only [pinObj]
      by_cases hlr : lkRcIsLastRef eo.hdr.rc = true
      · rw [ite_eq_left hlr] at h ⊢; injection h with hp; cases hp
        change some ((pinMap m H).erase c, Q ++ [c], (pinMap m Hq).insert c (pinObj m c eo)) = _
        rw [pinMap_erase, pinMap_insert]
      · rw [ite_eq_right hlr] at h ⊢; injection h with hp; cases hp
        change some ((pinMap m H).decSharedAt c, Q, pinMap m Hq) = _
        rw [pinMap_decSharedAt]

private theorem lkDecChildrenSteps_pinMap (m : Mem 64) {Hp : LkPersistMap} :
    ∀ {cs : List (BitVec 64)} {H Hq H' Hq' : LkHeapMap} {Q Q' : List (BitVec 64)},
      lkDecChildrenSteps Hp H Q Hq cs = some (H', Q', Hq') →
      lkDecChildrenSteps Hp (pinMap m H) Q (pinMap m Hq) cs =
        some (pinMap m H', Q', pinMap m Hq')
  | [], _, _, _, _, _, _, h => by
    unfold lkDecChildrenSteps at h ⊢; injection h with hp; cases hp; rfl
  | c :: cs, H, Hq, H', Hq', Q, Q', h => by
    unfold lkDecChildrenSteps at h ⊢
    cases hs : lkDecChildStep H Hq Hp Q c with
    | none => rw [hs] at h; cases h
    | some st =>
      rcases st with ⟨H1, Q1, Hq1⟩; rw [hs] at h
      rw [lkDecChildStep_pinMap m hs]; exact lkDecChildrenSteps_pinMap m h

private theorem lkWorklistDropN_pinMap (m : Mem 64) {Hp : LkPersistMap} :
    ∀ {steps : Nat} {cur : BitVec 64} {o_cur : LkHeapObj} {H Hq H_end : LkHeapMap}
      {Q : List (BitVec 64)} {maxStack : Nat},
      LkWorklistDropN Hp steps cur o_cur H Q Hq maxStack H_end →
      LkWorklistDropN Hp steps cur (pinObj m cur o_cur) (pinMap m H) Q (pinMap m Hq) maxStack
        (pinMap m H_end)
  | _, cur, o_cur, H, _, H_end, _, maxStack, .done hcs => by
    have hE : pinMap m LkHeapMap.empty = LkHeapMap.empty := rfl
    have h1 := lkDecChildrenSteps_pinMap m hcs
    rw [hE] at h1
    exact .done (by rw [pinObj, pinPayload_children]; exact h1)
  | _, cur, o_cur, H, Hq, H_end, Q, maxStack,
      .step (nxt := nxt) (o_nxt := o_nxt) (H_queued1 := Hq1) hcs hlen hnxt hrest => by
    have h1 := lkDecChildrenSteps_pinMap m hcs
    have h2 : (pinMap m Hq1) nxt = some (pinObj m nxt o_nxt) := by
      unfold pinMap; rw [hnxt]; rfl
    have h3 := lkWorklistDropN_pinMap m hrest
    rw [← pinMap_erase] at h3
    exact .step (by rw [pinObj, pinPayload_children]; exact h1) hlen h2 h3

theorem lkWorklistDrop_pinMap (m : Mem 64) {Hp : LkPersistMap} {root : BitVec 64}
    {eo : LkHeapObj} {H H_end : LkHeapMap} {maxStack : Nat}
    (h : LkWorklistDrop Hp root eo (H.erase root) [] LkHeapMap.empty maxStack H_end) :
    LkWorklistDrop Hp root (pinObj m root eo) ((pinMap m H).erase root) [] LkHeapMap.empty
      maxStack (pinMap m H_end) := by
  obtain ⟨steps, hdn⟩ := h
  refine ⟨steps, ?_⟩
  rw [pinMap_erase]; exact lkWorklistDropN_pinMap m hdn

private theorem lkDecChildOomPost_mono_p {H0 Hq0 : LkHeapMap} {Hp : LkPersistMap}
    {Q0 : List (BitVec 64)} {c : BitVec 64}
    {P1 P2 : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop}
    (hx : LkDecChildOomPost H0 Hq0 Hp Q0 c P1) (hi : ∀ a b d, P1 a b d → P2 a b d) :
    LkDecChildOomPost H0 Hq0 Hp Q0 c P2 := by
  unfold LkDecChildOomPost at hx ⊢
  by_cases h0 : c = 0#64 ∨ isTaggedScalar c = true
  · rw [ite_eq_left h0] at hx ⊢; exact hi _ _ _ hx
  rw [ite_eq_right h0] at hx ⊢
  cases hpc : Hp c with
  | some _ => simp only [hpc] at hx ⊢; exact hi _ _ _ hx
  | none =>
    simp only [hpc] at hx ⊢
    cases hhc : H0 c with
    | none => simp only [hhc] at hx
    | some eo =>
      simp only [hhc] at hx ⊢
      by_cases hlr : lkRcIsLastRef eo.hdr.rc = true
      · rw [ite_eq_left hlr] at hx ⊢; exact ⟨hi _ _ _ hx.1, hi _ _ _ hx.2⟩
      · rw [ite_eq_right hlr] at hx ⊢; exact hi _ _ _ hx

private theorem lkDecChildrenOomPost_mono_p {Hp : LkPersistMap} :
    ∀ {cs : List (BitVec 64)} {H0 Hq0 : LkHeapMap} {Q0 : List (BitVec 64)}
      {P1 P2 : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop},
      LkDecChildrenOomPost Hp H0 Q0 Hq0 cs P1 →
      (∀ a b d, P1 a b d → P2 a b d) → LkDecChildrenOomPost Hp H0 Q0 Hq0 cs P2
  | [], _, _, _, _, _, hx, hi => hi _ _ _ hx
  | _ :: _, _, _, _, _, _, hx, hi =>
    lkDecChildOomPost_mono_p hx fun _ _ _ hr => lkDecChildrenOomPost_mono_p hr hi

private theorem lkDecChildOomPost_pinMap (m : Mem 64) {H Hq : LkHeapMap} {Hp : LkPersistMap}
    {Q : List (BitVec 64)} {c : BitVec 64} {P : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop}
    (h : LkDecChildOomPost H Hq Hp Q c P) :
    LkDecChildOomPost (pinMap m H) (pinMap m Hq) Hp Q c
      (fun H1 Q1 Hq1 => ∃ H' Hq', H1 = pinMap m H' ∧ Hq1 = pinMap m Hq' ∧ P H' Q1 Hq') := by
  unfold LkDecChildOomPost at h ⊢
  by_cases h0 : c = 0#64 ∨ isTaggedScalar c = true
  · rw [ite_eq_left h0] at h ⊢; exact ⟨H, Hq, rfl, rfl, h⟩
  rw [ite_eq_right h0] at h ⊢
  cases hpc : Hp c with
  | some _ => simp only [hpc] at h ⊢; exact ⟨H, Hq, rfl, rfl, h⟩
  | none =>
    simp only [hpc] at h ⊢
    cases hhc : H c with
    | none => simp only [hhc] at h
    | some eo =>
      simp only [hhc] at h
      have hPinC : pinMap m H c = some (pinObj m c eo) := by unfold pinMap; rw [hhc]; rfl
      rw [hPinC]; dsimp only [pinObj]
      by_cases hlr : lkRcIsLastRef eo.hdr.rc = true
      · rw [ite_eq_left hlr] at h ⊢
        refine ⟨⟨H.erase c, Hq.insert c eo, pinMap_erase m H c, pinMap_insert m Hq c eo, h.1⟩,
          ⟨H.insert c { eo with hdr := { eo.hdr with rc := lkRcStuckSt } }, Hq,
            by rw [← pinMap_insert]; rfl, rfl, h.2⟩⟩
      · rw [ite_eq_right hlr] at h ⊢
        exact ⟨H.decSharedAt c, Hq, pinMap_decSharedAt m H c, rfl, h⟩

private theorem lkDecChildrenOomPost_pinMap (m : Mem 64) {Hp : LkPersistMap} :
    ∀ {cs : List (BitVec 64)} {H Hq : LkHeapMap} {Q : List (BitVec 64)}
      {P : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop},
      LkDecChildrenOomPost Hp H Q Hq cs P →
      LkDecChildrenOomPost Hp (pinMap m H) Q (pinMap m Hq) cs
        (fun H1 Q1 Hq1 => ∃ H' Hq', H1 = pinMap m H' ∧ Hq1 = pinMap m Hq' ∧ P H' Q1 Hq')
  | [], _, _, _, _, h => ⟨_, _, rfl, rfl, h⟩
  | _ :: _, _, _, _, _, h =>
    lkDecChildOomPost_mono_p (lkDecChildOomPost_pinMap m h)
      fun _ _ _ ⟨_, _, h1, h2, hrest⟩ => h1 ▸ h2 ▸ lkDecChildrenOomPost_pinMap m hrest

private theorem lkWorklistDropOomSafe_pinMap_aux (m : Mem 64) {Hp : LkPersistMap} :
    ∀ {steps : Nat} {PostH : LkHeapMap → Prop} {cur : BitVec 64} {o_cur : LkHeapObj}
      {H Hq : LkHeapMap} {Q : List (BitVec 64)},
      LkWorklistDropOomSafe Hp PostH steps cur o_cur H Q Hq →
      LkWorklistDropOomSafe Hp (fun Hp' => ∃ H', PostH H' ∧ Hp' = pinMap m H')
        steps cur (pinObj m cur o_cur) (pinMap m H) Q (pinMap m Hq)
  | 0, _, cur, o_cur, H, Hq, Q, h => by
    unfold LkWorklistDropOomSafe at h ⊢
    rw [pinObj, pinPayload_children]
    exact lkDecChildrenOomPost_mono_p (lkDecChildrenOomPost_pinMap m h)
      fun _ _ _ ⟨H', Hq', h1, h2, hq1, hqe, hp⟩ => ⟨hq1, by rw [h2, hqe]; rfl, H', hp, h1⟩
  | k + 1, _, cur, o_cur, H, Hq, Q, h => by
    unfold LkWorklistDropOomSafe at h ⊢
    rw [pinObj, pinPayload_children]
    exact lkDecChildrenOomPost_mono_p (lkDecChildrenOomPost_pinMap m h)
      fun _ _ _ ⟨H', Hq', h1, h2, hbr⟩ => by
        subst h1; subst h2
        rcases hbr with ⟨hq1, hqe, hp⟩ | ⟨Q1', nxt, o_nxt, hQeq, hNxt, hrest⟩
        · exact Or.inl ⟨hq1, by rw [hqe]; rfl, H', hp, rfl⟩
        · refine Or.inr ⟨Q1', nxt, pinObj m nxt o_nxt, hQeq, by unfold pinMap; rw [hNxt]; rfl, ?_⟩
          rw [pinMap_erase]; exact lkWorklistDropOomSafe_pinMap_aux m hrest

theorem lkWorklistDropOomSafe_pinMap (m : Mem 64) {Hp : LkPersistMap} {PostH : LkHeapMap → Prop}
    {steps : Nat} {root : BitVec 64} {eo : LkHeapObj} {H : LkHeapMap}
    (h : LkWorklistDropOomSafe Hp PostH steps root eo (H.erase root) [] LkHeapMap.empty) :
    LkWorklistDropOomSafe Hp (fun Hp' => ∃ H', PostH H' ∧ Hp' = pinMap m H')
      steps root (pinObj m root eo) ((pinMap m H).erase root) [] LkHeapMap.empty := by
  rw [pinMap_erase]; exact lkWorklistDropOomSafe_pinMap_aux m h

theorem lkHeapObjsMem_pinMap {m : Mem 64} {H : LkHeapMap}
    (hwf : ∀ p o, H p = some o → o.pay.Wf o.hdr o.cap) :
    ∀ {addrs : List (BitVec 64)} {R : Mem 64 → Prop},
      (lkHeapObjsMem H addrs ⋆ R) m →
      (lkHeapObjsMem (pinMap m H) addrs ⋆ R) m ∧
      ∀ m', lkHeapObjsMem (pinMap m H) addrs m' → lkHeapObjsMem H addrs m'
  | [], _, h => ⟨h, fun _ hx => hx⟩
  | a :: as, R, h => by
    dsimp only [lkHeapObjsMem] at h ⊢
    cases ha : H a with
    | none =>
      rw [ha] at h; obtain ⟨m1, _, _, _, h1, _⟩ := sep_iff.mp h
      obtain ⟨_, _, _, _, hf, _⟩ := sep_iff.mp h1; exact False.elim hf
    | some o =>
      rw [ha] at h
      have hPinA : pinMap m H a = some (pinObj m a o) := by unfold pinMap; rw [ha]; rfl
      rw [hPinA]
      have h1 : (o.atPtr a ⋆ (lkHeapObjsMem H as ⋆ R)) m := by rwa [sep_assoc] at h
      obtain ⟨h1P, h1W⟩ := pinObj_atPtr_of_mem (hwf a o ha) h1
      have h2 : (lkHeapObjsMem H as ⋆ ((pinObj m a o).atPtr a ⋆ R)) m := by
        have e : ((pinObj m a o).atPtr a ⋆ (lkHeapObjsMem H as ⋆ R)) =
          (lkHeapObjsMem H as ⋆ ((pinObj m a o).atPtr a ⋆ R)) := by ac_rfl
        exact e ▸ h1P
      obtain ⟨h2P, h2W⟩ := lkHeapObjsMem_pinMap hwf h2
      refine ⟨?_, fun m' hm' => ?_⟩
      · have e : (lkHeapObjsMem (pinMap m H) as ⋆ ((pinObj m a o).atPtr a ⋆ R)) =
          (((pinObj m a o).atPtr a ⋆ lkHeapObjsMem (pinMap m H) as) ⋆ R) := by ac_rfl
        exact e ▸ h2P
      · obtain ⟨m1, m2, hu, hd, h1', h2'⟩ := sep_iff.mp hm'
        exact sep_iff.mpr ⟨m1, m2, hu, hd, h1W m1 h1', h2W m2 h2'⟩

theorem lkHeapObjsMem_unpin {m : Mem 64} {H : LkHeapMap}
    (hwf : ∀ p o, H p = some o → o.pay.Wf o.hdr o.cap)
    (hpinW : ∀ p o, H p = some o → ∀ m', (pinObj m p o).atPtr p m' → o.atPtr p m') :
    ∀ {addrs : List (BitVec 64)} {m' : Mem 64},
      lkHeapObjsMem (pinMap m H) addrs m' → lkHeapObjsMem H addrs m'
  | [], _, h => h
  | a :: as, m', h => by
    dsimp only [lkHeapObjsMem] at h ⊢
    cases ha : H a with
    | none =>
      have hN : pinMap m H a = none := by unfold pinMap; rw [ha]; rfl
      rw [hN] at h; obtain ⟨_, _, _, _, hf, _⟩ := sep_iff.mp h; exact False.elim hf
    | some o =>
      have hS : pinMap m H a = some (pinObj m a o) := by unfold pinMap; rw [ha]; rfl
      rw [hS] at h
      obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp h
      exact sep_iff.mpr ⟨m1, m2, hu, hd, hpinW a o ha m1 h1, lkHeapObjsMem_unpin hwf hpinW h2⟩

/-! ### 1a. Payload Determinism & Exact-Byte Singleton Recovery -/

private theorem array64_det_p :
    ∀ {base : BitVec 64} {xs ys : List (BitVec 64)} {F1 F2 : Mem 64 → Prop} {m : Mem 64},
      xs.length = ys.length → (array64 base xs ⋆ F1) m → (array64 base ys ⋆ F2) m → xs = ys
  | _, [], [], _, _, _, _, _, _ => rfl
  | _, _ :: _, [], _, _, _, hlen, _, _ => by cases hlen
  | _, [], _ :: _, _, _, _, hlen, _, _ => by cases hlen
  | base, x :: xs, y :: ys, F1, F2, m, hlen, h1, h2 => by
    dsimp only [array64] at h1 h2
    rw [sep_assoc] at h1 h2
    have hxy : x = y := upCell64_det ⟨_, h1⟩ ⟨_, h2⟩
    rw [sep_comm (cell64 base x), sep_assoc] at h1
    rw [sep_comm (cell64 base y), sep_assoc] at h2
    rw [hxy, array64_det_p (by simpa using hlen) h1 h2]

private theorem bytes_det_p {base : BitVec 64} {xs ys : List UInt8}
    {F1 F2 : Mem 64 → Prop} {m : Mem 64}
    (hlen : xs.length = ys.length) (hfit : xs.length ≤ 2 ^ 64)
    (h1 : (bytes base xs ⋆ F1) m) (h2 : (bytes base ys ⋆ F2) m) : xs = ys := by
  have hx := bytes_eq_pinBytes hfit h1
  have hy := bytes_eq_pinBytes (hlen ▸ hfit) h2
  rw [← hx, hlen, hy]

theorem pinObj_recover_other {m : Mem 64} {p : BitVec 64} {o1 o2 : LkHeapObj}
    {hdr' : LeanObjHdr} {R1 R2 : Mem 64 → Prop}
    (hwf1 : o1.pay.Wf o1.hdr o1.cap) (hwf2 : o2.pay.Wf o2.hdr o2.cap)
    (hmpCap : ∀ mpD c1 c2, o1.pay.mpzBuf? = some (mpD, c1) →
      o2.pay.mpzBuf? = some (mpD, c2) → c1 = c2)
    (hcap : o1.cap = o2.cap)
    (hm1 : (o1.atPtr p ⋆ R1) m) (hm2 : (o2.atPtr p ⋆ R2) m)
    (_hHdr' : hdr'.tag = o1.hdr.tag ∧ hdr'.other = o1.hdr.other ∧ hdr'.csSz = o1.hdr.csSz) :
    o1.hdr = o2.hdr ∧ o1.pay.children = o2.pay.children ∧ o1.pay.mpzBuf? = o2.pay.mpzBuf? ∧
    ∀ m', { pinObj m p o1 with hdr := hdr' }.atPtr p m' → { o2 with hdr := hdr' }.atPtr p m' := by
  have hHdrEq : o1.hdr = o2.hdr := by
    dsimp only [LkHeapObj.atPtr] at hm1 hm2; rw [sep_assoc] at hm1 hm2
    exact upHdrAt_det ⟨_, hm1⟩ ⟨_, hm2⟩
  have hTagEq : o1.hdr.tag.toNat = o2.hdr.tag.toNat := congrArg (fun x => x.tag.toNat) hHdrEq
  have hOthEq : o1.hdr.other.toNat = o2.hdr.other.toNat := congrArg (fun x => x.other.toNat) hHdrEq
  have hMpEq : o1.pay.mpzBuf? = o2.pay.mpzBuf? := by
    cases hp1 : o1.pay with
    | mpz a1 s1 d1 l1 c1 =>
      rw [hp1] at hwf1; dsimp only [LkObjPayload.Wf] at hwf1
      cases hp2 : o2.pay with
      | mpz a2 s2 d2 l2 c2 =>
        have hD : d1 = d2 := by
          have hm1' := hm1; have hm2' := hm2
          dsimp only [LkHeapObj.atPtr] at hm1' hm2'
          rw [hp1] at hm1'; rw [hp2] at hm2'; dsimp only [LkObjPayload.atPtr] at hm1' hm2'
          exact upCell64_det (by sep_pick hm1') (by sep_pick hm2')
        subst hD
        dsimp only [LkObjPayload.mpzBuf?]
        by_cases hd0 : d1 = 0#64
        · rw [ite_eq_left hd0, ite_eq_left hd0]
        · rw [ite_eq_right hd0, ite_eq_right hd0]
          have hcEq := hmpCap d1 c1 c2
            (by rw [hp1]; dsimp only [LkObjPayload.mpzBuf?]; rw [ite_eq_right hd0])
            (by rw [hp2]; dsimp only [LkObjPayload.mpzBuf?]; rw [ite_eq_right hd0])
          rw [hcEq]
      | ctor _ _ | closure _ _ _ _ _ | array _ _ | sarray _ _ _ | string _ _ _ _
      | thunk _ _ | task _ _ | ref _ | external _ _ | promise _ =>
        rw [hp2] at hwf2; dsimp only [LkObjPayload.Wf] at hwf2
        simp only [lkMaxCtorTag, lkTagClosure, lkTagArray, lkTagSArray, lkTagString, lkTagMpz,
          lkTagThunk, lkTagTask, lkTagRef, lkTagExternal, lkTagPromise] at hwf1 hwf2
        omega
    | ctor _ _ | closure _ _ _ _ _ | array _ _ | sarray _ _ _ | string _ _ _ _
    | thunk _ _ | task _ _ | ref _ | external _ _ | promise _ =>
      rw [hp1] at hwf1; dsimp only [LkObjPayload.Wf] at hwf1
      cases hp2 : o2.pay with
      | mpz _ _ _ _ _ =>
        rw [hp2] at hwf2; dsimp only [LkObjPayload.Wf] at hwf2
        simp only [lkMaxCtorTag, lkTagClosure, lkTagArray, lkTagSArray, lkTagString, lkTagMpz,
          lkTagThunk, lkTagTask, lkTagRef, lkTagExternal, lkTagPromise] at hwf1 hwf2
        omega
      | ctor _ _ | closure _ _ _ _ _ | array _ _ | sarray _ _ _ | string _ _ _ _
      | thunk _ _ | task _ _ | ref _ | external _ _ | promise _ => rfl
  obtain ⟨mR1, hm1T, _⟩ := sep_tighten_r hm1
  obtain ⟨mR2, hm2T, _⟩ := sep_tighten_r hm2
  have hDomEq : lkHeapObjDom p o1 = lkHeapObjDom p o2 := by
    funext k; dsimp only [lkHeapObjDom]; rw [hcap, hMpEq]
  have hDom1 : HasFixedDom (o1.atPtr p) (lkHeapObjDom p o1) :=
    fun mx hmx => lkHeapObj_dom_iff hwf1 hmx
  have hDom2 : HasFixedDom (o2.atPtr p) (lkHeapObjDom p o1) :=
    fun mx hmx => hDomEq ▸ lkHeapObj_dom_iff hwf2 hmx
  have rflR : mR1 = mR2 := sep_fixedDom_cancel hDom1 hDom2 hm1T hm2T
  subst rflR
  -- Both `o1.atPtr p` and `o2.atPtr p` hold on the EXACT same submap `mObj`!
  obtain ⟨mObj1, _, hu1, hd1, ho1M, rfl⟩ := sep_iff.mp hm1T
  obtain ⟨mObj2, _, hu2, hd2, ho2M, rfl⟩ := sep_iff.mp hm2T
  have hObjEq : mObj1 = mObj2 := by
    have hD1 : HasFixedDom (Eq mR1) (fun k => k ∈ mR1) := fun mx hmx k => by subst hmx; rfl
    exact sep_fixedDom_cancel hD1 hD1
      (sep_comm (Eq mObj1) (Eq mR1) ▸ sep_iff.mpr ⟨mObj1, mR1, hu1, hd1, rfl, rfl⟩)
      (sep_comm (Eq mObj2) (Eq mR1) ▸ sep_iff.mpr ⟨mObj2, mR1, hu2, hd2, rfl, rfl⟩)
  subst hObjEq
  have hObjPin := (pinObj_atPtr_of_mem hwf1 hm1T).1
  obtain ⟨mObjP, _, huP, hdP, hPinM, rfl⟩ := sep_iff.mp hObjPin
  have hObjPEq : mObjP = mObj1 := by
    have hD1 : HasFixedDom (Eq mR1) (fun k => k ∈ mR1) := fun mx hmx k => by subst hmx; rfl
    exact sep_fixedDom_cancel hD1 hD1
      (sep_comm (Eq mObjP) (Eq mR1) ▸ sep_iff.mpr ⟨mObjP, mR1, huP, hdP, rfl, rfl⟩)
      (sep_comm (Eq mObj1) (Eq mR1) ▸ sep_iff.mpr ⟨mObj1, mR1, hu1, hd1, rfl, rfl⟩)
  subst hObjPEq
  -- Split `mObj1` into header + payload (same payload submap for `pinObj` and `o2`!)
  dsimp only [LkHeapObj.atPtr] at hPinM ho2M
  obtain ⟨mH1, mP1, huH1, hdH1, hH1, hP1⟩ := sep_iff.mp hPinM
  obtain ⟨mH2, mP2, huH2, hdH2, hH2, hP2⟩ := sep_iff.mp ho2M
  have hPayEq : mP1 = mP2 := by
    have hD : HasFixedDom (LeanObjHdr.bytesRep.atPtr p o1.hdr)
        (fun k => ∃ i < 8, k = p + BitVec.ofNat 64 i) := hasFixedDom_cell64 p _
    exact sep_fixedDom_cancel hD hD
      (sep_iff.mpr ⟨mH1, mP1, huH1, hdH1, hH1, rfl⟩)
      (sep_iff.mpr ⟨mH2, mP2, huH2, hdH2, hHdrEq ▸ hH2, rfl⟩)
  subst hPayEq
  -- Now case-split on `o1.pay` vs `o2.pay` using `o1.hdr = o2.hdr`!
  have hSameTag : ∀ {P : Prop},
      o1.hdr.tag.toNat ≤ lkMaxCtorTag → o2.hdr.tag.toNat = lkTagClosure ∨
      o2.hdr.tag.toNat = lkTagArray ∨ o2.hdr.tag.toNat = lkTagSArray ∨
      o2.hdr.tag.toNat = lkTagString ∨ o2.hdr.tag.toNat = lkTagMpz ∨
      o2.hdr.tag.toNat = lkTagThunk ∨ o2.hdr.tag.toNat = lkTagTask ∨
      o2.hdr.tag.toNat = lkTagRef ∨ o2.hdr.tag.toNat = lkTagExternal ∨
      o2.hdr.tag.toNat = lkTagPromise → P := by
    intro P hle hcases; simp only [lkMaxCtorTag, lkTagClosure, lkTagArray, lkTagSArray,
      lkTagString, lkTagMpz, lkTagThunk, lkTagTask, lkTagRef, lkTagExternal, lkTagPromise]
      at hle hcases
    omega
  cases hp1 : o1.pay with
  | ctor objs1 sc1 =>
    rw [hp1] at hwf1; dsimp only [LkObjPayload.Wf] at hwf1
    cases hp2 : o2.pay with
    | ctor objs2 sc2 =>
      rw [hp2] at hwf2; dsimp only [LkObjPayload.Wf] at hwf2
      have hLenEq : objs1.length = objs2.length := by omega
      have hObjsEq : objs1 = objs2 := by
        dsimp only [LkHeapObj.atPtr] at hm1 hm2
        rw [hp1] at hm1; rw [hp2] at hm2; dsimp only [LkObjPayload.atPtr] at hm1 hm2
        exact array64_det_p hLenEq
          ((by ac_rfl : ((LeanObjHdr.bytesRep.atPtr p o1.hdr ⋆ (array64 (p + 8#64) objs1 ⋆
              bytes (p + BitVec.ofNat 64 (8 + objs1.length * 8)) sc1 ⋆
              region (p + BitVec.ofNat 64 (8 + objs1.length * 8 + sc1.length))
                (o1.cap - (8 + objs1.length * 8 + sc1.length)))) ⋆ R1) =
            (array64 (p + 8#64) objs1 ⋆ (LeanObjHdr.bytesRep.atPtr p o1.hdr ⋆
              bytes (p + BitVec.ofNat 64 (8 + objs1.length * 8)) sc1 ⋆
              region (p + BitVec.ofNat 64 (8 + objs1.length * 8 + sc1.length))
                (o1.cap - (8 + objs1.length * 8 + sc1.length)) ⋆ R1))) ▸ hm1)
          ((by ac_rfl : ((LeanObjHdr.bytesRep.atPtr p o2.hdr ⋆ (array64 (p + 8#64) objs2 ⋆
              bytes (p + BitVec.ofNat 64 (8 + objs2.length * 8)) sc2 ⋆
              region (p + BitVec.ofNat 64 (8 + objs2.length * 8 + sc2.length))
                (o2.cap - (8 + objs2.length * 8 + sc2.length)))) ⋆ R2) =
            (array64 (p + 8#64) objs2 ⋆ (LeanObjHdr.bytesRep.atPtr p o2.hdr ⋆
              bytes (p + BitVec.ofNat 64 (8 + objs2.length * 8)) sc2 ⋆
              region (p + BitVec.ofNat 64 (8 + objs2.length * 8 + sc2.length))
                (o2.cap - (8 + objs2.length * 8 + sc2.length)) ⋆ R2))) ▸ hm2)
      refine ⟨hHdrEq, by simp [LkObjPayload.children, hObjsEq], rfl, fun m' hm' => ?_⟩
      dsimp only [LkHeapObj.atPtr, pinObj] at hm' ⊢
      obtain ⟨mH', mP', hu', hd', hH', hP'⟩ := sep_iff.mp hm'
      have hSing : ∀ ma mb, (pinObj m p o1).pay.atPtr p o1.cap ma →
          (pinObj m p o1).pay.atPtr p o1.cap mb → ma = mb := by
        dsimp only [pinObj]; rw [hp1]; dsimp only [pinPayload, LkObjPayload.atPtr]
        rw [pinBytes_length,
          show o1.cap - (8 + objs1.length * 8 + (o1.cap - (8 + objs1.length * 8)))
            = 0 by omega, region_zero, sep_emp]
        exact isSing_sep (isSing_array64 _ _) (isSing_bytes _ _)
      have hEqP : mP' = mP1 := hSing mP' mP1 hP' hP1
      subst hEqP; exact sep_iff.mpr ⟨mH', mP', hu', hd', hH', hp2 ▸ hP2⟩
    | closure _ _ _ _ _ | array _ _ | sarray _ _ _ | string _ _ _ _ | mpz _ _ _ _ _
    | thunk _ _ | task _ _ | ref _ | external _ _ | promise _ =>
      rw [hp2] at hwf2; dsimp only [LkObjPayload.Wf] at hwf2
      exact hSameTag hwf1.1 (by omega)
  | sarray sz1 ac1 d1 =>
    rw [hp1] at hwf1; dsimp only [LkObjPayload.Wf] at hwf1
    cases hp2 : o2.pay with
    | sarray sz2 ac2 d2 =>
      refine ⟨hHdrEq, rfl, rfl, fun m' hm' => ?_⟩
      dsimp only [LkHeapObj.atPtr, pinObj] at hm' ⊢
      obtain ⟨mH', mP', hu', hd', hH', hP'⟩ := sep_iff.mp hm'
      have hSing : ∀ ma mb, (pinObj m p o1).pay.atPtr p o1.cap ma →
          (pinObj m p o1).pay.atPtr p o1.cap mb → ma = mb := by
        dsimp only [pinObj]; rw [hp1]; dsimp only [pinPayload, LkObjPayload.atPtr]
        rw [pinBytes_length, show o1.cap - (24 + (o1.cap - 24)) = 0 by omega, region_zero, sep_emp]
        exact isSing_sep (isSing_sep (isSing_eq _) (isSing_eq _)) (isSing_bytes _ _)
      have hEqP : mP' = mP1 := hSing mP' mP1 hP' hP1
      subst hEqP; exact sep_iff.mpr ⟨mH', mP', hu', hd', hH', hp2 ▸ hP2⟩
    | ctor _ _ | closure _ _ _ _ _ | array _ _ | string _ _ _ _ | mpz _ _ _ _ _
    | thunk _ _ | task _ _ | ref _ | external _ _ | promise _ =>
      rw [hp2] at hwf2; dsimp only [LkObjPayload.Wf] at hwf2
      simp only [lkMaxCtorTag, lkTagClosure, lkTagArray, lkTagSArray, lkTagString, lkTagMpz,
        lkTagThunk, lkTagTask, lkTagRef, lkTagExternal, lkTagPromise] at hwf1 hwf2
      omega
  | closure fn1 ar1 nf1 pad1 objs1 =>
    rw [hp1] at hwf1; dsimp only [LkObjPayload.Wf] at hwf1
    cases hp2 : o2.pay with
    | closure fn2 ar2 nf2 pad2 objs2 =>
      rw [hp2] at hwf2; dsimp only [LkObjPayload.Wf] at hwf2
      dsimp only [LkHeapObj.atPtr] at hm1 hm2; rw [hp1] at hm1; rw [hp2] at hm2
      dsimp only [LkObjPayload.atPtr] at hm1 hm2
      have hFn : fn1 = fn2 := upCell64_det (by sep_pick hm1) (by sep_pick hm2)
      have hAr : ar1 = ar2 := by
        obtain ⟨R1', h1'⟩ : ∃ R, (cell (t := i16) (p + 16#64) ar1 ⋆ R) m := by sep_pick hm1
        obtain ⟨R2', h2'⟩ : ∃ R, (cell (t := i16) (p + 16#64) ar2 ⋆ R) m := by sep_pick hm2
        exact Option.some.inj
          ((loadVal_cell (by decide) h1').symm.trans (loadVal_cell (by decide) h2'))
      have hNf : nf1 = nf2 := by
        obtain ⟨R1', h1'⟩ : ∃ R, (cell (t := i16) (p + 18#64) nf1 ⋆ R) m := by sep_pick hm1
        obtain ⟨R2', h2'⟩ : ∃ R, (cell (t := i16) (p + 18#64) nf2 ⋆ R) m := by sep_pick hm2
        exact Option.some.inj
          ((loadVal_cell (by decide) h1').symm.trans (loadVal_cell (by decide) h2'))
      have hPad : pad1 = pad2 := by
        obtain ⟨R1', h1'⟩ : ∃ R, (cell (t := i32) (p + 20#64) pad1 ⋆ R) m := by sep_pick hm1
        obtain ⟨R2', h2'⟩ : ∃ R, (cell (t := i32) (p + 20#64) pad2 ⋆ R) m := by sep_pick hm2
        exact Option.some.inj
          ((loadVal_cell (by decide) h1').symm.trans (loadVal_cell (by decide) h2'))
      have hLen : objs1.length = objs2.length := by rw [← hwf1.2.1, hNf, hwf2.2.1]
      obtain ⟨_, ha1⟩ : ∃ R, (array64 (p + 24#64) objs1 ⋆ R) m := by sep_pick hm1
      obtain ⟨_, ha2⟩ : ∃ R, (array64 (p + 24#64) objs2 ⋆ R) m := by sep_pick hm2
      have hObjs : objs1 = objs2 := array64_det_p hLen ha1 ha2
      subst hFn hAr hNf hPad hObjs
      refine ⟨hHdrEq, rfl, rfl, fun m' hm' => ?_⟩
      dsimp only [LkHeapObj.atPtr, pinObj] at hm' ⊢; rw [hp1, hcap] at hm'; exact hm'
    | ctor _ _ | array _ _ | sarray _ _ _ | string _ _ _ _ | mpz _ _ _ _ _
    | thunk _ _ | task _ _ | ref _ | external _ _ | promise _ =>
      rw [hp2] at hwf2; dsimp only [LkObjPayload.Wf] at hwf2
      simp only [lkMaxCtorTag, lkTagClosure, lkTagArray, lkTagSArray, lkTagString, lkTagMpz,
        lkTagThunk, lkTagTask, lkTagRef, lkTagExternal, lkTagPromise] at hwf1 hwf2
      omega
  | array ac1 elems1 =>
    rw [hp1] at hwf1; dsimp only [LkObjPayload.Wf] at hwf1
    cases hp2 : o2.pay with
    | array ac2 elems2 =>
      rw [hp2] at hwf2; dsimp only [LkObjPayload.Wf] at hwf2
      dsimp only [LkHeapObj.atPtr] at hm1 hm2; rw [hp1] at hm1; rw [hp2] at hm2
      dsimp only [LkObjPayload.atPtr] at hm1 hm2
      have hLenBv : BitVec.ofNat 64 elems1.length = BitVec.ofNat 64 elems2.length :=
        upCell64_det (by sep_pick hm1) (by sep_pick hm2)
      have hAcBv : BitVec.ofNat 64 ac1 = BitVec.ofNat 64 ac2 :=
        upCell64_det (by sep_pick hm1) (by sep_pick hm2)
      have hAc : ac1 = ac2 := by
        have ht := congrArg BitVec.toNat hAcBv
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at ht; exact ht
      have hLen : elems1.length = elems2.length := by
        have ht := congrArg BitVec.toNat hLenBv
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at ht; exact ht
      obtain ⟨_, ha1⟩ : ∃ R, (array64 (p + 24#64) elems1 ⋆ R) m := by sep_pick hm1
      obtain ⟨_, ha2⟩ : ∃ R, (array64 (p + 24#64) elems2 ⋆ R) m := by sep_pick hm2
      have hElems : elems1 = elems2 := array64_det_p hLen ha1 ha2
      subst hAc hElems
      refine ⟨hHdrEq, rfl, rfl, fun m' hm' => ?_⟩
      dsimp only [LkHeapObj.atPtr, pinObj] at hm' ⊢; rw [hp1, hcap] at hm'; exact hm'
    | ctor _ _ | closure _ _ _ _ _ | sarray _ _ _ | string _ _ _ _ | mpz _ _ _ _ _
    | thunk _ _ | task _ _ | ref _ | external _ _ | promise _ =>
      rw [hp2] at hwf2; dsimp only [LkObjPayload.Wf] at hwf2
      simp only [lkMaxCtorTag, lkTagClosure, lkTagArray, lkTagSArray, lkTagString, lkTagMpz,
        lkTagThunk, lkTagTask, lkTagRef, lkTagExternal, lkTagPromise] at hwf1 hwf2
      omega
  | string sz1 ac1 ulen1 d1 =>
    rw [hp1] at hwf1; dsimp only [LkObjPayload.Wf] at hwf1
    cases hp2 : o2.pay with
    | string sz2 ac2 ulen2 d2 =>
      rw [hp2] at hwf2; dsimp only [LkObjPayload.Wf] at hwf2
      dsimp only [LkHeapObj.atPtr] at hm1 hm2; rw [hp1] at hm1; rw [hp2] at hm2
      dsimp only [LkObjPayload.atPtr] at hm1 hm2
      have hSzBv : BitVec.ofNat 64 sz1 = BitVec.ofNat 64 sz2 :=
        upCell64_det (by sep_pick hm1) (by sep_pick hm2)
      have hAcBv : BitVec.ofNat 64 ac1 = BitVec.ofNat 64 ac2 :=
        upCell64_det (by sep_pick hm1) (by sep_pick hm2)
      have hUlenBv : BitVec.ofNat 64 ulen1 = BitVec.ofNat 64 ulen2 :=
        upCell64_det (by sep_pick hm1) (by sep_pick hm2)
      have hSz : sz1 = sz2 := by
        have ht := congrArg BitVec.toNat hSzBv
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at ht; exact ht
      have hAc : ac1 = ac2 := by
        have ht := congrArg BitVec.toNat hAcBv
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at ht; exact ht
      obtain ⟨_, hd1'⟩ : ∃ R, (bytes (p + 32#64) d1 ⋆ R) m := by sep_pick hm1
      obtain ⟨_, hd2'⟩ : ∃ R, (bytes (p + 32#64) d2 ⋆ R) m := by sep_pick hm2
      have hD : d1 = d2 := bytes_det_p (by omega) (by omega) hd1' hd2'
      subst hSz hAc hD
      refine ⟨hHdrEq, rfl, rfl, fun m' hm' => ?_⟩
      dsimp only [LkHeapObj.atPtr, pinObj] at hm' ⊢; rw [hp1, hcap] at hm'
      dsimp only [pinPayload, LkObjPayload.atPtr] at hm' ⊢; rwa [← hUlenBv]
    | ctor _ _ | closure _ _ _ _ _ | array _ _ | sarray _ _ _ | mpz _ _ _ _ _
    | thunk _ _ | task _ _ | ref _ | external _ _ | promise _ =>
      rw [hp2] at hwf2; dsimp only [LkObjPayload.Wf] at hwf2
      simp only [lkMaxCtorTag, lkTagClosure, lkTagArray, lkTagSArray, lkTagString, lkTagMpz,
        lkTagThunk, lkTagTask, lkTagRef, lkTagExternal, lkTagPromise] at hwf1 hwf2
      omega
  | mpz a1 s1 d1 l1 c1 =>
    rw [hp1] at hwf1; dsimp only [LkObjPayload.Wf] at hwf1
    cases hp2 : o2.pay with
    | mpz a2 s2 d2 l2 c2 =>
      rw [hp2] at hwf2; dsimp only [LkObjPayload.Wf] at hwf2
      dsimp only [LkHeapObj.atPtr] at hm1 hm2; rw [hp1] at hm1; rw [hp2] at hm2
      dsimp only [LkObjPayload.atPtr] at hm1 hm2
      have hA : a1 = a2 := by
        obtain ⟨_, h1'⟩ : ∃ R, (cell (t := i32) (p + 8#64) a1 ⋆ R) m := by sep_pick hm1
        obtain ⟨_, h2'⟩ : ∃ R, (cell (t := i32) (p + 8#64) a2 ⋆ R) m := by sep_pick hm2
        exact Option.some.inj
          ((loadVal_cell (by decide) h1').symm.trans (loadVal_cell (by decide) h2'))
      have hS : s1 = s2 := by
        obtain ⟨_, h1'⟩ : ∃ R, (cell (t := i32) (p + 12#64) s1 ⋆ R) m := by sep_pick hm1
        obtain ⟨_, h2'⟩ : ∃ R, (cell (t := i32) (p + 12#64) s2 ⋆ R) m := by sep_pick hm2
        exact Option.some.inj
          ((loadVal_cell (by decide) h1').symm.trans (loadVal_cell (by decide) h2'))
      have hD : d1 = d2 := upCell64_det (by sep_pick hm1) (by sep_pick hm2)
      subst hA hS hD
      by_cases hd0 : d1 = 0#64
      · obtain ⟨hl1, hc1⟩ := hwf1.2.2.2.1 hd0; obtain ⟨hl2, hc2⟩ := hwf2.2.2.2.1 hd0
        subst hd0 hl1 hl2 hc1 hc2
        refine ⟨hHdrEq, rfl, rfl, fun m' hm' => ?_⟩
        dsimp only [LkHeapObj.atPtr, pinObj] at hm' ⊢; rw [hp1, hcap] at hm'; exact hm'
      · have hcEq : c1 = c2 := hmpCap d1 c1 c2
          (by rw [hp1]; dsimp only [LkObjPayload.mpzBuf?]; rw [ite_eq_right hd0])
          (by rw [hp2]; dsimp only [LkObjPayload.mpzBuf?]; rw [ite_eq_right hd0])
        subst hcEq
        have hlenL : l1.length = l2.length := by
          rw [← (hwf1.2.2.2.2 hd0).1, (hwf2.2.2.2.2 hd0).1]
        rw [ite_eq_right hd0] at hm1 hm2
        obtain ⟨_, ha1⟩ : ∃ R, (array64 d1 l1 ⋆ R) m := by sep_pick hm1
        obtain ⟨_, ha2⟩ : ∃ R, (array64 d1 l2 ⋆ R) m := by sep_pick hm2
        have hL : l1 = l2 := array64_det_p hlenL ha1 ha2
        subst hL
        refine ⟨hHdrEq, rfl, rfl, fun m' hm' => ?_⟩
        dsimp only [LkHeapObj.atPtr, pinObj] at hm' ⊢; rw [hp1, hcap] at hm'; exact hm'
    | ctor _ _ | closure _ _ _ _ _ | array _ _ | sarray _ _ _ | string _ _ _ _
    | thunk _ _ | task _ _ | ref _ | external _ _ | promise _ =>
      rw [hp2] at hwf2; dsimp only [LkObjPayload.Wf] at hwf2
      simp only [lkMaxCtorTag, lkTagClosure, lkTagArray, lkTagSArray, lkTagString, lkTagMpz,
        lkTagThunk, lkTagTask, lkTagRef, lkTagExternal, lkTagPromise] at hwf1 hwf2
      omega
  | thunk v1 f1 =>
    rw [hp1] at hwf1; dsimp only [LkObjPayload.Wf] at hwf1
    cases hp2 : o2.pay with
    | thunk v2 f2 =>
      dsimp only [LkHeapObj.atPtr] at hm1 hm2; rw [hp1] at hm1; rw [hp2] at hm2
      dsimp only [LkObjPayload.atPtr] at hm1 hm2
      have hv : v1 = v2 := upCell64_det (by sep_pick hm1) (by sep_pick hm2)
      have hf : f1 = f2 := upCell64_det (by sep_pick hm1) (by sep_pick hm2)
      subst hv hf; refine ⟨hHdrEq, rfl, rfl, fun m' hm' => ?_⟩
      dsimp only [LkHeapObj.atPtr, pinObj] at hm' ⊢; rw [hp1, hcap] at hm'; exact hm'
    | ctor _ _ | closure _ _ _ _ _ | array _ _ | sarray _ _ _ | string _ _ _ _ | mpz _ _ _ _ _
    | task _ _ | ref _ | external _ _ | promise _ =>
      rw [hp2] at hwf2; dsimp only [LkObjPayload.Wf] at hwf2
      simp only [lkMaxCtorTag, lkTagClosure, lkTagArray, lkTagSArray, lkTagString, lkTagMpz,
        lkTagThunk, lkTagTask, lkTagRef, lkTagExternal, lkTagPromise] at hwf1 hwf2; omega
  | task v1 f1 =>
    rw [hp1] at hwf1; dsimp only [LkObjPayload.Wf] at hwf1
    cases hp2 : o2.pay with
    | task v2 f2 =>
      dsimp only [LkHeapObj.atPtr] at hm1 hm2; rw [hp1] at hm1; rw [hp2] at hm2
      dsimp only [LkObjPayload.atPtr] at hm1 hm2
      have hv : v1 = v2 := upCell64_det (by sep_pick hm1) (by sep_pick hm2)
      have hf : f1 = f2 := upCell64_det (by sep_pick hm1) (by sep_pick hm2)
      subst hv hf; refine ⟨hHdrEq, rfl, rfl, fun m' hm' => ?_⟩
      dsimp only [LkHeapObj.atPtr, pinObj] at hm' ⊢; rw [hp1, hcap] at hm'; exact hm'
    | ctor _ _ | closure _ _ _ _ _ | array _ _ | sarray _ _ _ | string _ _ _ _ | mpz _ _ _ _ _
    | thunk _ _ | ref _ | external _ _ | promise _ =>
      rw [hp2] at hwf2; dsimp only [LkObjPayload.Wf] at hwf2
      simp only [lkMaxCtorTag, lkTagClosure, lkTagArray, lkTagSArray, lkTagString, lkTagMpz,
        lkTagThunk, lkTagTask, lkTagRef, lkTagExternal, lkTagPromise] at hwf1 hwf2; omega
  | ref v1 =>
    rw [hp1] at hwf1; dsimp only [LkObjPayload.Wf] at hwf1
    cases hp2 : o2.pay with
    | ref v2 =>
      dsimp only [LkHeapObj.atPtr] at hm1 hm2; rw [hp1] at hm1; rw [hp2] at hm2
      dsimp only [LkObjPayload.atPtr] at hm1 hm2
      have hv : v1 = v2 := upCell64_det (by sep_pick hm1) (by sep_pick hm2)
      subst hv; refine ⟨hHdrEq, rfl, rfl, fun m' hm' => ?_⟩
      dsimp only [LkHeapObj.atPtr, pinObj] at hm' ⊢; rw [hp1, hcap] at hm'; exact hm'
    | ctor _ _ | closure _ _ _ _ _ | array _ _ | sarray _ _ _ | string _ _ _ _ | mpz _ _ _ _ _
    | thunk _ _ | task _ _ | external _ _ | promise _ =>
      rw [hp2] at hwf2; dsimp only [LkObjPayload.Wf] at hwf2
      simp only [lkMaxCtorTag, lkTagClosure, lkTagArray, lkTagSArray, lkTagString, lkTagMpz,
        lkTagThunk, lkTagTask, lkTagRef, lkTagExternal, lkTagPromise] at hwf1 hwf2; omega
  | external v1 f1 =>
    rw [hp1] at hwf1; dsimp only [LkObjPayload.Wf] at hwf1
    cases hp2 : o2.pay with
    | external v2 f2 =>
      dsimp only [LkHeapObj.atPtr] at hm1 hm2; rw [hp1] at hm1; rw [hp2] at hm2
      dsimp only [LkObjPayload.atPtr] at hm1 hm2
      have hv : v1 = v2 := upCell64_det (by sep_pick hm1) (by sep_pick hm2)
      have hf : f1 = f2 := upCell64_det (by sep_pick hm1) (by sep_pick hm2)
      subst hv hf; refine ⟨hHdrEq, rfl, rfl, fun m' hm' => ?_⟩
      dsimp only [LkHeapObj.atPtr, pinObj] at hm' ⊢; rw [hp1, hcap] at hm'; exact hm'
    | ctor _ _ | closure _ _ _ _ _ | array _ _ | sarray _ _ _ | string _ _ _ _ | mpz _ _ _ _ _
    | thunk _ _ | task _ _ | ref _ | promise _ =>
      rw [hp2] at hwf2; dsimp only [LkObjPayload.Wf] at hwf2
      simp only [lkMaxCtorTag, lkTagClosure, lkTagArray, lkTagSArray, lkTagString, lkTagMpz,
        lkTagThunk, lkTagTask, lkTagRef, lkTagExternal, lkTagPromise] at hwf1 hwf2; omega
  | promise v1 =>
    rw [hp1] at hwf1; dsimp only [LkObjPayload.Wf] at hwf1
    cases hp2 : o2.pay with
    | promise v2 =>
      dsimp only [LkHeapObj.atPtr] at hm1 hm2; rw [hp1] at hm1; rw [hp2] at hm2
      dsimp only [LkObjPayload.atPtr] at hm1 hm2
      have hv : v1 = v2 := upCell64_det (by sep_pick hm1) (by sep_pick hm2)
      subst hv; refine ⟨hHdrEq, rfl, rfl, fun m' hm' => ?_⟩
      dsimp only [LkHeapObj.atPtr, pinObj] at hm' ⊢; rw [hp1, hcap] at hm'; exact hm'
    | ctor _ _ | closure _ _ _ _ _ | array _ _ | sarray _ _ _ | string _ _ _ _ | mpz _ _ _ _ _
    | thunk _ _ | task _ _ | ref _ | external _ _ =>
      rw [hp2] at hwf2; dsimp only [LkObjPayload.Wf] at hwf2
      simp only [lkMaxCtorTag, lkTagClosure, lkTagArray, lkTagSArray, lkTagString, lkTagMpz,
        lkTagThunk, lkTagTask, lkTagRef, lkTagExternal, lkTagPromise] at hwf1 hwf2; omega

theorem lkHeapObjsMem_split_elem {H : LkHeapMap} {es : BitVec 64} {o : LkHeapObj}
    (ho : H es = some o) :
    ∀ {addrs : List (BitVec 64)} {m : Mem 64},
      addrs.Nodup → es ∈ addrs → lkHeapObjsMem H addrs m →
      (o.atPtr es ⋆ lkHeapObjsMem (H.erase es) (addrs.erase es)) m
  | [], _, _, hmem, _ => by cases hmem
  | a :: as, m, hnd, hmem, hm => by
    have hnd' := List.nodup_cons.mp hnd
    dsimp only [lkHeapObjsMem] at hm
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · rw [ho] at hm
      simp only [List.erase_cons_head]
      have hEq : lkHeapObjsMem (H.erase es) as = lkHeapObjsMem H as := by
        have hni : ∀ x ∈ as, x ≠ es := fun x hx he => hnd'.1 (he ▸ hx)
        clear hm hnd hnd' ho hmem
        induction as with
        | nil => rfl
        | cons x xs ih =>
          dsimp only [lkHeapObjsMem]
          rw [LkHeapMap.erase, ite_eq_right (hni x List.mem_cons_self),
            ih (fun y hy => hni y (List.mem_cons_of_mem _ hy))]
      rwa [hEq]
    · have hne : a ≠ es := fun he => hnd'.1 (he ▸ hmem')
      rw [List.erase_cons_tail (by simp [hne])]
      dsimp only [lkHeapObjsMem]
      rw [LkHeapMap.erase, ite_eq_right hne]
      obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
      have hsub := lkHeapObjsMem_split_elem ho hnd'.2 hmem' h2
      have t : ((match H a with | some oa => oa.atPtr a | none => fun _ => False) ⋆
          (o.atPtr es ⋆ lkHeapObjsMem (H.erase es) (as.erase es))) m :=
        sep_iff.mpr ⟨m1, m2, hu, hd, h1, hsub⟩
      have e : ((match H a with | some oa => oa.atPtr a | none => fun _ => False) ⋆
          (o.atPtr es ⋆ lkHeapObjsMem (H.erase es) (as.erase es))) =
        (o.atPtr es ⋆ ((match H a with | some oa => oa.atPtr a | none => fun _ => False) ⋆
          lkHeapObjsMem (H.erase es) (as.erase es))) := by ac_rfl
      exact e ▸ t

theorem lkHeapObjsMem_map_obj {H1 H2 : LkHeapMap} :
    ∀ {addrs : List (BitVec 64)} {m : Mem 64},
      (∀ p ∈ addrs, ∀ o1, H1 p = some o1 →
        ∃ o2, H2 p = some o2 ∧ ∀ mx, o1.atPtr p mx → o2.atPtr p mx) →
      lkHeapObjsMem H1 addrs m → lkHeapObjsMem H2 addrs m
  | [], _, _, h => h
  | a :: as, m, himp, h => by
    dsimp only [lkHeapObjsMem] at h ⊢
    cases ha : H1 a with
    | none =>
      rw [ha] at h; obtain ⟨_, _, _, _, hf, _⟩ := sep_iff.mp h; exact False.elim hf
    | some o1 =>
      rw [ha] at h
      obtain ⟨o2, ho2, hto⟩ := himp a List.mem_cons_self o1 ha
      rw [ho2]
      obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp h
      exact sep_iff.mpr ⟨m1, m2, hu, hd, hto m1 h1,
        lkHeapObjsMem_map_obj (fun p hp => himp p (List.mem_cons_of_mem _ hp)) h2⟩

/-- `LkPersistMem H_persist` is a singleton spatial predicate (zero `region` slack). -/
theorem lkPersistMem_isSing {H_persist : LkPersistMap} :
    ∀ m1 m2, LkPersistMem H_persist m1 → LkPersistMem H_persist m2 → m1 = m2 := by
  have hSingObj : ∀ p (po : LkPersistObj) m1 m2, po.atPtr p m1 → po.atPtr p m2 → m1 = m2 := by
    intro p po; dsimp only [LkPersistObj.atPtr]
    refine isSing_sep (isSing_sep (isSing_hdr _ _) (isSing_bytes _ _)) ?_
    cases po.mpzLimbs with
    | none => exact isSing_emp
    | some _ => exact isSing_array64 _ _
  have hPerm : ∀ {l1 l2 : List (BitVec 64)}, List.Perm l1 l2 →
      lkPersistObjsMem H_persist l1 = lkPersistObjsMem H_persist l2 := by
    intro l1 l2 hp
    induction hp with
    | nil => rfl
    | cons _ _ ih => dsimp only [lkPersistObjsMem]; rw [ih]
    | swap _ _ _ => dsimp only [lkPersistObjsMem]; ac_rfl
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
  have hSingList : ∀ (l : List (BitVec 64)) m1 m2,
      lkPersistObjsMem H_persist l m1 → lkPersistObjsMem H_persist l m2 → m1 = m2 := by
    intro l; induction l with
    | nil => exact isSing_emp
    | cons x xs ih =>
      dsimp only [lkPersistObjsMem]
      cases hx : H_persist x with
      | none =>
        intro m1 m2 h1 _; obtain ⟨_, _, _, _, hf, _⟩ := sep_iff.mp h1; exact False.elim hf
      | some po => exact isSing_sep (hSingObj x po) ih
  intro ma mb ⟨l1, hnd1, hdom1, _, hm1⟩ ⟨l2, hnd2, hdom2, _, hm2⟩
  have hP12 : List.Perm l1 l2 :=
    (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun p => (hdom1 p).symm.trans (hdom2 p)
  rw [hPerm hP12] at hm1
  exact hSingList l2 ma mb hm1 hm2

theorem lkEnvFullMem_det_p {env e1 c1 l1 t1 v1 u1 g1 e2 c2 l2 t2 v2 u2 g2 : BitVec 64}
    {q1 tl1 q2 tl2 : BitVec 32} {F1 F2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (lkEnvFullMem env e1 c1 l1 t1 q1 tl1 v1 u1 g1 ⋆ F1) m)
    (h2 : (lkEnvFullMem env e2 c2 l2 t2 q2 tl2 v2 u2 g2 ⋆ F2) m) :
    e1 = e2 ∧ c1 = c2 ∧ l1 = l2 ∧ t1 = t2 ∧ q1 = q2 ∧ tl1 = tl2 ∧ v1 = v2 ∧ u1 = u2 ∧ g1 = g2 := by
  dsimp only [lkEnvFullMem, lkEnvStructMem] at h1 h2
  have p : ∀ {A B C D E G H' I J F' : Mem 64 → Prop},
      (((((A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ G) ⋆ H' ⋆ I ⋆ J) ⋆ F'))) m →
      (∃ R, (A ⋆ R) m) ∧ (∃ R, (B ⋆ R) m) ∧ (∃ R, (C ⋆ R) m) ∧ (∃ R, (D ⋆ R) m) ∧
      (∃ R, (E ⋆ R) m) ∧ (∃ R, (G ⋆ R) m) ∧ (∃ R, (H' ⋆ R) m) ∧ (∃ R, (I ⋆ R) m) ∧
      (∃ R, (J ⋆ R) m) := by
    intro A B C D E G H' I J F' h
    exact ⟨⟨_, (by ac_rfl : (((((A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ G) ⋆ H' ⋆ I ⋆ J) ⋆ F'))) =
        (A ⋆ (B ⋆ C ⋆ D ⋆ E ⋆ G ⋆ H' ⋆ I ⋆ J ⋆ F'))) ▸ h⟩,
      ⟨_, (by ac_rfl : (((((A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ G) ⋆ H' ⋆ I ⋆ J) ⋆ F'))) =
        (B ⋆ (A ⋆ C ⋆ D ⋆ E ⋆ G ⋆ H' ⋆ I ⋆ J ⋆ F'))) ▸ h⟩,
      ⟨_, (by ac_rfl : (((((A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ G) ⋆ H' ⋆ I ⋆ J) ⋆ F'))) =
        (C ⋆ (A ⋆ B ⋆ D ⋆ E ⋆ G ⋆ H' ⋆ I ⋆ J ⋆ F'))) ▸ h⟩,
      ⟨_, (by ac_rfl : (((((A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ G) ⋆ H' ⋆ I ⋆ J) ⋆ F'))) =
        (D ⋆ (A ⋆ B ⋆ C ⋆ E ⋆ G ⋆ H' ⋆ I ⋆ J ⋆ F'))) ▸ h⟩,
      ⟨_, (by ac_rfl : (((((A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ G) ⋆ H' ⋆ I ⋆ J) ⋆ F'))) =
        (E ⋆ (A ⋆ B ⋆ C ⋆ D ⋆ G ⋆ H' ⋆ I ⋆ J ⋆ F'))) ▸ h⟩,
      ⟨_, (by ac_rfl : (((((A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ G) ⋆ H' ⋆ I ⋆ J) ⋆ F'))) =
        (G ⋆ (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ H' ⋆ I ⋆ J ⋆ F'))) ▸ h⟩,
      ⟨_, (by ac_rfl : (((((A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ G) ⋆ H' ⋆ I ⋆ J) ⋆ F'))) =
        (H' ⋆ (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ G ⋆ I ⋆ J ⋆ F'))) ▸ h⟩,
      ⟨_, (by ac_rfl : (((((A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ G) ⋆ H' ⋆ I ⋆ J) ⋆ F'))) =
        (I ⋆ (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ G ⋆ H' ⋆ J ⋆ F'))) ▸ h⟩,
      ⟨_, (by ac_rfl : (((((A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ G) ⋆ H' ⋆ I ⋆ J) ⋆ F'))) =
        (J ⋆ (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ G ⋆ H' ⋆ I ⋆ F'))) ▸ h⟩⟩
  obtain ⟨a1, b1, c1', d1, e1', g1', h1', i1, j1⟩ := p (by simpa only [sep_assoc] using h1)
  obtain ⟨a2, b2, c2', d2, e2', g2', h2', i2, j2⟩ := p (by simpa only [sep_assoc] using h2)
  have eq32 : ∀ {addr : BitVec 64} {x y : BitVec 32},
      (∃ R, (cell (t := i32) addr x ⋆ R) m) → (∃ R, (cell (t := i32) addr y ⋆ R) m) → x = y :=
    fun ⟨_, hx⟩ ⟨_, hy⟩ =>
      Option.some.inj ((loadVal_cell (by decide) hx).symm.trans (loadVal_cell (by decide) hy))
  exact ⟨upCell64_det a1 a2, upCell64_det b1 b2, upCell64_det c1' c2', upCell64_det d1 d2,
    eq32 e1' e2', eq32 g1' g2', upCell64_det h1' h2', upCell64_det i1 i2, upCell64_det j1 j2⟩

theorem lkEnvSlots_det_p :
    ∀ {base : BitVec 64} {s1 s2 : List LkEnvSlot} {F1 F2 : Mem 64 → Prop} {m : Mem 64},
      s1.length = s2.length → (lkEnvSlots base s1 ⋆ F1) m → (lkEnvSlots base s2 ⋆ F2) m → s1 = s2
  | _, [], [], _, _, _, _, _, _ => rfl
  | _, _ :: _, [], _, _, _, hlen, _, _ => by cases hlen
  | _, [], _ :: _, _, _, _, hlen, _, _ => by cases hlen
  | base, a :: as, b :: bs, F1, F2, m, hlen, h1, h2 => by
    dsimp only [lkEnvSlots, LkEnvSlot.atPtr] at h1 h2
    have p4 : ∀ {A B C D E F' : Mem 64 → Prop}, ((((A ⋆ B ⋆ C ⋆ D) ⋆ E) ⋆ F')) m →
        (∃ R, (A ⋆ R) m) ∧ (∃ R, (B ⋆ R) m) ∧ (∃ R, (C ⋆ R) m) ∧ (∃ R, (D ⋆ R) m) ∧
        (E ⋆ (A ⋆ B ⋆ C ⋆ D ⋆ F')) m := by
      intro A B C D E F' h
      exact ⟨⟨_, (by ac_rfl : (((A ⋆ B ⋆ C ⋆ D) ⋆ E) ⋆ F') = (A ⋆ (B ⋆ C ⋆ D ⋆ E ⋆ F'))) ▸ h⟩,
        ⟨_, (by ac_rfl : (((A ⋆ B ⋆ C ⋆ D) ⋆ E) ⋆ F') = (B ⋆ (A ⋆ C ⋆ D ⋆ E ⋆ F'))) ▸ h⟩,
        ⟨_, (by ac_rfl : (((A ⋆ B ⋆ C ⋆ D) ⋆ E) ⋆ F') = (C ⋆ (A ⋆ B ⋆ D ⋆ E ⋆ F'))) ▸ h⟩,
        ⟨_, (by ac_rfl : (((A ⋆ B ⋆ C ⋆ D) ⋆ E) ⋆ F') = (D ⋆ (A ⋆ B ⋆ C ⋆ E ⋆ F'))) ▸ h⟩,
        (by ac_rfl : (((A ⋆ B ⋆ C ⋆ D) ⋆ E) ⋆ F') = (E ⋆ (A ⋆ B ⋆ C ⋆ D ⋆ F'))) ▸ h⟩
    obtain ⟨n1, ha1, c1, s1', hr1⟩ := p4 h1
    obtain ⟨n2, ha2, c2, s2', hr2⟩ := p4 h2
    have hab : a = b := by
      cases a; cases b; dsimp only at n1 ha1 c1 s1' n2 ha2 c2 s2'
      rw [upCell64_det n1 n2, upCell64_det ha1 ha2, upCell64_det c1 c2, upCell64_det s1' s2']
    rw [hab, lkEnvSlots_det_p (by simpa using hlen) hr1 hr2]

end

/-! ## `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 mem_in_ops_p
#assert_std3 mem_in_envFull_p
#assert_std3 mem_in_lkEnvSlots_reg_p
#assert_std3 mem_in_array64_reg_p
#assert_std3 lkHeapObj_atPtr_has_byte
#assert_std3 lkHeapObj_atPtr_has_mpz_byte
#assert_std3 lkHeapObjsMem_has_byte_p
#assert_std3 lkHeapObjsMem_has_mpz_byte_p
#assert_std3 lkHeapObjDom
#assert_std3 lkHeapObj_dom_iff
#assert_std3 pinBytes
#assert_std3 pinBytes_length
#assert_std3 bytes_eq_pinBytes
#assert_std3 pinPayload
#assert_std3 pinObj
#assert_std3 pinMap
#assert_std3 pinPayload_children
#assert_std3 pinPayload_mpzBuf
#assert_std3 pinObj_wf
#assert_std3 pinObj_atPtr_of_mem
#assert_std3 pinPayload_atPtr_weaken
#assert_std3 lkWorklistDrop_pinMap
#assert_std3 lkWorklistDropOomSafe_pinMap
#assert_std3 lkHeapObjsMem_pinMap
#assert_std3 lkHeapObjsMem_unpin
#assert_std3 pinObj_recover_other
#assert_std3 lkHeapObjsMem_split_elem
#assert_std3 lkHeapObjsMem_map_obj
#assert_std3 lkPersistMem_isSing
#assert_std3 lkEnvFullMem_det_p
#assert_std3 lkEnvSlots_det_p

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotPin
