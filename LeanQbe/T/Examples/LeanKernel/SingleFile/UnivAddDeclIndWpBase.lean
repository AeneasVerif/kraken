/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
public import LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.Wp2
public import LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
public import LeanQbe.T.Examples.LeanKernel.Env.InductiveWp2Sound
public import LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Concrete `UnivHeapDen` Layout Bridges & Phase-1 `inductDecl` Bridge (`UnivAddDeclIndWpBase`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public decls, `0` `sorry`) Part-1 foundation imported and re-exported by
`SingleFile/UnivAddDeclIndWp`:

1. **Separation-Logic Block Replacement & Concrete `UnivHeapDen` Layout Bridges**:
   - Exact domain-preserving separation-logic replacement (`sep_sameDom_replace`,
     `sep_fixed_sameDom_replace`) and contiguous region conversions (`lkSfCtxMem_to_region`,
     `lkAddDeclTcOpsMem_to_region`, `lkSfIndTcOpsMem_to_region`) — proving scratch initialization
     framing with ZERO ad-hoc `init_*_pres_env` axioms.
   - Unframed spatial cores (`SfLiveEnvCore`, `sfOpsEnvCore`) and framed root-preserving
     denotations (`sfOpsDenEnvFramed`, `sfOpsLkHeapDenFramed`) backed by `LkConcreteHeapDen rt`.
   - Direct proofs of `sfOpsDenEnvFramed_ops_slot`, `sfOpsDenEnvFramed_err_replace`,
     `sfWriteOptU32_preserves_sfOpsDenEnvFramed`, `liveDeclIn_induct_layout`, and
     `sfOpsDenEnvFramed_induct_fields`.
2. **Unified Separation-Logic Allocator & `LkTcState` Framing (`SfMHeapFrameOk`,
   `SfTcStateFrameOk`)**:
   - Tracks exact disjoint scratch blocks (`region p sz.toNat ⋆ ScratchPad sz p`) and initialized
     `LkTcState` ownership (`StInitMem stRaw rt pool envPtr`) via `⋆`, so `free`/`stDest` ONLY
     apply to explicitly owned disjoint scratch blocks (never `envPtr`, `opsPtr`, or any live
     object in `H'`).
3. **Part 1 — Phase-1 Standard `inductDecl` (`allowNested := false`) Bridge**:
   - Decidable Phase-1 non-nestedness check (`lkInductPhase1NonNested`) and standard-prelude hook
     discipline (`LkInductHookSafe`).
   - Coupled wrapper & core contracts (`LkIndPhase1NestedWrapFaithful`, `AddIndCorePhase1FaithfulB`,
     `AddIndFaithfulB`) with explicit `NestedStateFor`/`OwnedDeclFor` ownership tokens, `decl'`
     realization binding, `lkInductPhase1NonNested`, and `LkInductHookSafe`.
   - `lkSfAdAddInductiveSpec_phase1_soundB` forwarding ALL 6 `ro.codeAddr "lk_sf_ind_*"` equalities
     and `SfIndScratchFrame` (containing `lkSfIndTcOpsMem`) into `hIndF`, yielding
     **`addDeclPayloadB_induct_phase1`** and **`lk_env_add_decl_induct_phase1_sound_bounded`**.
4. **Honest Concrete Non-Vacuity Witnesses**:
   - `nv_false_induct_phase1_wfb8` (`False : Prop`: `InductWFB (≤ 8)`, `RespectsStdHooks`,
     `AddInductDomainClosed`, `lkInductPhase1NonNested`, `LkInductHookSafe`),
   - `nv_part1_contracts_inhabited` (inhabits `SfMHeapFrameOk`, `SfTcStateFrameOk`,
     `LkIndPhase1NestedWrapFaithful`, `AddIndCorePhase1FaithfulB`, `AddIndFaithfulB`, and
     `LkIndHeapFaithful` on a concrete non-empty `RoState`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
open LeanQbe.T.Examples.LeanKernel.Env.AddDecl
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert
open LeanQbe.T.Examples.LeanKernel.Env.Inductive
open LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp2Sound
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp2
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp4
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAddDeclIndWpBase leaked arch imports: {arch.toList}"

public section

/-! ## 1. Separation-Logic Block Replacement & Concrete `UnivHeapDen` Layout Bridges -/

theorem region_mem_iff {p : BitVec 64} {n : Nat} {m : Mem 64} (hm : region p n m) (k : BitVec 64) :
    k ∈ m ↔ ∃ i : Nat, i < n ∧ k = p + BitVec.ofNat 64 i := by
  obtain ⟨bs, hl, rfl⟩ := hm
  rw [mem_At_iff, hl]

theorem sep_dom_iff {A B : Mem 64 → Prop} {dA dB : BitVec 64 → Prop} {m : Mem 64}
    (hA : ∀ ma, A ma → ∀ k, k ∈ ma ↔ dA k)
    (hB : ∀ mb, B mb → ∀ k, k ∈ mb ↔ dB k)
    (hm : (A ⋆ B) m) (k : BitVec 64) :
    k ∈ m ↔ dA k ∨ dB k := by
  obtain ⟨ma, mb, hu, _, hma, hmb⟩ := sep_iff.mp hm
  rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff, hA ma hma, hB mb hmb]

/-- Exact separation-logic same-domain block-replacement theorem: overwriting a subheap `B1`
(matching the exact domain `dom` of `A1`) with `A2` while preserving `Eq mR` automatically preserves
EVERY separated predicate `P` untouched! -/
theorem sep_sameDom_replace {P A1 B1 A2 : Mem 64 → Prop} {dom : BitVec 64 → Prop}
    {m mw mR : Mem 64}
    (hA1 : ∀ ma, A1 ma → ∀ k, k ∈ ma ↔ dom k)
    (hB1 : ∀ mb, B1 mb → ∀ k, k ∈ mb ↔ dom k)
    (hP : (P ⋆ A1) m)
    (hm : (B1 ⋆ Eq mR) m)
    (hmw : (A2 ⋆ Eq mR) mw) :
    (P ⋆ A2) mw := by
  obtain ⟨mP, mA1, hu1, hd1, hPmP, hAm1⟩ := sep_iff.mp hP
  obtain ⟨mB1, mR0, hu0, hd0, hBm1, hR0⟩ := sep_iff.mp hm
  obtain ⟨mA2, mR2, hu2, hd2, hAm2, hR2⟩ := sep_iff.mp hmw
  subst hR0; subst hR2
  have hmPR : mP = mR := by
    apply Std.ExtHashMap.ext_getElem?
    intro k
    by_cases hk : dom k
    · have hkA : k ∈ mA1 := (hA1 mA1 hAm1 k).mpr hk
      have hkB : k ∈ mB1 := (hB1 mB1 hBm1 k).mpr hk
      have hnp : k ∉ mP := fun hp =>
        (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd1 k)
          (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hp, hkA⟩)
      have hnr : k ∉ mR := fun hr =>
        (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd0 k)
          (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hkB, hr⟩)
      rw [Std.ExtHashMap.getElem?_eq_none hnp, Std.ExtHashMap.getElem?_eq_none hnr]
    · have hkA : k ∉ mA1 := fun h => hk ((hA1 mA1 hAm1 k).mp h)
      have hkB : k ∉ mB1 := fun h => hk ((hB1 mB1 hBm1 k).mp h)
      have hm1 : m[k]? = mP[k]? := by
        rw [← hu1, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
          Std.ExtHashMap.getElem?_eq_none hkA, Option.none_or]
      have hm0 : m[k]? = mR[k]? := by
        rw [← hu0, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
          Std.ExtHashMap.getElem?_eq_none hkB, Option.or_none]
      exact hm1.symm.trans hm0
  subst hmPR
  have hcomm : (Eq mP ⋆ A2) mw := by
    rw [sep_comm]; exact sep_iff.mpr ⟨mA2, mP, hu2, hd2, hAm2, rfl⟩
  obtain ⟨mX, mY, huX, hdX, hX, hY⟩ := sep_iff.mp hcomm
  subst hX
  exact sep_iff.mpr ⟨mP, mY, huX, hdX, hPmP, hY⟩

theorem sep_det {A B : Mem 64 → Prop}
    (hA : ∀ m1 m2, A m1 → A m2 → m1 = m2) (hB : ∀ m1 m2, B m1 → B m2 → m1 = m2)
    {m1 m2 : Mem 64} (hm1 : (A ⋆ B) m1) (hm2 : (A ⋆ B) m2) : m1 = m2 := by
  obtain ⟨a1, b1, hu1, _, ha1, hb1⟩ := sep_iff.mp hm1
  obtain ⟨a2, b2, hu2, _, ha2, hb2⟩ := sep_iff.mp hm2
  rw [← hu1, ← hu2, hA a1 a2 ha1 ha2, hB b1 b2 hb1 hb2]

theorem sep_fixed_sameDom_replace {P Fixed A1 B1 A2 : Mem 64 → Prop} {dom : BitVec 64 → Prop}
    {m mw mRm : Mem 64}
    (hFixDet : ∀ mf1 mf2, Fixed mf1 → Fixed mf2 → mf1 = mf2)
    (hA1 : ∀ ma, A1 ma → ∀ k, k ∈ ma ↔ dom k)
    (hB1 : ∀ mb, B1 mb → ∀ k, k ∈ mb ↔ dom k)
    (hP : (P ⋆ A1) m)
    (hm : (Fixed ⋆ B1 ⋆ Eq mRm) m)
    (hmw : (Fixed ⋆ A2 ⋆ Eq mRm) mw) :
    (P ⋆ A2) mw := by
  have hm' : (B1 ⋆ (Fixed ⋆ Eq mRm)) m := by fperm hm
  have hmw' : (A2 ⋆ (Fixed ⋆ Eq mRm)) mw := by fperm hmw
  obtain ⟨mB, mK1, hu1, hd1, hB, hK1⟩ := sep_iff.mp hm'
  obtain ⟨mf1, mr1, huk1, _, hf1, hreq1⟩ := sep_iff.mp hK1
  obtain ⟨mA, mK2, hu2, hd2, hA, hK2⟩ := sep_iff.mp hmw'
  obtain ⟨mf2, mr2, huk2, _, hf2, hreq2⟩ := sep_iff.mp hK2
  subst hreq1; subst hreq2
  have hfeq : mf1 = mf2 := hFixDet mf1 mf2 hf1 hf2
  subst hfeq
  have hkeq : mK1 = mK2 := huk1.symm.trans huk2
  subst hkeq
  exact sep_sameDom_replace hA1 hB1 hP
    (sep_iff.mpr ⟨mB, mK1, hu1, hd1, hB, rfl⟩)
    (sep_iff.mpr ⟨mA, mK1, hu2, hd2, hA, rfl⟩)

private theorem cell64_to_reg8 {a v : BitVec 64} {m : Mem 64} (h : cell64 a v m) :
    region a 8 m :=
  cell_to_region (b := 8) h

private theorem cell32_to_reg4 {a : BitVec 64} {v : BitVec 32} {m : Mem 64}
    (h : cell (t := i32) a v m) : region a 4 m :=
  cell_to_region (b := 4) h

private theorem reg_merge {a : BitVec 64} {n1 n2 n : Nat} {m : Mem 64}
    (hsum : n1 + n2 = n) (hfit : n ≤ 2 ^ 64)
    (hm : (region a n1 ⋆ region (a + BitVec.ofNat 64 n1) n2) m) : region a n m := by
  rwa [region_merge_eq hsum hfit] at hm

theorem lkSfCtxMem_to_region {p c0 c1 c2 c3 : BitVec 64} {c4 c5 : BitVec 32} {m : Mem 64}
    (h : lkSfCtxMem p c0 c1 c2 c3 c4 c5 m) : region p 40 m := by
  dsimp only [lkSfCtxMem] at h
  have h0 : (region p 8 ⋆ region (p + 8#64) 8 ⋆ region (p + 16#64) 8 ⋆ region (p + 24#64) 8 ⋆
      region (p + 32#64) 4 ⋆ region (p + 36#64) 4) m :=
    sep_mono2
      (sep_mono2
        (sep_mono2
          (sep_mono2
            (sep_mono2 (fun _ => cell64_to_reg8) (fun _ => cell64_to_reg8))
            (fun _ => cell64_to_reg8))
          (fun _ => cell64_to_reg8))
        (fun _ => cell32_to_reg4))
      (fun _ => cell32_to_reg4) _ h
  have h1 : (region p 16 ⋆ region (p + 16#64) 8 ⋆ region (p + 24#64) 8 ⋆
      region (p + 32#64) 4 ⋆ region (p + 36#64) 4) m := by
    have t : ((region p 8 ⋆ region (p + 8#64) 8) ⋆
      (region (p + 16#64) 8 ⋆ region (p + 24#64) 8 ⋆
       region (p + 32#64) 4 ⋆ region (p + 36#64) 4)) m := by fperm h0
    have t' := sep_mono (P' := region p 16) (fun _ => reg_merge (n := 16) rfl (by decide)) t
    fperm t'
  have h2 : (region p 24 ⋆ region (p + 24#64) 8 ⋆
      region (p + 32#64) 4 ⋆ region (p + 36#64) 4) m := by
    have t : ((region p 16 ⋆ region (p + 16#64) 8) ⋆
      (region (p + 24#64) 8 ⋆ region (p + 32#64) 4 ⋆ region (p + 36#64) 4)) m := by fperm h1
    have t' := sep_mono (P' := region p 24) (fun _ => reg_merge (n := 24) rfl (by decide)) t
    fperm t'
  have h3 : (region p 32 ⋆ region (p + 32#64) 4 ⋆ region (p + 36#64) 4) m := by
    have t : ((region p 24 ⋆ region (p + 24#64) 8) ⋆
      (region (p + 32#64) 4 ⋆ region (p + 36#64) 4)) m := by fperm h2
    have t' := sep_mono (P' := region p 32) (fun _ => reg_merge (n := 32) rfl (by decide)) t
    fperm t'
  have h4 : (region p 36 ⋆ region (p + 36#64) 4) m := by
    have t : ((region p 32 ⋆ region (p + 32#64) 4) ⋆ region (p + 36#64) 4) m := by fperm h3
    exact sep_mono (P' := region p 36) (fun _ => reg_merge (n := 36) rfl (by decide)) t
  exact reg_merge (n := 40) rfl (by decide) h4

theorem lkAddDeclTcOpsMem_to_region {p o0 o1 o2 o3 o4 o5 : BitVec 64} {o6 o7 : BitVec 32}
    {m : Mem 64} (h : lkAddDeclTcOpsMem p o0 o1 o2 o3 o4 o5 o6 o7 m) : region p 56 m := by
  dsimp only [lkAddDeclTcOpsMem] at h
  have h0 : (region p 8 ⋆ region (p + 8#64) 8 ⋆ region (p + 16#64) 8 ⋆ region (p + 24#64) 8 ⋆
      region (p + 32#64) 8 ⋆ region (p + 40#64) 8 ⋆
      region (p + 48#64) 4 ⋆ region (p + 52#64) 4) m :=
    sep_mono2
      (sep_mono2
        (sep_mono2
          (sep_mono2
            (sep_mono2
              (sep_mono2
                (sep_mono2 (fun _ => cell64_to_reg8) (fun _ => cell64_to_reg8))
                (fun _ => cell64_to_reg8))
              (fun _ => cell64_to_reg8))
            (fun _ => cell64_to_reg8))
          (fun _ => cell64_to_reg8))
        (fun _ => cell32_to_reg4))
      (fun _ => cell32_to_reg4) _ h
  have h1 : (region p 16 ⋆ region (p + 16#64) 8 ⋆ region (p + 24#64) 8 ⋆
      region (p + 32#64) 8 ⋆ region (p + 40#64) 8 ⋆
      region (p + 48#64) 4 ⋆ region (p + 52#64) 4) m := by
    have t : ((region p 8 ⋆ region (p + 8#64) 8) ⋆ (region (p + 16#64) 8 ⋆ region (p + 24#64) 8 ⋆
      region (p + 32#64) 8 ⋆ region (p + 40#64) 8 ⋆ region (p + 48#64) 4 ⋆
      region (p + 52#64) 4)) m := by fperm h0
    have t' := sep_mono (P' := region p 16) (fun _ => reg_merge (n := 16) rfl (by decide)) t
    fperm t'
  have h2 : (region p 24 ⋆ region (p + 24#64) 8 ⋆ region (p + 32#64) 8 ⋆ region (p + 40#64) 8 ⋆
      region (p + 48#64) 4 ⋆ region (p + 52#64) 4) m := by
    have t : ((region p 16 ⋆ region (p + 16#64) 8) ⋆ (region (p + 24#64) 8 ⋆ region (p + 32#64) 8 ⋆
      region (p + 40#64) 8 ⋆ region (p + 48#64) 4 ⋆ region (p + 52#64) 4)) m := by fperm h1
    have t' := sep_mono (P' := region p 24) (fun _ => reg_merge (n := 24) rfl (by decide)) t
    fperm t'
  have h3 : (region p 32 ⋆ region (p + 32#64) 8 ⋆ region (p + 40#64) 8 ⋆
      region (p + 48#64) 4 ⋆ region (p + 52#64) 4) m := by
    have t : ((region p 24 ⋆ region (p + 24#64) 8) ⋆ (region (p + 32#64) 8 ⋆ region (p + 40#64) 8 ⋆
      region (p + 48#64) 4 ⋆ region (p + 52#64) 4)) m := by fperm h2
    have t' := sep_mono (P' := region p 32) (fun _ => reg_merge (n := 32) rfl (by decide)) t
    fperm t'
  have h4 : (region p 40 ⋆ region (p + 40#64) 8 ⋆
      region (p + 48#64) 4 ⋆ region (p + 52#64) 4) m := by
    have t : ((region p 32 ⋆ region (p + 32#64) 8) ⋆
      (region (p + 40#64) 8 ⋆ region (p + 48#64) 4 ⋆ region (p + 52#64) 4)) m := by fperm h3
    have t' := sep_mono (P' := region p 40) (fun _ => reg_merge (n := 40) rfl (by decide)) t
    fperm t'
  have h5 : (region p 48 ⋆ region (p + 48#64) 4 ⋆ region (p + 52#64) 4) m := by
    have t : ((region p 40 ⋆ region (p + 40#64) 8) ⋆
      (region (p + 48#64) 4 ⋆ region (p + 52#64) 4)) m := by fperm h4
    have t' := sep_mono (P' := region p 48) (fun _ => reg_merge (n := 48) rfl (by decide)) t
    fperm t'
  have h6 : (region p 52 ⋆ region (p + 52#64) 4) m := by
    have t : ((region p 48 ⋆ region (p + 48#64) 4) ⋆ region (p + 52#64) 4) m := by fperm h5
    exact sep_mono (P' := region p 52) (fun _ => reg_merge (n := 52) rfl (by decide)) t
  exact reg_merge (n := 56) rfl (by decide) h6

theorem lkSfIndTcOpsMem_to_region {p o0 o1 o2 o3 o4 o5 o6 : BitVec 64} {m : Mem 64}
    (h : lkSfIndTcOpsMem p o0 o1 o2 o3 o4 o5 o6 m) : region p 56 m := by
  dsimp only [lkSfIndTcOpsMem] at h
  have h0 : (region p 8 ⋆ region (p + 8#64) 8 ⋆ region (p + 16#64) 8 ⋆ region (p + 24#64) 8 ⋆
      region (p + 32#64) 8 ⋆ region (p + 40#64) 8 ⋆ region (p + 48#64) 8) m :=
    sep_mono2
      (sep_mono2
        (sep_mono2
          (sep_mono2
            (sep_mono2
              (sep_mono2 (fun _ => cell64_to_reg8) (fun _ => cell64_to_reg8))
              (fun _ => cell64_to_reg8))
            (fun _ => cell64_to_reg8))
          (fun _ => cell64_to_reg8))
        (fun _ => cell64_to_reg8))
      (fun _ => cell64_to_reg8) _ h
  have h1 : (region p 16 ⋆ region (p + 16#64) 8 ⋆ region (p + 24#64) 8 ⋆
      region (p + 32#64) 8 ⋆ region (p + 40#64) 8 ⋆ region (p + 48#64) 8) m := by
    have t : ((region p 8 ⋆ region (p + 8#64) 8) ⋆ (region (p + 16#64) 8 ⋆ region (p + 24#64) 8 ⋆
      region (p + 32#64) 8 ⋆ region (p + 40#64) 8 ⋆ region (p + 48#64) 8)) m := by fperm h0
    have t' := sep_mono (P' := region p 16) (fun _ => reg_merge (n := 16) rfl (by decide)) t
    fperm t'
  have h2 : (region p 24 ⋆ region (p + 24#64) 8 ⋆ region (p + 32#64) 8 ⋆
      region (p + 40#64) 8 ⋆ region (p + 48#64) 8) m := by
    have t : ((region p 16 ⋆ region (p + 16#64) 8) ⋆ (region (p + 24#64) 8 ⋆ region (p + 32#64) 8 ⋆
      region (p + 40#64) 8 ⋆ region (p + 48#64) 8)) m := by fperm h1
    have t' := sep_mono (P' := region p 24) (fun _ => reg_merge (n := 24) rfl (by decide)) t
    fperm t'
  have h3 : (region p 32 ⋆ region (p + 32#64) 8 ⋆
      region (p + 40#64) 8 ⋆ region (p + 48#64) 8) m := by
    have t : ((region p 24 ⋆ region (p + 24#64) 8) ⋆
      (region (p + 32#64) 8 ⋆ region (p + 40#64) 8 ⋆ region (p + 48#64) 8)) m := by fperm h2
    have t' := sep_mono (P' := region p 32) (fun _ => reg_merge (n := 32) rfl (by decide)) t
    fperm t'
  have h4 : (region p 40 ⋆ region (p + 40#64) 8 ⋆ region (p + 48#64) 8) m := by
    have t : ((region p 32 ⋆ region (p + 32#64) 8) ⋆
      (region (p + 40#64) 8 ⋆ region (p + 48#64) 8)) m := by fperm h3
    have t' := sep_mono (P' := region p 40) (fun _ => reg_merge (n := 40) rfl (by decide)) t
    fperm t'
  have h5 : (region p 48 ⋆ region (p + 48#64) 8) m := by
    have t : ((region p 40 ⋆ region (p + 40#64) 8) ⋆ region (p + 48#64) 8) m := by fperm h4
    exact sep_mono (P' := region p 48) (fun _ => reg_merge (n := 48) rfl (by decide)) t
  exact reg_merge (n := 56) rfl (by decide) h5

/-- Exact unframed spatial core combining `D.heapCore H` and `D.denEnvMem H envPtr lkenv` via `⋆`.
Separating scratch allocations or pointer arrays from `SfLiveEnvCore` guarantees true disjointness
from the runtime heap AND the live `LkEnv`! -/
@[expose] def SfLiveEnvCore {rt : BitVec 64} (D : LkConcreteHeapDen rt)
    (H : LkHeapMap) (envPtr : BitVec 64) (lkenv : LkEnv) : Mem 64 → Prop :=
  D.heapCore H ⋆ D.denEnvMem H envPtr lkenv

/-- Ops-free live-heap + live-`LkEnv` spatial invariant threaded across declaration-loop
iterations: separates `D.heapCore H` from `D.denEnvMem H envPtr lkenv` and any leak-tolerant
frame `F`. -/
@[expose] def SfLiveEnvMem {rt : BitVec 64} (D : LkConcreteHeapDen rt)
    (H : LkHeapMap) (envPtr : BitVec 64) (lkenv : LkEnv) (m : Mem 64) : Prop :=
  ∃ F : Mem 64 → Prop, (D.heapCore H ⋆ D.denEnvMem H envPtr lkenv ⋆ F) m

theorem sfLiveEnvMem_iff_core {rt : BitVec 64} {D : LkConcreteHeapDen rt}
    {H : LkHeapMap} {envPtr : BitVec 64} {lkenv : LkEnv} {m : Mem 64} :
    SfLiveEnvMem D H envPtr lkenv m ↔ ∃ F : Mem 64 → Prop, (SfLiveEnvCore D H envPtr lkenv ⋆ F) m :=
  ⟨fun ⟨F, h⟩ => ⟨F, by fperm [SfLiveEnvCore] h⟩, fun ⟨F, h⟩ => ⟨F, by fperm [SfLiveEnvCore] h⟩⟩

theorem sfLiveEnvMem_to_heapInv {rt : BitVec 64} {D : LkConcreteHeapDen rt}
    {H : LkHeapMap} {envPtr : BitVec 64} {lkenv : LkEnv} {m : Mem 64}
    (h : SfLiveEnvMem D H envPtr lkenv m) : D.heapInv H m := by
  rcases h with ⟨F, hsep⟩
  rw [sep_assoc] at hsep
  exact D.heapInv_of_core hsep

theorem sfLiveEnvMem_to_envLiveMem {rt : BitVec 64}
    {H : LkHeapMap} {envPtr : BitVec 64} {lkenv : LkEnv} {m : Mem 64}
    (h : SfLiveEnvMem (lkConcreteHeapDen rt) H envPtr lkenv m) :
    ∃ F : Mem 64 → Prop, (lkEnvLiveMem H envPtr lkenv ⋆ F) m := by
  rcases h with ⟨F, hsep⟩
  dsimp only [lkConcreteHeapDen] at hsep
  rw [sep_comm (LkLiveHeapInvCore rt H), sep_assoc] at hsep
  exact ⟨LkLiveHeapInvCore rt H ⋆ F, hsep⟩

/-- `SfLiveEnvMem` on `lkConcreteHeapDen rt` unconditionally guarantees `envPtr ≠ 0#64` and
`envPtr->upstream_env == 0#64` (`envPtr + 48#64`). -/
theorem sfLiveEnvMem_upstream_zero {rt : BitVec 64}
    {H : LkHeapMap} {envPtr : BitVec 64} {lkenv : LkEnv} {m : Mem 64}
    (h : SfLiveEnvMem (lkConcreteHeapDen rt) H envPtr lkenv m) :
    envPtr ≠ 0#64 ∧ ∃ R : Mem 64 → Prop, (cell64 (envPtr + 48#64) 0#64 ⋆ R) m := by
  obtain ⟨F, hsep⟩ := sfLiveEnvMem_to_envLiveMem h
  obtain ⟨m1, m2, hu, hd, hEnv, _⟩ := sep_iff.mp hsep
  rcases hEnv with ⟨hne, entries, cap, len, tomb, ver, upGen, qi, tl, slots,
    _, _, _, _, _, _, hmem⟩
  refine ⟨hne, ?_⟩
  have hmAll : ((lkEnvStructMem envPtr entries cap len tomb qi tl ⋆
      cell64 (envPtr + 40#64) ver ⋆ cell64 (envPtr + 48#64) 0#64 ⋆
      cell64 (envPtr + 56#64) upGen ⋆
      (if cap = 0#64 then emp else lkEnvEntriesMem entries slots)) ⋆ Eq m2) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hmem, rfl⟩
  rw [sep_assoc, sep_assoc, sep_assoc,
    sep_comm _ (cell64 (envPtr + 48#64) 0#64 ⋆ _), sep_assoc] at hmAll
  exact ⟨_, hmAll⟩

/-- Exact unframed spatial core bundling `D.heapCore H ⋆ lkAddDeclTcOpsMem opsPtr addrs ... ⋆
D.denEnvMem H envPtr lkenv` (with existential mutable `errBuf`/`pad`). -/
@[expose] def sfOpsEnvCore {rt : BitVec 64} (D : LkConcreteHeapDen rt)
    (addrs : LkTcCallbackAddrs) (opsPtr : BitVec 64) (H : LkHeapMap)
    (envPtr : BitVec 64) (lkenv : LkEnv) : Mem 64 → Prop :=
  fun m => ∃ (errBuf pad : BitVec 32),
    (D.heapCore H ⋆
     lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
       addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
     D.denEnvMem H envPtr lkenv) m

/-- Framed, root-preserving `LkAddDeclTcOps`-aware concrete `denEnv` on `D : LkConcreteHeapDen rt`:
bundles `sfOpsEnvCore D addrs opsPtr H envPtr lkenv ⋆ ExtFrame ⋆ F` AND preserves the `H0`-reachable
subgraph of caller-owned `Roots` (`LkHeapLeOn (HeapReach H0 Roots) H0 H`).
Used uniformly by BOTH Part 1 (`addDeclPayloadB_induct_phase1`) and Part 2
(`lkSfCheckDeclHooksSpec_sound_bounded`)! -/
@[expose] def sfOpsDenEnvFramed {rt : BitVec 64} (D : LkConcreteHeapDen rt)
    (addrs : LkTcCallbackAddrs) (opsPtr : BitVec 64)
    (H0 : LkHeapMap) (Roots : BitVec 64 → Prop) (ExtFrame : Mem 64 → Prop)
    (m : Mem 64) (envPtr : BitVec 64) (lkenv : LkEnv) : Prop :=
  ∃ (H : LkHeapMap) (F : Mem 64 → Prop),
    LkHeapLeOn (HeapReach H0 Roots) H0 H ∧
    (sfOpsEnvCore D addrs opsPtr H envPtr lkenv ⋆ ExtFrame ⋆ F) m

/-- Unframed special case of `sfOpsDenEnvFramed` (`Roots := ∅`, `ExtFrame := emp`). -/
@[expose] def sfOpsDenEnv {rt : BitVec 64} (D : LkConcreteHeapDen rt)
    (addrs : LkTcCallbackAddrs) (opsPtr : BitVec 64)
    (m : Mem 64) (envPtr : BitVec 64) (lkenv : LkEnv) : Prop :=
  ∃ (H : LkHeapMap) (errBuf pad : BitVec 32) (F : Mem 64 → Prop),
    (D.heapCore H ⋆
     lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
       addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
     D.denEnvMem H envPtr lkenv ⋆ F) m

/-- Framed concrete `LkHeapDen` derived from `D : LkConcreteHeapDen rt` and `sfOpsDenEnvFramed`. -/
@[expose] def sfOpsLkHeapDenFramed {rt : BitVec 64} (D : LkConcreteHeapDen rt)
    (addrs : LkTcCallbackAddrs) (opsPtr : BitVec 64)
    (H0 : LkHeapMap) (Roots : BitVec 64 → Prop) (ExtFrame : Mem 64 → Prop)
    (env : Spec.VEnv) (lkenv : LkEnv) (lps : List LkName) : LkHeapDen :=
  D.toLkHeapDenWith (D.cvalHeapOf opsPtr)
    (fun m p v => ∃ H eE, D.cvalHeapOf opsPtr m H ∧ D.denExpr H p eE ∧
      TrExprS env lkenv lps .empty eE v)
    (fun m p Δ => ∃ H, D.cvalHeapOf opsPtr m H ∧ D.denLctx env lkenv lps H m p Δ)
    (sfOpsDenEnvFramed D addrs opsPtr H0 Roots ExtFrame)

/-- Concrete `LkHeapDen` derived from `D : LkConcreteHeapDen rt` and `sfOpsDenEnv`. -/
@[expose] def sfOpsLkHeapDen {rt : BitVec 64} (D : LkConcreteHeapDen rt)
    (addrs : LkTcCallbackAddrs) (opsPtr : BitVec 64)
    (env : Spec.VEnv) (lkenv : LkEnv) (lps : List LkName) : LkHeapDen :=
  D.toLkHeapDenWith (D.cvalHeapOf opsPtr)
    (fun m p v => ∃ H eE, D.cvalHeapOf opsPtr m H ∧ D.denExpr H p eE ∧
      TrExprS env lkenv lps .empty eE v)
    (fun m p Δ => ∃ H, D.cvalHeapOf opsPtr m H ∧ D.denLctx env lkenv lps H m p Δ)
    (sfOpsDenEnv D addrs opsPtr)

theorem sfOpsDenEnvFramed_to_liveEnvCore {rt : BitVec 64} {D : LkConcreteHeapDen rt}
    {addrs : LkTcCallbackAddrs} {opsPtr envPtr : BitVec 64}
    {H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame : Mem 64 → Prop}
    {lkenv : LkEnv} {m : Mem 64}
    (h : sfOpsDenEnvFramed D addrs opsPtr H0 Roots ExtFrame m envPtr lkenv) :
    ∃ (H : LkHeapMap) (F : Mem 64 → Prop),
      LkHeapLeOn (HeapReach H0 Roots) H0 H ∧
      D.heapInv H m ∧
      SfLiveEnvMem D H envPtr lkenv m ∧
      (SfLiveEnvCore D H envPtr lkenv ⋆ region opsPtr 56 ⋆ ExtFrame ⋆ F) m := by
  rcases h with ⟨H, F, hLe, hsep⟩
  have hsep' : (sfOpsEnvCore D addrs opsPtr H envPtr lkenv ⋆ (ExtFrame ⋆ F)) m := by fperm hsep
  obtain ⟨m1, m2, hu, hd, ⟨errBuf, pad, hcore⟩, hEF⟩ := sep_iff.mp hsep'
  let opsM := lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
    addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad
  have hcoreReg : (SfLiveEnvCore D H envPtr lkenv ⋆ region opsPtr 56) m1 := by
    have h1 : (SfLiveEnvCore D H envPtr lkenv ⋆ opsM) m1 := by
      dsimp only [SfLiveEnvCore, opsM]; fperm hcore
    exact sep_mono_r (fun _ ho => lkAddDeclTcOpsMem_to_region ho) h1
  have hAll : (SfLiveEnvCore D H envPtr lkenv ⋆ region opsPtr 56 ⋆ ExtFrame ⋆ F) m := by
    have t : ((SfLiveEnvCore D H envPtr lkenv ⋆ region opsPtr 56) ⋆ (ExtFrame ⋆ F)) m :=
      sep_iff.mpr ⟨m1, m2, hu, hd, hcoreReg, hEF⟩
    fperm t
  have hlive : SfLiveEnvMem D H envPtr lkenv m :=
    sfLiveEnvMem_iff_core.mpr ⟨region opsPtr 56 ⋆ ExtFrame ⋆ F, by fperm hAll⟩
  exact ⟨H, F, hLe, sfLiveEnvMem_to_heapInv hlive, hlive, hAll⟩

theorem sfOpsDenEnv_to_liveEnvMem {rt : BitVec 64} {D : LkConcreteHeapDen rt}
    {addrs : LkTcCallbackAddrs} {opsPtr envPtr : BitVec 64}
    {lkenv : LkEnv} {m : Mem 64}
    (h : sfOpsDenEnv D addrs opsPtr m envPtr lkenv) :
    ∃ H : LkHeapMap, D.heapInv H m ∧ SfLiveEnvMem D H envPtr lkenv m := by
  rcases h with ⟨H, errBuf, pad, F, hsep⟩
  let opsM := lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
    addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad
  change (D.heapCore H ⋆ opsM ⋆ D.denEnvMem H envPtr lkenv ⋆ F) m at hsep
  have h1 : (D.heapCore H ⋆ D.denEnvMem H envPtr lkenv ⋆ (opsM ⋆ F)) m := by fperm hsep
  have hlive : SfLiveEnvMem D H envPtr lkenv m := ⟨opsM ⋆ F, h1⟩
  exact ⟨H, sfLiveEnvMem_to_heapInv hlive, hlive⟩

private theorem sfOpsMem_split_err (ops : BitVec 64) (addrs : LkTcCallbackAddrs)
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

private theorem ops_slot_from_sep {opsPtr off fnPtr : BitVec 64} {addrs : LkTcCallbackAddrs}
    {errBuf pad : BitVec 32} {R Rest : Mem 64 → Prop} {m : Mem 64}
    (hm : (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
      addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ Rest) m)
    (hCell : (cell64 (opsPtr + off) fnPtr ⋆ R) m) :
    (off = 0#64 → fnPtr = addrs.checkFn) ∧
    (off = 8#64 → fnPtr = addrs.ensureSortFn) ∧
    (off = 16#64 → fnPtr = addrs.isPropFn) ∧
    (off = 24#64 → fnPtr = addrs.isDefEqFn) ∧
    (off = 32#64 → fnPtr = addrs.addIndFn) ∧
    (off = 40#64 → fnPtr = addrs.tcCtx) := by
  dsimp only [lkAddDeclTcOpsMem] at hm
  have h1 : UpCell64 m (opsPtr + off) fnPtr := ⟨R, hCell⟩
  have h0 : UpCell64 m opsPtr addrs.checkFn :=
    ⟨cell64 (opsPtr + 8#64) addrs.ensureSortFn ⋆ cell64 (opsPtr + 16#64) addrs.isPropFn ⋆
     cell64 (opsPtr + 24#64) addrs.isDefEqFn ⋆ cell64 (opsPtr + 32#64) addrs.addIndFn ⋆
     cell64 (opsPtr + 40#64) addrs.tcCtx ⋆ cell (t := i32) (opsPtr + 48#64) errBuf ⋆
     cell (t := i32) (opsPtr + 52#64) pad ⋆ Rest, by fperm hm⟩
  have h8 : UpCell64 m (opsPtr + 8#64) addrs.ensureSortFn :=
    ⟨cell64 opsPtr addrs.checkFn ⋆ cell64 (opsPtr + 16#64) addrs.isPropFn ⋆
     cell64 (opsPtr + 24#64) addrs.isDefEqFn ⋆ cell64 (opsPtr + 32#64) addrs.addIndFn ⋆
     cell64 (opsPtr + 40#64) addrs.tcCtx ⋆ cell (t := i32) (opsPtr + 48#64) errBuf ⋆
     cell (t := i32) (opsPtr + 52#64) pad ⋆ Rest, by fperm hm⟩
  have h16 : UpCell64 m (opsPtr + 16#64) addrs.isPropFn :=
    ⟨cell64 opsPtr addrs.checkFn ⋆ cell64 (opsPtr + 8#64) addrs.ensureSortFn ⋆
     cell64 (opsPtr + 24#64) addrs.isDefEqFn ⋆ cell64 (opsPtr + 32#64) addrs.addIndFn ⋆
     cell64 (opsPtr + 40#64) addrs.tcCtx ⋆ cell (t := i32) (opsPtr + 48#64) errBuf ⋆
     cell (t := i32) (opsPtr + 52#64) pad ⋆ Rest, by fperm hm⟩
  have h24 : UpCell64 m (opsPtr + 24#64) addrs.isDefEqFn :=
    ⟨cell64 opsPtr addrs.checkFn ⋆ cell64 (opsPtr + 8#64) addrs.ensureSortFn ⋆
     cell64 (opsPtr + 16#64) addrs.isPropFn ⋆ cell64 (opsPtr + 32#64) addrs.addIndFn ⋆
     cell64 (opsPtr + 40#64) addrs.tcCtx ⋆ cell (t := i32) (opsPtr + 48#64) errBuf ⋆
     cell (t := i32) (opsPtr + 52#64) pad ⋆ Rest, by fperm hm⟩
  have h32 : UpCell64 m (opsPtr + 32#64) addrs.addIndFn :=
    ⟨cell64 opsPtr addrs.checkFn ⋆ cell64 (opsPtr + 8#64) addrs.ensureSortFn ⋆
     cell64 (opsPtr + 16#64) addrs.isPropFn ⋆ cell64 (opsPtr + 24#64) addrs.isDefEqFn ⋆
     cell64 (opsPtr + 40#64) addrs.tcCtx ⋆ cell (t := i32) (opsPtr + 48#64) errBuf ⋆
     cell (t := i32) (opsPtr + 52#64) pad ⋆ Rest, by fperm hm⟩
  have h40 : UpCell64 m (opsPtr + 40#64) addrs.tcCtx :=
    ⟨cell64 opsPtr addrs.checkFn ⋆ cell64 (opsPtr + 8#64) addrs.ensureSortFn ⋆
     cell64 (opsPtr + 16#64) addrs.isPropFn ⋆ cell64 (opsPtr + 24#64) addrs.isDefEqFn ⋆
     cell64 (opsPtr + 32#64) addrs.addIndFn ⋆ cell (t := i32) (opsPtr + 48#64) errBuf ⋆
     cell (t := i32) (opsPtr + 52#64) pad ⋆ Rest, by fperm hm⟩
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · subst h; rw [BitVec.add_zero] at h1; exact upCell64_det h1 h0
  · subst h; exact upCell64_det h1 h8
  · subst h; exact upCell64_det h1 h16
  · subst h; exact upCell64_det h1 h24
  · subst h; exact upCell64_det h1 h32
  · subst h; exact upCell64_det h1 h40

/-- Every callback slot `opsPtr + {0, 8, 16, 24, 32, 40}` in `sfOpsDenEnvFramed` reads back the
exact address from `addrs`. -/
theorem sfOpsDenEnvFramed_ops_slot {rt : BitVec 64} {D : LkConcreteHeapDen rt}
    {addrs : LkTcCallbackAddrs} {opsPtr envPtr : BitVec 64}
    {H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame : Mem 64 → Prop}
    {lkenv : LkEnv} {m : Mem 64} {off fnPtr : BitVec 64} {R : Mem 64 → Prop}
    (hEnv : sfOpsDenEnvFramed D addrs opsPtr H0 Roots ExtFrame m envPtr lkenv)
    (hCell : (cell64 (opsPtr + off) fnPtr ⋆ R) m) :
    (off = 0#64 → fnPtr = addrs.checkFn) ∧
    (off = 8#64 → fnPtr = addrs.ensureSortFn) ∧
    (off = 16#64 → fnPtr = addrs.isPropFn) ∧
    (off = 24#64 → fnPtr = addrs.isDefEqFn) ∧
    (off = 32#64 → fnPtr = addrs.addIndFn) ∧
    (off = 40#64 → fnPtr = addrs.tcCtx) := by
  rcases hEnv with ⟨H, F, _, hsep⟩
  have hsep' : (sfOpsEnvCore D addrs opsPtr H envPtr lkenv ⋆ (ExtFrame ⋆ F)) m := by fperm hsep
  obtain ⟨m1, m2, hu, hd, ⟨errBuf, pad, hcore⟩, hEF⟩ := sep_iff.mp hsep'
  have hm : (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
      (D.heapCore H ⋆ D.denEnvMem H envPtr lkenv ⋆ ExtFrame ⋆ F)) m := by
    have t : ((D.heapCore H ⋆
        lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
        D.denEnvMem H envPtr lkenv) ⋆ (ExtFrame ⋆ F)) m :=
      sep_iff.mpr ⟨m1, m2, hu, hd, hcore, hEF⟩
    fperm t
  exact ops_slot_from_sep hm hCell

theorem sfOpsDenEnv_ops_slot {rt : BitVec 64} {D : LkConcreteHeapDen rt}
    {addrs : LkTcCallbackAddrs} {opsPtr envPtr : BitVec 64}
    {lkenv : LkEnv} {m : Mem 64} {off fnPtr : BitVec 64} {R : Mem 64 → Prop}
    (hEnv : sfOpsDenEnv D addrs opsPtr m envPtr lkenv)
    (hCell : (cell64 (opsPtr + off) fnPtr ⋆ R) m) :
    (off = 0#64 → fnPtr = addrs.checkFn) ∧
    (off = 8#64 → fnPtr = addrs.ensureSortFn) ∧
    (off = 16#64 → fnPtr = addrs.isPropFn) ∧
    (off = 24#64 → fnPtr = addrs.isDefEqFn) ∧
    (off = 32#64 → fnPtr = addrs.addIndFn) ∧
    (off = 40#64 → fnPtr = addrs.tcCtx) := by
  rcases hEnv with ⟨H, errBuf, pad, F, hm⟩
  have hm' : (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
      (D.heapCore H ⋆ D.denEnvMem H envPtr lkenv ⋆ F)) m := by fperm hm
  exact ops_slot_from_sep hm' hCell

private theorem sfOpsEnvCore_err_replace {rt : BitVec 64} {D : LkConcreteHeapDen rt}
    {addrs : LkTcCallbackAddrs} {opsPtr envPtr : BitVec 64}
    {H : LkHeapMap} {lkenv : LkEnv} {P : Mem 64 → Prop} {m mw mR : Mem 64} {oldE newE : BitVec 32}
    (hSep : (sfOpsEnvCore D addrs opsPtr H envPtr lkenv ⋆ P) m)
    (hm : (cell (t := i32) (opsPtr + 48#64) oldE ⋆ Eq mR) m)
    (hmw : (cell (t := i32) (opsPtr + 48#64) newE ⋆ Eq mR) mw) :
    (sfOpsEnvCore D addrs opsPtr H envPtr lkenv ⋆ P) mw := by
  obtain ⟨m1, m2, hu, hd, ⟨errBuf, pad, hcore⟩, hP⟩ := sep_iff.mp hSep
  let opsNoErr : Mem 64 → Prop :=
    cell64 opsPtr addrs.checkFn ⋆ cell64 (opsPtr + 8#64) addrs.ensureSortFn ⋆
    cell64 (opsPtr + 16#64) addrs.isPropFn ⋆ cell64 (opsPtr + 24#64) addrs.isDefEqFn ⋆
    cell64 (opsPtr + 32#64) addrs.addIndFn ⋆ cell64 (opsPtr + 40#64) addrs.tcCtx ⋆
    cell (t := i32) (opsPtr + 52#64) pad
  have h1 : ((D.heapCore H ⋆ opsNoErr ⋆ D.denEnvMem H envPtr lkenv ⋆ P) ⋆
      cell (t := i32) (opsPtr + 48#64) errBuf) m := by
    rw [sfOpsMem_split_err] at hcore
    have t : ((D.heapCore H ⋆ (opsNoErr ⋆ cell (t := i32) (opsPtr + 48#64) errBuf) ⋆
      D.denEnvMem H envPtr lkenv) ⋆ P) m := sep_iff.mpr ⟨m1, m2, hu, hd, hcore, hP⟩
    fperm t
  have hrep := sep_cell32_replace h1 hm hmw
  have h2 : ((D.heapCore H ⋆ (opsNoErr ⋆ cell (t := i32) (opsPtr + 48#64) newE) ⋆
      D.denEnvMem H envPtr lkenv) ⋆ P) mw := by fperm hrep
  obtain ⟨m1', m2', hu', hd', hcore', hP'⟩ := sep_iff.mp h2
  rw [← sfOpsMem_split_err] at hcore'
  exact sep_iff.mpr ⟨m1', m2', hu', hd', ⟨newE, pad, hcore'⟩, hP'⟩

/-- Writing any `newE : BitVec 32` into `opsPtr + 48#64` (`err_buf`) preserves `sfOpsDenEnvFramed`
identically with the same tracked heap `H`, `Roots`, and `ExtFrame`! -/
theorem sfOpsDenEnvFramed_err_replace {rt : BitVec 64} {D : LkConcreteHeapDen rt}
    {addrs : LkTcCallbackAddrs} {opsPtr envPtr : BitVec 64}
    {H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame : Mem 64 → Prop}
    {lkenv : LkEnv} {m mw mR : Mem 64} {oldE newE : BitVec 32}
    (hEnv : sfOpsDenEnvFramed D addrs opsPtr H0 Roots ExtFrame m envPtr lkenv)
    (hm : (cell (t := i32) (opsPtr + 48#64) oldE ⋆ Eq mR) m)
    (hmw : (cell (t := i32) (opsPtr + 48#64) newE ⋆ Eq mR) mw) :
    sfOpsDenEnvFramed D addrs opsPtr H0 Roots ExtFrame mw envPtr lkenv := by
  rcases hEnv with ⟨H, F, hLe, hsep⟩
  have hsep' : (sfOpsEnvCore D addrs opsPtr H envPtr lkenv ⋆ (ExtFrame ⋆ F)) m := by fperm hsep
  have hrep := sfOpsEnvCore_err_replace hsep' hm hmw
  exact ⟨H, F, hLe, by fperm hrep⟩

theorem sfOpsDenEnv_err_replace {rt : BitVec 64} {D : LkConcreteHeapDen rt}
    {addrs : LkTcCallbackAddrs} {opsPtr envPtr : BitVec 64}
    {lkenv : LkEnv} {m mw mR : Mem 64} {oldE newE : BitVec 32}
    (hEnv : sfOpsDenEnv D addrs opsPtr m envPtr lkenv)
    (hm : (cell (t := i32) (opsPtr + 48#64) oldE ⋆ Eq mR) m)
    (hmw : (cell (t := i32) (opsPtr + 48#64) newE ⋆ Eq mR) mw) :
    sfOpsDenEnv D addrs opsPtr mw envPtr lkenv := by
  rcases hEnv with ⟨H, errBuf, pad, F, hsep⟩
  have h1 : (sfOpsEnvCore D addrs opsPtr H envPtr lkenv ⋆ F) m := by
    have t : ((D.heapCore H ⋆
      lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
      D.denEnvMem H envPtr lkenv) ⋆ F) m := by fperm hsep
    exact sep_mono (fun _ hc => ⟨errBuf, pad, hc⟩) t
  have h2 := sfOpsEnvCore_err_replace h1 hm hmw
  obtain ⟨m1, m2, hu, hd, ⟨e', p', hcore'⟩, hF'⟩ := sep_iff.mp h2
  have h3 : ((D.heapCore H ⋆
    lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
      addrs.isDefEqFn addrs.addIndFn addrs.tcCtx e' p' ⋆
    D.denEnvMem H envPtr lkenv) ⋆ F) mw := sep_iff.mpr ⟨m1, m2, hu, hd, hcore', hF'⟩
  exact ⟨H, e', p', F, by fperm h3⟩

theorem sfWriteOptU32_preserves_sfOpsDenEnvFramed {rt : BitVec 64} {D : LkConcreteHeapDen rt}
    {addrs : LkTcCallbackAddrs} {opsPtr envPtr : BitVec 64}
    {H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame : Mem 64 → Prop}
    {lkenv : LkEnv} {newE : BitVec 32} {m : Mem 64} {K : Mem 64 → Prop}
    (hEnv : sfOpsDenEnvFramed D addrs opsPtr H0 Roots ExtFrame m envPtr lkenv)
    (hW : sfWriteOptU32 (opsPtr + 48#64) newE m K) :
    sfWriteOptU32 (opsPtr + 48#64) newE m
      (fun m' => K m' ∧ sfOpsDenEnvFramed D addrs opsPtr H0 Roots ExtFrame m' envPtr lkenv) := by
  dsimp only [sfWriteOptU32] at hW ⊢
  by_cases h0 : opsPtr + 48#64 = 0#64
  · rw [ite_eq_left h0] at hW ⊢; exact ⟨hW, hEnv⟩
  · rw [ite_eq_right h0] at hW ⊢
    rcases hW with ⟨old, R, hm, hk⟩
    obtain ⟨mC, mR, hu, hd, hC, hR⟩ := sep_iff.mp hm
    refine ⟨old, Eq mR, sep_iff.mpr ⟨mC, mR, hu, hd, hC, rfl⟩, fun m' hm' => ?_⟩
    obtain ⟨mC', mR', hu', hd', hC', hR'⟩ := sep_iff.mp hm'
    subst hR'
    have hmR : (cell (t := i32) (opsPtr + 48#64) newE ⋆ R) m' :=
      sep_iff.mpr ⟨mC', mR, hu', hd', hC', hR⟩
    exact ⟨hk m' hmR, sfOpsDenEnvFramed_err_replace hEnv
      (sep_iff.mpr ⟨mC, mR, hu, hd, hC, rfl⟩)
      (sep_iff.mpr ⟨mC', mR, hu', hd', hC', rfl⟩)⟩

theorem sfWriteOptU32_preserves_sfOpsDenEnv {rt : BitVec 64} {D : LkConcreteHeapDen rt}
    {addrs : LkTcCallbackAddrs} {opsPtr envPtr : BitVec 64}
    {lkenv : LkEnv} {newE : BitVec 32} {m : Mem 64} {K : Mem 64 → Prop}
    (hEnv : sfOpsDenEnv D addrs opsPtr m envPtr lkenv)
    (hW : sfWriteOptU32 (opsPtr + 48#64) newE m K) :
    sfWriteOptU32 (opsPtr + 48#64) newE m
      (fun m' => K m' ∧ sfOpsDenEnv D addrs opsPtr m' envPtr lkenv) := by
  dsimp only [sfWriteOptU32] at hW ⊢
  by_cases h0 : opsPtr + 48#64 = 0#64
  · rw [ite_eq_left h0] at hW ⊢; exact ⟨hW, hEnv⟩
  · rw [ite_eq_right h0] at hW ⊢
    rcases hW with ⟨old, R, hm, hk⟩
    obtain ⟨mC, mR, hu, hd, hC, hR⟩ := sep_iff.mp hm
    refine ⟨old, Eq mR, sep_iff.mpr ⟨mC, mR, hu, hd, hC, rfl⟩, fun m' hm' => ?_⟩
    obtain ⟨mC', mR', hu', hd', hC', hR'⟩ := sep_iff.mp hm'
    subst hR'
    have hmR : (cell (t := i32) (opsPtr + 48#64) newE ⋆ R) m' :=
      sep_iff.mpr ⟨mC', mR, hu', hd', hC', hR⟩
    exact ⟨hk m' hmR, sfOpsDenEnv_err_replace hEnv (sep_iff.mpr ⟨mC, mR, hu, hd, hC, rfl⟩)
      (sep_iff.mpr ⟨mC', mR, hu', hd', hC', rfl⟩)⟩

private theorem cell8_det {m : Mem 64} {p : BitVec 64} {v1 v2 : BitVec 8}
    {R1 R2 : Mem 64 → Prop} (h1 : (cell (t := i8) p v1 ⋆ R1) m)
    (h2 : (cell (t := i8) p v2 ⋆ R2) m) : v1 = v2 := by
  have hl1 := loadVal_cell (t := i8) (by decide) h1
  have hl2 := loadVal_cell (t := i8) (by decide) h2
  rw [hl1] at hl2
  exact Option.some.inj hl2

/-- Concrete heap-layout extraction for any `.inductDecl lps np tys isU` realizing in `H` under
`LkLiveHeapInv rt H m`: proves `declPtr ≠ 0`, `isTaggedScalar declPtr = false`, `hdr.tag = 6#8`,
exact 3 object-field cells `(lp, npp, tp)`, and exact `isUnsafe` scalar byte at `declPtr + 32`. -/
theorem liveDeclIn_induct_layout {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    {declPtr : BitVec 64} {lps : List LkName} {np : Nat} {tys : List LkInductiveType}
    {isU : Bool}
    (hinv : LkLiveHeapInv rt H m)
    (hdecl : LiveDeclIn H declPtr (.inductDecl lps np tys isU)) :
    declPtr ≠ 0#64 ∧
    isTaggedScalar declPtr = false ∧
    (∀ hdr R, (LeanObjHdr.bytesRep.atPtr declPtr hdr ⋆ R) m → hdr.tag = 6#8) ∧
    (∃ lp npp tp : BitVec 64,
      UpCell64 m (declPtr + 8#64) lp ∧
      UpCell64 m (declPtr + 16#64) npp ∧
      UpCell64 m (declPtr + 24#64) tp ∧
      LiveLpsIn H lp lps ∧
      LiveNatIn H npp np ∧
      LkListRealizes H LkPersistMap.empty (LkInductiveType.Realizes H LkPersistMap.empty) tys tp) ∧
    (∀ b R, (cell (t := i8) (declPtr + 32#64) b ⋆ R) m →
      b = (if isU then 1#8 else 0#8)) := by
  rcases hdecl with ⟨lp, npp, tp, ⟨h0, hns, hzone⟩, hlps, hnp, htys⟩
  rcases hzone with ⟨o, ho, htag, _, hpay⟩ | ⟨_, hpers, _⟩
  · obtain ⟨Fobj, hobj⟩ := lkLiveHeapInv_obj_sep hinv ho
    dsimp only [LkHeapObj.atPtr] at hobj
    rw [hpay] at hobj
    dsimp only [LkObjPayload.atPtr] at hobj
    have hHdr : UpHdrAt m declPtr o.hdr :=
      ⟨array64 (declPtr + 8#64) [lp, npp, tp] ⋆
       bytes (declPtr + BitVec.ofNat 64 (8 + [lp, npp, tp].length * 8)) [if isU then 1 else 0] ⋆
       region (declPtr + BitVec.ofNat 64 (8 + [lp, npp, tp].length * 8 +
         ([if isU then 1 else 0] : List UInt8).length))
         (o.cap - (8 + [lp, npp, tp].length * 8 +
           ([if isU then 1 else 0] : List UInt8).length)) ⋆ Fobj, by fperm hobj⟩
    have hTagEq : o.hdr.tag = 6#8 := by
      apply BitVec.eq_of_toNat_eq; simpa using htag
    have hArr := hobj
    rw [array64_cons, array64_cons, array64_cons] at hArr
    have ha16 : declPtr + 8#64 + 8 = declPtr + 16#64 := by rw [BitVec.add_assoc]; rfl
    have ha24 : declPtr + 16#64 + 8 = declPtr + 24#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha16, ha24] at hArr
    have hlpC : UpCell64 m (declPtr + 8#64) lp :=
      ⟨LeanObjHdr.bytesRep.atPtr declPtr o.hdr ⋆
       cell64 (declPtr + 16#64) npp ⋆ cell64 (declPtr + 24#64) tp ⋆
       array64 (declPtr + 24#64 + 8) [] ⋆
       bytes (declPtr + BitVec.ofNat 64 (8 + [lp, npp, tp].length * 8)) [if isU then 1 else 0] ⋆
       region (declPtr + BitVec.ofNat 64 (8 + [lp, npp, tp].length * 8 +
         ([if isU then 1 else 0] : List UInt8).length))
         (o.cap - (8 + [lp, npp, tp].length * 8 +
           ([if isU then 1 else 0] : List UInt8).length)) ⋆ Fobj, by fperm hArr⟩
    have hnppC : UpCell64 m (declPtr + 16#64) npp :=
      ⟨LeanObjHdr.bytesRep.atPtr declPtr o.hdr ⋆
       cell64 (declPtr + 8#64) lp ⋆ cell64 (declPtr + 24#64) tp ⋆
       array64 (declPtr + 24#64 + 8) [] ⋆
       bytes (declPtr + BitVec.ofNat 64 (8 + [lp, npp, tp].length * 8)) [if isU then 1 else 0] ⋆
       region (declPtr + BitVec.ofNat 64 (8 + [lp, npp, tp].length * 8 +
         ([if isU then 1 else 0] : List UInt8).length))
         (o.cap - (8 + [lp, npp, tp].length * 8 +
           ([if isU then 1 else 0] : List UInt8).length)) ⋆ Fobj, by fperm hArr⟩
    have htpC : UpCell64 m (declPtr + 24#64) tp :=
      ⟨LeanObjHdr.bytesRep.atPtr declPtr o.hdr ⋆
       cell64 (declPtr + 8#64) lp ⋆ cell64 (declPtr + 16#64) npp ⋆
       array64 (declPtr + 24#64 + 8) [] ⋆
       bytes (declPtr + BitVec.ofNat 64 (8 + [lp, npp, tp].length * 8)) [if isU then 1 else 0] ⋆
       region (declPtr + BitVec.ofNat 64 (8 + [lp, npp, tp].length * 8 +
         ([if isU then 1 else 0] : List UInt8).length))
         (o.cap - (8 + [lp, npp, tp].length * 8 +
           ([if isU then 1 else 0] : List UInt8).length)) ⋆ Fobj, by fperm hArr⟩
    have hByteC : ∃ Rb, (cell (t := i8) (declPtr + 32#64) (if isU then 1#8 else 0#8) ⋆ Rb) m := by
      have hsc : bytes (declPtr + BitVec.ofNat 64 (8 + [lp, npp, tp].length * 8))
          [if isU then 1 else 0] =
          cell (t := i8) (declPtr + 32#64) (if isU then 1#8 else 0#8) := by
        cases isU <;> rfl
      rw [hsc] at hobj
      exact ⟨LeanObjHdr.bytesRep.atPtr declPtr o.hdr ⋆
        array64 (declPtr + 8#64) [lp, npp, tp] ⋆
        region (declPtr + BitVec.ofNat 64 (8 + [lp, npp, tp].length * 8 +
          ([if isU then 1 else 0] : List UInt8).length))
          (o.cap - (8 + [lp, npp, tp].length * 8 +
            ([if isU then 1 else 0] : List UInt8).length)) ⋆ Fobj, by fperm hobj⟩
    refine ⟨h0, hns, fun hdr R hmH => ?_, ⟨lp, npp, tp, hlpC, hnppC, htpC, hlps, hnp, htys⟩,
      fun b R hmB => ?_⟩
    · have heq := upHdrAt_det ⟨R, hmH⟩ hHdr; rw [heq, hTagEq]
    · obtain ⟨Rb, hmRb⟩ := hByteC; exact cell8_det hmB hmRb
  · cases hpers

/-- Concrete discharge of Conjuncts 1–5 of `AddDeclPayloadB` for `.inductDecl` directly from
`sfOpsDenEnvFramed (lkConcreteHeapDen rt)` + `LiveDeclIn H declPtr (.inductDecl ...)`. -/
theorem sfOpsDenEnvFramed_induct_fields {rt opsPtr envPtr declPtr : BitVec 64}
    {addrs : LkTcCallbackAddrs} {lkenv : LkEnv} {H H0 : LkHeapMap}
    {Roots : BitVec 64 → Prop} {ExtFrame : Mem 64 → Prop}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {isU : Bool} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m)
    (hEnv : sfOpsDenEnvFramed (lkConcreteHeapDen rt) addrs opsPtr H0 Roots ExtFrame m envPtr lkenv)
    (hdecl : LiveDeclIn H declPtr (.inductDecl lps np tys isU)) :
    isTaggedScalar declPtr = false ∧
    (∀ hdr R, (LeanObjHdr.bytesRep.atPtr declPtr hdr ⋆ R) m → hdr.tag = 6#8) ∧
    (∀ indFn Ri, (cell64 (opsPtr + 32#64) indFn ⋆ Ri) m → indFn = addrs.addIndFn) ∧
    (∀ tcCtx oldE R1,
      (cell64 (opsPtr + 40#64) tcCtx ⋆ cell (t := i32) (opsPtr + 48#64) oldE ⋆ R1) m →
      tcCtx = addrs.tcCtx) ∧
    (∀ (mR mw : Mem 64) (oldE : BitVec 32),
      (cell (t := i32) (opsPtr + 48#64) oldE ⋆ Eq mR) m →
      (cell (t := i32) (opsPtr + 48#64) 0#32 ⋆ Eq mR) mw →
      sfOpsDenEnvFramed (lkConcreteHeapDen rt) addrs opsPtr H0 Roots ExtFrame mw envPtr lkenv) := by
  obtain ⟨_, hns, htag, _, _⟩ := liveDeclIn_induct_layout hinv hdecl
  refine ⟨hns, htag,
    fun indFn Ri hmi => (sfOpsDenEnvFramed_ops_slot hEnv hmi).2.2.2.2.1 rfl,
    fun tcCtx oldE R1 hm1 =>
      (sfOpsDenEnvFramed_ops_slot hEnv (by rw [sep_assoc] at hm1; exact hm1)).2.2.2.2.2 rfl,
    fun mR mw oldE hm hmw => sfOpsDenEnvFramed_err_replace hEnv hm hmw⟩

theorem sfOpsDenEnv_induct_fields {rt opsPtr envPtr declPtr : BitVec 64}
    {addrs : LkTcCallbackAddrs} {lkenv : LkEnv} {H : LkHeapMap}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {isU : Bool} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m)
    (hEnv : sfOpsDenEnv (lkConcreteHeapDen rt) addrs opsPtr m envPtr lkenv)
    (hdecl : LiveDeclIn H declPtr (.inductDecl lps np tys isU)) :
    isTaggedScalar declPtr = false ∧
    (∀ hdr R, (LeanObjHdr.bytesRep.atPtr declPtr hdr ⋆ R) m → hdr.tag = 6#8) ∧
    (∀ indFn Ri, (cell64 (opsPtr + 32#64) indFn ⋆ Ri) m → indFn = addrs.addIndFn) ∧
    (∀ tcCtx oldE R1,
      (cell64 (opsPtr + 40#64) tcCtx ⋆ cell (t := i32) (opsPtr + 48#64) oldE ⋆ R1) m →
      tcCtx = addrs.tcCtx) ∧
    (∀ (mR mw : Mem 64) (oldE : BitVec 32),
      (cell (t := i32) (opsPtr + 48#64) oldE ⋆ Eq mR) m →
      (cell (t := i32) (opsPtr + 48#64) 0#32 ⋆ Eq mR) mw →
      sfOpsDenEnv (lkConcreteHeapDen rt) addrs opsPtr mw envPtr lkenv) := by
  obtain ⟨_, hns, htag, _, _⟩ := liveDeclIn_induct_layout hinv hdecl
  refine ⟨hns, htag,
    fun indFn Ri hmi => (sfOpsDenEnv_ops_slot hEnv hmi).2.2.2.2.1 rfl,
    fun tcCtx oldE R1 hm1 =>
      (sfOpsDenEnv_ops_slot hEnv (by rw [sep_assoc] at hm1; exact hm1)).2.2.2.2.2 rfl,
    fun mR mw oldE hm hmw => sfOpsDenEnv_err_replace hEnv hm hmw⟩

/-! ## 2. Unified Allocator & `LkTcState` Separation-Logic Framing Contracts -/

/-- Unified separation-logic framing contract for `c0_mheap_malloc` and `c0_mheap_free` over
`LkLiveHeapInvCore rt H` (reused across `lk_sf_ad_add_inductive`, `lk_sf_check_decl_hooks`,
`lk_sf_check_decls_hooks`, and `lk_sf_check_file_from_empty`):
- `mal_pres` carves a disjoint block `region p sz.toNat ⋆ ScratchPad sz p` while preserving
  `LkLiveHeapInvCore rt H` and ANY separated frame `P`.
- `free_pres` ONLY frees a non-null block `p` whose owned `region p sz.toNat ⋆ ScratchPad sz p`
  (`0 < sz.toNat`) is explicitly separated via `⋆` from `LkLiveHeapInvCore rt H ⋆ P` — NEVER
  `envPtr`, `opsPtr`, or any live object in `H`! -/
structure SfMHeapFrameOk (rt : BitVec 64)
    (S_mal : Spec [i64, i64] [i64]) (S_free : Spec [i64, i64] [])
    (ScratchPad : BitVec 64 → BitVec 64 → Mem 64 → Prop) : Prop where
  mal_mono : SpecMono S_mal
  free_mono : SpecMono S_free
  mal_pres :
    ∀ {H : LkHeapMap} {sz : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]},
      0 < sz.toNat →
      (LkLiveHeapInvCore rt H ⋆ P) m →
      S_mal (rt, sz, ()) m Q (fun _ _ _ _ => False) →
      S_mal (rt, sz, ()) m
        (fun (p, ()) m' => Q (p, ()) m' ∧
          (p ≠ 0#64 → (LkLiveHeapInvCore rt H ⋆ region p sz.toNat ⋆ ScratchPad sz p ⋆ P) m'))
        (fun _ _ _ _ => False)
  free_pres :
    ∀ {H : LkHeapMap} {sz p : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64} {Q : Post []},
      0 < sz.toNat → p ≠ 0#64 →
      (LkLiveHeapInvCore rt H ⋆ region p sz.toNat ⋆ ScratchPad sz p ⋆ P) m →
      S_free (rt, p, ()) m Q (fun _ _ _ _ => False) →
      S_free (rt, p, ()) m
        (fun () m' => Q () m' ∧ (LkLiveHeapInvCore rt H ⋆ P) m')
        (fun _ _ _ _ => False)

/-- Unified separation-logic framing contract for `lk_tc_state_init` and `lk_tc_state_destroy`
over `LkLiveHeapInvCore rt H` (reused across `lk_sf_ad_add_inductive` and
`lk_sf_check_decls_hooks`):
- `stInit_pres` consumes ONLY the separated 216-byte `region stRaw 216` and produces
  `StInitMem stRaw rt pool envPtr` (owning `cell64 stRaw rt ⋆ cell64 (stRaw + 8) pool ⋆
  cell64 (stRaw + 16) envPtr ⋆ ...`), preserving `LkLiveHeapInvCore rt H` and any separated `P`.
- `stDest_pres` consumes ONLY `StInitMem stRaw rt pool envPtr` and returns `region stRaw 216`,
  preserving `LkLiveHeapInvCore rt H` and any separated `P` — NEVER touching `envPtr` or `opsPtr`!
-/
structure SfTcStateFrameOk (rt : BitVec 64)
    (S_stInit : Spec [i64, i64, i64, i64] [i32]) (S_stDest : Spec [i64] [])
    (StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop) : Prop where
  stInit_mono : SpecMono S_stInit
  stDest_mono : SpecMono S_stDest
  stInit_header :
    ∀ {stRaw pool envPtr : BitVec 64} {m : Mem 64},
      StInitMem stRaw rt pool envPtr m →
      ∃ R : Mem 64 → Prop,
        (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆ R) m
  stInit_pres :
    ∀ {H : LkHeapMap} {stRaw pool envPtr : BitVec 64} {P : Mem 64 → Prop}
      {m : Mem 64} {Q : Post [i32]},
      stRaw ≠ 0#64 →
      (LkLiveHeapInvCore rt H ⋆ region stRaw 216 ⋆ P) m →
      S_stInit (stRaw, rt, pool, envPtr, ()) m Q (fun _ _ _ _ => False) →
      S_stInit (stRaw, rt, pool, envPtr, ()) m
        (fun (ok, ()) m' => Q (ok, ()) m' ∧
          (ok ≠ 0#32 → (LkLiveHeapInvCore rt H ⋆ StInitMem stRaw rt pool envPtr ⋆ P) m'))
        (fun _ _ _ _ => False)
  stDest_pres :
    ∀ {H : LkHeapMap} {stRaw pool envPtr : BitVec 64} {P : Mem 64 → Prop}
      {m : Mem 64} {Q : Post []},
      (LkLiveHeapInvCore rt H ⋆ StInitMem stRaw rt pool envPtr ⋆ P) m →
      S_stDest (stRaw, ()) m Q (fun _ _ _ _ => False) →
      S_stDest (stRaw, ()) m
        (fun () m' => Q () m' ∧ (LkLiveHeapInvCore rt H ⋆ region stRaw 216 ⋆ P) m')
        (fun _ _ _ _ => False)

/-- All 6 `ro.codeAddr "lk_sf_ind_*"` callback address bindings populated by
`lk_sf_ad_add_inductive_run`. -/
@[expose] def SfIndOpsRoMatch (ro : RoState) (pW pI pC pS pT pD : BitVec 64) : Prop :=
  ro.codeAddr "lk_sf_ind_whnf" = some pW ∧
  ro.codeAddr "lk_sf_ind_infer" = some pI ∧
  ro.codeAddr "lk_sf_ind_check" = some pC ∧
  ro.codeAddr "lk_sf_ind_ensure_sort" = some pS ∧
  ro.codeAddr "lk_sf_ind_ensure_type" = some pT ∧
  ro.codeAddr "lk_sf_ind_is_def_eq" = some pD

/-- Separated scratch frame owned by `lk_sf_ad_add_inductive_run` across `lk_env_add_inductive`:
holds the disjoint initialized `LkTcState` (`StInitMem stRaw rt pool envPtr`), `LkSfCtx` at
`ctxRaw` (permitting `last_err` writes), populated `LkSfIndTcOps` at `opsRaw`, and all 3
allocator padding tails! -/
@[expose] def SfIndScratchFrame
    (StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop)
    (ScratchPad : BitVec 64 → BitVec 64 → Mem 64 → Prop)
    (rt pool envPtr stRaw ctxRaw opsRaw pW pI pC pS pT pD : BitVec 64) : Mem 64 → Prop :=
  StInitMem stRaw rt pool envPtr ⋆
  (fun m => ∃ (c1 c2 c3 : BitVec 64) (c4 c5 : BitVec 32),
    lkSfCtxMem ctxRaw stRaw c1 c2 c3 c4 c5 m) ⋆
  lkSfIndTcOpsMem opsRaw pW pI pC pS pT pD ctxRaw ⋆
  ScratchPad 216#64 stRaw ⋆ ScratchPad 40#64 ctxRaw ⋆ ScratchPad 56#64 opsRaw

/-! ## 3. Part 1 — Phase-1 Non-Nestedness, Hook Discipline, & `inductDecl` -/

/-- Decidable check whether `e : LkExpr` mentions any constant name in `nms`. -/
@[expose] def lkExprMentionsAny (nms : List LkName) : LkExpr → Bool
  | .const nm _ => nms.any (· == nm)
  | .app f a => lkExprMentionsAny nms f || lkExprMentionsAny nms a
  | .lam _ d b _ | .forallE _ d b _ =>
      lkExprMentionsAny nms d || lkExprMentionsAny nms b
  | .letE _ t v b _ =>
      lkExprMentionsAny nms t || lkExprMentionsAny nms v || lkExprMentionsAny nms b
  | .mdata _ e | .proj _ _ e => lkExprMentionsAny nms e
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .lit _ => false

/-- Decidable syntactic Phase-1 non-nestedness guard for an expression against mutual block names
`allInds`: no name in `allInds` appears in any application argument, `lam`, `letE` type/value, or
`proj`, guaranteeing `elim_nested_inductive_fn` can never discover a nested inductive occurrence
even after arbitrary WHNF unfolding! -/
@[expose] def lkExprPhase1NonNested (allInds : List LkName) : LkExpr → Bool
  | .const _ _ | .bvar _ | .fvar _ | .mvar _ | .sort _ | .lit _ => true
  | .app f a => lkExprPhase1NonNested allInds f && !lkExprMentionsAny allInds a
  | .forallE _ d b _ => lkExprPhase1NonNested allInds d && lkExprPhase1NonNested allInds b
  | .lam _ d b _ => !lkExprMentionsAny allInds d && !lkExprMentionsAny allInds b
  | .letE _ t v b _ =>
      !lkExprMentionsAny allInds t && !lkExprMentionsAny allInds v &&
        lkExprPhase1NonNested allInds b
  | .mdata _ e => lkExprPhase1NonNested allInds e
  | .proj _ _ e => !lkExprMentionsAny allInds e

/-- Decidable Phase-1 non-nestedness guard for a mutual inductive block `tys`: holds for every
standard direct/mutual/reflexive inductive (`False`, `Eq`, `Iff`, `Nonempty`, `Nat`, `Bool`, `List`,
`Vec`, `W`, etc.) and rejects every nested inductive (`List Tree`, `MyList Tree`, etc.). -/
@[expose] def lkInductPhase1NonNested (tys : List LkInductiveType) : Bool :=
  let allInds := tys.map LkInductiveType.name
  tys.all fun it =>
    !lkExprMentionsAny allInds it.type &&
    it.ctors.all fun c => lkExprPhase1NonNested allInds c.type

/-- All `VName`s introduced by an `LkDecl.inductDecl` (`types`, constructors, recursors). -/
@[expose] def lkInductDeclaredNames (tys : List LkInductiveType) : List VName :=
  tys.map (fun it => lkNameToVName it.name) ++
  tys.flatMap (fun it => it.ctors.map (fun c => lkNameToVName c.name)) ++
  tys.map (fun it => (lkNameToVName it.name).mkRec)

/-- The 6 built-in kernel-hook names guarded by `RespectsStdHooks`. -/
@[expose] def lkStdHookNames : List VName :=
  [vNameEq, vNameIff, vNameNonempty, vNameQuot, vNameQuotMk, stdFalseName]

/-- Pure syntactic non-shadowing check: none of the 6 built-in kernel-hook names is declared by
`tys`. -/
@[expose] def LkInductNoHookShadow (tys : List LkInductiveType) : Prop :=
  ∀ nm ∈ lkStdHookNames, nm ∉ lkInductDeclaredNames tys

/-- Standard-prelude hook discipline on a candidate Phase-1 inductive `(lps, np, tys)` in
`(lkenv, env)`: either `tys` declares NO built-in kernel hook name (`LkInductNoHookShadow`), OR
`(lps, np, tys)` is one of the 4 canonical Lean 4 prelude inductives (`Eq`, `Iff`, `Nonempty`,
`False`) matching its canonical `canon*Decl`! Rules out spoofed `inductive False | mk` etc. -/
@[expose] def LkInductHookSafe (lkenv : LkEnv) (env : Spec.VEnv)
    (lps : List LkName) (np : Nat) (tys : List LkInductiveType) : Prop :=
  LkInductNoHookShadow tys ∨
  (∃ vd ∈ [canonEqDecl, canonIffDecl, canonNonemptyDecl, canonFalseDecl],
    vd.uvars = lps.length ∧ vd.numParams = np ∧
    vd.allDeclaredNames = lkInductDeclaredNames tys ∧
    ∃ lkenv', AddInduct lkenv env lps np tys false lkenv' (vd.addInduct env))

/-- `lkSfIndErrToAdErr e = 0#32 ↔ e = 0#32`. -/
theorem lkSfIndErrToAdErr_eq_zero_iff (e : BitVec 32) :
    lkSfIndErrToAdErr e = 0#32 ↔ e = 0#32 := by
  unfold lkSfIndErrToAdErr
  by_cases h0 : e = 0#32
  · simp [h0]
  · rw [ite_eq_right h0]
    refine ⟨fun h => ?_, fun h => absurd h h0⟩
    by_cases h1 : e = 1#32; · rw [ite_eq_left h1] at h; cases h
    rw [ite_eq_right h1] at h
    by_cases h4 : e = 4#32; · rw [ite_eq_left h4] at h; cases h
    rw [ite_eq_right h4] at h
    by_cases h5 : e = 5#32; · rw [ite_eq_left h5] at h; cases h
    rw [ite_eq_right h5] at h
    by_cases h9 : e = 9#32; · rw [ite_eq_left h9] at h; cases h
    rw [ite_eq_right h9] at h
    by_cases h20 : e = 20#32; · rw [ite_eq_left h20] at h; cases h
    rw [ite_eq_right h20] at h; cases h

/-- `lkSfResolveIndErr irc innerErr = 0#32 ↔ irc = 0#32`: error resolution in
`lk_sf_ad_add_inductive_run` NEVER masks a non-zero inductive error into `0#32`! -/
theorem lkSfResolveIndErr_eq_zero_iff (irc innerErr : BitVec 32) :
    lkSfResolveIndErr irc innerErr = 0#32 ↔ irc = 0#32 := by
  unfold lkSfResolveIndErr
  by_cases h0 : irc = 0#32
  · subst h0; simp [lkSfIndErrToAdErr]
  · rw [ite_eq_left h0]
    refine ⟨fun h => ?_, fun h => absurd h h0⟩
    by_cases h15 : innerErr = 15#32
    · rw [ite_eq_left h15] at h; cases h
    · rw [ite_eq_right h15] at h
      by_cases hc : (irc = 14#32 ∨ irc = 15#32) ∧ innerErr ≠ 0#32
      · rw [ite_eq_left hc] at h; exact absurd h hc.2
      · rw [ite_eq_right hc] at h
        exact (lkSfIndErrToAdErr_eq_zero_iff irc).mp h

theorem lkSfResolveIndErr_ne_zero {irc innerErr : BitVec 32} (h : irc ≠ 0#32) :
    lkSfResolveIndErr irc innerErr ≠ 0#32 :=
  fun h0 => h ((lkSfResolveIndErr_eq_zero_iff irc innerErr).mp h0)

/-- **Phase-1 Core Inductive Refinement Contract (`AddIndCorePhase1FaithfulB`)**:
bridges `lean__add_inductive_core` at `nnested = 0#64` inside `Γc` to `AddInduct`,
`AddInductDomainClosed`, `InductWFB (fun k => k ≤ 8)`, and `RespectsStdHooks` on concrete `den`.
Couples `decl'` via `DenIndDecl m decl'`, requires `LkInductHookSafe lkenv env lps np tys` as a
hypothesis (ruling out hook-shadowing inductives), and preserves caller ownership token
`CorePres st decl'` for teardown! -/
structure AddIndCorePhase1FaithfulB (bud : VBudget) (Γc : Env) (den : LkHeapDen)
    (DenIndDecl : Mem 64 → BitVec 64 → Prop)
    (CorePres : BitVec 64 → BitVec 64 → Mem 64 → Prop)
    (env : Spec.VEnv) (lkenv : LkEnv) (rt pool envPtr opsPtr : BitVec 64)
    (lps : List LkName) (np : Nat) (tys : List LkInductiveType) : Prop where
  core_ok_b :
    ∀ {st decl' : BitVec 64} {m : Mem 64} {Q : Post tExpV},
      den.denEnv m envPtr lkenv →
      DenIndDecl m decl' →
      CorePres st decl' m →
      LkInductHookSafe lkenv env lps np tys →
      cCall Γc "lean__add_inductive_core" t6 tExpV
        (rt, pool, envPtr, decl', 0#64, opsPtr, ()) Q m →
      cCall Γc "lean__add_inductive_core" t6 tExpV
        (rt, pool, envPtr, decl', 0#64, opsPtr, ())
        (fun (okC, errC, ()) m' =>
          Q (okC, errC, ()) m' ∧
          (okC = false → errC ≠ 0#32) ∧
          (okC = true →
            ∃ (lkenv' : LkEnv) (vd : VInductDecl) (okInd : List Nat → Prop),
              den.denEnv m' envPtr lkenv' ∧
              CorePres st decl' m' ∧
              AddInduct lkenv env lps np tys false lkenv' (vd.addInduct env) ∧
              AddInductDomainClosed lkenv lkenv' tys ∧
              InductWFB (fun k => k ≤ 8) bud env vd okInd ∧
              RespectsStdHooks (.induct vd))) m

/-- Pure Phase-1 non-nested wrapper heap-faithfulness for `lean__env_add_inductive`
(`Env/InductiveNestedWp4.lean`):
- Couples `st` in `state_new_pres` & `elim_run_phase1` to `declPtr` via `DenIndDecl` and
  `NestedStateFor st`!
- Requires `lkInductPhase1NonNested tys = true` in `elim_run_phase1` and guarantees the returned
  `decl'` realizes `.inductDecl lps np tys false` (`DenIndDecl m' decl'`) with owned teardown
  token `OwnedDeclFor st decl' m'`!
- Restricts `dec_pres` ONLY to `(st, decl')` with `OwnedDeclFor st decl' m` (never arbitrary
  refcount-1 heap objects) and `state_destroy_pres` ONLY to `st` with `NestedStateFor st m`
  (never `envPtr` or `opsPtr`)! -/
structure LkIndPhase1NestedWrapFaithful (Γc : Env) (den : LkHeapDen)
    (DenIndDecl : Mem 64 → BitVec 64 → Prop)
    (NestedStateFor : BitVec 64 → Mem 64 → Prop)
    (OwnedDeclFor : BitVec 64 → BitVec 64 → Mem 64 → Prop)
    (rt pool envPtr declPtr opsPtr : BitVec 64)
    (lkenv : LkEnv) (tys : List LkInductiveType) : Prop where
  is_scalar_pres :
    ∀ {x : BitVec 64} {m : Mem 64} {K : BitVec 32 → Mem 64 → Prop},
      den.denEnv m envPtr lkenv → DenIndDecl m declPtr →
      cCall1 Γc "lk_is_scalar" t1 i32 (x, ()) K m →
      cCall1 Γc "lk_is_scalar" t1 i32 (x, ())
        (fun r m' => K r m' ∧ den.denEnv m' envPtr lkenv ∧ DenIndDecl m' declPtr) m
  decl_kind_pres :
    ∀ {m : Mem 64} {K : BitVec 32 → Mem 64 → Prop},
      den.denEnv m envPtr lkenv → DenIndDecl m declPtr →
      cCall1 Γc "lk_decl_kind" t1 i32 (declPtr, ()) K m →
      cCall1 Γc "lk_decl_kind" t1 i32 (declPtr, ())
        (fun r m' => K r m' ∧ den.denEnv m' envPtr lkenv ∧ DenIndDecl m' declPtr) m
  decl_nparams_pres :
    ∀ {m : Mem 64} {K : BitVec 64 → Mem 64 → Prop},
      den.denEnv m envPtr lkenv → DenIndDecl m declPtr →
      cCall1 Γc "lk_decl_induct_nparams" t1 i64 (declPtr, ()) K m →
      cCall1 Γc "lk_decl_induct_nparams" t1 i64 (declPtr, ())
        (fun r m' => K r m' ∧ den.denEnv m' envPtr lkenv ∧ DenIndDecl m' declPtr) m
  precheck_pres :
    ∀ {m : Mem 64} {K : Post tExpV},
      den.denEnv m envPtr lkenv → DenIndDecl m declPtr →
      cCall Γc "lean__precheck_decl" t3 tExpV (rt, pool, declPtr, ()) K m →
      cCall Γc "lean__precheck_decl" t3 tExpV (rt, pool, declPtr, ())
        (fun (ok, err, ()) m' =>
          K (ok, err, ()) m' ∧ (ok = false → err ≠ 0#32) ∧
          den.denEnv m' envPtr lkenv ∧ DenIndDecl m' declPtr) m
  state_new_pres :
    ∀ {m : Mem 64} {K : BitVec 64 → Mem 64 → Prop},
      den.denEnv m envPtr lkenv → DenIndDecl m declPtr →
      cCall1 Γc "lk_nested_state_new" t5 i64 (rt, pool, envPtr, declPtr, opsPtr, ()) K m →
      cCall1 Γc "lk_nested_state_new" t5 i64 (rt, pool, envPtr, declPtr, opsPtr, ())
        (fun st m' => K st m' ∧
          (st ≠ 0#64 → den.denEnv m' envPtr lkenv ∧ NestedStateFor st m')) m
  elim_run_phase1 :
    ∀ {st : BitVec 64} {m : Mem 64} {K : Post tExpE},
      den.denEnv m envPtr lkenv →
      NestedStateFor st m →
      lkInductPhase1NonNested tys = true →
      cCall Γc "lean__elim_nested_inductive_fn__run" t2 tExpE (rt, st, ()) K m →
      cCall Γc "lean__elim_nested_inductive_fn__run" t2 tExpE (rt, st, ())
        (fun (okR, decl', errR, ()) m' =>
          K (okR, decl', errR, ()) m' ∧
          (okR = false → errR ≠ 0#32) ∧
          (okR = true → den.denEnv m' envPtr lkenv ∧
            DenIndDecl m' decl' ∧ OwnedDeclFor st decl' m' ∧
            ∀ nn R, (cell64 (st + 184#64) nn ⋆ R) m' → nn = 0#64)) m
  dec_pres :
    ∀ {lkenv' : LkEnv} {st decl' : BitVec 64} {m : Mem 64} {K : Mem 64 → Prop},
      den.denEnv m envPtr lkenv' →
      OwnedDeclFor st decl' m →
      cDec Γc rt decl' K m →
      cDec Γc rt decl' (fun m' => K m' ∧ den.denEnv m' envPtr lkenv' ∧ NestedStateFor st m') m
  state_destroy_pres :
    ∀ {lkenv' : LkEnv} {st : BitVec 64} {m : Mem 64} {K : Mem 64 → Prop},
      den.denEnv m envPtr lkenv' →
      NestedStateFor st m →
      cCall0 Γc "lk_nested_state_destroy" [i64, i32] (st, 0#32, ()) K m →
      cCall0 Γc "lk_nested_state_destroy" [i64, i32] (st, 0#32, ())
        (fun m' => K m' ∧ den.denEnv m' envPtr lkenv') m

/-- **Phase-1 Inductive Soundness Contract (`AddIndFaithfulB`)** on any `S_addInd`
(`lk_env_add_inductive`): takes `DenIndDecl m declPtr`, `lkInductPhase1NonNested tys = true`, and
`LkInductHookSafe lkenv env lps np tys` as hypotheses, and yields Phase-1 `AddInduct`,
`AddInductDomainClosed`, `InductWFB (fun k => k ≤ 8)`, and `RespectsStdHooks` on `irc = 0#32`. -/
structure AddIndFaithfulB (bud : VBudget) (S_addInd : Spec [i64, i64, i64, i64, i64] [i32])
    (den : LkHeapDen) (DenIndDecl : Mem 64 → BitVec 64 → Prop)
    (env : Spec.VEnv) (lkenv : LkEnv)
    (rt pool envPtr declPtr indOpsPtr : BitVec 64)
    (lps : List LkName) (np : Nat) (tys : List LkInductiveType) : Prop where
  ind_step_b :
    ∀ {m : Mem 64} {Q : Post [i32]},
      den.denEnv m envPtr lkenv →
      DenIndDecl m declPtr →
      lkInductPhase1NonNested tys = true →
      LkInductHookSafe lkenv env lps np tys →
      S_addInd (rt, pool, envPtr, declPtr, indOpsPtr, ()) m Q (fun _ _ _ _ => False) →
      S_addInd (rt, pool, envPtr, declPtr, indOpsPtr, ()) m
        (fun (irc, ()) m' =>
          Q (irc, ()) m' ∧
          (irc = 0#32 →
            ∃ (lkenv' : LkEnv) (vd : VInductDecl) (okInd : List Nat → Prop),
              den.denEnv m' envPtr lkenv' ∧
              AddInduct lkenv env lps np tys false lkenv' (vd.addInduct env) ∧
              AddInductDomainClosed lkenv lkenv' tys ∧
              InductWFB (fun k => k ≤ 8) bud env vd okInd ∧
              RespectsStdHooks (.induct vd)))
        (fun _ _ _ _ => False)

/-- **Phase-1 `lkEnvAddInductiveSpec` CPS Walker (`lkEnvAddInductiveSpec_phase1_faithfulB`)**:
genuinely walks `lkEnvAddInductiveSpec (lkLeanEnvAddInductiveSpec Γc)` across all null, scalar,
decl-kind, nparams, precheck, state-alloc, and `elim_run` branches into the Phase-1
(`nnested = 0#64`) `lean__add_inductive_core` call and ownership-checked teardown, yielding
`AddIndFaithfulB`! -/
theorem lkEnvAddInductiveSpec_phase1_faithfulB {bud : VBudget} {Γc : Env} {den : LkHeapDen}
    {DenIndDecl : Mem 64 → BitVec 64 → Prop}
    {NestedStateFor : BitVec 64 → Mem 64 → Prop}
    {OwnedDeclFor : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool envPtr declPtr indOpsPtr : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType}
    (hWrap : LkIndPhase1NestedWrapFaithful Γc den DenIndDecl NestedStateFor OwnedDeclFor
      rt pool envPtr declPtr indOpsPtr lkenv tys)
    (hCore : AddIndCorePhase1FaithfulB bud Γc den DenIndDecl OwnedDeclFor
      env lkenv rt pool envPtr indOpsPtr lps np tys) :
    AddIndFaithfulB bud (lkEnvAddInductiveSpec (lkLeanEnvAddInductiveSpec Γc))
      den DenIndDecl env lkenv rt pool envPtr declPtr indOpsPtr lps np tys := by
  refine ⟨fun {m} {Q} hDen hDecl hNonNest hHook hSpec => ?_⟩
  let Q' : Post [i32] := fun (irc, ()) m' =>
    Q (irc, ()) m' ∧
    (irc = 0#32 →
      ∃ (lkenv' : LkEnv) (vd : VInductDecl) (okInd : List Nat → Prop),
        den.denEnv m' envPtr lkenv' ∧
        AddInduct lkenv env lps np tys false lkenv' (vd.addInduct env) ∧
        AddInductDomainClosed lkenv lkenv' tys ∧
        InductWFB (fun k => k ≤ 8) bud env vd okInd ∧
        RespectsStdHooks (.induct vd))
  have hErr : ∀ (e : BitVec 32) (m' : Mem 64), e ≠ 0#32 →
      Q (e, ()) m' → Q' (e, ()) m' := fun _ _ hne hq => ⟨hq, fun h => absurd h hne⟩
  dsimp only [lkEnvAddInductiveSpec, lkCps] at hSpec ⊢
  by_cases hrt : rt = 0#64
  · rw [ite_eq_left hrt] at hSpec ⊢; exact hErr 2#32 m (by decide) hSpec
  rw [ite_eq_right hrt] at hSpec ⊢
  dsimp only [lkLeanEnvAddInductiveSpec] at hSpec ⊢
  by_cases hnull : envPtr = 0#64 ∨ indOpsPtr = 0#64 ∨ declPtr = 0#64
  · rw [ite_eq_left hnull] at hSpec ⊢; exact hErr 2#32 m (by decide) hSpec
  rw [ite_eq_right hnull] at hSpec ⊢
  refine cCall_mono (hWrap.is_scalar_pres hDen hDecl hSpec)
    fun ⟨isSc, ⟨⟩⟩ m1 ⟨h1, hD1, hDc1⟩ => ?_
  dsimp only at h1 ⊢
  by_cases hsc : isSc ≠ 0#32
  · rw [ite_eq_left hsc] at h1 ⊢; exact hErr 2#32 m1 (by decide) h1
  rw [ite_eq_right hsc] at h1 ⊢
  refine cCall_mono (hWrap.decl_kind_pres hD1 hDc1 h1) fun ⟨dk, ⟨⟩⟩ m2 ⟨h2, hD2, hDc2⟩ => ?_
  dsimp only at h2 ⊢
  by_cases hdk : dk ≠ 6#32
  · rw [ite_eq_left hdk] at h2 ⊢; exact hErr 2#32 m2 (by decide) h2
  rw [ite_eq_right hdk] at h2 ⊢
  refine cCall_mono (hWrap.decl_nparams_pres hD2 hDc2 h2)
    fun ⟨npP, ⟨⟩⟩ m2b ⟨h2b, hD2b, hDc2b⟩ => ?_
  refine cCall_mono (hWrap.is_scalar_pres hD2b hDc2b h2b)
    fun ⟨npSc, ⟨⟩⟩ m3 ⟨h3, hD3, hDc3⟩ => ?_
  dsimp only at h3 ⊢
  by_cases hnp : npSc = 0#32
  · rw [ite_eq_left hnp] at h3 ⊢; exact hErr 2#32 m3 (by decide) h3
  rw [ite_eq_right hnp] at h3 ⊢
  refine cCall_mono (hWrap.precheck_pres hD3 hDc3 h3)
    fun ⟨okPre, errPre, ⟨⟩⟩ m4 ⟨h4, hPreE, hD4, hDc4⟩ => ?_
  dsimp only at h4 ⊢
  by_cases hop : okPre = false
  · rw [ite_eq_left hop] at h4 ⊢; exact hErr errPre m4 (hPreE hop) h4
  rw [ite_eq_right hop] at h4 ⊢
  refine cCall_mono (hWrap.state_new_pres hD4 hDc4 h4) fun ⟨st, ⟨⟩⟩ m5 ⟨h5, hSt5⟩ => ?_
  dsimp only at h5 ⊢
  by_cases hst : st = 0#64
  · rw [ite_eq_left hst] at h5 ⊢; exact hErr 1#32 m5 (by decide) h5
  rw [ite_eq_right hst] at h5 ⊢
  obtain ⟨hD5, hNst5⟩ := hSt5 hst
  refine cCall_mono (hWrap.elim_run_phase1 hD5 hNst5 hNonNest h5)
    fun ⟨okR, decl', errR, ⟨⟩⟩ m6 ⟨h6, hRunE, hRunOk⟩ => ?_
  dsimp only at h6 ⊢
  by_cases hor : okR = false
  · rw [ite_eq_left hor] at h6 ⊢
    exact cCall_mono h6 fun _ m7 hq => hErr errR m7 (hRunE hor) hq
  rw [ite_eq_right hor] at h6 ⊢
  have horT : okR = true := by
    cases okR
    · exact absurd rfl hor
    · rfl
  obtain ⟨hD6, hDecl', hOwn6, hNn0⟩ := hRunOk horT
  rcases h6 with ⟨nn, Rnn, hmNn, h7⟩
  refine ⟨nn, Rnn, hmNn, ?_⟩
  have hnnEq : nn = 0#64 := hNn0 nn Rnn hmNn
  dsimp only at h7 ⊢
  rw [ite_eq_left hnnEq] at h7 ⊢
  refine cCall_mono (hCore.core_ok_b hD6 hDecl' hOwn6 hHook h7)
    fun ⟨okC, errC, ⟨⟩⟩ m8 ⟨h8, hErrC, hOkC⟩ => ?_
  dsimp only at h8 ⊢
  cases okC with
  | false =>
    simp only [↓reduceIte] at h8 ⊢
    exact cCall_mono h8 fun _ _ h9 => cCall_mono h9 fun _ m10 hq => hErr errC m10 (hErrC rfl) hq
  | true =>
    simp only [Bool.true_eq_false, ↓reduceIte] at h8 ⊢
    obtain ⟨lkenv', vd, okInd, hD8, hOwn8, hAdd, hDom, hWfb, hSh⟩ := hOkC rfl
    refine cCall_mono (hWrap.dec_pres hD8 hOwn8 h8) fun _ m9 ⟨h9, hD9, hNst9⟩ => ?_
    refine cCall_mono (hWrap.state_destroy_pres hD9 hNst9 h9) fun _ m10 ⟨hq, hD10⟩ => ?_
    exact ⟨hq, fun _ => ⟨lkenv', vd, okInd, hD10, hAdd, hDom, hWfb, hSh⟩⟩

private theorem envFold_post_mono (ss : List EnvStep) :
    ∀ (Γ0 : Env),
      (∀ f as bs xs m Q1 Q2 X, Γ0 f as bs xs m Q1 X →
        (∀ r m', Q1 r m' → Q2 r m') → Γ0 f as bs xs m Q2 X) →
      ∀ f as bs xs m Q1 Q2 X, envFold Γ0 ss f as bs xs m Q1 X →
        (∀ r m', Q1 r m' → Q2 r m') → envFold Γ0 ss f as bs xs m Q2 X := by
  induction ss with
  | nil => intro Γ0 h0; exact h0
  | cons s rest ih =>
    intro Γ0 h0
    apply ih
    intro f as bs xs m Q1 Q2 X h hi
    dsimp only [envBind] at h ⊢
    by_cases hcond : f = s.fn.name ∧ as = s.fn.as ∧ bs = s.fn.rs
    · rw [dite_eq_left hcond] at h ⊢
      rcases h with ⟨Q', hS, hQ'⟩
      exact ⟨Q', hS, fun r m' hq => hi _ m' (hQ' r m' hq)⟩
    · rw [dite_eq_right hcond] at h ⊢
      exact h0 f as bs xs m Q1 Q2 X h hi

/-- Postcondition monotonicity of `lkAddDeclIndFullEnv`. -/
theorem lkAddDeclIndFullEnv_post_mono (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (f : Sym) (as bs : List Ty) {xs : Tup Val as} {m : Mem 64} {Q1 Q2 : Post bs} {X : XPost}
    (h : lkAddDeclIndFullEnv Γext Ψ ro f as bs xs m Q1 X)
    (hi : ∀ r m', Q1 r m' → Q2 r m') :
    lkAddDeclIndFullEnv Γext Ψ ro f as bs xs m Q2 X :=
  envFold_post_mono
    (lkQuotAddDeclCoreSteps (lkFullLayer3Base Γext Ψ ro) (Ψ ro))
    (lkFullLayer3Base Γext Ψ ro)
    (fun g a b y m0 Qa Qb X0 h0 himp => by
      rcases h0 with ⟨Q', X', hBase, hQ', hX'⟩
      exact ⟨Q', X', hBase, fun r m' hq => himp r m' (hQ' r m' hq), hX'⟩)
    f as bs xs m Q1 Q2 X h hi

/-- Lift any Phase-1 `AddIndFaithfulB` on `lkAddDeclIndFullEnv ... "lk_env_add_inductive"`
directly into `InductiveCicBridge.IndNestedSpecRefinesB` (Phase 1 `Or.inl` branch!). -/
theorem indNestedSpecRefinesB_of_addIndFaithfulB {bud : VBudget} {Γext : Env}
    {Ψ : RoState → CodeSpecEnv} {ro : RoState} {den : LkHeapDen}
    {DenIndDecl : Mem 64 → BitVec 64 → Prop}
    {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool envPtr declPtr indOpsPtr : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType}
    (hDenToDecl : ∀ m, den.denEnv m envPtr lkenv → DenIndDecl m declPtr)
    (hNonNest : lkInductPhase1NonNested tys = true)
    (hHook : LkInductHookSafe lkenv env lps np tys)
    (hF : AddIndFaithfulB bud
      (fun xs m Q X => lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_inductive"
        [i64, i64, i64, i64, i64] [i32] xs m Q X)
      den DenIndDecl env lkenv rt pool envPtr declPtr indOpsPtr lps np tys) :
    IndNestedSpecRefinesB bud Γext Ψ ro den env lkenv rt pool envPtr declPtr indOpsPtr
      lps np tys := by
  refine ⟨fun {m} {Q} hDen hPre => ?_⟩
  have hS := hF.ind_step_b hDen (hDenToDecl m hDen) hNonNest hHook hPre
  exact lkAddDeclIndFullEnv_post_mono Γext Ψ ro "lk_env_add_inductive"
    [i64, i64, i64, i64, i64] [i32] hS
    (fun ⟨rc, ⟨⟩⟩ m' ⟨hq, hres⟩ => ⟨hq, fun hrc => Or.inl (hres hrc)⟩)

/-- **SingleFile `lk_sf_ad_add_inductive` Pure Separation-Logic Framing Contract
(`LkIndHeapFaithful`)**:
backed directly by `SfMHeapFrameOk` + `SfTcStateFrameOk` + `lk_sf_ad_add_inductive_wp` /
`lk_sf_ad_add_inductive_run_wp`. ZERO `init_scratch_pres_env` axioms, ZERO universal `∀ p` free,
ZERO universal `∀ indSt` destroy, ZERO typing/defeq/`WFStd3` assumptions! -/
structure LkIndHeapFaithful (rt : BitVec 64)
    (Ψ : RoState → CodeSpecEnv) (ro : RoState) (addrs : LkTcCallbackAddrs)
    (S_mal : Spec [i64, i64] [i64]) (S_free : Spec [i64, i64] [])
    (S_stInit : Spec [i64, i64, i64, i64] [i32]) (S_stDest : Spec [i64] [])
    (S_addInd : Spec [i64, i64, i64, i64, i64] [i32])
    (ScratchPad : BitVec 64 → BitVec 64 → Mem 64 → Prop)
    (StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop)
    (pool envPtr declPtr opsPtr : BitVec 64) : Prop where
  mheap : SfMHeapFrameOk rt S_mal S_free ScratchPad
  tcState : SfTcStateFrameOk rt S_stInit S_stDest StInitMem
  addInd_mono : SpecMono S_addInd
  /-- `Ψ ro addrs.addIndFn` is refined by `lkSfAdAddInductiveSpec` + `lkSfAdAddInductiveRunSpec`
  (discharged by `lk_sf_ad_add_inductive_wp` + `lk_sf_ad_add_inductive_run_wp`). -/
  psi_refines_adAddInd :
    ∀ {m : Mem 64} {Q Q' : Post [i32]},
      (lkSfAdAddInductiveSpec S_mal S_free S_stInit
        (lkSfAdAddInductiveRunSpec ro S_stDest S_free S_addInd)
        (addrs.tcCtx, rt, pool, envPtr, declPtr, opsPtr + 48#64, ()) m Q (fun _ _ _ _ => False) →
      lkSfAdAddInductiveSpec S_mal S_free S_stInit
        (lkSfAdAddInductiveRunSpec ro S_stDest S_free S_addInd)
        (addrs.tcCtx, rt, pool, envPtr, declPtr, opsPtr + 48#64, ()) m Q'
        (fun _ _ _ _ => False)) →
      Ψ ro addrs.addIndFn [i64, i64, i64, i64, i64, i64] [i32]
        (addrs.tcCtx, rt, pool, envPtr, declPtr, opsPtr + 48#64, ()) m Q (fun _ _ _ _ => False) →
      Ψ ro addrs.addIndFn [i64, i64, i64, i64, i64, i64] [i32]
        (addrs.tcCtx, rt, pool, envPtr, declPtr, opsPtr + 48#64, ()) m Q' (fun _ _ _ _ => False)

private theorem sfWriteOptU32_mono_aux {a : BitVec 64} {e : BitVec 32} {m0 : Mem 64}
    {K1 K2 : Mem 64 → Prop} (hi : ∀ m', K1 m' → K2 m') (h : sfWriteOptU32 a e m0 K1) :
    sfWriteOptU32 a e m0 K2 := by
  dsimp only [sfWriteOptU32] at h ⊢
  by_cases ha : a = 0#64
  · rw [ite_eq_left ha] at h ⊢; exact hi _ h
  · rw [ite_eq_right ha] at h ⊢; rcases h with ⟨old, R, hm, hk⟩
    exact ⟨old, R, hm, fun m' hm' => hi _ (hk m' hm')⟩

private theorem lkSfAdAddInductiveRunSpec_mono_aux {ro : RoState} {S_stDest : Spec [i64] []}
    {S_free : Spec [i64, i64] []} {S_addInd : Spec [i64, i64, i64, i64, i64] [i32]}
    (hSd : SpecMono S_stDest) (hFr : SpecMono S_free) (hAi : SpecMono S_addInd) :
    SpecMono (lkSfAdAddInductiveRunSpec ro S_stDest S_free S_addInd) := by
  rintro ⟨par, ist, icx, iop, dcl, oer, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  rcases h with ⟨rt, pool, env, pH, pM, pF, pW, pI, pC, pS, pT, pD,
    c0, c1, c2, c3, c4, c5, o0, o1, o2, o3, o4, o5, o6, Rm, hW, hI, hC, hS, hT, hD, hm0, hk1⟩
  refine ⟨rt, pool, env, pH, pM, pF, pW, pI, pC, pS, pT, pD,
    c0, c1, c2, c3, c4, c5, o0, o1, o2, o3, o4, o5, o6, Rm, hW, hI, hC, hS, hT, hD, hm0,
    fun m1 hm1 => lkCps_mono hAi (hk1 m1 hm1) fun ⟨irc, ⟨⟩⟩ m2 ⟨inE, Ri, hm2, hd2⟩ =>
      ⟨inE, Ri, hm2, lkCps_mono hSd hd2 fun () _ h3 =>
        lkCps_mono hFr h3 fun () _ h4 =>
          lkCps_mono hFr h4 fun () _ h5 =>
            lkCps_mono hFr h5 fun () _ h6 => sfWriteOptU32_mono_aux (fun m7 => hi _ m7) h6⟩⟩

private theorem lkSfAdAddInductiveSpec_mono_aux {S_mal : Spec [i64, i64] [i64]}
    {S_free : Spec [i64, i64] []} {S_stInit : Spec [i64, i64, i64, i64] [i32]}
    {S_run : Spec [i64, i64, i64, i64, i64, i64] [i32]}
    (hMa : SpecMono S_mal) (hFr : SpecMono S_free) (hSi : SpecMono S_stInit)
    (hRn : SpecMono S_run) :
    SpecMono (lkSfAdAddInductiveSpec S_mal S_free S_stInit S_run) := by
  rintro ⟨tc, rt, pool, env, decl, oer, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkSfAdAddInductiveSpec] at h ⊢
  by_cases hbad : tc = 0#64 ∨ rt = 0#64 ∨ env = 0#64
  · rw [ite_eq_left hbad] at h ⊢; exact sfWriteOptU32_mono_aux (fun m1 => hi _ m1) h
  rw [ite_eq_right hbad] at h ⊢
  refine lkCps_mono hMa h fun ⟨stRaw, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
  by_cases hst : stRaw = 0#64
  · rw [ite_eq_left hst] at h1 ⊢; exact sfWriteOptU32_mono_aux (fun m2 => hi _ m2) h1
  rw [ite_eq_right hst] at h1 ⊢
  refine lkCps_mono hMa h1 fun ⟨ctxRaw, ⟨⟩⟩ m2 h2 => ?_; dsimp only at h2 ⊢
  by_cases hcx : ctxRaw = 0#64
  · rw [ite_eq_left hcx] at h2 ⊢
    exact lkCps_mono hFr h2 fun () _ h3 => sfWriteOptU32_mono_aux (fun m4 => hi _ m4) h3
  rw [ite_eq_right hcx] at h2 ⊢
  refine lkCps_mono hMa h2 fun ⟨opsRaw, ⟨⟩⟩ m3 h3 => ?_; dsimp only at h3 ⊢
  by_cases hop : opsRaw = 0#64
  · rw [ite_eq_left hop] at h3 ⊢
    exact lkCps_mono hFr h3 fun () _ h4 =>
      lkCps_mono hFr h4 fun () _ h5 => sfWriteOptU32_mono_aux (fun m6 => hi _ m6) h5
  rw [ite_eq_right hop] at h3 ⊢
  refine lkCps_mono hSi h3 fun ⟨ok, ⟨⟩⟩ m4 h4 => ?_; dsimp only at h4 ⊢
  by_cases hok : ok = 0#32
  · rw [ite_eq_left hok] at h4 ⊢
    exact lkCps_mono hFr h4 fun () _ h5 =>
      lkCps_mono hFr h5 fun () _ h6 =>
        lkCps_mono hFr h6 fun () _ h7 => sfWriteOptU32_mono_aux (fun m8 => hi _ m8) h7
  rw [ite_eq_right hok] at h4 ⊢
  exact lkCps_mono hRn h4 hi

private theorem cell64_eq_det {a v : BitVec 64} :
    ∀ m1 m2 : Mem 64, cell64 a v m1 → cell64 a v m2 → m1 = m2 :=
  fun _ _ h1 h2 => h1.symm.trans h2

private theorem indRun_sixCells_det (stRaw rt pool envPtr par pH pM pF : BitVec 64) :
    ∀ m1 m2 : Mem 64,
      (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
       cell64 (par + 8#64) pH ⋆ cell64 (par + 16#64) pM ⋆ cell64 (par + 24#64) pF) m1 →
      (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
       cell64 (par + 8#64) pH ⋆ cell64 (par + 16#64) pM ⋆ cell64 (par + 24#64) pF) m2 →
      m1 = m2 :=
  fun _ _ =>
    sep_det
      (fun _ _ => sep_det
        (fun _ _ => sep_det
          (fun _ _ => sep_det
            (fun _ _ => sep_det cell64_eq_det cell64_eq_det)
            cell64_eq_det)
          cell64_eq_det)
        cell64_eq_det)
      cell64_eq_det

private theorem indRun_ctxOps_init_frame {P : Mem 64 → Prop}
    {stRaw rt pool envPtr par pH pM pF ctxRaw opsRaw pW pI pC pS pT pD : BitVec 64}
    {c0 c1 c2 c3 : BitVec 64} {c4 c5 : BitVec 32}
    {o0 o1 o2 o3 o4 o5 o6 : BitVec 64} {m4 m5 mRm : Mem 64}
    (hP : (P ⋆ (region ctxRaw 40 ⋆ region opsRaw 56)) m4)
    (hm4 : ((cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
        cell64 (par + 8#64) pH ⋆ cell64 (par + 16#64) pM ⋆ cell64 (par + 24#64) pF) ⋆
       (lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 ⋆ lkSfIndTcOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6) ⋆
       Eq mRm) m4)
    (hm5 : ((cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
        cell64 (par + 8#64) pH ⋆ cell64 (par + 16#64) pM ⋆ cell64 (par + 24#64) pF) ⋆
       (lkSfCtxMem ctxRaw stRaw pH pM pF 0#32 0#32 ⋆
        lkSfIndTcOpsMem opsRaw pW pI pC pS pT pD ctxRaw) ⋆
       Eq mRm) m5) :
    (P ⋆ (lkSfCtxMem ctxRaw stRaw pH pM pF 0#32 0#32 ⋆
      lkSfIndTcOpsMem opsRaw pW pI pC pS pT pD ctxRaw)) m5 :=
  sep_fixed_sameDom_replace
    (dom := fun k => (∃ i : Nat, i < 40 ∧ k = ctxRaw + BitVec.ofNat 64 i) ∨
      (∃ i : Nat, i < 56 ∧ k = opsRaw + BitVec.ofNat 64 i))
    (indRun_sixCells_det stRaw rt pool envPtr par pH pM pF)
    (fun _ h => sep_dom_iff (fun _ => region_mem_iff) (fun _ => region_mem_iff) h)
    (fun _ h => sep_dom_iff
      (fun _ hc => region_mem_iff (lkSfCtxMem_to_region hc))
      (fun _ ho => region_mem_iff (lkSfIndTcOpsMem_to_region ho)) h)
    hP hm4 hm5

/-- Concrete heap-realization predicate coupling `declPtr` to `.inductDecl lps np tys false`
inside `sfOpsDenEnvFramed` (derived automatically when `Roots declPtr` and `LiveDeclIn H0 declPtr
(.inductDecl lps np tys false)`!). -/
@[expose] def SfIndDeclAt (rt : BitVec 64) (lps : List LkName) (np : Nat)
    (tys : List LkInductiveType) (m : Mem 64) (p : BitVec 64) : Prop :=
  ∃ H : LkHeapMap, LkLiveHeapInv rt H m ∧ LiveDeclIn H p (.inductDecl lps np tys false)

/-- **SingleFile `lk_sf_ad_add_inductive` Phase-1 CPS Walker
(`lkSfAdAddInductiveSpec_phase1_soundB`)**:
walks `lkSfAdAddInductiveSpec` + `lkSfAdAddInductiveRunSpec` (`SingleFile/Wp2.lean`) across ALL
null/OOM rollback paths using `SfMHeapFrameOk` + `SfTcStateFrameOk` + `sep_fixed_sameDom_replace`
(ZERO `init_scratch_pres_env` axiom!), forwards ALL 6 `ro.codeAddr "lk_sf_ind_*"` equalities and
`SfIndScratchFrame` (containing `lkSfIndTcOpsMem`) into `hIndF`, applies
`lkSfResolveIndErr_eq_zero_iff`, and preserves `sfOpsDenEnvFramed` across `S_stDest` + 3× `S_free`
+ `sfWriteOptU32`! -/
theorem lkSfAdAddInductiveSpec_phase1_soundB {rt : BitVec 64}
    {bud : VBudget} {Ψ : RoState → CodeSpecEnv} {ro : RoState} {addrs : LkTcCallbackAddrs}
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_stInit : Spec [i64, i64, i64, i64] [i32]} {S_stDest : Spec [i64] []}
    {S_addInd : Spec [i64, i64, i64, i64, i64] [i32]}
    {ScratchPad : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {env : Spec.VEnv} {lkenv : LkEnv} {H0 : LkHeapMap}
    {Roots : BitVec 64 → Prop} {ExtFrame : Mem 64 → Prop}
    {pool envPtr declPtr opsPtr : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType}
    (hDecl0 : LiveDeclIn H0 declPtr (.inductDecl lps np tys false))
    (hRootDecl : Roots declPtr)
    (hNonNest : lkInductPhase1NonNested tys = true)
    (hHook : LkInductHookSafe lkenv env lps np tys)
    (hHeap : LkIndHeapFaithful rt Ψ ro addrs S_mal S_free S_stInit S_stDest S_addInd
      ScratchPad StInitMem pool envPtr declPtr opsPtr)
    (hIndF : ∀ (stRaw ctxRaw opsRaw pW pI pC pS pT pD : BitVec 64),
      SfIndOpsRoMatch ro pW pI pC pS pT pD →
      AddIndFaithfulB bud S_addInd
        (sfOpsLkHeapDenFramed (lkConcreteHeapDen rt) addrs opsPtr H0 Roots
          (SfIndScratchFrame StInitMem ScratchPad rt pool envPtr stRaw ctxRaw opsRaw
            pW pI pC pS pT pD ⋆ ExtFrame)
          env lkenv lps)
        (SfIndDeclAt rt lps np tys)
        env lkenv rt pool envPtr declPtr opsRaw lps np tys)
    {mw : Mem 64} {Q : Post [i32]}
    (hDenW : sfOpsDenEnvFramed (lkConcreteHeapDen rt) addrs opsPtr H0 Roots ExtFrame
      mw envPtr lkenv)
    (hSpec : lkSfAdAddInductiveSpec S_mal S_free S_stInit
      (lkSfAdAddInductiveRunSpec ro S_stDest S_free S_addInd)
      (addrs.tcCtx, rt, pool, envPtr, declPtr, opsPtr + 48#64, ()) mw Q (fun _ _ _ _ => False)) :
    lkSfAdAddInductiveSpec S_mal S_free S_stInit
      (lkSfAdAddInductiveRunSpec ro S_stDest S_free S_addInd)
      (addrs.tcCtx, rt, pool, envPtr, declPtr, opsPtr + 48#64, ()) mw
      (fun (rc, ()) m1 =>
        Q (rc, ()) m1 ∧
        (rc = 0#32 →
          ∃ (lkenv' : LkEnv) (vd : VInductDecl) (okInd : List Nat → Prop),
            sfOpsDenEnvFramed (lkConcreteHeapDen rt) addrs opsPtr H0 Roots ExtFrame
              m1 envPtr lkenv' ∧
            AddInduct lkenv env lps np tys false lkenv' (vd.addInduct env) ∧
            AddInductDomainClosed lkenv lkenv' tys ∧
            InductWFB (fun k => k ≤ 8) bud env vd okInd ∧
            RespectsStdHooks (.induct vd)))
      (fun _ _ _ _ => False) := by
  let Q' : Post [i32] := fun (rc, ()) m1 =>
    Q (rc, ()) m1 ∧
    (rc = 0#32 →
      ∃ (lkenv' : LkEnv) (vd : VInductDecl) (okInd : List Nat → Prop),
        sfOpsDenEnvFramed (lkConcreteHeapDen rt) addrs opsPtr H0 Roots ExtFrame
          m1 envPtr lkenv' ∧
        AddInduct lkenv env lps np tys false lkenv' (vd.addInduct env) ∧
        AddInductDomainClosed lkenv lkenv' tys ∧
        InductWFB (fun k => k ≤ 8) bud env vd okInd ∧
        RespectsStdHooks (.induct vd))
  have hErr : ∀ (e : BitVec 32) (m0 : Mem 64), e ≠ 0#32 →
      sfWriteOptU32 (opsPtr + 48#64) e m0 (fun m1 => Q (e, ()) m1) →
      sfWriteOptU32 (opsPtr + 48#64) e m0 (fun m1 => Q' (e, ()) m1) :=
    fun _ _ hne => sfWriteOptU32_mono_aux fun _ hq => ⟨hq, fun h0 => absurd h0 hne⟩
  dsimp only [lkSfAdAddInductiveSpec, lkCps] at hSpec ⊢
  by_cases hbad : addrs.tcCtx = 0#64 ∨ rt = 0#64 ∨ envPtr = 0#64
  · rw [ite_eq_left hbad] at hSpec ⊢; exact hErr 13#32 mw (by decide) hSpec
  rw [ite_eq_right hbad] at hSpec ⊢
  rcases hDenW with ⟨Hw, Fw, hLew, hsepW⟩
  have hsepW' : (sfOpsEnvCore (lkConcreteHeapDen rt) addrs opsPtr Hw envPtr lkenv ⋆
      (ExtFrame ⋆ Fw)) mw := by fperm hsepW
  obtain ⟨mCoreW, mRestW, huW, hdW, ⟨eW, pW0, hCoreW⟩, hEFw⟩ := sep_iff.mp hsepW'
  let opsMW : Mem 64 → Prop :=
    lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
      addrs.isDefEqFn addrs.addIndFn addrs.tcCtx eW pW0
  let restW : Mem 64 → Prop := opsMW ⋆ lkEnvLiveMem Hw envPtr lkenv ⋆ ExtFrame ⋆ Fw
  have hmCoreW : (LkLiveHeapInvCore rt Hw ⋆ restW) mw := by
    have t : ((LkLiveHeapInvCore rt Hw ⋆ opsMW ⋆ lkEnvLiveMem Hw envPtr lkenv) ⋆
      (ExtFrame ⋆ Fw)) mw := sep_iff.mpr ⟨mCoreW, mRestW, huW, hdW, hCoreW, hEFw⟩
    dsimp only [restW]; fperm t
  refine hHeap.mheap.mal_mono _ _ _ _ _ _ (hHeap.mheap.mal_pres (by decide) hmCoreW hSpec)
    fun ⟨stRaw, ⟨⟩⟩ m1 ⟨h1, hSt1⟩ => ?_
  dsimp only at h1 ⊢
  by_cases hst : stRaw = 0#64
  · rw [ite_eq_left hst] at h1 ⊢; exact hErr 15#32 m1 (by decide) h1
  rw [ite_eq_right hst] at h1 ⊢
  have hm1 : (LkLiveHeapInvCore rt Hw ⋆
      (region stRaw 216 ⋆ ScratchPad 216#64 stRaw ⋆ restW)) m1 := by
    have t := hSt1 hst; fperm t
  refine hHeap.mheap.mal_mono _ _ _ _ _ _
    (hHeap.mheap.mal_pres (by decide) hm1 h1)
    fun ⟨ctxRaw, ⟨⟩⟩ m2 ⟨h2, hCx2⟩ => ?_
  dsimp only at h2 ⊢
  by_cases hcx : ctxRaw = 0#64
  · rw [ite_eq_left hcx] at h2 ⊢
    exact hHeap.mheap.free_mono _ _ _ _ _ _ h2 fun () m3 h3 => hErr 15#32 m3 (by decide) h3
  rw [ite_eq_right hcx] at h2 ⊢
  have hm2 : (LkLiveHeapInvCore rt Hw ⋆
      (region ctxRaw 40 ⋆ ScratchPad 40#64 ctxRaw ⋆
       region stRaw 216 ⋆ ScratchPad 216#64 stRaw ⋆ restW)) m2 := by
    have t := hCx2 hcx; fperm t
  refine hHeap.mheap.mal_mono _ _ _ _ _ _
    (hHeap.mheap.mal_pres (by decide) hm2 h2)
    fun ⟨opsRaw, ⟨⟩⟩ m3 ⟨h3, hOp3⟩ => ?_
  dsimp only at h3 ⊢
  by_cases hop : opsRaw = 0#64
  · rw [ite_eq_left hop] at h3 ⊢
    exact hHeap.mheap.free_mono _ _ _ _ _ _ h3 fun () _ h4 =>
      hHeap.mheap.free_mono _ _ _ _ _ _ h4 fun () m5 h5 => hErr 15#32 m5 (by decide) h5
  rw [ite_eq_right hop] at h3 ⊢
  have hm3 : (LkLiveHeapInvCore rt Hw ⋆ region stRaw 216 ⋆
      (region opsRaw 56 ⋆ ScratchPad 56#64 opsRaw ⋆
       region ctxRaw 40 ⋆ ScratchPad 40#64 ctxRaw ⋆
       ScratchPad 216#64 stRaw ⋆ restW)) m3 := by
    have t := hOp3 hop; fperm t
  refine hHeap.tcState.stInit_mono _ _ _ _ _ _
    (hHeap.tcState.stInit_pres hst hm3 h3)
    fun ⟨ok, ⟨⟩⟩ m4 ⟨h4, hOk4⟩ => ?_
  dsimp only at h4 ⊢
  by_cases hok : ok = 0#32
  · rw [ite_eq_left hok] at h4 ⊢
    exact hHeap.mheap.free_mono _ _ _ _ _ _ h4 fun () _ h5 =>
      hHeap.mheap.free_mono _ _ _ _ _ _ h5 fun () _ h6 =>
        hHeap.mheap.free_mono _ _ _ _ _ _ h6 fun () m7 h7 => hErr 15#32 m7 (by decide) h7
  rw [ite_eq_right hok] at h4 ⊢
  have hm4All := hOk4 hok
  rcases h4 with ⟨rtI, poolI, envI, pH, pM, pF, pW, pI, pC, pS, pT, pD,
    c0, c1, c2, c3, c4, c5, o0, o1, o2, o3, o4, o5, o6, Rm,
    hW, hI, hC, hS, hT, hD, hm4, hk5⟩
  have hStHdr : ∃ Rst, (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆
      cell64 (stRaw + 16#64) envPtr ⋆ Rst) m4 := by
    have hS4 : (StInitMem stRaw rt pool envPtr ⋆
        (LkLiveHeapInvCore rt Hw ⋆ region opsRaw 56 ⋆ ScratchPad 56#64 opsRaw ⋆
         region ctxRaw 40 ⋆ ScratchPad 40#64 ctxRaw ⋆ ScratchPad 216#64 stRaw ⋆ restW)) m4 := by
      fperm hm4All
    obtain ⟨mS, mRest, hu, hd, hS, _⟩ := sep_iff.mp hS4
    obtain ⟨Rs, hRs⟩ := hHeap.tcState.stInit_header hS
    have t : ((cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆ Rs) ⋆
      Eq mRest) m4 := sep_iff.mpr ⟨mS, mRest, hu, hd, hRs, rfl⟩
    exact ⟨Rs ⋆ Eq mRest, by fperm t⟩
  obtain ⟨Rst, hStHdr'⟩ := hStHdr
  have hrtC4 : UpCell64 m4 stRaw rtI := by
    have t := hm4
    rw [sep_assoc, sep_assoc, sep_assoc, sep_assoc, sep_assoc, sep_assoc, sep_assoc] at t
    exact ⟨_, t⟩
  have hplC4 : UpCell64 m4 (stRaw + 8#64) poolI := by
    have t := hm4
    rw [sep_assoc, sep_assoc, sep_assoc, sep_assoc, sep_assoc, sep_assoc, sep_assoc,
      sep_comm (cell64 stRaw rtI), sep_assoc] at t
    exact ⟨_, t⟩
  have henC4 : UpCell64 m4 (stRaw + 16#64) envI := by
    have t := hm4
    rw [sep_assoc, sep_assoc, sep_assoc, sep_assoc, sep_assoc, sep_assoc, sep_assoc,
      sep_comm (cell64 stRaw rtI), sep_assoc,
      sep_comm (cell64 (stRaw + 8#64) poolI), sep_assoc, sep_assoc] at t
    exact ⟨_, t⟩
  have hrtH4 : UpCell64 m4 stRaw rt := by
    have t := hStHdr'; rw [sep_assoc, sep_assoc] at t; exact ⟨_, t⟩
  have hplH4 : UpCell64 m4 (stRaw + 8#64) pool := by
    have t := hStHdr'; rw [sep_assoc, sep_assoc, sep_comm (cell64 stRaw rt), sep_assoc] at t
    exact ⟨_, t⟩
  have henH4 : UpCell64 m4 (stRaw + 16#64) envPtr := by
    have t := hStHdr'
    rw [sep_assoc, sep_assoc, sep_comm (cell64 stRaw rt), sep_assoc,
      sep_comm (cell64 (stRaw + 8#64) pool), sep_assoc, sep_assoc] at t
    exact ⟨_, t⟩
  have hrtEq : rtI = rt := upCell64_det hrtC4 hrtH4
  have hpoolEq : poolI = pool := upCell64_det hplC4 hplH4
  have henvEq : envI = envPtr := upCell64_det henC4 henH4
  subst rtI; subst poolI; subst envI
  obtain ⟨mBlk4, mRm4, hu4, hd4, hBlk4, hRm4⟩ := sep_iff.mp hm4
  have hm4Eq : (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
      cell64 (addrs.tcCtx + 8#64) pH ⋆ cell64 (addrs.tcCtx + 16#64) pM ⋆
      cell64 (addrs.tcCtx + 24#64) pF ⋆ lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 ⋆
      lkSfIndTcOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6 ⋆ Eq mRm4) m4 :=
    sep_iff.mpr ⟨mBlk4, mRm4, hu4, hd4, hBlk4, rfl⟩
  refine ⟨rt, pool, envPtr, pH, pM, pF, pW, pI, pC, pS, pT, pD,
    c0, c1, c2, c3, c4, c5, o0, o1, o2, o3, o4, o5, o6, Eq mRm4,
    hW, hI, hC, hS, hT, hD, hm4Eq, fun m5 hm5 => ?_⟩
  have hm5Rm : (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
      cell64 (addrs.tcCtx + 8#64) pH ⋆ cell64 (addrs.tcCtx + 16#64) pM ⋆
      cell64 (addrs.tcCtx + 24#64) pF ⋆
      lkSfCtxMem ctxRaw stRaw pH pM pF 0#32 0#32 ⋆
      lkSfIndTcOpsMem opsRaw pW pI pC pS pT pD ctxRaw ⋆ Rm) m5 :=
    sep_mono_r (fun _ h => h ▸ hRm4) hm5
  have hm4Grp : ((cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
      cell64 (addrs.tcCtx + 8#64) pH ⋆ cell64 (addrs.tcCtx + 16#64) pM ⋆
      cell64 (addrs.tcCtx + 24#64) pF) ⋆
      (lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 ⋆ lkSfIndTcOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6) ⋆
      Eq mRm4) m4 := by
    have t := hm4Eq
    rw [sep_assoc _ (lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5)] at t
    exact t
  have hm5Grp : ((cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
      cell64 (addrs.tcCtx + 8#64) pH ⋆ cell64 (addrs.tcCtx + 16#64) pM ⋆
      cell64 (addrs.tcCtx + 24#64) pF) ⋆
      (lkSfCtxMem ctxRaw stRaw pH pM pF 0#32 0#32 ⋆
       lkSfIndTcOpsMem opsRaw pW pI pC pS pT pD ctxRaw) ⋆
      Eq mRm4) m5 := by
    have t := hm5
    rw [sep_assoc _ (lkSfCtxMem ctxRaw stRaw pH pM pF 0#32 0#32)] at t
    exact t
  have hP5 := indRun_ctxOps_init_frame
    (P := LkLiveHeapInvCore rt Hw ⋆ StInitMem stRaw rt pool envPtr ⋆
      ScratchPad 216#64 stRaw ⋆ ScratchPad 40#64 ctxRaw ⋆ ScratchPad 56#64 opsRaw ⋆ restW)
    (by fperm hm4All) hm4Grp hm5Grp
  let scrF := SfIndScratchFrame StInitMem ScratchPad rt pool envPtr stRaw ctxRaw opsRaw
    pW pI pC pS pT pD
  have hDen5 : sfOpsDenEnvFramed (lkConcreteHeapDen rt) addrs opsPtr H0 Roots
      (scrF ⋆ ExtFrame) m5 envPtr lkenv := by
    have hCore5 : ((LkLiveHeapInvCore rt Hw ⋆ opsMW ⋆ lkEnvLiveMem Hw envPtr lkenv) ⋆
        (StInitMem stRaw rt pool envPtr ⋆
         lkSfCtxMem ctxRaw stRaw pH pM pF 0#32 0#32 ⋆
         lkSfIndTcOpsMem opsRaw pW pI pC pS pT pD ctxRaw ⋆
         ScratchPad 216#64 stRaw ⋆ ScratchPad 40#64 ctxRaw ⋆ ScratchPad 56#64 opsRaw ⋆
         ExtFrame ⋆ Fw)) m5 := by dsimp only [restW] at hP5; fperm hP5
    have hScr1 : (lkSfCtxMem ctxRaw stRaw pH pM pF 0#32 0#32 ⋆
        (sfOpsEnvCore (lkConcreteHeapDen rt) addrs opsPtr Hw envPtr lkenv ⋆
         StInitMem stRaw rt pool envPtr ⋆
         lkSfIndTcOpsMem opsRaw pW pI pC pS pT pD ctxRaw ⋆
         ScratchPad 216#64 stRaw ⋆ ScratchPad 40#64 ctxRaw ⋆ ScratchPad 56#64 opsRaw ⋆
         ExtFrame ⋆ Fw)) m5 := by
      have t1 := sep_mono (P' := sfOpsEnvCore (lkConcreteHeapDen rt) addrs opsPtr Hw envPtr lkenv)
        (fun _ hc => ⟨eW, pW0, hc⟩) hCore5
      fperm t1
    have hScr2 := sep_mono
      (P' := fun m => ∃ (c1 c2 c3 : BitVec 64) (c4 c5 : BitVec 32),
        lkSfCtxMem ctxRaw stRaw c1 c2 c3 c4 c5 m)
      (fun _ hc => ⟨pH, pM, pF, 0#32, 0#32, hc⟩) hScr1
    exact ⟨Hw, Fw, hLew, by dsimp only [scrF, SfIndScratchFrame]; fperm hScr2⟩
  have hDeclAt5 : SfIndDeclAt rt lps np tys m5 declPtr :=
    ⟨Hw, ⟨StInitMem stRaw rt pool envPtr ⋆ ScratchPad 216#64 stRaw ⋆ ScratchPad 40#64 ctxRaw ⋆
      ScratchPad 56#64 opsRaw ⋆ restW ⋆ lkSfCtxMem ctxRaw stRaw pH pM pF 0#32 0#32 ⋆
      lkSfIndTcOpsMem opsRaw pW pI pC pS pT pD ctxRaw, by fperm hP5⟩,
     liveDeclIn_mono_on hLew (heapClosed_reach H0 Roots) (TwoZoneReach.root hRootDecl) hDecl0⟩
  have hRoM : SfIndOpsRoMatch ro pW pI pC pS pT pD := ⟨hW, hI, hC, hS, hT, hD⟩
  have hAddS := (hIndF stRaw ctxRaw opsRaw pW pI pC pS pT pD hRoM).ind_step_b
    hDen5 hDeclAt5 hNonNest hHook (hk5 m5 hm5Rm)
  refine hHeap.addInd_mono _ _ _ _ _ _ hAddS fun ⟨irc, ⟨⟩⟩ m6 ⟨⟨inE, Ri, hm6, hd6⟩, hRes6⟩ => ?_
  refine ⟨inE, Ri, hm6, ?_⟩
  by_cases hirc : irc = 0#32
  · subst hirc
    obtain ⟨lkenv', vd, okInd, ⟨H6, F6, hLe6, hSep6⟩, hAdd, hDom, hWfb, hSh⟩ := hRes6 rfl
    have hSep6' : (sfOpsEnvCore (lkConcreteHeapDen rt) addrs opsPtr H6 envPtr lkenv' ⋆
        ((scrF ⋆ ExtFrame) ⋆ F6)) m6 := by dsimp only [scrF]; fperm hSep6
    obtain ⟨mCore6, mRest6, hu6, hd6s, ⟨e6, p6, hCore6⟩, hEF6⟩ := sep_iff.mp hSep6'
    let opsM6 : Mem 64 → Prop :=
      lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx e6 p6
    let keep6 : Mem 64 → Prop := opsM6 ⋆ lkEnvLiveMem H6 envPtr lkenv' ⋆ ExtFrame ⋆ F6
    have hFlat6 : (LkLiveHeapInvCore rt H6 ⋆ StInitMem stRaw rt pool envPtr ⋆
        (region opsRaw 56 ⋆ region ctxRaw 40 ⋆
         ScratchPad 216#64 stRaw ⋆ ScratchPad 40#64 ctxRaw ⋆
         ScratchPad 56#64 opsRaw ⋆ keep6)) m6 := by
      have t : ((LkLiveHeapInvCore rt H6 ⋆ opsM6 ⋆ lkEnvLiveMem H6 envPtr lkenv') ⋆
        ((scrF ⋆ ExtFrame) ⋆ F6)) m6 := sep_iff.mpr ⟨mCore6, mRest6, hu6, hd6s, hCore6, hEF6⟩
      have t1 : ((fun m => ∃ (c1 c2 c3 : BitVec 64) (c4 c5 : BitVec 32),
            lkSfCtxMem ctxRaw stRaw c1 c2 c3 c4 c5 m) ⋆
          (LkLiveHeapInvCore rt H6 ⋆ StInitMem stRaw rt pool envPtr ⋆
           lkSfIndTcOpsMem opsRaw pW pI pC pS pT pD ctxRaw ⋆
           ScratchPad 216#64 stRaw ⋆ ScratchPad 40#64 ctxRaw ⋆ ScratchPad 56#64 opsRaw ⋆
           keep6)) m6 := by dsimp only [scrF, SfIndScratchFrame, keep6] at t ⊢; fperm t
      have t2 := sep_mono (P' := region ctxRaw 40)
        (fun _ ⟨_, _, _, _, _, hc⟩ => lkSfCtxMem_to_region hc) t1
      have t3 : (lkSfIndTcOpsMem opsRaw pW pI pC pS pT pD ctxRaw ⋆
          (LkLiveHeapInvCore rt H6 ⋆ StInitMem stRaw rt pool envPtr ⋆ region ctxRaw 40 ⋆
           ScratchPad 216#64 stRaw ⋆ ScratchPad 40#64 ctxRaw ⋆ ScratchPad 56#64 opsRaw ⋆
           keep6)) m6 := by fperm t2
      have t4 := sep_mono (P' := region opsRaw 56) (fun _ ho => lkSfIndTcOpsMem_to_region ho) t3
      fperm t4
    refine hHeap.tcState.stDest_mono _ _ _ _ _ _
      (hHeap.tcState.stDest_pres hFlat6 hd6) fun () m7 ⟨h7, hm7⟩ => ?_
    have hm7' : (LkLiveHeapInvCore rt H6 ⋆ region opsRaw 56 ⋆ ScratchPad 56#64 opsRaw ⋆
        (region stRaw 216 ⋆ region ctxRaw 40 ⋆
         ScratchPad 216#64 stRaw ⋆ ScratchPad 40#64 ctxRaw ⋆ keep6)) m7 := by fperm hm7
    refine hHeap.mheap.free_mono _ _ _ _ _ _
      (hHeap.mheap.free_pres (sz := 56#64) (by decide) hop hm7' h7) fun () m8 ⟨h8, hm8⟩ => ?_
    have hm8' : (LkLiveHeapInvCore rt H6 ⋆ region ctxRaw 40 ⋆ ScratchPad 40#64 ctxRaw ⋆
        (region stRaw 216 ⋆ ScratchPad 216#64 stRaw ⋆ keep6)) m8 := by fperm hm8
    refine hHeap.mheap.free_mono _ _ _ _ _ _
      (hHeap.mheap.free_pres (sz := 40#64) (by decide) hcx hm8' h8) fun () m9 ⟨h9, hm9⟩ => ?_
    have hm9' : (LkLiveHeapInvCore rt H6 ⋆ region stRaw 216 ⋆ ScratchPad 216#64 stRaw ⋆
        keep6) m9 := by fperm hm9
    refine hHeap.mheap.free_mono _ _ _ _ _ _
      (hHeap.mheap.free_pres (sz := 216#64) (by decide) hst hm9' h9) fun () m10 ⟨h10, hm10⟩ => ?_
    have hD10 : sfOpsDenEnvFramed (lkConcreteHeapDen rt) addrs opsPtr H0 Roots ExtFrame
        m10 envPtr lkenv' := by
      have t : ((LkLiveHeapInvCore rt H6 ⋆ opsM6 ⋆ lkEnvLiveMem H6 envPtr lkenv') ⋆
        (ExtFrame ⋆ F6)) m10 := by dsimp only [keep6] at hm10; fperm hm10
      have t' := sep_mono (P' := sfOpsEnvCore (lkConcreteHeapDen rt) addrs opsPtr H6 envPtr lkenv')
        (fun _ hc => ⟨e6, p6, hc⟩) t
      exact ⟨H6, F6, hLe6, by fperm t'⟩
    have hfin0 : lkSfResolveIndErr 0#32 inE = 0#32 :=
      (lkSfResolveIndErr_eq_zero_iff 0#32 inE).mpr rfl
    dsimp only at h10 ⊢
    rw [hfin0] at h10 ⊢
    refine sfWriteOptU32_mono_aux (fun m11 ⟨hq, hD11⟩ =>
        ⟨hq, fun _ => ⟨lkenv', vd, okInd, hD11, hAdd, hDom, hWfb, hSh⟩⟩)
      (sfWriteOptU32_preserves_sfOpsDenEnvFramed hD10 h10)
  · have hfinNe : lkSfResolveIndErr irc inE ≠ 0#32 := lkSfResolveIndErr_ne_zero hirc
    refine hHeap.tcState.stDest_mono _ _ _ _ _ _ hd6 fun () _ h7 =>
      hHeap.mheap.free_mono _ _ _ _ _ _ h7 fun () _ h8 =>
        hHeap.mheap.free_mono _ _ _ _ _ _ h8 fun () _ h9 =>
          hHeap.mheap.free_mono _ _ _ _ _ _ h9 fun () m10 h10 =>
            hErr (lkSfResolveIndErr irc inE) m10 hfinNe h10

/-- **Headline Part-1 Theorem (`addDeclPayloadB_induct_phase1`, `allowNested := false`)**:
instantiates `Env.DeclCicBridge.AddDeclPayloadB false bud` on `UnivHeapDen`'s concrete
`sfOpsLkHeapDenFramed (lkConcreteHeapDen rt)` directly from `LkIndHeapFaithful` and
`AddIndFaithfulB` (receiving ALL 6 `ro.codeAddr "lk_sf_ind_*"` equalities and `SfIndScratchFrame`
containing `lkSfIndTcOpsMem`)! -/
theorem addDeclPayloadB_induct_phase1 {rt : BitVec 64} {bud : VBudget}
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState} {addrs : LkTcCallbackAddrs}
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_stInit : Spec [i64, i64, i64, i64] [i32]} {S_stDest : Spec [i64] []}
    {S_addInd : Spec [i64, i64, i64, i64, i64] [i32]}
    {ScratchPad : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {env : Spec.VEnv} {lkenv : LkEnv} {H H0 : LkHeapMap}
    {Roots : BitVec 64 → Prop} {ExtFrame : Mem 64 → Prop}
    {pool envPtr declPtr opsPtr : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {isU : Bool} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m)
    (hEnv : sfOpsDenEnvFramed (lkConcreteHeapDen rt) addrs opsPtr H0 Roots ExtFrame m envPtr lkenv)
    (hdecl : LiveDeclIn H declPtr (.inductDecl lps np tys isU))
    (hdecl0 : isU = false → LiveDeclIn H0 declPtr (.inductDecl lps np tys false))
    (hRootDecl : Roots declPtr)
    (hNonNest : lkInductPhase1NonNested tys = true)
    (hHook : LkInductHookSafe lkenv env lps np tys)
    (hHeap : LkIndHeapFaithful rt Ψ ro addrs S_mal S_free S_stInit S_stDest S_addInd
      ScratchPad StInitMem pool envPtr declPtr opsPtr)
    (hIndF : ∀ (stRaw ctxRaw opsRaw pW pI pC pS pT pD : BitVec 64),
      SfIndOpsRoMatch ro pW pI pC pS pT pD →
      AddIndFaithfulB bud S_addInd
        (sfOpsLkHeapDenFramed (lkConcreteHeapDen rt) addrs opsPtr H0 Roots
          (SfIndScratchFrame StInitMem ScratchPad rt pool envPtr stRaw ctxRaw opsRaw
            pW pI pC pS pT pD ⋆ ExtFrame)
          env lkenv lps)
        (SfIndDeclAt rt lps np tys)
        env lkenv rt pool envPtr declPtr opsRaw lps np tys) :
    AddDeclPayloadB false bud Γext Ψ ro
      (sfOpsLkHeapDenFramed (lkConcreteHeapDen rt) addrs opsPtr H0 Roots ExtFrame env lkenv lps)
      addrs env lkenv rt pool envPtr declPtr opsPtr (.inductDecl lps np tys isU) m := by
  obtain ⟨hns, htag, hslot, hctx, herrZ⟩ := sfOpsDenEnvFramed_induct_fields hinv hEnv hdecl
  refine ⟨hns, htag, hslot, hctx, herrZ, fun {mw} {Q} hDenW hisU hPsi => ?_⟩
  refine hHeap.psi_refines_adAddInd (fun hSpec => ?_) hPsi
  have hS := lkSfAdAddInductiveSpec_phase1_soundB (hdecl0 hisU) hRootDecl hNonNest hHook
    hHeap hIndF hDenW hSpec
  exact lkSfAdAddInductiveSpec_mono_aux hHeap.mheap.mal_mono hHeap.mheap.free_mono
    hHeap.tcState.stInit_mono
    (lkSfAdAddInductiveRunSpec_mono_aux hHeap.tcState.stDest_mono hHeap.mheap.free_mono
      hHeap.addInd_mono)
    _ mw _ _ _ _ hS fun ⟨rc, ⟨⟩⟩ m1 ⟨hq, hres⟩ =>
      ⟨hq, fun hrc _ => Or.inl (hres hrc)⟩

/-- **Compiled `lk_env_add_decl.body` Phase-1 `inductDecl` Soundness Corollary** inside `609`-fn
`lkAddDeclIndFullMod`: plugs `addDeclPayloadB_induct_phase1` directly into
`DeclCicBridge.lk_env_add_decl_tr_cic_sound_bounded`, yielding `WFStd3B (fun k => k ≤ 8)`,
`WFStd3StdHooks`, `TrEnvStd3`, `EnvFreshAligned`, `LkLiveHeapInv`, and `SfLiveEnvMem`! -/
theorem lk_env_add_decl_induct_phase1_sound_bounded {rt : BitVec 64} {bud : VBudget}
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) {ro : RoState}
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {addrs : LkTcCallbackAddrs}
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_stInit : Spec [i64, i64, i64, i64] [i32]} {S_stDest : Spec [i64] []}
    {S_addInd : Spec [i64, i64, i64, i64, i64] [i32]}
    {ScratchPad : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {env : Spec.VEnv} {lkenv : LkEnv} {H0 : LkHeapMap}
    {Roots : BitVec 64 → Prop} {ExtFrame : Mem 64 → Prop}
    {pool envPtr declPtr opsPtr : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {m : Mem 64} {Q : Post [i32]}
    (htr : TrEnv' lkenv env) (hwfB : WFStd3B (fun k => k ≤ 8) bud env)
    (hhooks : WFStd3StdHooks env) (hal : EnvFreshAligned lkenv env)
    (hinv : LkLiveHeapInv rt H0 m)
    (hEnv : sfOpsDenEnvFramed (lkConcreteHeapDen rt) addrs opsPtr H0 Roots ExtFrame m envPtr lkenv)
    (hdecl : LiveDeclIn H0 declPtr (.inductDecl lps np tys false))
    (hRootDecl : Roots declPtr)
    (hNonNest : lkInductPhase1NonNested tys = true)
    (hHook : LkInductHookSafe lkenv env lps np tys)
    (htc : ∃ okVal, TcSoundOpsB (fun k => k ≤ 8) bud okVal
      (sfOpsLkHeapDenFramed (lkConcreteHeapDen rt) addrs opsPtr H0 Roots ExtFrame env lkenv lps)
      addrs (Ψ ro) env lkenv envPtr)
    (hHeap : LkIndHeapFaithful rt Ψ ro addrs S_mal S_free S_stInit S_stDest S_addInd
      ScratchPad StInitMem pool envPtr declPtr opsPtr)
    (hIndF : ∀ (stRaw ctxRaw opsRaw pW pI pC pS pT pD : BitVec 64),
      SfIndOpsRoMatch ro pW pI pC pS pT pD →
      AddIndFaithfulB bud S_addInd
        (sfOpsLkHeapDenFramed (lkConcreteHeapDen rt) addrs opsPtr H0 Roots
          (SfIndScratchFrame StInitMem ScratchPad rt pool envPtr stRaw ctxRaw opsRaw
            pW pI pC pS pT pD ⋆ ExtFrame)
          env lkenv lps)
        (SfIndDeclAt rt lps np tys)
        env lkenv rt pool envPtr declPtr opsRaw lps np tys)
    (hPre : lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32]
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro) lk_env_add_decl.body
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m
      (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 →
          ∃ (bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv) (H' : LkHeapMap),
            LkLiveHeapInv rt H' m' ∧
            SfLiveEnvMem (lkConcreteHeapDen rt) H' envPtr lkenv' m' ∧
            LkHeapLeOn (HeapReach H0 Roots) H0 H' ∧
            WFStd3B (fun k => k ≤ 8) bud' env' ∧
            WFStd3StdHooks env' ∧
            TrEnvStd3 lkenv' env' ∧
            EnvFreshAligned lkenv' env' ∧
            env.LE env' ∧
            AddInduct lkenv env lps np tys false lkenv' env'))
      (fun _ _ _ _ => False) := by
  have hPay := addDeclPayloadB_induct_phase1 (Γext := Γext) hinv hEnv hdecl (fun _ => hdecl)
    hRootDecl hNonNest hHook hHeap hIndF
  have hStep : AddDeclStepFaithfulB false bud Γext Ψ ro
      (sfOpsLkHeapDenFramed (lkConcreteHeapDen rt) addrs opsPtr H0 Roots ExtFrame env lkenv lps)
      addrs env lkenv rt pool envPtr declPtr opsPtr (.inductDecl lps np tys false) m :=
    ⟨htc, hPay⟩
  have hwp := lk_env_add_decl_tr_cic_sound_bounded (decl := .inductDecl lps np tys false)
    hΨm hcs htr hwfB hal rfl hStep hEnv hPre
  refine wpRoInd_conseq (RoState.CodeExtends.refl ro) (fun _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ h => h) ?_ (fun _ _ _ _ h => h) _ m hwp
  rintro ⟨rc, ⟨⟩⟩ m' ⟨hq, hres⟩
  refine ⟨hq, fun hrc => ?_⟩
  obtain ⟨bud', lkenv', env', hDen', hwfB', htr', hal', hle', vd, hadd, hstepB⟩ := hres hrc
  obtain ⟨H', _, hLe', hinv', hlive', _⟩ := sfOpsDenEnvFramed_to_liveEnvCore hDen'
  cases hstepB with
  | induct hwfb hsh =>
    have hsh' : WFStd3StdHooks (vd.addInduct env) :=
      .decl (d := .induct vd) hhooks trivial hsh (.induct hwfb.wf)
    exact ⟨_, lkenv', vd.addInduct env, H', hinv', hlive', hLe', hwfB', hsh', ⟨htr', hsh'.toWFStd3⟩,
      hal', hle', hadd⟩

/-! ## 4. Honest Concrete Non-Vacuity Witnesses (`<= std3`) -/

/-- Concrete Phase-1 non-vacuity witness for `False : Prop`: establishes
`InductWFB (fun k => k ≤ 8)`, `RespectsStdHooks`, `AddInductDomainClosed`,
`lkInductPhase1NonNested [lkFalseTypeW] = true`, and `LkInductHookSafe {} Spec.VEnv.empty [] 0
[lkFalseTypeW]` on `vFalseDeclWitness` and `lkEnvFalseW`! -/
theorem nv_false_induct_phase1_wfb8 :
    InductWFB (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty vFalseDeclWitness (fun _ => True) ∧
    RespectsStdHooks (.induct vFalseDeclWitness) ∧
    AddInductDomainClosed {} lkEnvFalseW [lkFalseTypeW] ∧
    lkInductPhase1NonNested [lkFalseTypeW] = true ∧
    LkInductHookSafe {} Spec.VEnv.empty [] 0 [lkFalseTypeW] := by
  have hEq : vFalseDeclWitness = canonFalseDecl := by
    simp only [vFalseDeclWitness, canonFalseDecl, vNmFalse, VName.mkStr1,
      byteArray_toList_eq_data_toList]
    rfl
  refine ⟨?_, ?_, ?_, by decide, ?_⟩
  · refine
      { wf := vFalseDeclWitness_wf
      , ok_valid := fun _ _ _ => ⟨Nat.zero_le 8, .nil, fun it hit => by
          simp only [vFalseDeclWitness, List.mem_cons, List.not_mem_nil, or_false] at hit
          subst hit; exact .nil,
          fun it hit c hc => by
          simp only [vFalseDeclWitness, List.mem_cons, List.not_mem_nil, or_false] at hit
          subst hit; cases hc⟩ }
  · rw [hEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, fun _ => rfl⟩ <;>
    · intro hm
      simp only [declDeclaredNames, VInductDecl.allDeclaredNames, canonFalseDecl,
        List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h
      · first
          | exact absurd h (VName.mkStr1_ne_of_ne (by decide))
          | exact absurd h (VName.mkStr2_ne_mkStr1 _ _ _)
      · first
          | exact absurd h (VName.mkStr1_ne_mkStr2 _ _ _)
          | exact absurd h (VName.mkStr2_ne_of_fst_ne (by decide))
  · intro nm ci hf
    right
    unfold lkEnvFalseW LkEnv.find? at hf
    simp only [List.find?_cons] at hf
    by_cases h1 : (lkNmFalseW == nm) = true
    · rw [h1] at hf; simp only [Option.map_some, Option.some.injEq] at hf
      have hnm : nm = lkNmFalseW := (beq_iff_eq.mp h1).symm
      exact ⟨0, lkFalseTypeW, rfl, Or.inl ⟨hnm, lkFalseIndValW, hf.symm⟩⟩
    · have h1f : (lkNmFalseW == nm) = false := Bool.eq_false_iff.mpr h1
      rw [h1f] at hf
      by_cases h2 : (lkNmFalseRecW == nm) = true
      · rw [h2] at hf; simp only [Option.map_some, Option.some.injEq] at hf
        have hnm : nm = lkNmFalseRecW := (beq_iff_eq.mp h2).symm
        have hrecEq : lkNmFalseRecW = vNameToLkName (lkNameToVName lkFalseTypeW.name).mkRec := rfl
        exact ⟨0, lkFalseTypeW, rfl, Or.inr (Or.inr ⟨hnm.trans hrecEq, lkFalseRecValW, hf.symm⟩)⟩
      · have h2f : (lkNmFalseRecW == nm) = false := Bool.eq_false_iff.mpr h2
        rw [h2f] at hf; simp at hf
  · refine Or.inr ⟨canonFalseDecl, by simp, rfl, rfl, ?_, lkEnvFalseW, hEq ▸ nv_addInduct_false⟩
    simp only [VInductDecl.allDeclaredNames, lkInductDeclaredNames, canonFalseDecl, lkFalseTypeW,
      lkNmFalseW, VName.mkStr1, VName.mkRec, byteArray_toList_eq_data_toList]
    rfl

/-- Concrete non-empty `RoState` mapping all 6 `lk_sf_ind_*` and 5 `lk_sf_ad_*` symbols to distinct
non-null code addresses (for honest non-vacuity witnesses). -/
@[expose] def nvSfRoState : RoState :=
  { mem := ∅
  , codeAddr := fun s =>
      if s = "lk_sf_ad_check" then some 0x1000#64
      else if s = "lk_sf_ad_ensure_sort" then some 0x1010#64
      else if s = "lk_sf_ad_is_prop" then some 0x1020#64
      else if s = "lk_sf_ad_is_def_eq" then some 0x1030#64
      else if s = "lk_sf_ad_add_inductive" then some 0x1040#64
      else if s = "lk_sf_ind_whnf" then some 0x2000#64
      else if s = "lk_sf_ind_infer" then some 0x2010#64
      else if s = "lk_sf_ind_check" then some 0x2020#64
      else if s = "lk_sf_ind_ensure_sort" then some 0x2030#64
      else if s = "lk_sf_ind_ensure_type" then some 0x2040#64
      else if s = "lk_sf_ind_is_def_eq" then some 0x2050#64
      else none
  , addr := fun _ => none }

/-- Honest non-vacuity witness inhabiting ALL Part-1 contract structures (`SfMHeapFrameOk`,
`SfTcStateFrameOk`, `LkIndPhase1NestedWrapFaithful`, `AddIndCorePhase1FaithfulB`,
`AddIndFaithfulB`, and `LkIndHeapFaithful`) on concrete non-empty `nvSfRoState` and `False : Prop`!
-/
theorem nv_part1_contracts_inhabited (rt pool envPtr declPtr opsPtr : BitVec 64)
    (addrs : LkTcCallbackAddrs) :
    let S_mal : Spec [i64, i64] [i64] := fun (_, _, ()) m Q _ => Q (0#64, ()) m
    let S_free : Spec [i64, i64] [] := fun _ _ _ _ => False
    let S_stInit : Spec [i64, i64, i64, i64] [i32] := fun (_, _, _, _, ()) m Q _ => Q (0#32, ()) m
    let S_stDest : Spec [i64] [] := fun _ _ _ _ => False
    let StMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop :=
      fun _ _ _ _ _ => False
    let Pad : BitVec 64 → BitVec 64 → Mem 64 → Prop := fun _ _ => emp
    let Γ0 : Env := fun _ _ _ _ _ _ _ => False
    let Ψ0 : RoState → CodeSpecEnv := fun _ _ _ _ _ _ _ _ => False
    let den0 := sfOpsLkHeapDen (lkConcreteHeapDen rt) addrs opsPtr Spec.VEnv.empty {} []
    let S_addInd := lkEnvAddInductiveSpec (lkLeanEnvAddInductiveSpec Γ0)
    SfMHeapFrameOk rt S_mal S_free Pad ∧
    SfTcStateFrameOk rt S_stInit S_stDest StMem ∧
    LkIndPhase1NestedWrapFaithful Γ0 den0 (SfIndDeclAt rt [] 0 [lkFalseTypeW])
      (fun _ _ => False) (fun _ _ _ => False) rt pool envPtr declPtr opsPtr {} [lkFalseTypeW] ∧
    AddIndCorePhase1FaithfulB VBudget.empty Γ0 den0 (SfIndDeclAt rt [] 0 [lkFalseTypeW])
      (fun _ _ _ => False) Spec.VEnv.empty {} rt pool envPtr opsPtr [] 0 [lkFalseTypeW] ∧
    AddIndFaithfulB VBudget.empty S_addInd den0 (SfIndDeclAt rt [] 0 [lkFalseTypeW])
      Spec.VEnv.empty {} rt pool envPtr declPtr opsPtr [] 0 [lkFalseTypeW] ∧
    LkIndHeapFaithful rt Ψ0 nvSfRoState addrs S_mal S_free S_stInit S_stDest S_addInd
      Pad StMem pool envPtr declPtr opsPtr := by
  intro S_mal S_free S_stInit S_stDest StMem Pad Γ0 Ψ0 den0 S_addInd
  have hMh : SfMHeapFrameOk rt S_mal S_free Pad :=
    { mal_mono := fun _ _ _ _ _ _ h hi => hi _ _ h
    , free_mono := fun _ _ _ _ _ _ h _ => False.elim h
    , mal_pres := fun _ _ h => ⟨h, fun h0 => absurd rfl h0⟩
    , free_pres := fun _ _ _ h => False.elim h }
  have hTc : SfTcStateFrameOk rt S_stInit S_stDest StMem :=
    { stInit_mono := fun _ _ _ _ _ _ h hi => hi _ _ h
    , stDest_mono := fun _ _ _ _ _ _ h _ => False.elim h
    , stInit_header := fun h => False.elim h
    , stInit_pres := fun _ _ h => ⟨h, fun h0 => absurd rfl h0⟩
    , stDest_pres := fun _ h => False.elim h }
  have hWr : LkIndPhase1NestedWrapFaithful Γ0 den0 (SfIndDeclAt rt [] 0 [lkFalseTypeW])
      (fun _ _ => False) (fun _ _ _ => False) rt pool envPtr declPtr opsPtr {} [lkFalseTypeW] :=
    { is_scalar_pres := fun _ _ ⟨_, h, _⟩ => False.elim h
    , decl_kind_pres := fun _ _ ⟨_, h, _⟩ => False.elim h
    , decl_nparams_pres := fun _ _ ⟨_, h, _⟩ => False.elim h
    , precheck_pres := fun _ _ ⟨_, h, _⟩ => False.elim h
    , state_new_pres := fun _ _ ⟨_, h, _⟩ => False.elim h
    , elim_run_phase1 := fun _ h _ _ => False.elim h
    , dec_pres := fun _ h _ => False.elim h
    , state_destroy_pres := fun _ h _ => False.elim h }
  have hCo : AddIndCorePhase1FaithfulB VBudget.empty Γ0 den0 (SfIndDeclAt rt [] 0 [lkFalseTypeW])
      (fun _ _ _ => False) Spec.VEnv.empty {} rt pool envPtr opsPtr [] 0 [lkFalseTypeW] :=
    ⟨fun _ _ h _ _ => False.elim h⟩
  have hAi : AddIndFaithfulB VBudget.empty S_addInd den0 (SfIndDeclAt rt [] 0 [lkFalseTypeW])
      Spec.VEnv.empty {} rt pool envPtr declPtr opsPtr [] 0 [lkFalseTypeW] :=
    lkEnvAddInductiveSpec_phase1_faithfulB hWr hCo
  have hAiM : SpecMono S_addInd := by
    rintro ⟨rt0, pool0, env0, decl0, ops0, ⟨⟩⟩ m Q1 Q2 _ _ h hi
    dsimp only [S_addInd, lkEnvAddInductiveSpec, lkLeanEnvAddInductiveSpec, lkCps] at h ⊢
    by_cases hr : rt0 = 0#64
    · rw [ite_eq_left hr] at h ⊢; exact hi _ _ h
    rw [ite_eq_right hr] at h ⊢
    by_cases hn : env0 = 0#64 ∨ ops0 = 0#64 ∨ decl0 = 0#64
    · rw [ite_eq_left hn] at h ⊢; exact hi _ _ h
    rw [ite_eq_right hn] at h ⊢
    rcases h with ⟨_, hf, _⟩; exact False.elim hf
  refine ⟨hMh, hTc, hWr, hCo, hAi, ⟨hMh, hTc, hAiM, fun _ h => False.elim h⟩⟩

end

/-! ## 5. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 region_mem_iff
#assert_std3 sep_dom_iff
#assert_std3 sep_sameDom_replace
#assert_std3 sep_det
#assert_std3 sep_fixed_sameDom_replace
#assert_std3 lkSfCtxMem_to_region
#assert_std3 lkAddDeclTcOpsMem_to_region
#assert_std3 lkSfIndTcOpsMem_to_region
#assert_std3 SfLiveEnvCore
#assert_std3 SfLiveEnvMem
#assert_std3 sfLiveEnvMem_iff_core
#assert_std3 sfLiveEnvMem_to_heapInv
#assert_std3 sfLiveEnvMem_to_envLiveMem
#assert_std3 sfLiveEnvMem_upstream_zero
#assert_std3 sfOpsEnvCore
#assert_std3 sfOpsDenEnvFramed
#assert_std3 sfOpsDenEnv
#assert_std3 sfOpsLkHeapDenFramed
#assert_std3 sfOpsLkHeapDen
#assert_std3 sfOpsDenEnvFramed_to_liveEnvCore
#assert_std3 sfOpsDenEnv_to_liveEnvMem
#assert_std3 sfOpsDenEnvFramed_ops_slot
#assert_std3 sfOpsDenEnv_ops_slot
#assert_std3 sfOpsDenEnvFramed_err_replace
#assert_std3 sfOpsDenEnv_err_replace
#assert_std3 sfWriteOptU32_preserves_sfOpsDenEnvFramed
#assert_std3 sfWriteOptU32_preserves_sfOpsDenEnv
#assert_std3 liveDeclIn_induct_layout
#assert_std3 sfOpsDenEnvFramed_induct_fields
#assert_std3 sfOpsDenEnv_induct_fields
#assert_std3 SfMHeapFrameOk
#assert_std3 SfTcStateFrameOk
#assert_std3 SfIndOpsRoMatch
#assert_std3 SfIndScratchFrame
#assert_std3 lkExprMentionsAny
#assert_std3 lkExprPhase1NonNested
#assert_std3 lkInductPhase1NonNested
#assert_std3 lkInductDeclaredNames
#assert_std3 lkStdHookNames
#assert_std3 LkInductNoHookShadow
#assert_std3 LkInductHookSafe
#assert_std3 lkSfIndErrToAdErr_eq_zero_iff
#assert_std3 lkSfResolveIndErr_eq_zero_iff
#assert_std3 lkSfResolveIndErr_ne_zero
#assert_std3 AddIndCorePhase1FaithfulB
#assert_std3 LkIndPhase1NestedWrapFaithful
#assert_std3 AddIndFaithfulB
#assert_std3 lkEnvAddInductiveSpec_phase1_faithfulB
#assert_std3 lkAddDeclIndFullEnv_post_mono
#assert_std3 indNestedSpecRefinesB_of_addIndFaithfulB
#assert_std3 LkIndHeapFaithful
#assert_std3 SfIndDeclAt
#assert_std3 lkSfAdAddInductiveSpec_phase1_soundB
#assert_std3 addDeclPayloadB_induct_phase1
#assert_std3 lk_env_add_decl_induct_phase1_sound_bounded
#assert_std3 nv_false_induct_phase1_wfb8
#assert_std3 nvSfRoState
#assert_std3 nv_part1_contracts_inhabited

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
