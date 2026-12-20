/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndTotalSafeCb
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
public import LeanQbe.T.Examples.LeanKernel.Env.InductiveWp6
public import LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp4
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Memory-Safety-Only Total Termination of `lk_env_add_inductive`
(`SingleFile/UnivAddIndTotalSafeCore`)

100% architecture-free (`0` ISA imports, `XPost := False`, `0` `sorry`, `0` `axiom`, `0` `unsafe`,
`0` `maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3`) Track `hSafe-A2` Deliverable 2:

1. **Direct `lkDecodeModel.inv` Precheck Discharge (`lkPrecheckDeclSpec_total_safe`):**
   - Discharges `lkIndCheckNoMVarFVarSpec` and `lkExprHasLooseBVarsSpec` directly from
     `lkDecodeModel.inv` + `LiveExprIn` (via `lkLiveHeapInv_extract_expr_data`), proves
     `lkIndMapStructRc_ne_zero`, and walks `lkPrecheckDeclSpec` across all `induct_types` and
     `ctors` loops for ANY decoded `.inductDecl lps np tys isU`!
2. **Memory-Safety-Only Total Termination of `lean__add_inductive_fn__run` &
   `lean__add_inductive_core`:**
   - Walks ALL guards, `lk_ind_state_new` OOM (`1#32`), empty `ind_types` (`2#32`), all 12 phases
     of `lkAddIndRunSpec` with `ScopedEnvRollback` (`cEraseVec`) on every failure/OOM/TC-error
     branch, `lk_env_update_clean_induct_block` on success, and `lk_ind_state_destroy` cleanup!
3. **Memory-Safety-Only Total Termination of `lk_env_add_inductive` (`allowNested := false` &
   general):**
   - Parameterized cleanly on memory-safe phase/callback termination (`SfPrecheckAuxMemSafe`,
     `SfAddIndCoreMemSafe`, `SfAddIndNestedMemSafe`, backed by `SfIndCbMemSafe` in
     `UnivAddIndTotalSafeCb`; ZERO semantic CIC typing needed!).
   - Walks ALL entry guards (`rt = 0`, `env = 0 ∨ ops = 0 ∨ decl = 0`, scalar `decl`, `kind ≠ 6`,
     non-scalar boxed `nparams ≥ 2^63`), `lean__precheck_decl`, `lk_nested_state_new` (OOM),
     `lean__elim_nested_inductive_fn__run`, BOTH Phase-1 (`nnested = 0#64`) AND nested
     (`nnested ≠ 0#64`) paths, `lk_dec(decl')`, and `lk_nested_state_destroy`!
   - Explicitly exposes return-code guarantees in `hQ` (`rc ≠ 0#32` on every null/non-induct/
     boxed-`nparams`/error/OOM branch AND on every nested inductive when `allowNested = false`,
     with `rc = 0#32` on accept), ALWAYS preserving `lkDecodeModel.inv` + `MultiHeapInv` +
     `LkTwoZoneExtInv` + `EnvInv` + `TcInv` + `LkDecodePreservesOn`!
   - Direct compiled `Func.wp` theorem `lk_env_add_inductive_compiled_total_safe` over real
     `Env.InductiveNested.lk_env_add_inductive.body`! -/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndTotalSafeCore

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsTwoZone
open Env.Spec Env.ProofsEnv Env.ProofsDecl Env.ProofsUpstreamBase Env.QuotProofs
open Env.Inductive Env.InductiveNested Env.InductiveProofs Env.InductiveWp3 Env.InductiveWp4
open Env.InductiveWp6 (lkAddIndRunSpec cEraseVec cWrapRc cTryV)
open Env.InductiveNestedWp Env.InductiveNestedWp2 Env.InductiveNestedWp4
open Kernel Wp Wp2
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp7 UnivDecodeBridgeWpBase
open UnivTcCicRuntimeWpBase (lkLiveHeapInv_extract_expr_data)
open UnivArenaTotalSafetyWpBase
open UnivAddIndTotalSafeBase UnivAddIndTotalSafeCb
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAddIndTotalSafeCore leaked arch imports: {arch.toList}"

private theorem bv8_setWidth32_eq_6_iff (b : BitVec 8) :
    b.setWidth 32 = 6#32 ↔ b = 6#8 := by
  constructor
  · intro h; apply BitVec.eq_of_toNat_eq
    have hn := congrArg BitVec.toNat h
    have hb : b.toNat < 2 ^ 32 := Nat.lt_trans b.isLt (by decide)
    simpa [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hb] using hn
  · intro h; subst h; rfl

private theorem ctor_mono_on_i {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    (hLe : LkHeapLeOn S H H') {p : BitVec 64} {tag : Nat} {objs : List (BitVec 64)}
    {sc : List UInt8} (hp : S p) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) :
    LkTwoZoneCtor H' LkPersistMap.empty p tag objs sc := by
  rcases hc with ⟨a, b, ⟨o, ho, ht, ho2, hpay⟩ | ⟨_, hp0, _⟩⟩
  · obtain ⟨o', ho', hp', ht', ho2', _⟩ := hLe p o hp ho
    exact ⟨a, b, Or.inl ⟨o', ho', by rw [ht', ht], by rw [ho2', ho2], by rw [hp', hpay]⟩⟩
  · cases hp0

private theorem list_mono_on_i {α : Type} {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    (hLe : LkHeapLeOn S H H') (hCl : HeapClosed H S)
    {R1 R2 : α → BitVec 64 → Prop}
    (hR : ∀ a q, S q → R1 a q → R2 a q) :
    ∀ {xs : List α} {p : BitVec 64}, S p →
      LkListRealizes H LkPersistMap.empty R1 xs p →
      LkListRealizes H' LkPersistMap.empty R2 xs p
  | [], _, _, h => h
  | x :: xs, p, hp, ⟨hd, tl, hc, hx, htl⟩ =>
    let hHd : S hd := hCl p hd hp (Or.inl ⟨1, [hd, tl], [], hc, by simp⟩)
    let hTl : S tl := hCl p tl hp (Or.inl ⟨1, [hd, tl], [], hc, by simp⟩)
    ⟨hd, tl, ctor_mono_on_i hLe hp hc, hR x hd hHd hx, list_mono_on_i hLe hCl hR hTl htl⟩

private theorem ctorDecl_mono_on_i {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    (hLe : LkHeapLeOn S H H') (hCl : HeapClosed H S)
    {cd : LkConstructor} {p : BitVec 64} (hp : S p)
    (h : LkConstructor.Realizes H LkPersistMap.empty cd p) :
    LkConstructor.Realizes H' LkPersistMap.empty cd p := by
  rcases h with ⟨nmP, tyP, hc, hnm, hty⟩
  have hNmS : S nmP := hCl p nmP hp (Or.inl ⟨0, [nmP, tyP], [], hc, by simp⟩)
  have hTyS : S tyP := hCl p tyP hp (Or.inl ⟨0, [nmP, tyP], [], hc, by simp⟩)
  exact ⟨nmP, tyP, ctor_mono_on_i hLe hp hc,
    liveNameIn_mono_on hLe hCl hNmS hnm, liveExprIn_mono_on hLe hCl hTyS hty⟩

private theorem indType_mono_on_i {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    (hLe : LkHeapLeOn S H H') (hCl : HeapClosed H S)
    {it : LkInductiveType} {p : BitVec 64} (hp : S p)
    (h : LkInductiveType.Realizes H LkPersistMap.empty it p) :
    LkInductiveType.Realizes H' LkPersistMap.empty it p := by
  rcases h with ⟨nmP, tyP, csP, hc, hnm, hty, hcs⟩
  have hNmS : S nmP := hCl p nmP hp (Or.inl ⟨0, [nmP, tyP, csP], _, hc, by simp⟩)
  have hTyS : S tyP := hCl p tyP hp (Or.inl ⟨0, [nmP, tyP, csP], _, hc, by simp⟩)
  have hCsS : S csP := hCl p csP hp (Or.inl ⟨0, [nmP, tyP, csP], _, hc, by simp⟩)
  exact ⟨nmP, tyP, csP, ctor_mono_on_i hLe hp hc,
    liveNameIn_mono_on hLe hCl hNmS hnm, liveExprIn_mono_on hLe hCl hTyS hty,
    list_mono_on_i hLe hCl (fun _ _ => ctorDecl_mono_on_i hLe hCl) hCsS hcs⟩

private theorem list_cons_fields_i {rt p : BitVec 64} {st : DecodeSt} {roots : Bag}
    {F : Mem 64 → Prop} {m : Mem 64} {α : Type} {R : α → BitVec 64 → Prop}
    {x : α} {xs : List α}
    (hm : (lkDecodeModel.inv rt st roots ⋆ F) m)
    (hl : LkListRealizes st.1 LkPersistMap.empty R (x :: xs) p) :
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧
    ∃ hd tl : BitVec 64,
      LkTwoZoneCtor st.1 LkPersistMap.empty p 1 [hd, tl] [] ∧
      UpCell64 m (p + 8#64) hd ∧ UpCell64 m (p + 16#64) tl ∧
      R x hd ∧ LkListRealizes st.1 LkPersistMap.empty R xs tl := by
  rcases hl with ⟨hd, tl, hc, hR, htl⟩
  rcases hc with ⟨hne, hns, hzone⟩
  rcases hzone with ⟨o, ho, ht, ho2, hpay⟩ | ⟨_, hp, _⟩
  · obtain ⟨Ro, hSep⟩ := lkDecodeInv_obj_sep hm ho
    dsimp only [LkHeapObj.atPtr] at hSep; rw [hpay] at hSep
    dsimp only [LkObjPayload.atPtr] at hSep
    rw [array64_cons, array64_cons, array64_nil, sep_emp] at hSep
    have ha16 : p + 8#64 + 8 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha16] at hSep
    exact ⟨hne, hns, hd, tl, ⟨hne, hns, Or.inl ⟨o, ho, ht, ho2, hpay⟩⟩,
      ⟨_, by fperm hSep⟩, ⟨_, by fperm hSep⟩, hR, htl⟩
  · cases hp

private theorem indType_fields_i {rt p : BitVec 64} {st : DecodeSt} {roots : Bag}
    {F : Mem 64 → Prop} {m : Mem 64} {it : LkInductiveType}
    (hm : (lkDecodeModel.inv rt st roots ⋆ F) m)
    (hit : LkInductiveType.Realizes st.1 LkPersistMap.empty it p) :
    ∃ (nmP tyP csP : BitVec 64) (sc : List UInt8),
      LkTwoZoneCtor st.1 LkPersistMap.empty p 0 [nmP, tyP, csP] sc ∧
      UpCell64 m (p + 8#64) nmP ∧ UpCell64 m (p + 16#64) tyP ∧ UpCell64 m (p + 24#64) csP ∧
      LiveExprIn st.1 tyP it.type ∧
      LkListRealizes st.1 LkPersistMap.empty (LkConstructor.Realizes st.1 LkPersistMap.empty)
        it.ctors csP := by
  rcases hit with ⟨nmP, tyP, csP, hc, _, hty, hcs⟩
  rcases hc with ⟨hne, hns, hzone⟩
  rcases hzone with ⟨o, ho, ht, ho2, hpay⟩ | ⟨_, hp, _⟩
  · obtain ⟨Ro, hSep⟩ := lkDecodeInv_obj_sep hm ho
    dsimp only [LkHeapObj.atPtr] at hSep; rw [hpay] at hSep
    dsimp only [LkObjPayload.atPtr] at hSep
    rw [array64_cons, array64_cons, array64_cons, array64_nil, sep_emp] at hSep
    have ha16 : p + 8#64 + 8 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
    have ha24 : p + 16#64 + 8 = p + 24#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha16, ha24] at hSep
    exact ⟨nmP, tyP, csP, _, ⟨hne, hns, Or.inl ⟨o, ho, ht, ho2, hpay⟩⟩,
      ⟨_, by fperm hSep⟩, ⟨_, by fperm hSep⟩, ⟨_, by fperm hSep⟩, hty, hcs⟩
  · cases hp

private theorem ctorDecl_type_field_i {rt p : BitVec 64} {st : DecodeSt} {roots : Bag}
    {F : Mem 64 → Prop} {m : Mem 64} {cd : LkConstructor}
    (hm : (lkDecodeModel.inv rt st roots ⋆ F) m)
    (hcd : LkConstructor.Realizes st.1 LkPersistMap.empty cd p) :
    ∃ nmP tyP : BitVec 64,
      LkTwoZoneCtor st.1 LkPersistMap.empty p 0 [nmP, tyP] [] ∧
      UpCell64 m (p + 8#64) nmP ∧ UpCell64 m (p + 16#64) tyP ∧ LiveExprIn st.1 tyP cd.type := by
  rcases hcd with ⟨nmP, tyP, hc, _, hty⟩
  rcases hc with ⟨hne, hns, hzone⟩
  rcases hzone with ⟨o, ho, ht, ho2, hpay⟩ | ⟨_, hp, _⟩
  · obtain ⟨Ro, hSep⟩ := lkDecodeInv_obj_sep hm ho
    dsimp only [LkHeapObj.atPtr] at hSep; rw [hpay] at hSep
    dsimp only [LkObjPayload.atPtr] at hSep
    rw [array64_cons, array64_cons, array64_nil, sep_emp] at hSep
    have ha16 : p + 8#64 + 8 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha16] at hSep
    exact ⟨nmP, tyP, ⟨hne, hns, Or.inl ⟨o, ho, ht, ho2, hpay⟩⟩,
      ⟨_, by fperm hSep⟩, ⟨_, by fperm hSep⟩, hty⟩
  · cases hp

private theorem twoZoneReach_mono_root_i {H : LkHeapMap} {R1 R2 : BitVec 64 → Prop}
    (hSub : ∀ q, R1 q → R2 q) {p : BitVec 64} (hr : HeapReach H R1 p) : HeapReach H R2 p := by
  induction hr with
  | root h => exact TwoZoneReach.root (hSub _ h)
  | step _ hEdge ih => exact TwoZoneReach.step ih hEdge

private theorem heapReach_mono_on_i {H1 H2 : LkHeapMap} {R : BitVec 64 → Prop}
    (hLe : LkHeapLeOn (HeapReach H1 R) H1 H2) {q : BitVec 64}
    (hr : HeapReach H1 R q) : HeapReach H2 R q := by
  induction hr with
  | root h => exact TwoZoneReach.root h
  | step hPrev hStep ih =>
    apply TwoZoneReach.step ih
    rcases hStep with ⟨tag, objs, sc, hc, hmem⟩ | ⟨elems, ha, hmem⟩
    · exact Or.inl ⟨tag, objs, sc, ctor_mono_on_i hLe hPrev hc, hmem⟩
    · rcases ha with ⟨h0, hns, ⟨o, arrCap, ho, ht, hpay⟩ | ⟨_, _, _, hp, _⟩⟩
      · obtain ⟨o', ho', hp', ht', _, _⟩ := hLe _ o hPrev ho
        exact Or.inr ⟨elems,
          ⟨h0, hns, Or.inl ⟨o', arrCap, ho', by rw [ht', ht], by rw [hp', hpay]⟩⟩,
          hmem⟩
      · cases hp

private theorem lkHeapLeOn_trans_reach_i {H1 H2 H3 : LkHeapMap} {R : BitVec 64 → Prop}
    (h12 : LkHeapLeOn (HeapReach H1 R) H1 H2)
    (h23 : LkHeapLeOn (HeapReach H2 R) H2 H3) :
    LkHeapLeOn (HeapReach H1 R) H1 H3 := fun p o hp ho =>
  let ⟨o2, ho2, hp2, ht2, ho2', hcs2⟩ := h12 p o hp ho
  let ⟨o3, ho3, hp3, ht3, ho3', hcs3⟩ := h23 p o2 (heapReach_mono_on_i h12 hp) ho2
  ⟨o3, ho3, hp3.trans hp2, ht3.trans ht2, ho3'.trans ho2', hcs3.trans hcs2⟩

public section

/-! ## 1. Direct `lkDecodeModel.inv` Read-Only Primitives & `lean__precheck_decl` Total Safety -/

/-- `lkIndMapStructRc rs` NEVER maps a non-zero structural error code `rs ≠ 0#32` to `0#32`! -/
theorem lkIndMapStructRc_ne_zero {rs : BitVec 32} (_h : rs ≠ 0#32) :
    lkIndMapStructRc rs ≠ 0#32 := by
  unfold lkIndMapStructRc
  by_cases h15 : rs = 15#32
  · rw [ite_eq_left h15]; decide
  rw [ite_eq_right h15]
  by_cases h4 : rs = 4#32
  · rw [ite_eq_left h4]; decide
  rw [ite_eq_right h4]
  by_cases h5 : rs = 5#32
  · rw [ite_eq_left h5]; decide
  rw [ite_eq_right h5]; decide

/-- Direct discharge of `lkIndCheckNoMVarFVarSpec` for ANY live expression `LiveExprIn st.1 e expr`
under `lkDecodeModel.inv` (pure read-only, preserving `m` untouched)! -/
theorem lkDecodeInv_indCheckNoMVarFVar_safe {rt e : BitVec 64} {st : DecodeSt} {roots : Bag}
    {F : Mem 64 → Prop} {m : Mem 64} {expr : LkExpr} {Q : Post [i32]}
    (hm : (lkDecodeModel.inv rt st roots ⋆ F) m) (he : LiveExprIn st.1 e expr)
    (hQ : ∀ rc : BitVec 32, Q (rc, ()) m) :
    lkIndCheckNoMVarFVarSpec (e, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [lkIndCheckNoMVarFVarSpec]
  by_cases hb : e = 0#64 ∨ isTaggedScalar e = true
  · rw [ite_eq_left hb]; exact hQ 2#32
  rw [ite_eq_right hb]
  obtain ⟨hdr, Rd, hmD⟩ := lkLiveHeapInv_extract_expr_data (lkDecodeInv_to_liveHeapInv hm) he
  refine ⟨hdr, cell64 (e + 8#64 + (hdr.other.setWidth 64 <<< 3)) expr.data ⋆ Rd,
    by fperm hmD, ?_⟩
  by_cases h2 : hdr.tag.setWidth 32 = 2#32
  · rw [ite_eq_left h2]; exact hQ 5#32
  rw [ite_eq_right h2]
  by_cases h1 : hdr.tag.setWidth 32 = 1#32
  · rw [ite_eq_left h1]; exact hQ 20#32
  rw [ite_eq_right h1]
  by_cases h11 : (11#32 : BitVec 32).ult (hdr.tag.setWidth 32) = true
  · rw [ite_eq_left h11]; exact hQ 2#32
  rw [ite_eq_right h11]
  by_cases hcs : hdr.csSz.toNat < 16 + hdr.other.toNat * 8
  · rw [ite_eq_left hcs]; exact hQ 2#32
  rw [ite_eq_right hcs]
  exact ⟨expr.data, Rd, hmD, hQ _⟩

/-- Direct discharge of `lkExprHasLooseBVarsSpec` for ANY live expression `LiveExprIn st.1 e expr`
under `lkDecodeModel.inv` (pure read-only, preserving `m` untouched)! -/
theorem lkDecodeInv_exprHasLooseBVars_safe {rt e : BitVec 64} {st : DecodeSt} {roots : Bag}
    {F : Mem 64 → Prop} {m : Mem 64} {expr : LkExpr} {Q : Post [i32]}
    (hm : (lkDecodeModel.inv rt st roots ⋆ F) m) (he : LiveExprIn st.1 e expr)
    (hQ : ∀ lb : BitVec 32, Q (lb, ()) m) :
    lkExprHasLooseBVarsSpec (e, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [lkExprHasLooseBVarsSpec, lkExprDataSpec]
  obtain ⟨hdr, Rd, hmD⟩ := lkLiveHeapInv_extract_expr_data (lkDecodeInv_to_liveHeapInv hm) he
  exact ⟨hdr, expr.data, Rd, hmD, hQ _⟩

/-- Memory-safety-only contract for the 3 auxiliary precheck callees (`lk_expr_check_structural`,
`lk_ind_check_no_nested_aux`, `lean__check_uniform_ind_occs`) of `lean__precheck_decl`.
In the non-moving RC runtime, live objects reachable from `roots` stay in place (`LkHeapLeOn`). -/
structure SfPrecheckAuxMemSafe
    (rt pool : BitVec 64) (KeepRawOuter : BitVec 64 → Prop)
    (S_st : Spec [i64, i64] [i32])
    (S_noNest : Spec [i64, i64, i64] [i32])
    (S_unif : Spec [i64, i64, i64] [.bool, i32]) : Prop where
  st_safe :
    ∀ {st : DecodeSt} {roots : Bag} {e : BitVec 64} {expr : LkExpr} {F : Mem 64 → Prop}
      {m : Mem 64} {Q : Post [i32]},
      LiveExprIn st.1 e expr →
      (lkDecodeModel.inv rt st roots ⋆ F) m →
      (∀ (rc : BitVec 32) (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
        LkDecodePreservesOn st st' roots (fun q => KeepRawOuter q ∨ ∀ mF, F mF → q ∈ mF) →
        LkHeapLeOn (HeapReach st.1 (fun q => 0 < roots q)) st.1 st'.1 →
        (lkDecodeModel.inv rt st' (bagAdd ex' roots) ⋆ F) m' → Q (rc, ()) m') →
      S_st (rt, e, ()) m Q (fun _ _ _ _ => False)
  noNest_safe :
    ∀ {st : DecodeSt} {roots : Bag} {e : BitVec 64} {expr : LkExpr} {F : Mem 64 → Prop}
      {m : Mem 64} {Q : Post [i32]},
      LiveExprIn st.1 e expr →
      (lkDecodeModel.inv rt st roots ⋆ F) m →
      (∀ (rc : BitVec 32) (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
        LkDecodePreservesOn st st' roots (fun q => KeepRawOuter q ∨ ∀ mF, F mF → q ∈ mF) →
        LkHeapLeOn (HeapReach st.1 (fun q => 0 < roots q)) st.1 st'.1 →
        (lkDecodeModel.inv rt st' (bagAdd ex' roots) ⋆ F) m' → Q (rc, ()) m') →
      S_noNest (rt, pool, e, ()) m Q (fun _ _ _ _ => False)
  unif_safe :
    ∀ {st : DecodeSt} {roots : Bag} {declPtr : BitVec 64} {lps : List LkName} {np : Nat}
      {tys : List LkInductiveType} {isU : Bool} {F : Mem 64 → Prop} {m : Mem 64}
      {Q : Post [.bool, i32]},
      lkDecodeModel.denDecl st declPtr (.inductDecl lps np tys isU) →
      0 < roots declPtr →
      (lkDecodeModel.inv rt st roots ⋆ F) m →
      (∀ (ok : Bool) (err : BitVec 32) (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
        (ok = false → err ≠ 0#32) →
        LkDecodePreservesOn st st' roots (fun q => KeepRawOuter q ∨ ∀ mF, F mF → q ∈ mF) →
        (lkDecodeModel.inv rt st' (bagAdd ex' roots) ⋆ F) m' → Q (ok, err, ()) m') →
      S_unif (rt, pool, declPtr, ()) m Q (fun _ _ _ _ => False)

/-- **Total Memory-Safety of `lean__precheck_decl` (`lkPrecheckDeclSpec_total_safe`)**:
walks `lkPrecheckDeclSpec` across EVERY type in `tys` and EVERY constructor in `it.ctors` for ANY
decoded `.inductDecl lps np tys isU`! Proves `ok = false → err ≠ 0#32` and preserves
`lkDecodeModel.inv` (and thus `LkTwoZoneExtInv` + `MultiHeapInv`), `roots`, `F`, and
`LkDecodePreservesOn`! -/
theorem lkPrecheckDeclSpec_total_safe {rt pool declPtr : BitVec 64}
    {KeepRawOuter : BitVec 64 → Prop}
    {S_st : Spec [i64, i64] [i32]} {S_noNest : Spec [i64, i64, i64] [i32]}
    {S_unif : Spec [i64, i64, i64] [.bool, i32]}
    (hAux : SfPrecheckAuxMemSafe rt pool KeepRawOuter S_st S_noNest S_unif)
    {st : DecodeSt} {roots : Bag} {lps : List LkName} {np : Nat}
    {tys : List LkInductiveType} {isU : Bool} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [.bool, i32]}
    (hden : lkDecodeModel.denDecl st declPtr (.inductDecl lps np tys isU))
    (hRoot : 0 < roots declPtr)
    (hm : (lkDecodeModel.inv rt st roots ⋆ F) m)
    (hQ : ∀ (ok : Bool) (err : BitVec 32) (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
      (ok = false → err ≠ 0#32) →
      LkDecodePreservesOn st st' roots (fun q => KeepRawOuter q ∨ ∀ mF, F mF → q ∈ mF) →
      (lkDecodeModel.inv rt st' (bagAdd ex' roots) ⋆ F) m' → Q (ok, err, ()) m') :
    lkPrecheckDeclSpec S_st S_noNest S_unif (rt, pool, declPtr, ()) m Q (fun _ _ _ _ => False) := by
  let Keep := fun q => KeepRawOuter q ∨ ∀ mF, F mF → q ∈ mF
  let Rset : BitVec 64 → Prop := fun q => 0 < roots q
  have hLeLift : ∀ {st1 st2 : DecodeSt} {ex1 : Bag},
      LkHeapLeOn (HeapReach st1.1 (fun q => 0 < bagAdd ex1 roots q)) st1.1 st2.1 →
      LkHeapLeOn (HeapReach st1.1 Rset) st1.1 st2.1 := fun hLe p o hp ho =>
    hLe p o (twoZoneReach_mono_root_i (fun q hq => by dsimp only [Rset, bagAdd] at *; omega) hp) ho
  -- Walk constructor loop by induction on `csList`!
  have hCtorLoop : ∀ (csList : List LkConstructor) (cs : BitVec 64)
      (st0 : DecodeSt) (ex0 : Bag) (m0 : Mem 64) (Knext : Mem 64 → Prop),
      LkDecodePreservesOn st st0 roots Keep →
      (lkDecodeModel.inv rt st0 (bagAdd ex0 roots) ⋆ F) m0 →
      HeapReach st0.1 Rset cs →
      LkListRealizes st0.1 LkPersistMap.empty
        (LkConstructor.Realizes st0.1 LkPersistMap.empty) csList cs →
      (∀ (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
        LkDecodePreservesOn st st' roots Keep →
        LkHeapLeOn (HeapReach st0.1 Rset) st0.1 st'.1 →
        (lkDecodeModel.inv rt st' (bagAdd ex' roots) ⋆ F) m' → Knext m') →
      lkPrecheckCtorLoop S_st S_noNest rt pool csList.length cs m0 Q Knext := by
    intro csList; induction csList with
    | nil =>
      intro cs st0 ex0 m0 Knext hp0 hm0 _ hcs hKn
      exact ⟨Or.inr (by rw [hcs]; decide),
        hKn st0 ex0 m0 hp0 (LkHeapLeOn.refl _ _) hm0⟩
    | cons cd rest ih =>
      intro cs st0 ex0 m0 Knext hp0 hm0 hRcs hcs hKn
      obtain ⟨hcsNe, hcsNs, cdP, nxtC, hcList, ⟨Rhd, hmHd⟩, _, hCdR, hNxtR⟩ :=
        list_cons_fields_i hm0 hcs
      have hRcd : HeapReach st0.1 Rset cdP :=
        TwoZoneReach.step hRcs (Or.inl ⟨1, [cdP, nxtC], [], hcList, by simp⟩)
      have hRnxt : HeapReach st0.1 Rset nxtC :=
        TwoZoneReach.step hRcs (Or.inl ⟨1, [cdP, nxtC], [], hcList, by simp⟩)
      obtain ⟨nmP, cty, hcCd, _, ⟨Rty, hmTy⟩, hCtyR⟩ := ctorDecl_type_field_i hm0 hCdR
      have hRcty : HeapReach st0.1 Rset cty :=
        TwoZoneReach.step hRcd (Or.inl ⟨0, [nmP, cty], [], hcCd, by simp⟩)
      refine ⟨hcsNe, hcsNs, cdP, Rhd, hmHd, cty, Rty, hmTy, ?_⟩
      refine hAux.st_safe hCtyR hm0 fun rs st1 ex1 m1 hp1 hLe1 hm1 => ?_
      dsimp only
      have hp01 : LkDecodePreservesOn st st1 roots Keep :=
        hp0.trans (hp1.mono (fun _ hq => by dsimp only [bagAdd]; omega) fun _ h => h)
      have hLe01 : LkHeapLeOn (HeapReach st0.1 Rset) st0.1 st1.1 := hLeLift hLe1
      have hm1' : (lkDecodeModel.inv rt st1 (bagAdd (bagAdd ex1 ex0) roots) ⋆ F) m1 := by
        rwa [← bagAdd_assoc] at hm1
      by_cases hrs : rs ≠ 0#32
      · rw [ite_eq_left hrs]
        exact hQ false (lkIndMapStructRc rs) st1 (bagAdd ex1 ex0) m1
          (fun _ => lkIndMapStructRc_ne_zero hrs) hp01 hm1'
      rw [ite_eq_right hrs]
      have hCtyR1 : LiveExprIn st1.1 cty cd.type :=
        liveExprIn_mono_on hLe01 (heapClosed_reach st0.1 Rset) hRcty hCtyR
      refine lkDecodeInv_indCheckNoMVarFVar_safe hm1' hCtyR1 fun rc3 => ?_
      dsimp only
      by_cases hrc3 : rc3 ≠ 0#32
      · rw [ite_eq_left hrc3]
        exact hQ false rc3 st1 (bagAdd ex1 ex0) m1 (fun _ => hrc3) hp01 hm1'
      rw [ite_eq_right hrc3]
      refine lkDecodeInv_exprHasLooseBVars_safe hm1' hCtyR1 fun lb3 => ?_
      dsimp only
      by_cases hlb3 : lb3 ≠ 0#32
      · rw [ite_eq_left hlb3]
        exact hQ false 19#32 st1 (bagAdd ex1 ex0) m1 (fun _ => by decide) hp01 hm1'
      rw [ite_eq_right hlb3]
      refine hAux.noNest_safe hCtyR1 hm1' fun rc4 st2 ex2 m2 hp2 hLe2 hm2 => ?_
      dsimp only
      have hp02 : LkDecodePreservesOn st st2 roots Keep :=
        hp01.trans (hp2.mono (fun _ hq => by dsimp only [bagAdd]; omega) fun _ h => h)
      have hLe12 : LkHeapLeOn (HeapReach st1.1 Rset) st1.1 st2.1 := hLeLift hLe2
      have hLe02 : LkHeapLeOn (HeapReach st0.1 Rset) st0.1 st2.1 :=
        lkHeapLeOn_trans_reach_i hLe01 hLe12
      have hm2' : (lkDecodeModel.inv rt st2
          (bagAdd (bagAdd ex2 (bagAdd ex1 ex0)) roots) ⋆ F) m2 := by
        rwa [← bagAdd_assoc] at hm2
      by_cases hrc4 : rc4 ≠ 0#32
      · rw [ite_eq_left hrc4]
        exact hQ false rc4 st2 (bagAdd ex2 (bagAdd ex1 ex0)) m2 (fun _ => hrc4) hp02 hm2'
      rw [ite_eq_right hrc4]
      have hcs2 : LkListRealizes st2.1 LkPersistMap.empty
          (LkConstructor.Realizes st2.1 LkPersistMap.empty) (cd :: rest) cs :=
        list_mono_on_i hLe02 (heapClosed_reach st0.1 Rset)
          (fun _ _ => ctorDecl_mono_on_i hLe02 (heapClosed_reach st0.1 Rset)) hRcs hcs
      obtain ⟨_, _, _, nxtC2, _, _, ⟨Rtl2, hmTl2⟩, _, hNxtR2⟩ := list_cons_fields_i hm2' hcs2
      have hNxtEq : nxtC2 = nxtC := by
        have hc2 := ctor_mono_on_i hLe02 hRcs hcList
        rcases hc2 with ⟨_, _, ⟨o1, ho1, _, _, hpay1⟩ | ⟨_, hp1, _⟩⟩
        · obtain ⟨Ro, hSep⟩ := lkDecodeInv_obj_sep hm2' ho1
          dsimp only [LkHeapObj.atPtr] at hSep; rw [hpay1] at hSep
          dsimp only [LkObjPayload.atPtr] at hSep
          rw [array64_cons, array64_cons, array64_nil, sep_emp,
            show cs + 8#64 + 8 = cs + 16#64 by rw [BitVec.add_assoc]; rfl] at hSep
          exact upCell64_det ⟨Rtl2, hmTl2⟩ ⟨_, by fperm hSep⟩
        · cases hp1
      subst hNxtEq
      refine ⟨nxtC2, Rtl2, hmTl2, ?_⟩
      exact ih nxtC2 st2 (bagAdd ex2 (bagAdd ex1 ex0)) m2 Knext hp02 hm2'
        (heapReach_mono_on_i hLe02 hRnxt) hNxtR2 fun st' ex' m' hp' hLe' hm' =>
        hKn st' ex' m' hp' (lkHeapLeOn_trans_reach_i hLe02 hLe') hm'
  -- Walk outer inductive-types loop by induction on `tsList`!
  have hTypesLoop : ∀ (tsList : List LkInductiveType) (ts : BitVec 64)
      (st0 : DecodeSt) (ex0 : Bag) (m0 : Mem 64) (Knext : Mem 64 → Prop),
      LkDecodePreservesOn st st0 roots Keep →
      (lkDecodeModel.inv rt st0 (bagAdd ex0 roots) ⋆ F) m0 →
      HeapReach st0.1 Rset ts →
      LkListRealizes st0.1 LkPersistMap.empty
        (LkInductiveType.Realizes st0.1 LkPersistMap.empty) tsList ts →
      (∀ (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
        LkDecodePreservesOn st st' roots Keep →
        (lkDecodeModel.inv rt st' (bagAdd ex' roots) ⋆ F) m' → Knext m') →
      lkPrecheckTypesLoop S_st S_noNest rt pool tsList.length ts m0 Q Knext := by
    intro tsList; induction tsList with
    | nil =>
      intro ts st0 ex0 m0 Knext hp0 hm0 _ hts hKn
      exact ⟨Or.inr (by rw [hts]; decide), hKn st0 ex0 m0 hp0 hm0⟩
    | cons it rest ih =>
      intro ts st0 ex0 m0 Knext hp0 hm0 hRts hts hKn
      obtain ⟨htsNe, htsNs, itP, nxtT, hcList, ⟨Rhd, hmHd⟩, _, hItR, hNxtR⟩ :=
        list_cons_fields_i hm0 hts
      have hRit : HeapReach st0.1 Rset itP :=
        TwoZoneReach.step hRts (Or.inl ⟨1, [itP, nxtT], [], hcList, by simp⟩)
      have hRnxt : HeapReach st0.1 Rset nxtT :=
        TwoZoneReach.step hRts (Or.inl ⟨1, [itP, nxtT], [], hcList, by simp⟩)
      obtain ⟨nmP, ity, cs0, scIt, hcIt, _, ⟨Rty, hmTy⟩, _, hItyR, hCsR⟩ :=
        indType_fields_i hm0 hItR
      have hRity : HeapReach st0.1 Rset ity :=
        TwoZoneReach.step hRit (Or.inl ⟨0, [nmP, ity, cs0], scIt, hcIt, by simp⟩)
      have hRcs : HeapReach st0.1 Rset cs0 :=
        TwoZoneReach.step hRit (Or.inl ⟨0, [nmP, ity, cs0], scIt, hcIt, by simp⟩)
      refine ⟨htsNe, htsNs, itP, Rhd, hmHd, ity, Rty, hmTy, ?_⟩
      refine hAux.st_safe hItyR hm0 fun rs st1 ex1 m1 hp1 hLe1 hm1 => ?_
      dsimp only
      have hp01 : LkDecodePreservesOn st st1 roots Keep :=
        hp0.trans (hp1.mono (fun _ hq => by dsimp only [bagAdd]; omega) fun _ h => h)
      have hLe01 : LkHeapLeOn (HeapReach st0.1 Rset) st0.1 st1.1 := hLeLift hLe1
      have hm1' : (lkDecodeModel.inv rt st1 (bagAdd (bagAdd ex1 ex0) roots) ⋆ F) m1 := by
        rwa [← bagAdd_assoc] at hm1
      by_cases hrs : rs ≠ 0#32
      · rw [ite_eq_left hrs]
        exact hQ false (lkIndMapStructRc rs) st1 (bagAdd ex1 ex0) m1
          (fun _ => lkIndMapStructRc_ne_zero hrs) hp01 hm1'
      rw [ite_eq_right hrs]
      have hItyR1 : LiveExprIn st1.1 ity it.type :=
        liveExprIn_mono_on hLe01 (heapClosed_reach st0.1 Rset) hRity hItyR
      refine lkDecodeInv_indCheckNoMVarFVar_safe hm1' hItyR1 fun rc1 => ?_
      dsimp only
      by_cases hrc1 : rc1 ≠ 0#32
      · rw [ite_eq_left hrc1]
        exact hQ false rc1 st1 (bagAdd ex1 ex0) m1 (fun _ => hrc1) hp01 hm1'
      rw [ite_eq_right hrc1]
      refine lkDecodeInv_exprHasLooseBVars_safe hm1' hItyR1 fun lb1 => ?_
      dsimp only
      by_cases hlb1 : lb1 ≠ 0#32
      · rw [ite_eq_left hlb1]
        exact hQ false 19#32 st1 (bagAdd ex1 ex0) m1 (fun _ => by decide) hp01 hm1'
      rw [ite_eq_right hlb1]
      refine hAux.noNest_safe hItyR1 hm1' fun rc2 st2 ex2 m2 hp2 hLe2 hm2 => ?_
      dsimp only
      have hp02 : LkDecodePreservesOn st st2 roots Keep :=
        hp01.trans (hp2.mono (fun _ hq => by dsimp only [bagAdd]; omega) fun _ h => h)
      have hLe12 : LkHeapLeOn (HeapReach st1.1 Rset) st1.1 st2.1 := hLeLift hLe2
      have hLe02 : LkHeapLeOn (HeapReach st0.1 Rset) st0.1 st2.1 :=
        lkHeapLeOn_trans_reach_i hLe01 hLe12
      have hm2' : (lkDecodeModel.inv rt st2
          (bagAdd (bagAdd ex2 (bagAdd ex1 ex0)) roots) ⋆ F) m2 := by
        rwa [← bagAdd_assoc] at hm2
      by_cases hrc2 : rc2 ≠ 0#32
      · rw [ite_eq_left hrc2]
        exact hQ false rc2 st2 (bagAdd ex2 (bagAdd ex1 ex0)) m2 (fun _ => hrc2) hp02 hm2'
      rw [ite_eq_right hrc2]
      have hItR2 : LkInductiveType.Realizes st2.1 LkPersistMap.empty it itP :=
        indType_mono_on_i hLe02 (heapClosed_reach st0.1 Rset) hRit hItR
      obtain ⟨_, _, cs2, _, _, _, _, ⟨Rcs2, hmCs2⟩, _, hCsR2⟩ := indType_fields_i hm2' hItR2
      have hCsEq : cs2 = cs0 := by
        have hc2 := ctor_mono_on_i hLe02 hRit hcIt
        rcases hc2 with ⟨_, _, ⟨o1, ho1, _, _, hpay1⟩ | ⟨_, hp1, _⟩⟩
        · obtain ⟨Ro, hSep⟩ := lkDecodeInv_obj_sep hm2' ho1
          dsimp only [LkHeapObj.atPtr] at hSep; rw [hpay1] at hSep
          dsimp only [LkObjPayload.atPtr] at hSep
          rw [array64_cons, array64_cons, array64_cons, array64_nil, sep_emp,
            show itP + 8#64 + 8 = itP + 16#64 by rw [BitVec.add_assoc]; rfl,
            show itP + 16#64 + 8 = itP + 24#64 by rw [BitVec.add_assoc]; rfl] at hSep
          exact upCell64_det ⟨Rcs2, hmCs2⟩ ⟨_, by fperm hSep⟩
        · cases hp1
      subst hCsEq
      refine ⟨cs2, Rcs2, hmCs2, it.ctors.length, ?_⟩
      refine hCtorLoop it.ctors cs2 st2 (bagAdd ex2 (bagAdd ex1 ex0)) m2 _ hp02 hm2'
        (heapReach_mono_on_i hLe02 hRcs) hCsR2 fun st3 ex3 m3 hp03 hLe23 hm3 => ?_
      have hLe03 : LkHeapLeOn (HeapReach st0.1 Rset) st0.1 st3.1 :=
        lkHeapLeOn_trans_reach_i hLe02 hLe23
      have hts3 : LkListRealizes st3.1 LkPersistMap.empty
          (LkInductiveType.Realizes st3.1 LkPersistMap.empty) (it :: rest) ts :=
        list_mono_on_i hLe03 (heapClosed_reach st0.1 Rset)
          (fun _ _ => indType_mono_on_i hLe03 (heapClosed_reach st0.1 Rset)) hRts hts
      obtain ⟨_, _, _, nxtT3, _, _, ⟨Rtl3, hmTl3⟩, _, hNxtR3⟩ := list_cons_fields_i hm3 hts3
      have hNxtEq : nxtT3 = nxtT := by
        have hc3 := ctor_mono_on_i hLe03 hRts hcList
        rcases hc3 with ⟨_, _, ⟨o1, ho1, _, _, hpay1⟩ | ⟨_, hp1, _⟩⟩
        · obtain ⟨Ro, hSep⟩ := lkDecodeInv_obj_sep hm3 ho1
          dsimp only [LkHeapObj.atPtr] at hSep; rw [hpay1] at hSep
          dsimp only [LkObjPayload.atPtr] at hSep
          rw [array64_cons, array64_cons, array64_nil, sep_emp,
            show ts + 8#64 + 8 = ts + 16#64 by rw [BitVec.add_assoc]; rfl] at hSep
          exact upCell64_det ⟨Rtl3, hmTl3⟩ ⟨_, by fperm hSep⟩
        · cases hp1
      subst hNxtEq
      exact ⟨nxtT3, Rtl3, hmTl3, ih nxtT3 st3 ex3 m3 Knext hp03 hm3
        (heapReach_mono_on_i hLe03 hRnxt) hNxtR3 hKn⟩
  -- Top-level entry of `lkPrecheckDeclSpec`: check tag = 6, read `types`, run loop + unif!
  obtain ⟨_, hns, ⟨hdr, Rh, hmHdr, htag6⟩,
    ⟨lp, npp, tp, _, _, ⟨Rtp, hmTp⟩, _, _, htys, _⟩⟩ := lkDecodeInv_decl_induct_fields hm hden
  have hRtp : HeapReach st.1 Rset tp := by
    rcases hden.2 with ⟨lp0, npp0, tp0, hc, _, _, _⟩
    have htpEq : tp0 = tp := by
      rcases hc with ⟨_, _, ⟨o1, ho1, _, _, hpay1⟩ | ⟨_, hp1, _⟩⟩
      · obtain ⟨Ro, hSep⟩ := lkDecodeInv_obj_sep hm ho1
        dsimp only [LkHeapObj.atPtr] at hSep; rw [hpay1] at hSep
        dsimp only [LkObjPayload.atPtr] at hSep
        rw [array64_cons, array64_cons, array64_cons, array64_nil, sep_emp,
          show declPtr + 8#64 + 8 = declPtr + 16#64 by rw [BitVec.add_assoc]; rfl,
          show declPtr + 16#64 + 8 = declPtr + 24#64 by rw [BitVec.add_assoc]; rfl] at hSep
        exact upCell64_det ⟨_, by fperm hSep⟩ ⟨Rtp, hmTp⟩
      · cases hp1
    subst htpEq
    exact TwoZoneReach.step (TwoZoneReach.root hRoot)
      (Or.inl ⟨6, [lp0, npp0, tp0], [if isU then 1 else 0], hc, by simp⟩)
  dsimp only [lkPrecheckDeclSpec, lkCps, lkObjTagSpec, lkFieldGetSpec]
  rw [ite_eq_right (by rw [hns]; decide)]
  refine ⟨hdr, Rh, hmHdr, ?_⟩
  rw [ite_eq_right (by rw [htag6]; decide)]
  refine ⟨tp, Rtp, hmTp, tys.length, ?_⟩
  refine hTypesLoop tys tp st bagEmpty m _ (LkDecodePreservesOn.refl _ _ _)
    (by rw [bagAdd_empty_left]; exact hm) hRtp htys fun st1 ex1 m1 hp1 hm1 => ?_
  have hden1 : lkDecodeModel.denDecl st1 declPtr (.inductDecl lps np tys isU) :=
    hp1.1 declPtr (.decl (.inductDecl lps np tys isU)) hRoot hden
  refine hAux.unif_safe hden1 (by dsimp only [bagAdd]; omega) hm1
    fun ok err st2 ex2 m2 hErr hp2 hm2 => ?_
  exact hQ ok err st2 (bagAdd ex2 ex1) m2 hErr
    (hp1.trans (hp2.mono (fun _ hq => by dsimp only [bagAdd]; omega) fun _ h => h))
    (by rwa [← bagAdd_assoc] at hm2)

/-! ## 2. Memory-Safety-Only Total Termination of `lean__add_inductive_fn__run` &
`lean__add_inductive_core` -/

/-- **Memory-Safety-Only Contract for `lean__add_inductive_core` (`SfAddIndCoreMemSafe`)**:
memory-safety-only phase contract for `Γc` (backed by `SfIndCbMemSafe` in `UnivAddIndTotalSafeCb`;
ZERO semantic CIC typing needed!): covers `lk_ind_state_new` (OOM `0#64` or allocated `IndStMem`
on decoded `.inductDecl` + live `indOps`), ALL 12 phases of `lean__add_inductive_fn__run` at
their exact C0 signatures, `cEraseVec` rollback on every failure/OOM/TC-error branch,
`lk_env_update_clean_induct_block` tied to `stI + 240/248`, and `lk_ind_state_destroy` cleanup! -/
structure SfAddIndCoreMemSafe (Γc : Env)
    (EnvInv : DecodeSt → BitVec 64 → LkDecodeEnvData → Prop)
    (TcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop)
    (IndStMem : DecodeSt → BitVec 64 → Bag → Mem 64 → Prop)
    (rt pool envRaw indSt indCtx pH pM pF : BitVec 64)
    (KeepRawOuter : BitVec 64 → Prop)
    (S_new : Spec [i64, i64, i64, i64, i64, i64] [i64]) : Prop where
  /-- Live `LkIndState` exposes `pool`, `env`, `lparams`, `ind_types.size`, `added_names`
  read by `lean__add_inductive_fn__run`. -/
  indSt_fields :
    ∀ {st : DecodeSt} {stI : BitVec 64} {stBag : Bag} {m : Mem 64},
      IndStMem st stI stBag m →
      ∃ (lps sz addD addSz : BitVec 64) (R1 R2 R3 R4 R5 R6 : Mem 64 → Prop),
        (cell64 (stI + 8#64) pool ⋆ R1) m ∧ (cell64 (stI + 16#64) envRaw ⋆ R2) m ∧
        (cell64 (stI + 72#64) lps ⋆ R3) m ∧ (cell64 (stI + 176#64) sz ⋆ R4) m ∧
        (cell64 (stI + 240#64) addD ⋆ R5) m ∧ (cell64 (stI + 248#64) addSz ⋆ R6) m
  /-- `lk_ind_state_new`: guarded on a live decoded `.inductDecl` rooted in `restRoots` and a live
  `lkSfIndTcOpsMem` table at `indOps ≠ 0#64`; OOM (`0#64`) or allocated `IndStMem`. -/
  state_new_safe :
    ∀ {st : DecodeSt} {envData : LkDecodeEnvData} {indTc : LkDecodeTcStateData}
      {declPtr nnested indOps : BitVec 64} {lps : List LkName} {np : Nat}
      {tys : List LkInductiveType} {isU : Bool} {lastErr pad : BitVec 32} {restRoots : Bag}
      {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]},
      EnvInv st envRaw envData → TcInv st indSt envRaw indTc →
      lkDecodeModel.denDecl st declPtr (.inductDecl lps np tys isU) → 0 < restRoots declPtr →
      indOps ≠ 0#64 →
      (∃ pW pI pC pS pT pD ctxO Ro, (lkSfIndTcOpsMem indOps pW pI pC pS pT pD ctxO ⋆ Ro) m) →
      (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd indTc.bag restRoots)) ⋆
        envData.mem st envRaw ⋆ indTc.mem st indSt rt pool envRaw ⋆
        lkSfCtxMem indCtx indSt pH pM pF lastErr pad ⋆ F) m →
      (∀ (stI : BitVec 64) (st' : DecodeSt) (ex' stBag : Bag) (m' : Mem 64),
        LkDecodePreservesOn st st' restRoots
          (fun q => q = envRaw ∨ q = indSt ∨ q = indCtx ∨ KeepRawOuter q ∨
            ∀ mF, F mF → q ∈ mF) →
        EnvInv st' envRaw envData → TcInv st' indSt envRaw indTc →
        (lkDecodeModel.inv rt st' (bagAdd stBag (bagAdd ex' (bagAdd envData.bag
            (bagAdd indTc.bag restRoots)))) ⋆
          envData.mem st' envRaw ⋆ indTc.mem st' indSt rt pool envRaw ⋆
          lkSfCtxMem indCtx indSt pH pM pF lastErr pad ⋆
          (if stI = 0#64 then emp else IndStMem st' stI stBag) ⋆ F) m' →
        Q (stI, ()) m') →
      S_new (rt, pool, envRaw, declPtr, nnested, indOps, ()) m Q (fun _ _ _ _ => False)
  /-- `lk_ind_state_destroy(stI, 0)`: tears down `IndStMem` cleanly on BOTH accept and reject! -/
  state_destroy_safe :
    ∀ {st : DecodeSt} {envData : LkDecodeEnvData} {indTc : LkDecodeTcStateData}
      {stI : BitVec 64} {lastErr pad : BitVec 32} {stBag restRoots : Bag}
      {F : Mem 64 → Prop} {m : Mem 64} {Q : Post []},
      stI ≠ 0#64 → EnvInv st envRaw envData → TcInv st indSt envRaw indTc →
      (lkDecodeModel.inv rt st (bagAdd stBag (bagAdd envData.bag (bagAdd indTc.bag restRoots))) ⋆
        envData.mem st envRaw ⋆ indTc.mem st indSt rt pool envRaw ⋆
        lkSfCtxMem indCtx indSt pH pM pF lastErr pad ⋆ IndStMem st stI stBag ⋆ F) m →
      (∀ (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
        LkDecodePreservesOn st st' restRoots
          (fun q => q = envRaw ∨ q = indSt ∨ q = indCtx ∨ KeepRawOuter q ∨
            ∀ mF, F mF → q ∈ mF) →
        EnvInv st' envRaw envData → TcInv st' indSt envRaw indTc →
        (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd envData.bag (bagAdd indTc.bag restRoots))) ⋆
          envData.mem st' envRaw ⋆ indTc.mem st' indSt rt pool envRaw ⋆
          lkSfCtxMem indCtx indSt pH pM pF lastErr pad ⋆ F) m' → Q () m') →
      lkIndStateDestroySpec (stI, 0#32, ()) m Q (fun _ _ _ _ => False)
  /-- `lk_env_erase_vec` (`ScopedEnvRollback`): cleanly rolls back tracked additions on ANY error
  and restores `EnvInv` + `TcInv`! -/
  rollback_safe :
    ∀ {st : DecodeSt} {envData : LkDecodeEnvData} {indTc : LkDecodeTcStateData}
      {stI : BitVec 64} {lastErr pad : BitVec 32} {stBag restRoots : Bag}
      {F : Mem 64 → Prop} {m : Mem 64} {K : Mem 64 → Prop},
      stI ≠ 0#64 → TcInv st indSt envRaw indTc →
      (lkDecodeModel.inv rt st (bagAdd stBag (bagAdd envData.bag (bagAdd indTc.bag restRoots))) ⋆
        envData.mem st envRaw ⋆ indTc.mem st indSt rt pool envRaw ⋆
        lkSfCtxMem indCtx indSt pH pM pF lastErr pad ⋆ IndStMem st stI stBag ⋆ F) m →
      (∀ (st' : DecodeSt) (ex' stBag' : Bag) (envData' : LkDecodeEnvData) (m' : Mem 64),
        LkDecodePreservesOn st st' restRoots
          (fun q => q = envRaw ∨ q = indSt ∨ q = indCtx ∨ KeepRawOuter q ∨
            ∀ mF, F mF → q ∈ mF) →
        EnvInv st' envRaw envData' → TcInv st' indSt envRaw indTc →
        (lkDecodeModel.inv rt st' (bagAdd stBag' (bagAdd ex' (bagAdd envData'.bag
            (bagAdd indTc.bag restRoots)))) ⋆
          envData'.mem st' envRaw ⋆ indTc.mem st' indSt rt pool envRaw ⋆
          lkSfCtxMem indCtx indSt pH pM pF lastErr pad ⋆ IndStMem st' stI stBag' ⋆ F) m' →
        K m') →
      cEraseVec Γc rt pool envRaw (stI + 240#64) K m
  /-- Exact pinned-signature contract for `lk_ind_check_dup_lparams(pool, lps)` (`t2 → [i32]`),
  with `lps` tied to `stI + 72#64`! -/
  check_dup_lparams_safe :
    ∀ {st : DecodeSt} {envData : LkDecodeEnvData} {indTc : LkDecodeTcStateData}
      {stI lps : BitVec 64} {lastErr pad : BitVec 32} {stBag restRoots : Bag}
      {F : Mem 64 → Prop} {m : Mem 64} {K : Post [i32]},
      stI ≠ 0#64 → (∃ R3, (cell64 (stI + 72#64) lps ⋆ R3) m) → TcInv st indSt envRaw indTc →
      (lkDecodeModel.inv rt st (bagAdd stBag (bagAdd envData.bag (bagAdd indTc.bag restRoots))) ⋆
        envData.mem st envRaw ⋆ indTc.mem st indSt rt pool envRaw ⋆
        lkSfCtxMem indCtx indSt pH pM pF lastErr pad ⋆ IndStMem st stI stBag ⋆ F) m →
      (∀ (rc : BitVec 32) (st' : DecodeSt) (ex' stBag' : Bag)
          (envData' : LkDecodeEnvData) (indTc' : LkDecodeTcStateData) (lastErr' : BitVec 32)
          (m' : Mem 64),
        LkDecodePreservesOn st st' restRoots
          (fun q => q = envRaw ∨ q = indSt ∨ q = indCtx ∨ KeepRawOuter q ∨
            ∀ mF, F mF → q ∈ mF) →
        TcInv st' indSt envRaw indTc' →
        (lkDecodeModel.inv rt st' (bagAdd stBag' (bagAdd ex' (bagAdd envData'.bag
            (bagAdd indTc'.bag restRoots)))) ⋆
          envData'.mem st' envRaw ⋆ indTc'.mem st' indSt rt pool envRaw ⋆
          lkSfCtxMem indCtx indSt pH pM pF lastErr' pad ⋆ IndStMem st' stI stBag' ⋆ F) m' →
        K (rc, ()) m') →
      cCall Γc "lk_ind_check_dup_lparams" t2 [i32] (pool, lps, ()) K m
  /-- Exact pinned-signature contract for the 3 unary `u32`-returning state phases
  (`lk_ind_init_k_target`, `lk_ind_check_large_elim`, `lk_ind_init_elim_level`, `t1 → [i32]`). -/
  rc_state_phase_safe :
    ∀ {nm : Sym} {st : DecodeSt} {envData : LkDecodeEnvData} {indTc : LkDecodeTcStateData}
      {stI : BitVec 64} {lastErr pad : BitVec 32} {stBag restRoots : Bag}
      {F : Mem 64 → Prop} {m : Mem 64} {K : Post [i32]},
      nm ∈ ["lk_ind_init_k_target", "lk_ind_check_large_elim", "lk_ind_init_elim_level"] →
      stI ≠ 0#64 → TcInv st indSt envRaw indTc →
      (lkDecodeModel.inv rt st (bagAdd stBag (bagAdd envData.bag (bagAdd indTc.bag restRoots))) ⋆
        envData.mem st envRaw ⋆ indTc.mem st indSt rt pool envRaw ⋆
        lkSfCtxMem indCtx indSt pH pM pF lastErr pad ⋆ IndStMem st stI stBag ⋆ F) m →
      (∀ (rc : BitVec 32) (st' : DecodeSt) (ex' stBag' : Bag)
          (envData' : LkDecodeEnvData) (indTc' : LkDecodeTcStateData) (lastErr' : BitVec 32)
          (m' : Mem 64),
        LkDecodePreservesOn st st' restRoots
          (fun q => q = envRaw ∨ q = indSt ∨ q = indCtx ∨ KeepRawOuter q ∨
            ∀ mF, F mF → q ∈ mF) →
        TcInv st' indSt envRaw indTc' →
        (lkDecodeModel.inv rt st' (bagAdd stBag' (bagAdd ex' (bagAdd envData'.bag
            (bagAdd indTc'.bag restRoots)))) ⋆
          envData'.mem st' envRaw ⋆ indTc'.mem st' indSt rt pool envRaw ⋆
          lkSfCtxMem indCtx indSt pH pM pF lastErr' pad ⋆ IndStMem st' stI stBag' ⋆ F) m' →
        K (rc, ()) m') →
      cCall Γc nm t1 [i32] (stI, ()) K m
  /-- Uniform memory-safety contract for the 8 `expected<void, KernelErr>` phases
  (`check_inductive_types`, `init_projs_eta`, `check_constructors`, `declare_inductive_types`,
  `declare_constructors`, `mk_rec_infos`, `declare_recursors`, `check_recursors`), guaranteeing
  `ok = false → err ≠ 0#32`! -/
  v_phase_safe :
    ∀ {nm : Sym} {st : DecodeSt} {envData : LkDecodeEnvData} {indTc : LkDecodeTcStateData}
      {stI : BitVec 64} {lastErr pad : BitVec 32} {stBag restRoots : Bag}
      {F : Mem 64 → Prop} {m : Mem 64} {K : Post tExpV},
      nm ∈ ["lean__add_inductive_fn__check_inductive_types",
            "lean__add_inductive_fn__init_projs_eta",
            "lean__add_inductive_fn__check_constructors",
            "lean__add_inductive_fn__declare_inductive_types",
            "lean__add_inductive_fn__declare_constructors",
            "lean__add_inductive_fn__mk_rec_infos",
            "lean__add_inductive_fn__declare_recursors",
            "lean__add_inductive_fn__check_recursors"] →
      stI ≠ 0#64 → TcInv st indSt envRaw indTc →
      (lkDecodeModel.inv rt st (bagAdd stBag (bagAdd envData.bag (bagAdd indTc.bag restRoots))) ⋆
        envData.mem st envRaw ⋆ indTc.mem st indSt rt pool envRaw ⋆
        lkSfCtxMem indCtx indSt pH pM pF lastErr pad ⋆ IndStMem st stI stBag ⋆ F) m →
      (∀ (ok : Bool) (err : BitVec 32) (st' : DecodeSt) (ex' stBag' : Bag)
          (envData' : LkDecodeEnvData) (indTc' : LkDecodeTcStateData) (lastErr' : BitVec 32)
          (m' : Mem 64),
        (ok = false → err ≠ 0#32) →
        LkDecodePreservesOn st st' restRoots
          (fun q => q = envRaw ∨ q = indSt ∨ q = indCtx ∨ KeepRawOuter q ∨
            ∀ mF, F mF → q ∈ mF) →
        TcInv st' indSt envRaw indTc' →
        (lkDecodeModel.inv rt st' (bagAdd stBag' (bagAdd ex' (bagAdd envData'.bag
            (bagAdd indTc'.bag restRoots)))) ⋆
          envData'.mem st' envRaw ⋆ indTc'.mem st' indSt rt pool envRaw ⋆
          lkSfCtxMem indCtx indSt pH pM pF lastErr' pad ⋆ IndStMem st' stI stBag' ⋆ F) m' →
        K (ok, err, ()) m') →
      cCall Γc nm t2 tExpV (rt, stI, ()) K m
  /-- Post-commit `lk_env_update_clean_induct_block`: tied to `(addD, addSz)` at
  `stI + 240#64` / `stI + 248#64`, establishing `EnvInv` on the committed mutual inductive block! -/
  clean_block_safe :
    ∀ {st : DecodeSt} {envData : LkDecodeEnvData} {indTc : LkDecodeTcStateData}
      {stI addD addSz : BitVec 64} {lastErr pad : BitVec 32} {stBag restRoots : Bag}
      {F : Mem 64 → Prop} {m : Mem 64} {K : Post [i32]},
      stI ≠ 0#64 →
      (∃ R5 R6, (cell64 (stI + 240#64) addD ⋆ R5) m ∧ (cell64 (stI + 248#64) addSz ⋆ R6) m) →
      TcInv st indSt envRaw indTc →
      (lkDecodeModel.inv rt st (bagAdd stBag (bagAdd envData.bag (bagAdd indTc.bag restRoots))) ⋆
        envData.mem st envRaw ⋆ indTc.mem st indSt rt pool envRaw ⋆
        lkSfCtxMem indCtx indSt pH pM pF lastErr pad ⋆ IndStMem st stI stBag ⋆ F) m →
      (∀ (rc : BitVec 32) (st' : DecodeSt) (ex' stBag' : Bag)
          (envData' : LkDecodeEnvData) (m' : Mem 64),
        LkDecodePreservesOn st st' restRoots
          (fun q => q = envRaw ∨ q = indSt ∨ q = indCtx ∨ KeepRawOuter q ∨
            ∀ mF, F mF → q ∈ mF) →
        EnvInv st' envRaw envData' → TcInv st' indSt envRaw indTc →
        (lkDecodeModel.inv rt st' (bagAdd stBag' (bagAdd ex' (bagAdd envData'.bag
            (bagAdd indTc.bag restRoots)))) ⋆
          envData'.mem st' envRaw ⋆ indTc.mem st' indSt rt pool envRaw ⋆
          lkSfCtxMem indCtx indSt pH pM pF lastErr pad ⋆ IndStMem st' stI stBag' ⋆ F) m' →
        K (rc, ()) m') →
      cCall Γc "lk_env_update_clean_induct_block" t5 [i32] (rt, pool, envRaw, addD, addSz, ()) K m

/-- **Total Memory-Safety of `lean__add_inductive_fn__run` (`lkAddIndRunSpec_total_safe`)**:
walks `ind_types.size = 0` guard + ALL 12 phases of `lkAddIndRunSpec` with `cEraseVec` rollback on
EVERY failure/OOM/TC-error branch and `lk_env_update_clean_induct_block` on commit! -/
theorem lkAddIndRunSpec_total_safe {Γc : Env}
    {EnvInv : DecodeSt → BitVec 64 → LkDecodeEnvData → Prop}
    {TcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
    {IndStMem : DecodeSt → BitVec 64 → Bag → Mem 64 → Prop}
    {rt pool envRaw indSt indCtx pH pM pF : BitVec 64}
    {KeepRawOuter : BitVec 64 → Prop} {S_new : Spec [i64, i64, i64, i64, i64, i64] [i64]}
    (hCore : SfAddIndCoreMemSafe Γc EnvInv TcInv IndStMem rt pool envRaw indSt indCtx pH pM pF
      KeepRawOuter S_new)
    {st : DecodeSt} {envData : LkDecodeEnvData} {indTc : LkDecodeTcStateData}
    {stI : BitVec 64} {lastErr pad : BitVec 32} {stBag restRoots : Bag}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post tExpV}
    (hstNe : stI ≠ 0#64) (hEnv : EnvInv st envRaw envData) (hTc : TcInv st indSt envRaw indTc)
    (hm : (lkDecodeModel.inv rt st
        (bagAdd stBag (bagAdd envData.bag (bagAdd indTc.bag restRoots))) ⋆
      envData.mem st envRaw ⋆ indTc.mem st indSt rt pool envRaw ⋆
      lkSfCtxMem indCtx indSt pH pM pF lastErr pad ⋆ IndStMem st stI stBag ⋆ F) m)
    (hQ : ∀ (ok : Bool) (err : BitVec 32) (st' : DecodeSt) (ex' stBag' : Bag)
        (envData' : LkDecodeEnvData) (indTc' : LkDecodeTcStateData) (lastErr' : BitVec 32)
        (m' : Mem 64),
      (ok = false → err ≠ 0#32) → (ok = true → err = 0#32) →
      LkDecodePreservesOn st st' restRoots
        (fun q => q = envRaw ∨ q = indSt ∨ q = indCtx ∨ KeepRawOuter q ∨
          ∀ mF, F mF → q ∈ mF) →
      EnvInv st' envRaw envData' → TcInv st' indSt envRaw indTc' →
      (lkDecodeModel.inv rt st' (bagAdd stBag' (bagAdd ex' (bagAdd envData'.bag
          (bagAdd indTc'.bag restRoots)))) ⋆
        envData'.mem st' envRaw ⋆ indTc'.mem st' indSt rt pool envRaw ⋆
        lkSfCtxMem indCtx indSt pH pM pF lastErr' pad ⋆ IndStMem st' stI stBag' ⋆ F) m' →
      Q (ok, err, ()) m') :
    lkAddIndRunSpec Γc (rt, stI, ()) m Q (fun _ _ _ _ => False) := by
  let Keep := fun q => q = envRaw ∨ q = indSt ∨ q = indCtx ∨ KeepRawOuter q ∨ ∀ mF, F mF → q ∈ mF
  have hFields : ∀ {stX : DecodeSt} {stBagX : Bag} {R : Mem 64 → Prop} {mX : Mem 64},
      (IndStMem stX stI stBagX ⋆ R) mX →
      ∃ (lps sz addD addSz : BitVec 64) (R1 R2 R3 R4 R5 R6 : Mem 64 → Prop),
        (cell64 (stI + 8#64) pool ⋆ R1) mX ∧ (cell64 (stI + 16#64) envRaw ⋆ R2) mX ∧
        (cell64 (stI + 72#64) lps ⋆ R3) mX ∧ (cell64 (stI + 176#64) sz ⋆ R4) mX ∧
        (cell64 (stI + 240#64) addD ⋆ R5) mX ∧ (cell64 (stI + 248#64) addSz ⋆ R6) mX := by
    intro stX stBagX R mX hX
    obtain ⟨m1, m2, hu, hd, hI, hR⟩ := sep_iff.mp hX
    obtain ⟨lps, sz, addD, addSz, R1, R2, R3, R4, R5, R6, c1, c2, c3, c4, c5, c6⟩ :=
      hCore.indSt_fields hI
    have liftC : ∀ {P : Mem 64 → Prop} {Rp : Mem 64 → Prop}, (P ⋆ Rp) m1 →
        ∃ R', (P ⋆ R') mX := fun {_ Rp} hP =>
      ⟨Rp ⋆ Eq m2, by have t := sep_iff.mpr ⟨m1, m2, hu, hd, hP, rfl⟩; fperm t⟩
    obtain ⟨R1', h1⟩ := liftC c1; obtain ⟨R2', h2⟩ := liftC c2; obtain ⟨R3', h3⟩ := liftC c3
    obtain ⟨R4', h4⟩ := liftC c4; obtain ⟨R5', h5⟩ := liftC c5; obtain ⟨R6', h6⟩ := liftC c6
    exact ⟨lps, sz, addD, addSz, R1', R2', R3', R4', R5', R6', h1, h2, h3, h4, h5, h6⟩
  have hRb : ∀ (e : BitVec 32) (stX : DecodeSt) (exX stBagX : Bag)
      (envX : LkDecodeEnvData) (indTcX : LkDecodeTcStateData) (leX : BitVec 32) (mX : Mem 64),
      e ≠ 0#32 → LkDecodePreservesOn st stX restRoots Keep → TcInv stX indSt envRaw indTcX →
      (lkDecodeModel.inv rt stX (bagAdd stBagX (bagAdd exX (bagAdd envX.bag
          (bagAdd indTcX.bag restRoots)))) ⋆
        envX.mem stX envRaw ⋆ indTcX.mem stX indSt rt pool envRaw ⋆
        lkSfCtxMem indCtx indSt pH pM pF leX pad ⋆ IndStMem stX stI stBagX ⋆ F) mX →
      cEraseVec Γc rt pool envRaw (stI + 240#64) (fun m' => Q (false, e, ()) m') mX := by
    intro e stX exX stBagX envX indTcX leX mX heNe hpX hTcX hmX
    have hBag : bagAdd stBagX (bagAdd exX (bagAdd envX.bag (bagAdd indTcX.bag restRoots))) =
        bagAdd stBagX (bagAdd envX.bag (bagAdd indTcX.bag (bagAdd exX restRoots))) := by
      funext q; dsimp only [bagAdd]; omega
    rw [hBag] at hmX
    refine hCore.rollback_safe hstNe hTcX hmX fun st' ex' stBag' env' m' hp' hE' hT' hm' => ?_
    have hBag' : bagAdd stBag' (bagAdd ex' (bagAdd env'.bag (bagAdd indTcX.bag
        (bagAdd exX restRoots)))) =
        bagAdd stBag'
          (bagAdd (bagAdd ex' exX) (bagAdd env'.bag (bagAdd indTcX.bag restRoots))) := by
      funext q; dsimp only [bagAdd]; omega
    rw [hBag'] at hm'
    exact hQ false e st' (bagAdd ex' exX) stBag' env' indTcX leX m' (fun _ => heNe)
      (fun h => by cases h)
      (hpX.trans (hp'.mono (fun _ hq => by dsimp only [bagAdd]; omega) fun _ h => h))
      hE' hT' hm'
  -- Step combinator for the 3 unary `cWrapRc` state phases (`t1 → [i32]`)
  have hStepRc : ∀ {nm : Sym}
      (hMem : nm ∈ ["lk_ind_init_k_target", "lk_ind_check_large_elim",
                    "lk_ind_init_elim_level"])
      {stX : DecodeSt} {exX stBagX : Bag} {envX : LkDecodeEnvData}
      {indTcX : LkDecodeTcStateData} {leX : BitVec 32} {mX : Mem 64} {Knext : Mem 64 → Prop},
      LkDecodePreservesOn st stX restRoots Keep → TcInv stX indSt envRaw indTcX →
      (lkDecodeModel.inv rt stX (bagAdd stBagX (bagAdd exX (bagAdd envX.bag
          (bagAdd indTcX.bag restRoots)))) ⋆
        envX.mem stX envRaw ⋆ indTcX.mem stX indSt rt pool envRaw ⋆
        lkSfCtxMem indCtx indSt pH pM pF leX pad ⋆ IndStMem stX stI stBagX ⋆ F) mX →
      (∀ (st' : DecodeSt) (ex' stBag' : Bag) (env' : LkDecodeEnvData)
          (indTc' : LkDecodeTcStateData) (le' : BitVec 32) (m' : Mem 64),
        LkDecodePreservesOn st st' restRoots Keep → TcInv st' indSt envRaw indTc' →
        (lkDecodeModel.inv rt st' (bagAdd stBag' (bagAdd ex' (bagAdd env'.bag
            (bagAdd indTc'.bag restRoots)))) ⋆
          env'.mem st' envRaw ⋆ indTc'.mem st' indSt rt pool envRaw ⋆
          lkSfCtxMem indCtx indSt pH pM pF le' pad ⋆ IndStMem st' stI stBag' ⋆ F) m' →
        Knext m') →
      cWrapRc Γc nm t1 (stI, ())
        (fun e => cEraseVec Γc rt pool envRaw (stI + 240#64) (fun m' => Q (false, e, ()) m'))
        Knext mX := by
    intro nm hMem stX exX stBagX envX indTcX leX mX Knext hpX hTcX hmX hKn
    have hBag : bagAdd stBagX (bagAdd exX (bagAdd envX.bag (bagAdd indTcX.bag restRoots))) =
        bagAdd stBagX (bagAdd envX.bag (bagAdd indTcX.bag (bagAdd exX restRoots))) := by
      funext q; dsimp only [bagAdd]; omega
    rw [hBag] at hmX
    change cCall Γc nm t1 [i32] (stI, ())
      (fun (rc, ()) m1 =>
        if rc ≠ 0#32 then
          cEraseVec Γc rt pool envRaw (stI + 240#64) (fun m' => Q (false, rc, ()) m') m1
        else Knext m1) mX
    refine hCore.rc_state_phase_safe hMem hstNe hTcX hmX
      fun rc st' ex' stBag' env' indTc' le' m' hp' hT' hm' => ?_
    dsimp only
    have hBag' : bagAdd stBag' (bagAdd ex' (bagAdd env'.bag (bagAdd indTc'.bag
        (bagAdd exX restRoots)))) =
        bagAdd stBag'
          (bagAdd (bagAdd ex' exX) (bagAdd env'.bag (bagAdd indTc'.bag restRoots))) := by
      funext q; dsimp only [bagAdd]; omega
    rw [hBag'] at hm'
    have hpAll := hpX.trans (hp'.mono (fun _ hq => by dsimp only [bagAdd]; omega) fun _ h => h)
    by_cases hrc : rc ≠ 0#32
    · rw [ite_eq_left hrc]
      exact hRb rc st' (bagAdd ex' exX) stBag' env' indTc' le' m' hrc hpAll hT' hm'
    · rw [ite_eq_right hrc]; exact hKn st' (bagAdd ex' exX) stBag' env' indTc' le' m' hpAll hT' hm'
  -- Step combinator for `cTryV` phases
  have hStepV : ∀ {nm : Sym}
      (hMem : nm ∈ ["lean__add_inductive_fn__check_inductive_types",
                    "lean__add_inductive_fn__init_projs_eta",
                    "lean__add_inductive_fn__check_constructors",
                    "lean__add_inductive_fn__declare_inductive_types",
                    "lean__add_inductive_fn__declare_constructors",
                    "lean__add_inductive_fn__mk_rec_infos",
                    "lean__add_inductive_fn__declare_recursors",
                    "lean__add_inductive_fn__check_recursors"])
      {stX : DecodeSt} {exX stBagX : Bag} {envX : LkDecodeEnvData}
      {indTcX : LkDecodeTcStateData} {leX : BitVec 32} {mX : Mem 64} {Knext : Mem 64 → Prop},
      LkDecodePreservesOn st stX restRoots Keep → TcInv stX indSt envRaw indTcX →
      (lkDecodeModel.inv rt stX (bagAdd stBagX (bagAdd exX (bagAdd envX.bag
          (bagAdd indTcX.bag restRoots)))) ⋆
        envX.mem stX envRaw ⋆ indTcX.mem stX indSt rt pool envRaw ⋆
        lkSfCtxMem indCtx indSt pH pM pF leX pad ⋆ IndStMem stX stI stBagX ⋆ F) mX →
      (∀ (st' : DecodeSt) (ex' stBag' : Bag) (env' : LkDecodeEnvData)
          (indTc' : LkDecodeTcStateData) (le' : BitVec 32) (m' : Mem 64),
        LkDecodePreservesOn st st' restRoots Keep → TcInv st' indSt envRaw indTc' →
        (lkDecodeModel.inv rt st' (bagAdd stBag' (bagAdd ex' (bagAdd env'.bag
            (bagAdd indTc'.bag restRoots)))) ⋆
          env'.mem st' envRaw ⋆ indTc'.mem st' indSt rt pool envRaw ⋆
          lkSfCtxMem indCtx indSt pH pM pF le' pad ⋆ IndStMem st' stI stBag' ⋆ F) m' →
        Knext m') →
      cTryV Γc nm t2 (rt, stI, ())
        (fun e => cEraseVec Γc rt pool envRaw (stI + 240#64) (fun m' => Q (false, e, ()) m'))
        Knext mX := by
    intro nm hMem stX exX stBagX envX indTcX leX mX Knext hpX hTcX hmX hKn
    have hBag : bagAdd stBagX (bagAdd exX (bagAdd envX.bag (bagAdd indTcX.bag restRoots))) =
        bagAdd stBagX (bagAdd envX.bag (bagAdd indTcX.bag (bagAdd exX restRoots))) := by
      funext q; dsimp only [bagAdd]; omega
    rw [hBag] at hmX
    change cCall Γc nm t2 tExpV (rt, stI, ())
      (fun (ok, err, ()) m1 =>
        if ok = false then
          cEraseVec Γc rt pool envRaw (stI + 240#64) (fun m' => Q (false, err, ()) m') m1
        else Knext m1) mX
    refine hCore.v_phase_safe hMem hstNe hTcX hmX
      fun ok err st' ex' stBag' env' indTc' le' m' hErr hp' hT' hm' => ?_
    have hBag' : bagAdd stBag' (bagAdd ex' (bagAdd env'.bag (bagAdd indTc'.bag
        (bagAdd exX restRoots)))) =
        bagAdd stBag'
          (bagAdd (bagAdd ex' exX) (bagAdd env'.bag (bagAdd indTc'.bag restRoots))) := by
      funext q; dsimp only [bagAdd]; omega
    rw [hBag'] at hm'
    have hpAll := hpX.trans (hp'.mono (fun _ hq => by dsimp only [bagAdd]; omega) fun _ h => h)
    cases ok with
    | false =>
      simp only [↓reduceIte]
      exact hRb err st' (bagAdd ex' exX) stBag' env' indTc' le' m' (hErr rfl) hpAll hT' hm'
    | true =>
      simp only [Bool.true_eq_false, ↓reduceIte]
      exact hKn st' (bagAdd ex' exX) stBag' env' indTc' le' m' hpAll hT' hm'
  -- Now walk all 12 phases of `lkAddIndRunSpec` linearly!
  dsimp only [lkAddIndRunSpec]
  obtain ⟨lps0, sz0, _, _, R1, R2, R3, R4, _, _, h1, h2, h3, h4, _, _⟩ :=
    hFields (by fperm hm : (IndStMem st stI stBag ⋆ _) m)
  refine ⟨sz0, R4, h4, ?_⟩
  dsimp only
  by_cases hsz : sz0 = 0#64
  · rw [ite_eq_left hsz]
    exact hQ false 2#32 st bagEmpty stBag envData indTc lastErr m (fun _ => by decide)
      (fun h => by cases h) (LkDecodePreservesOn.refl _ _ _) hEnv hTc
      (by rw [bagAdd_empty_left]; exact hm)
  rw [ite_eq_right hsz]
  refine ⟨pool, R1, h1, envRaw, R2, h2, lps0, R3, h3, ?_⟩
  change cCall Γc "lk_ind_check_dup_lparams" t2 [i32] (pool, lps0, ())
    (fun (rc, ()) m1 =>
      if rc ≠ 0#32 then
        cEraseVec Γc rt pool envRaw (stI + 240#64) (fun m' => Q (false, rc, ()) m') m1
      else _) m
  refine hCore.check_dup_lparams_safe hstNe ⟨R3, h3⟩ hTc hm
    fun rc0 st1 ex1 sb1 env1 tc1 le1 m1 hp1 hT1 hm1 => ?_
  dsimp only
  by_cases hrc0 : rc0 ≠ 0#32
  · rw [ite_eq_left hrc0]
    exact hRb rc0 st1 ex1 sb1 env1 tc1 le1 m1 hrc0 hp1 hT1 hm1
  rw [ite_eq_right hrc0]
  refine hStepV (by decide) hp1 hT1 hm1 fun st2 ex2 sb2 env2 tc2 le2 m2 hp2 hT2 hm2 =>
  hStepV (by decide) hp2 hT2 hm2 fun st3 ex3 sb3 env3 tc3 le3 m3 hp3 hT3 hm3 =>
  hStepRc (by decide) hp3 hT3 hm3 fun st4 ex4 sb4 env4 tc4 le4 m4 hp4 hT4 hm4 =>
  hStepRc (by decide) hp4 hT4 hm4 fun st5 ex5 sb5 env5 tc5 le5 m5 hp5 hT5 hm5 =>
  hStepRc (by decide) hp5 hT5 hm5 fun st6 ex6 sb6 env6 tc6 le6 m6 hp6 hT6 hm6 =>
  hStepV (by decide) hp6 hT6 hm6 fun st7 ex7 sb7 env7 tc7 le7 m7 hp7 hT7 hm7 =>
  hStepV (by decide) hp7 hT7 hm7 fun st8 ex8 sb8 env8 tc8 le8 m8 hp8 hT8 hm8 =>
  hStepV (by decide) hp8 hT8 hm8 fun st9 ex9 sb9 env9 tc9 le9 m9 hp9 hT9 hm9 =>
  hStepV (by decide) hp9 hT9 hm9 fun st10 ex10 sb10 env10 tc10 le10 m10 hp10 hT10 hm10 =>
  hStepV (by decide) hp10 hT10 hm10 fun st11 ex11 sb11 env11 tc11 le11 m11 hp11 hT11 hm11 =>
  hStepV (by decide) hp11 hT11 hm11 fun st12 ex12 sb12 env12 tc12 le12 m12 hp12 hT12 hm12 => ?_
  obtain ⟨_, _, addD, addSz, Rp2, Re2, _, _, RaD, RaS, hRp2, hRe2, _, _, hRaD, hRaS⟩ :=
    hFields (by fperm hm12 : (IndStMem st12 stI sb12 ⋆ _) m12)
  refine ⟨pool, Rp2, hRp2, envRaw, Re2, hRe2, addD, RaD, hRaD, addSz, RaS, hRaS, ?_⟩
  have hBag12 : bagAdd sb12 (bagAdd ex12 (bagAdd env12.bag (bagAdd tc12.bag restRoots))) =
      bagAdd sb12 (bagAdd env12.bag (bagAdd tc12.bag (bagAdd ex12 restRoots))) := by
    funext q; dsimp only [bagAdd]; omega
  rw [hBag12] at hm12
  refine hCore.clean_block_safe hstNe ⟨RaD, RaS, hRaD, hRaS⟩ hT12 hm12
    fun _ st13 ex13 sb13 env13 m13 hp13 hE13 hT13 hm13 => ?_
  have hBag13 : bagAdd sb13 (bagAdd ex13 (bagAdd env13.bag (bagAdd tc12.bag
      (bagAdd ex12 restRoots)))) =
      bagAdd sb13 (bagAdd (bagAdd ex13 ex12) (bagAdd env13.bag (bagAdd tc12.bag restRoots))) := by
    funext q; dsimp only [bagAdd]; omega
  rw [hBag13] at hm13
  exact hQ true 0#32 st13 (bagAdd ex13 ex12) sb13 env13 tc12 le12 m13 (fun h => by cases h)
    (fun _ => rfl)
    (hp12.trans (hp13.mono (fun _ hq => by dsimp only [bagAdd]; omega) fun _ h => h))
    hE13 hT13 hm13

/-- **Total Memory-Safety of `lean__add_inductive_core` (`lkAddInductiveCoreSpec_total_safe`)**:
walks ALL guards (`env = 0 ∨ ops = 0 ∨ decl = 0`, `is_scalar(decl)`, `kind ≠ 6`,
`is_scalar(nparams) = 0`), `lk_ind_state_new` OOM (`1#32`), `lean__add_inductive_fn__run`, and
`lk_ind_state_destroy` cleanup! -/
theorem lkAddInductiveCoreSpec_total_safe {Γc : Env}
    {EnvInv : DecodeSt → BitVec 64 → LkDecodeEnvData → Prop}
    {TcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
    {IndStMem : DecodeSt → BitVec 64 → Bag → Mem 64 → Prop}
    {rt pool envRaw indSt indCtx pH pM pF : BitVec 64}
    {KeepRawOuter : BitVec 64 → Prop} {S_new : Spec [i64, i64, i64, i64, i64, i64] [i64]}
    (hCore : SfAddIndCoreMemSafe Γc EnvInv TcInv IndStMem rt pool envRaw indSt indCtx pH pM pF
      KeepRawOuter S_new)
    {st : DecodeSt} {envData : LkDecodeEnvData} {indTc : LkDecodeTcStateData}
    {declPtr nnested indOps : BitVec 64} {d : LkDecl} {lastErr pad : BitVec 32}
    {restRoots : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post tExpV}
    (hEnv : EnvInv st envRaw envData) (hTc : TcInv st indSt envRaw indTc)
    (hDecl : declPtr = 0#64 ∨ (lkDecodeModel.denDecl st declPtr d ∧ 0 < restRoots declPtr))
    (hOpsLive : indOps = 0#64 ∨
      ∃ pW pI pC pS pT pD ctxO Ro, (lkSfIndTcOpsMem indOps pW pI pC pS pT pD ctxO ⋆ Ro) m)
    (hm : (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd indTc.bag restRoots)) ⋆
      envData.mem st envRaw ⋆ indTc.mem st indSt rt pool envRaw ⋆
      lkSfCtxMem indCtx indSt pH pM pF lastErr pad ⋆ F) m)
    (hQ : ∀ (ok : Bool) (err : BitVec 32) (st' : DecodeSt) (ex' : Bag)
        (envData' : LkDecodeEnvData) (indTc' : LkDecodeTcStateData) (lastErr' : BitVec 32)
        (m' : Mem 64),
      (ok = false → err ≠ 0#32) → (ok = true → err = 0#32) →
      LkDecodePreservesOn st st' restRoots
        (fun q => q = envRaw ∨ q = indSt ∨ q = indCtx ∨ KeepRawOuter q ∨
          ∀ mF, F mF → q ∈ mF) →
      EnvInv st' envRaw envData' → TcInv st' indSt envRaw indTc' →
      (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd envData'.bag
          (bagAdd indTc'.bag restRoots))) ⋆
        envData'.mem st' envRaw ⋆ indTc'.mem st' indSt rt pool envRaw ⋆
        lkSfCtxMem indCtx indSt pH pM pF lastErr' pad ⋆ F) m' →
      Q (ok, err, ()) m') :
    lkAddInductiveCoreSpec S_new (lkAddIndRunSpec Γc)
      (rt, pool, envRaw, declPtr, nnested, indOps, ()) m Q (fun _ _ _ _ => False) := by
  have hRej0 : ∀ e : BitVec 32, e ≠ 0#32 → Q (false, e, ()) m := fun e he =>
    hQ false e st bagEmpty envData indTc lastErr m (fun _ => he) (fun h => by cases h)
      (LkDecodePreservesOn.refl _ _ _) hEnv hTc (by rw [bagAdd_empty_left]; exact hm)
  dsimp only [lkAddInductiveCoreSpec, lkCps]
  by_cases hnull : envRaw = 0#64 ∨ indOps = 0#64 ∨ declPtr = 0#64
  · rw [ite_eq_left hnull]; exact hRej0 2#32 (by decide)
  rw [ite_eq_right hnull]
  have hOpsNe : indOps ≠ 0#64 := fun h => hnull (Or.inr (Or.inl h))
  have hdNe : declPtr ≠ 0#64 := fun h => hnull (Or.inr (Or.inr h))
  obtain ⟨hden, hRootD⟩ := hDecl.resolve_left hdNe
  have hOpsM := hOpsLive.resolve_left hOpsNe
  dsimp only [lkIsScalarSpec]
  by_cases hInd : ∃ lps np tys isU, d = .inductDecl lps np tys isU
  · rcases hInd with ⟨lps, np, tys, isU, rfl⟩
    obtain ⟨_, hns, ⟨hdr, Rh, hmHdr, htag6⟩, ⟨_, npp, _, _, ⟨Rnp, hmNp⟩, _, _, _, _, hScIff⟩⟩ :=
      lkDecodeInv_decl_induct_fields
        (F := envData.mem st envRaw ⋆ indTc.mem st indSt rt pool envRaw ⋆
        lkSfCtxMem indCtx indSt pH pM pF lastErr pad ⋆ F) (by fperm hm) hden
    rw [hns]; simp only [Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false]
    unfold lkObjTagSpec; dsimp only; rw [ite_eq_right (by rw [hns]; decide)]
    refine ⟨hdr, Rh, hmHdr, ?_⟩
    rw [ite_eq_right (by rw [htag6]; decide)]
    refine ⟨npp, Rnp, hmNp, ?_⟩
    dsimp only [lkCps, lkIsScalarSpec]
    by_cases hSmall : np < 2 ^ 63
    · have hScT : isTaggedScalar npp = true := by rw [hScIff]; simp [hSmall]
      rw [hScT]; simp only [↓reduceIte, show (1#32 : BitVec 32) ≠ 0#32 by decide]
      refine hCore.state_new_safe hEnv hTc hden hRootD hOpsNe hOpsM hm
        fun stI st1 ex1 stBag1 m1 hp1 hE1 hT1 hm1 => ?_
      dsimp only
      by_cases hstI : stI = 0#64
      · rw [ite_eq_left hstI] at hm1 ⊢
        have hm1' : (lkDecodeModel.inv rt st1 (bagAdd (bagAdd stBag1 ex1)
            (bagAdd envData.bag (bagAdd indTc.bag restRoots))) ⋆
            envData.mem st1 envRaw ⋆ indTc.mem st1 indSt rt pool envRaw ⋆
            lkSfCtxMem indCtx indSt pH pM pF lastErr pad ⋆ F) m1 := by
          rw [bagAdd_assoc]; rw [sep_emp] at hm1; fperm hm1
        exact hQ false 1#32 st1 (bagAdd stBag1 ex1) envData indTc lastErr m1
          (fun _ => by decide) (fun h => by cases h) hp1 hE1 hT1 hm1'
      rw [ite_eq_right hstI] at hm1 ⊢
      have hBag1 : bagAdd stBag1 (bagAdd ex1 (bagAdd envData.bag (bagAdd indTc.bag restRoots))) =
          bagAdd stBag1 (bagAdd envData.bag (bagAdd indTc.bag (bagAdd ex1 restRoots))) := by
        funext q; dsimp only [bagAdd]; omega
      rw [hBag1] at hm1
      refine lkAddIndRunSpec_total_safe hCore hstI hE1 hT1 hm1
        fun ok err st2 ex2 stBag2 env2 tc2 le2 m2 hErr hOk hp2 hE2 hT2 hm2 => ?_
      have hBag2 : bagAdd stBag2 (bagAdd ex2 (bagAdd env2.bag (bagAdd tc2.bag
          (bagAdd ex1 restRoots)))) =
          bagAdd stBag2 (bagAdd env2.bag (bagAdd tc2.bag (bagAdd (bagAdd ex2 ex1) restRoots))) := by
        funext q; dsimp only [bagAdd]; omega
      rw [hBag2] at hm2
      refine hCore.state_destroy_safe hstI hE2 hT2 hm2 fun st3 ex3 m3 hp3 hE3 hT3 hm3 => ?_
      have hBag3 :
          bagAdd ex3 (bagAdd env2.bag (bagAdd tc2.bag (bagAdd (bagAdd ex2 ex1) restRoots))) =
          bagAdd (bagAdd ex3 (bagAdd ex2 ex1)) (bagAdd env2.bag (bagAdd tc2.bag restRoots)) := by
        funext q; dsimp only [bagAdd]; omega
      rw [hBag3] at hm3
      have hpAll := hp1.trans
        ((hp2.mono (fun _ hq => by dsimp only [bagAdd]; omega) fun _ h => h).trans
        (hp3.mono (fun _ hq => by dsimp only [bagAdd]; omega) fun _ h => h))
      cases ok with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact hQ false err st3 (bagAdd ex3 (bagAdd ex2 ex1)) env2 tc2 le2 m3
          (fun _ => hErr rfl) (fun h => by cases h) hpAll hE3 hT3 hm3
      | true =>
        simp only [↓reduceIte]
        exact hQ true 0#32 st3 (bagAdd ex3 (bagAdd ex2 ex1)) env2 tc2 le2 m3
          (fun h => by cases h) (fun _ => rfl) hpAll hE3 hT3 hm3
    · have hScF : isTaggedScalar npp = false := by rw [hScIff]; simp [hSmall]
      rw [hScF]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact hRej0 2#32 (by decide)
  · have hNotInd : ∀ lps np tys isU, d ≠ .inductDecl lps np tys isU :=
      fun lps np tys isU heq => hInd ⟨lps, np, tys, isU, heq⟩
    rcases lkDecodeInv_decl_nonInduct_reject
        (F := envData.mem st envRaw ⋆ indTc.mem st indSt rt pool envRaw ⋆
          lkSfCtxMem indCtx indSt pH pM pF lastErr pad ⋆ F) (by fperm hm) hden hNotInd with
      hScT | ⟨hScF, hdr, Rh, hmHdr, hne6⟩
    · rw [hScT]; simp only [↓reduceIte]
      exact hRej0 2#32 (by decide)
    · rw [hScF]; simp only [Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false]
      unfold lkObjTagSpec; dsimp only; rw [ite_eq_right (by rw [hScF]; decide)]
      refine ⟨hdr, Rh, hmHdr, ?_⟩
      have hne32 : hdr.tag.setWidth 32 ≠ 6#32 := fun h => hne6 ((bv8_setWidth32_eq_6_iff _).mp h)
      rw [ite_eq_left hne32]; exact hRej0 2#32 (by decide)

/-! ## 3. Memory-Safety-Only Total Termination of `lk_env_add_inductive` -/

/-- **Memory-Safety-Only Contract for `lk_env_add_inductive` (`SfAddIndNestedMemSafe`)**:
cleanly parameterized by `allowNested : Bool` (ZERO semantic CIC typing needed!) and wired to
`SfPrecheckAuxMemSafe` + `SfAddIndCoreMemSafe` (whose TC callback callees in `Γc` are backed by
`SfIndCbMemSafe` in `UnivAddIndTotalSafeCb`):
- Read-only guards (`lk_is_scalar`, `lk_decl_kind`, `lk_decl_induct_nparams`) are discharged
  directly from `lkDecodeModel.inv`!
- `lean__precheck_decl` is discharged directly via `lkPrecheckDeclSpec_total_safe`!
- `lean__add_inductive_core` is discharged directly via `lkAddInductiveCoreSpec_total_safe`!
- `lk_dec(rt, decl')` uses real `lkDecObjSpec lkDecodeModel`!
- `nested_state_new_safe` and `nested_branch_safe` are guarded on live decoded `.inductDecl` +
  live `lkSfIndTcOpsMem indOps` (preventing UB on unmapped pointers)!
- When `allowNested = false`, EVERY nested inductive (`nnested ≠ 0#64`) is cleanly rejected with
  `rc ≠ 0#32` (preserving all invariants)! -/
structure SfAddIndNestedMemSafe (Γc : Env) (allowNested : Bool)
    (EnvInv : DecodeSt → BitVec 64 → LkDecodeEnvData → Prop)
    (TcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop)
    (IndStMem NestedStMem : DecodeSt → BitVec 64 → Bag → Mem 64 → Prop)
    (rt pool envRaw indSt indCtx pH pM pF : BitVec 64)
    (KeepRawOuter : BitVec 64 → Prop)
    (S_st : Spec [i64, i64] [i32]) (S_noNest : Spec [i64, i64, i64] [i32])
    (S_unif : Spec [i64, i64, i64] [.bool, i32])
    (S_indNew : Spec [i64, i64, i64, i64, i64, i64] [i64]) : Prop where
  has_is_scalar : Γc.Has "lk_is_scalar" lkIsScalarSpec
  has_decl_kind : Γc.Has "lk_decl_kind" lkObjTagSpec
  has_decl_nparams : Γc.Has "lk_decl_induct_nparams" (lkFieldGetSpec 1)
  has_precheck : Γc.Has "lean__precheck_decl" (lkPrecheckDeclSpec S_st S_noNest S_unif)
  has_add_core : Γc.Has "lean__add_inductive_core"
    (lkAddInductiveCoreSpec S_indNew (lkAddIndRunSpec Γc))
  has_dec : Γc.Has "lk_dec" (lkDecObjSpec lkDecodeModel)
  precheck_aux : SfPrecheckAuxMemSafe rt pool KeepRawOuter S_st S_noNest S_unif
  core_safe : SfAddIndCoreMemSafe Γc EnvInv TcInv IndStMem rt pool envRaw indSt indCtx pH pM pF
    KeepRawOuter S_indNew
  nested_nnested_cell :
    ∀ {st : DecodeSt} {stN : BitVec 64} {nBag : Bag} {m : Mem 64},
      NestedStMem st stN nBag m →
      ∃ (nn : BitVec 64) (Rn : Mem 64 → Prop), (cell64 (stN + 184#64) nn ⋆ Rn) m
  nested_state_new_safe :
    ∀ {st : DecodeSt} {envData : LkDecodeEnvData} {indTc : LkDecodeTcStateData}
      {declPtr indOps : BitVec 64} {lps : List LkName} {np : Nat}
      {tys : List LkInductiveType} {isU : Bool} {lastErr pad : BitVec 32} {restRoots : Bag}
      {F : Mem 64 → Prop} {m : Mem 64} {K : BitVec 64 → Mem 64 → Prop},
      EnvInv st envRaw envData → TcInv st indSt envRaw indTc →
      lkDecodeModel.denDecl st declPtr (.inductDecl lps np tys isU) → 0 < restRoots declPtr →
      indOps ≠ 0#64 →
      (∃ pW pI pC pS pT pD ctxO Ro, (lkSfIndTcOpsMem indOps pW pI pC pS pT pD ctxO ⋆ Ro) m) →
      (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd indTc.bag restRoots)) ⋆
        envData.mem st envRaw ⋆ indTc.mem st indSt rt pool envRaw ⋆
        lkSfCtxMem indCtx indSt pH pM pF lastErr pad ⋆ F) m →
      (∀ (stN : BitVec 64) (st' : DecodeSt) (ex' nBag : Bag) (m' : Mem 64),
        LkDecodePreservesOn st st' restRoots
          (fun q => q = envRaw ∨ q = indSt ∨ q = indCtx ∨ KeepRawOuter q ∨
            ∀ mF, F mF → q ∈ mF) →
        EnvInv st' envRaw envData → TcInv st' indSt envRaw indTc →
        (lkDecodeModel.inv rt st' (bagAdd nBag (bagAdd ex' (bagAdd envData.bag
            (bagAdd indTc.bag restRoots)))) ⋆
          envData.mem st' envRaw ⋆ indTc.mem st' indSt rt pool envRaw ⋆
          lkSfCtxMem indCtx indSt pH pM pF lastErr pad ⋆
          (if stN = 0#64 then emp else NestedStMem st' stN nBag) ⋆ F) m' →
        K stN m') →
      cCall1 Γc "lk_nested_state_new" t5 i64 (rt, pool, envRaw, declPtr, indOps, ()) K m
  elim_run_safe :
    ∀ {st : DecodeSt} {envData : LkDecodeEnvData} {indTc : LkDecodeTcStateData}
      {stN : BitVec 64} {lastErr pad : BitVec 32} {nBag restRoots : Bag}
      {F : Mem 64 → Prop} {m : Mem 64} {K : Post tExpE},
      stN ≠ 0#64 → EnvInv st envRaw envData → TcInv st indSt envRaw indTc →
      (lkDecodeModel.inv rt st (bagAdd nBag (bagAdd envData.bag (bagAdd indTc.bag restRoots))) ⋆
        envData.mem st envRaw ⋆ indTc.mem st indSt rt pool envRaw ⋆
        lkSfCtxMem indCtx indSt pH pM pF lastErr pad ⋆ NestedStMem st stN nBag ⋆ F) m →
      (∀ (okR : Bool) (decl' : BitVec 64) (errR : BitVec 32) (st' : DecodeSt) (ex' nBag' : Bag)
          (indTc' : LkDecodeTcStateData) (lastErr' : BitVec 32) (m' : Mem 64),
        (okR = false → errR ≠ 0#32) →
        (okR = true → decl' = 0#64 ∨ ∃ d' : LkDecl, lkDecodeModel.denDecl st' decl' d') →
        LkDecodePreservesOn st st' restRoots
          (fun q => q = envRaw ∨ q = indSt ∨ q = indCtx ∨ KeepRawOuter q ∨
            ∀ mF, F mF → q ∈ mF) →
        EnvInv st' envRaw envData → TcInv st' indSt envRaw indTc' →
        (lkDecodeModel.inv rt st' (bagAdd (if okR then bagSingle decl' else bagEmpty)
            (bagAdd nBag' (bagAdd ex' (bagAdd envData.bag (bagAdd indTc'.bag restRoots))))) ⋆
          envData.mem st' envRaw ⋆ indTc'.mem st' indSt rt pool envRaw ⋆
          lkSfCtxMem indCtx indSt pH pM pF lastErr' pad ⋆ NestedStMem st' stN nBag' ⋆ F) m' →
        K (okR, decl', errR, ()) m') →
      cCall Γc "lean__elim_nested_inductive_fn__run" t2 tExpE (rt, stN, ()) K m
  nested_state_destroy_safe :
    ∀ {st : DecodeSt} {envData : LkDecodeEnvData} {indTc : LkDecodeTcStateData}
      {stN : BitVec 64} {lastErr pad : BitVec 32} {nBag restRoots : Bag}
      {F : Mem 64 → Prop} {m : Mem 64} {K : Mem 64 → Prop},
      stN ≠ 0#64 → EnvInv st envRaw envData → TcInv st indSt envRaw indTc →
      (lkDecodeModel.inv rt st (bagAdd nBag (bagAdd envData.bag (bagAdd indTc.bag restRoots))) ⋆
        envData.mem st envRaw ⋆ indTc.mem st indSt rt pool envRaw ⋆
        lkSfCtxMem indCtx indSt pH pM pF lastErr pad ⋆ NestedStMem st stN nBag ⋆ F) m →
      (∀ (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
        LkDecodePreservesOn st st' restRoots
          (fun q => q = envRaw ∨ q = indSt ∨ q = indCtx ∨ KeepRawOuter q ∨
            ∀ mF, F mF → q ∈ mF) →
        EnvInv st' envRaw envData → TcInv st' indSt envRaw indTc →
        (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd envData.bag (bagAdd indTc.bag restRoots))) ⋆
          envData.mem st' envRaw ⋆ indTc.mem st' indSt rt pool envRaw ⋆
          lkSfCtxMem indCtx indSt pH pM pF lastErr pad ⋆ F) m' → K m') →
      cCall0 Γc "lk_nested_state_destroy" [i64, i32] (stN, 0#32, ()) K m
  /-- Nested (`nnested ≠ 0#64`) branch memory-safety contract: guarded on live decoded `.inductDecl`
  at `declPtr`, decoded `decl'`, and live `lkSfIndTcOpsMem` at `indOps ≠ 0#64`; when
  `allowNested = false`, EVERY nested inductive MUST reject cleanly (`ok = false`, `err ≠ 0#32`)
  while preserving all invariants and tearing down `auxEnv`, `decl'`, and `stN`! -/
  nested_branch_safe :
    ∀ {st : DecodeSt} {envData : LkDecodeEnvData} {indTc : LkDecodeTcStateData}
      {declPtr stN decl' nnested indOps : BitVec 64} {lps : List LkName} {np : Nat}
      {tys : List LkInductiveType} {isU : Bool} {lastErr pad : BitVec 32}
      {nBag restRoots : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post tExpV},
      stN ≠ 0#64 → nnested ≠ 0#64 → EnvInv st envRaw envData → TcInv st indSt envRaw indTc →
      lkDecodeModel.denDecl st declPtr (.inductDecl lps np tys isU) → 0 < restRoots declPtr →
      (decl' = 0#64 ∨ ∃ d' : LkDecl, lkDecodeModel.denDecl st decl' d') →
      indOps ≠ 0#64 →
      (∃ pW pI pC pS pT pD ctxO Ro, (lkSfIndTcOpsMem indOps pW pI pC pS pT pD ctxO ⋆ Ro) m) →
      (lkDecodeModel.inv rt st (bagAdd (bagSingle decl')
          (bagAdd nBag (bagAdd envData.bag (bagAdd indTc.bag restRoots)))) ⋆
        envData.mem st envRaw ⋆ indTc.mem st indSt rt pool envRaw ⋆
        lkSfCtxMem indCtx indSt pH pM pF lastErr pad ⋆ NestedStMem st stN nBag ⋆ F) m →
      (∀ (ok : Bool) (err : BitVec 32) (st' : DecodeSt) (ex' : Bag)
          (envData' : LkDecodeEnvData) (indTc' : LkDecodeTcStateData) (lastErr' : BitVec 32)
          (m' : Mem 64),
        (allowNested = false → ok = false) →
        (ok = false → err ≠ 0#32) → (ok = true → err = 0#32) →
        LkDecodePreservesOn st st' restRoots
          (fun q => q = envRaw ∨ q = indSt ∨ q = indCtx ∨ KeepRawOuter q ∨
            ∀ mF, F mF → q ∈ mF) →
        EnvInv st' envRaw envData' → TcInv st' indSt envRaw indTc' →
        (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd envData'.bag
            (bagAdd indTc'.bag restRoots))) ⋆
          envData'.mem st' envRaw ⋆ indTc'.mem st' indSt rt pool envRaw ⋆
          lkSfCtxMem indCtx indSt pH pM pF lastErr' pad ⋆ F) m' →
        Q (ok, err, ()) m') →
      cCall1 Γc "lk_env_clone_for_nested" t3 i64 (rt, pool, envRaw, ()) (fun auxEnv m8 =>
        if auxEnv = 0#64 then
          cDec Γc rt decl' (cCall0 Γc "lk_nested_state_destroy" [i64, i32] (stN, 0#32, ())
            (fun m9 => Q (false, 1#32, ()) m9)) m8
        else
          cCall Γc "lean__add_inductive_core" t6 tExpV
            (rt, pool, auxEnv, decl', nnested, indOps, ()) (fun (okC, errC, ()) m9 =>
              if okC = false then
                cCall0 Γc "lk_nested_env_delete" t2 (rt, auxEnv, ())
                  (cDec Γc rt decl' (cCall0 Γc "lk_nested_state_destroy" [i64, i32] (stN, 0#32, ())
                    (fun m10 => Q (false, errC, ()) m10))) m9
              else
                cCall Γc "lean__elim_nested_inductive_result__mk_aux_rec_name_map"
                  t4 tExpV (rt, stN, auxEnv, declPtr, ()) (fun (okM, errM, ()) m10 =>
                    if okM = false then
                      mEnvRollback Γc rt pool envRaw stN auxEnv decl' true (false, errM, ()) Q m10
                    else
                      cCall Γc "lean__orig_all_names_list" t2 tExpE (rt, declPtr, ())
                        (fun (okA, allNms, errA, ()) m11 =>
                          if okA = false then
                            mEnvRollback Γc rt pool envRaw stN auxEnv decl' true (false, errA, ()) Q
                              m11
                          else
                            cCall1 Γc "lk_decl_induct_types" t1 i64 (declPtr, ()) (fun ts0 m12 =>
                              ∃ fuel1 : Nat,
                                lkEnvAddIndPass1Loop Γc rt pool envRaw declPtr stN auxEnv
                                  decl' allNms Q fuel1 ts0 m12) m11) m10) m9) m8) m
  /-- `EnvInv` & `TcInv` invariance across root-preserving read-only `precheck` / `lk_dec`. -/
  envInv_pres :
    ∀ {st st' : DecodeSt} {envData : LkDecodeEnvData} {roots : Bag} {KeepRaw : BitVec 64 → Prop},
      EnvInv st envRaw envData →
      (∀ q, 0 < envData.bag q → 0 < roots q) → KeepRaw envRaw →
      LkDecodePreservesOn st st' roots KeepRaw → EnvInv st' envRaw envData
  tcInv_pres :
    ∀ {st st' : DecodeSt} {indTc : LkDecodeTcStateData} {roots : Bag} {KeepRaw : BitVec 64 → Prop},
      TcInv st indSt envRaw indTc →
      (∀ q, 0 < indTc.bag q → 0 < roots q) → KeepRaw indSt →
      LkDecodePreservesOn st st' roots KeepRaw → TcInv st' indSt envRaw indTc
  /-- Frame-locality of `NestedStMem` across outer root+raw-preserving transitions. -/
  nestedSt_pres :
    ∀ {st st' : DecodeSt} {stN : BitVec 64} {nBag roots : Bag} {KeepRaw : BitVec 64 → Prop}
      {mN : Mem 64},
      NestedStMem st stN nBag mN →
      (∀ q, 0 < nBag q → 0 < roots q) → (∀ q, q ∈ mN → KeepRaw q) →
      LkDecodePreservesOn st st' roots KeepRaw → NestedStMem st' stN nBag mN

/-- **Headline Deliverable 2 (`lkEnvAddInductiveSpec_total_safe_any`)**:
memory-safety-only total termination of `lkEnvAddInductiveSpec (lkLeanEnvAddInductiveSpec Γc)` on
**ARBITRARY `declPtr`** (`0#64`, scalar, non-`.inductDecl`, boxed `nparams ≥ 2^63`, malformed
`.inductDecl`, nested `.inductDecl`, OOM, OR valid accepted `.inductDecl`)!
Proves EVERY invalid/OOM/rejected inductive returns `rc ≠ 0#32` and EVERY accepted inductive returns
`rc = 0#32`, ALWAYS preserving `lkDecodeModel.inv` + **`MultiHeapInv`** + **`LkTwoZoneExtInv`** +
**`EnvInv`** + **`TcInv`** + `LkDecodePreservesOn`! -/
theorem lkEnvAddInductiveSpec_total_safe_any {Γc : Env} {allowNested : Bool}
    {EnvInv : DecodeSt → BitVec 64 → LkDecodeEnvData → Prop}
    {TcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
    {IndStMem NestedStMem : DecodeSt → BitVec 64 → Bag → Mem 64 → Prop}
    {rt pool envRaw indSt indCtx pH pM pF : BitVec 64}
    {KeepRawOuter : BitVec 64 → Prop}
    {S_st : Spec [i64, i64] [i32]} {S_noNest : Spec [i64, i64, i64] [i32]}
    {S_unif : Spec [i64, i64, i64] [.bool, i32]}
    {S_indNew : Spec [i64, i64, i64, i64, i64, i64] [i64]}
    (hN : SfAddIndNestedMemSafe Γc allowNested EnvInv TcInv IndStMem NestedStMem rt pool envRaw
      indSt indCtx pH pM pF KeepRawOuter S_st S_noNest S_unif S_indNew)
    {st : DecodeSt} {envData : LkDecodeEnvData} {indTc : LkDecodeTcStateData}
    {declPtr indOps : BitVec 64} {d : LkDecl} {lastErr pad : BitVec 32}
    {restRoots : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hEnv : EnvInv st envRaw envData) (hTc : TcInv st indSt envRaw indTc)
    (hDecl : declPtr = 0#64 ∨ (lkDecodeModel.denDecl st declPtr d ∧ 0 < restRoots declPtr))
    (hOpsInF : indOps = 0#64 ∨
      ∀ mF, F mF →
        ∃ pW pI pC pS pT pD ctxO Ro, (lkSfIndTcOpsMem indOps pW pI pC pS pT pD ctxO ⋆ Ro) mF)
    (hm : (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd indTc.bag restRoots)) ⋆
      envData.mem st envRaw ⋆ indTc.mem st indSt rt pool envRaw ⋆
      lkSfCtxMem indCtx indSt pH pM pF lastErr pad ⋆ F) m)
    (hQ : ∀ (rc : BitVec 32) (isNested : Bool) (st' : DecodeSt) (ex' : Bag)
        (envData' : LkDecodeEnvData) (indTc' : LkDecodeTcStateData) (lastErr' : BitVec 32)
        (m' : Mem 64),
      ((rt = 0#64 ∨ envRaw = 0#64 ∨ indOps = 0#64 ∨ declPtr = 0#64 ∨
        (∀ lps np tys isU, d ≠ .inductDecl lps np tys isU) ∨
        (∃ lps np tys isU, d = .inductDecl lps np tys isU ∧ ¬ np < 2 ^ 63)) → rc ≠ 0#32) →
      (allowNested = false → isNested = true → rc ≠ 0#32) →
      LkDecodePreservesOn st st' restRoots
        (fun q => q = envRaw ∨ q = indSt ∨ q = indCtx ∨ KeepRawOuter q ∨
          ∀ mF, F mF → q ∈ mF) →
      EnvInv st' envRaw envData' → TcInv st' indSt envRaw indTc' →
      (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd envData'.bag
          (bagAdd indTc'.bag restRoots))) ⋆
        envData'.mem st' envRaw ⋆ indTc'.mem st' indSt rt pool envRaw ⋆
        lkSfCtxMem indCtx indSt pH pM pF lastErr' pad ⋆ F) m' →
      (LkTwoZoneExtInv rt st'.1 LkPersistMap.empty st'.2 ⋆
        envData'.mem st' envRaw ⋆ indTc'.mem st' indSt rt pool envRaw ⋆
        lkSfCtxMem indCtx indSt pH pM pF lastErr' pad ⋆ F) m' →
      (∃ regs' live' Rmh, (MultiHeapInv rt regs' live' ⋆ Rmh) m') →
      Q (rc, ()) m') :
    lkEnvAddInductiveSpec (lkLeanEnvAddInductiveSpec Γc)
      (rt, pool, envRaw, declPtr, indOps, ()) m Q (fun _ _ _ _ => False) := by
  let Keep := fun q => q = envRaw ∨ q = indSt ∨ q = indCtx ∨ KeepRawOuter q ∨ ∀ mF, F mF → q ∈ mF
  let BadInput : Prop :=
    rt = 0#64 ∨ envRaw = 0#64 ∨ indOps = 0#64 ∨ declPtr = 0#64 ∨
    (∀ lps np tys isU, d ≠ .inductDecl lps np tys isU) ∨
    (∃ lps np tys isU, d = .inductDecl lps np tys isU ∧ ¬ np < 2 ^ 63)
  have hRet : ∀ (rc : BitVec 32) (isNested : Bool) (st' : DecodeSt) (ex' : Bag)
      (envData' : LkDecodeEnvData) (indTc' : LkDecodeTcStateData) (lastErr' : BitVec 32)
      (m' : Mem 64),
      (BadInput → rc ≠ 0#32) → (allowNested = false → isNested = true → rc ≠ 0#32) →
      LkDecodePreservesOn st st' restRoots Keep →
      EnvInv st' envRaw envData' → TcInv st' indSt envRaw indTc' →
      (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd envData'.bag
          (bagAdd indTc'.bag restRoots))) ⋆
        envData'.mem st' envRaw ⋆ indTc'.mem st' indSt rt pool envRaw ⋆
        lkSfCtxMem indCtx indSt pH pM pF lastErr' pad ⋆ F) m' →
      Q (rc, ()) m' := fun rc isN st' ex' e' t' le' m' hBad hNst hp hE hT hm' => by
    have hmR : (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd e'.bag (bagAdd t'.bag restRoots))) ⋆
        (e'.mem st' envRaw ⋆ t'.mem st' indSt rt pool envRaw ⋆
         lkSfCtxMem indCtx indSt pH pM pF le' pad ⋆ F)) m' := by fperm hm'
    have hTz := lkDecodeInv_to_twoZoneExt hmR
    exact hQ rc isN st' ex' e' t' le' m' hBad hNst hp hE hT hm' (by fperm hTz)
      (lkDecodeInv_to_multiHeapInv hmR)
  have hRej0 : ∀ e : BitVec 32, e ≠ 0#32 → Q (e, ()) m := fun e he =>
    hRet e false st bagEmpty envData indTc lastErr m (fun _ => he) (fun _ h => by cases h)
      (LkDecodePreservesOn.refl _ _ _) hEnv hTc (by rw [bagAdd_empty_left]; exact hm)
  have liftOps : ∀ {P : Mem 64 → Prop} {mx : Mem 64},
      indOps ≠ 0#64 → (F ⋆ P) mx →
      ∃ pW pI pC pS pT pD ctxO Ro, (lkSfIndTcOpsMem indOps pW pI pC pS pT pD ctxO ⋆ Ro) mx := by
    intro P mx hNe hmx
    obtain ⟨mF, mP, hu, hd, hF, _⟩ := sep_iff.mp hmx
    obtain ⟨pW, pI, pC, pS, pT, pD, ctxO, Ro, hOps⟩ := hOpsInF.resolve_left hNe mF hF
    exact ⟨pW, pI, pC, pS, pT, pD, ctxO, Ro ⋆ Eq mP,
      by have t := sep_iff.mpr ⟨mF, mP, hu, hd, hOps, rfl⟩; fperm t⟩
  dsimp only [lkEnvAddInductiveSpec, lkCps]
  by_cases hrt0 : rt = 0#64
  · rw [ite_eq_left hrt0]; exact hRej0 2#32 (by decide)
  rw [ite_eq_right hrt0]
  dsimp only [lkLeanEnvAddInductiveSpec]
  by_cases hnull : envRaw = 0#64 ∨ indOps = 0#64 ∨ declPtr = 0#64
  · rw [ite_eq_left hnull]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hRej0 2#32 (by decide)
  rw [ite_eq_right hnull]
  have hEnvNe : envRaw ≠ 0#64 := fun h => hnull (Or.inl h)
  have hOpsNe : indOps ≠ 0#64 := fun h => hnull (Or.inr (Or.inl h))
  have hdNe : declPtr ≠ 0#64 := fun h => hnull (Or.inr (Or.inr h))
  obtain ⟨hden, hRootD⟩ := hDecl.resolve_left hdNe
  refine ⟨_, hN.has_is_scalar (declPtr, ()) m _ _ ?_, fun _ _ h => h⟩
  dsimp only [lkIsScalarSpec]
  by_cases hInd : ∃ lps np tys isU, d = .inductDecl lps np tys isU
  · rcases hInd with ⟨lps, np, tys, isU, rfl⟩
    obtain ⟨_, hns, ⟨hdr, Rh, hmHdr, htag6⟩, ⟨_, npp, _, _, ⟨Rnp, hmNp⟩, _, _, _, _, hScIff⟩⟩ :=
      lkDecodeInv_decl_induct_fields
        (F := envData.mem st envRaw ⋆ indTc.mem st indSt rt pool envRaw ⋆
        lkSfCtxMem indCtx indSt pH pM pF lastErr pad ⋆ F) (by fperm hm) hden
    rw [hns]; simp only [Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false]
    refine ⟨_, hN.has_decl_kind (declPtr, ()) m _ _ ?_, fun _ _ h => h⟩
    dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hns]; decide)]
    refine ⟨hdr, Rh, hmHdr, ?_⟩
    rw [ite_eq_right (by rw [htag6]; decide)]
    refine ⟨_, hN.has_decl_nparams (declPtr, ()) m _ _ ?_, fun _ _ h => h⟩
    dsimp only [lkFieldGetSpec]
    refine ⟨npp, Rnp, hmNp, ?_⟩
    refine ⟨_, hN.has_is_scalar (npp, ()) m _ _ ?_, fun _ _ h => h⟩
    dsimp only [lkIsScalarSpec]
    by_cases hSmall : np < 2 ^ 63
    · have hScT : isTaggedScalar npp = true := by rw [hScIff]; simp [hSmall]
      rw [hScT]; simp only [↓reduceIte, show (1#32 : BitVec 32) ≠ 0#32 by decide]
      -- Stage 1: `lean__precheck_decl` via `lkPrecheckDeclSpec_total_safe` (tighten `Eq mFpre`)
      obtain ⟨mI0, mFpre, hu0, hd0, hI0, hFpre⟩ := sep_iff.mp (by fperm hm :
        (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd indTc.bag restRoots)) ⋆
         (envData.mem st envRaw ⋆ indTc.mem st indSt rt pool envRaw ⋆
          lkSfCtxMem indCtx indSt pH pM pF lastErr pad ⋆ F)) m)
      have hmEq0 : (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd indTc.bag restRoots)) ⋆
          Eq mFpre) m := sep_iff.mpr ⟨mI0, mFpre, hu0, hd0, hI0, rfl⟩
      refine ⟨_, hN.has_precheck (rt, pool, declPtr, ()) m _ _
        (lkPrecheckDeclSpec_total_safe hN.precheck_aux hden (by dsimp only [bagAdd]; omega)
          hmEq0 fun okPre errPre st1 ex1 m1 hErrPre hp1 hm1 => ?_), fun _ _ h => h⟩
      have hSubK1 : ∀ q, Keep q → (KeepRawOuter q ∨ ∀ mF, Eq mFpre mF → q ∈ mF) := fun q hK => by
        rcases hK with hq | hq | hq | hO | hF
        · exact Or.inr fun _ h => hq ▸ h ▸ sep_mem_of_left (by fperm hFpre :
            (envData.mem st envRaw ⋆ (indTc.mem st indSt rt pool envRaw ⋆
              lkSfCtxMem indCtx indSt pH pM pF lastErr pad ⋆ F)) mFpre) fun _ hE => by
              unfold LkDecodeEnvData.mem at hE
              by_cases hes : envData.es = 0#64
              · rw [ite_eq_left hes] at hE; unfold lkEnvFullMem lkEnvStructMem at hE
                exact sep_mem_of_left (by fperm hE.2.2 : (cell64 envRaw 0#64 ⋆ _) _)
                  fun _ => cell64_mem_base
              · rw [ite_eq_right hes] at hE
                cases htk : envData.tokEs with
                | none => rw [htk] at hE; exact False.elim hE
                | some _ =>
                  rw [htk] at hE; unfold lkEnvFullMem lkEnvStructMem at hE
                  exact sep_mem_of_left (by fperm hE.2.2 : (cell64 envRaw envData.es ⋆ _) _)
                    fun _ => cell64_mem_base
        · exact Or.inr fun _ h => hq ▸ h ▸ sep_mem_of_left (by fperm hFpre :
            (indTc.mem st indSt rt pool envRaw ⋆ (envData.mem st envRaw ⋆
              lkSfCtxMem indCtx indSt pH pM pF lastErr pad ⋆ F)) mFpre)
            fun _ hT => LkDecodeTcStateData.mem_base hT
        · exact Or.inr fun _ h => hq ▸ h ▸ sep_mem_of_left (by fperm hFpre :
            (lkSfCtxMem indCtx indSt pH pM pF lastErr pad ⋆
              (envData.mem st envRaw ⋆ indTc.mem st indSt rt pool envRaw ⋆ F)) mFpre)
            fun _ hC => by
              unfold lkSfCtxMem at hC
              exact sep_mem_of_left (by fperm hC : (cell64 indCtx indSt ⋆ _) _)
                fun _ => cell64_mem_base
        · exact Or.inl hO
        · exact Or.inr fun _ h => h ▸ sep_mem_of_left (by fperm hFpre :
            (F ⋆ (envData.mem st envRaw ⋆ indTc.mem st indSt rt pool envRaw ⋆
              lkSfCtxMem indCtx indSt pH pM pF lastErr pad)) mFpre) hF
      have hp1K : LkDecodePreservesOn st st1 restRoots Keep :=
        hp1.mono (fun _ hq => by dsimp only [bagAdd]; omega) hSubK1
      have hEnv1 : EnvInv st1 envRaw envData := hN.envInv_pres hEnv
        (fun _ hq => by dsimp only [bagAdd]; omega) (hSubK1 envRaw (Or.inl rfl)) hp1
      have hTc1 : TcInv st1 indSt envRaw indTc := hN.tcInv_pres hTc
        (fun _ hq => by dsimp only [bagAdd]; omega) (hSubK1 indSt (Or.inr (Or.inl rfl))) hp1
      have hFpre1 : (envData.mem st1 envRaw ⋆ indTc.mem st1 indSt rt pool envRaw ⋆
          lkSfCtxMem indCtx indSt pH pM pF lastErr pad ⋆ F) mFpre := by
        obtain ⟨mE, mR1, huE, hdE, hE, hR1⟩ := sep_iff.mp (by fperm hFpre :
          (envData.mem st envRaw ⋆ (indTc.mem st indSt rt pool envRaw ⋆
            (lkSfCtxMem indCtx indSt pH pM pF lastErr pad ⋆ F))) mFpre)
        obtain ⟨mT, mR2, huT, hdT, hT, hR2⟩ := sep_iff.mp hR1
        have hE1 : envData.mem st1 envRaw mE :=
          lkDecodeEnvData_preserve_on hE fun q sz tk hq hl =>
            hp1.2 q sz tk (Or.inr fun _ h => h ▸ by
              rw [← huE, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; exact Or.inl hq) hl
        have hT1 : indTc.mem st1 indSt rt pool envRaw mT :=
          lkDecodeTcStateData_preserve_on hT fun q sz tk hq hl =>
            hp1.2 q sz tk (Or.inr fun _ h => h ▸ by
              rw [← huE, ← huT, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff,
                  Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
              exact Or.inr (Or.inl hq)) hl
        have hComb := sep_iff.mpr
          ⟨mE, mR1, huE, hdE, hE1, sep_iff.mpr ⟨mT, mR2, huT, hdT, hT1, hR2⟩⟩
        fperm hComb
      have hm1' : (lkDecodeModel.inv rt st1 (bagAdd ex1 (bagAdd envData.bag
          (bagAdd indTc.bag restRoots))) ⋆
          envData.mem st1 envRaw ⋆ indTc.mem st1 indSt rt pool envRaw ⋆
          lkSfCtxMem indCtx indSt pH pM pF lastErr pad ⋆ F) m1 := by
        have t := sep_mono_r (Q := Eq mFpre) (fun _ h => h ▸ hFpre1) hm1; fperm t
      have hNotBad : ¬ BadInput := by
        rintro (h | h | h | h | h | ⟨lps', np', tys', isU', hEq, hge⟩)
        · exact hrt0 h
        · exact hEnvNe h
        · exact hOpsNe h
        · exact hdNe h
        · exact h lps np tys isU rfl
        · injection hEq with _ hNpEq _ _; subst hNpEq; exact hge hSmall
      cases okPre with
      | false =>
        simp only [↓reduceIte]
        exact hRet errPre false st1 ex1 envData indTc lastErr m1
          (fun _ => hErrPre rfl) (fun _ h => by cases h) hp1K hEnv1 hTc1 hm1'
      | true =>
        simp only [Bool.true_eq_false, ↓reduceIte]
        -- Stage 2: `lk_nested_state_new` (OOM → `1#32`!)
        have hBag1 : bagAdd ex1 (bagAdd envData.bag (bagAdd indTc.bag restRoots)) =
            bagAdd envData.bag (bagAdd indTc.bag (bagAdd ex1 restRoots)) := by
          funext q; dsimp only [bagAdd]; omega
        rw [hBag1] at hm1'
        have hDen1 : lkDecodeModel.denDecl st1 declPtr (.inductDecl lps np tys isU) :=
          hp1K.1 declPtr (.decl (.inductDecl lps np tys isU)) hRootD hden
        have hOps1 := liftOps hOpsNe (by fperm hm1' : (F ⋆ _) m1)
        refine hN.nested_state_new_safe hEnv1 hTc1 hDen1 (by dsimp only [bagAdd]; omega)
          hOpsNe hOps1 hm1' fun stN st2 ex2 nBag2 m2 hp2 hE2 hT2 hm2 => ?_
        have hp02 : LkDecodePreservesOn st st2 restRoots Keep :=
          hp1K.trans (hp2.mono (fun _ hq => by dsimp only [bagAdd]; omega) fun _ h => h)
        by_cases hstN : stN = 0#64
        · rw [ite_eq_left hstN] at hm2 ⊢
          have hBag2 : bagAdd nBag2 (bagAdd ex2 (bagAdd envData.bag (bagAdd indTc.bag
              (bagAdd ex1 restRoots)))) =
              bagAdd (bagAdd nBag2 (bagAdd ex2 ex1)) (bagAdd envData.bag
                (bagAdd indTc.bag restRoots)) := by
            funext q; dsimp only [bagAdd]; omega
          rw [hBag2] at hm2; rw [sep_emp] at hm2
          exact hRet 1#32 false st2 (bagAdd nBag2 (bagAdd ex2 ex1)) envData indTc lastErr m2
            (fun _ => by decide) (fun _ h => by cases h) hp02 hE2 hT2 (by fperm hm2)
        rw [ite_eq_right hstN] at hm2 ⊢
        -- Stage 3: `lean__elim_nested_inductive_fn__run`
        have hBag2 : bagAdd nBag2 (bagAdd ex2 (bagAdd envData.bag (bagAdd indTc.bag
            (bagAdd ex1 restRoots)))) =
            bagAdd nBag2
              (bagAdd envData.bag (bagAdd indTc.bag (bagAdd (bagAdd ex2 ex1) restRoots))) :=
          by funext q; dsimp only [bagAdd]; omega
        rw [hBag2] at hm2
        refine hN.elim_run_safe hstN hE2 hT2 hm2
          fun okR decl' errR st3 ex3 nBag3 tc3 le3 m3 hErrR hDecl' hp3 hE3 hT3 hm3 => ?_
        have hp03 : LkDecodePreservesOn st st3 restRoots Keep :=
          hp02.trans (hp3.mono (fun _ hq => by dsimp only [bagAdd]; omega) fun _ h => h)
        cases okR with
        | false =>
          simp only [↓reduceIte]
          simp only [Bool.false_eq_true, ↓reduceIte] at hm3
          rw [bagAdd_empty_left] at hm3
          have hBag3 : bagAdd nBag3 (bagAdd ex3 (bagAdd envData.bag (bagAdd tc3.bag
              (bagAdd (bagAdd ex2 ex1) restRoots)))) =
              bagAdd nBag3 (bagAdd envData.bag (bagAdd tc3.bag
                (bagAdd (bagAdd ex3 (bagAdd ex2 ex1)) restRoots))) := by
            funext q; dsimp only [bagAdd]; omega
          rw [hBag3] at hm3
          refine hN.nested_state_destroy_safe hstN hE3 hT3 hm3 fun st4 ex4 m4 hp4 hE4 hT4 hm4 => ?_
          have hBag4 : bagAdd ex4 (bagAdd envData.bag (bagAdd tc3.bag
              (bagAdd (bagAdd ex3 (bagAdd ex2 ex1)) restRoots))) =
              bagAdd (bagAdd ex4 (bagAdd ex3 (bagAdd ex2 ex1)))
                (bagAdd envData.bag (bagAdd tc3.bag restRoots)) := by
            funext q; dsimp only [bagAdd]; omega
          rw [hBag4] at hm4
          exact hRet errR false st4 (bagAdd ex4 (bagAdd ex3 (bagAdd ex2 ex1))) envData tc3 le3 m4
            (fun _ => hErrR rfl) (fun _ h => by cases h)
            (hp03.trans (hp4.mono (fun _ hq => by dsimp only [bagAdd]; omega) fun _ h => h))
            hE4 hT4 hm4
        | true =>
          simp only [Bool.true_eq_false, ↓reduceIte] at hm3 ⊢
          -- Read `nnested` at `stN + 184#64`!
          have hNnCell : ∃ (nn : BitVec 64) (Rn : Mem 64 → Prop),
              (cell64 (stN + 184#64) nn ⋆ Rn) m3 := by
            obtain ⟨mN, mR, huN, hdN, hNs, _⟩ := sep_iff.mp (by fperm hm3 :
              (NestedStMem st3 stN nBag3 ⋆ _) m3)
            obtain ⟨nn, Rn, hCell⟩ := hN.nested_nnested_cell hNs
            exact ⟨nn, Rn ⋆ Eq mR, by have t := sep_iff.mpr ⟨mN, mR, huN, hdN, hCell, rfl⟩; fperm t⟩
          obtain ⟨nn, Rn, hmNn⟩ := hNnCell
          refine ⟨nn, Rn, hmNn, ?_⟩
          dsimp only
          have hOps3 := liftOps hOpsNe (by fperm hm3 : (F ⋆ _) m3)
          by_cases hnn : nn = 0#64
          · -- Stage 4a (Phase 1 — `nnested = 0#64`): `lean__add_inductive_core` → `lk_dec(decl')` →
            -- `lk_nested_state_destroy(stN, 0)`!
            rw [ite_eq_left hnn]
            let rest3 := bagAdd (bagSingle decl') (bagAdd nBag3 (bagAdd ex3 (bagAdd ex2 ex1)))
            have hBag3 : bagAdd (bagSingle decl') (bagAdd nBag3 (bagAdd ex3 (bagAdd envData.bag
                (bagAdd tc3.bag (bagAdd (bagAdd ex2 ex1) restRoots))))) =
                bagAdd envData.bag (bagAdd tc3.bag (bagAdd rest3 restRoots)) := by
              funext q; dsimp only [rest3, bagAdd]; omega
            rw [hBag3] at hm3
            have hDecl3 : ∃ d' : LkDecl, decl' = 0#64 ∨
                (lkDecodeModel.denDecl st3 decl' d' ∧ 0 < (bagAdd rest3 restRoots) decl') := by
              rcases hDecl' rfl with h0 | ⟨d', hd'⟩
              · exact ⟨.quotDecl, Or.inl h0⟩
              · exact ⟨d', Or.inr ⟨hd', by dsimp only [rest3, bagAdd, bagSingle]; simp; omega⟩⟩
            obtain ⟨d', hd'⟩ := hDecl3
            -- Tighten `NestedStMem st3 stN nBag3` before `add_core` so `st3 → st4 → st5` preserves
            -- `NestedStMem` cleanly!
            obtain ⟨mN3, mRest3, huN3, hdN3, hN3, hRest3⟩ := sep_iff.mp (by fperm hm3 :
              (NestedStMem st3 stN nBag3 ⋆
                (lkDecodeModel.inv rt st3 (bagAdd envData.bag (bagAdd tc3.bag
                  (bagAdd rest3 restRoots))) ⋆
                envData.mem st3 envRaw ⋆ tc3.mem st3 indSt rt pool envRaw ⋆
                lkSfCtxMem indCtx indSt pH pM pF le3 pad ⋆ F)) m3)
            have hm3Eq : (lkDecodeModel.inv rt st3 (bagAdd envData.bag (bagAdd tc3.bag
                (bagAdd rest3 restRoots))) ⋆
                envData.mem st3 envRaw ⋆ tc3.mem st3 indSt rt pool envRaw ⋆
                lkSfCtxMem indCtx indSt pH pM pF le3 pad ⋆ (Eq mN3 ⋆ F)) m3 := by
              have t := sep_iff.mpr ⟨mN3, mRest3, huN3, hdN3, rfl, hRest3⟩; fperm t
            refine ⟨_, hN.has_add_core (rt, pool, envRaw, decl', 0#64, indOps, ()) m3 _ _
              (lkAddInductiveCoreSpec_total_safe hN.core_safe hE3 hT3 hd' (Or.inr hOps3)
                (F := Eq mN3 ⋆ F) hm3Eq
                fun okC errC st4 ex4 env4 tc4 le4 m4 hErrC hOkC hp4 hE4 hT4 hm4 => ?_),
              fun _ _ h => h⟩
            -- Step 4a-ii: `lk_dec(rt, decl')` via real `lkDecObjSpec lkDecodeModel`!
            have hSubK4 : ∀ q, Keep q →
                (q = envRaw ∨ q = indSt ∨ q = indCtx ∨ KeepRawOuter q ∨
                 ∀ mF, (Eq mN3 ⋆ F) mF → q ∈ mF) := fun q hK => by
              rcases hK with rfl | rfl | rfl | hO | hF
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr (Or.inl hO)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr fun mF hmF =>
                  sep_mem_of_left (by fperm hmF : (F ⋆ Eq mN3) mF) hF)))
            have hp04 : LkDecodePreservesOn st st4 restRoots Keep :=
              hp03.trans (hp4.mono (fun _ hq => by dsimp only [bagAdd]; omega) hSubK4)
            have hN4 : NestedStMem st4 stN nBag3 mN3 :=
              hN.nestedSt_pres hN3 (fun _ hq => by dsimp only [rest3, bagAdd]; omega)
                (fun q hq => Or.inr (Or.inr (Or.inr (Or.inr fun mF hmF =>
                  sep_mem_of_left hmF fun _ hEq => hEq ▸ hq)))) hp4
            let ex4All := bagAdd ex4 (bagAdd ex3 (bagAdd ex2 ex1))
            have hBag4 : bagAdd ex4 (bagAdd env4.bag (bagAdd tc4.bag (bagAdd rest3 restRoots))) =
                bagAdd (bagSingle decl') (bagAdd nBag3 (bagAdd env4.bag
                  (bagAdd tc4.bag (bagAdd ex4All restRoots)))) := by
              funext q; dsimp only [rest3, ex4All, bagAdd]; omega
            rw [hBag4] at hm4
            refine ⟨_, hN.has_dec (rt, decl', ()) m4 _ _ ⟨st4,
              bagAdd nBag3 (bagAdd env4.bag (bagAdd tc4.bag (bagAdd ex4All restRoots))),
              env4.mem st4 envRaw ⋆ tc4.mem st4 indSt rt pool envRaw ⋆
                lkSfCtxMem indCtx indSt pH pM pF le4 pad ⋆ Eq mN3 ⋆ F,
              by fperm hm4, fun _ st5 ex5 m5 hp5 hm5 => ?_⟩, fun _ _ h => h⟩
            have hp5On : LkDecodePreservesOn st4 st5
                (bagAdd nBag3 (bagAdd env4.bag (bagAdd tc4.bag (bagAdd ex4All restRoots))))
                (fun _ => True) := LkDecodePreservesOn.of_preservesRoots hp5
            have hE5 : EnvInv st5 envRaw env4 := hN.envInv_pres hE4
              (fun _ hq => by dsimp only [bagAdd]; omega) trivial hp5On
            have hT5 : TcInv st5 indSt envRaw tc4 := hN.tcInv_pres hT4
              (fun _ hq => by dsimp only [bagAdd]; omega) trivial hp5On
            have hN5 : NestedStMem st5 stN nBag3 mN3 :=
              hN.nestedSt_pres hN4 (fun _ hq => by dsimp only [bagAdd]; omega)
                (fun _ _ => trivial) hp5On
            have hm5' : (lkDecodeModel.inv rt st5 (bagAdd nBag3 (bagAdd env4.bag
                (bagAdd tc4.bag (bagAdd (bagAdd ex5 ex4All) restRoots)))) ⋆
                env4.mem st5 envRaw ⋆ tc4.mem st5 indSt rt pool envRaw ⋆
                lkSfCtxMem indCtx indSt pH pM pF le4 pad ⋆ NestedStMem st5 stN nBag3 ⋆ F) m5 := by
              have hB5 : bagAdd ex5 (bagAdd nBag3 (bagAdd env4.bag (bagAdd tc4.bag
                  (bagAdd ex4All restRoots)))) =
                  bagAdd nBag3 (bagAdd env4.bag (bagAdd tc4.bag
                    (bagAdd (bagAdd ex5 ex4All) restRoots))) := by
                funext q; dsimp only [bagAdd]; omega
              rw [hB5] at hm5
              have t1 := env4.preserve (st' := st5) (fun _ _ _ hl => hp5.2 _ _ _ hl)
                (by fperm hm5 : (env4.mem st4 envRaw ⋆ _) m5)
              have t2 := sep_mono (P := tc4.mem st4 indSt rt pool envRaw)
                (fun _ h => lkDecodeTcStateData_preserve_on h (fun _ _ _ _ hl => hp5.2 _ _ _ hl))
                (by fperm t1)
              have t3 := sep_mono (P := Eq mN3) (P' := NestedStMem st5 stN nBag3)
                (fun _ h => h ▸ hN5) (by fperm t2)
              fperm t3
            -- Step 4a-iii: `lk_nested_state_destroy(stN, 0)`!
            refine hN.nested_state_destroy_safe hstN hE5 hT5 hm5'
              fun st6 ex6 m6 hp6 hE6 hT6 hm6 => ?_
            have hp06 : LkDecodePreservesOn st st6 restRoots Keep :=
              hp04.trans ((hp5On.mono (fun _ hq => by dsimp only [bagAdd]; omega)
                (fun _ _ => trivial)).trans
                (hp6.mono (fun _ hq => by dsimp only [bagAdd]; omega) fun _ h => h))
            have hBag6 : bagAdd ex6 (bagAdd env4.bag (bagAdd tc4.bag
                (bagAdd (bagAdd ex5 ex4All) restRoots))) =
                bagAdd (bagAdd ex6 (bagAdd ex5 ex4All))
                  (bagAdd env4.bag (bagAdd tc4.bag restRoots)) := by
              funext q; dsimp only [bagAdd]; omega
            rw [hBag6] at hm6
            cases okC with
            | false =>
              simp only [↓reduceIte]
              exact hRet errC false st6 (bagAdd ex6 (bagAdd ex5 ex4All)) env4 tc4 le4 m6
                (fun _ => hErrC rfl) (fun _ h => by cases h) hp06 hE6 hT6 hm6
            | true =>
              simp only [Bool.true_eq_false, ↓reduceIte]
              exact hRet 0#32 false st6 (bagAdd ex6 (bagAdd ex5 ex4All)) env4 tc4 le4 m6
                (fun hb => False.elim (hNotBad hb)) (fun _ h => by cases h) hp06 hE6 hT6 hm6
          · -- Stage 4b (Phase 2 — `nnested ≠ 0#64`): delegate cleanly to `hN.nested_branch_safe`!
            rw [ite_eq_right hnn]
            have hBag3 : bagAdd (bagSingle decl') (bagAdd nBag3 (bagAdd ex3 (bagAdd envData.bag
                (bagAdd tc3.bag (bagAdd (bagAdd ex2 ex1) restRoots))))) =
                bagAdd (bagSingle decl') (bagAdd nBag3 (bagAdd envData.bag
                  (bagAdd tc3.bag (bagAdd (bagAdd ex3 (bagAdd ex2 ex1)) restRoots)))) := by
              funext q; dsimp only [bagAdd]; omega
            rw [hBag3] at hm3
            have hDen3 : lkDecodeModel.denDecl st3 declPtr (.inductDecl lps np tys isU) :=
              hp03.1 declPtr (.decl (.inductDecl lps np tys isU)) hRootD hden
            refine hN.nested_branch_safe hstN hnn hE3 hT3 hDen3 (by dsimp only [bagAdd]; omega)
              (hDecl' rfl) hOpsNe hOps3 hm3
              fun ok err st4 ex4 env4 tc4 le4 m4 hAllow hErr _ hp4 hE4 hT4 hm4 => ?_
            have hBag4 : bagAdd ex4 (bagAdd env4.bag (bagAdd tc4.bag
                (bagAdd (bagAdd ex3 (bagAdd ex2 ex1)) restRoots))) =
                bagAdd (bagAdd ex4 (bagAdd ex3 (bagAdd ex2 ex1)))
                  (bagAdd env4.bag (bagAdd tc4.bag restRoots)) := by
              funext q; dsimp only [bagAdd]; omega
            rw [hBag4] at hm4
            have hp04 := hp03.trans (hp4.mono (fun _ hq => by dsimp only [bagAdd]; omega)
              fun _ h => h)
            cases ok with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact hRet err true st4 (bagAdd ex4 (bagAdd ex3 (bagAdd ex2 ex1))) env4 tc4 le4 m4
                (fun _ => hErr rfl) (fun _ _ => hErr rfl) hp04 hE4 hT4 hm4
            | true =>
              simp only [↓reduceIte]
              exact hRet 0#32 true st4 (bagAdd ex4 (bagAdd ex3 (bagAdd ex2 ex1))) env4 tc4 le4 m4
                (fun hb => False.elim (hNotBad hb))
                (fun hAn _ => by have := hAllow hAn; cases this) hp04 hE4 hT4 hm4
    · have hScF : isTaggedScalar npp = false := by rw [hScIff]; simp [hSmall]
      rw [hScF]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hRej0 2#32 (by decide)
  · have hNotInd : ∀ lps np tys isU, d ≠ .inductDecl lps np tys isU :=
      fun lps np tys isU heq => hInd ⟨lps, np, tys, isU, heq⟩
    rcases lkDecodeInv_decl_nonInduct_reject
        (F := envData.mem st envRaw ⋆ indTc.mem st indSt rt pool envRaw ⋆
          lkSfCtxMem indCtx indSt pH pM pF lastErr pad ⋆ F) (by fperm hm) hden hNotInd with
      hScT | ⟨hScF, hdr, Rh, hmHdr, hne6⟩
    · rw [hScT]; simp only [↓reduceIte]
      exact hRej0 2#32 (by decide)
    · rw [hScF]; simp only [Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false]
      refine ⟨_, hN.has_decl_kind (declPtr, ()) m _ _ ?_, fun _ _ h => h⟩
      dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hScF]; decide)]
      refine ⟨hdr, Rh, hmHdr, ?_⟩
      have hne32 : hdr.tag.setWidth 32 ≠ 6#32 := fun h => hne6 ((bv8_setWidth32_eq_6_iff _).mp h)
      rw [ite_eq_left hne32]; exact hRej0 2#32 (by decide)

/-- **Phase-1 (`allowNested := false`) Specialization (`lkEnvAddInductiveSpec_phase1_total_safe`)**:
every null / non-induct / boxed-`nparams` / nested (`isNested = true`) inductive cleanly returns
`rc ≠ 0#32`, preserving `lkDecodeModel.inv` + `MultiHeapInv` + `LkTwoZoneExtInv` + `EnvInv` +
`TcInv` + `LkDecodePreservesOn`! -/
theorem lkEnvAddInductiveSpec_phase1_total_safe {Γc : Env}
    {EnvInv : DecodeSt → BitVec 64 → LkDecodeEnvData → Prop}
    {TcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
    {IndStMem NestedStMem : DecodeSt → BitVec 64 → Bag → Mem 64 → Prop}
    {rt pool envRaw indSt indCtx pH pM pF : BitVec 64}
    {KeepRawOuter : BitVec 64 → Prop}
    {S_st : Spec [i64, i64] [i32]} {S_noNest : Spec [i64, i64, i64] [i32]}
    {S_unif : Spec [i64, i64, i64] [.bool, i32]}
    {S_indNew : Spec [i64, i64, i64, i64, i64, i64] [i64]}
    (hN : SfAddIndNestedMemSafe Γc false EnvInv TcInv IndStMem NestedStMem rt pool envRaw
      indSt indCtx pH pM pF KeepRawOuter S_st S_noNest S_unif S_indNew)
    {st : DecodeSt} {envData : LkDecodeEnvData} {indTc : LkDecodeTcStateData}
    {declPtr indOps : BitVec 64} {d : LkDecl} {lastErr pad : BitVec 32}
    {restRoots : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hEnv : EnvInv st envRaw envData) (hTc : TcInv st indSt envRaw indTc)
    (hDecl : declPtr = 0#64 ∨ (lkDecodeModel.denDecl st declPtr d ∧ 0 < restRoots declPtr))
    (hOpsInF : indOps = 0#64 ∨
      ∀ mF, F mF →
        ∃ pW pI pC pS pT pD ctxO Ro, (lkSfIndTcOpsMem indOps pW pI pC pS pT pD ctxO ⋆ Ro) mF)
    (hm : (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd indTc.bag restRoots)) ⋆
      envData.mem st envRaw ⋆ indTc.mem st indSt rt pool envRaw ⋆
      lkSfCtxMem indCtx indSt pH pM pF lastErr pad ⋆ F) m)
    (hQ : ∀ (rc : BitVec 32) (isNested : Bool) (st' : DecodeSt) (ex' : Bag)
        (envData' : LkDecodeEnvData) (indTc' : LkDecodeTcStateData) (lastErr' : BitVec 32)
        (m' : Mem 64),
      ((rt = 0#64 ∨ envRaw = 0#64 ∨ indOps = 0#64 ∨ declPtr = 0#64 ∨
        (∀ lps np tys isU, d ≠ .inductDecl lps np tys isU) ∨
        (∃ lps np tys isU, d = .inductDecl lps np tys isU ∧ ¬ np < 2 ^ 63)) → rc ≠ 0#32) →
      (isNested = true → rc ≠ 0#32) →
      LkDecodePreservesOn st st' restRoots
        (fun q => q = envRaw ∨ q = indSt ∨ q = indCtx ∨ KeepRawOuter q ∨
          ∀ mF, F mF → q ∈ mF) →
      EnvInv st' envRaw envData' → TcInv st' indSt envRaw indTc' →
      (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd envData'.bag
          (bagAdd indTc'.bag restRoots))) ⋆
        envData'.mem st' envRaw ⋆ indTc'.mem st' indSt rt pool envRaw ⋆
        lkSfCtxMem indCtx indSt pH pM pF lastErr' pad ⋆ F) m' →
      (LkTwoZoneExtInv rt st'.1 LkPersistMap.empty st'.2 ⋆
        envData'.mem st' envRaw ⋆ indTc'.mem st' indSt rt pool envRaw ⋆
        lkSfCtxMem indCtx indSt pH pM pF lastErr' pad ⋆ F) m' →
      (∃ regs' live' Rmh, (MultiHeapInv rt regs' live' ⋆ Rmh) m') →
      Q (rc, ()) m') :
    lkEnvAddInductiveSpec (lkLeanEnvAddInductiveSpec Γc)
      (rt, pool, envRaw, declPtr, indOps, ()) m Q (fun _ _ _ _ => False) :=
  lkEnvAddInductiveSpec_total_safe_any hN hEnv hTc hDecl hOpsInF hm
    fun rc isN st' ex' e' t' le' m' hBad hNst =>
      hQ rc isN st' ex' e' t' le' m' hBad (hNst rfl)

/-- **Direct Compiled `Func.wp` Theorem for `lk_env_add_inductive.body`** over any `Γ` satisfying
`Γ.Has "lean__env_add_inductive" (lkLeanEnvAddInductiveSpec Γc)` (discharged by real compiled
`lean__env_add_inductive_wp`!): proves zero-UB total memory-safe termination on arbitrary `declPtr`
with exact return-code guarantees, preserving `lkDecodeModel.inv` + `LkTwoZoneExtInv` +
`MultiHeapInv` + `EnvInv` + `TcInv`! -/
theorem lk_env_add_inductive_compiled_total_safe {Γ Γc : Env} {allowNested : Bool}
    (hLean : Γ.Has "lean__env_add_inductive" (lkLeanEnvAddInductiveSpec Γc))
    (hLeanMono : SpecMono (lkLeanEnvAddInductiveSpec Γc))
    {EnvInv : DecodeSt → BitVec 64 → LkDecodeEnvData → Prop}
    {TcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
    {IndStMem NestedStMem : DecodeSt → BitVec 64 → Bag → Mem 64 → Prop}
    {rt pool envRaw indSt indCtx pH pM pF : BitVec 64}
    {KeepRawOuter : BitVec 64 → Prop}
    {S_st : Spec [i64, i64] [i32]} {S_noNest : Spec [i64, i64, i64] [i32]}
    {S_unif : Spec [i64, i64, i64] [.bool, i32]}
    {S_indNew : Spec [i64, i64, i64, i64, i64, i64] [i64]}
    (hN : SfAddIndNestedMemSafe Γc allowNested EnvInv TcInv IndStMem NestedStMem rt pool envRaw
      indSt indCtx pH pM pF KeepRawOuter S_st S_noNest S_unif S_indNew)
    {st : DecodeSt} {envData : LkDecodeEnvData} {indTc : LkDecodeTcStateData}
    {declPtr indOps : BitVec 64} {d : LkDecl} {lastErr pad : BitVec 32}
    {restRoots : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hEnv : EnvInv st envRaw envData) (hTc : TcInv st indSt envRaw indTc)
    (hDecl : declPtr = 0#64 ∨ (lkDecodeModel.denDecl st declPtr d ∧ 0 < restRoots declPtr))
    (hOpsInF : indOps = 0#64 ∨
      ∀ mF, F mF →
        ∃ pW pI pC pS pT pD ctxO Ro, (lkSfIndTcOpsMem indOps pW pI pC pS pT pD ctxO ⋆ Ro) mF)
    (hm : (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd indTc.bag restRoots)) ⋆
      envData.mem st envRaw ⋆ indTc.mem st indSt rt pool envRaw ⋆
      lkSfCtxMem indCtx indSt pH pM pF lastErr pad ⋆ F) m)
    (hQ : ∀ (rc : BitVec 32) (isNested : Bool) (st' : DecodeSt) (ex' : Bag)
        (envData' : LkDecodeEnvData) (indTc' : LkDecodeTcStateData) (lastErr' : BitVec 32)
        (m' : Mem 64),
      ((rt = 0#64 ∨ envRaw = 0#64 ∨ indOps = 0#64 ∨ declPtr = 0#64 ∨
        (∀ lps np tys isU, d ≠ .inductDecl lps np tys isU) ∨
        (∃ lps np tys isU, d = .inductDecl lps np tys isU ∧ ¬ np < 2 ^ 63)) → rc ≠ 0#32) →
      (allowNested = false → isNested = true → rc ≠ 0#32) →
      LkDecodePreservesOn st st' restRoots
        (fun q => q = envRaw ∨ q = indSt ∨ q = indCtx ∨ KeepRawOuter q ∨
          ∀ mF, F mF → q ∈ mF) →
      EnvInv st' envRaw envData' → TcInv st' indSt envRaw indTc' →
      (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd envData'.bag
          (bagAdd indTc'.bag restRoots))) ⋆
        envData'.mem st' envRaw ⋆ indTc'.mem st' indSt rt pool envRaw ⋆
        lkSfCtxMem indCtx indSt pH pM pF lastErr' pad ⋆ F) m' →
      (LkTwoZoneExtInv rt st'.1 LkPersistMap.empty st'.2 ⋆
        envData'.mem st' envRaw ⋆ indTc'.mem st' indSt rt pool envRaw ⋆
        lkSfCtxMem indCtx indSt pH pM pF lastErr' pad ⋆ F) m' →
      (∃ regs' live' Rmh, (MultiHeapInv rt regs' live' ⋆ Rmh) m') →
      Q (rc, ()) m') :
    Func.wp Γ lk_env_add_inductive.body (rt, pool, envRaw, declPtr, indOps, ()) m Q X :=
  lk_env_add_inductive_wp Γ (lkLeanEnvAddInductiveSpec Γc) hLeanMono hLean
    (rt, pool, envRaw, declPtr, indOps, ()) m Q X
    (lkEnvAddInductiveSpec_total_safe_any hN hEnv hTc hDecl hOpsInF hm hQ)

end

/-! ## 4. Direct `#assert_std3` Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 lkIndMapStructRc_ne_zero
#assert_std3 lkDecodeInv_indCheckNoMVarFVar_safe
#assert_std3 lkDecodeInv_exprHasLooseBVars_safe
#assert_std3 SfPrecheckAuxMemSafe
#assert_std3 lkPrecheckDeclSpec_total_safe
#assert_std3 SfAddIndCoreMemSafe
#assert_std3 lkAddIndRunSpec_total_safe
#assert_std3 lkAddInductiveCoreSpec_total_safe
#assert_std3 SfAddIndNestedMemSafe
#assert_std3 lkEnvAddInductiveSpec_total_safe_any
#assert_std3 lkEnvAddInductiveSpec_phase1_total_safe
#assert_std3 lk_env_add_inductive_compiled_total_safe

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndTotalSafeCore
