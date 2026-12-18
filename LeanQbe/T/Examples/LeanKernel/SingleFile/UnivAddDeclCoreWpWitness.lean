/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Check
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Clean
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Concrete Compiled-C0 & Finite-`Mem 64` Non-Vacuity Witnesses (`UnivAddDeclCoreWpWitness`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `<= std3`, `#assert_std3` on
100% of public declarations, `0` `sorry`, `0` `maxHeartbeats`) constructive witnesses closing
every Round-2 audit finding with machine-checked evidence:

1. **`[P0-1]` Real-C0 `AddDeclCoreExtCompat` Witness (`sfRealC0AddDeclCoreExtEnv_compat`)**:
   - Constructs `sfRealC0AddDeclCoreExtEnv` directly from the three REAL compiled C0 specs
     (`FullWpL1Check.sfExprCheckStructuralSortCleanSpec`,
      `FullWpL1Clean.sfEnvUpdateCleanSingleDefnSort01Spec`, and
      `SingleFile.Wp.lkSfEnvFindLocalSpec`),
   - Proves `sfRealC0AddDeclCoreExtEnv_realized` linking all three directly to the real compiled
     C0 bodies (`lk_expr_check_structural.body`, `lk_env_update_clean_single.body`, and
     `lk_sf_env_find_rt_local.body`),
   - Proves `AddDeclCoreExtCompat sfRealC0AddDeclCoreExtEnv` with ZERO mock specs!
2. **`[P0-2]` / `[P0-3]` / `[P1-1]` / `[P1-2]` Positive Concrete Finite-`Mem 64` Witness
   (`nv_sfOpsDen_stRefcount_liveOpsEnv_mpz_witness`)**:
   - Builds an explicit 1-page `PAGE_SLAB` `MultiHeapInv rt [reg0] live` at `poolBase = 2 ^ 48`
     (`64` live `64`-byte slots), where **`opsPtr`, `envPtr`, AND `ctxPtr` (`ExtFrame`) are ALL
     live in `rt->mh`** (`live opsPtr = some 64`, `live envPtr = some 64`, `live ctxPtr = some 64`),
   - Populates all declaration objects (`axDecl` `axiom A : Sort 0`) and a separate freeing
     temporary object `tempPtr` with **normal ST refcount `rc = 1#32`** (ZERO sticky objects!),
   - Includes a **live `.mpz` big-Nat object** (`mpzPtr` + limb buffer `mpD`) with
     `lkenv.quotInit = false` AND all pointers `≥ 2 ^ 48`,
   - Simultaneously inhabits `sfOpsDenEnvFramedWf` (both `pinOn = false` and `pinOn = true` with
     `ExtraLivePinSafe`), non-empty freeing `OwnedDropChain [tempPtr]` (`sfOpsDenOwnFramedWf`),
     AND `AddDeclPayloadB` on real compiled-C0 `sfRealC0AddDeclCoreExtEnv` for BOTH
     `.axDecl witnessAxVal` AND `.quotDecl`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpWitness

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp5
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Check
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Clean
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclOwned
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpDet
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpTable
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotPin
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotCheck
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWp

/-! ## 0. Architecture Guard (`0` ISA Imports) -/

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  let mods := env.header.moduleNames
  let bad := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
    s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64"
  if !bad.isEmpty then
    throwError "SingleFile.UnivAddDeclCoreWpWitness leaked forbidden ISA imports: {bad.toList}"

attribute [local irreducible] sfCanonΓL1

/-! ## 1. `[P0-1]` Real Compiled-C0 `AddDeclCoreExtCompat` Witness -/

private theorem isSing_sep_w {A B : Mem 64 → Prop}
    (hA : ∀ a b, A a → A b → a = b) (hB : ∀ a b, B a → B b → a = b) :
    ∀ a b, (A ⋆ B) a → (A ⋆ B) b → a = b := by
  intro a b ha hb
  obtain ⟨a1, a2, hua, _, ha1, ha2⟩ := sep_iff.mp ha
  obtain ⟨b1, b2, hub, _, hb1, hb2⟩ := sep_iff.mp hb
  rw [← hua, ← hub, hA a1 b1 ha1 hb1, hB a2 b2 ha2 hb2]

private theorem isSing_emp_w : ∀ a b, (emp : Mem 64 → Prop) a → emp b → a = b :=
  fun _ _ ha hb => (emp_iff.mp ha).trans (emp_iff.mp hb).symm

private theorem isSing_eq_w (m0 : Mem 64) : ∀ a b, Eq m0 a → Eq m0 b → a = b :=
  fun _ _ ha hb => ha.symm.trans hb

private theorem isSing_cell_w {t : Ty} {p : BitVec 64} {v : Val t} :
    ∀ a b, cell (t := t) p v a → cell (t := t) p v b → a = b :=
  fun _ _ ha hb => by unfold cell at ha hb; exact ha.symm.trans hb

private theorem isSing_cell64_w {p v : BitVec 64} :
    ∀ a b, cell64 p v a → cell64 p v b → a = b :=
  fun _ _ ha hb => by unfold cell64 at ha hb; exact ha.symm.trans hb

private theorem isSing_hdr_w {p : BitVec 64} {h : LeanObjHdr} :
    ∀ a b, LeanObjHdr.bytesRep.atPtr p h a → LeanObjHdr.bytesRep.atPtr p h b → a = b :=
  fun _ _ ha hb => ha.symm.trans hb

private theorem isSing_sfScLv01Mem_w {lv : BitVec 64} {hLv : LeanObjHdr} :
    ∀ a b, sfScLv01Mem lv hLv a → sfScLv01Mem lv hLv b → a = b := by
  dsimp only [sfScLv01Mem]; split
  · exact isSing_emp_w
  · exact isSing_sep_w isSing_hdr_w isSing_cell64_w

private theorem sep_here_w {P : Mem 64 → Prop} {m : Mem 64} (h : P m) : ∃ F, (P ⋆ F) m :=
  ⟨emp, by rwa [sep_emp]⟩

private theorem sep_in_l_w {A B P : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B) m) (k : ∀ {m'}, A m' → ∃ F, (P ⋆ F) m') : ∃ F, (P ⋆ F) m := by
  obtain ⟨m1, m2, hu, hd, hA, _⟩ := sep_iff.mp h
  obtain ⟨F, hF⟩ := k hA
  have t : ((P ⋆ F) ⋆ Eq m2) m := sep_iff.mpr ⟨m1, m2, hu, hd, hF, rfl⟩
  rw [sep_assoc] at t; exact ⟨F ⋆ Eq m2, t⟩

private theorem sep_in_r_w {A B P : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B) m) (k : ∀ {m'}, B m' → ∃ F, (P ⋆ F) m') : ∃ F, (P ⋆ F) m :=
  sep_in_l_w (sep_comm A B ▸ h) k

local syntax "sep_pick " ident : tactic
local macro_rules
  | `(tactic| sep_pick $h) =>
    `(tactic| first
      | exact sep_here_w $h
      | (refine sep_in_r_w $h fun $h => ?_; sep_pick $h)
      | (refine sep_in_l_w $h fun $h => ?_; sep_pick $h))

public section

/-- Real compiled-C0 extern environment for the 3 externs of `AddDeclCoreExtCompat`:
1. `"lk_expr_check_structural"` → `FullWpL1Check.sfExprCheckStructuralSortCleanSpec`,
2. `"lk_env_update_clean_single"` → `FullWpL1Clean.sfEnvUpdateCleanSingleDefnSort01Spec`,
3. `"lk_env_find_rt"` → `SingleFile.Wp.lkSfEnvFindLocalSpec` (ignoring `_rt`). -/
@[expose] def sfRealC0AddDeclCoreExtEnv : Env :=
  Env.ofTable
    [ ⟨"lk_expr_check_structural", t2, [i32], sfExprCheckStructuralSortCleanSpec, false⟩
    , ⟨"lk_env_update_clean_single", t4, [i32], sfEnvUpdateCleanSingleDefnSort01Spec, false⟩
    , ⟨"lk_env_find_rt", t4, t1,
        fun (_rt, pool, env, nm, ()) m Q X => lkSfEnvFindLocalSpec (pool, env, nm, ()) m Q X,
        false⟩ ]

private theorem env_has_of_imp {Γ : Env} {f : Sym} {as bs : List Ty} {S1 S2 : Spec as bs}
    (hHas : Γ.Has f S2) (hImp : ∀ xs m Q X, S1 xs m Q X → S2 xs m Q X) :
    Γ.Has f S1 :=
  fun xs m Q X h => hHas xs m Q X (hImp xs m Q X h)

private theorem sep_unflat_20 {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 A17 A18
    A19 A20 B C : Mem 64 → Prop} :
    (B ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆
      A16 ⋆ A17 ⋆ A18 ⋆ A19 ⋆ A20 ⋆ C) =
    (B ⋆ ((A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆
      A16 ⋆ A17 ⋆ A18 ⋆ A19 ⋆ A20) ⋆ C)) := by
  simp only [sep_assoc]

/-- Every entry in `sfRealC0AddDeclCoreExtEnv` is backed by a verified compiled-C0 WP theorem on
the real `SingleFile/Kernel.lean` function bodies (`lk_expr_check_structural.body`,
`lk_env_update_clean_single.body`, `lk_sf_env_find_rt_local.body`). -/
theorem sfRealC0AddDeclCoreExtEnv_realized (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_check_structural"
      (sfRealC0AddDeclCoreExtEnv "lk_expr_check_structural" [i64, i64] [i32]) ∧
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_update_clean_single"
      (sfRealC0AddDeclCoreExtEnv "lk_env_update_clean_single" [i64, i64, i64, i64] [i32]) ∧
    (∀ Γ : Env, Γ.Has "lk_sf_env_find_local" lkSfEnvFindLocalSpec →
      ∀ xs m Q X, sfRealC0AddDeclCoreExtEnv "lk_env_find_rt" [i64, i64, i64, i64] [i64] xs m Q X →
        Func.wp Γ lk_sf_env_find_rt_local.body xs m Q X) := by
  have h1 := sfCanonΓL1_has_expr_check_structural_sort ro hnd
  have h2 := sfCanonΓL1_has_env_update_clean_single_defnSort01 ro hnd
  generalize sfCanonΓL1 lkSfRtLiveMod ro = Γ1 at h1 h2 ⊢
  refine ⟨env_has_of_imp h1 ?_, env_has_of_imp h2 ?_, ?_⟩
  · intro xs m Q X h
    dsimp only [sfRealC0AddDeclCoreExtEnv, Env.ofTable] at h
    rcases h with ⟨_, hs⟩ | ⟨hne, _⟩
    · exact hs
    · exact absurd ⟨rfl, rfl, rfl⟩ hne
  · intro xs m Q X h
    dsimp only [sfRealC0AddDeclCoreExtEnv, Env.ofTable] at h
    rcases h with ⟨⟨heq, _, _⟩, _⟩ | ⟨_, h'⟩
    · exact absurd heq (by decide)
    · rcases h' with ⟨_, hs⟩ | ⟨hne, _⟩
      · exact hs
      · exact absurd ⟨rfl, rfl, rfl⟩ hne
  · intro Γ hFind ⟨rt, pool, env, nm, ⟨⟩⟩ m Q X h
    dsimp only [sfRealC0AddDeclCoreExtEnv, Env.ofTable] at h
    rcases h with ⟨⟨heq, _, _⟩, _⟩ | ⟨_, h'⟩
    · exact absurd heq (by decide)
    · rcases h' with ⟨⟨heq2, _, _⟩, _⟩ | ⟨_, h''⟩
      · exact absurd heq2 (by decide)
      · rcases h'' with ⟨_, hs⟩ | ⟨hne, _⟩
        · exact lk_sf_env_find_rt_local_wp Γ hFind rt pool env nm m Q X hs
        · exact absurd ⟨rfl, rfl, rfl⟩ hne

/-- Machine-checked proof that the real compiled-C0 extern table `sfRealC0AddDeclCoreExtEnv`
inhabits one-way `AddDeclCoreExtCompat` with ZERO mock specs! -/
theorem sfRealC0AddDeclCoreExtEnv_compat : AddDeclCoreExtCompat sfRealC0AddDeclCoreExtEnv where
  struct_preserves := by
    intro rt e H eE regs live mR m Q _ _ hMH hCall
    rcases hCall with ⟨hEq, hSpec⟩ | ⟨hne, _⟩
    · refine Or.inl ⟨hEq, ?_⟩
      rcases hSpec with ⟨hrt, he0, hnsE, regs0, live0, hE, u, ed, R, hbud, htagE, hothE, hcsE,
        hfl, hbvr, hbr⟩
      by_cases hu1 : u = 1#64
      · rw [ite_eq_left hu1] at hbr
        rcases hbr with ⟨hm0, hk0⟩
        let Pobj := LeanObjHdr.bytesRep.atPtr e hE ⋆ cell64 (e + 8#64) 1#64 ⋆
          cell64 (e + 16#64) ed
        have hmA : (MultiHeapInv rt regs0 live0 ⋆ (Pobj ⋆ R)) m := by
          dsimp only [Pobj]; fperm hm0
        obtain ⟨mRest, hmT, hRest⟩ := sep_tighten_r hmA
        obtain ⟨rfl, rfl, rfl⟩ := multiHeapInv_det_split hmT hMH
        obtain ⟨mObj, mR0, huR, hdR, hObj, _⟩ := sep_iff.mp hRest
        have hObjSing : ∀ a b, Pobj a → Pobj b → a = b :=
          isSing_sep_w (isSing_sep_w isSing_hdr_w isSing_cell64_w) isSing_cell64_w
        have hm0' : (MultiHeapInv rt regs0 live0 ⋆ LeanObjHdr.bytesRep.atPtr e hE ⋆
            cell64 (e + 8#64) 1#64 ⋆ cell64 (e + 16#64) ed ⋆ Eq mR0) m := by
          have t : (MultiHeapInv rt regs0 live0 ⋆ (Pobj ⋆ Eq mR0)) m :=
            sep_mono_r (fun _ h => h ▸ sep_iff.mpr ⟨mObj, mR0, huR, hdR, hObj, rfl⟩) hmT
          dsimp only [Pobj] at t; fperm t
        refine ⟨hrt, he0, hnsE, regs0, live0, hE, u, ed, Eq mR0, hbud, htagE, hothE, hcsE,
          hfl, hbvr, ?_⟩
        rw [ite_eq_left hu1]
        refine ⟨hm0', fun regs' m1 hgeom hm1 => ?_⟩
        have hm1A : (MultiHeapInv rt regs' live0 ⋆ (Pobj ⋆ Eq mR0)) m1 := by
          dsimp only [Pobj]; fperm hm1
        obtain ⟨mH1, mRest1, hu1', hd1', hH1, hRest1⟩ := sep_iff.mp hm1A
        have hEqRest : mRest1 = mRest :=
          isSing_sep_w hObjSing (isSing_eq_w mR0) mRest1 mRest hRest1
            (sep_iff.mpr ⟨mObj, mR0, huR, hdR, hObj, rfl⟩)
        subst hEqRest
        have hm1R : (MultiHeapInv rt regs' live0 ⋆ LeanObjHdr.bytesRep.atPtr e hE ⋆
            cell64 (e + 8#64) 1#64 ⋆ cell64 (e + 16#64) ed ⋆ R) m1 := by
          have t : (MultiHeapInv rt regs' live0 ⋆ (Pobj ⋆ R)) m1 :=
            sep_iff.mpr ⟨mH1, mRest1, hu1', hd1', hH1, hRest⟩
          dsimp only [Pobj] at t; fperm t
        exact ⟨hk0 regs' m1 hgeom hm1R, fun _ =>
          ⟨regs', hgeom, sep_iff.mpr ⟨mH1, mRest1, hu1', hd1', hH1, rfl⟩⟩⟩
      · rw [ite_eq_right hu1] at hbr
        rcases hbr with ⟨hu0, hue, hnsU, hU, ud, htU, hoU, hcsU, hu32, hu33, hm0, hk0⟩
        let Pobj := LeanObjHdr.bytesRep.atPtr e hE ⋆ cell64 (e + 8#64) u ⋆
          cell64 (e + 16#64) ed ⋆ LeanObjHdr.bytesRep.atPtr u hU ⋆ cell64 (u + 8#64) 1#64 ⋆
          cell64 (u + 16#64) ud
        have hmA : (MultiHeapInv rt regs0 live0 ⋆ (Pobj ⋆ R)) m := by
          dsimp only [Pobj]; fperm hm0
        obtain ⟨mRest, hmT, hRest⟩ := sep_tighten_r hmA
        obtain ⟨rfl, rfl, rfl⟩ := multiHeapInv_det_split hmT hMH
        obtain ⟨mObj, mR0, huR, hdR, hObj, _⟩ := sep_iff.mp hRest
        have hObjSing : ∀ a b, Pobj a → Pobj b → a = b :=
          isSing_sep_w (isSing_sep_w (isSing_sep_w (isSing_sep_w
            (isSing_sep_w isSing_hdr_w isSing_cell64_w) isSing_cell64_w) isSing_hdr_w)
            isSing_cell64_w) isSing_cell64_w
        have hm0' : (MultiHeapInv rt regs0 live0 ⋆ LeanObjHdr.bytesRep.atPtr e hE ⋆
            cell64 (e + 8#64) u ⋆ cell64 (e + 16#64) ed ⋆ LeanObjHdr.bytesRep.atPtr u hU ⋆
            cell64 (u + 8#64) 1#64 ⋆ cell64 (u + 16#64) ud ⋆ Eq mR0) m := by
          have t : (MultiHeapInv rt regs0 live0 ⋆ (Pobj ⋆ Eq mR0)) m :=
            sep_mono_r (fun _ h => h ▸ sep_iff.mpr ⟨mObj, mR0, huR, hdR, hObj, rfl⟩) hmT
          dsimp only [Pobj] at t; fperm t
        refine ⟨hrt, he0, hnsE, regs0, live0, hE, u, ed, Eq mR0, hbud, htagE, hothE, hcsE,
          hfl, hbvr, ?_⟩
        rw [ite_eq_right hu1]
        refine ⟨hu0, hue, hnsU, hU, ud, htU, hoU, hcsU, hu32, hu33, hm0',
          fun regs' m1 hgeom hm1 => ?_⟩
        have hm1A : (MultiHeapInv rt regs' live0 ⋆ (Pobj ⋆ Eq mR0)) m1 := by
          dsimp only [Pobj]; fperm hm1
        obtain ⟨mH1, mRest1, hu1', hd1', hH1, hRest1⟩ := sep_iff.mp hm1A
        have hEqRest : mRest1 = mRest :=
          isSing_sep_w hObjSing (isSing_eq_w mR0) mRest1 mRest hRest1
            (sep_iff.mpr ⟨mObj, mR0, huR, hdR, hObj, rfl⟩)
        subst hEqRest
        have hm1R : (MultiHeapInv rt regs' live0 ⋆ LeanObjHdr.bytesRep.atPtr e hE ⋆
            cell64 (e + 8#64) u ⋆ cell64 (e + 16#64) ed ⋆ LeanObjHdr.bytesRep.atPtr u hU ⋆
            cell64 (u + 8#64) 1#64 ⋆ cell64 (u + 16#64) ud ⋆ R) m1 := by
          have t : (MultiHeapInv rt regs' live0 ⋆ (Pobj ⋆ R)) m1 :=
            sep_iff.mpr ⟨mH1, mRest1, hu1', hd1', hH1, hRest⟩
          dsimp only [Pobj] at t; fperm t
        exact ⟨hk0 regs' m1 hgeom hm1R, fun _ =>
          ⟨regs', hgeom, sep_iff.mpr ⟨mH1, mRest1, hu1', hd1', hH1, rfl⟩⟩⟩
    · exact absurd ⟨rfl, rfl, rfl⟩ hne
  clean_upd_preserves := by
    intro rt pool env ci H lkenv regs live es cap len tomb ver upGen qi tl slots mR m Q
      _ _ hsl _ _ hMH hCall
    rcases hCall with ⟨⟨h1, _, _⟩, _⟩ | ⟨_, hCall2⟩
    · exact absurd h1 (by decide)
    rcases hCall2 with ⟨hEq, hSpec⟩ | ⟨hne, _⟩
    · refine Or.inr ⟨fun h => absurd h.1 (by decide), Or.inl ⟨hEq, ?_⟩⟩
      rcases hSpec with ⟨hrt, henv, hci0, hnsCi, regs0, live0, es0, slots0, len0, tombs0, ver0,
        upGen0, qi0, tl0, hCi, hNm, hStr, hTy, hVal, hLvTy, dv, cval, nm, seg, strSz, nmHash,
        st0, ty, val, lvTy, R, hes0, hqi0, hsl0, hst0, hslotAt, htCi, hdv0, hnsDv, hcv0, hnsCv,
        hnm0, hnsNm, htNm, htStr, hseg0, hnsSeg, hstrSz, hty0, hnsTy, htTy, hlvTy, hval0, hnsVal,
        htVal, hbud, hm0, hk0⟩
      let Pobj := LeanObjHdr.bytesRep.atPtr ci hCi ⋆ cell64 (ci + 8#64) dv ⋆
        cell64 (dv + 8#64) cval ⋆ cell64 (dv + 16#64) val ⋆ cell64 (dv + 32#64) 1#64 ⋆
        cell (t := i8) (dv + 40#64) 1#8 ⋆ cell64 (cval + 8#64) nm ⋆ cell64 (cval + 16#64) 1#64 ⋆
        cell64 (cval + 24#64) ty ⋆ LeanObjHdr.bytesRep.atPtr nm hNm ⋆ cell64 (nm + 8#64) 1#64 ⋆
        cell64 (nm + 16#64) seg ⋆ cell64 (nm + 24#64) nmHash ⋆
        LeanObjHdr.bytesRep.atPtr seg hStr ⋆ cell64 (seg + 8#64) strSz ⋆
        LeanObjHdr.bytesRep.atPtr ty hTy ⋆ cell64 (ty + 8#64) lvTy ⋆ sfScLv01Mem lvTy hLvTy ⋆
        LeanObjHdr.bytesRep.atPtr val hVal ⋆ cell64 (val + 8#64) 1#64
      have hMH_A : (MultiHeapInv rt regs live ⋆
          ((lkEnvFullMem env es cap len tomb qi tl ver 0#64 upGen ⋆
            (if cap = 0#64 then emp else lkEnvSlots es slots)) ⋆ Eq mR)) m := by
        have e : (MultiHeapInv rt regs live ⋆
            (lkEnvFullMem env es cap len tomb qi tl ver 0#64 upGen ⋆
             (if cap = 0#64 then emp else lkEnvSlots es slots)) ⋆ Eq mR) =
          (MultiHeapInv rt regs live ⋆
            ((lkEnvFullMem env es cap len tomb qi tl ver 0#64 upGen ⋆
              (if cap = 0#64 then emp else lkEnvSlots es slots)) ⋆ Eq mR)) := by ac_rfl
        exact e ▸ hMH
      have hm0_A : (MultiHeapInv rt regs0 live0 ⋆
          ((lkEnvFullMem env es0 16#64 len0 tombs0 qi0 tl0 ver0 0#64 upGen0 ⋆
            lkEnvSlots es0 slots0) ⋆ (Pobj ⋆ R))) m := by
        have h1 : ((MultiHeapInv rt regs0 live0 ⋆
            lkEnvFullMem env es0 16#64 len0 tombs0 qi0 tl0 ver0 0#64 upGen0 ⋆
            lkEnvSlots es0 slots0) ⋆ (Pobj ⋆ R)) m := sep_unflat_20 ▸ hm0
        rw [sep_assoc, sep_assoc] at h1
        rw [sep_assoc]
        exact h1
      obtain ⟨mRem1, hT1, hRem1⟩ := sep_tighten_r hMH_A
      obtain ⟨mRem2, hT2, hRem2⟩ := sep_tighten_r hm0_A
      obtain ⟨rfl, rfl, rfl⟩ := multiHeapInv_det_split hT2 hT1
      have hDetF : es0 = es ∧ 16#64 = cap ∧ len0 = len ∧ tombs0 = tomb ∧ qi0 = qi ∧ tl0 = tl ∧
          ver0 = ver ∧ (0#64 : BitVec 64) = 0#64 ∧ upGen0 = upGen := by
        have hf1 : ∃ F1, (lkEnvFullMem env es cap len tomb qi tl ver 0#64 upGen ⋆ F1) mRem2 := by
          sep_pick hRem1
        have hf2 : ∃ F2,
            (lkEnvFullMem env es0 16#64 len0 tombs0 qi0 tl0 ver0 0#64 upGen0 ⋆ F2) mRem2 := by
          sep_pick hRem2
        obtain ⟨F1, h1⟩ := hf1; obtain ⟨F2, h2⟩ := hf2; exact lkEnvFullMem_det_p h2 h1
      obtain ⟨rfl, hCapEq, rfl, rfl, rfl, rfl, rfl, _, rfl⟩ := hDetF
      have hCap16 : cap = 16#64 := hCapEq.symm
      subst hCap16
      have hCapNe : (16#64 : BitVec 64) ≠ 0#64 := by decide
      rw [ite_eq_right hCapNe] at hRem1
      have hSlEq : slots0 = slots := by
        have hs1 : ∃ F1, (lkEnvSlots es0 slots ⋆ F1) mRem2 := by sep_pick hRem1
        have hs2 : ∃ F2, (lkEnvSlots es0 slots0 ⋆ F2) mRem2 := by sep_pick hRem2
        obtain ⟨F1, h1⟩ := hs1; obtain ⟨F2, h2⟩ := hs2
        exact lkEnvSlots_det_p (hsl0.trans hsl.symm) h2 h1
      subst hSlEq
      obtain ⟨mRest2, hTR2, hRest2⟩ := sep_tighten_r hRem2
      have hD := hasFixedDom_sep
        (hasFixedDom_lkEnvFullMem env es0 16#64 len0 tombs0 qi0 tl0 ver0 0#64 upGen0)
        (hasFixedDom_lkEnvSlots es0 slots0)
      have hEqR : mRest2 = mR := sep_fixedDom_cancel hD hD hTR2 hRem1
      subst hEqR
      obtain ⟨mObj, mR0, huR, hdR, hObj, _⟩ := sep_iff.mp hRest2
      have hObjSing : ∀ a b, Pobj a → Pobj b → a = b :=
        isSing_sep_w (isSing_sep_w (isSing_sep_w (isSing_sep_w (isSing_sep_w (isSing_sep_w
          (isSing_sep_w (isSing_sep_w (isSing_sep_w (isSing_sep_w (isSing_sep_w (isSing_sep_w
          (isSing_sep_w (isSing_sep_w (isSing_sep_w (isSing_sep_w (isSing_sep_w (isSing_sep_w
          (isSing_sep_w isSing_hdr_w isSing_cell64_w) isSing_cell64_w) isSing_cell64_w)
          isSing_cell64_w) isSing_cell_w) isSing_cell64_w) isSing_cell64_w) isSing_cell64_w)
          isSing_hdr_w) isSing_cell64_w) isSing_cell64_w) isSing_cell64_w) isSing_hdr_w)
          isSing_cell64_w) isSing_hdr_w) isSing_cell64_w) isSing_sfScLv01Mem_w)
          isSing_hdr_w) isSing_cell64_w
      have hm0' : (MultiHeapInv rt regs0 live0 ⋆
          lkEnvFullMem env es0 16#64 len0 tombs0 qi0 tl0 ver0 0#64 upGen0 ⋆
          lkEnvSlots es0 slots0 ⋆ LeanObjHdr.bytesRep.atPtr ci hCi ⋆ cell64 (ci + 8#64) dv ⋆
          cell64 (dv + 8#64) cval ⋆ cell64 (dv + 16#64) val ⋆ cell64 (dv + 32#64) 1#64 ⋆
          cell (t := i8) (dv + 40#64) 1#8 ⋆ cell64 (cval + 8#64) nm ⋆ cell64 (cval + 16#64) 1#64 ⋆
          cell64 (cval + 24#64) ty ⋆ LeanObjHdr.bytesRep.atPtr nm hNm ⋆ cell64 (nm + 8#64) 1#64 ⋆
          cell64 (nm + 16#64) seg ⋆ cell64 (nm + 24#64) nmHash ⋆
          LeanObjHdr.bytesRep.atPtr seg hStr ⋆ cell64 (seg + 8#64) strSz ⋆
          LeanObjHdr.bytesRep.atPtr ty hTy ⋆ cell64 (ty + 8#64) lvTy ⋆ sfScLv01Mem lvTy hLvTy ⋆
          LeanObjHdr.bytesRep.atPtr val hVal ⋆ cell64 (val + 8#64) 1#64 ⋆ Eq mR0) m := by
        have t1 : ((lkEnvFullMem env es0 16#64 len0 tombs0 qi0 tl0 ver0 0#64 upGen0 ⋆
            lkEnvSlots es0 slots0) ⋆ (Pobj ⋆ Eq mR0)) mRem2 :=
          sep_mono_r (fun _ h => h ▸ sep_iff.mpr ⟨mObj, mR0, huR, hdR, hObj, rfl⟩) hTR2
        have t2 : (MultiHeapInv rt regs0 live0 ⋆
            ((lkEnvFullMem env es0 16#64 len0 tombs0 qi0 tl0 ver0 0#64 upGen0 ⋆
              lkEnvSlots es0 slots0) ⋆ (Pobj ⋆ Eq mR0))) m :=
          sep_mono_r (fun _ h => h ▸ t1) hT2
        rw [← sep_assoc, ← sep_assoc (MultiHeapInv rt regs0 live0)] at t2
        exact sep_unflat_20.symm ▸ t2
      refine ⟨hrt, henv, hci0, hnsCi, regs0, live0, es0, slots0, len0, tombs0, ver0, upGen0, qi0,
        tl0, hCi, hNm, hStr, hTy, hVal, hLvTy, dv, cval, nm, seg, strSz, nmHash, st0, ty, val,
        lvTy, Eq mR0, hes0, hqi0, hsl0, hst0, hslotAt, htCi, hdv0, hnsDv, hcv0, hnsCv, hnm0, hnsNm,
        htNm, htStr, hseg0, hnsSeg, hstrSz, hty0, hnsTy, htTy, hlvTy, hval0, hnsVal, htVal, hbud,
        hm0', fun regs' m1 hgeom hm1 => ?_⟩
      let idx := (nmHash &&& 15#64).toNat
      have hidxLt : idx < slots0.length := by
        rw [hsl0]; dsimp only [idx]
        rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod]; omega
      have hAt : slots0[idx]'hidxLt = ⟨nm, nmHash, ci, st0⟩ := by
        have h1 : slots0.getD idx LkEnvSlot.empty = ⟨nm, nmHash, ci, st0⟩ := hslotAt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidxLt] at h1
        exact h1
      let slots' := slots0.set idx ⟨nm, nmHash, ci, st0 ||| 0x100000000#64⟩
      have hDelta : LkEnvCleanBitDelta slots0 slots' := by
        have hEqS : slots' = slots0.set idx
            { slots0[idx]'hidxLt with state := (slots0[idx]'hidxLt).state ||| 0x100000000#64 } := by
          dsimp only [slots']; rw [hAt]
        rw [hEqS]; exact lkEnvCleanBitDelta_set_used hidxLt (by rw [hAt]; exact hst0)
      have hm1A : ((MultiHeapInv rt regs' live0 ⋆
          (lkEnvFullMem env es0 16#64 len0 tombs0 qi0 tl0 ver0 0#64 upGen0 ⋆
           lkEnvSlots es0 slots')) ⋆ (Pobj ⋆ Eq mR0)) m1 := by
        have h1 : ((MultiHeapInv rt regs' live0 ⋆
            lkEnvFullMem env es0 16#64 len0 tombs0 qi0 tl0 ver0 0#64 upGen0 ⋆
            lkEnvSlots es0 slots') ⋆ (Pobj ⋆ Eq mR0)) m1 := sep_unflat_20 ▸ hm1
        rw [sep_assoc (MultiHeapInv rt regs' live0)] at h1
        exact h1
      obtain ⟨mL1, mRest1, hu1', hd1', hL1, hRest1⟩ := sep_iff.mp hm1A
      have hEqRest1 : mRest1 = mRest2 :=
        isSing_sep_w hObjSing (isSing_eq_w mR0) mRest1 mRest2 hRest1
          (sep_iff.mpr ⟨mObj, mR0, huR, hdR, hObj, rfl⟩)
      subst hEqRest1
      have hm1R : (MultiHeapInv rt regs' live0 ⋆
          lkEnvFullMem env es0 16#64 len0 tombs0 qi0 tl0 ver0 0#64 upGen0 ⋆
          lkEnvSlots es0 slots' ⋆ LeanObjHdr.bytesRep.atPtr ci hCi ⋆ cell64 (ci + 8#64) dv ⋆
          cell64 (dv + 8#64) cval ⋆ cell64 (dv + 16#64) val ⋆ cell64 (dv + 32#64) 1#64 ⋆
          cell (t := i8) (dv + 40#64) 1#8 ⋆ cell64 (cval + 8#64) nm ⋆ cell64 (cval + 16#64) 1#64 ⋆
          cell64 (cval + 24#64) ty ⋆ LeanObjHdr.bytesRep.atPtr nm hNm ⋆ cell64 (nm + 8#64) 1#64 ⋆
          cell64 (nm + 16#64) seg ⋆ cell64 (nm + 24#64) nmHash ⋆
          LeanObjHdr.bytesRep.atPtr seg hStr ⋆ cell64 (seg + 8#64) strSz ⋆
          LeanObjHdr.bytesRep.atPtr ty hTy ⋆ cell64 (ty + 8#64) lvTy ⋆ sfScLv01Mem lvTy hLvTy ⋆
          LeanObjHdr.bytesRep.atPtr val hVal ⋆ cell64 (val + 8#64) 1#64 ⋆ R) m1 := by
        have t : ((MultiHeapInv rt regs' live0 ⋆
            (lkEnvFullMem env es0 16#64 len0 tombs0 qi0 tl0 ver0 0#64 upGen0 ⋆
             lkEnvSlots es0 slots')) ⋆ (Pobj ⋆ R)) m1 :=
          sep_iff.mpr ⟨mL1, mRest1, hu1', hd1', hL1, hRest2⟩
        rw [← sep_assoc (MultiHeapInv rt regs' live0)] at t
        exact sep_unflat_20.symm ▸ t
      refine ⟨hk0 regs' m1 hgeom hm1R, regs', slots', hgeom, hDelta, ?_⟩
      rw [ite_eq_right hCapNe]
      exact sep_iff.mpr ⟨mL1, mRest1, hu1', hd1', hL1, rfl⟩
    · exact absurd ⟨rfl, rfl, rfl⟩ hne
  find_rt_preserves := by
    intro rt pool env nm H nmVal lkenv es cap len tomb ver upGen qi tl slots R m Q
      hInv hNm henv hsl hc0 hcne hpwf hsnd hcmp hmEnv hCall
    rcases hCall with ⟨⟨h1, _, _⟩, _⟩ | ⟨_, hCall2⟩
    · exact absurd h1 (by decide)
    rcases hCall2 with ⟨⟨h2, _, _⟩, _⟩ | ⟨_, hCall3⟩
    · exact absurd h2 (by decide)
    rcases hCall3 with ⟨hEq, hSpec⟩ | ⟨hne, _⟩
    · refine Or.inr ⟨fun h => absurd h.1 (by decide),
        Or.inr ⟨fun h => absurd h.1 (by decide), Or.inl ⟨hEq, ?_⟩⟩⟩
      dsimp only [SpecEntry.cast, SpecEntry.eff, lkSfEnvFindLocalSpec] at hSpec ⊢
      by_cases hbad : env = 0#64 ∨ nm = 0#64
      · rcases hbad with h0 | h0
        · exact absurd h0 henv
        · exfalso
          cases nmVal with
          | anonymous =>
            have h1 : nm = 1#64 := hNm
            exact absurd (h0.symm.trans h1) (by decide)
          | str _ _ => rcases hNm with ⟨_, _, hc, _, _⟩; exact hc.1 h0
          | num _ _ => rcases hNm with ⟨_, _, hc, _, _⟩; exact hc.1 h0
      rw [ite_eq_right hbad] at hSpec ⊢
      rcases hSpec with ⟨es1, cap1, R1, hm1, hbr⟩
      have hDet : es1 = es ∧ cap1 = cap := by
        have hf : ∃ F, (lkEnvFullMem env es cap len tomb qi tl ver 0#64 upGen ⋆ F) m := by
          sep_pick hmEnv
        obtain ⟨F, hF⟩ := hf; dsimp only [lkEnvFullMem, lkEnvStructMem] at hF
        exact ⟨upCell64_det (by sep_pick hm1) (by sep_pick hF),
          upCell64_det (by sep_pick hm1) (by sep_pick hF)⟩
      obtain ⟨hes1, hcap1⟩ := hDet
      subst es1 cap1
      refine ⟨es, cap, R1, hm1, ?_⟩
      by_cases hloc : cap ≠ 0#64 ∧ es ≠ 0#64
      · rw [ite_eq_left hloc] at hbr ⊢
        rcases hbr with ⟨slots1, kns, qnm, Rs, hpow, hclt, hsl1, hms, hqnm, hmeta, hres⟩
        have hSlEq : slots1 = slots := by
          rw [ite_eq_right hloc.1] at hmEnv
          have hs0 : ∃ F0, (lkEnvSlots es slots ⋆ F0) m := by sep_pick hmEnv
          obtain ⟨F0, hF0⟩ := hs0; exact lkEnvSlots_det_p (hsl1.trans hsl.symm) hms hF0
        subst slots1
        have hqEq : nmVal = qnm := liveNameIn_eq_of_upNameAt hInv hNm hqnm
        subst qnm
        refine ⟨slots, kns, nmVal, Rs, hpow, hclt, hsl1, hms, hqnm, hmeta, ?_⟩
        cases hfs : lkEnvFindSlot slots kns nmVal.hash nmVal (cap - 1#64)
            (nmVal.hash &&& (cap - 1#64)) cap.toNat with
        | some j =>
          rw [hfs] at hres; dsimp only at hres ⊢
          obtain ⟨hj, hstj, hhj, hkj⟩ := lkEnvFindSlot_some_props hfs
          have hget : slots[j]! = slots[j]'hj := by
            simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj]
          rw [hget] at hres ⊢
          obtain ⟨nmj, cij, hnmj, _, hcij, hcnm, hfind⟩ :=
            hsnd (slots[j]'hj) (List.getElem_mem hj) hstj
          have hNmEq : nmj = nmVal := by
            obtain ⟨nm', hkn, _, hup⟩ := hmeta j hj hstj
            rw [hkj] at hkn; injection hkn with heq; subst heq
            exact liveNameIn_eq_of_upNameAt hInv hnmj hup
          subst hNmEq
          have hciNe0 : (slots[j]'hj).cinfo ≠ 0#64 := by
            cases cij <;> exact hcij.choose_spec.1.1
          exact ⟨hres, rfl, fun _ =>
            ⟨slots[j]'hj, List.getElem_mem hj, hstj, rfl, hnmj, cij, hcij, hfind⟩,
            fun h0 => absurd h0 hciNe0⟩
        | none =>
          rw [hfs] at hres; dsimp only at hres ⊢
          refine ⟨hres, rfl, fun h => absurd rfl h, fun _ => ?_⟩
          cases hfd : lkenv.find? nmVal with
          | none => rfl
          | some ci =>
            exfalso
            obtain ⟨ent, hent, hst, hnmE, hhE, _⟩ := hcmp nmVal ci hfd
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hent
            have hknsj : kns j = some nmVal := by
              obtain ⟨nm', hkn, _, hup⟩ := hmeta j hj hst
              have hEq := liveNameIn_eq_of_upNameAt hInv hnmE hup
              rw [← hEq] at hkn; exact hkn
            exact lkEnvFindSlot_ne_none_of_probeWf hloc.1 hpow hsl1 hpwf hj hst hhE hknsj hfs
      · rw [ite_eq_right hloc] at hbr ⊢
        refine ⟨hbr, rfl, fun h => absurd rfl h, fun _ => ?_⟩
        have hcap0 : cap = 0#64 :=
          Classical.byContradiction fun hneC => hloc ⟨hneC, (hcne hneC).1⟩
        have hnil : slots = [] := List.eq_nil_of_length_eq_zero (by rw [hsl, hcap0]; rfl)
        cases hfd : lkenv.find? nmVal with
        | none => rfl
        | some ci => obtain ⟨ent, hent, _⟩ := hcmp nmVal ci hfd; rw [hnil] at hent; cases hent
    · exact absurd ⟨rfl, rfl, rfl⟩ hne

end

/-! ## 2. Concrete Finite-`Mem 64` 1-Page Slab `MultiHeapInv` & Non-Vacuity Witness -/

private def witBase : BitVec 64 := 0x0001000000000000#64
private def witPoolCap : Nat := heapBytes + pageStride
private def witDataBase : BitVec 64 := witBase + BitVec.ofNat 64 (heapBytes + metaBytes)
private def witDataEnd : BitVec 64 := witBase + BitVec.ofNat 64 (heapBytes + pageStride)
private def witRt : BitVec 64 := 0x0001000000010000#64
private def witSlot (k : Nat) : BitVec 64 := witDataBase + BitVec.ofNat 64 (k * 64)

private theorem witBase_toNat : witBase.toNat = 0x0001000000000000 := rfl
private theorem witRt_toNat : witRt.toNat = 0x0001000000010000 := rfl
private theorem witPoolCap_val : witPoolCap = 4416 := rfl

private theorem witDataBase_toNat : witDataBase.toNat = 0x0001000000000000 + 320 := by
  dsimp only [witDataBase, witBase, heapBytes, metaBytes]
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; rfl

private theorem witDataEnd_toNat : witDataEnd.toNat = 0x0001000000000000 + 4416 := by
  dsimp only [witDataEnd, witBase, heapBytes, pageStride]
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; rfl

private theorem witSlot_toNat (k : Nat) (hk : k < 64) :
    (witSlot k).toNat = 0x0001000000000000 + 320 + k * 64 := by
  dsimp only [witSlot]
  rw [BitVec.toNat_add, witDataBase_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

private def witPm0 : C0PageMeta :=
  { bm := ⟨[0#64, 0#64, 0#64, 0#64], rfl⟩
    next_page := nilPage
    prev_page := nilPage
    run_pages := 0#32
    free_cnt := 0#16
    state := pageSlab
    sc_or_ord := 3#8 }

private def witHdr : C0HeapHdr :=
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

private def witHeapState : HeapState :=
  { poolBase := witBase
    poolCap := witPoolCap
    hdr := witHdr
    buddyHeads := List.replicate numOrders nilPage
    slabHeads := List.replicate numClasses nilPage
    flags := 0#32
    pages := [witPm0]
    buddyLists := fun _ => []
    slabLists := fun _ => [] }

private def witLive : AllocMap := witHeapState.liveAt

private def witReg0 : RegionEntry :=
  { h := witBase, base := witBase, cap := witPoolCap, live := witLive }

private def witMhState : MultiHeapState :=
  { active := 0
    heaps := witBase :: List.replicate (mheapMaxRegions - 1) 0#64
    bases := witBase :: List.replicate (mheapMaxRegions - 1) 0#64
    ends := (witBase + BitVec.ofNat 64 witPoolCap) :: List.replicate (mheapMaxRegions - 1) 0#64
    regs := [witReg0] }

private def witRm0 : LkRtMeta :=
  { delStack := 0#64, delLen := 0, delCap := 0, liveObjs := 0, liveMpzLimbs := 0, oomDrops := 0 }

public section

/-- Concrete safe axiom declaration `axiom A : Sort 0` (`"A" = [65]`) used in the finite-`Mem 64`
witness. -/
@[expose] def witnessAxVal : LkAxiomVal :=
  ⟨⟨.str .anonymous [65], [], .sort .zero⟩, false⟩

end

private def witAddrs : LkTcCallbackAddrs :=
  { checkFn := 0x0000000100000000#64
    ensureSortFn := 0x0000000200000000#64
    isPropFn := 0x0000000300000000#64
    isDefEqFn := 0x0000000400000000#64
    addIndFn := 0x0000000500000000#64
    tcCtx := witSlot 2
    indWhnfFn := 0#64
    indInferFn := 0#64
    indCheckFn := 0#64
    indEnsSortFn := 0#64
    indEnsTypeFn := 0#64
    indIsDefEqFn := 0#64
    indTcCtx := 0#64 }

private def witObjDecl : LkHeapObj :=
  { hdr := { rc := 1#32, csSz := 16#16, other := 1#8, tag := 0#8 }, cap := 64,
    pay := .ctor [witSlot 4] [] }

private def witObjAxVal : LkHeapObj :=
  { hdr := { rc := 1#32, csSz := 24#16, other := 1#8, tag := 0#8 }, cap := 64,
    pay := .ctor [witSlot 5] [0] }

private def witObjCVal : LkHeapObj :=
  { hdr := { rc := 1#32, csSz := 32#16, other := 3#8, tag := 0#8 }, cap := 64,
    pay := .ctor [witSlot 6, 1#64, witSlot 8] [] }

private def witObjName : LkHeapObj :=
  { hdr := { rc := 1#32, csSz := 32#16, other := 2#8, tag := 1#8 }, cap := 64,
    pay := .ctor [1#64, witSlot 7] (scalarToBytes i64 (LkName.str .anonymous [65]).hash) }

private def witObjStr : LkHeapObj :=
  { hdr := { rc := 1#32, csSz := 0#16, other := 0#8, tag := 249#8 }, cap := 64,
    pay := .string 2 2 1 [65, 0] }

private def witObjTy : LkHeapObj :=
  { hdr := { rc := 1#32, csSz := 24#16, other := 1#8, tag := 3#8 }, cap := 64,
    pay := .ctor [1#64] (scalarToBytes i64 (LkExpr.sort .zero).data) }

private def witObjTemp : LkHeapObj := witObjTy

private def witObjMpz : LkHeapObj :=
  { hdr := { rc := 1#32, csSz := 0#16, other := 0#8, tag := 250#8 }, cap := 64,
    pay := .mpz 1#32 1#32 (witSlot 11) [0x0000000100000000#64] 64 }

private def witH0 : LkHeapMap :=
  (((((((LkHeapMap.empty.insert (witSlot 3) witObjDecl).insert (witSlot 4) witObjAxVal).insert
    (witSlot 5) witObjCVal).insert (witSlot 6) witObjName).insert (witSlot 7) witObjStr).insert
    (witSlot 8) witObjTy).insert (witSlot 9) witObjTemp).insert (witSlot 10) witObjMpz

private def witAddrsH : List (BitVec 64) :=
  [witSlot 3, witSlot 4, witSlot 5, witSlot 6, witSlot 7, witSlot 8, witSlot 9, witSlot 10]

private def witExtFrame : Mem 64 → Prop :=
  cell64 (witSlot 2) 0x0000000200000000#64 ⋆ region (witSlot 2 + 8#64) 32

/-! ### Interval-Disjoint Finite-Memory Construction Helpers -/

private def InRange (lo hi : Nat) (m : Mem 64) : Prop :=
  ∀ k, k ∈ m → lo ≤ k.toNat ∧ k.toNat < hi

private theorem sep_adj {A B : Mem 64 → Prop} {lo1 hi1 lo2 hi2 : Nat} {ma mb : Mem 64}
    (ha : A ma) (hb : B mb) (hra : InRange lo1 hi1 ma) (hrb : InRange lo2 hi2 mb)
    (h1 : lo1 ≤ hi1) (h2 : hi1 ≤ lo2) (h3 : lo2 ≤ hi2) :
    (A ⋆ B) (ma.union mb) ∧ InRange lo1 hi2 (ma.union mb) := by
  have hd : ma.inter mb = ∅ := by
    rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]
    intro k hk
    rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hk
    have ha1 := hra k hk.1; have hb1 := hrb k hk.2; omega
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

private theorem region_zero_eq_emp (p : BitVec 64) : region p 0 = emp := by
  funext m; apply propext; rw [emp_iff]
  constructor
  · rintro ⟨bs, hl, hm⟩
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero hl
    subst hnil; rw [listAt_nil_eq_empty] at hm; exact hm
  · intro hm; exact ⟨[], rfl, by rw [listAt_nil_eq_empty]; exact hm⟩

private theorem bytes_exists_inRange (p : BitVec 64) (bs : List UInt8)
    (hfit : p.toNat + bs.length < 2 ^ 64) :
    ∃ m : Mem 64, bytes p bs m ∧ InRange p.toNat (p.toNat + bs.length) m := by
  refine ⟨bs.At p, rfl, fun k hk => ?_⟩
  obtain ⟨i, hi, rfl⟩ := (mem_At_iff bs p k).mp hk
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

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
      rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    obtain ⟨m1, hm1, hr1⟩ := cell64_exists_inRange p x (by omega)
    obtain ⟨m2, hm2, hr2⟩ := array64_exists_inRange rest (p + 8#64) (by rw [hp8]; omega)
    rw [hp8] at hr2
    obtain ⟨hm, hr⟩ := sep_adj hm1 hm2 hr1 hr2 (by omega) (by omega) (by omega)
    exact ⟨m1.union m2, hm, fun k hk => by
      have := hr k hk; simp only [List.length_cons]; omega⟩

private theorem array32_exists_inRange :
    ∀ (xs : List (BitVec 32)) (p : BitVec 64), p.toNat + xs.length * 4 < 2 ^ 64 →
      ∃ m : Mem 64, array (t := i32) p xs m ∧ InRange p.toNat (p.toNat + xs.length * 4) m
  | [], p, _ => ⟨∅, emp_iff.mpr rfl, fun _ hk => absurd hk Std.ExtHashMap.not_mem_empty⟩
  | x :: rest, p, hfit => by
    have hfit' : p.toNat + (rest.length + 1) * 4 < 2 ^ 64 := by
      simpa only [List.length_cons] using hfit
    have hp4 : (p + 4#64).toNat = p.toNat + 4 := by
      rw [BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    obtain ⟨m1, hm1, hr1⟩ := cell32_exists_inRange p x (by omega)
    obtain ⟨m2, hm2, hr2⟩ := array32_exists_inRange rest (p + 4#64) (by rw [hp4]; omega)
    rw [hp4] at hr2
    obtain ⟨hm, hr⟩ := sep_adj hm1 hm2 hr1 hr2 (by omega) (by omega) (by omega)
    exact ⟨m1.union m2, hm, fun k hk => by
      have := hr k hk; simp only [List.length_cons]; omega⟩

private theorem hdr_exists_inRange (p : BitVec 64) (h : LeanObjHdr)
    (hfit : p.toNat + 8 < 2 ^ 64) :
    ∃ m : Mem 64, LeanObjHdr.bytesRep.atPtr p h m ∧ InRange p.toNat (p.toNat + 8) m :=
  cell64_exists_inRange p h.toWord hfit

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
  rw [hdb, hde, hpg, ite_eq_left ⟨hlo, hhi⟩]
  dsimp only
  have hpidx : (q.toNat - db) >>> pageShift = 0 := by
    rw [Nat.shiftRight_eq_div_pow]; dsimp only [pageShift]; omega
  have hpo : (q.toNat - db) &&& pageMask = q.toNat - db := by
    dsimp only [pageMask]
    rw [show (4095 : Nat) = 2 ^ 12 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  rw [hpidx, hpo]
  simp only [List.getElem?_cons_zero]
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
  dsimp only [witLive]; rw [h]
  exact ite_eq_left ⟨by omega, by omega⟩

private theorem witLive_of_some {q : BitVec 64} {c : Nat} (h : witLive q = some c) :
    ∃ k < 64, q = witSlot k ∧ c = 64 := by
  have hdb : witHeapState.dataBase.toNat = 0x0001000000000000 + 320 := witDataBase_toNat
  have hde : witHeapState.dataEnd.toNat = 0x0001000000000000 + 4416 := witDataEnd_toNat
  by_cases hrange : 0x0001000000000000 + 320 ≤ q.toNat ∧ q.toNat < 0x0001000000000000 + 4416
  · have hEq := witLive_of_parts witHeapState q
      (0x0001000000000000 + 320) (0x0001000000000000 + 4416) hdb hde rfl hrange.1 hrange.2 rfl
    change witHeapState.liveAt q = some c at h
    rw [hEq] at h
    by_cases hc : (q.toNat - (0x0001000000000000 + 320)) % 64 = 0 ∧
        (q.toNat - (0x0001000000000000 + 320)) / 64 < 64
    · rw [ite_eq_left hc] at h; injection h with hce
      let k := (q.toNat - (0x0001000000000000 + 320)) / 64
      have hk : k < 64 := hc.2
      have hq : q = witSlot k := by
        apply BitVec.eq_of_toNat_eq; rw [witSlot_toNat k hk]; dsimp only [k]; omega
      exact ⟨k, hk, hq, hce.symm⟩
    · rw [ite_eq_right hc] at h; cases h
  · exfalso
    unfold witLive HeapState.liveAt at h
    rw [hdb, hde, ite_eq_right hrange] at h; cases h

private theorem witInitPad_zero : initPad witBase = 0 := by
  unfold initPad
  have hne : witBase ≠ 0#64 := fun h => by
    have := congrArg BitVec.toNat h
    rw [witBase_toNat, show (0#64 : BitVec 64).toNat = 0 from rfl] at this; omega
  rw [ite_eq_right hne, witBase_toNat]

private theorem witHeapState_allocWf : AllocWf witHeapState witBase witBase witPoolCap := by
  have hbm0 : bmTo256 witPm0.bm = 0#256 := by decide
  have hb0 := witBase_toNat
  have hpc := witPoolCap_val
  have hpad := witInitPad_zero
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
    intro i hi
    have hi0 : i = 0 := by simp [witHeapState] at hi; omega
    subst hi0
    simp only [witHeapState, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
      pageFree, pageLarge, pageSlab]
    have hstEq : witPm0.state = 3#8 := rfl
    refine ⟨by rw [hstEq]; decide, fun h => absurd (hstEq.symm.trans h) (by decide),
      fun h => absurd (hstEq.symm.trans h) (by decide), fun _ => ?_⟩
    dsimp only [SlabPageWf]
    refine ⟨by decide, by decide, ⟨0, by decide, by rw [hbm0]; exact BitVec.getLsbD_zero⟩,
      fun s _ _ => by rw [hbm0]; exact BitVec.getLsbD_zero⟩
  have hSlab : witHeapState.SlabMetaWf := by
    refine ⟨fun sc => ⟨?_, List.nodup_nil, by simp [witHeapState, witHdr], fun i => ?_⟩,
      fun k _ _ => by simp [witHeapState, witHdr]⟩
    · dsimp only [PageDll, witHeapState]
      have hlt : sc.val < numClasses := sc.isLt
      simp [List.getD_eq_getElem?_getD, hlt]
    · simp only [witHeapState, List.not_mem_nil, false_iff, not_and]
      intro hi _ _
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0; simp [witPm0]
  have hBuddy : witHeapState.BuddyMetaWf := by
    refine ⟨hBlock, fun k => ⟨?_, List.nodup_nil, by simp [witHeapState, witHdr], fun i => ?_⟩,
      fun k _ _ => by simp [witHeapState, witHdr], hSlab⟩
    · dsimp only [PageDll, witHeapState]
      have hlt : k.val < numOrders := k.isLt
      simp [List.getD_eq_getElem?_getD, hlt]
    · simp only [witHeapState, List.not_mem_nil, false_iff, not_and]
      intro hi hs _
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
  have hFree : witHeapState.hdr.free_pages.toNat = freePagesCount witHeapState.pages := by decide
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
  exact ⟨⟨hLay, hBuddy, hCov, hNoB, hFree⟩, hSFB, hLD⟩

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
      | zero => rfl
      | succ k ih => simp [slabSlots, ih, sep_emp]
    change (emp ⋆ pageMem witDataBase 0 witPm0) = emp
    dsimp only [pageMem]
    have hstEq : witPm0.state = 3#8 := rfl
    have hscEq : witPm0.sc_or_ord.toNat = 3 := rfl
    have hne31 : (3#8 : BitVec 8) ≠ pageFree := by decide
    have h3eq : (3#8 : BitVec 8) = pageSlab := rfl
    rw [hstEq, ite_eq_right hne31, ite_eq_left h3eq,
      hscEq, hbm0, show slabStride 3 = 64 from rfl, show slabCount 3 = 64 from rfl, hSlEmp,
      show pageSize - 64 * 64 = 0 from rfl, region_zero_eq_emp, sep_emp, sep_emp]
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
      dsimp only [witHeapState, HeapState.numPages, witHdr]
      rw [witInitPad_zero]; decide
    rw [hts, hDataEmp]
    dsimp only [witHeapState, witHdr, pageMetaArray, pageMetaCell]
    rw [witInitPad_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
      region_zero_eq_emp, region_zero_eq_emp, emp_sep, sep_emp, sep_emp, sep_emp]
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
    by
    dsimp only [regionsMem, witMhState, witReg0]; rw [sep_emp]; exact hAlloc
  have hDisjMH : ((((mM0.union mM1).union mM2).union mM3).union mM4).inter
      ((((mH0.union mH1).union mH2).union mH3).union mH4) = ∅ := by
    rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]; intro k hk
    rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hk
    have h1 := hrM04 k hk.1; have h2 := hr04 k hk.2; omega
  let mMH := ((((mM0.union mM1).union mM2).union mM3).union mM4).union
    ((((mH0.union mH1).union mH2).union mH3).union mH4)
  have hmMhMem : mheapMem witRt witMhState mMH :=
    sep_iff.mpr ⟨_, _, rfl, hDisjMH, hmM04, hRegsMem⟩
  have hMhWf : witMhState.Wf := by
    refine ⟨by decide, hMhHL, hMhBL, hMhEL, (fun h => by cases h), (fun _ => by decide),
      fun i j hi hj _ => ?_, fun i hi => ?_⟩
    · simp only [witMhState, List.length_singleton] at hi hj; omega
    · have hi0 : i = 0 := by simp only [witMhState, List.length_singleton] at hi; omega
      subst hi0
      have hpc := witPoolCap_val
      have hpad := witInitPad_zero
      simp only [witMhState, List.getElem_cons_zero, witReg0, RegionEntry.Wf, RegionEntry.contains]
      refine ⟨⟨fun h => by
          have := congrArg BitVec.toNat h
          rw [hb0, show (0#64 : BitVec 64).toNat = 0 from rfl] at this; omega,
        by rw [hpad, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero],
        by omega, by omega, by rw [hpad, hpc]; decide, fun q c hlv => ?_⟩,
        rfl, rfl, rfl⟩
      obtain ⟨k, hk, rfl, rfl⟩ := witLive_of_some hlv
      have hsk := witSlot_toNat k hk
      exact ⟨by omega, by omega⟩
  have hMLive : multiLive [witReg0] = witLive := by
    funext q; dsimp only [multiLive, witReg0]
    cases witLive q <;> rfl
  refine ⟨mMH, ⟨witMhState, hMhWf, rfl, hMLive, hmMhMem⟩, fun k hk => ?_⟩
  dsimp only [mMH] at hk
  rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hk
  rcases hk with h1 | h2
  · left; exact hrM04 k h1
  · right; exact hr04 k h2

private theorem witSlotObj_exists_inRange (k : Nat) (hk : k < 64)
    (o : LkHeapObj) (hcap : o.cap = 64)
    (hpay : ∃ mP : Mem 64, o.pay.atPtr (witSlot k) 64 mP ∧
      InRange ((witSlot k).toNat + 8) ((witSlot k).toNat + 64) mP) :
    ∃ m : Mem 64, o.atPtr (witSlot k) m ∧
      InRange (witBase.toNat + 320 + k * 64) (witBase.toNat + 320 + (k + 1) * 64) m := by
  have hsk := witSlot_toNat k hk
  have hb0 := witBase_toNat
  obtain ⟨mH, hmH, hrH⟩ := hdr_exists_inRange (witSlot k) o.hdr (by omega)
  obtain ⟨mP, hmP, hrP⟩ := hpay
  obtain ⟨hm, hr⟩ := sep_adj hmH hmP hrH hrP (by omega) (by omega) (by omega)
  exact ⟨mH.union mP, by dsimp only [LkHeapObj.atPtr]; rw [hcap]; exact hm,
    fun x hx => by have := hr x hx; omega⟩

private theorem witCtorPay_exists (k : Nat) (hk : k < 64) (objs : List (BitVec 64))
    (sc : List UInt8) (hfit : 8 + objs.length * 8 + sc.length ≤ 64) :
    ∃ mP : Mem 64, (LkObjPayload.ctor objs sc).atPtr (witSlot k) 64 mP ∧
      InRange ((witSlot k).toNat + 8) ((witSlot k).toNat + 64) mP := by
  have hsk := witSlot_toNat k hk
  have hp8 := bv_add_ofNat_toNat (p := witSlot k) (d := 8) (by omega)
  have hps := bv_add_ofNat_toNat (p := witSlot k) (d := 8 + objs.length * 8) (by omega)
  have hpe := bv_add_ofNat_toNat (p := witSlot k) (d := 8 + objs.length * 8 + sc.length) (by omega)
  obtain ⟨m1, hm1, hr1⟩ := array64_exists_inRange objs (witSlot k + 8#64) (by rw [hp8]; omega)
  obtain ⟨m2, hm2, hr2⟩ := bytes_exists_inRange (witSlot k + BitVec.ofNat 64 (8 + objs.length * 8))
    sc (by rw [hps]; omega)
  obtain ⟨m3, hm3, hr3⟩ := region_exists_inRange
    (witSlot k + BitVec.ofNat 64 (8 + objs.length * 8 + sc.length))
    (64 - (8 + objs.length * 8 + sc.length)) (by rw [hpe]; omega)
  rw [hp8] at hr1; rw [hps] at hr2; rw [hpe] at hr3
  obtain ⟨hm12, hr12⟩ := sep_adj hm1 hm2 hr1 hr2 (by omega) (by omega) (by omega)
  obtain ⟨hm123, hr123⟩ := sep_adj hm12 hm3 hr12 hr3 (by omega) (by omega) (by omega)
  exact ⟨(m1.union m2).union m3, hm123, fun x hx => by have := hr123 x hx; omega⟩

private theorem witSlotNe (a b : Nat) (ha : a < 12) (hb : b < 12) (hne : a ≠ b) :
    witSlot a ≠ witSlot b := by
  intro hEq; have := congrArg BitVec.toNat hEq
  rw [witSlot_toNat a (by omega), witSlot_toNat b (by omega)] at this; omega

private theorem witH0_lookup :
    witH0 (witSlot 3) = some witObjDecl ∧ witH0 (witSlot 4) = some witObjAxVal ∧
    witH0 (witSlot 5) = some witObjCVal ∧ witH0 (witSlot 6) = some witObjName ∧
    witH0 (witSlot 7) = some witObjStr ∧ witH0 (witSlot 8) = some witObjTy ∧
    witH0 (witSlot 9) = some witObjTemp ∧ witH0 (witSlot 10) = some witObjMpz := by
  have ne := witSlotNe
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [witH0]; simp [LkHeapMap.insert, ne 3 10 (by decide) (by decide) (by decide),
      ne 3 9 (by decide) (by decide) (by decide), ne 3 8 (by decide) (by decide) (by decide),
      ne 3 7 (by decide) (by decide) (by decide), ne 3 6 (by decide) (by decide) (by decide),
      ne 3 5 (by decide) (by decide) (by decide), ne 3 4 (by decide) (by decide) (by decide)]
  · dsimp only [witH0]; simp [LkHeapMap.insert, ne 4 10 (by decide) (by decide) (by decide),
      ne 4 9 (by decide) (by decide) (by decide), ne 4 8 (by decide) (by decide) (by decide),
      ne 4 7 (by decide) (by decide) (by decide), ne 4 6 (by decide) (by decide) (by decide),
      ne 4 5 (by decide) (by decide) (by decide)]
  · dsimp only [witH0]; simp [LkHeapMap.insert, ne 5 10 (by decide) (by decide) (by decide),
      ne 5 9 (by decide) (by decide) (by decide), ne 5 8 (by decide) (by decide) (by decide),
      ne 5 7 (by decide) (by decide) (by decide), ne 5 6 (by decide) (by decide) (by decide)]
  · dsimp only [witH0]; simp [LkHeapMap.insert, ne 6 10 (by decide) (by decide) (by decide),
      ne 6 9 (by decide) (by decide) (by decide), ne 6 8 (by decide) (by decide) (by decide),
      ne 6 7 (by decide) (by decide) (by decide)]
  · dsimp only [witH0]; simp [LkHeapMap.insert, ne 7 10 (by decide) (by decide) (by decide),
      ne 7 9 (by decide) (by decide) (by decide), ne 7 8 (by decide) (by decide) (by decide)]
  · dsimp only [witH0]; simp [LkHeapMap.insert, ne 8 10 (by decide) (by decide) (by decide),
      ne 8 9 (by decide) (by decide) (by decide)]
  · dsimp only [witH0]; simp [LkHeapMap.insert, ne 9 10 (by decide) (by decide) (by decide)]
  · dsimp only [witH0]; simp [LkHeapMap.insert]

private theorem witH0_objs_exists :
    ∃ mObjs : Mem 64,
      lkHeapObjsMem witH0 witAddrsH mObjs ∧
      InRange (witBase.toNat + 320 + 3 * 64) (witBase.toNat + 320 + 12 * 64) mObjs := by
  have hb0 := witBase_toNat
  obtain ⟨m3, hm3, hr3⟩ := witSlotObj_exists_inRange 3 (by decide) witObjDecl rfl
    (witCtorPay_exists 3 (by decide) _ _ (by decide))
  obtain ⟨m4, hm4, hr4⟩ := witSlotObj_exists_inRange 4 (by decide) witObjAxVal rfl
    (witCtorPay_exists 4 (by decide) _ _ (by decide))
  obtain ⟨m5, hm5, hr5⟩ := witSlotObj_exists_inRange 5 (by decide) witObjCVal rfl
    (witCtorPay_exists 5 (by decide) _ _ (by decide))
  have hnh : (scalarToBytes i64 (LkName.str .anonymous [65]).hash).length = 8 := by
    unfold scalarToBytes; exact Int.toBytes_length _ _
  obtain ⟨m6, hm6, hr6⟩ := witSlotObj_exists_inRange 6 (by decide) witObjName rfl
    (witCtorPay_exists 6 (by decide) _ _ (by rw [hnh]; decide))
  obtain ⟨m7, hm7, hr7⟩ := witSlotObj_exists_inRange 7 (by decide) witObjStr rfl (by
    have hsk := witSlot_toNat 7 (by decide)
    have hp8 := bv_add_ofNat_toNat (p := witSlot 7) (d := 8) (by omega)
    have hp16 := bv_add_ofNat_toNat (p := witSlot 7) (d := 16) (by omega)
    have hp24 := bv_add_ofNat_toNat (p := witSlot 7) (d := 24) (by omega)
    have hp32 := bv_add_ofNat_toNat (p := witSlot 7) (d := 32) (by omega)
    have hp34 := bv_add_ofNat_toNat (p := witSlot 7) (d := 34) (by omega)
    obtain ⟨a1, ha1, r1⟩ := cell64_exists_inRange (witSlot 7 + 8#64) 2#64 (by rw [hp8]; omega)
    obtain ⟨a2, ha2, r2⟩ := cell64_exists_inRange (witSlot 7 + 16#64) 2#64 (by rw [hp16]; omega)
    obtain ⟨a3, ha3, r3⟩ := cell64_exists_inRange (witSlot 7 + 24#64) 1#64 (by rw [hp24]; omega)
    have hlen2 : ([65, 0] : List UInt8).length = 2 := rfl
    obtain ⟨a4, ha4, r4⟩ := bytes_exists_inRange (witSlot 7 + 32#64) [65, 0]
      (by rw [hp32, hlen2]; omega)
    obtain ⟨a5, ha5, r5⟩ := region_exists_inRange (witSlot 7 + BitVec.ofNat 64 34) 30
      (by rw [hp34]; omega)
    rw [hp8] at r1; rw [hp16] at r2; rw [hp24] at r3; rw [hp32, hlen2] at r4; rw [hp34] at r5
    obtain ⟨ha12, r12⟩ := sep_adj ha1 ha2 r1 r2 (by omega) (by omega) (by omega)
    obtain ⟨ha13, r13⟩ := sep_adj ha12 ha3 r12 r3 (by omega) (by omega) (by omega)
    obtain ⟨ha14, r14⟩ := sep_adj ha13 ha4 r13 r4 (by omega) (by omega) (by omega)
    obtain ⟨ha15, r15⟩ := sep_adj ha14 ha5 r14 r5 (by omega) (by omega) (by omega)
    exact ⟨_, by dsimp only [witObjStr, LkObjPayload.atPtr]; exact ha15,
      fun x hx => by have := r15 x hx; omega⟩)
  have hed : (scalarToBytes i64 (LkExpr.sort .zero).data).length = 8 := by
    unfold scalarToBytes; exact Int.toBytes_length _ _
  obtain ⟨m8, hm8, hr8⟩ := witSlotObj_exists_inRange 8 (by decide) witObjTy rfl
    (witCtorPay_exists 8 (by decide) _ _ (by rw [hed]; decide))
  obtain ⟨m9, hm9, hr9⟩ := witSlotObj_exists_inRange 9 (by decide) witObjTemp rfl
    (witCtorPay_exists 9 (by decide) _ _ (by rw [hed]; decide))
  have hs10 := witSlot_toNat 10 (by decide)
  have hs11 := witSlot_toNat 11 (by decide)
  obtain ⟨m10H, hm10H, hr10H⟩ := hdr_exists_inRange (witSlot 10) witObjMpz.hdr (by omega)
  have hp10_8 := bv_add_ofNat_toNat (p := witSlot 10) (d := 8) (by omega)
  have hp10_12 := bv_add_ofNat_toNat (p := witSlot 10) (d := 12) (by omega)
  have hp10_16 := bv_add_ofNat_toNat (p := witSlot 10) (d := 16) (by omega)
  have hp10_24 := bv_add_ofNat_toNat (p := witSlot 10) (d := 24) (by omega)
  have hp11_8 := bv_add_ofNat_toNat (p := witSlot 11) (d := 1 * 8) (by omega)
  have hlen1 : ([0x0000000100000000#64] : List (BitVec 64)).length = 1 := rfl
  obtain ⟨z1, hz1, rz1⟩ := cell32_exists_inRange (witSlot 10 + 8#64) 1#32 (by rw [hp10_8]; omega)
  obtain ⟨z2, hz2, rz2⟩ := cell32_exists_inRange (witSlot 10 + 12#64) 1#32 (by rw [hp10_12]; omega)
  obtain ⟨z3, hz3, rz3⟩ := cell64_exists_inRange (witSlot 10 + 16#64) (witSlot 11)
    (by rw [hp10_16]; omega)
  obtain ⟨z4, hz4, rz4⟩ := region_exists_inRange (witSlot 10 + 24#64) 40 (by rw [hp10_24]; omega)
  obtain ⟨z5, hz5, rz5⟩ := array64_exists_inRange [0x0000000100000000#64] (witSlot 11)
    (by rw [hlen1]; omega)
  obtain ⟨z6, hz6, rz6⟩ := region_exists_inRange (witSlot 11 + BitVec.ofNat 64 (1 * 8)) 56
    (by rw [hp11_8]; omega)
  rw [hp10_8] at rz1; rw [hp10_12] at rz2; rw [hp10_16] at rz3; rw [hp10_24] at rz4
  rw [hp11_8] at rz6; simp only [List.length_singleton] at rz5
  obtain ⟨hz12, rz12⟩ := sep_adj hz1 hz2 rz1 rz2 (by omega) (by omega) (by omega)
  obtain ⟨hz13, rz13⟩ := sep_adj hz12 hz3 rz12 rz3 (by omega) (by omega) (by omega)
  obtain ⟨hz14, rz14⟩ := sep_adj hz13 hz4 rz13 rz4 (by omega) (by omega) (by omega)
  obtain ⟨hz56, rz56⟩ := sep_adj hz5 hz6 rz5 rz6 (by omega) (by omega) (by omega)
  obtain ⟨hz16, rz16⟩ := sep_adj hz14 hz56 rz14 rz56 (by omega) (by omega) (by omega)
  obtain ⟨hm10, hr10⟩ := sep_adj hm10H hz16 hr10H rz16 (by omega) (by omega) (by omega)
  have hm10Obj : witObjMpz.atPtr (witSlot 10)
      (m10H.union ((((z1.union z2).union z3).union z4).union (z5.union z6))) := by
    dsimp only [LkHeapObj.atPtr, witObjMpz, LkObjPayload.atPtr]
    dsimp only [witObjMpz] at hm10
    rw [ite_eq_right (fun h => by
      have := congrArg BitVec.toNat h
      rw [show (0#64 : BitVec 64).toNat = 0 from rfl] at this; omega)]
    exact hm10
  have hInMono : ∀ {lo1 hi1 lo2 hi2 : Nat} {m : Mem 64}, InRange lo1 hi1 m →
      lo2 ≤ lo1 → hi1 ≤ hi2 → InRange lo2 hi2 m := fun h h1 h2 k hk => by have := h k hk; omega
  have hr10' : InRange (witBase.toNat + 320 + 10 * 64) (witBase.toNat + 320 + 12 * 64)
      (m10H.union ((((z1.union z2).union z3).union z4).union (z5.union z6))) :=
    hInMono hr10 (by omega) (by omega)
  obtain ⟨hm34, hr34⟩ := sep_adj hm3 hm4 hr3 hr4 (by omega) (by omega) (by omega)
  obtain ⟨hm35, hr35⟩ := sep_adj hm34 hm5 hr34 hr5 (by omega) (by omega) (by omega)
  obtain ⟨hm36, hr36⟩ := sep_adj hm35 hm6 hr35 hr6 (by omega) (by omega) (by omega)
  obtain ⟨hm37, hr37⟩ := sep_adj hm36 hm7 hr36 hr7 (by omega) (by omega) (by omega)
  obtain ⟨hm38, hr38⟩ := sep_adj hm37 hm8 hr37 hr8 (by omega) (by omega) (by omega)
  obtain ⟨hm39, hr39⟩ := sep_adj hm38 hm9 hr38 hr9 (by omega) (by omega) (by omega)
  obtain ⟨hmAll, hrAll⟩ := sep_adj hm39 hm10Obj hr39 hr10' (by omega) (by omega) (by omega)
  obtain ⟨h3, h4, h5, h6, h7, h8, h9, h10⟩ := witH0_lookup
  refine ⟨_, ?_, hrAll⟩
  dsimp only [lkHeapObjsMem, witAddrsH]
  rw [h3, h4, h5, h6, h7, h8, h9, h10]
  fperm hmAll

private theorem witSlot_ops_env_ctx_meta_exists :
    ∃ (mMeta mOps mEnv mCtx : Mem 64),
      lkRtMetaMem witRt witRm0 mMeta ∧
      InRange (witRt.toNat + 1552) (witRt.toNat + 1600) mMeta ∧
      lkAddDeclTcOpsMem (witSlot 0) witAddrs.checkFn witAddrs.ensureSortFn witAddrs.isPropFn
        witAddrs.isDefEqFn witAddrs.addIndFn witAddrs.tcCtx 0#32 0#32 mOps ∧
      InRange (witBase.toNat + 320) (witBase.toNat + 320 + 56) mOps ∧
      lkEnvFullMem (witSlot 1) 0#64 0#64 0#64 0#64 0#32 0#32 0#64 0#64 0#64 mEnv ∧
      InRange (witBase.toNat + 320 + 64) (witBase.toNat + 320 + 128) mEnv ∧
      witExtFrame mCtx ∧
      InRange (witBase.toNat + 320 + 128) (witBase.toNat + 320 + 168) mCtx := by
  have hrt0 := witRt_toNat
  have hb0 := witBase_toNat
  have hM0 := bv_add_ofNat_toNat (p := witRt) (d := 1552) (by omega)
  have hM1 := bv_add_ofNat_toNat (p := witRt) (d := 1560) (by omega)
  have hM2 := bv_add_ofNat_toNat (p := witRt) (d := 1568) (by omega)
  have hM3 := bv_add_ofNat_toNat (p := witRt) (d := 1576) (by omega)
  have hM4 := bv_add_ofNat_toNat (p := witRt) (d := 1584) (by omega)
  have hM5 := bv_add_ofNat_toNat (p := witRt) (d := 1592) (by omega)
  obtain ⟨r0, hr0, br0⟩ := cell64_exists_inRange (witRt + 1552#64) 0#64 (by rw [hM0]; omega)
  obtain ⟨r1, hr1, br1⟩ := cell64_exists_inRange (witRt + 1560#64) 0#64 (by rw [hM1]; omega)
  obtain ⟨r2, hr2, br2⟩ := cell64_exists_inRange (witRt + 1568#64) 0#64 (by rw [hM2]; omega)
  obtain ⟨r3, hr3, br3⟩ := cell64_exists_inRange (witRt + 1576#64) 0#64 (by rw [hM3]; omega)
  obtain ⟨r4, hr4, br4⟩ := cell64_exists_inRange (witRt + 1584#64) 0#64 (by rw [hM4]; omega)
  obtain ⟨r5, hr5, br5⟩ := cell64_exists_inRange (witRt + 1592#64) 0#64 (by rw [hM5]; omega)
  rw [hM0] at br0; rw [hM1] at br1; rw [hM2] at br2
  rw [hM3] at br3; rw [hM4] at br4; rw [hM5] at br5
  obtain ⟨hmR1, br01⟩ := sep_adj hr0 hr1 br0 br1 (by omega) (by omega) (by omega)
  obtain ⟨hmR2, br02⟩ := sep_adj hmR1 hr2 br01 br2 (by omega) (by omega) (by omega)
  obtain ⟨hmR3, br03⟩ := sep_adj hmR2 hr3 br02 br3 (by omega) (by omega) (by omega)
  obtain ⟨hmR4, br04⟩ := sep_adj hmR3 hr4 br03 br4 (by omega) (by omega) (by omega)
  obtain ⟨hmR5, br05⟩ := sep_adj hmR4 hr5 br04 br5 (by omega) (by omega) (by omega)
  have hs0 := witSlot_toNat 0 (by decide)
  have hO1 := bv_add_ofNat_toNat (p := witSlot 0) (d := 8) (by omega)
  have hO2 := bv_add_ofNat_toNat (p := witSlot 0) (d := 16) (by omega)
  have hO3 := bv_add_ofNat_toNat (p := witSlot 0) (d := 24) (by omega)
  have hO4 := bv_add_ofNat_toNat (p := witSlot 0) (d := 32) (by omega)
  have hO5 := bv_add_ofNat_toNat (p := witSlot 0) (d := 40) (by omega)
  have hO6 := bv_add_ofNat_toNat (p := witSlot 0) (d := 48) (by omega)
  have hO7 := bv_add_ofNat_toNat (p := witSlot 0) (d := 52) (by omega)
  obtain ⟨o0, ho0, bo0⟩ := cell64_exists_inRange (witSlot 0) witAddrs.checkFn (by omega)
  obtain ⟨o1, ho1, bo1⟩ :=
    cell64_exists_inRange (witSlot 0 + 8#64) witAddrs.ensureSortFn (by rw [hO1]; omega)
  obtain ⟨o2, ho2, bo2⟩ :=
    cell64_exists_inRange (witSlot 0 + 16#64) witAddrs.isPropFn (by rw [hO2]; omega)
  obtain ⟨o3, ho3, bo3⟩ :=
    cell64_exists_inRange (witSlot 0 + 24#64) witAddrs.isDefEqFn (by rw [hO3]; omega)
  obtain ⟨o4, ho4, bo4⟩ :=
    cell64_exists_inRange (witSlot 0 + 32#64) witAddrs.addIndFn (by rw [hO4]; omega)
  obtain ⟨o5, ho5, bo5⟩ :=
    cell64_exists_inRange (witSlot 0 + 40#64) witAddrs.tcCtx (by rw [hO5]; omega)
  obtain ⟨o6, ho6, bo6⟩ := cell32_exists_inRange (witSlot 0 + 48#64) 0#32 (by rw [hO6]; omega)
  obtain ⟨o7, ho7, bo7⟩ := cell32_exists_inRange (witSlot 0 + 52#64) 0#32 (by rw [hO7]; omega)
  rw [hO1] at bo1; rw [hO2] at bo2; rw [hO3] at bo3; rw [hO4] at bo4
  rw [hO5] at bo5; rw [hO6] at bo6; rw [hO7] at bo7
  obtain ⟨hmO1, bo01⟩ := sep_adj ho0 ho1 bo0 bo1 (by omega) (by omega) (by omega)
  obtain ⟨hmO2, bo02⟩ := sep_adj hmO1 ho2 bo01 bo2 (by omega) (by omega) (by omega)
  obtain ⟨hmO3, bo03⟩ := sep_adj hmO2 ho3 bo02 bo3 (by omega) (by omega) (by omega)
  obtain ⟨hmO4, bo04⟩ := sep_adj hmO3 ho4 bo03 bo4 (by omega) (by omega) (by omega)
  obtain ⟨hmO5, bo05⟩ := sep_adj hmO4 ho5 bo04 bo5 (by omega) (by omega) (by omega)
  obtain ⟨hmO6, bo06⟩ := sep_adj hmO5 ho6 bo05 bo6 (by omega) (by omega) (by omega)
  obtain ⟨hmO7, bo07⟩ := sep_adj hmO6 ho7 bo06 bo7 (by omega) (by omega) (by omega)
  have hs1 := witSlot_toNat 1 (by decide)
  have hE1 := bv_add_ofNat_toNat (p := witSlot 1) (d := 8) (by omega)
  have hE2 := bv_add_ofNat_toNat (p := witSlot 1) (d := 16) (by omega)
  have hE3 := bv_add_ofNat_toNat (p := witSlot 1) (d := 24) (by omega)
  have hE4 := bv_add_ofNat_toNat (p := witSlot 1) (d := 32) (by omega)
  have hE5 := bv_add_ofNat_toNat (p := witSlot 1) (d := 36) (by omega)
  have hE6 := bv_add_ofNat_toNat (p := witSlot 1) (d := 40) (by omega)
  have hE7 := bv_add_ofNat_toNat (p := witSlot 1) (d := 48) (by omega)
  have hE8 := bv_add_ofNat_toNat (p := witSlot 1) (d := 56) (by omega)
  obtain ⟨e0, he0, be0⟩ := cell64_exists_inRange (witSlot 1) 0#64 (by omega)
  obtain ⟨e1, he1, be1⟩ := cell64_exists_inRange (witSlot 1 + 8#64) 0#64 (by rw [hE1]; omega)
  obtain ⟨e2, he2, be2⟩ := cell64_exists_inRange (witSlot 1 + 16#64) 0#64 (by rw [hE2]; omega)
  obtain ⟨e3, he3, be3⟩ := cell64_exists_inRange (witSlot 1 + 24#64) 0#64 (by rw [hE3]; omega)
  obtain ⟨e4, he4, be4⟩ := cell32_exists_inRange (witSlot 1 + 32#64) 0#32 (by rw [hE4]; omega)
  obtain ⟨e5, he5, be5⟩ := cell32_exists_inRange (witSlot 1 + 36#64) 0#32 (by rw [hE5]; omega)
  obtain ⟨e6, he6, be6⟩ := cell64_exists_inRange (witSlot 1 + 40#64) 0#64 (by rw [hE6]; omega)
  obtain ⟨e7, he7, be7⟩ := cell64_exists_inRange (witSlot 1 + 48#64) 0#64 (by rw [hE7]; omega)
  obtain ⟨e8, he8, be8⟩ := cell64_exists_inRange (witSlot 1 + 56#64) 0#64 (by rw [hE8]; omega)
  rw [hE1] at be1; rw [hE2] at be2; rw [hE3] at be3; rw [hE4] at be4
  rw [hE5] at be5; rw [hE6] at be6; rw [hE7] at be7; rw [hE8] at be8
  obtain ⟨hmE1, be01⟩ := sep_adj he0 he1 be0 be1 (by omega) (by omega) (by omega)
  obtain ⟨hmE2, be02⟩ := sep_adj hmE1 he2 be01 be2 (by omega) (by omega) (by omega)
  obtain ⟨hmE3, be03⟩ := sep_adj hmE2 he3 be02 be3 (by omega) (by omega) (by omega)
  obtain ⟨hmE4, be04⟩ := sep_adj hmE3 he4 be03 be4 (by omega) (by omega) (by omega)
  obtain ⟨hmE5, be05⟩ := sep_adj hmE4 he5 be04 be5 (by omega) (by omega) (by omega)
  obtain ⟨hmE6, be06⟩ := sep_adj hmE5 he6 be05 be6 (by omega) (by omega) (by omega)
  obtain ⟨hmE7, be07⟩ := sep_adj hmE6 he7 be06 be7 (by omega) (by omega) (by omega)
  obtain ⟨hmE8, be08⟩ := sep_adj hmE7 he8 be07 be8 (by omega) (by omega) (by omega)
  have hs2 := witSlot_toNat 2 (by decide)
  have hC1 := bv_add_ofNat_toNat (p := witSlot 2) (d := 8) (by omega)
  obtain ⟨c0, hc0, bc0⟩ := cell64_exists_inRange (witSlot 2) 0x0000000200000000#64 (by omega)
  obtain ⟨c1, hc1, bc1⟩ := region_exists_inRange (witSlot 2 + 8#64) 32 (by rw [hC1]; omega)
  rw [hC1] at bc1
  obtain ⟨hmC, bc01⟩ := sep_adj hc0 hc1 bc0 bc1 (by omega) (by omega) (by omega)
  have hInMono : ∀ {lo1 hi1 lo2 hi2 : Nat} {m : Mem 64}, InRange lo1 hi1 m →
      lo2 ≤ lo1 → hi1 ≤ hi2 → InRange lo2 hi2 m := fun h h1 h2 k hk => by have := h k hk; omega
  exact ⟨_, _, _, _, hmR5, hInMono br05 (by omega) (by omega),
    hmO7, hInMono bo07 (by omega) (by omega),
    hmE8, hInMono be08 (by omega) (by omega),
    hmC, hInMono bc01 (by omega) (by omega)⟩

private theorem hdr_toWord_setWidth32 (hdr : LeanObjHdr) : hdr.toWord.setWidth 32 = hdr.rc := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [LeanObjHdr.toWord, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  have h48 : i < 48 := by omega
  have h56 : i < 56 := by omega
  have h64 : i < 64 := by omega
  simp [h48, h56, h64]

private theorem hdr_rc_zero_of_cell64_lo32_zero {p v : BitVec 64} {hdr : LeanObjHdr}
    {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (hLo : v.setWidth 32 = 0#32)
    (hc : (cell64 p v ⋆ R1) m) (hh : (LeanObjHdr.bytesRep.atPtr p hdr ⋆ R2) m) :
    hdr.rc = 0#32 := by
  have hEq := upCell64_det ⟨R1, hc⟩
    ⟨R2, (rfl : LeanObjHdr.bytesRep.atPtr p hdr = cell64 p hdr.toWord) ▸ hh⟩
  change v = hdr.toWord at hEq
  rw [← hdr_toWord_setWidth32 hdr, ← hEq, hLo]

private theorem witSlotProps (k : Nat) (hk : k < 12) :
    witSlot k ≠ 0#64 ∧ isTaggedScalar (witSlot k) = false ∧ (witSlot k).toNat % 16 = 0 ∧
    witLive (witSlot k) = some 64 := by
  have hsk := witSlot_toNat k (by omega)
  refine ⟨fun h => by
      have := congrArg BitVec.toNat h
      rw [show (0#64 : BitVec 64).toNat = 0 from rfl] at this; omega,
    ?_, by omega, witLive_slot k (by omega)⟩
  dsimp only [isTaggedScalar]; rw [bne_eq_false_iff_eq]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, show (0#64 : BitVec 64).toNat = 0 from rfl]; omega

private theorem witH0_cases (p : BitVec 64) (o : LkHeapObj) (hp : witH0 p = some o) :
    (p = witSlot 3 ∧ o = witObjDecl) ∨ (p = witSlot 4 ∧ o = witObjAxVal) ∨
    (p = witSlot 5 ∧ o = witObjCVal) ∨ (p = witSlot 6 ∧ o = witObjName) ∨
    (p = witSlot 7 ∧ o = witObjStr) ∨ (p = witSlot 8 ∧ o = witObjTy) ∨
    (p = witSlot 9 ∧ o = witObjTemp) ∨ (p = witSlot 10 ∧ o = witObjMpz) := by
  dsimp only [witH0, LkHeapMap.insert, LkHeapMap.empty] at hp
  by_cases h10 : p = witSlot 10
  · rw [ite_eq_left h10] at hp; injection hp with ho; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr ⟨h10, ho.symm⟩))))))
  rw [ite_eq_right h10] at hp
  by_cases h9 : p = witSlot 9
  · rw [ite_eq_left h9] at hp; injection hp with ho; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl ⟨h9, ho.symm⟩))))))
  rw [ite_eq_right h9] at hp
  by_cases h8 : p = witSlot 8
  · rw [ite_eq_left h8] at hp; injection hp with ho; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨h8, ho.symm⟩)))))
  rw [ite_eq_right h8] at hp
  by_cases h7 : p = witSlot 7
  · rw [ite_eq_left h7] at hp; injection hp with ho; exact Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨h7, ho.symm⟩))))
  rw [ite_eq_right h7] at hp
  by_cases h6 : p = witSlot 6
  · rw [ite_eq_left h6] at hp; injection hp with ho; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h6,
      ho.symm⟩)))
  rw [ite_eq_right h6] at hp
  by_cases h5 : p = witSlot 5
  · rw [ite_eq_left h5] at hp; injection hp with ho; exact Or.inr (Or.inr (Or.inl ⟨h5, ho.symm⟩))
  rw [ite_eq_right h5] at hp
  by_cases h4 : p = witSlot 4
  · rw [ite_eq_left h4] at hp; injection hp with ho; exact Or.inr (Or.inl ⟨h4, ho.symm⟩)
  rw [ite_eq_right h4] at hp
  by_cases h3 : p = witSlot 3
  · rw [ite_eq_left h3] at hp; injection hp with ho; exact Or.inl ⟨h3, ho.symm⟩
  rw [ite_eq_right h3] at hp; cases hp

private theorem witH0_wf_bundle :
    witAddrsH.Nodup ∧
    (∀ p, (∃ o, witH0 p = some o) ↔ p ∈ witAddrsH) ∧
    (∀ p o, witH0 p = some o → o.hdr.rc = 1#32 ∧ lkRcIsStickyDrop o.hdr.rc = false) ∧
    (∀ p o, witH0 p = some o →
      p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p.toNat % 16 = 0 ∧
      o.hdr.rc ≠ 0#32 ∧ witLive p = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧ LkObjCsSzWf o ∧
      (∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
        mpD ≠ 0#64 ∧ mpD ≠ p ∧ witLive mpD = some lcap)) := by
  have ne := witSlotNe
  have hNd : witAddrsH.Nodup := by
    dsimp only [witAddrsH]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨ne 3 4 (by decide) (by decide) (by decide), ne 3 5 (by decide) (by decide) (by decide),
            ne 3 6 (by decide) (by decide) (by decide), ne 3 7 (by decide) (by decide) (by decide),
            ne 3 8 (by decide) (by decide) (by decide), ne 3 9 (by decide) (by decide) (by decide),
            ne 3 10 (by decide) (by decide) (by decide)⟩,
           ⟨ne 4 5 (by decide) (by decide) (by decide), ne 4 6 (by decide) (by decide) (by decide),
            ne 4 7 (by decide) (by decide) (by decide), ne 4 8 (by decide) (by decide) (by decide),
            ne 4 9 (by decide) (by decide) (by decide),
              ne 4 10 (by decide) (by decide) (by decide)⟩,
           ⟨ne 5 6 (by decide) (by decide) (by decide), ne 5 7 (by decide) (by decide) (by decide),
            ne 5 8 (by decide) (by decide) (by decide), ne 5 9 (by decide) (by decide) (by decide),
            ne 5 10 (by decide) (by decide) (by decide)⟩,
           ⟨ne 6 7 (by decide) (by decide) (by decide), ne 6 8 (by decide) (by decide) (by decide),
            ne 6 9 (by decide) (by decide) (by decide),
              ne 6 10 (by decide) (by decide) (by decide)⟩,
           ⟨ne 7 8 (by decide) (by decide) (by decide), ne 7 9 (by decide) (by decide) (by decide),
            ne 7 10 (by decide) (by decide) (by decide)⟩,
           ⟨ne 8 9 (by decide) (by decide) (by decide),
             ne 8 10 (by decide) (by decide) (by decide)⟩,
           ne 9 10 (by decide) (by decide) (by decide)⟩
  obtain ⟨h3, h4, h5, h6, h7, h8, h9, h10⟩ := witH0_lookup
  have hDom : ∀ p, (∃ o, witH0 p = some o) ↔ p ∈ witAddrsH := by
    intro p; constructor
    · rintro ⟨o, ho⟩
      rcases witH0_cases p o ho with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
        ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [witAddrsH]
    · intro hm
      simp only [witAddrsH, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨_, h3⟩
      · exact ⟨_, h4⟩
      · exact ⟨_, h5⟩
      · exact ⟨_, h6⟩
      · exact ⟨_, h7⟩
      · exact ⟨_, h8⟩
      · exact ⟨_, h9⟩
      · exact ⟨_, h10⟩
  have hStRc : ∀ p o, witH0 p = some o → o.hdr.rc = 1#32 ∧ lkRcIsStickyDrop o.hdr.rc = false := by
    intro p o hp
    rcases witH0_cases p o hp with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
      ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨rfl, by decide⟩
  have hWf : ∀ p o, witH0 p = some o →
      p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p.toNat % 16 = 0 ∧
      o.hdr.rc ≠ 0#32 ∧ witLive p = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧ LkObjCsSzWf o ∧
      (∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
        mpD ≠ 0#64 ∧ mpD ≠ p ∧ witLive mpD = some lcap) := by
    intro p o hp
    have hnh : (scalarToBytes i64 (LkName.str .anonymous [65]).hash).length = 8 := by
      unfold scalarToBytes; exact Int.toBytes_length _ _
    have hed : (scalarToBytes i64 (LkExpr.sort .zero).data).length = 8 := by
      unfold scalarToBytes; exact Int.toBytes_length _ _
    rcases witH0_cases p o hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have sp := witSlotProps 3 (by decide)
      exact ⟨sp.1, sp.2.1, sp.2.2.1, by decide, sp.2.2.2,
        ⟨by decide, rfl, by decide, by decide, by decide⟩,
        fun _ _ h => by injection h with h1 h2; subst h1 h2; decide, fun _ _ h => by cases h⟩
    · have sp := witSlotProps 4 (by decide)
      exact ⟨sp.1, sp.2.1, sp.2.2.1, by decide, sp.2.2.2,
        ⟨by decide, rfl, by decide, by decide, by decide⟩,
        fun _ _ h => by injection h with h1 h2; subst h1 h2; decide, fun _ _ h => by cases h⟩
    · have sp := witSlotProps 5 (by decide)
      exact ⟨sp.1, sp.2.1, sp.2.2.1, by decide, sp.2.2.2,
        ⟨by decide, rfl, by decide, by decide, by decide⟩,
        fun _ _ h => by injection h with h1 h2; subst h1 h2; decide, fun _ _ h => by cases h⟩
    · have sp := witSlotProps 6 (by decide)
      exact ⟨sp.1, sp.2.1, sp.2.2.1, by decide, sp.2.2.2,
        ⟨by decide, rfl, by decide, by rw [List.length_cons, List.length_singleton, hnh]; decide,
          by decide⟩,
        fun _ _ h => by injection h with h1 h2; subst h1 h2; simp [witObjName, hnh],
        fun _ _ h => by cases h⟩
    · have sp := witSlotProps 7 (by decide)
      exact ⟨sp.1, sp.2.1, sp.2.2.1, by decide, sp.2.2.2,
        ⟨by decide, by decide, by decide, rfl, by decide, by decide⟩,
        (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
    · have sp := witSlotProps 8 (by decide)
      exact ⟨sp.1, sp.2.1, sp.2.2.1, by decide, sp.2.2.2,
        ⟨by decide, rfl, by decide, by rw [List.length_singleton, hed]; decide, by decide⟩,
        (fun _ _ h => by injection h with h1 h2; subst h1 h2; simp [witObjTy, hed]),
        (fun _ _ h => by cases h)⟩
    · have sp := witSlotProps 9 (by decide)
      exact ⟨sp.1, sp.2.1, sp.2.2.1, by decide, sp.2.2.2,
        ⟨by decide, rfl, by decide, by rw [List.length_singleton, hed]; decide, by decide⟩,
        (fun _ _ h => by injection h with h1 h2; subst h1 h2; simp [witObjTemp, witObjTy, hed]),
        (fun _ _ h => by cases h)⟩
    · have sp := witSlotProps 10 (by decide)
      have sp11 := witSlotProps 11 (by decide)
      refine ⟨sp.1, sp.2.1, sp.2.2.1, by decide, sp.2.2.2,
        ⟨by decide, by decide, by decide, fun h => absurd h sp11.1,
          fun _ => ⟨rfl, by decide, by decide, by decide⟩⟩,
        (fun _ _ h => by cases h), fun mpD lcap h => ?_⟩
      dsimp only [witObjMpz, LkObjPayload.mpzBuf?] at h
      rw [ite_eq_right sp11.1] at h
      injection h with hEq; injection hEq with h1 h2; subst h1 h2
      exact ⟨sp11.1, ne 11 10 (by decide) (by decide) (by decide), sp11.2.2.2⟩
  exact ⟨hNd, hDom, hStRc, hWf⟩

private theorem witH0_axReal :
    (LkDecl.axDecl witnessAxVal).Realizes witH0 LkPersistMap.empty (witSlot 3) := by
  obtain ⟨h3, h4, h5, h6, h7, h8, _, _⟩ := witH0_lookup
  refine ⟨witSlot 4, ⟨(witSlotProps 3 (by decide)).1, (witSlotProps 3 (by decide)).2.1,
    Or.inl ⟨witObjDecl, h3, rfl, rfl, rfl⟩⟩,
    witSlot 5, ⟨(witSlotProps 4 (by decide)).1, (witSlotProps 4 (by decide)).2.1,
      Or.inl ⟨witObjAxVal, h4, rfl, rfl, rfl⟩⟩,
    witSlot 6, 1#64, witSlot 8,
      ⟨(witSlotProps 5 (by decide)).1, (witSlotProps 5 (by decide)).2.1,
        Or.inl ⟨witObjCVal, h5, rfl, rfl, rfl⟩⟩,
    ⟨1#64, witSlot 7, ⟨(witSlotProps 6 (by decide)).1, (witSlotProps 6 (by decide)).2.1,
      Or.inl ⟨witObjName, h6, rfl, rfl, rfl⟩⟩, rfl,
      (witSlotProps 7 (by decide)).1, (witSlotProps 7 (by decide)).2.1, by decide,
      Or.inl ⟨witObjStr, 2, 2, 1, h7, by decide, rfl, rfl⟩⟩,
    rfl,
    ⟨1#64, ⟨(witSlotProps 8 (by decide)).1, (witSlotProps 8 (by decide)).2.1,
      Or.inl ⟨witObjTy, h8, rfl, rfl, rfl⟩⟩, rfl,
      by unfold LkLevel.DepthBounded LkLevel.structDepth lkLevelMaxDepth; decide⟩⟩

private theorem witH0_ownChain :
    OwnedDropChain (SfProtected witH0 (fun p => p = witSlot 3) witH0 []) witH0 [witSlot 9] := by
  have hWf := witH0_wf_bundle.2.2.2
  obtain ⟨h3, h4, h5, h6, h7, h8, h9, _⟩ := witH0_lookup
  have hTempNotProt : ¬ SfProtected witH0 (fun p => p = witSlot 3) witH0 [] (witSlot 9) := by
    have hInvR : ∀ x, HeapReach witH0 (fun p => p = witSlot 3) x →
        x = witSlot 3 ∨ x = witSlot 4 ∨ x = witSlot 5 ∨ x = witSlot 6 ∨
        x = witSlot 7 ∨ x = witSlot 8 ∨ x = 1#64 := by
      intro x hx; induction hx with
      | root hr => exact Or.inl hr
      | @step u v _ hstep ih =>
        have hStepOf : ∀ (p : BitVec 64) (o : LkHeapObj), witH0 p = some o →
            TwoZoneEdge witH0 LkPersistMap.empty p v → v ∈ o.pay.children := by
          intro p o ho hs
          rcases hs with ⟨_, objs, _, ⟨_, _, ⟨o', ho', _, _, hp'⟩ | ⟨_, hp, _⟩⟩, hm⟩ |
            ⟨elems, ⟨_, _, ⟨o', _, ho', _, hp'⟩ | ⟨_, _, _, hp, _⟩⟩, hm⟩
          · rw [ho] at ho'; injection ho' with he; subst he; rw [hp']; exact hm
          · cases hp
          · rw [ho] at ho'; injection ho' with he; subst he; rw [hp']; exact hm
          · cases hp
        have h1no : witH0 1#64 = none := by
          cases h1 : witH0 1#64 with
          | none => rfl
          | some o => exfalso; exact absurd (hWf 1#64 o h1).2.1 (by decide)
        rcases ih with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have hm := hStepOf _ _ h3 hstep
          simp only [witObjDecl, LkObjPayload.children, List.mem_singleton] at hm
          exact Or.inr (Or.inl hm)
        · have hm := hStepOf _ _ h4 hstep
          simp only [witObjAxVal, LkObjPayload.children, List.mem_singleton] at hm
          exact Or.inr (Or.inr (Or.inl hm))
        · have hm := hStepOf _ _ h5 hstep
          simp only [witObjCVal, LkObjPayload.children, List.mem_cons, List.not_mem_nil,
            or_false] at hm
          rcases hm with rfl | rfl | rfl
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · have hm := hStepOf _ _ h6 hstep
          simp only [witObjName, LkObjPayload.children, List.mem_cons, List.not_mem_nil,
            or_false] at hm
          rcases hm with rfl | rfl
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · have hm := hStepOf _ _ h7 hstep
          simp [witObjStr, LkObjPayload.children] at hm
        · have hm := hStepOf _ _ h8 hstep
          simp only [witObjTy, LkObjPayload.children, List.mem_singleton] at hm
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hm)))))
        · rcases hstep with ⟨_, _, _, ⟨_, _, ⟨_, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩ |
            ⟨_, ⟨_, _, ⟨_, _, ho, _⟩ | ⟨_, _, _, hp, _⟩⟩, _⟩ <;>
            first | (rw [h1no] at ho; cases ho) | cases hp
    rintro (hR | hE)
    · rcases hInvR _ hR with h | h | h | h | h | h | h
      · exact witSlotNe 9 3 (by decide) (by decide) (by decide) h
      · exact witSlotNe 9 4 (by decide) (by decide) (by decide) h
      · exact witSlotNe 9 5 (by decide) (by decide) (by decide) h
      · exact witSlotNe 9 6 (by decide) (by decide) (by decide) h
      · exact witSlotNe 9 7 (by decide) (by decide) (by decide) h
      · exact witSlotNe 9 8 (by decide) (by decide) (by decide) h
      · have := congrArg BitVec.toNat h
        rw [witSlot_toNat 9 (by decide), show (1#64 : BitVec 64).toNat = 1 from rfl] at this
        omega
    · have hEmpty : ∀ x, EnvSlotsReach witH0 [] x → False := by
        intro x hx; induction hx with
        | root hr => obtain ⟨_, hm, _⟩ := hr; cases hm
        | step _ _ ih => exact ih
      exact hEmpty _ hE
  refine OwnedDropChain.freeTemp (D := fun x => x = witSlot 9) (B := fun _ => False)
    (parent := fun _ => 0#64) h9 (by decide) rfl
    (fun x hx => hx ▸ ⟨witObjTemp, h9⟩)
    (fun x hx => hx ▸ hTempNotProt)
    ⟨fun _ _ => False.elim,
     fun x o hx ho c hc _ hcns => by
       subst hx; rw [h9] at ho; injection ho with he; subst he
       simp only [witObjTemp, witObjTy, LkObjPayload.children, List.mem_singleton] at hc
       subst hc; exact absurd hcns (by decide),
     fun _ h => False.elim h,
     fun _ _ _ h => False.elim h,
     fun _ _ h => False.elim h⟩
    (fun _ _ => .nil)

private theorem extraLivePinSafe_congr_rm_w {rt : BitVec 64} {H : LkHeapMap}
    {rm1 rm2 : LkRtMeta} {live : AllocMap} {m : Mem 64}
    (hs : rm1.delStack = rm2.delStack) (hc : rm1.delCap = rm2.delCap) :
    ExtraLivePinSafe rt H rm1 live m ↔ ExtraLivePinSafe rt H rm2 live m := by
  unfold ExtraLivePinSafe ExtraLive; simp only [hs, hc]

public section

/-- **Positive Concrete Finite-`Mem 64` Non-Vacuity Witness (`[P0-1]`, `[P0-2]`, `[P0-3]`,
`[P1-1]`, `[P1-2]`)**: constructs an explicit finite memory `m : Mem 64` with:
1. `opsPtr`, `envPtr`, AND `ctxPtr` (`ExtFrame`) ALL **live in `rt->mh`** (`live = some 64`),
2. ALL pointers `≥ 2 ^ 48` (no `< 2^48` cap!),
3. ALL heap objects in `H0` carrying **normal ST refcount `rc = 1#32`** (ZERO sticky objects!),
4. A **live `.mpz` big-Nat object** (`mpzPtr` + limb buffer `mpD`) with `lkenv.quotInit = false`
   AND `ExtraLivePinSafe` (`pinOn = true`),
5. A **non-empty freeing ST `OwnedDropChain [tempPtr]`** (`sfOpsDenOwnFramedWf`), AND
6. Concrete bounded `AddDeclPayloadB` on the **real compiled-C0 `sfRealC0AddDeclCoreExtEnv`** for
   BOTH `.axDecl witnessAxVal` (`axiom A : Sort 0`) AND `.quotDecl`! -/
theorem nv_sfOpsDen_stRefcount_liveOpsEnv_mpz_witness (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (pool : BitVec 64) :
    ∃ (rt opsPtr envPtr ctxPtr declPtr tempPtr mpzPtr : BitVec 64)
      (addrs : LkTcCallbackAddrs) (H0 : LkHeapMap) (live : AllocMap)
      (ExtFrame : Mem 64 → Prop) (m : Mem 64),
      live opsPtr = some 64 ∧ live envPtr = some 64 ∧ live ctxPtr = some 64 ∧
      opsPtr.toNat % 8 = 0 ∧
      2 ^ 48 ≤ opsPtr.toNat ∧ 2 ^ 48 ≤ envPtr.toNat ∧
      2 ^ 48 ≤ declPtr.toNat ∧ 2 ^ 48 ≤ mpzPtr.toNat ∧
      (∀ p o, H0 p = some o → o.hdr.rc = 1#32 ∧ lkRcIsStickyDrop o.hdr.rc = false) ∧
      (∃ o mpD lcap, H0 mpzPtr = some o ∧ o.pay.mpzBuf? = some (mpD, lcap) ∧
        live mpD = some lcap) ∧
      sfOpsDenEnvFramedWf rt addrs opsPtr H0 (fun p => p = declPtr) ExtFrame (fun _ => True)
        false m envPtr {} ∧
      sfOpsDenEnvFramedWf rt addrs opsPtr H0 (fun p => p = 9#64) ExtFrame (fun _ => True)
        true m envPtr {} ∧
      sfOpsDenOwnFramedWf rt addrs opsPtr H0 (fun p => p = declPtr) ExtFrame (fun _ => True)
        false m envPtr {} [tempPtr] ∧
      AddDeclPayloadB false VBudget.empty sfRealC0AddDeclCoreExtEnv Ψ ro
        (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 (fun p => p = declPtr) ExtFrame
          (fun _ => True) Spec.VEnv.empty {} [] false)
        addrs Spec.VEnv.empty {} rt pool envPtr declPtr opsPtr (.axDecl witnessAxVal) m ∧
      AddDeclPayloadB false VBudget.empty sfRealC0AddDeclCoreExtEnv Ψ ro
        (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 (fun p => p = 9#64) ExtFrame
          (fun _ => True) Spec.VEnv.empty {} [] true)
        addrs Spec.VEnv.empty {} rt pool envPtr 9#64 opsPtr .quotDecl m := by
  obtain ⟨mMH, hMH, hrMH⟩ := witMultiHeap_exists
  obtain ⟨mObjs, hObjs, hrObjs⟩ := witH0_objs_exists
  obtain ⟨mMeta, mOps, mEnv, mCtx, hMeta, hrMeta, hOps, hrOps, hEnv, hrEnv, hCtx, hrCtx⟩ :=
    witSlot_ops_env_ctx_meta_exists
  obtain ⟨hNd, hDom, hStRc, hWf⟩ := witH0_wf_bundle
  have hb0 := witBase_toNat
  have hrt0 := witRt_toNat
  obtain ⟨hOE, rOE⟩ := sep_adj hOps hEnv hrOps hrEnv (by omega) (by omega) (by omega)
  obtain ⟨hOEC, rOEC⟩ := sep_adj hOE hCtx rOE hrCtx (by omega) (by omega) (by omega)
  obtain ⟨hSlots, rSlots⟩ := sep_adj hOEC hObjs rOEC hrObjs (by omega) (by omega) (by omega)
  have hdMetaMH : mMH.inter mMeta = ∅ := by
    rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]; intro k hk
    rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hk
    have h1 := hrMH k hk.1; have h2 := hrMeta k hk.2; omega
  have hMHMeta : (MultiHeapInv witRt [witReg0] witLive ⋆ lkRtMetaMem witRt witRm0)
      (mMH.union mMeta) := sep_iff.mpr ⟨mMH, mMeta, rfl, hdMetaMH, hMH, hMeta⟩
  let mAll := (mMH.union mMeta).union (((mOps.union mEnv).union mCtx).union mObjs)
  have hdAll : (mMH.union mMeta).inter (((mOps.union mEnv).union mCtx).union mObjs) = ∅ := by
    rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]; intro k hk
    rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hk
    rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hk
    have h2 := rSlots k hk.2
    rcases hk.1 with h1 | h1
    · have := hrMH k h1; omega
    · have := hrMeta k h1; omega
  have hAllSep : ((MultiHeapInv witRt [witReg0] witLive ⋆ lkRtMetaMem witRt witRm0) ⋆
      (((lkAddDeclTcOpsMem (witSlot 0) witAddrs.checkFn witAddrs.ensureSortFn witAddrs.isPropFn
          witAddrs.isDefEqFn witAddrs.addIndFn witAddrs.tcCtx 0#32 0#32 ⋆
        lkEnvFullMem (witSlot 1) 0#64 0#64 0#64 0#64 0#32 0#32 0#64 0#64 0#64) ⋆
        witExtFrame) ⋆ lkHeapObjsMem witH0 witAddrsH)) mAll :=
    sep_iff.mpr ⟨_, _, rfl, hdAll, hMHMeta, hSlots⟩
  have hCoreSep : (SfEnvLiveCoreAt witRt witH0 (witSlot 1) {} 0#64 0#64 0#64 0#64 0#64 0#64 0#32
      0#32 [] ⋆
      lkAddDeclTcOpsMem (witSlot 0) witAddrs.checkFn witAddrs.ensureSortFn witAddrs.isPropFn
        witAddrs.isDefEqFn witAddrs.addIndFn witAddrs.tcCtx 0#32 0#32 ⋆
      witExtFrame ⋆ emp) mAll := by
    have hDel0 : LkDelStackIdleMem witRm0 witLive ∅ :=
      ⟨rfl, fun _ => ⟨rfl, emp_iff.mpr rfl⟩, fun h => by cases h⟩
    have h1 : (((MultiHeapInv witRt [witReg0] witLive ⋆ lkRtMetaMem witRt witRm0 ⋆
        lkHeapObjsMem witH0 witAddrsH ⋆ LkDelStackIdleMem witRm0 witLive ⋆
        (lkEnvFullMem (witSlot 1) 0#64 0#64 0#64 0#64 0#32 0#32 0#64 0#64 0#64 ⋆ emp))) ⋆
        (lkAddDeclTcOpsMem (witSlot 0) witAddrs.checkFn witAddrs.ensureSortFn witAddrs.isPropFn
          witAddrs.isDefEqFn witAddrs.addIndFn witAddrs.tcCtx 0#32 0#32 ⋆ witExtFrame ⋆ emp))
        mAll := by
      have hE : (emp ⋆ ((MultiHeapInv witRt [witReg0] witLive ⋆ lkRtMetaMem witRt witRm0) ⋆
          (((lkAddDeclTcOpsMem (witSlot 0) witAddrs.checkFn witAddrs.ensureSortFn witAddrs.isPropFn
              witAddrs.isDefEqFn witAddrs.addIndFn witAddrs.tcCtx 0#32 0#32 ⋆
            lkEnvFullMem (witSlot 1) 0#64 0#64 0#64 0#64 0#32 0#32 0#64 0#64 0#64) ⋆
            witExtFrame) ⋆ lkHeapObjsMem witH0 witAddrsH))) mAll := by
        rw [emp_sep]; exact hAllSep
      have hD := sep_mono (P' := LkDelStackIdleMem witRm0 witLive)
        (fun _ h => by rw [emp_iff] at h; subst h; exact hDel0) hE
      fperm hD
    have h2 := sep_mono
      (P' := SfEnvLiveCoreAt witRt witH0 (witSlot 1) {} 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 [])
      (fun _ hc => ⟨[witReg0], witLive, witRm0, witAddrsH, hNd, hDom, hWf,
        (witSlotProps 1 (by decide)).1, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩,
        fun h => absurd rfl h, rfl, lkEnvProbeWf_nil,
        (fun _ hm _ => by cases hm), (fun _ _ hf => by simp [LkEnv.find?] at hf),
        (fun _ hm _ => by cases hm), by simpa only [↓reduceIte] using hc⟩) h1
    fperm h2
  have hPinSafe : ∀ regs live rm R, rm.delCap < 2 ^ 64 →
      (MultiHeapInv witRt regs live ⋆ lkRtMetaMem witRt rm ⋆ R) mAll →
      ExtraLivePinSafe witRt witH0 rm live mAll := by
    intro regs live rm R hDc hmRM
    have hMHAll : (MultiHeapInv witRt [witReg0] witLive ⋆
        (lkRtMetaMem witRt witRm0 ⋆
         (((lkAddDeclTcOpsMem (witSlot 0) witAddrs.checkFn witAddrs.ensureSortFn witAddrs.isPropFn
              witAddrs.isDefEqFn witAddrs.addIndFn witAddrs.tcCtx 0#32 0#32 ⋆
            lkEnvFullMem (witSlot 1) 0#64 0#64 0#64 0#64 0#32 0#32 0#64 0#64 0#64) ⋆
            witExtFrame) ⋆ lkHeapObjsMem witH0 witAddrsH))) mAll := by fperm hAllSep
    obtain ⟨_, hT1, _⟩ := sep_tighten_r hMHAll
    obtain ⟨_, hT2, _⟩ := sep_tighten_r (by rwa [sep_assoc] at hmRM)
    obtain ⟨rfl, rfl, _⟩ := multiHeapInv_det_split hT2 hT1
    have hDelEq : rm.delStack = 0#64 ∧ rm.delCap = 0 := by
      have h1 : (lkRtMetaMem witRt witRm0 ⋆ (MultiHeapInv witRt [witReg0] witLive ⋆
          (((lkAddDeclTcOpsMem (witSlot 0) witAddrs.checkFn witAddrs.ensureSortFn witAddrs.isPropFn
               witAddrs.isDefEqFn witAddrs.addIndFn witAddrs.tcCtx 0#32 0#32 ⋆
             lkEnvFullMem (witSlot 1) 0#64 0#64 0#64 0#64 0#32 0#32 0#64 0#64 0#64) ⋆
             witExtFrame) ⋆ lkHeapObjsMem witH0 witAddrsH))) mAll := by fperm hAllSep
      have h2 : (lkRtMetaMem witRt rm ⋆ (MultiHeapInv witRt [witReg0] witLive ⋆ R)) mAll := by
        fperm hmRM
      dsimp only [lkRtMetaMem, witRm0] at h1 h2
      have hst : rm.delStack = 0#64 := upCell64_det (by sep_pick h2) (by sep_pick h1)
      have hcpBv : BitVec.ofNat 64 rm.delCap = 0#64 :=
        upCell64_det (by sep_pick h2) (by sep_pick h1)
      have hcp : rm.delCap = 0 := by
        have := congrArg BitVec.toNat hcpBv
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hDc, show (0#64 : BitVec 64).toNat = 0 from rfl]
          at this
        exact this
      exact ⟨hst, hcp⟩
    rw [extraLivePinSafe_congr_rm_w (rm2 := witRm0) hDelEq.1 hDelEq.2]
    refine ⟨?_, ?_⟩
    · intro q c hEx hdr regsQ rmQ Rq hHdrQ hrcNe
      obtain ⟨k, hk, rfl, rfl⟩ := witLive_of_some hEx.1
      have hNotIn : ¬ (3 ≤ k ∧ k ≤ 10) := by
        intro ⟨hlo, hhi⟩
        have hmem : witSlot k ∈ witAddrsH := by
          have : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [witAddrsH]
        obtain ⟨o, ho⟩ := (hDom (witSlot k)).mpr hmem
        rw [hEx.2.1] at ho; cases ho
      have hNot11 : k ≠ 11 := by
        intro h11; subst h11
        have h10 := witH0_lookup.2.2.2.2.2.2.2
        have hmpz := hEx.2.2.2 (witSlot 10) witObjMpz h10
        dsimp only [witObjMpz, LkObjPayload.mpzBuf?] at hmpz
        rw [ite_eq_right (witSlotProps 11 (by decide)).1] at hmpz; exact hmpz rfl
      have hHdrOnly : (LeanObjHdr.bytesRep.atPtr (witSlot k) hdr ⋆
          (MultiHeapInv witRt regsQ witLive ⋆ lkRtMetaMem witRt rmQ ⋆ Rq)) mAll := by fperm hHdrQ
      by_cases hk0 : k = 0
      · subst hk0
        have hC : ∃ F, (cell64 (witSlot 0) witAddrs.checkFn ⋆ F) mAll := by
          dsimp only [lkAddDeclTcOpsMem] at hAllSep; sep_pick hAllSep
        obtain ⟨F, hF⟩ := hC
        exact absurd (hdr_rc_zero_of_cell64_lo32_zero (by decide) hF hHdrOnly) hrcNe
      by_cases hk1 : k = 1
      · subst hk1
        have hC : ∃ F, (cell64 (witSlot 1) 0#64 ⋆ F) mAll := by
          dsimp only [lkEnvFullMem, lkEnvStructMem] at hAllSep; sep_pick hAllSep
        obtain ⟨F, hF⟩ := hC
        exact absurd (hdr_rc_zero_of_cell64_lo32_zero rfl hF hHdrOnly) hrcNe
      by_cases hk2 : k = 2
      · subst hk2
        have hC : ∃ F, (cell64 (witSlot 2) 0x0000000200000000#64 ⋆ F) mAll := by
          dsimp only [witExtFrame] at hAllSep; sep_pick hAllSep
        obtain ⟨F, hF⟩ := hC
        exact absurd (hdr_rc_zero_of_cell64_lo32_zero (by decide) hF hHdrOnly) hrcNe
      have hk12 : 12 ≤ k := by omega
      have hMemAll : witSlot k ∈ mAll := by
        obtain ⟨mH, mR, hu, _, hH, _⟩ := sep_iff.mp hHdrOnly
        have hInH : witSlot k ∈ mH := by
          change cell64 (witSlot k) hdr.toWord mH at hH
          dsimp only [cell64, cell, bytes] at hH
          rw [← hH, mem_At_iff]
          exact ⟨0, by simp [Int.toBytes_length], by simp⟩
        rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; exact Or.inl hInH
      have hsk := witSlot_toNat k hk
      dsimp only [mAll] at hMemAll
      rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hMemAll
      rcases hMemAll with hA | hB
      · rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hA
        rcases hA with h1 | h2
        · have := hrMH (witSlot k) h1; omega
        · have := hrMeta (witSlot k) h2; omega
      · have := rSlots (witSlot k) hB; omega
    · intro p o mpD lcap hp hmp
      rcases witH0_cases p o hp with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
        ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨rfl, rfl⟩
      · cases hmp
      · cases hmp
      · cases hmp
      · cases hmp
      · cases hmp
      · cases hmp
      · cases hmp
      · dsimp only [witObjMpz, LkObjPayload.mpzBuf?] at hmp
        rw [ite_eq_right (witSlotProps 11 (by decide)).1] at hmp
        injection hmp with hEq; injection hEq with h1 h2; subst h1 h2
        refine ⟨1#32, 1#32, [0x0000000100000000#64], rfl, by decide, fun hdr hw hrcNe => ?_⟩
        have h0 : hdr.rc = 0#32 := by rw [← hdr_toWord_setWidth32 hdr, hw]; decide
        exact absurd h0 hrcNe
  have hEnvFalse : sfOpsDenEnvFramedWf witRt witAddrs (witSlot 0) witH0
      (fun p => p = witSlot 3) witExtFrame (fun _ => True) false mAll (witSlot 1) {} :=
    ⟨witH0, 0#32, 0#32, emp, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#32, 0#32, [],
      LkHeapLeOn.refl _ witH0, trivial, hCoreSep, fun hc => Bool.noConfusion hc⟩
  have hEnvTrue : sfOpsDenEnvFramedWf witRt witAddrs (witSlot 0) witH0
      (fun p => p = 9#64) witExtFrame (fun _ => True) true mAll (witSlot 1) {} :=
    ⟨witH0, 0#32, 0#32, emp, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#32, 0#32, [],
      LkHeapLeOn.refl _ witH0, trivial, hCoreSep, fun _ _ => hPinSafe⟩
  have hOwn1 : sfOpsDenOwnFramedWf witRt witAddrs (witSlot 0) witH0
      (fun p => p = witSlot 3) witExtFrame (fun _ => True) false mAll (witSlot 1) {} [witSlot 9] :=
    ⟨witH0, 0#32, 0#32, emp, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#32, 0#32, [],
      LkHeapLeOn.refl _ witH0, trivial, hCoreSep, fun hc => Bool.noConfusion hc,
      fun _ => hPinSafe, witH0_ownChain⟩
  have hOpsAl : (witSlot 0).toNat % 8 = 0 := by rw [witSlot_toNat 0 (by decide)]
  have hPayAx := sfOpsDen_addDeclPayloadB (allowNested := false) (bud := VBudget.empty)
    (Γext := sfRealC0AddDeclCoreExtEnv) (Ψ := Ψ) (ro := ro) (pool := pool)
    (Roots := fun p => p = witSlot 3) (env := Spec.VEnv.empty) (decl := .axDecl witnessAxVal)
    sfRealC0AddDeclCoreExtEnv_compat (keepMetaOnFrame_true witRt witExtFrame) hOpsAl
    witH0_axReal rfl (fun _ _ _ _ h => by cases h) hEnvFalse
  have hPayQuot := sfOpsDen_addDeclPayloadB (allowNested := false) (bud := VBudget.empty)
    (Γext := sfRealC0AddDeclCoreExtEnv) (Ψ := Ψ) (ro := ro) (pool := pool)
    (Roots := fun p => p = 9#64) (env := Spec.VEnv.empty) (decl := .quotDecl)
    sfRealC0AddDeclCoreExtEnv_compat (keepMetaOnFrame_true witRt witExtFrame) hOpsAl
    rfl rfl (fun _ _ _ _ h => by cases h) hEnvTrue
  refine ⟨witRt, witSlot 0, witSlot 1, witSlot 2, witSlot 3, witSlot 9, witSlot 10,
    witAddrs, witH0, witLive, witExtFrame, mAll,
    witLive_slot 0 (by decide), witLive_slot 1 (by decide), witLive_slot 2 (by decide), hOpsAl,
    by rw [witSlot_toNat 0 (by decide)]; omega,
    by rw [witSlot_toNat 1 (by decide)]; omega,
    by rw [witSlot_toNat 3 (by decide)]; omega,
    by rw [witSlot_toNat 10 (by decide)]; omega,
    hStRc,
    ⟨witObjMpz, witSlot 11, 64, witH0_lookup.2.2.2.2.2.2.2,
      (by dsimp only [witObjMpz, LkObjPayload.mpzBuf?]
          rw [ite_eq_right (witSlotProps 11 (by decide)).1]),
      witLive_slot 11 (by decide)⟩,
    hEnvFalse, hEnvTrue, hOwn1, hPayAx, hPayQuot⟩

end

/-! ## `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 sfRealC0AddDeclCoreExtEnv
#assert_std3 sfRealC0AddDeclCoreExtEnv_realized
#assert_std3 sfRealC0AddDeclCoreExtEnv_compat
#assert_std3 witnessAxVal
#assert_std3 nv_sfOpsDen_stRefcount_liveOpsEnv_mpz_witness

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpWitness
