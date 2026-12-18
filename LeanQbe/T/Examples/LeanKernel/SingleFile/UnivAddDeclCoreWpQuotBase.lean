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
# `UnivEnvAt`, Fresh Allocation, RC Steps, & Freeing Drops (`UnivAddDeclCoreWpQuotBase`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `<= std3`, `#assert_std3` on
100% of public declarations, `0` `sorry`, `0` `maxHeartbeats`) foundation for
`SingleFile/UnivAddDeclCoreWpQuot{Build,Ast,Check,}.lean`:

- **ZERO `IntervalNotInLive`, ZERO `p < 2^48`, ZERO `o.pay.mpzBuf? = none`, ZERO `StickyHeap`,
  ZERO exact `live` equality!**
- `UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H m` directly wraps
  `SfEnvLiveCoreAt ⋆ lkAddDeclTcOpsMem ⋆ ExtFrame ⋆ F` + `KeepMeta m` +
  `(eqQ = true → ExtraLivePinSafe rt H rm live m)`.
- `univEnvAt_alloc_obj`, `univEnvAt_inc_step`, `univEnvAt_dec_nonLastRef_step`,
  `univEnvAt_same_live`, and `univEnvAt_drop_temp_step` (wrapping `sfEnvLiveCoreAt_drop_free_step`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotBase

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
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
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclOwned
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpDet
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpTable
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotPin
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotWl
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotDrop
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

private theorem slabStride_ge16 (n : Nat) : 16 ≤ slabStride n := by
  unfold slabStride; split <;> decide

private theorem slabCount_mul_le_page (n : Nat) : slabCount n * slabStride n ≤ pageSize := by
  unfold slabCount slabStride pageSize; split <;> decide

private theorem allocHeapInv_live_bounds {h base p : BitVec 64} {cap cp : Nat}
    {live : AllocMap} {m : Mem 64}
    (hinv : AllocHeapInv h base cap live m) (hp : live p = some cp) :
    base.toNat ≤ p.toNat ∧ p.toNat + cp ≤ base.toNat + cap ∧ 16 ≤ cp := by
  rcases hinv with ⟨st, hwf, rfl, _⟩
  have hlay := hwf.1.1
  have hpb := hlay.1
  have hpc := hlay.2.1
  have hlt64 : base.toNat + cap < 2 ^ 64 := hlay.2.2.1
  have hdb : st.dataBase = h + BitVec.ofNat 64 (heapBytes + metaBytes * st.numPages) :=
    hlay.2.2.2.2.2.2.2.2.2.2.2.1
  have hde : st.dataEnd = h + BitVec.ofNat 64 (heapBytes + pageStride * st.numPages) :=
    hlay.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hhEq : h = base + BitVec.ofNat 64 (initPad base) := by
    have := hlay.2.2.2.2.1; dsimp only [HeapState.hdrAddr, HeapState.prefixPad] at this
    rwa [hpb] at this
  have hnumP : st.pages.length = st.numPages := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hslack : initPad base + heapBytes + pageStride * st.numPages ≤ cap := by
    have h1 := hlay.2.2.2.1; have h2 := hlay.2.2.2.2.2.2.2.1
    have hcalc : st.numPages = calcNumPages base cap := h2
    dsimp only [calcNumPages] at hcalc
    have hd : (cap - initPad base - heapBytes) / pageStride * pageStride ≤
        cap - initPad base - heapBytes := Nat.div_mul_le_self _ _
    have hmin : min ((cap - initPad base - heapBytes) / pageStride) maxPages ≤
        (cap - initPad base - heapBytes) / pageStride := Nat.min_le_left _ _
    have hmul : st.numPages * pageStride ≤ cap - initPad base - heapBytes :=
      Nat.le_trans (hcalc ▸ Nat.mul_le_mul_right pageStride hmin) hd
    simp only [pageStride, heapBytes] at h1 hmul ⊢; omega
  have hdbNat : st.dataBase.toNat =
      base.toNat + initPad base + heapBytes + metaBytes * st.numPages := by
    rw [hdb, hhEq, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    simp only [pageStride, metaBytes, heapBytes] at hslack ⊢; omega
  have hdeNat : st.dataEnd.toNat =
      st.dataBase.toNat + pageSize * st.numPages := by
    rw [hde, hhEq, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      hdbNat]
    simp only [pageStride, pageSize, metaBytes, heapBytes] at hslack ⊢; omega
  dsimp only [HeapState.liveAt] at hp
  by_cases hr : st.dataBase.toNat ≤ p.toNat ∧ p.toNat < st.dataEnd.toNat
  · rw [ite_eq_left hr] at hp
    cases hpm : st.pages[(p.toNat - st.dataBase.toNat) >>> pageShift]? with
    | none => rw [hpm] at hp; cases hp
    | some pm =>
      rw [hpm] at hp; dsimp only at hp
      have hpidxLt : (p.toNat - st.dataBase.toNat) >>> pageShift < st.pages.length := by
        cases (List.getElem?_eq_some_iff.mp hpm) with | intro hl _ => exact hl
      have hpmGet : st.pages.getD ((p.toNat - st.dataBase.toNat) >>> pageShift) default = pm := by
        rw [List.getD_eq_getElem?_getD, hpm]; rfl
      have hpbw := hwf.1.2.1.1 ((p.toNat - st.dataBase.toNat) >>> pageShift) hpidxLt
      rw [hpmGet] at hpbw
      have hdiv : (p.toNat - st.dataBase.toNat) >>> pageShift =
          (p.toNat - st.dataBase.toNat) / pageSize := by
        simp only [Nat.shiftRight_eq_div_pow, pageShift, pageSize]
      have hmod : (p.toNat - st.dataBase.toNat) &&& pageMask =
          (p.toNat - st.dataBase.toNat) % pageSize := by
        dsimp only [pageMask, pageSize]; exact Nat.and_two_pow_sub_one_eq_mod _ 12
      by_cases hlg : pm.state = pageLarge ∧ (p.toNat - st.dataBase.toNat) &&& pageMask = 0
      · rw [ite_eq_left hlg] at hp; injection hp with hcp; subst hcp
        have hrun := hpbw.2.2.1 hlg.1
        have hpEq : p.toNat = st.dataBase.toNat +
          ((p.toNat - st.dataBase.toNat) / pageSize) * pageSize := by
          have : (p.toNat - st.dataBase.toNat) % pageSize = 0 := hmod ▸ hlg.2
          simp only [pageSize] at this ⊢; omega
        have hmulR : ((p.toNat - st.dataBase.toNat) / pageSize + pm.run_pages.toNat) * pageSize ≤
            st.numPages * pageSize := by
          have hle := hrun.2.1; rw [hdiv, hnumP] at hle
          exact Nat.mul_le_mul_right pageSize hle
        rw [Nat.add_mul] at hmulR
        have hposR : pageSize ≤ pm.run_pages.toNat * pageSize := by
          simpa using Nat.mul_le_mul_right pageSize hrun.1
        simp only [pageSize, pageStride, metaBytes,
          heapBytes] at hdeNat hdbNat hslack hmulR hposR hpEq ⊢
        omega
      · rw [ite_eq_right hlg] at hp
        by_cases hsl : pm.state = pageSlab
        · rw [ite_eq_left hsl] at hp
          by_cases hok :
            ((p.toNat - st.dataBase.toNat) &&& pageMask) % slabStride pm.sc_or_ord.toNat = 0 ∧
              ((p.toNat - st.dataBase.toNat) &&& pageMask) / slabStride pm.sc_or_ord.toNat <
                slabCount pm.sc_or_ord.toNat ∧
              (!pm.isSlotFree
                (((p.toNat - st.dataBase.toNat) &&& pageMask) / slabStride pm.sc_or_ord.toNat)) =
                true
          · rw [ite_eq_left hok] at hp; injection hp with hcp; subst hcp
            have hge := slabStride_ge16 pm.sc_or_ord.toNat
            have hml := slabCount_mul_le_page pm.sc_or_ord.toNat
            have hpo := hok.1; have hltS := hok.2.1
            have hslotLe :
              ((p.toNat - st.dataBase.toNat) % pageSize) + slabStride pm.sc_or_ord.toNat ≤ pageSize
              := by
              rw [hmod] at hpo hltS
              have hq : ((p.toNat - st.dataBase.toNat) % pageSize / slabStride pm.sc_or_ord.toNat) *
                    slabStride pm.sc_or_ord.toNat = (p.toNat - st.dataBase.toNat) % pageSize :=
                Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hpo)
              have h1 :
                (((p.toNat - st.dataBase.toNat) % pageSize / slabStride pm.sc_or_ord.toNat) + 1) *
                  slabStride pm.sc_or_ord.toNat ≤ slabCount pm.sc_or_ord.toNat * slabStride
                    pm.sc_or_ord.toNat :=
                Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, Nat.one_mul, hq] at h1; omega
            have hmulP : ((p.toNat - st.dataBase.toNat) / pageSize + 1) * pageSize ≤
                st.numPages * pageSize := by
              have hle : (p.toNat - st.dataBase.toNat) / pageSize + 1 ≤ st.numPages := by
                rw [hdiv] at hpidxLt; omega
              exact Nat.mul_le_mul_right pageSize hle
            rw [Nat.add_mul, Nat.one_mul] at hmulP
            simp only [pageSize, pageStride, metaBytes,
              heapBytes] at hdeNat hdbNat hslack hmulP hslotLe ⊢
            omega
          · rw [ite_eq_right hok] at hp; cases hp
        · rw [ite_eq_right hsl] at hp; cases hp
  · rw [ite_eq_right hr] at hp; cases hp

private theorem allocHeapInv_live_disjoint {h base p q : BitVec 64} {cap cp cq : Nat}
    {live : AllocMap} {m : Mem 64}
    (hinv : AllocHeapInv h base cap live m) (hp : live p = some cp) (hq : live q = some cq)
    (hne : p ≠ q) : DisjointInterval p cp q cq := by
  rcases hinv with ⟨st, hwf, rfl, _⟩
  have hpbwAll := hwf.1.2.1.1
  have hAux : ∀ {x : BitVec 64} {cx : Nat}, st.liveAt x = some cx →
      st.dataBase.toNat ≤ x.toNat ∧ x.toNat < st.dataEnd.toNat ∧
      let off := x.toNat - st.dataBase.toNat
      let pidx := off / pageSize
      let po := off % pageSize
      ∃ (hi : pidx < st.pages.length),
        let pm := st.pages[pidx]'hi
        (pm.state = pageLarge ∧ po = 0 ∧ cx = pm.run_pages.toNat * pageSize ∧
          1 ≤ pm.run_pages.toNat ∧
          ∀ j, pidx < j → j < pidx + pm.run_pages.toNat →
            (st.pages.getD j default).state = pageInterior) ∨
        (pm.state = pageSlab ∧ cx = slabStride pm.sc_or_ord.toNat ∧ po % cx = 0 ∧
          po + cx ≤ pageSize) := by
    intro x cx hx
    dsimp only [HeapState.liveAt] at hx
    by_cases hr : st.dataBase.toNat ≤ x.toNat ∧ x.toNat < st.dataEnd.toNat
    · rw [ite_eq_left hr] at hx
      have hdiv : (x.toNat - st.dataBase.toNat) >>> pageShift =
        (x.toNat - st.dataBase.toNat) / pageSize := by
        simp only [Nat.shiftRight_eq_div_pow, pageShift, pageSize]
      have hmod : (x.toNat - st.dataBase.toNat) &&& pageMask =
        (x.toNat - st.dataBase.toNat) % pageSize := by
        dsimp only [pageMask, pageSize]; exact Nat.and_two_pow_sub_one_eq_mod _ 12
      rw [hdiv, hmod] at hx
      cases hpm : st.pages[(x.toNat - st.dataBase.toNat) / pageSize]? with
      | none => rw [hpm] at hx; cases hx
      | some pm =>
        rw [hpm] at hx; dsimp only at hx
        obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hpm
        refine ⟨hr.1, hr.2, hi, ?_⟩
        rw [hget]
        have hpb := hpbwAll _ hi
        rw [List.getD_eq_getElem?_getD, hpm, Option.getD_some] at hpb
        by_cases hlg : pm.state = pageLarge ∧ (x.toNat - st.dataBase.toNat) % pageSize = 0
        · rw [ite_eq_left hlg] at hx; injection hx with hcx
          have hrun := hpb.2.2.1 hlg.1
          exact Or.inl ⟨hlg.1, hlg.2, hcx.symm, hrun.1, hrun.2.2⟩
        · rw [ite_eq_right hlg] at hx
          by_cases hsl : pm.state = pageSlab
          · rw [ite_eq_left hsl] at hx
            by_cases hok :
              ((x.toNat - st.dataBase.toNat) % pageSize) % slabStride pm.sc_or_ord.toNat = 0 ∧
                ((x.toNat - st.dataBase.toNat) % pageSize) / slabStride pm.sc_or_ord.toNat <
                  slabCount pm.sc_or_ord.toNat ∧
                (!pm.isSlotFree
                  (((x.toNat - st.dataBase.toNat) % pageSize) / slabStride pm.sc_or_ord.toNat)) =
                  true
            · rw [ite_eq_left hok] at hx; injection hx with hcx; subst hcx
              have hml := slabCount_mul_le_page pm.sc_or_ord.toNat
              have hge := slabStride_ge16 pm.sc_or_ord.toNat
              have hq0 :
                ((x.toNat - st.dataBase.toNat) % pageSize / slabStride pm.sc_or_ord.toNat) *
                    slabStride pm.sc_or_ord.toNat = (x.toNat - st.dataBase.toNat) % pageSize :=
                Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hok.1)
              have h1 :
                (((x.toNat - st.dataBase.toNat) % pageSize / slabStride pm.sc_or_ord.toNat) + 1) *
                  slabStride pm.sc_or_ord.toNat ≤ slabCount pm.sc_or_ord.toNat * slabStride
                    pm.sc_or_ord.toNat :=
                Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, Nat.one_mul, hq0] at h1
              exact Or.inr ⟨hsl, rfl, hok.1, by omega⟩
            · rw [ite_eq_right hok] at hx; cases hx
          · rw [ite_eq_right hsl] at hx; cases hx
    · rw [ite_eq_right hr] at hx; cases hx
  obtain ⟨hpLo, _, hiP, hP⟩ := hAux hp
  obtain ⟨hqLo, _, hiQ, hQ⟩ := hAux hq
  let idxP := (p.toNat - st.dataBase.toNat) / pageSize
  let poP := (p.toNat - st.dataBase.toNat) % pageSize
  let idxQ := (q.toNat - st.dataBase.toNat) / pageSize
  let poQ := (q.toNat - st.dataBase.toNat) % pageSize
  have hpDec : p.toNat = st.dataBase.toNat + idxP * pageSize + poP := by
    dsimp only [idxP, poP, pageSize]; omega
  have hqDec : q.toNat = st.dataBase.toNat + idxQ * pageSize + poQ := by
    dsimp only [idxQ, poQ, pageSize]; omega
  dsimp only [DisjointInterval]
  by_cases hEqIdx : idxP = idxQ
  · have hmulEq : idxP * pageSize = idxQ * pageSize := by rw [hEqIdx]
    have hpmEq : st.pages[idxP]'hiP = st.pages[idxQ]'hiQ := by congr
    rw [hpmEq] at hP
    rcases hP with ⟨hstP, hpoP0, _, _, _⟩ | ⟨hstP, hcpEq, hmodP, _⟩
    · rcases hQ with ⟨_, hpoQ0, _, _, _⟩ | ⟨hstQ, _, _, _⟩
      · exfalso; apply hne; apply BitVec.eq_of_toNat_eq
        have h1 : poP = 0 := hpoP0; have h2 : poQ = 0 := hpoQ0; omega
      · rw [hstP] at hstQ; cases hstQ
    · rcases hQ with ⟨hstQ, _, _, _, _⟩ | ⟨_, hcqEq, hmodQ, _⟩
      · rw [hstP] at hstQ; cases hstQ
      · have hcEq : cp = cq := hcpEq.trans hcqEq.symm
        have hpoNe : poP ≠ poQ := fun h => hne (BitVec.eq_of_toNat_eq (by omega))
        have hpos : 0 < cp := by
          rw [hcpEq]; have := slabStride_ge16 (st.pages[idxQ]'hiQ).sc_or_ord.toNat; omega
        have hqP : (poP / cp) * cp = poP := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmodP)
        have hqQ : (poQ / cp) * cp = poQ :=
          Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (hcEq ▸ hmodQ))
        have hdivNe : poP / cp ≠ poQ / cp := fun h => hpoNe (by rw [← hqP, ← hqQ, h])
        by_cases hltD : poP / cp < poQ / cp
        · left
          have h1 := Nat.mul_le_mul_right cp (show poP / cp + 1 ≤ poQ / cp by omega)
          rw [Nat.add_mul, Nat.one_mul, hqP, hqQ] at h1; omega
        · right
          have h1 := Nat.mul_le_mul_right cp (show poQ / cp + 1 ≤ poP / cp by omega)
          rw [Nat.add_mul, Nat.one_mul, hqP, hqQ] at h1; omega
  · by_cases hlt : idxP < idxQ
    · left
      rcases hP with ⟨_, hpoP0, hcpEq, _, hInt⟩ | ⟨_, _, _, hleP⟩
      · have hNotInt : (st.pages.getD idxQ default).state ≠ pageInterior := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiQ, Option.getD_some]
          rcases hQ with ⟨h, _⟩ | ⟨h, _⟩ <;> (rw [h]; decide)
        have hleRun : idxP + (st.pages[idxP]'hiP).run_pages.toNat ≤ idxQ :=
          Classical.byContradiction fun h => hNotInt (hInt idxQ hlt (by
            have h' : idxQ < idxP + (st.pages[idxP]'hiP).run_pages.toNat := by omega
            exact h'))
        have hmul := Nat.mul_le_mul_right pageSize hleRun
        rw [Nat.add_mul] at hmul
        have h1 : poP = 0 := hpoP0
        have h2 : cp = (st.pages[idxP]'hiP).run_pages.toNat * pageSize := hcpEq
        omega
      · have hmul := Nat.mul_le_mul_right pageSize (show idxP + 1 ≤ idxQ by omega)
        rw [Nat.add_mul, Nat.one_mul] at hmul
        have h1 : poP + cp ≤ pageSize := hleP; omega
    · right
      have hgt : idxQ < idxP := by omega
      rcases hQ with ⟨_, hpoQ0, hcqEq, _, hInt⟩ | ⟨_, _, _, hleQ⟩
      · have hNotInt : (st.pages.getD idxP default).state ≠ pageInterior := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiP, Option.getD_some]
          rcases hP with ⟨h, _⟩ | ⟨h, _⟩ <;> (rw [h]; decide)
        have hleRun : idxQ + (st.pages[idxQ]'hiQ).run_pages.toNat ≤ idxP :=
          Classical.byContradiction fun h => hNotInt (hInt idxP hgt (by
            have h' : idxP < idxQ + (st.pages[idxQ]'hiQ).run_pages.toNat := by omega
            exact h'))
        have hmul := Nat.mul_le_mul_right pageSize hleRun
        rw [Nat.add_mul] at hmul
        have h1 : poQ = 0 := hpoQ0
        have h2 : cq = (st.pages[idxQ]'hiQ).run_pages.toNat * pageSize := hcqEq
        omega
      · have hmul := Nat.mul_le_mul_right pageSize (show idxQ + 1 ≤ idxP by omega)
        rw [Nat.add_mul, Nat.one_mul] at hmul
        have h1 : poQ + cq ≤ pageSize := hleQ; omega

private theorem regionsMem_get_inv :
    ∀ {regs : List RegionEntry} {i : Nat} (hi : i < regs.length) {m : Mem 64},
      regionsMem regs m → ∃ m1, AllocHeapInv (regs[i]'hi).h (regs[i]'hi).base (regs[i]'hi).cap
        (regs[i]'hi).live m1
  | [], _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _, _, hm => by obtain ⟨m1, _, _, _, h1, _⟩ := sep_iff.mp hm; exact ⟨m1, h1⟩
  | _ :: rs, k + 1, hi, _, hm => by
    obtain ⟨_, m2, _, _, _, h2⟩ := sep_iff.mp hm
    exact regionsMem_get_inv (Nat.lt_of_succ_lt_succ hi) h2

private theorem multiLive_mem_index :
    ∀ {regs : List RegionEntry} {p : BitVec 64} {c : Nat},
      multiLive regs p = some c → ∃ (i : Nat) (hi : i < regs.length), (regs[i]'hi).live p = some c
  | [], _, _, h => by cases h
  | r :: rs, p, c, h => by
    dsimp only [multiLive] at h
    cases hr : r.live p with
    | some c0 => rw [hr] at h; injection h with heq; subst heq; exact ⟨0, Nat.zero_lt_succ _, hr⟩
    | none =>
      rw [hr] at h
      obtain ⟨k, hk, hlive⟩ := multiLive_mem_index h
      exact ⟨k + 1, Nat.succ_lt_succ hk, hlive⟩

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
  rw [upCell64_det a1 a0, upCell64_det b1 b0, upCell64_det c1 c0,
    upCell64_det e1 e0, upCell64_det g1 g0]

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

private theorem lkEnvFullMem_det_q {env e1 c1 l1 t1 v1 u1 g1 e2 c2 l2 t2 v2 u2 g2 : BitVec 64}
    {q1 tl1 q2 tl2 : BitVec 32} {F1 F2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (lkEnvFullMem env e1 c1 l1 t1 q1 tl1 v1 u1 g1 ⋆ F1) m)
    (h2 : (lkEnvFullMem env e2 c2 l2 t2 q2 tl2 v2 u2 g2 ⋆ F2) m) :
    e1 = e2 ∧ c1 = c2 ∧ l1 = l2 ∧ t1 = t2 ∧ q1 = q2 ∧ tl1 = tl2 ∧ v1 = v2 ∧ u1 = u2 ∧ g1 = g2 := by
  dsimp only [lkEnvFullMem, lkEnvStructMem] at h1 h2
  exact ⟨upCell64_det (by sep_pick h1) (by sep_pick h2),
    upCell64_det (by sep_pick h1) (by sep_pick h2),
    upCell64_det (by sep_pick h1) (by sep_pick h2),
    upCell64_det (by sep_pick h1) (by sep_pick h2),
    upCell32_det (by sep_pick h1) (by sep_pick h2),
    upCell32_det (by sep_pick h1) (by sep_pick h2),
    upCell64_det (by sep_pick h1) (by sep_pick h2),
    upCell64_det (by sep_pick h1) (by sep_pick h2),
    upCell64_det (by sep_pick h1) (by sep_pick h2)⟩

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

private theorem lkRtMetaMem_isSing_q (rt : BitVec 64) (rm : LkRtMeta) :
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

private theorem lkRtMeta_delStack_cap_eq_q {rt : BitVec 64} {rm1 rm2 : LkRtMeta}
    {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (hc1 : rm1.delCap < 2 ^ 64) (hc2 : rm2.delCap < 2 ^ 64)
    (h1 : (lkRtMetaMem rt rm1 ⋆ R1) m) (h2 : (lkRtMetaMem rt rm2 ⋆ R2) m) :
    rm1.delStack = rm2.delStack ∧ rm1.delCap = rm2.delCap := by
  have ex : ∀ (rm : LkRtMeta) (R : Mem 64 → Prop), (lkRtMetaMem rt rm ⋆ R) m →
      UpCell64 m (rt + 1552#64) rm.delStack ∧
      UpCell64 m (rt + 1568#64) (BitVec.ofNat 64 rm.delCap) := by
    intro rm R hm; dsimp only [lkRtMetaMem] at hm
    have e1 : ((cell64 (rt + 1552#64) rm.delStack ⋆
        cell64 (rt + 1560#64) (BitVec.ofNat 64 rm.delLen) ⋆
        cell64 (rt + 1568#64) (BitVec.ofNat 64 rm.delCap) ⋆
        cell64 (rt + 1576#64) (BitVec.ofNat 64 rm.liveObjs) ⋆
        cell64 (rt + 1584#64) (BitVec.ofNat 64 rm.liveMpzLimbs) ⋆
        cell64 (rt + 1592#64) (BitVec.ofNat 64 rm.oomDrops)) ⋆ R) =
      (cell64 (rt + 1552#64) rm.delStack ⋆
        (cell64 (rt + 1560#64) (BitVec.ofNat 64 rm.delLen) ⋆
         cell64 (rt + 1568#64) (BitVec.ofNat 64 rm.delCap) ⋆
         cell64 (rt + 1576#64) (BitVec.ofNat 64 rm.liveObjs) ⋆
         cell64 (rt + 1584#64) (BitVec.ofNat 64 rm.liveMpzLimbs) ⋆
         cell64 (rt + 1592#64) (BitVec.ofNat 64 rm.oomDrops) ⋆ R)) := by ac_rfl
    have e2 : ((cell64 (rt + 1552#64) rm.delStack ⋆
        cell64 (rt + 1560#64) (BitVec.ofNat 64 rm.delLen) ⋆
        cell64 (rt + 1568#64) (BitVec.ofNat 64 rm.delCap) ⋆
        cell64 (rt + 1576#64) (BitVec.ofNat 64 rm.liveObjs) ⋆
        cell64 (rt + 1584#64) (BitVec.ofNat 64 rm.liveMpzLimbs) ⋆
        cell64 (rt + 1592#64) (BitVec.ofNat 64 rm.oomDrops)) ⋆ R) =
      (cell64 (rt + 1568#64) (BitVec.ofNat 64 rm.delCap) ⋆
        (cell64 (rt + 1552#64) rm.delStack ⋆
         cell64 (rt + 1560#64) (BitVec.ofNat 64 rm.delLen) ⋆
         cell64 (rt + 1576#64) (BitVec.ofNat 64 rm.liveObjs) ⋆
         cell64 (rt + 1584#64) (BitVec.ofNat 64 rm.liveMpzLimbs) ⋆
         cell64 (rt + 1592#64) (BitVec.ofNat 64 rm.oomDrops) ⋆ R)) := by ac_rfl
    exact ⟨⟨_, e1 ▸ hm⟩, ⟨_, e2 ▸ hm⟩⟩
  have e1 := ex rm1 R1 h1; have e2 := ex rm2 R2 h2
  have hst := upCell64_det e1.1 e2.1
  have hcpBv := upCell64_det e1.2 e2.2
  have hcp : rm1.delCap = rm2.delCap := by
    have ht := congrArg BitVec.toNat hcpBv
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc1, Nat.mod_eq_of_lt hc2] at ht
    exact ht
  exact ⟨hst, hcp⟩

public section

/-! ## 1. `MultiHeapInv` Live-Block Disjointness & `UnivEnvAt` -/

/-- Any two distinct live allocations in `MultiHeapInv` have disjoint, non-wrapping intervals of
size `≥ 16`. -/
theorem multiHeapInv_live_disjoint {rt p q : BitVec 64} {regs : List RegionEntry}
    {live : AllocMap} {cp cq : Nat} {m : Mem 64}
    (h : MultiHeapInv rt regs live m) (hp : live p = some cp) (hq : live q = some cq)
    (hne : p ≠ q) :
    DisjointInterval p cp q cq ∧ p.toNat + cp < 2 ^ 64 ∧ q.toNat + cq < 2 ^ 64 ∧
    16 ≤ cp ∧ 16 ≤ cq := by
  rcases h with ⟨st, hwf, rfl, rfl, hm⟩
  dsimp only [mheapMem] at hm
  obtain ⟨_, mR, _, _, _, hR⟩ := sep_iff.mp hm
  obtain ⟨i, hi, hpi⟩ := multiLive_mem_index hp
  obtain ⟨j, hj, hqj⟩ := multiLive_mem_index hq
  obtain ⟨mi, hAi⟩ := regionsMem_get_inv hi hR
  obtain ⟨mj, hAj⟩ := regionsMem_get_inv hj hR
  obtain ⟨hpiLo, hpiHi, hcp16⟩ := allocHeapInv_live_bounds hAi hpi
  obtain ⟨hqjLo, hqjHi, hcq16⟩ := allocHeapInv_live_bounds hAj hqj
  have hwi := (hwf.2.2.2.2.2.2.2 i hi).1.2.2.2.1
  have hwj := (hwf.2.2.2.2.2.2.2 j hj).1.2.2.2.1
  refine ⟨?_, by omega, by omega, hcp16, hcq16⟩
  by_cases hij : i = j
  · subst hij; exact allocHeapInv_live_disjoint hAi hpi hqj hne
  · have hd := hwf.2.2.2.2.2.2.1 i j hi hj hij
    dsimp only [DisjointInterval] at hd ⊢; omega

/-- Unwrapped `sfOpsDenEnvFramedWf` exposing the exact tracked heap `H`, parameterized by
`ExtFrame`, `KeepMeta`, and `eqQ : Bool` (`ExtraLivePinSafe` when `eqQ = true`, needed ONLY during
`lk_quot_check_eq_type`'s 3 freeing drops!).
ZERO `IntervalNotInLive`, ZERO `2^48`, ZERO `mpzBuf? = none`, ZERO exact `live` equality! -/
@[expose] def UnivEnvAt (rt : BitVec 64) (addrs : LkTcCallbackAddrs)
    (opsPtr envPtr : BitVec 64) (ExtFrame KeepMeta : Mem 64 → Prop)
    (lkenv : LkEnv) (eqQ : Bool) (H : LkHeapMap) (m : Mem 64) : Prop :=
  KeepMetaOnFrame rt ExtFrame KeepMeta ∧
  ∃ (errBuf pad : BitVec 32) (F : Mem 64 → Prop)
    (es cap len tomb ver upGen : BitVec 64) (qi tl : BitVec 32) (slots : List LkEnvSlot),
    KeepMeta m ∧
    (SfEnvLiveCoreAt rt H envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
     lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
       addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
     ExtFrame ⋆ F) m ∧
    (eqQ = true →
      ∀ regs live rm R, rm.delCap < 2 ^ 64 →
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m →
        ExtraLivePinSafe rt H rm live m)

theorem denEnv_to_univEnvAt_exact {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr : BitVec 64} {H0 : LkHeapMap} {Roots : BitVec 64 → Prop}
    {ExtFrame KeepMeta : Mem 64 → Prop} {lkenv : LkEnv} {m : Mem 64}
    (hKmF : KeepMetaOnFrame rt ExtFrame KeepMeta)
    (hqif : lkenv.quotInit = false)
    (h : sfOpsDenEnvFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta true m envPtr lkenv) :
    ∃ H, LkHeapLeOn (HeapReach H0 Roots) H0 H ∧
      UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv true H m := by
  rcases h with ⟨H, errBuf, pad, F, es, cap, len, tomb, ver, upGen, qi, tl, slots,
    hLe, hKm, hsep, hPin⟩
  exact ⟨H, hLe, hKmF, errBuf, pad, F, es, cap, len, tomb, ver, upGen, qi, tl, slots,
    hKm, hsep, fun _ => hPin rfl hqif⟩

theorem univEnvAt_drop_exact {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr : BitVec 64} {ExtFrame KeepMeta : Mem 64 → Prop}
    {lkenv : LkEnv} {H : LkHeapMap} {m : Mem 64}
    (h : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv true H m) :
    UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv false H m := by
  rcases h with ⟨hKmF, errBuf, pad, F, es, cap, len, tomb, ver, upGen, qi, tl, slots, hKm, hsep, _⟩
  exact ⟨hKmF, errBuf, pad, F, es, cap, len, tomb, ver, upGen, qi, tl, slots,
    hKm, hsep, fun hc => Bool.noConfusion hc⟩

theorem univEnvAt_to_sfOpsDenEnv_quotInit {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr : BitVec 64} {H0 H : LkHeapMap} {Roots : BitVec 64 → Prop}
    {ExtFrame KeepMeta : Mem 64 → Prop} {lkenv : LkEnv} {m : Mem 64}
    (hqit : lkenv.quotInit = true) (hLe : LkHeapLeOn (HeapReach H0 Roots) H0 H)
    (h : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv false H m) :
    sfOpsDenEnvFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta true m envPtr lkenv := by
  rcases h with ⟨_, errBuf, pad, F, es, cap, len, tomb, ver, upGen, qi, tl, slots, hKm, hsep, _⟩
  exact ⟨H, errBuf, pad, F, es, cap, len, tomb, ver, upGen, qi, tl, slots, hLe, hKm, hsep,
    fun _ hqif => Bool.noConfusion (hqit.symm.trans hqif)⟩

theorem univEnvAt_to_liveHeapInv {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr : BitVec 64} {ExtFrame KeepMeta : Mem 64 → Prop}
    {lkenv : LkEnv} {eqQ : Bool} {H : LkHeapMap} {m : Mem 64}
    (h : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H m) :
    LkLiveHeapInv rt H m := by
  rcases h with ⟨_, errBuf, pad, F, es, cap, len, tomb, ver, upGen, qi, tl, slots, _, hsep, _⟩
  have h1 : (SfEnvLiveCoreAt rt H envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
      (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) m := by
    have e : (SfEnvLiveCoreAt rt H envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
        lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F) =
      (SfEnvLiveCoreAt rt H envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) := by ac_rfl
    exact e ▸ hsep
  obtain ⟨mS, mR, huS, hdS, hS, _⟩ := sep_iff.mp h1
  rcases hS with ⟨regs, live, rm, addrsH, hnd, hdom, hwf, _, _, _, _, _, _, _, _, _, _, _, hmS⟩
  obtain ⟨mCD, mE, hu1, hd1, hCD, _⟩ := sep_iff.mp hmS
  obtain ⟨mC, mD, hu2, hd2, hC, _⟩ := sep_iff.mp hCD
  have hCore : LkLiveHeapInvCore rt H mC := ⟨regs, live, rm, addrsH, hnd, hdom, hwf, hC⟩
  have t : (((LkLiveHeapInvCore rt H ⋆ Eq mD) ⋆ Eq mE) ⋆ Eq mR) m :=
    sep_iff.mpr ⟨mS, mR, huS, hdS, sep_iff.mpr ⟨mCD, mE, hu1, hd1,
      sep_iff.mpr ⟨mC, mD, hu2, hd2, hCore, rfl⟩, rfl⟩, rfl⟩
  rw [sep_assoc, sep_assoc] at t; exact ⟨_, t⟩

/-! ## 2. Fresh Allocation, `lk_inc`, Non-Last-Ref `lk_dec`, Same-`live`, & Freeing Drop -/

/-- Universal fresh-object allocation step on `UnivEnvAt`: preserves `KeepMeta` via
`KeepMetaOnFrame` AND `ExtraLivePinSafe` (when `eqQ = true`) via `multiHeapInv_live_disjoint`! -/
theorem univEnvAt_alloc_obj {rt p : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr : BitVec 64} {ExtFrame KeepMeta : Mem 64 → Prop}
    {lkenv : LkEnv} {eqQ : Bool} {H : LkHeapMap} {o : LkHeapObj}
    {regs regs' : List RegionEntry} {live : AllocMap} {rm : LkRtMeta} {k : Nat}
    {m m' mR : Mem 64}
    (hp0 : p ≠ 0#64) (hpns : isTaggedScalar p = false) (hpal : p.toNat % 16 = 0)
    (hrc : o.hdr.rc ≠ 0#32) (hwfO : o.pay.Wf o.hdr o.cap) (hcsO : LkObjCsSzWf o)
    (hmpz : o.pay.mpzBuf? = none) (hfresh : live p = none)
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H m)
    (hm : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ Eq mR) m)
    (hm' : (MultiHeapInv rt regs' (live.insert p o.cap) ⋆
      lkRtMetaMem rt { rm with liveObjs := k } ⋆ o.atPtr p ⋆ Eq mR) m') :
    H p = none ∧ (H ⊆_heap (H.insert p o)) ∧
    UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ (H.insert p o) m' := by
  rcases hEnv with ⟨hKmF, errBuf, pad, F, es, cap, len, tomb, ver, upGen, qi, tl, slots,
    hKm, hsep, hExQ⟩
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
  obtain ⟨mS, mRest, huS, hdS, hS, hRest⟩ := sep_iff.mp hSep1
  rcases hS with ⟨regs0, live0, rm0, addrsH, hnd, hdom, hwf, hne, hqi, htl, hsl, hc0, hcne,
    hcnt, hpwf, hsnd, hcmp, hunu, hmS⟩
  let Ptail := lkHeapObjsMem H addrsH ⋆ LkDelStackIdleMem rm0 live0 ⋆
    (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
     (if cap = 0#64 then emp
      else lkEnvSlots es slots ⋆
           region (es + BitVec.ofNat 64 (cap.toNat * 32))
             (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆
    (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
      addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)
  have hM0 : (MultiHeapInv rt regs0 live0 ⋆ (lkRtMetaMem rt rm0 ⋆ Ptail)) m := by
    have t : ((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrsH ⋆
        LkDelStackIdleMem rm0 live0 ⋆
        (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
         (if cap = 0#64 then emp
          else lkEnvSlots es slots ⋆
               region (es + BitVec.ofNat 64 (cap.toNat * 32))
                 (allocCap (cap.toNat * 32) - cap.toNat * 32)))) ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) m :=
      sep_iff.mpr ⟨mS, mRest, huS, hdS, hmS, hRest⟩
    have e : ((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrsH ⋆
        LkDelStackIdleMem rm0 live0 ⋆
        (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
         (if cap = 0#64 then emp
          else lkEnvSlots es slots ⋆
               region (es + BitVec.ofNat 64 (cap.toNat * 32))
                 (allocCap (cap.toNat * 32) - cap.toNat * 32)))) ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) =
      (MultiHeapInv rt regs0 live0 ⋆ (lkRtMetaMem rt rm0 ⋆ Ptail)) := by dsimp only [Ptail]; ac_rfl
    exact e ▸ t
  obtain ⟨mA0, hmA0, hPA0⟩ := sep_tighten_r hM0
  obtain ⟨mA1, hmA1, hPA1⟩ := sep_tighten_r (show (MultiHeapInv rt regs live ⋆
    (lkRtMetaMem rt rm ⋆ Eq mR)) m by rwa [sep_assoc] at hm)
  obtain ⟨rfl, rfl, rfl⟩ := multiHeapInv_det_split hmA1 hmA0
  obtain ⟨mR0, hmR0, hPR0⟩ := sep_tighten_r hPA0
  have rflR : mR0 = mR := lkRtMetaMem_det_split hmR0 hPA1
  subst rflR
  have hRmEq := lkRtMetaMem_liveObjs_eq k hPA0 hPA1
  have hpNone : H p = none := by
    cases h0 : H p with
    | none => rfl
    | some o0 => have := (hwf p o0 h0).2.2.2.2.1; rw [hfresh] at this; cases this
  have hpNotIn : p ∉ addrsH := fun hm => by
    obtain ⟨o0, ho0⟩ := (hdom p).mpr hm; rw [hpNone] at ho0; cases ho0
  have hLeStep : H ⊆_heap (H.insert p o) := by
    intro q o0 _ hq
    have hqp : q ≠ p := fun heq => by subst heq; rw [hpNone] at hq; cases hq
    exact ⟨o0, by simp [LkHeapMap.insert, hqp, hq], rfl, rfl, rfl, rfl⟩
  have hLiveKeep : ∀ q c, live q = some c → (live.insert p o.cap) q = some c := by
    intro q c hq
    have hqp : q ≠ p := fun heq => by subst heq; rw [hfresh] at hq; cases hq
    rw [AllocMap.insert_ne _ hqp]; exact hq
  -- Preserve `KeepMeta m'` via `KeepMetaOnFrame rt ExtFrame KeepMeta`!
  have hKm' : KeepMeta m' := by
    have hPR_ex : (ExtFrame ⋆ (lkHeapObjsMem H addrsH ⋆ LkDelStackIdleMem rm0 live ⋆
        (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
         (if cap = 0#64 then emp
          else lkEnvSlots es slots ⋆
               region (es + BitVec.ofNat 64 (cap.toNat * 32))
                 (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆
        lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ F)) mR0 := by
      have e : Ptail = (ExtFrame ⋆ (lkHeapObjsMem H addrsH ⋆ LkDelStackIdleMem rm0 live ⋆
          (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
           (if cap = 0#64 then emp
            else lkEnvSlots es slots ⋆
                 region (es + BitVec.ofNat 64 (cap.toNat * 32))
                   (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆
          lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
            addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ F)) := by
        dsimp only [Ptail]; ac_rfl
      exact e ▸ hPR0
    obtain ⟨mF, mTail, huF, hdF, hFm, _⟩ := sep_iff.mp hPR_ex
    have hEqR : ∀ mx, Eq mR0 mx → (Eq mF ⋆ Eq mTail) mx := fun _ h => by
      subst h; exact sep_iff.mpr ⟨mF, mTail, huF, hdF, rfl, rfl⟩
    have hPre : (MultiHeapInv rt regs live ⋆ Eq mF ⋆ (lkRtMetaMem rt rm ⋆ Eq mTail)) m := by
      have s := sep_mono_r (P := MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm) hEqR hm
      have e : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm) ⋆ (Eq mF ⋆ Eq mTail)) =
        (MultiHeapInv rt regs live ⋆ Eq mF ⋆ (lkRtMetaMem rt rm ⋆ Eq mTail)) := by ac_rfl
      exact e ▸ s
    have hPost : (MultiHeapInv rt regs' (live.insert p o.cap) ⋆ Eq mF ⋆
        (lkRtMetaMem rt { rm with liveObjs := k } ⋆ o.atPtr p ⋆ Eq mTail)) m' := by
      have s := sep_mono_r (P := MultiHeapInv rt regs' (live.insert p o.cap) ⋆
          lkRtMetaMem rt { rm with liveObjs := k } ⋆ o.atPtr p) hEqR hm'
      have e : ((MultiHeapInv rt regs' (live.insert p o.cap) ⋆
          lkRtMetaMem rt { rm with liveObjs := k } ⋆ o.atPtr p) ⋆ (Eq mF ⋆ Eq mTail)) =
        (MultiHeapInv rt regs' (live.insert p o.cap) ⋆ Eq mF ⋆
          (lkRtMetaMem rt { rm with liveObjs := k } ⋆ o.atPtr p ⋆ Eq mTail)) := by ac_rfl
      exact e ▸ s
    exact hKmF hFm hPre hPost (fun q c hlv _ => hLiveKeep q c hlv) hKm
  -- Lift `LkDelStackIdleMem rm0 live` to `LkDelStackIdleMem { rm0 with liveObjs := k } (live.insert
  -- p o.cap)`
  have hPtailLift : (lkHeapObjsMem H addrsH ⋆
      LkDelStackIdleMem { rm0 with liveObjs := k } (live.insert p o.cap) ⋆
      (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
       (if cap = 0#64 then emp
        else lkEnvSlots es slots ⋆
             region (es + BitVec.ofNat 64 (cap.toNat * 32))
               (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆
      (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) mR0 := by
    have hA : (LkDelStackIdleMem rm0 live ⋆
        (lkHeapObjsMem H addrsH ⋆
         (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
          (if cap = 0#64 then emp
           else lkEnvSlots es slots ⋆
                region (es + BitVec.ofNat 64 (cap.toNat * 32))
                  (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆
         (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
           addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F))) mR0 := by
      have e : Ptail = (LkDelStackIdleMem rm0 live ⋆
          (lkHeapObjsMem H addrsH ⋆
           (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
            (if cap = 0#64 then emp
             else lkEnvSlots es slots ⋆
                  region (es + BitVec.ofNat 64 (cap.toNat * 32))
                    (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆
           (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
             addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F))) := by
        dsimp only [Ptail]; ac_rfl
      exact e ▸ hPR0
    have hB := sep_mono (P' := LkDelStackIdleMem { rm0 with liveObjs := k } (live.insert p o.cap))
      (fun _ hD => ⟨hD.1, hD.2.1, fun hpos =>
        let ⟨dsR, dcb, hneD, hlvD, hleD, hfitD, hlenD, hmD⟩ := hD.2.2 hpos
        ⟨dsR, dcb, hneD, hLiveKeep rm0.delStack dcb hlvD, hleD, hfitD, hlenD, hmD⟩⟩) hA
    have e2 : (LkDelStackIdleMem { rm0 with liveObjs := k } (live.insert p o.cap) ⋆
        (lkHeapObjsMem H addrsH ⋆
         (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
          (if cap = 0#64 then emp
           else lkEnvSlots es slots ⋆
                region (es + BitVec.ofNat 64 (cap.toNat * 32))
                  (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆
         (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
           addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F))) =
      (lkHeapObjsMem H addrsH ⋆
        LkDelStackIdleMem { rm0 with liveObjs := k } (live.insert p o.cap) ⋆
        (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
         (if cap = 0#64 then emp
          else lkEnvSlots es slots ⋆
               region (es + BitVec.ofNat 64 (cap.toNat * 32))
                 (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) := by ac_rfl
    exact e2 ▸ hB
  -- Rebuild `SfEnvLiveCoreAt` on `m'`!
  have hsep' : (SfEnvLiveCoreAt rt (H.insert p o) envPtr lkenv es cap len tomb ver upGen qi tl
      slots ⋆
      lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F) m' := by
    have hP1 : (MultiHeapInv rt regs' (live.insert p o.cap) ⋆
        lkRtMetaMem rt { rm0 with liveObjs := k } ⋆ o.atPtr p ⋆
        (lkHeapObjsMem H addrsH ⋆
         LkDelStackIdleMem { rm0 with liveObjs := k } (live.insert p o.cap) ⋆
         (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
          (if cap = 0#64 then emp
           else lkEnvSlots es slots ⋆
                region (es + BitVec.ofNat 64 (cap.toNat * 32))
                  (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆
         (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
           addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F))) m' := by
      rw [hRmEq] at hm'
      obtain ⟨ma, _, hu, hd, ha, rfl⟩ := sep_iff.mp hm'
      exact sep_iff.mpr ⟨ma, mR0, hu, hd, ha, hPtailLift⟩
    have hA : (((MultiHeapInv rt regs' (live.insert p o.cap) ⋆
        lkRtMetaMem rt { rm0 with liveObjs := k } ⋆ lkHeapObjsMem (H.insert p o) (p :: addrsH) ⋆
        LkDelStackIdleMem { rm0 with liveObjs := k } (live.insert p o.cap) ⋆
        (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
         (if cap = 0#64 then emp
          else lkEnvSlots es slots ⋆
               region (es + BitVec.ofNat 64 (cap.toNat * 32))
                 (allocCap (cap.toNat * 32) - cap.toNat * 32))))) ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) m' := by
      rw [lkHeapObjsMem_insert_fresh_q hpNotIn]
      have e : (MultiHeapInv rt regs' (live.insert p o.cap) ⋆
          lkRtMetaMem rt { rm0 with liveObjs := k } ⋆ o.atPtr p ⋆
          (lkHeapObjsMem H addrsH ⋆
           LkDelStackIdleMem { rm0 with liveObjs := k } (live.insert p o.cap) ⋆
           (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
            (if cap = 0#64 then emp
             else lkEnvSlots es slots ⋆
                  region (es + BitVec.ofNat 64 (cap.toNat * 32))
                    (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆
           (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
             addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F))) =
        (((MultiHeapInv rt regs' (live.insert p o.cap) ⋆
          lkRtMetaMem rt { rm0 with liveObjs := k } ⋆ (o.atPtr p ⋆ lkHeapObjsMem H addrsH) ⋆
          LkDelStackIdleMem { rm0 with liveObjs := k } (live.insert p o.cap) ⋆
          (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
           (if cap = 0#64 then emp
            else lkEnvSlots es slots ⋆
                 region (es + BitVec.ofNat 64 (cap.toNat * 32))
                   (allocCap (cap.toNat * 32) - cap.toNat * 32))))) ⋆
          (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
            addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) := by ac_rfl
      exact e ▸ hP1
    have hB : (SfEnvLiveCoreAt rt (H.insert p o) envPtr lkenv es cap len tomb ver upGen qi tl
        slots ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) m' := by
      refine sep_mono (P' := SfEnvLiveCoreAt rt (H.insert p o) envPtr lkenv es cap len tomb ver
        upGen qi tl slots) (fun _ hc => ⟨regs', live.insert p o.cap, { rm0 with liveObjs := k },
        p :: addrsH, List.nodup_cons.mpr ⟨hpNotIn, hnd⟩, ?_, ?_, hne, hqi, htl, hsl, hc0,
        fun hcn => let ⟨a, b, c, d, e, hlvE⟩ := hcne hcn; ⟨a, b, c, d, e, hLiveKeep es _ hlvE⟩,
        hcnt, hpwf, ?_, ?_, hunu, hc⟩) hA
      · intro q; by_cases hqp : q = p
        · subst hqp; simp [LkHeapMap.insert]
        · simp [LkHeapMap.insert, hqp, hdom q]
      · intro q oq hq; by_cases hqp : q = p
        · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
          exact ⟨hp0, hpns, hpal, hrc, AllocMap.insert_self _ _ _, hwfO, hcsO,
            fun _ _ hmp => by rw [hmpz] at hmp; cases hmp⟩
        · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq
          have w := hwf q oq hq
          exact ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, hLiveKeep q oq.cap w.2.2.2.2.1,
            w.2.2.2.2.2.1, w.2.2.2.2.2.2.1,
            fun mpD lc hmp =>
              let hm0 := w.2.2.2.2.2.2.2 mpD lc hmp
              ⟨hm0.1, hm0.2.1, hLiveKeep mpD lc hm0.2.2⟩⟩
      · intro ent hent hst
        obtain ⟨nm, ci, hnm, hh, hci, hcnm, hf⟩ := hsnd ent hent hst
        exact ⟨nm, ci, liveNameIn_mono hLeStep hnm, hh, liveCInfoIn_mono hLeStep hci, hcnm, hf⟩
      · intro nm ci hf
        obtain ⟨ent, hent, hst, hnm, hh, hci⟩ := hcmp nm ci hf
        exact ⟨ent, hent, hst, liveNameIn_mono hLeStep hnm, hh, liveCInfoIn_mono hLeStep hci⟩
    have e2 : (SfEnvLiveCoreAt rt (H.insert p o) envPtr lkenv es cap len tomb ver upGen qi tl
        slots ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) =
      (SfEnvLiveCoreAt rt (H.insert p o) envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
        lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F) := by ac_rfl
    exact e2 ▸ hB
  refine ⟨hpNone, hLeStep, hKmF, errBuf, pad, F, es, cap, len, tomb, ver, upGen, qi, tl, slots,
    hKm', hsep', fun hEqQ regs1 live1 rm1 R1 hDc1 hM1 => ?_⟩
  -- Preserve `ExtraLivePinSafe rt (H.insert p o) rm1 live1 m'`!
  have hLv1Eq : live1 = live.insert p o.cap := by
    obtain ⟨_, hmB, _⟩ := sep_tighten_r (show (MultiHeapInv rt regs1 live1 ⋆
      (lkRtMetaMem rt rm1 ⋆ R1)) m' by rwa [sep_assoc] at hM1)
    obtain ⟨_, hmC, _⟩ := sep_tighten_r (show (MultiHeapInv rt regs' (live.insert p o.cap) ⋆
      (lkRtMetaMem rt { rm with liveObjs := k } ⋆ o.atPtr p ⋆ Eq mR0)) m' by
        have e : (MultiHeapInv rt regs' (live.insert p o.cap) ⋆
            lkRtMetaMem rt { rm with liveObjs := k } ⋆ o.atPtr p ⋆ Eq mR0) =
          (MultiHeapInv rt regs' (live.insert p o.cap) ⋆
            (lkRtMetaMem rt { rm with liveObjs := k } ⋆ o.atPtr p ⋆ Eq mR0)) := by ac_rfl
        exact e ▸ hm')
    exact (multiHeapInv_det_split hmB hmC).2.1
  subst hLv1Eq
  -- Use `rm0` (`rm0.delCap < 2^64` from `LkDelStackIdleMem rm0 live`) to invoke `hExQ hEqQ` on `m`!
  have hRm0Lt : rm0.delCap < 2 ^ 64 := by
    have hD0 : ∃ R0, (LkDelStackIdleMem rm0 live ⋆ R0) mR0 := by
      dsimp only [Ptail] at hPR0; sep_pick hPR0
    obtain ⟨_, hD0'⟩ := hD0; obtain ⟨mD0, _, _, _, hDm0, _⟩ := sep_iff.mp hD0'
    by_cases hc : rm0.delCap = 0
    · rw [hc]; decide
    · obtain ⟨_, dcb, _, _, hleD, hfitD, _, _⟩ := hDm0.2.2 (Nat.pos_of_ne_zero hc); omega
  have hEx0 : ExtraLivePinSafe rt H rm0 live m :=
    hExQ hEqQ regs live rm0 Ptail hRm0Lt (by rwa [← sep_assoc] at hM0)
  have hDelEq : rm1.delStack = rm0.delStack ∧ rm1.delCap = rm0.delCap := by
    have hA : (lkRtMetaMem rt rm1 ⋆ (MultiHeapInv rt regs1 (live.insert p o.cap) ⋆ R1)) m' := by
      have e : (MultiHeapInv rt regs1 (live.insert p o.cap) ⋆ lkRtMetaMem rt rm1 ⋆ R1) =
        (lkRtMetaMem rt rm1 ⋆ (MultiHeapInv rt regs1 (live.insert p o.cap) ⋆ R1)) := by ac_rfl
      exact e ▸ hM1
    have hB : (lkRtMetaMem rt { rm0 with liveObjs := k } ⋆
        (MultiHeapInv rt regs' (live.insert p o.cap) ⋆ o.atPtr p ⋆ Eq mR0)) m' := by
      rw [hRmEq] at hm'
      have e : (MultiHeapInv rt regs' (live.insert p o.cap) ⋆
          lkRtMetaMem rt { rm0 with liveObjs := k } ⋆ o.atPtr p ⋆ Eq mR0) =
        (lkRtMetaMem rt { rm0 with liveObjs := k } ⋆
          (MultiHeapInv rt regs' (live.insert p o.cap) ⋆ o.atPtr p ⋆ Eq mR0)) := by ac_rfl
      exact e ▸ hm'
    exact lkRtMeta_delStack_cap_eq_q (rm2 := { rm0 with liveObjs := k }) hDc1 hRm0Lt hA hB
  refine ⟨?_, ?_⟩
  · intro q c ⟨hlvQ, hNotH', hNotDel1, hNotMpz'⟩ hdr regsQ rmQ Rq hHdrQ hrcNeQ
    have hqp : q ≠ p := fun heq => by subst heq; simp [LkHeapMap.insert] at hNotH'
    have hlvQ0 : live q = some c := by rw [AllocMap.insert_ne _ hqp] at hlvQ; exact hlvQ
    have hNotH0 : H q = none :=
      by simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hNotH'; exact hNotH'
    have hNotDel0 : 0 < rm0.delCap → q ≠ rm0.delStack := by
      rw [← hDelEq.1, ← hDelEq.2]; exact hNotDel1
    have hNotMpz0 : ∀ r oH, H r = some oH → oH.pay.mpzBuf? ≠ some (q, c) := by
      intro r oH hr
      have hrp : r ≠ p := fun heq => by subst heq; rw [hpNone] at hr; cases hr
      exact hNotMpz' r oH (by simp [LkHeapMap.insert, hrp, hr])
    -- Split `hHdrQ` vs `hm'`: `mHdr` sits inside `mO ∪ mR0`, and by `multiHeapInv_live_disjoint`
    -- `mHdr` (`[q, q+8)`) is disjoint from `mO` (`[p, p+o.cap)`), so `mHdr ⊆ mR0`!
    have hHdrInR : ∃ Rr, (LeanObjHdr.bytesRep.atPtr q hdr ⋆ Rr) mR0 := by
      have hMH' : MultiHeapInv rt regs' (live.insert p o.cap) (sep_iff.mp (show
          (MultiHeapInv rt regs' (live.insert p o.cap) ⋆
           (lkRtMetaMem rt { rm with liveObjs := k } ⋆ o.atPtr p ⋆ Eq mR0)) m' by
            have e : (MultiHeapInv rt regs' (live.insert p o.cap) ⋆
                lkRtMetaMem rt { rm with liveObjs := k } ⋆ o.atPtr p ⋆ Eq mR0) =
              (MultiHeapInv rt regs' (live.insert p o.cap) ⋆
                (lkRtMetaMem rt { rm with liveObjs := k } ⋆ o.atPtr p ⋆ Eq mR0)) := by ac_rfl
            exact e ▸ hm')).choose :=
        (sep_iff.mp (show (MultiHeapInv rt regs' (live.insert p o.cap) ⋆
           (lkRtMetaMem rt { rm with liveObjs := k } ⋆ o.atPtr p ⋆ Eq mR0)) m' by
            have e : (MultiHeapInv rt regs' (live.insert p o.cap) ⋆
                lkRtMetaMem rt { rm with liveObjs := k } ⋆ o.atPtr p ⋆ Eq mR0) =
              (MultiHeapInv rt regs' (live.insert p o.cap) ⋆
                (lkRtMetaMem rt { rm with liveObjs := k } ⋆ o.atPtr p ⋆ Eq mR0)) := by ac_rfl
            exact e ▸ hm')).choose_spec.choose_spec.2.2.1
      obtain ⟨hDisjPQ, hpNoWrap, hqNoWrap, _, hcq16⟩ :=
        multiHeapInv_live_disjoint hMH' (AllocMap.insert_self live p o.cap) hlvQ hqp.symm
      obtain ⟨m1A, hm1A, hP1A⟩ := sep_tighten_r (show (MultiHeapInv rt regs' (live.insert p o.cap) ⋆
        (lkRtMetaMem rt { rm with liveObjs := k } ⋆ (o.atPtr p ⋆ Eq mR0))) m' by
          have e : (MultiHeapInv rt regs' (live.insert p o.cap) ⋆
              lkRtMetaMem rt { rm with liveObjs := k } ⋆ o.atPtr p ⋆ Eq mR0) =
            (MultiHeapInv rt regs' (live.insert p o.cap) ⋆
              (lkRtMetaMem rt { rm with liveObjs := k } ⋆ (o.atPtr p ⋆ Eq mR0))) := by ac_rfl
          exact e ▸ hm')
      obtain ⟨m1B, hm1B, hP1B⟩ := sep_tighten_r (show (MultiHeapInv rt regsQ (live.insert p o.cap) ⋆
        (lkRtMetaMem rt rmQ ⋆ (LeanObjHdr.bytesRep.atPtr q hdr ⋆ Rq))) m' by
          have e : (MultiHeapInv rt regsQ (live.insert p o.cap) ⋆ lkRtMetaMem rt rmQ ⋆
              LeanObjHdr.bytesRep.atPtr q hdr ⋆ Rq) =
            (MultiHeapInv rt regsQ (live.insert p o.cap) ⋆
              (lkRtMetaMem rt rmQ ⋆ (LeanObjHdr.bytesRep.atPtr q hdr ⋆ Rq))) := by ac_rfl
          exact e ▸ hHdrQ)
      obtain ⟨_, _, rfl⟩ := multiHeapInv_det_split hm1B hm1A
      obtain ⟨m2A, hm2A, hP2A⟩ := sep_tighten_r hP1A
      obtain ⟨m2B, hm2B, hP2B⟩ := sep_tighten_r hP1B
      have rfl2 : m2A = m2B := lkRtMetaMem_det_split hm2A hm2B
      subst rfl2
      -- Now `hP2A : (o.atPtr p ⋆ Eq mR0) m2A` AND `hP2B : (LeanObjHdr.bytesRep.atPtr q hdr ⋆ Rq)
      -- m2A`!
      obtain ⟨mO, _, huO, hdO, hO, rfl⟩ := sep_iff.mp hP2A
      obtain ⟨mH, mRH, huH, hdH, hH, _⟩ := sep_iff.mp hP2B
      have hDisjOH : ∀ k, k ∈ mH → k ∉ mO := by
        intro k hkH hkO
        rw [hasFixedDom_cell64 q hdr.toWord mH hH k] at hkH
        obtain ⟨i, hi, rfl⟩ := hkH
        rw [lkHeapObj_dom_iff hwfO hO] at hkO
        dsimp only [lkHeapObjDom] at hkO; rw [hmpz] at hkO
        rcases hkO with ⟨j, hj, heq⟩ | ⟨_, _, hno, _⟩
        · have heqN := congrArg BitVec.toNat heq
          rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heqN
          dsimp only [DisjointInterval] at hDisjPQ; omega
        · cases hno
      have hSubR : ∀ k, k ∈ mH → mR0[k]? = mH[k]? := by
        intro k hkH
        have hnoO := hDisjOH k hkH
        have hnoRH : k ∉ mRH := fun h =>
          (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hdH k)
            (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hkH, h⟩)
        have e1 : m2A[k]? = mH[k]? := by
          rw [← huH, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
            Std.ExtHashMap.getElem?_eq_none hnoRH]; rfl
        have e2 : m2A[k]? = mR0[k]? := by
          rw [← huO, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
            Std.ExtHashMap.getElem?_eq_none hnoO, Option.or_none]
        rw [← e2, e1]
      -- Erase `q .. q+7` from `mR0` to build complement `mComp`!
      let mComp := (((((((mR0.erase q).erase (q + 1#64)).erase (q + 2#64)).erase (q + 3#64)).erase
        (q + 4#64)).erase (q + 5#64)).erase (q + 6#64)).erase (q + 7#64)
      have hmH_iff : ∀ k, k ∈ mH ↔
          k = q ∨ k = q + 1#64 ∨ k = q + 2#64 ∨ k = q + 3#64 ∨
          k = q + 4#64 ∨ k = q + 5#64 ∨ k = q + 6#64 ∨ k = q + 7#64 := by
        intro k; rw [hasFixedDom_cell64 q hdr.toWord mH hH k]
        constructor
        · rintro ⟨i, hi, rfl⟩
          have h8 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
          rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
        · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
          · exact ⟨0, by decide, by simp⟩
          · exact ⟨1, by decide, rfl⟩
          · exact ⟨2, by decide, rfl⟩
          · exact ⟨3, by decide, rfl⟩
          · exact ⟨4, by decide, rfl⟩
          · exact ⟨5, by decide, rfl⟩
          · exact ⟨6, by decide, rfl⟩
          · exact ⟨7, by decide, rfl⟩
      have hCnone : ∀ k, k ∈ mH → mComp[k]? = none := fun k hk => by
        dsimp only [mComp]
        rcases (hmH_iff k).mp hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      have hCsome : ∀ k, k ∉ mH → mComp[k]? = mR0[k]? := fun k hk => by
        dsimp only [mComp]
        have hne := mt (hmH_iff k).mpr hk; simp only [not_or] at hne
        rcases hne with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
        simp [Std.ExtHashMap.getElem?_erase, Ne.symm h0, Ne.symm h1, Ne.symm h2, Ne.symm h3,
          Ne.symm h4, Ne.symm h5, Ne.symm h6, Ne.symm h7]
      refine ⟨Eq mComp, sep_iff.mpr ⟨mH, mComp, ?_, ?_, hH, rfl⟩⟩
      · apply Std.ExtHashMap.ext_getElem?; intro k
        rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union]
        by_cases hk : k ∈ mH
        · rw [hCnone k hk, Option.none_or]; exact (hSubR k hk).symm
        · rw [Std.ExtHashMap.getElem?_eq_none hk, Option.or_none, hCsome k hk]
      · apply Std.ExtHashMap.eq_empty_iff_forall_not_mem.mpr; intro k hk
        rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hk
        have h0 := hCnone k hk.1; rw [Std.ExtHashMap.getElem?_eq_some_getElem hk.2] at h0; cases h0
    obtain ⟨Rr, hRr⟩ := hHdrInR
    have hPreHdr : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
        LeanObjHdr.bytesRep.atPtr q hdr ⋆ Rr) m := by
      have s := sep_mono_r (P := MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm)
        (fun _ h => h ▸ hRr) hm
      rwa [← sep_assoc] at s
    exact hEx0.1 q c ⟨hlvQ0, hNotH0, hNotDel0, hNotMpz0⟩ hdr regs rm Rr hPreHdr hrcNeQ
  · intro r oNew mpD lcap hoNew hmpNew
    by_cases hrp : r = p
    · subst hrp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hoNew
      subst hoNew; rw [hmpz] at hmpNew; cases hmpNew
    · simp only [LkHeapMap.insert, hrp, ↓reduceIte] at hoNew
      exact hEx0.2 r oNew mpD lcap hoNew hmpNew

private theorem hdr_patch_transfer_back_q {rt p q : BitVec 64} {c : Nat}
    {regs regsQ : List RegionEntry} {live : AllocMap} {rm rmQ : LkRtMeta}
    {h1 h2 hdr : LeanObjHdr} {Ptail Rq : Mem 64 → Prop} {m mw mR : Mem 64}
    (hp16 : p.toNat % 16 = 0) (hlvQ : live q = some c) (hqp : q ≠ p)
    (hm : (LeanObjHdr.bytesRep.atPtr p h1 ⋆ Eq mR) m)
    (hmw : (LeanObjHdr.bytesRep.atPtr p h2 ⋆ Eq mR) mw)
    (hMRInR : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ Ptail) mR)
    (hHdrQ : (MultiHeapInv rt regsQ live ⋆ lkRtMetaMem rt rmQ ⋆
      LeanObjHdr.bytesRep.atPtr q hdr ⋆ Rq) mw) :
    ∃ R0, (MultiHeapInv rt regsQ live ⋆ lkRtMetaMem rt rmQ ⋆
      LeanObjHdr.bytesRep.atPtr q hdr ⋆ R0) m := by
  obtain ⟨mP1, _, hu1, hd1, hP1, rfl⟩ := sep_iff.mp hm
  obtain ⟨mP2, _, hu2, hd2, hP2, rfl⟩ := sep_iff.mp hmw
  obtain ⟨mA, mB, huA, hdA, hA, _⟩ := sep_iff.mp hHdrQ
  have hq16 : q.toNat % 16 = 0 := by
    obtain ⟨mMH, _, _, _, hMH, _⟩ := sep_iff.mp (show (MultiHeapInv rt regsQ live ⋆
      (lkRtMetaMem rt rmQ ⋆ LeanObjHdr.bytesRep.atPtr q hdr ⋆ Rq)) mw by
        have e : (MultiHeapInv rt regsQ live ⋆ lkRtMetaMem rt rmQ ⋆
            LeanObjHdr.bytesRep.atPtr q hdr ⋆ Rq) =
          (MultiHeapInv rt regsQ live ⋆
            (lkRtMetaMem rt rmQ ⋆ LeanObjHdr.bytesRep.atPtr q hdr ⋆ Rq)) := by ac_rfl
        exact e ▸ hHdrQ)
    exact multiHeapInv_live_mod16 hMH hlvQ
  have hDisjKey : ∀ k, k ∈ mA → ¬ ∃ j < 8, k = p + BitVec.ofNat 64 j := by
    intro k hk hInR
    have hkP2 : k ∈ mP2 := (hasFixedDom_cell64 p _ mP2 hP2 k).mpr hInR
    have hkNotR : k ∉ mR := fun hr =>
      (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd2 k)
        (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hkP2, hr⟩)
    obtain ⟨mMR, mH, huMR, hdMRH, hMR, hH⟩ := sep_iff.mp hA
    rw [← huMR, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hk
    rcases hk with hkMR | hkH
    · obtain ⟨mMH, mRm, huMH, hdMHR, hMH, hRm⟩ := sep_iff.mp hMR
      rw [← huMH, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hkMR
      rcases hkMR with hkMH | hkRm
      · obtain ⟨mMH0, mRest0, hu0, hd0, hMH0, _⟩ := sep_iff.mp (show (MultiHeapInv rt regs live ⋆
          (lkRtMetaMem rt rm ⋆ Ptail)) mR by rwa [sep_assoc] at hMRInR)
        have hSplit0 : (MultiHeapInv rt regs live ⋆ Eq (mP2.union mRest0)) mw := by
          have t : (Eq mP2 ⋆ (MultiHeapInv rt regs live ⋆ Eq mRest0)) mw :=
            sep_iff.mpr ⟨mP2, mR, hu2, hd2, rfl,
              sep_iff.mpr ⟨mMH0, mRest0, hu0, hd0, hMH0, rfl⟩⟩
          have e : (Eq mP2 ⋆ (MultiHeapInv rt regs live ⋆ Eq mRest0)) =
            (MultiHeapInv rt regs live ⋆ (Eq mP2 ⋆ Eq mRest0)) := by ac_rfl
          obtain ⟨m1', m2', hu', hd', h1', h2'⟩ := sep_iff.mp (e ▸ t)
          obtain ⟨_, _, hu2', _, rfl, rfl⟩ := sep_iff.mp h2'
          exact sep_iff.mpr ⟨m1', m2', hu', hd', h1', hu2'⟩
        have hSplit1 : (MultiHeapInv rt regsQ live ⋆ Eq ((mRm.union mH).union mB)) mw := by
          have t : (((MultiHeapInv rt regsQ live ⋆ Eq mRm) ⋆ Eq mH) ⋆ Eq mB) mw :=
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
      · obtain ⟨mRm0, mRest0, hu0, _, hRm0, _⟩ := sep_iff.mp (show (lkRtMetaMem rt rm ⋆
            (MultiHeapInv rt regs live ⋆ Ptail)) mR by
          have e : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ Ptail) =
            (lkRtMetaMem rt rm ⋆ (MultiHeapInv rt regs live ⋆ Ptail)) := by ac_rfl
          exact e ▸ hMRInR)
        have hkRm0 : k ∈ mRm0 := by
          rw [hasFixedDom_lkRtMetaMem rt rm mRm0 hRm0 k,
            ← hasFixedDom_lkRtMetaMem rt rmQ mRm hRm k]; exact hkRm
        exact hkNotR (by rw [← hu0, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
                         exact Or.inl hkRm0)
    · rw [hasFixedDom_cell64 q hdr.toWord mH hH k] at hkH
      obtain ⟨i, hi, rfl⟩ := hkH; obtain ⟨j, hj, heq⟩ := hInR
      have hmod : (q + BitVec.ofNat 64 i).toNat % 8 = (p + BitVec.ofNat 64 j).toNat % 8 :=
        congrArg (fun x => x.toNat % 8) heq
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hmod
      have hij : i = j := by omega
      subst hij
      have hsub := congrArg (fun x => x - BitVec.ofNat 64 i) heq
      simp only [BitVec.add_sub_cancel] at hsub; exact hqp hsub
  let mB' := (((((((mB.erase p).erase (p + 1#64)).erase (p + 2#64)).erase (p + 3#64)).erase
    (p + 4#64)).erase (p + 5#64)).erase (p + 6#64)).erase (p + 7#64)
  have hP_iff : ∀ k, (∃ j < 8, k = p + BitVec.ofNat 64 j) ↔
      k = p ∨ k = p + 1#64 ∨ k = p + 2#64 ∨ k = p + 3#64 ∨
      k = p + 4#64 ∨ k = p + 5#64 ∨ k = p + 6#64 ∨ k = p + 7#64 := fun k => by
    constructor
    · rintro ⟨j, hj, rfl⟩
      have h8 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
      rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, by decide, by simp⟩
      · exact ⟨1, by decide, rfl⟩
      · exact ⟨2, by decide, rfl⟩
      · exact ⟨3, by decide, rfl⟩
      · exact ⟨4, by decide, rfl⟩
      · exact ⟨5, by decide, rfl⟩
      · exact ⟨6, by decide, rfl⟩
      · exact ⟨7, by decide, rfl⟩
  have hmB'_none : ∀ k, (∃ j < 8, k = p + BitVec.ofNat 64 j) → mB'[k]? = none := fun k h => by
    dsimp only [mB']
    rcases (hP_iff k).mp h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hmB'_some : ∀ k, ¬ (∃ j < 8, k = p + BitVec.ofNat 64 j) → mB'[k]? = mB[k]? := fun k h => by
    dsimp only [mB']
    have hne := mt (hP_iff k).mpr h; simp only [not_or] at hne
    rcases hne with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
    simp [Std.ExtHashMap.getElem?_erase, Ne.symm h0, Ne.symm h1, Ne.symm h2, Ne.symm h3,
      Ne.symm h4, Ne.symm h5, Ne.symm h6, Ne.symm h7]
  let mComp := mP1.union mB'
  refine ⟨Eq mComp, sep_iff.mpr ⟨mA, mComp, ?_, ?_, hA, rfl⟩⟩
  · apply Std.ExtHashMap.ext_getElem?; intro k
    rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union]
    by_cases hInR : ∃ j < 8, k = p + BitVec.ofNat 64 j
    · have hkP1 : k ∈ mP1 := (hasFixedDom_cell64 p _ mP1 hP1 k).mpr hInR
      have hkNotA : k ∉ mA := fun ha => hDisjKey k ha hInR
      have hkNotB' : k ∉ mB' := fun hb => by
        have h0 := hmB'_none k hInR
        rw [Std.ExtHashMap.getElem?_eq_some_getElem hb] at h0; cases h0
      have hkNotR : k ∉ mR := fun hr =>
        (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd1 k)
          (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hkP1, hr⟩)
      rw [Std.ExtHashMap.getElem?_eq_none hkNotA, Option.or_none]
      dsimp only [mComp]
      rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
        Std.ExtHashMap.getElem?_eq_none hkNotB', Option.none_or,
        ← hu1, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
        Std.ExtHashMap.getElem?_eq_none hkNotR, Option.none_or]
    · have hkNotP1 : k ∉ mP1 := fun h => hInR ((hasFixedDom_cell64 p _ mP1 hP1 k).mp h)
      have hkNotP2 : k ∉ mP2 := fun h => hInR ((hasFixedDom_cell64 p _ mP2 hP2 k).mp h)
      have hCompEq : mComp[k]? = mB[k]? := by
        dsimp only [mComp]
        rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
          Std.ExtHashMap.getElem?_eq_none hkNotP1, Option.or_none, hmB'_some k hInR]
      rw [hCompEq]
      have e1 : m[k]? = mR[k]? := by
        rw [← hu1, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
          Std.ExtHashMap.getElem?_eq_none hkNotP1, Option.or_none]
      have e2 : mw[k]? = mR[k]? := by
        rw [← hu2, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
          Std.ExtHashMap.getElem?_eq_none hkNotP2, Option.or_none]
      rw [e1, ← e2, ← huA, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union]
  · apply Std.ExtHashMap.eq_empty_iff_forall_not_mem.mpr; intro k hk
    rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hk
    dsimp only [mComp] at hk
    rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hk
    rcases hk.2 with hkP1 | hkB'
    · exact hDisjKey k hk.1 ((hasFixedDom_cell64 p _ mP1 hP1 k).mp hkP1)
    · have hkB : k ∈ mB := by
        have h0 := hmB'_some k (hDisjKey k hk.1)
        have hne : mB'[k]? ≠ none := by
          rw [Std.ExtHashMap.getElem?_eq_some_getElem hkB']; simp
        rw [h0] at hne
        exact Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (Option.isSome_iff_ne_none.mpr hne)
      exact (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hdA k)
        (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hk.1, hkB⟩)

private theorem univEnvAt_update_rc_aux {rt p : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr : BitVec 64} {ExtFrame KeepMeta : Mem 64 → Prop}
    {lkenv : LkEnv} {eqQ : Bool} {H : LkHeapMap} {o : LkHeapObj} {rc' : BitVec 32}
    {m mw mR : Mem 64}
    (ho : H p = some o) (hrc' : rc' ≠ 0#32)
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H m)
    (hm : (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ Eq mR) m)
    (hmw : (LeanObjHdr.bytesRep.atPtr p { o.hdr with rc := rc' } ⋆ Eq mR) mw) :
    UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ
      (H.insert p { o with hdr := { o.hdr with rc := rc' } }) mw := by
  rcases hEnv with ⟨hKmF, errBuf, pad, F, es, cap, len, tomb, ver, upGen, qi, tl, slots,
    hKm, hsep, hExQ⟩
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
  obtain ⟨mS, mRest, huS, hdS, hS, hRest⟩ := sep_iff.mp hSep1
  rcases hS with ⟨regs, live, rm, addrsH, hnd, hdom, hwf, hne, hqi, htl, hsl, hc0, hcne,
    hcnt, hpwf, hsnd, hcmp, hunu, hmS⟩
  let H' := H.insert p { o with hdr := { o.hdr with rc := rc' } }
  have hLeStep : H ⊆_heap H' := by
    intro q o0 _ hq
    by_cases hqp : q = p
    · subst hqp; rw [ho] at hq; cases hq
      exact ⟨{ o with hdr := { o.hdr with rc := rc' } }, by simp [H', LkHeapMap.insert],
        rfl, rfl, rfl, rfl⟩
    · exact ⟨o0, by simp [H', LkHeapMap.insert, hqp, hq], rfl, rfl, rfl, rfl⟩
  have hmemP : p ∈ addrsH := (hdom p).mp ⟨o, ho⟩
  let Pout := MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ LkDelStackIdleMem rm live ⋆
    (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
     (if cap = 0#64 then emp
      else lkEnvSlots es slots ⋆
           region (es + BitVec.ofNat 64 (cap.toNat * 32))
             (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆
    (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
      addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)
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
      sep_iff.mpr ⟨mS, mRest, huS, hdS, hmS, hRest⟩
    have e : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆
        LkDelStackIdleMem rm live ⋆
        (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
         (if cap = 0#64 then emp
          else lkEnvSlots es slots ⋆
               region (es + BitVec.ofNat 64 (cap.toNat * 32))
                 (allocCap (cap.toNat * 32) - cap.toNat * 32)))) ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) =
      (lkHeapObjsMem H addrsH ⋆ Pout) := by dsimp only [Pout]; ac_rfl
    exact e ▸ t
  have h2 := lkHeapObjsMem_replace_hdr_env (rc' := rc') hnd hmemP ho h1 hm hmw
  have hKm' : KeepMeta mw := by
    obtain ⟨mO1, mP, huP, hdP, hO1, hP⟩ := sep_iff.mp h1
    have h2' := lkHeapObjsMem_replace_hdr_env (rc' := rc') hnd hmemP ho
      (sep_iff.mpr ⟨mO1, mP, huP, hdP, hO1, rfl⟩) hm hmw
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
        dsimp only [Pout]; ac_rfl
      exact e ▸ hP
    obtain ⟨mMF, mTail, huMT, hdMT, hMF, _⟩ := sep_iff.mp hPm
    obtain ⟨mMH, mExt, huME, hdME, hMH, hExt⟩ := sep_iff.mp hMF
    have hPre : (MultiHeapInv rt regs live ⋆ Eq mExt ⋆ (Eq mTail ⋆ Eq mO1)) m := by
      have t : (Eq mO1 ⋆ ((MultiHeapInv rt regs live ⋆ Eq mExt) ⋆ Eq mTail)) m :=
        sep_iff.mpr ⟨mO1, mP, huP, hdP, rfl,
          sep_iff.mpr ⟨mMF, mTail, huMT, hdMT, sep_iff.mpr ⟨mMH, mExt, huME, hdME, hMH, rfl⟩, rfl⟩⟩
      have e : (Eq mO1 ⋆ ((MultiHeapInv rt regs live ⋆ Eq mExt) ⋆ Eq mTail)) =
        (MultiHeapInv rt regs live ⋆ Eq mExt ⋆ (Eq mTail ⋆ Eq mO1)) := by ac_rfl
      exact e ▸ t
    have hPost : (MultiHeapInv rt regs live ⋆ Eq mExt ⋆ (Eq mTail ⋆ Eq mO2)) mw := by
      have t : (Eq mO2 ⋆ ((MultiHeapInv rt regs live ⋆ Eq mExt) ⋆ Eq mTail)) mw :=
        sep_iff.mpr ⟨mO2, mP, huP2, hdP2, rfl,
          sep_iff.mpr ⟨mMF, mTail, huMT, hdMT, sep_iff.mpr ⟨mMH, mExt, huME, hdME, hMH, rfl⟩, rfl⟩⟩
      have e : (Eq mO2 ⋆ ((MultiHeapInv rt regs live ⋆ Eq mExt) ⋆ Eq mTail)) =
        (MultiHeapInv rt regs live ⋆ Eq mExt ⋆ (Eq mTail ⋆ Eq mO2)) := by ac_rfl
      exact e ▸ t
    exact hKmF.same_live hExt hPre hPost hKm
  have hsep' : (SfEnvLiveCoreAt rt H' envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
      lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F) mw := by
    have h3 : (((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H' addrsH ⋆
        LkDelStackIdleMem rm live ⋆
        (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
         (if cap = 0#64 then emp
          else lkEnvSlots es slots ⋆
               region (es + BitVec.ofNat 64 (cap.toNat * 32))
                 (allocCap (cap.toNat * 32) - cap.toNat * 32))))) ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) mw := by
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
        dsimp only [Pout]; ac_rfl
      exact e ▸ h2
    have h4 : (SfEnvLiveCoreAt rt H' envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) mw := by
      refine sep_mono (P' := SfEnvLiveCoreAt rt H' envPtr lkenv es cap len tomb ver upGen qi tl
        slots) (fun _ hc => ⟨regs, live, rm, addrsH, hnd, ?_, ?_, hne, hqi, htl, hsl, hc0, hcne,
        hcnt, hpwf, ?_, ?_, hunu, hc⟩) h3
      · intro q; by_cases hqp : q = p
        · subst hqp; simp [H', LkHeapMap.insert, hmemP]
        · simp [H', LkHeapMap.insert, hqp, hdom q]
      · intro q oq hq; by_cases hqp : q = p
        · subst hqp; simp only [H', LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
          have w := hwf q o ho
          have hpayWf : o.pay.Wf { o.hdr with rc := rc' } o.cap := by
            cases hp : o.pay <;> rw [hp] at w <;> exact w.2.2.2.2.2.1
          exact ⟨w.1, w.2.1, w.2.2.1, hrc', w.2.2.2.2.1, hpayWf,
            fun objs sc hp => w.2.2.2.2.2.2.1 objs sc hp, w.2.2.2.2.2.2.2⟩
        · simp only [H', LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hwf q oq hq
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
  refine ⟨hKmF, errBuf, pad, F, es, cap, len, tomb, ver, upGen, qi, tl, slots,
    hKm', hsep', fun hEqQ regs1 live1 rm1 R1 hDc1 hM1 => ?_⟩
  -- Transfer `ExtraLivePinSafe`: only `[p, p+8)` changed (`p ∈ dom(H')`), so `q ≠ p` and `q % 16 =
  -- 0`!
  have hPreM : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
      (LkDelStackIdleMem rm live ⋆
       (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
        (if cap = 0#64 then emp
         else lkEnvSlots es slots ⋆
              region (es + BitVec.ofNat 64 (cap.toNat * 32))
                (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆
       (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
         addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F) ⋆
       lkHeapObjsMem H addrsH)) m := by
    have e : (lkHeapObjsMem H addrsH ⋆ Pout) =
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
        (LkDelStackIdleMem rm live ⋆
         (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
          (if cap = 0#64 then emp
           else lkEnvSlots es slots ⋆
                region (es + BitVec.ofNat 64 (cap.toNat * 32))
                  (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆
         (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
           addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F) ⋆
         lkHeapObjsMem H addrsH)) := by dsimp only [Pout]; ac_rfl
    exact e ▸ h1
  have hPostM : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
      (LkDelStackIdleMem rm live ⋆
       (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
        (if cap = 0#64 then emp
         else lkEnvSlots es slots ⋆
              region (es + BitVec.ofNat 64 (cap.toNat * 32))
                (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆
       (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
         addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F) ⋆
       lkHeapObjsMem H' addrsH)) mw := by
    have e : (lkHeapObjsMem H' addrsH ⋆ Pout) =
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
        (LkDelStackIdleMem rm live ⋆
         (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
          (if cap = 0#64 then emp
           else lkEnvSlots es slots ⋆
                region (es + BitVec.ofNat 64 (cap.toNat * 32))
                  (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆
         (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
           addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F) ⋆
         lkHeapObjsMem H' addrsH)) := by dsimp only [Pout]; ac_rfl
    exact e ▸ h2
  have hLvEq : live1 = live := by
    obtain ⟨_, hmA, _⟩ := sep_tighten_r (show (MultiHeapInv rt regs1 live1 ⋆
      (lkRtMetaMem rt rm1 ⋆ R1)) mw by rwa [sep_assoc] at hM1)
    obtain ⟨_, hmB, _⟩ := sep_tighten_r (show (MultiHeapInv rt regs live ⋆ _) mw by
      rwa [sep_assoc] at hPostM)
    exact (multiHeapInv_det_split hmA hmB).2.1
  subst live1
  have hRmLt : rm.delCap < 2 ^ 64 := by
    have hD : ∃ R0, (LkDelStackIdleMem rm live ⋆ R0) m := by sep_pick h1
    obtain ⟨_, hD'⟩ := hD; obtain ⟨_, _, _, _, hDm, _⟩ := sep_iff.mp hD'
    by_cases hc : rm.delCap = 0
    · rw [hc]; decide
    · obtain ⟨_, dcb, _, _, hleD, hfitD, _, _⟩ := hDm.2.2 (Nat.pos_of_ne_zero hc); omega
  have hEx0 : ExtraLivePinSafe rt H rm live m := hExQ hEqQ regs live rm _ hRmLt hPreM
  have hDelEq : rm1.delStack = rm.delStack ∧ rm1.delCap = rm.delCap := by
    have hA : (lkRtMetaMem rt rm1 ⋆ (MultiHeapInv rt regs1 live ⋆ R1)) mw := by
      have e : (MultiHeapInv rt regs1 live ⋆ lkRtMetaMem rt rm1 ⋆ R1) =
        (lkRtMetaMem rt rm1 ⋆ (MultiHeapInv rt regs1 live ⋆ R1)) := by ac_rfl
      exact e ▸ hM1
    have hB : (lkRtMetaMem rt rm ⋆
        (MultiHeapInv rt regs live ⋆ LkDelStackIdleMem rm live ⋆
         (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
          (if cap = 0#64 then emp
           else lkEnvSlots es slots ⋆
                region (es + BitVec.ofNat 64 (cap.toNat * 32))
                  (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆
         (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
           addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F) ⋆
         lkHeapObjsMem H' addrsH)) mw := by
      have e : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
          (LkDelStackIdleMem rm live ⋆
           (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
            (if cap = 0#64 then emp
             else lkEnvSlots es slots ⋆
                  region (es + BitVec.ofNat 64 (cap.toNat * 32))
                    (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆
           (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
             addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F) ⋆
           lkHeapObjsMem H' addrsH)) =
        (lkRtMetaMem rt rm ⋆
          (MultiHeapInv rt regs live ⋆ LkDelStackIdleMem rm live ⋆
           (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
            (if cap = 0#64 then emp
             else lkEnvSlots es slots ⋆
                  region (es + BitVec.ofNat 64 (cap.toNat * 32))
                    (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆
           (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
             addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F) ⋆
           lkHeapObjsMem H' addrsH)) := by ac_rfl
      exact e ▸ hPostM
    exact lkRtMeta_delStack_cap_eq_q hDc1 hRmLt hA hB
  refine ⟨?_, ?_⟩
  · intro q c ⟨hlvQ, hNotH', hNotDel1, hNotMpz'⟩ hdr regsQ rmQ Rq hHdrQ hrcNeQ
    have hqp : q ≠ p := fun heq => by subst heq; simp [LkHeapMap.insert] at hNotH'
    have hNotH0 : H q = none :=
      by simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hNotH'; exact hNotH'
    have hNotDel0 : 0 < rm.delCap → q ≠ rm.delStack :=
      by rw [← hDelEq.1, ← hDelEq.2]; exact hNotDel1
    have hNotMpz0 : ∀ r oH, H r = some oH → oH.pay.mpzBuf? ≠ some (q, c) := by
      intro r oH hr
      by_cases hrp : r = p
      · subst hrp; rw [ho] at hr; cases hr
        exact hNotMpz' r { o with hdr := { o.hdr with rc := rc' } } (by simp [LkHeapMap.insert])
      · exact hNotMpz' r oH (by simp [LkHeapMap.insert, hrp, hr])
    -- `h2` gives `LeanObjHdr.bytesRep.atPtr p { o.hdr with rc := rc' } ⋆ MultiHeapInv ⋆ lkRtMetaMem
    -- ⋆ ...`
    -- So `MultiHeapInv ⋆ lkRtMetaMem ⋆ hdr(q)` is disjoint from `[p, p+8)` (`p % 16 = 0`, `q % 16 =
    -- 0`, `q ≠ p`)!
    obtain ⟨mP1, _, hu1, hd1, hP1, rfl⟩ := sep_iff.mp hm
    obtain ⟨mP2, _, hu2, hd2, hP2, rfl⟩ := sep_iff.mp hmw
    obtain ⟨mA, mB, huA, hdA, hA, _⟩ := sep_iff.mp hHdrQ
    have hDisjO : (LeanObjHdr.bytesRep.atPtr p { o.hdr with rc := rc' } ⋆
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
          (o.pay.atPtr p o.cap ⋆ lkHeapObjsMem (H'.erase p) (addrsH.erase p) ⋆
            LkDelStackIdleMem rm live ⋆
            (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
             (if cap = 0#64 then emp
              else lkEnvSlots es slots ⋆
                   region (es + BitVec.ofNat 64 (cap.toNat * 32))
                     (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆
            (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
              addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)))) mw := by
      have hho' : H' p = some { o with hdr := { o.hdr with rc := rc' } } := by
        simp [H', LkHeapMap.insert]
      obtain ⟨mO', mP', hu', hd', hO', hP'⟩ := sep_iff.mp h2
      have hsp := lkHeapObjsMem_split_elem hho' hnd hmemP hO'
      dsimp only [LkHeapObj.atPtr] at hsp
      have t : ((LeanObjHdr.bytesRep.atPtr p { o.hdr with rc := rc' } ⋆ o.pay.atPtr p o.cap ⋆
          lkHeapObjsMem (H'.erase p) (addrsH.erase p)) ⋆ Pout) mw :=
        sep_iff.mpr ⟨mO', mP', hu', hd', hsp, hP'⟩
      have e : ((LeanObjHdr.bytesRep.atPtr p { o.hdr with rc := rc' } ⋆ o.pay.atPtr p o.cap ⋆
          lkHeapObjsMem (H'.erase p) (addrsH.erase p)) ⋆ Pout) =
        (LeanObjHdr.bytesRep.atPtr p { o.hdr with rc := rc' } ⋆
          (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
            (o.pay.atPtr p o.cap ⋆ lkHeapObjsMem (H'.erase p) (addrsH.erase p) ⋆
              LkDelStackIdleMem rm live ⋆
              (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
               (if cap = 0#64 then emp
                else lkEnvSlots es slots ⋆
                     region (es + BitVec.ofNat 64 (cap.toNat * 32))
                       (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆
              (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
                addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)))) := by
        dsimp only [Pout]; ac_rfl
      exact e ▸ t
    have hMRInR : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
        (o.pay.atPtr p o.cap ⋆ lkHeapObjsMem (H'.erase p) (addrsH.erase p) ⋆
          LkDelStackIdleMem rm live ⋆
          (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
           (if cap = 0#64 then emp
            else lkEnvSlots es slots ⋆
                 region (es + BitVec.ofNat 64 (cap.toNat * 32))
                   (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆
          (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
            addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F))) mR := by
      obtain ⟨mR0, hmR0, hP0⟩ := sep_tighten_r hDisjO
      have rflR : mR0 = mR := sep_fixedDom_cancel (hasFixedDom_cell64 p _) (hasFixedDom_cell64 p _)
        hmR0 hmw
      exact rflR ▸ hP0
    obtain ⟨R0, hPreAll⟩ :=
      hdr_patch_transfer_back_q (hwf p o ho).2.2.1 hlvQ hqp hm hmw hMRInR hHdrQ
    exact hEx0.1 q c ⟨hlvQ, hNotH0, hNotDel0, hNotMpz0⟩ hdr regsQ rmQ R0 hPreAll hrcNeQ
  · intro r oNew mpD lcap hoNew hmpNew
    by_cases hrp : r = p
    · subst hrp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hoNew
      subst hoNew; exact hEx0.2 r o mpD lcap ho hmpNew
    · simp only [LkHeapMap.insert, hrp, ↓reduceIte] at hoNew
      exact hEx0.2 r oNew mpD lcap hoNew hmpNew

/-- `lkIncSpec` step on `UnivEnvAt` exposing exact `H.incAtN o 1` and `H ⊆_heap H.incAtN o 1`. -/
theorem univEnvAt_inc_step {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr o : BitVec 64} {ExtFrame KeepMeta : Mem 64 → Prop}
    {lkenv : LkEnv} {eqQ : Bool} {H : LkHeapMap} {m : Mem 64} {Q : Post []}
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H m)
    (hIn : o = 0#64 ∨ isTaggedScalar o = true ∨ ∃ eo, H o = some eo)
    (hInc : lkIncSpec (o, ()) m Q (fun _ _ _ _ => False)) :
    lkIncSpec (o, ()) m
      (fun () m' =>
        Q () m' ∧ (H ⊆_heap (H.incAtN o 1)) ∧
        UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ (H.incAtN o 1) m')
      (fun _ _ _ _ => False) := by
  dsimp only [lkIncSpec] at hInc ⊢
  by_cases htriv : o = 0#64 ∨ isTaggedScalar o = true
  · rw [ite_eq_left htriv] at hInc ⊢
    have hNone : H o = none := by
      cases hho : H o with
      | none => rfl
      | some eo =>
        have hw := lkLiveHeapInv_wf (univEnvAt_to_liveHeapInv hEnv) o eo hho
        rcases htriv with rfl | hsc
        · exact absurd rfl hw.1
        · rw [hw.2] at hsc; cases hsc
    have hEq : H.incAtN o 1 = H := by unfold LkHeapMap.incAtN; rw [hNone]
    rw [hEq]; exact ⟨hInc, LkHeapLe.refl H, hEnv⟩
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
    obtain ⟨F0, hF0⟩ := univEnvAt_to_liveHeapInv hEnv
    obtain ⟨_, _, _, _, ⟨_, _, _, _, _, _, hwf, _⟩, _⟩ := sep_iff.mp hF0
    exact lkIncRcN_ne_zero (hwf o eo heo).2.2.2.1
  have hhdrForm : lkIncRcN eo.hdr 1 = { eo.hdr with rc := (lkIncRcN eo.hdr 1).rc } := by
    obtain ⟨ht, hoth, hcs⟩ := lkIncRcN_fields_env eo.hdr 1
    cases h1 : lkIncRcN eo.hdr 1
    rw [h1] at ht hoth hcs; dsimp only at ht hoth hcs; subst ht hoth hcs; rfl
  have hIncEq : H.incAtN o 1 =
      H.insert o { eo with hdr := { eo.hdr with rc := (lkIncRcN eo.hdr 1).rc } } := by
    unfold LkHeapMap.incAtN; rw [heo]; dsimp only; rw [hhdrForm]
  rw [hIncEq]
  refine ⟨hQ', ?_, univEnvAt_update_rc_aux heo hrcNe hEnv hmR (hhdrForm ▸ hm')⟩
  have := lkHeapLe_of_inc heo; rwa [hhdrForm] at this

/-- Non-last-ref `lkDecCoreSpec` step on `UnivEnvAt` (for normal ST `rc ≥ 2` or sticky/immortal). -/
theorem univEnvAt_dec_nonLastRef_step {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr o : BitVec 64} {ExtFrame KeepMeta : Mem 64 → Prop}
    {lkenv : LkEnv} {eqQ : Bool} {H : LkHeapMap} {eo : LkHeapObj}
    {m : Mem 64} {Q : Post [i32]}
    (ho : H o = some eo) (hnl : lkRcIsLastRef eo.hdr.rc = false)
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H m)
    (hDec : lkDecCoreSpec (rt, o, ()) m Q (fun _ _ _ _ => False)) :
    lkDecCoreSpec (rt, o, ()) m
      (fun r m' =>
        Q r m' ∧ (H ⊆_heap (H.decSharedAt o)) ∧
        UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ (H.decSharedAt o) m')
      (fun _ _ _ _ => False) := by
  obtain ⟨F0, hF0⟩ := univEnvAt_to_liveHeapInv hEnv
  have hStep := lkDecCoreSpec_nonLastRef_step ho hnl hF0 hDec
  refine lkDecCoreSpec_mono _ _ _ _ _ _ hStep fun r m' ⟨hq, _, _, _, mR, hm, hm'⟩ => ?_
  have hrc0 : eo.hdr.rc ≠ 0#32 := by
    obtain ⟨_, _, _, _, ⟨_, _, _, _, _, _, hwf, _⟩, _⟩ := sep_iff.mp hF0
    exact (hwf o eo ho).2.2.2.1
  have hrc' : (lkDecRc1 eo.hdr).rc ≠ 0#32 := lkDecRc1_never_zero hrc0
  have hhdrForm : lkDecRc1 eo.hdr = { eo.hdr with rc := (lkDecRc1 eo.hdr).rc } := by
    unfold lkDecRc1; split
    · rfl
    · split <;> rfl
  have hDecEq : H.decSharedAt o =
      H.insert o { eo with hdr := { eo.hdr with rc := (lkDecRc1 eo.hdr).rc } } := by
    unfold LkHeapMap.decSharedAt; rw [ho]; dsimp only; rw [hhdrForm]
  rw [hDecEq]
  refine ⟨hq, ?_, univEnvAt_update_rc_aux ho hrc' hEnv hm (hhdrForm ▸ hm')⟩
  have := lkHeapLe_of_dec ho; rwa [hhdrForm] at this

theorem univEnvAt_same_live {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr : BitVec 64} {ExtFrame KeepMeta : Mem 64 → Prop}
    {lkenv : LkEnv} {eqQ : Bool} {H : LkHeapMap}
    {regs regs' : List RegionEntry} {live : AllocMap} {mR m m' : Mem 64}
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H m)
    (hm : (MultiHeapInv rt regs live ⋆ Eq mR) m)
    (hm' : (MultiHeapInv rt regs' live ⋆ Eq mR) m') :
    UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H m' := by
  rcases hEnv with ⟨hKmF, errBuf, pad, F, es, cap, len, tomb, ver, upGen, qi, tl, slots,
    hKm, hsep, hExQ⟩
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
  obtain ⟨mS, mRest, huS, hdS, hS, hRest⟩ := sep_iff.mp hSep1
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
      sep_iff.mpr ⟨mS, mRest, huS, hdS, hmS, hRest⟩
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
    obtain ⟨mMH0, _, hu0, hd0, hMH0, rfl⟩ := sep_iff.mp hmR0
    have hPre : (MultiHeapInv rt regs0 live0 ⋆ Eq mF ⋆ Eq mTail) m := by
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
  refine ⟨hKmF, errBuf, pad, F, es, cap, len, tomb, ver, upGen, qi, tl, slots,
    hKm', hsep', fun hEqQ regs1 live1 rm1 R1 hDc1 hM1 => ?_⟩
  obtain ⟨mR1, hmR1, hPR1⟩ := sep_tighten_r (show (MultiHeapInv rt regs1 live1 ⋆
    (lkRtMetaMem rt rm1 ⋆ R1)) m' by rwa [sep_assoc] at hM1)
  obtain ⟨_, hLv1Eq, hReq1⟩ := multiHeapInv_det_split hmR1 hm'
  subst live1; rw [hReq1] at hPR1
  obtain ⟨mMH0, _, hu0, hd0, hMH0, rfl⟩ := sep_iff.mp hmR0
  have hPre1 : (MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm1 ⋆ R1) m := by
    have t : (MultiHeapInv rt regs0 live0 ⋆ (lkRtMetaMem rt rm1 ⋆ R1)) m :=
      sep_iff.mpr ⟨mMH0, mR0, hu0, hd0, hMH0, hPR1⟩
    rwa [← sep_assoc] at t
  have hEx0 := hExQ hEqQ regs0 live0 rm1 R1 hDc1 hPre1
  refine ⟨?_, hEx0.2⟩
  intro q c hEx hdr regsQ rmQ Rq hHdrQ hrcNeQ
  obtain ⟨mRq, hmRq, hPRq⟩ := sep_tighten_r (show (MultiHeapInv rt regsQ live0 ⋆
    (lkRtMetaMem rt rmQ ⋆ LeanObjHdr.bytesRep.atPtr q hdr ⋆ Rq)) m' by
      have e : (MultiHeapInv rt regsQ live0 ⋆ lkRtMetaMem rt rmQ ⋆
          LeanObjHdr.bytesRep.atPtr q hdr ⋆ Rq) =
        (MultiHeapInv rt regsQ live0 ⋆
          (lkRtMetaMem rt rmQ ⋆ LeanObjHdr.bytesRep.atPtr q hdr ⋆ Rq)) := by ac_rfl
      exact e ▸ hHdrQ)
  obtain ⟨_, _, hReqQ⟩ := multiHeapInv_det_split hmRq hm'
  rw [hReqQ] at hPRq
  have hPreQ : (MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rmQ ⋆
      LeanObjHdr.bytesRep.atPtr q hdr ⋆ Rq) m := by
    have t : (MultiHeapInv rt regs0 live0 ⋆
        (lkRtMetaMem rt rmQ ⋆ LeanObjHdr.bytesRep.atPtr q hdr ⋆ Rq)) m :=
      sep_iff.mpr ⟨mMH0, mR0, hu0, hd0, hMH0, hPRq⟩
    have e : (MultiHeapInv rt regs0 live0 ⋆
        (lkRtMetaMem rt rmQ ⋆ LeanObjHdr.bytesRep.atPtr q hdr ⋆ Rq)) =
      (MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rmQ ⋆
        LeanObjHdr.bytesRep.atPtr q hdr ⋆ Rq) := by ac_rfl
    exact e ▸ t
  exact hEx0.1 q c hEx hdr regs0 rmQ Rq hPreQ hrcNeQ

/-- Freeing temporary-DAG `lkDecCoreSpec` step on `UnivEnvAt ... true`: thin wrapper around
`UnivAddDeclCoreWpQuotDrop.sfEnvLiveCoreAt_drop_free_step`! -/
theorem univEnvAt_drop_temp_step {rt envPtr root : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr : BitVec 64} {ExtFrame KeepMeta : Mem 64 → Prop} {lkenv : LkEnv}
    {H : LkHeapMap} {o_root : LkHeapObj} {D B : BitVec 64 → Prop}
    {parent : BitVec 64 → BitVec 64} {m : Mem 64} {Q : Post [i32]}
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv true H m)
    (hRoot : H root = some o_root) (hLast : lkRcIsLastRef o_root.hdr.rc = true)
    (hRootD : D root) (hDInH : ∀ x, D x → ∃ ox, H x = some ox)
    (hDNotEnv : ∀ (es cap len tomb ver upGen : BitVec 64) (qi tl : BitVec 32)
      (slots : List LkEnvSlot) (R : Mem 64 → Prop),
      (SfEnvLiveCoreAt rt H envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆ R) m →
      ∀ x, D x → ¬ EnvSlotsReach H slots x)
    (hDag : TempDagWf H D B parent)
    (hDec : lkDecCoreSpec (rt, root, ()) m Q (fun _ _ _ _ => False)) :
    lkDecCoreSpec (rt, root, ()) m
      (fun r m' => Q r m' ∧ ∃ H_new : LkHeapMap,
        TempDagPost H H_new D B ∧
        UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv true H_new m')
      (fun _ _ _ _ => False) := by
  rcases hEnv with ⟨hKmF, errBuf, pad, F, es, cap, len, tomb, ver, upGen, qi, tl, slots,
    hKm, hsep, hExQ⟩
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
  have hStep := sfEnvLiveCoreAt_drop_free_step hCoreIn hKmF hKm (hExQ rfl)
    hRoot hLast hRootD hDInH (hDNotEnv _ _ _ _ _ _ _ _ _ _ hCoreIn) hDag hDec
  exact lkDecCoreSpec_mono _ _ _ _ _ _ hStep fun r m' ⟨hq, H_new, hPost, hKm', hCore', hEx'⟩ => by
    have hsep' : (SfEnvLiveCoreAt rt H_new envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
        lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F) m' := by
      have e : (SfEnvLiveCoreAt rt H_new envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
          (ExtFrame ⋆
           (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
             addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ F))) =
        (SfEnvLiveCoreAt rt H_new envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
          lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
            addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F) := by ac_rfl
      exact e ▸ hCore'
    exact ⟨hq, H_new, hPost, hKmF, errBuf, pad, F, es, cap, len, tomb, ver, upGen, qi, tl, slots,
      hKm', hsep', fun _ => hEx'⟩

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

/-! ## 3. Read-Only `EnvSlotsIn` Preservation Across Fresh Allocation & Header Updates -/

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
    {opsPtr envPtr : BitVec 64} {ExtFrame KeepMeta : Mem 64 → Prop}
    {lkenv : LkEnv} {eqQ : Bool} {H : LkHeapMap} {m : Mem 64}
    (h : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H m) :
    EnvSlotsIn H envPtr lkenv m := by
  rcases h with ⟨_, errBuf, pad, F, es, cap, len, tomb, ver, upGen, qi, tl, slots, _, hsep, _⟩
  have h1 : (SfEnvLiveCoreAt rt H envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
      (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) m := by
    have e : (SfEnvLiveCoreAt rt H envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
        lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F) =
      (SfEnvLiveCoreAt rt H envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) := by ac_rfl
    exact e ▸ hsep
  obtain ⟨mS, mRest, huS, hdS, hS, hRest⟩ := sep_iff.mp h1
  rcases hS with ⟨regs, live, rm, addrsH, _, _, _, _, _, _, hsl, _, _, _, _, hsnd, hcmp, _, hmS⟩
  refine ⟨es, cap, len, tomb, ver, upGen, qi, tl, slots,
    (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆
      LkDelStackIdleMem rm live) ⋆
    (if cap = 0#64 then emp
     else region (es + BitVec.ofNat 64 (cap.toNat * 32))
            (allocCap (cap.toNat * 32) - cap.toNat * 32)) ⋆
    (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
      addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F), hsl, ?_, hsnd, hcmp⟩
  have t : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆
      LkDelStackIdleMem rm live ⋆
      (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
       (if cap = 0#64 then emp
        else lkEnvSlots es slots ⋆
             region (es + BitVec.ofNat 64 (cap.toNat * 32))
               (allocCap (cap.toNat * 32) - cap.toNat * 32)))) ⋆
      (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) m :=
    sep_iff.mpr ⟨mS, mRest, huS, hdS, hmS, hRest⟩
  by_cases hc : cap = 0#64
  · subst hc; simp only [↓reduceIte, sep_emp] at t ⊢
    have e : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆
        LkDelStackIdleMem rm live ⋆ lkEnvFullMem envPtr es 0#64 len tomb qi tl ver 0#64 upGen) ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) =
      (lkEnvFullMem envPtr es 0#64 len tomb qi tl ver 0#64 upGen ⋆
        ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆
          LkDelStackIdleMem rm live) ⋆
         (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
           addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F))) := by ac_rfl
    exact e ▸ t
  · simp only [hc, ↓reduceIte] at t ⊢
    have e : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆
        LkDelStackIdleMem rm live ⋆
        (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
         (lkEnvSlots es slots ⋆
          region (es + BitVec.ofNat 64 (cap.toNat * 32))
            (allocCap (cap.toNat * 32) - cap.toNat * 32)))) ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) =
      (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆ lkEnvSlots es slots ⋆
        ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆
          LkDelStackIdleMem rm live) ⋆
         region (es + BitVec.ofNat 64 (cap.toNat * 32))
           (allocCap (cap.toNat * 32) - cap.toNat * 32) ⋆
         (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
           addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F))) := by ac_rfl
    exact e ▸ t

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

theorem envSlotsIn_preserve_alloc {rt p : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr : BitVec 64} {ExtFrame KeepMeta : Mem 64 → Prop}
    {lkenv : LkEnv} {eqQ : Bool} {H H_ref : LkHeapMap}
    {regs regs' : List RegionEntry} {live : AllocMap} {rm : LkRtMeta} {k : Nat}
    {o : LkHeapObj} {m m' mR : Mem 64}
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H m)
    (hRef : EnvSlotsIn H_ref envPtr lkenv m)
    (hm : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ Eq mR) m)
    (hm' : (MultiHeapInv rt regs' (live.insert p o.cap) ⋆
      lkRtMetaMem rt { rm with liveObjs := k } ⋆ o.atPtr p ⋆ Eq mR) m') :
    EnvSlotsIn H_ref envPtr lkenv m' := by
  rcases hEnv with ⟨_, errBuf, pad, F, es0, cap0, len0, tomb0, ver0, upGen0, qi0, tl0, slots0,
    _, hsep0, _⟩
  have h1' : (SfEnvLiveCoreAt rt H envPtr lkenv es0 cap0 len0 tomb0 ver0 upGen0 qi0 tl0 slots0 ⋆
      (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) m := by
    have e : (SfEnvLiveCoreAt rt H envPtr lkenv es0 cap0 len0 tomb0 ver0 upGen0 qi0 tl0 slots0 ⋆
        lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F) =
      (SfEnvLiveCoreAt rt H envPtr lkenv es0 cap0 len0 tomb0 ver0 upGen0 qi0 tl0 slots0 ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) := by ac_rfl
    exact e ▸ hsep0
  obtain ⟨mS, mRest, huS, hdS, hS, hRest⟩ := sep_iff.mp h1'
  rcases hS with ⟨regs0, live0, rm0, addrsH, _, _, _, _, _, _, hsl0, _, _, _, _, _, _, _, hmS⟩
  have hmem0 : ((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrsH ⋆
      LkDelStackIdleMem rm0 live0) ⋆
      (lkEnvFullMem envPtr es0 cap0 len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆
       (if cap0 = 0#64 then emp
        else lkEnvSlots es0 slots0 ⋆
             region (es0 + BitVec.ofNat 64 (cap0.toNat * 32))
               (allocCap (cap0.toNat * 32) - cap0.toNat * 32))) ⋆
      (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) m := by
    have t : (((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrsH ⋆
        LkDelStackIdleMem rm0 live0) ⋆
        (lkEnvFullMem envPtr es0 cap0 len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆
         (if cap0 = 0#64 then emp
          else lkEnvSlots es0 slots0 ⋆
               region (es0 + BitVec.ofNat 64 (cap0.toNat * 32))
                 (allocCap (cap0.toNat * 32) - cap0.toNat * 32)))) ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) m :=
      sep_iff.mpr ⟨mS, mRest, huS, hdS, hmS, hRest⟩
    have e : (((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrsH ⋆
        LkDelStackIdleMem rm0 live0) ⋆
        (lkEnvFullMem envPtr es0 cap0 len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆
         (if cap0 = 0#64 then emp
          else lkEnvSlots es0 slots0 ⋆
               region (es0 + BitVec.ofNat 64 (cap0.toNat * 32))
                 (allocCap (cap0.toNat * 32) - cap0.toNat * 32)))) ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) =
      ((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrsH ⋆
        LkDelStackIdleMem rm0 live0) ⋆
        (lkEnvFullMem envPtr es0 cap0 len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆
         (if cap0 = 0#64 then emp
          else lkEnvSlots es0 slots0 ⋆
               region (es0 + BitVec.ofNat 64 (cap0.toNat * 32))
                 (allocCap (cap0.toNat * 32) - cap0.toNat * 32))) ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) := by ac_rfl
    exact e ▸ t
  rcases hRef with ⟨es1, cap1, len1, tomb1, ver1, upGen1, qi1, tl1, slots1, R1, hsl1, hm1, hsnd1,
    hcmp1⟩
  have hDet : es1 = es0 ∧ cap1 = cap0 ∧ len1 = len0 ∧ tomb1 = tomb0 ∧ qi1 = qi0 ∧ tl1 = tl0 ∧
      ver1 = ver0 ∧ (0#64 : BitVec 64) = 0#64 ∧ upGen1 = upGen0 := by
    have h2 : ∃ F2, (lkEnvFullMem envPtr es0 cap0 len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆ F2) m := by
      sep_pick hmem0
    obtain ⟨F2, hf2⟩ := h2; exact lkEnvFullMem_det_q (by rwa [sep_assoc] at hm1) hf2
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, _, rfl⟩ := hDet
  have hSlEq : slots1 = slots0 := by
    by_cases hc : cap1 = 0#64
    · have h1 := List.eq_nil_of_length_eq_zero (by rw [hsl1, hc]; rfl)
      have h2 := List.eq_nil_of_length_eq_zero (by rw [hsl0, hc]; rfl)
      rw [h1, h2]
    · rw [ite_eq_right hc] at hm1 hmem0
      have hA : (lkEnvSlots es1 slots1 ⋆
          (lkEnvFullMem envPtr es1 cap1 len1 tomb1 qi1 tl1 ver1 0#64 upGen1 ⋆ R1)) m := by
        have e : ((lkEnvFullMem envPtr es1 cap1 len1 tomb1 qi1 tl1 ver1 0#64 upGen1 ⋆
            lkEnvSlots es1 slots1) ⋆ R1) =
          (lkEnvSlots es1 slots1 ⋆
            (lkEnvFullMem envPtr es1 cap1 len1 tomb1 qi1 tl1 ver1 0#64 upGen1 ⋆ R1)) := by ac_rfl
        exact e ▸ hm1
      have hB : ∃ F0, (lkEnvSlots es1 slots0 ⋆ F0) m := by sep_pick hmem0
      obtain ⟨F0, hf0⟩ := hB; exact lkEnvSlots_det_q (hsl1.trans hsl0.symm) hA hf0
  subst hSlEq
  let Ptail := lkHeapObjsMem H addrsH ⋆ LkDelStackIdleMem rm0 live0 ⋆
    (lkEnvFullMem envPtr es1 cap1 len1 tomb1 qi1 tl1 ver1 0#64 upGen1 ⋆
     (if cap1 = 0#64 then emp
      else lkEnvSlots es1 slots1 ⋆
           region (es1 + BitVec.ofNat 64 (cap1.toNat * 32))
             (allocCap (cap1.toNat * 32) - cap1.toNat * 32))) ⋆
    (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
      addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)
  have hA0 : (MultiHeapInv rt regs0 live0 ⋆ (lkRtMetaMem rt rm0 ⋆ Ptail)) m := by
    have e : ((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrsH ⋆
        LkDelStackIdleMem rm0 live0) ⋆
        (lkEnvFullMem envPtr es1 cap1 len1 tomb1 qi1 tl1 ver1 0#64 upGen1 ⋆
         (if cap1 = 0#64 then emp
          else lkEnvSlots es1 slots1 ⋆
               region (es1 + BitVec.ofNat 64 (cap1.toNat * 32))
                 (allocCap (cap1.toNat * 32) - cap1.toNat * 32))) ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) =
      (MultiHeapInv rt regs0 live0 ⋆ (lkRtMetaMem rt rm0 ⋆ Ptail)) := by dsimp only [Ptail]; ac_rfl
    exact e ▸ hmem0
  obtain ⟨mA0, hmA0, hPA0⟩ := sep_tighten_r hA0
  obtain ⟨mA1, hmA1, hPA1⟩ := sep_tighten_r (by simpa only [sep_assoc] using hm)
  obtain ⟨rfl, rfl, rfl⟩ := multiHeapInv_det_split hmA1 hmA0
  obtain ⟨mR0, hmR0, hPR0⟩ := sep_tighten_r hPA0
  have rflR : mR0 = mR := lkRtMetaMem_det_split hmR0 hPA1; subst rflR
  refine envSlotsIn_of_eq_frame hm hm' ⟨es1, cap1, len1, tomb1, ver1, upGen1, qi1, tl1, slots1,
    lkHeapObjsMem H addrsH ⋆ LkDelStackIdleMem rm0 live ⋆
    (if cap1 = 0#64 then emp
     else region (es1 + BitVec.ofNat 64 (cap1.toNat * 32))
            (allocCap (cap1.toNat * 32) - cap1.toNat * 32)) ⋆
    (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
      addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F), hsl1, ?_, hsnd1, hcmp1⟩
  dsimp only [Ptail] at hPR0
  by_cases hc : cap1 = 0#64
  · subst hc; simp only [↓reduceIte, sep_emp] at hPR0 ⊢
    have e : (lkHeapObjsMem H addrsH ⋆ LkDelStackIdleMem rm0 live ⋆
        lkEnvFullMem envPtr es1 0#64 len1 tomb1 qi1 tl1 ver1 0#64 upGen1 ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) =
      (lkEnvFullMem envPtr es1 0#64 len1 tomb1 qi1 tl1 ver1 0#64 upGen1 ⋆
        (lkHeapObjsMem H addrsH ⋆ LkDelStackIdleMem rm0 live ⋆
         (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
           addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F))) := by ac_rfl
    exact e ▸ hPR0
  · simp only [hc, ↓reduceIte] at hPR0 ⊢
    have e : (lkHeapObjsMem H addrsH ⋆ LkDelStackIdleMem rm0 live ⋆
        (lkEnvFullMem envPtr es1 cap1 len1 tomb1 qi1 tl1 ver1 0#64 upGen1 ⋆
         (lkEnvSlots es1 slots1 ⋆
          region (es1 + BitVec.ofNat 64 (cap1.toNat * 32))
            (allocCap (cap1.toNat * 32) - cap1.toNat * 32))) ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) =
      (lkEnvFullMem envPtr es1 cap1 len1 tomb1 qi1 tl1 ver1 0#64 upGen1 ⋆ lkEnvSlots es1 slots1 ⋆
        (lkHeapObjsMem H addrsH ⋆ LkDelStackIdleMem rm0 live ⋆
         region (es1 + BitVec.ofNat 64 (cap1.toNat * 32))
           (allocCap (cap1.toNat * 32) - cap1.toNat * 32) ⋆
         (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
           addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F))) := by ac_rfl
    exact e ▸ hPR0

theorem envSlotsIn_preserve_hdr {rt p : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr : BitVec 64} {ExtFrame KeepMeta : Mem 64 → Prop}
    {lkenv : LkEnv} {eqQ : Bool} {H H_ref : LkHeapMap}
    {o : LkHeapObj} {hdr' : LeanObjHdr} {m mw mR : Mem 64}
    (ho : H p = some o)
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H m)
    (hRef : EnvSlotsIn H_ref envPtr lkenv m)
    (hm : (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ Eq mR) m)
    (hmw : (LeanObjHdr.bytesRep.atPtr p hdr' ⋆ Eq mR) mw) :
    EnvSlotsIn H_ref envPtr lkenv mw := by
  rcases hEnv with ⟨_, errBuf, pad, F, es0, cap0, len0, tomb0, ver0, upGen0, qi0, tl0, slots0,
    _, hsep0, _⟩
  have h1' : (SfEnvLiveCoreAt rt H envPtr lkenv es0 cap0 len0 tomb0 ver0 upGen0 qi0 tl0 slots0 ⋆
      (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) m := by
    have e : (SfEnvLiveCoreAt rt H envPtr lkenv es0 cap0 len0 tomb0 ver0 upGen0 qi0 tl0 slots0 ⋆
        lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F) =
      (SfEnvLiveCoreAt rt H envPtr lkenv es0 cap0 len0 tomb0 ver0 upGen0 qi0 tl0 slots0 ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) := by ac_rfl
    exact e ▸ hsep0
  obtain ⟨mS, mRest, huS, hdS, hS, hRest⟩ := sep_iff.mp h1'
  rcases hS with ⟨regs0, live0, rm0, addrsH, hnd, hdom, _, _, _, _, hsl0, _, _, _, _, _, _, _, hmS⟩
  have hmem0 : ((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrsH ⋆
      LkDelStackIdleMem rm0 live0) ⋆
      (lkEnvFullMem envPtr es0 cap0 len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆
       (if cap0 = 0#64 then emp
        else lkEnvSlots es0 slots0 ⋆
             region (es0 + BitVec.ofNat 64 (cap0.toNat * 32))
               (allocCap (cap0.toNat * 32) - cap0.toNat * 32))) ⋆
      (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) m := by
    have t : (((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrsH ⋆
        LkDelStackIdleMem rm0 live0) ⋆
        (lkEnvFullMem envPtr es0 cap0 len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆
         (if cap0 = 0#64 then emp
          else lkEnvSlots es0 slots0 ⋆
               region (es0 + BitVec.ofNat 64 (cap0.toNat * 32))
                 (allocCap (cap0.toNat * 32) - cap0.toNat * 32)))) ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) m :=
      sep_iff.mpr ⟨mS, mRest, huS, hdS, hmS, hRest⟩
    have e : (((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrsH ⋆
        LkDelStackIdleMem rm0 live0) ⋆
        (lkEnvFullMem envPtr es0 cap0 len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆
         (if cap0 = 0#64 then emp
          else lkEnvSlots es0 slots0 ⋆
               region (es0 + BitVec.ofNat 64 (cap0.toNat * 32))
                 (allocCap (cap0.toNat * 32) - cap0.toNat * 32)))) ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) =
      ((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrsH ⋆
        LkDelStackIdleMem rm0 live0) ⋆
        (lkEnvFullMem envPtr es0 cap0 len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆
         (if cap0 = 0#64 then emp
          else lkEnvSlots es0 slots0 ⋆
               region (es0 + BitVec.ofNat 64 (cap0.toNat * 32))
                 (allocCap (cap0.toNat * 32) - cap0.toNat * 32))) ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) := by ac_rfl
    exact e ▸ t
  rcases hRef with ⟨es1, cap1, len1, tomb1, ver1, upGen1, qi1, tl1, slots1, R1, hsl1, hm1, hsnd1,
    hcmp1⟩
  have hDet : es1 = es0 ∧ cap1 = cap0 ∧ len1 = len0 ∧ tomb1 = tomb0 ∧ qi1 = qi0 ∧ tl1 = tl0 ∧
      ver1 = ver0 ∧ (0#64 : BitVec 64) = 0#64 ∧ upGen1 = upGen0 := by
    have h2 : ∃ F2, (lkEnvFullMem envPtr es0 cap0 len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆ F2) m := by
      sep_pick hmem0
    obtain ⟨F2, hf2⟩ := h2; exact lkEnvFullMem_det_q (by rwa [sep_assoc] at hm1) hf2
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, _, rfl⟩ := hDet
  have hSlEq : slots1 = slots0 := by
    by_cases hc : cap1 = 0#64
    · have h1 := List.eq_nil_of_length_eq_zero (by rw [hsl1, hc]; rfl)
      have h2 := List.eq_nil_of_length_eq_zero (by rw [hsl0, hc]; rfl)
      rw [h1, h2]
    · rw [ite_eq_right hc] at hm1 hmem0
      have hA : (lkEnvSlots es1 slots1 ⋆
          (lkEnvFullMem envPtr es1 cap1 len1 tomb1 qi1 tl1 ver1 0#64 upGen1 ⋆ R1)) m := by
        have e : ((lkEnvFullMem envPtr es1 cap1 len1 tomb1 qi1 tl1 ver1 0#64 upGen1 ⋆
            lkEnvSlots es1 slots1) ⋆ R1) =
          (lkEnvSlots es1 slots1 ⋆
            (lkEnvFullMem envPtr es1 cap1 len1 tomb1 qi1 tl1 ver1 0#64 upGen1 ⋆ R1)) := by ac_rfl
        exact e ▸ hm1
      have hB : ∃ F0, (lkEnvSlots es1 slots0 ⋆ F0) m := by sep_pick hmem0
      obtain ⟨F0, hf0⟩ := hB; exact lkEnvSlots_det_q (hsl1.trans hsl0.symm) hA hf0
  subst hSlEq
  have hmemP : p ∈ addrsH := (hdom p).mp ⟨o, ho⟩
  let slM : Mem 64 → Prop :=
    if cap1 = 0#64 then emp
    else lkEnvSlots es1 slots1 ⋆
         region (es1 + BitVec.ofNat 64 (cap1.toNat * 32))
           (allocCap (cap1.toNat * 32) - cap1.toNat * 32)
  let opsM : Mem 64 → Prop :=
    lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
      addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F
  let envF : Mem 64 → Prop :=
    lkEnvFullMem envPtr es1 cap1 len1 tomb1 qi1 tl1 ver1 0#64 upGen1
  let rtM : Mem 64 → Prop :=
    MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆ LkDelStackIdleMem rm0 live0
  have hSplitObj : (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆
      (o.pay.atPtr p o.cap ⋆ lkHeapObjsMem (H.erase p) (addrsH.erase p) ⋆
       rtM ⋆ (envF ⋆ slM) ⋆ opsM)) m := by
    have hObjs : (lkHeapObjsMem H addrsH ⋆ (rtM ⋆ (envF ⋆ slM) ⋆ opsM)) m := by
      have e : ((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrsH ⋆
          LkDelStackIdleMem rm0 live0) ⋆ (envF ⋆ slM) ⋆ opsM) =
        (lkHeapObjsMem H addrsH ⋆ (rtM ⋆ (envF ⋆ slM) ⋆ opsM)) := by dsimp only [rtM]; ac_rfl
      exact e ▸ hmem0
    obtain ⟨mO, mRo, huO, hdO, hO, hRo⟩ := sep_iff.mp hObjs
    have hsp := lkHeapObjsMem_split_elem ho hnd hmemP hO
    dsimp only [LkHeapObj.atPtr] at hsp
    have t : ((LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ o.pay.atPtr p o.cap ⋆
        lkHeapObjsMem (H.erase p) (addrsH.erase p)) ⋆ (rtM ⋆ (envF ⋆ slM) ⋆ opsM)) m :=
      sep_iff.mpr ⟨mO, mRo, huO, hdO, hsp, hRo⟩
    have e : ((LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ o.pay.atPtr p o.cap ⋆
        lkHeapObjsMem (H.erase p) (addrsH.erase p)) ⋆ (rtM ⋆ (envF ⋆ slM) ⋆ opsM)) =
      (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆
        (o.pay.atPtr p o.cap ⋆ lkHeapObjsMem (H.erase p) (addrsH.erase p) ⋆
         rtM ⋆ (envF ⋆ slM) ⋆ opsM)) := by ac_rfl
    exact e ▸ t
  obtain ⟨mR0, hmR0, hPR0⟩ := sep_tighten_r hSplitObj
  have rflR : mR0 = mR := sep_fixedDom_cancel (hasFixedDom_cell64 p _) (hasFixedDom_cell64 p _)
    hmR0 hm
  subst rflR
  refine envSlotsIn_of_eq_frame hm hmw ⟨es1, cap1, len1, tomb1, ver1, upGen1, qi1, tl1, slots1,
    o.pay.atPtr p o.cap ⋆ lkHeapObjsMem (H.erase p) (addrsH.erase p) ⋆ rtM ⋆
    (if cap1 = 0#64 then emp
     else region (es1 + BitVec.ofNat 64 (cap1.toNat * 32))
            (allocCap (cap1.toNat * 32) - cap1.toNat * 32)) ⋆ opsM, hsl1, ?_, hsnd1, hcmp1⟩
  by_cases hc : cap1 = 0#64
  · subst hc; dsimp only [slM] at hPR0; simp only [↓reduceIte, sep_emp] at hPR0 ⊢
    have e : (o.pay.atPtr p o.cap ⋆ lkHeapObjsMem (H.erase p) (addrsH.erase p) ⋆ rtM ⋆
        envF ⋆ opsM) =
      (envF ⋆ (o.pay.atPtr p o.cap ⋆ lkHeapObjsMem (H.erase p) (addrsH.erase p) ⋆
        rtM ⋆ opsM)) := by ac_rfl
    exact e ▸ hPR0
  · dsimp only [slM] at hPR0; simp only [hc, ↓reduceIte] at hPR0 ⊢
    have e : (o.pay.atPtr p o.cap ⋆ lkHeapObjsMem (H.erase p) (addrsH.erase p) ⋆ rtM ⋆
        (envF ⋆ (lkEnvSlots es1 slots1 ⋆
          region (es1 + BitVec.ofNat 64 (cap1.toNat * 32))
            (allocCap (cap1.toNat * 32) - cap1.toNat * 32))) ⋆ opsM) =
      (envF ⋆ lkEnvSlots es1 slots1 ⋆
        (o.pay.atPtr p o.cap ⋆ lkHeapObjsMem (H.erase p) (addrsH.erase p) ⋆ rtM ⋆
         region (es1 + BitVec.ofNat 64 (cap1.toNat * 32))
           (allocCap (cap1.toNat * 32) - cap1.toNat * 32) ⋆ opsM)) := by ac_rfl
    exact e ▸ hPR0

end

/-! ## `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 multiHeapInv_live_disjoint
#assert_std3 UnivEnvAt
#assert_std3 denEnv_to_univEnvAt_exact
#assert_std3 univEnvAt_drop_exact
#assert_std3 univEnvAt_to_sfOpsDenEnv_quotInit
#assert_std3 univEnvAt_to_liveHeapInv
#assert_std3 univEnvAt_alloc_obj
#assert_std3 univEnvAt_inc_step
#assert_std3 univEnvAt_dec_nonLastRef_step
#assert_std3 univEnvAt_same_live
#assert_std3 univEnvAt_drop_temp_step
#assert_std3 lkIncRcN_one_not_lastRef
#assert_std3 EnvSlotsIn
#assert_std3 univEnvAt_to_envSlotsIn
#assert_std3 envSlotsIn_mono
#assert_std3 envSlotsIn_of_eq_frame
#assert_std3 envSlotsIn_preserve_alloc
#assert_std3 envSlotsIn_preserve_hdr

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotBase
