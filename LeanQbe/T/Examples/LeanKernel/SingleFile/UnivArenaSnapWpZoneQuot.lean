/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpZoneQuotConj
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotMut
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpDet
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Zero-`ExtraLivePinSafe` `lean__check_eq_type` on `SfZoneEnvCore`
(`SingleFile/UnivArenaSnapWpZoneQuot`)

Architecture-free (`0` ISA imports, `<= std3`, `0` `sorry`, `0` `maxHeartbeats`, `100%`
`#assert_std3`) Round-3 closure of `sfLeanCheckEqTypeRealSpec` with **ZERO `ExtraLivePinSafe`**!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpZoneQuot

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsLeanObj2
open Core.Name Core.Level Core.Expr Core.ExprEq Core.Spec Core.ProofsTwoZone
open Core.ProofsNameLevelCtors Core.ProofsExprCtors Core.ProofsReplaceUpdaters
open Core.ProofsCoreAlgCommon Core.ProofsCoreAlgExprEq2
open Env.Decl Env.Spec Env.ProofsUpstreamBase Env.ProofsEnv Env.ProofsEnvMut
open Env.QuotProofs Env.AddDeclProofs Env.InductiveCicBridge
open Kernel Wp FullWpL1Env
open UnivHeapDen hiding LkHeapDen
open UnivAddDeclOwned UnivAddDeclIndWpBase UnivAddDeclCoreWpBase UnivAddDeclCoreWpDet
open UnivAddDeclCoreWpQuotBase UnivAddDeclCoreWpQuotWl UnivAddDeclCoreWpQuotBuild
open UnivAddDeclCoreWpQuotAst UnivAddDeclCoreWpQuotCheck UnivAddDeclCoreWpQuotMut
open UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps UnivDecodeBridgeWpDec
open UnivArenaDriverWpBase UnivArenaDriverWpExt
open UnivArenaSnapWpBase UnivArenaSnapWpZone UnivArenaSnapWpZoneOps UnivArenaSnapWpCleanCore
open UnivArenaSnapWpReconcile UnivArenaSnapWpZoneFresh UnivArenaSnapWpZoneQuotCheck
open UnivArenaSnapWpZoneQuotConj
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivArenaSnapWpZoneQuot leaked arch imports: {arch.toList}"

attribute [local irreducible] sfL1WpEnv sfQuotWpEnv sfDecRealSpec

/-! ## 3. Zero-`ExtraLivePinSafe` `sfZoneEnv_leanCheckEqType_step` -/

private theorem zq_listChainAt_det {m : Mem 64} :
    ∀ {n1 n2 : Nat} {xs : BitVec 64}, lkListChainAt n1 xs m → lkListChainAt n2 xs m → n1 = n2
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, _, h1, h2 => by dsimp only [lkListChainAt] at h1 h2; rw [h1] at h2; cases h2.1
  | _ + 1, 0, _, h1, h2 => by dsimp only [lkListChainAt] at h1 h2; rw [h2] at h1; cases h1.1
  | n1 + 1, n2 + 1, xs, h1, h2 => by
    rcases h1 with ⟨_, t1, R1, hc1, hr1⟩; rcases h2 with ⟨_, t2, R2, hc2, hr2⟩
    have ht : t1 = t2 := by
      have e1 := loadVal_cell64 hc1; have e2 := loadVal_cell64 hc2
      rw [e1] at e2; exact Option.some.inj e2
    subst ht; exact congrArg Nat.succ (zq_listChainAt_det hr1 hr2)

private theorem zq_nodup_lt_le : ∀ (N : Nat) (l : List Nat), l.Nodup → (∀ x ∈ l, x < N) →
    l.length ≤ N
  | 0, [], _, _ => Nat.zero_le _
  | 0, x :: _, _, hlt => absurd (hlt x List.mem_cons_self) (Nat.not_lt_zero _)
  | N + 1, l, hnd, hlt => by
    have hSub : (l.filter (· != N)).length ≤ N := zq_nodup_lt_le N _
      (hnd.filter _) fun x hx => by
        have ⟨hm, hne⟩ := List.mem_filter.mp hx; have := hlt x hm
        have hne' : x ≠ N := by simpa using hne
        omega
    have hEq : l.length = (l.filter (· != N)).length + (l.filter (· == N)).length := by
      clear hnd hlt hSub; induction l with
      | nil => simp
      | cons a as ih =>
        by_cases ha : a = N
        · subst ha; simp [ih]; omega
        · have hb : (a == N) = false := beq_false_of_ne ha
          have hc : (a != N) = true := bne_iff_ne.mpr ha
          simp [hb, hc, ih]; omega
    have hLe1 : (l.filter (· == N)).length ≤ 1 := by
      have hndF := hnd.filter (· == N)
      cases hf : l.filter (· == N) with
      | nil => simp
      | cons a rest =>
        cases rest with
        | nil => simp
        | cons b _ =>
          rw [hf] at hndF
          have ha : a = N := beq_iff_eq.mp (List.mem_filter.mp
            (show a ∈ l.filter (· == N) by rw [hf]; exact List.mem_cons_self)).2
          have hb : b = N := beq_iff_eq.mp (List.mem_filter.mp
            (show b ∈ l.filter (· == N) by
              rw [hf]; exact List.mem_cons_of_mem _ List.mem_cons_self)).2
          subst ha; subst hb; exact absurd List.mem_cons_self (List.nodup_cons.mp hndF).1
    omega

private theorem zq_liveLpsIn_to_chain {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    (hInv : LkLiveHeapInv rt H m) :
    ∀ {lps : List LkName} {xs : BitVec 64}, LiveLpsIn H xs lps →
      lkListChainAt lps.length xs m ∧
      ∃ ps : List (BitVec 64), ps.length = lps.length ∧
        (∀ p ∈ ps, p.toNat % 16 = 0 ∧ ∃ k ≤ lps.length, 0 < k ∧ lkListChainAt k p m) ∧
        ps.Nodup
  | [], xs, h => by
    subst h; exact ⟨by dsimp only [List.length, lkListChainAt]; decide, [], rfl,
      (fun _ hm => by cases hm), List.nodup_nil⟩
  | _ :: rest, xs, ⟨hd, tl, hc, _, hrest⟩ => by
    obtain ⟨hChRest, ps, hLen, hMem, hNd⟩ := zq_liveLpsIn_to_chain hInv hrest
    obtain ⟨_, _, ⟨o, ho, _, _, hpay⟩ | ⟨_, hp, _⟩⟩ := hc
    · have hWf := lkLiveHeapInv_wf hInv xs o ho
      obtain ⟨F, hSep⟩ := lkLiveHeapInv_obj_sep hInv ho
      dsimp only [LkHeapObj.atPtr] at hSep; rw [hpay] at hSep
      dsimp only [LkObjPayload.atPtr] at hSep
      have hArr2 : array64 (xs + 8#64) [hd, tl] =
          (cell64 (xs + 8#64) hd ⋆ cell64 (xs + 16#64) tl) := by
        simp only [array64, sep_emp]; rw [show xs + 8#64 + 8 = xs + 16#64 by bv_omega]
      rw [hArr2] at hSep
      have hCh : lkListChainAt (rest.length + 1) xs m :=
        ⟨hWf.2, tl, _, by fperm hSep, hChRest⟩
      have hNotIn : xs ∉ ps := fun hm => by
        obtain ⟨_, k, hkle, _, hChk⟩ := hMem xs hm
        have := zq_listChainAt_det hCh hChk; omega
      refine ⟨hCh, xs :: ps, by simp [hLen], fun p hp => ?_, List.nodup_cons.mpr ⟨hNotIn, hNd⟩⟩
      rcases List.mem_cons.mp hp with rfl | hps
      · refine ⟨?_, rest.length + 1, Nat.le_refl _, Nat.succ_pos _, hCh⟩
        obtain ⟨F0, hF0⟩ := hInv
        obtain ⟨_, _, _, _, ⟨_, _, _, _, _, _, hwf_, _⟩, _⟩ := sep_iff.mp hF0
        exact (hwf_ p o ho).2.2.1
      · obtain ⟨hal, k, hkle, hk0, hChk⟩ := hMem p hps
        exact ⟨hal, k, Nat.le_succ_of_le hkle, hk0, hChk⟩
    · cases hp

private theorem zq_liveLpsIn_len1 {rt xs : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    {lps : List LkName} {n : Nat}
    (hInv : LkLiveHeapInv rt H m) (hLps : LiveLpsIn H xs lps) (hCh : lkListChainAt n xs m)
    (h1 : BitVec.ofNat 64 n = 1#64) : ∃ u, lps = [u] := by
  obtain ⟨hChL, ps, hLen, hMem, hNd⟩ := zq_liveLpsIn_to_chain hInv hLps
  have hEq : n = lps.length := zq_listChainAt_det hCh hChL
  have hMapNd : (ps.map fun p => p.toNat / 16).Nodup := by
    have hInj : ∀ a ∈ ps, ∀ b ∈ ps, a.toNat / 16 = b.toNat / 16 → a = b := fun a ha b hb hdiv => by
      have ha16 := (hMem a ha).1; have hb16 := (hMem b hb).1
      exact BitVec.eq_of_toNat_eq (by omega)
    clear hEq hCh hChL hLen hLps hInv h1
    induction ps with
    | nil => exact List.nodup_nil
    | cons x xs ih =>
      have hnd' := List.nodup_cons.mp hNd
      refine List.nodup_cons.mpr ⟨fun hm => ?_,
        ih (fun p hp => hMem p (List.mem_cons_of_mem _ hp)) hnd'.2
          (fun a ha b hb => hInj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))⟩
      obtain ⟨y, hy, hye⟩ := List.mem_map.mp hm
      exact hnd'.1 (hInj y (List.mem_cons_of_mem _ hy) x List.mem_cons_self hye ▸ hy)
  have hLe := zq_nodup_lt_le (2 ^ 60) (ps.map fun p => p.toNat / 16) hMapNd fun y hy => by
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hy; have := p.isLt; omega
  rw [List.length_map, hLen] at hLe
  subst hEq
  have ht := congrArg BitVec.toNat h1
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
  cases lps with
  | nil => simp at ht
  | cons u rest =>
    cases rest with
    | nil => exact ⟨u, rfl⟩
    | cons _ _ => simp at ht

private theorem zq_liveCInfoIn_tag_eq {rt p : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    {ci : LkConstInfo} {hdr : LeanObjHdr} {R : Mem 64 → Prop}
    (hInv : LkLiveHeapInv rt H m) (hci : LiveCInfoIn H p ci)
    (hHdr : (LeanObjHdr.bytesRep.atPtr p hdr ⋆ R) m)
    (h5 : hdr.tag.setWidth 32 = 5#32) : ∃ iv, ci = .inductInfo iv := by
  have hT5 : hdr.tag.toNat = 5 := by
    have ht := congrArg BitVec.toNat h5
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := hdr.tag.isLt; omega)] at ht; exact ht
  have getT : ∀ {tag : Nat} {vp : BitVec 64},
      LkTwoZoneCtor H LkPersistMap.empty p tag [vp] [] → hdr.tag.toNat = tag := by
    intro tag vp hc
    rcases hc with ⟨_, _, ⟨o, ho, ht, _, _⟩ | ⟨_, hp, _⟩⟩
    · obtain ⟨F, hSep⟩ := lkLiveHeapInv_obj_sep hInv ho
      dsimp only [LkHeapObj.atPtr] at hSep; rw [sep_assoc] at hSep
      rw [upHdrAt_det ⟨R, hHdr⟩ ⟨_, hSep⟩]; exact ht
    · cases hp
  cases ci with
  | inductInfo iv => exact ⟨iv, rfl⟩
  | axInfo _ | defnInfo _ | thmInfo _ | opaqueInfo _ | quotInfo _ | ctorInfo _ | recInfo _ =>
    rcases hci with ⟨vp, hc, _⟩; have := getT hc; omega

private theorem zq_liveCInfoIn_extract_lps {rt p vp cv lps : BitVec 64} {H : LkHeapMap}
    {m : Mem 64} {ci : LkConstInfo} {R1 R2 R3 : Mem 64 → Prop}
    (hInv : LkLiveHeapInv rt H m) (hci : LiveCInfoIn H p ci)
    (h1 : (cell64 (p + 8#64) vp ⋆ R1) m) (h2 : (cell64 (vp + 8#64) cv ⋆ R2) m)
    (h3 : (cell64 (cv + BitVec.ofNat 64 (8 + 1 * 8)) lps ⋆ R3) m) :
    LiveLpsIn H lps ci.toConstantVal.levelParams := by
  obtain ⟨_, lp, _, hc, _, hlps, _⟩ := liveCInfoIn_extract_cval hInv hci h1 h2
  have hEq : lps = lp := liveCtor_field_det hInv hc (idx := 1) (by simp) h3
  exact hEq ▸ hlps

private theorem zq_liveCInfoIn_extract_type {rt p vp cv ty : BitVec 64} {H : LkHeapMap}
    {m : Mem 64} {ci : LkConstInfo} {R1 R2 R3 : Mem 64 → Prop}
    (hInv : LkLiveHeapInv rt H m) (hci : LiveCInfoIn H p ci)
    (h1 : (cell64 (p + 8#64) vp ⋆ R1) m) (h2 : (cell64 (vp + 8#64) cv ⋆ R2) m)
    (h3 : (cell64 (cv + BitVec.ofNat 64 (8 + 2 * 8)) ty ⋆ R3) m) :
    LiveExprIn H ty ci.toConstantVal.type := by
  obtain ⟨_, _, tp, hc, _, _, hty⟩ := liveCInfoIn_extract_cval hInv hci h1 h2
  have hEq : ty = tp := liveCtor_field_det hInv hc (idx := 2) (by simp) h3
  exact hEq ▸ hty

private theorem zq_liveInductInfo_extract_ctors {rt p vp ct : BitVec 64} {H : LkHeapMap}
    {m : Mem 64} {iv : LkInductiveVal} {R1 R2 : Mem 64 → Prop}
    (hInv : LkLiveHeapInv rt H m) (hci : LiveCInfoIn H p (.inductInfo iv))
    (h1 : (cell64 (p + BitVec.ofNat 64 (8 + 0 * 8)) vp ⋆ R1) m)
    (h2 : (cell64 (vp + BitVec.ofNat 64 (8 + 4 * 8)) ct ⋆ R2) m) :
    LiveLpsIn H ct iv.ctors := by
  rcases hci with ⟨v0, hc1, _, _, _, _, _, cp, _, hc2, _, _, _, _, hct, _⟩
  have hv : vp = v0 := liveCtor_field_det hInv hc1 (idx := 0) (by simp) h1
  subst hv
  have hctEq : ct = cp := liveCtor_field_det hInv hc2 (idx := 4) (by simp) h2
  exact hctEq ▸ hct

private theorem zq_liveExprIn_noLit {rt : BitVec 64} {H : LkHeapMap}
    {NatAt : BitVec 64 → Nat → Prop} {IntAt : BitVec 64 → Int → Prop}
    {m mR : Mem 64} {F : Mem 64 → Prop}
    (hinv : LkLiveHeapInv rt H m) (hmR : (F ⋆ Eq mR) m) :
    ∀ {e1 e2 : LkExpr} {p : BitVec 64},
      LiveExprIn H p e1 → lkExprNoLitMDataProj e1 →
      lkExprMemAt NatAt IntAt mR e2 p → lkExprNoLitMDataProj e2 := by
  have hlift : ∀ {P : Mem 64 → Prop}, (∃ R, (P ⋆ R) mR) → ∃ R', (P ⋆ R') m := by
    intro P ⟨R, hPR⟩
    obtain ⟨mF, _, hu, hd, _, rfl⟩ := sep_iff.mp hmR
    obtain ⟨mP, mR0, huP, hdP, hP, _⟩ := sep_iff.mp hPR
    have t : (Eq mF ⋆ (P ⋆ Eq mR0)) m :=
      sep_iff.mpr ⟨mF, mR, hu, hd, rfl, sep_iff.mpr ⟨mP, mR0, huP, hdP, hP, rfl⟩⟩
    exact ⟨_, by fperm t⟩
  have hTagOf1 : ∀ {e : LkExpr} {q : BitVec 64}, LiveExprIn H q e →
      ∃ hdr : LeanObjHdr, hdr.tag.toNat = (lkExprTag e).toNat ∧ UpHdrAt m q hdr := by
    intro e q he
    cases e with
    | bvar _ | sort _ =>
      rcases he with ⟨_, hc, _, _⟩
      obtain ⟨hdr, ht, _, hh, _⟩ := liveCtor_extract_hdr_objs hinv hc; exact ⟨hdr, ht, hh⟩
    | fvar _ | mvar _ | lit _ =>
      rcases he with ⟨_, hc, _⟩
      obtain ⟨hdr, ht, _, hh, _⟩ := liveCtor_extract_hdr_objs hinv hc; exact ⟨hdr, ht, hh⟩
    | const _ _ =>
      rcases he with ⟨_, _, hc, _, _, _⟩
      obtain ⟨hdr, ht, _, hh, _⟩ := liveCtor_extract_hdr_objs hinv hc; exact ⟨hdr, ht, hh⟩
    | app _ _ | mdata _ _ =>
      rcases he with ⟨_, _, hc, _, _⟩
      obtain ⟨hdr, ht, _, hh, _⟩ := liveCtor_extract_hdr_objs hinv hc; exact ⟨hdr, ht, hh⟩
    | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
      rcases he with ⟨_, _, _, hc, _, _, _⟩
      obtain ⟨hdr, ht, _, hh, _⟩ := liveCtor_extract_hdr_objs hinv hc; exact ⟨hdr, ht, hh⟩
    | letE _ _ _ _ _ =>
      rcases he with ⟨_, _, _, _, hc, _, _, _, _⟩
      obtain ⟨hdr, ht, _, hh, _⟩ := liveCtor_extract_hdr_objs hinv hc; exact ⟨hdr, ht, hh⟩
  have hTagEq : ∀ {e1 e2 : LkExpr} {q : BitVec 64},
      LiveExprIn H q e1 → lkExprMemAt NatAt IntAt mR e2 q →
      (lkExprTag e1).toNat = (lkExprTag e2).toNat := by
    intro e1 e2 q h1 h2
    obtain ⟨hdr1, ht1, hh1⟩ := hTagOf1 h1
    have hTag2 : ∃ hdr2 : LeanObjHdr, hdr2.tag.toNat = (lkExprTag e2).toNat ∧ UpHdrAt m q hdr2 := by
      cases e2 with
      | bvar _ =>
        rcases h2 with ⟨_, _, hdr, _, R, ht, _, hm2, _⟩
        obtain ⟨R', hm'⟩ := hlift ⟨_, by simpa only [sep_assoc] using hm2⟩
        exact ⟨hdr, by rw [ht]; rfl, R', hm'⟩
      | fvar _ | mvar _ | sort _ | lit _ =>
        rcases h2 with ⟨_, hdr, _, R, ht, _, hm2, _⟩
        obtain ⟨R', hm'⟩ := hlift ⟨_, by simpa only [sep_assoc] using hm2⟩
        exact ⟨hdr, by rw [ht]; rfl, R', hm'⟩
      | const _ _ | app _ _ | mdata _ _ =>
        rcases h2 with ⟨_, hdr, _, _, R, ht, _, hm2, _, _⟩
        obtain ⟨R', hm'⟩ := hlift ⟨_, by simpa only [sep_assoc] using hm2⟩
        exact ⟨hdr, by rw [ht]; rfl, R', hm'⟩
      | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
        rcases h2 with ⟨_, hdr, _, _, _, R, ht, _, hm2, _, _, _⟩
        obtain ⟨R', hm'⟩ := hlift ⟨_, by simpa only [sep_assoc] using hm2⟩
        exact ⟨hdr, by rw [ht]; rfl, R', hm'⟩
      | letE _ _ _ _ _ =>
        rcases h2 with ⟨_, hdr, _, _, _, _, R, ht, _, hm2, _, _, _, _⟩
        obtain ⟨R', hm'⟩ := hlift ⟨_, by simpa only [sep_assoc] using hm2⟩
        exact ⟨hdr, by rw [ht]; rfl, R', hm'⟩
    obtain ⟨hdr2, ht2, hh2⟩ := hTag2; rw [← ht1, upHdrAt_det hh1 hh2, ht2]
  intro e1; induction e1 with
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ =>
    intro e2 p h1 _ h2; have ht := hTagEq h1 h2
    cases e2 <;> simp [lkExprTag, lkExprNoLitMDataProj] at ht ⊢
  | lit _ | mdata _ _ | proj _ _ _ => intro _ _ _ hno _; exact False.elim hno
  | app f a ihf iha =>
    intro e2 p h1 ⟨hnf, hna⟩ h2; have ht := hTagEq h1 h2
    cases e2 with
    | app f2 a2 =>
      rcases h1 with ⟨fp1, ap1, hc1, hf1, ha1⟩
      rcases h2 with ⟨_, _, fp2, ap2, R2, _, _, hm2, hf2, ha2⟩
      obtain ⟨R2', hm2'⟩ := hlift ⟨R2, hm2⟩
      have hfp : fp1 = fp2 :=
        (liveCtor_field_det hinv hc1 (idx := 0) (by simp)
          (by fperm hm2' : (cell64 (p + 8#64) fp2 ⋆ _) m)).symm
      have hap : ap1 = ap2 :=
        (liveCtor_field_det hinv hc1 (idx := 1) (by simp)
          (by fperm hm2' : (cell64 (p + 16#64) ap2 ⋆ _) m)).symm
      subst hfp; subst hap; exact ⟨ihf hf1 hnf hf2, iha ha1 hna ha2⟩
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lam _ _ _ _ | forallE _ _ _ _
    | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ => simp [lkExprTag] at ht
  | lam _ t b _ iht ihb =>
    intro e2 p h1 ⟨hnt, hnb⟩ h2; have ht := hTagEq h1 h2
    cases e2 with
    | lam _ t2 b2 _ =>
      rcases h1 with ⟨_, tp1, bp1, hc1, _, ht1, hb1⟩
      rcases h2 with ⟨_, _, _, tp2, bp2, R2, _, _, hm2, _, ht2, hb2⟩
      obtain ⟨R2', hm2'⟩ := hlift ⟨R2, hm2⟩
      have htp : tp1 = tp2 :=
        (liveCtor_field_det hinv hc1 (idx := 1) (by simp)
          (by fperm hm2' : (cell64 (p + 16#64) tp2 ⋆ _) m)).symm
      have hbp : bp1 = bp2 :=
        (liveCtor_field_det hinv hc1 (idx := 2) (by simp)
          (by fperm hm2' : (cell64 (p + 24#64) bp2 ⋆ _) m)).symm
      subst htp; subst hbp; exact ⟨iht ht1 hnt ht2, ihb hb1 hnb hb2⟩
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | forallE _ _ _ _
    | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ => simp [lkExprTag] at ht
  | forallE _ t b _ iht ihb =>
    intro e2 p h1 ⟨hnt, hnb⟩ h2; have ht := hTagEq h1 h2
    cases e2 with
    | forallE _ t2 b2 _ =>
      rcases h1 with ⟨_, tp1, bp1, hc1, _, ht1, hb1⟩
      rcases h2 with ⟨_, _, _, tp2, bp2, R2, _, _, hm2, _, ht2, hb2⟩
      obtain ⟨R2', hm2'⟩ := hlift ⟨R2, hm2⟩
      have htp : tp1 = tp2 :=
        (liveCtor_field_det hinv hc1 (idx := 1) (by simp)
          (by fperm hm2' : (cell64 (p + 16#64) tp2 ⋆ _) m)).symm
      have hbp : bp1 = bp2 :=
        (liveCtor_field_det hinv hc1 (idx := 2) (by simp)
          (by fperm hm2' : (cell64 (p + 24#64) bp2 ⋆ _) m)).symm
      subst htp; subst hbp; exact ⟨iht ht1 hnt ht2, ihb hb1 hnb hb2⟩
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
    | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ => simp [lkExprTag] at ht
  | letE _ t v b _ iht ihv ihb =>
    intro e2 p h1 ⟨hnt, hnv, hnb⟩ h2; have ht := hTagEq h1 h2
    cases e2 with
    | letE _ t2 v2 b2 _ =>
      rcases h1 with ⟨_, tp1, vp1, bp1, hc1, _, ht1, hv1, hb1⟩
      rcases h2 with ⟨_, _, _, tp2, vp2, bp2, R2, _, _, hm2, _, ht2, hv2, hb2⟩
      obtain ⟨R2', hm2'⟩ := hlift ⟨R2, hm2⟩
      have htp : tp1 = tp2 :=
        (liveCtor_field_det hinv hc1 (idx := 1) (by simp)
          (by fperm hm2' : (cell64 (p + 16#64) tp2 ⋆ _) m)).symm
      have hvp : vp1 = vp2 :=
        (liveCtor_field_det hinv hc1 (idx := 2) (by simp)
          (by fperm hm2' : (cell64 (p + 24#64) vp2 ⋆ _) m)).symm
      have hbp : bp1 = bp2 :=
        (liveCtor_field_det hinv hc1 (idx := 3) (by simp)
          (by fperm hm2' : (cell64 (p + 32#64) bp2 ⋆ _) m)).symm
      subst htp; subst hvp; subst hbp; exact ⟨iht ht1 hnt ht2, ihv hv1 hnv hv2, ihb hb1 hnb hb2⟩
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
    | forallE _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ => simp [lkExprTag] at ht

private theorem zq_expectedEqType_noLit (u : LkName) :
    lkExprNoLitMDataProj (lkExpectedEqType u) := by
  simp [lkExpectedEqType, lkQuotRelTy, lkExprNoLitMDataProj]

private theorem zq_expectedEqReflType_noLit (u : LkName) :
    lkExprNoLitMDataProj (lkExpectedEqReflType u) := by
  simp [lkExpectedEqReflType, lkExprNoLitMDataProj]

private theorem zq_liftCtor {H0 H : LkHeapMap} {p : BitVec 64} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8} (hLe : H0 ⊆_heap H)
    (hc : LkTwoZoneCtor H0 LkPersistMap.empty p tag objs sc) :
    LkTwoZoneCtor H LkPersistMap.empty p tag objs sc := by
  rcases hc with ⟨hp0, hpns, ⟨o, ho, ht, hot, hpay⟩ | ⟨_, hp, _⟩⟩
  · obtain ⟨o', ho', hpay', ht', hot', _⟩ := hLe p o trivial ho
    exact ⟨hp0, hpns, Or.inl ⟨o', ho', ht' ▸ ht, hot' ▸ hot, hpay' ▸ hpay⟩⟩
  · cases hp

private theorem zq_liveNameIn_det {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    {p : BitVec 64} {n1 n2 : LkName} (hinv : LkLiveHeapInv rt H m)
    (h1 : LiveNameIn H p n1) (h2 : LiveNameIn H p n2) : n1 = n2 := by
  induction n1 generalizing p n2 with
  | anonymous =>
    have hp : p = 1#64 := h1; subst hp
    cases n2 with
    | anonymous => rfl
    | str _ _ => rcases h2 with ⟨_, _, ⟨_, hns, _⟩, _, _⟩; cases hns
    | num _ _ => rcases h2 with ⟨_, _, ⟨_, hns, _⟩, _, _⟩; cases hns
  | str pre1 s1 ih =>
    rcases h1 with ⟨pp1, sp1, ⟨_, _, ⟨o1, ho1, ht1, _, hp1'⟩ | ⟨_, hp, _⟩⟩, hp1, hs1⟩
    · cases n2 with
      | anonymous =>
        have hp : p = 1#64 := h2; subst hp; cases (lkLiveHeapInv_wf hinv 1#64 o1 ho1).2
      | num _ _ =>
        rcases h2 with ⟨_, _, ⟨_, _, ⟨o2, ho2, ht2, _, _⟩ | ⟨_, hp, _⟩⟩, _, _⟩
        · rw [ho1] at ho2; injection ho2 with heq; subst heq; omega
        · cases hp
      | str pre2 s2 =>
        rcases h2 with ⟨pp2, sp2, ⟨_, _, ⟨o2, ho2, _, _, hp2'⟩ | ⟨_, hp, _⟩⟩, hp2, hs2⟩
        · rw [ho1] at ho2; injection ho2 with heq; subst heq
          rw [hp1'] at hp2'; injection hp2' with hobs _
          injection hobs with epp hrest; injection hrest with esp _
          subst epp; subst esp; rw [ih hp1 hp2]
          rcases hs1 with ⟨_, _, _, ⟨os1, _, _, _, hos1, _, hps1, _⟩ | ⟨_, _, _, _, hpe, _⟩⟩
          · rcases hs2 with ⟨_, _, _, ⟨os2, _, _, _, hos2, _, hps2, _⟩ | ⟨_, _, _, _, hpe, _⟩⟩
            · rw [hos1] at hos2; injection hos2 with heq; subst heq
              rw [hps1] at hps2; injection hps2 with _ _ _ hseq
              rw [List.append_cancel_right hseq]
            · cases hpe
          · cases hpe
        · cases hp
    · cases hp
  | num pre1 k1 ih =>
    rcases h1 with ⟨pp1, kp1, ⟨_, _, ⟨o1, ho1, ht1, _, hp1'⟩ | ⟨_, hp, _⟩⟩, hp1, hk1⟩
    · cases n2 with
      | anonymous =>
        have hp : p = 1#64 := h2; subst hp; cases (lkLiveHeapInv_wf hinv 1#64 o1 ho1).2
      | str _ _ =>
        rcases h2 with ⟨_, _, ⟨_, _, ⟨o2, ho2, ht2, _, _⟩ | ⟨_, hp, _⟩⟩, _, _⟩
        · rw [ho1] at ho2; injection ho2 with heq; subst heq; omega
        · cases hp
      | num pre2 k2 =>
        rcases h2 with ⟨pp2, kp2, ⟨_, _, ⟨o2, ho2, _, _, hp2'⟩ | ⟨_, hp, _⟩⟩, hp2, hk2⟩
        · rw [ho1] at ho2; injection ho2 with heq; subst heq
          rw [hp1'] at hp2'; injection hp2' with hobs _
          injection hobs with epp hrest; injection hrest with ekp _
          subst epp; subst ekp; rw [ih hp1 hp2]
          have hUnbox : ∀ (k : Nat), k ≤ lkMaxSmallNat →
              (lkBox (BitVec.ofNat 64 k) >>> 1).toNat = k := by
            intro k hle
            have hms : lkMaxSmallNat = 0x7FFFFFFFFFFFFFFF := rfl
            have hbv : lkBox (BitVec.ofNat 64 k) >>> 1 = BitVec.ofNat 64 k := by
              apply BitVec.eq_of_getLsbD_eq; intro i hi
              dsimp only [lkBox]
              simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
              by_cases h63 : i < 63
              · have h1 : 1 + i < 64 := by omega
                simp [h1]
              · have hi63 : i = 63 := by omega
                subst hi63
                have h63f : (BitVec.ofNat 64 k).getLsbD 63 = false := by
                  simp only [BitVec.getLsbD_ofNat]
                  exact Nat.testBit_lt_two_pow (by omega)
                rw [h63f]; decide
            rw [hbv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have ek : k1 = k2 := by
            rcases hk1 with (⟨hle1, hbox1⟩ | ⟨_, e1, _, _, _, l1, _, he1, _, hpe1, _, _, _, _,
              hlv1⟩) | ⟨_, _, _, po1, hpo1, _⟩
            · rcases hk2 with (⟨hle2, hbox2⟩ | ⟨_, e2, _, _, _, _, _, he2, _⟩) | ⟨_, _, _, _, hpo2,
                _⟩
              · have he := congrArg (fun x : BitVec 64 => (x >>> 1).toNat) (hbox1.symm.trans hbox2)
                rw [hUnbox k1 hle1, hUnbox k2 hle2] at he; exact he
              · have hns := (lkLiveHeapInv_wf hinv kp1 e2 he2).2
                rw [hbox1] at hns; simp only [lkBox, isTaggedScalar, bne_eq_false_iff_eq] at hns
                have h0 := congrArg (fun x : BitVec 64 => x.getLsbD 0) hns; simp at h0
              · cases hpo2
            · rcases hk2 with (⟨_, hbox2⟩ | ⟨_, e2, _, _, _, l2, _, he2, _, hpe2, _, _, _, _,
                hlv2⟩) | ⟨_, _, _, _, hpo2, _⟩
              · have hns := (lkLiveHeapInv_wf hinv kp1 e1 he1).2
                rw [hbox2] at hns; simp only [lkBox, isTaggedScalar, bne_eq_false_iff_eq] at hns
                have h0 := congrArg (fun x : BitVec 64 => x.getLsbD 0) hns; simp at h0
              · rw [he1] at he2; injection he2 with heq; subst heq
                rw [hpe1] at hpe2; injection hpe2 with _ _ _ hle _; subst hle
                exact hlv1.symm.trans hlv2
              · cases hpo2
            · cases hpo1
          rw [ek]
        · cases hp
    · cases hp

private theorem zq_findRt_mono : SpecMono sfEnvFindRtLocalSpec :=
  fun ⟨_, _, _, _, ⟨⟩⟩ _ _ _ _ _ h hi => by
    dsimp only [sfEnvFindRtLocalSpec] at h ⊢
    exact lkSfEnvFindLocalSpec_mono _ _ _ _ _ _ h hi

private theorem zq_findRt_step {rt pool envPtr nmPtr : BitVec 64} {lkenv : LkEnv}
    {H0 H : LkHeapMap} {raw : RawMap} {es cap len tomb ver upGen : BitVec 64}
    {qi tl : BitVec 32} {slots : List LkEnvSlot} {P_rest : Mem 64 → Prop}
    {nmVal : LkName} {m : Mem 64} {Q : Post [i64]}
    (hLe0 : H0 ⊆_heap H)
    (hSnd0 : ∀ ent ∈ slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H0 ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H0 ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci)
    (hZone : (SfZoneEnvCoreAt rt H raw envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
      P_rest) m)
    (hNm : LiveNameIn H nmPtr nmVal)
    (hCall : sfEnvFindRtLocalSpec (rt, pool, envPtr, nmPtr, ()) m Q (fun _ _ _ _ => False)) :
    sfEnvFindRtLocalSpec (rt, pool, envPtr, nmPtr, ()) m
      (fun (r, ()) m' => Q (r, ()) m' ∧ m' = m ∧
        (r ≠ 0#64 → ∃ ci, LiveCInfoIn H0 r ci ∧ lkenv.find? nmVal = some ci) ∧
        (r = 0#64 → lkenv.find? nmVal = none))
      (fun _ _ _ _ => False) := by
  obtain ⟨mZ, mP, huZ, hdZ, hZ, hP⟩ := sep_iff.mp hZone
  have hInv : LkLiveHeapInv rt H m := by
    have hsep : (SfZoneCore rt H raw ⋆
        ((lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
          (if cap = 0#64 then emp
           else lkEnvSlots es slots ⋆
                region (es + BitVec.ofNat 64 (cap.toNat * 32))
                  (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆ P_rest)) m := by
      have t : ((SfZoneCore rt H raw ⋆
          lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
          (if cap = 0#64 then emp
           else lkEnvSlots es slots ⋆
                region (es + BitVec.ofNat 64 (cap.toNat * 32))
                  (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆ P_rest) m :=
        sep_iff.mpr ⟨mZ, mP, huZ, hdZ, hZ.2.2.2.2.2.2.2.2.2.2.2, hP⟩
      fperm t
    exact sfZoneCore_to_liveHeapInv hsep
  have hAt := sfZoneEnvCoreAt_to_sfEnvLiveCoreAt hZ
  rcases hAt with ⟨regs, live, rm, addrs, _, _, _, hne, _, _, hsl, hc0, hcne, _, hpwf,
    hsnd, hcmp, _, hmS⟩
  have hEnvM : (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
      (if cap = 0#64 then emp else lkEnvSlots es slots) ⋆
      ((if cap = 0#64 then emp
        else region (es + BitVec.ofNat 64 (cap.toNat * 32))
               (allocCap (cap.toNat * 32) - cap.toNat * 32)) ⋆
       MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs ⋆
       LkDelStackIdleMem rm live ⋆ P_rest)) m := by
    have t : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs ⋆
        LkDelStackIdleMem rm live ⋆
        (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
         (if cap = 0#64 then emp
          else lkEnvSlots es slots ⋆
               region (es + BitVec.ofNat 64 (cap.toNat * 32))
                 (allocCap (cap.toNat * 32) - cap.toNat * 32)))) ⋆ P_rest) m :=
      sep_iff.mpr ⟨mZ, mP, huZ, hdZ, hmS, hP⟩
    by_cases hc : cap = 0#64
    · simp only [hc, ↓reduceIte, sep_emp] at t ⊢; fperm t
    · simp only [hc, ↓reduceIte] at t ⊢; fperm t
  have hExtCall : sfRealC0AddDeclCoreExtEnvGen "lk_env_find_rt" [i64, i64, i64, i64] [i64]
      (rt, pool, envPtr, nmPtr, ()) m Q (fun _ _ _ _ => False) :=
    Or.inr ⟨by decide, Or.inr ⟨by decide, Or.inl ⟨⟨rfl, rfl, rfl⟩, hCall⟩⟩⟩
  have hPres := sfRealC0AddDeclCoreExtEnvGen_compat.find_rt_preserves hInv hNm hne hsl
    (fun h => (hc0 h).1) (fun h => ⟨(hcne h).1, (hcne h).2.1⟩) hpwf hsnd hcmp hEnvM hExtCall
  rcases hPres with ⟨hn, _⟩ | ⟨_, h2⟩
  · cases hn.1
  rcases h2 with ⟨hn, _⟩ | ⟨_, h3⟩
  · cases hn.1
  rcases h3 with ⟨_, hRes⟩ | ⟨hn, _⟩
  · dsimp only [SpecEntry.cast, SpecEntry.eff] at hRes
    dsimp only [sfEnvFindRtLocalSpec]
    refine lkSfEnvFindLocalSpec_mono _ _ _ _ _ _ hRes fun ⟨r, ⟨⟩⟩ m' ⟨hq, hm', hneR, heqR⟩ =>
      ⟨hq, hm', fun hr => ?_, heqR⟩
    obtain ⟨ent, hmem, hst, rfl, hNmEnt, _⟩ := hneR hr
    obtain ⟨nmR, ciR, hnmR, _, hciR, _, hfR⟩ := hSnd0 ent hmem hst
    have hNmEq := zq_liveNameIn_det hInv (liveNameIn_mono hLe0 hnmR) hNmEnt
    subst hNmEq; exact ⟨ciR, hciR, hfR⟩
  · exact absurd ⟨rfl, rfl, rfl⟩ hn

private theorem zq_exprEqv_fresh_step {rt pool a b : BitVec 64} {H0 H2 : LkHeapMap}
    {live0 : AllocMap} {raw : RawMap} {F : Mem 64 → Prop} {M : BitVec 64 → Prop}
    {E : BitVec 64 → BitVec 64 → Prop} {fr : Bag} {e1 e2 : LkExpr} {m : Mem 64} {Q : Post [i32]}
    (hSimp : lkExprNoLitMDataProj e1 ∨ lkExprNoLitMDataProj e2)
    (hF : SfZoneFresh rt H0 live0 raw F M E fr m)
    (hInv2 : LkLiveHeapInv rt H2 m)
    (hE1 : LiveExprIn H2 a e1) (hE2 : LiveExprIn H2 b e2)
    (hCall : lkExprEqvSpec (rt, pool, a, b, ()) m Q (fun _ _ _ _ => False)) :
    lkExprEqvSpec (rt, pool, a, b, ()) m
      (fun (res, ()) m' => Q (res, ()) m' ∧
        SfZoneFresh rt H0 live0 raw F M E fr m' ∧
        (res = 1#32 → e1.eqv e2 = true))
      (fun _ _ _ _ => False) := by
  rcases hCall with ⟨NatAt, IntAt, ea, eb, regs, live, mR, hm,
    hNatC, hIntC, hLvD, hExD, hea, heb, hk⟩
  refine ⟨NatAt, IntAt, ea, eb, regs, live, mR, hm, hNatC, hIntC, hLvD, hExD, hea, heb,
    fun res regs' m' hgeom hm' hres => ⟨hk res regs' m' hgeom hm' hres,
      sfZoneFresh_same_live hF hm hm', fun h1 => ?_⟩⟩
  have hEqvAB : ea.eqv eb = true := by
    rcases hres with hEq | h2
    · rw [h1] at hEq
      cases hab : ea.eqv eb
      · rw [hab] at hEq; simp at hEq
      · rfl
    · rw [h1] at h2; cases h2
  rcases hSimp with hS1 | hS2
  · have hNoEa := zq_liveExprIn_noLit hInv2 hm hE1 hS1 hea
    have hEq1 := liveExprIn_eq_of_lkExprMemAt_simple hInv2 hm hNatC hE1 hea hNoEa
    have hNoEb := lkExpr_eqv_noLitMDataProj hNoEa hEqvAB
    have hEq2 := liveExprIn_eq_of_lkExprMemAt_simple hInv2 hm hNatC hE2 heb hNoEb
    rw [hEq1, hEq2]; exact hEqvAB
  · have hNoEb := zq_liveExprIn_noLit hInv2 hm hE2 hS2 heb
    have hEq2 := liveExprIn_eq_of_lkExprMemAt_simple hInv2 hm hNatC hE2 heb hNoEb
    have hNoEa := lkExpr_eqv_symm_noLit hNoEb hEqvAB
    have hEq1 := liveExprIn_eq_of_lkExprMemAt_simple hInv2 hm hNatC hE1 hea hNoEa
    rw [hEq1, hEq2]; exact hEqvAB

private theorem zq_zoneEnvCoreAt_of_core_le {rt envPtr : BitVec 64} {H0 H' : LkHeapMap}
    {raw : RawMap} {lkenv : LkEnv} {es cap len tomb ver upGen : BitVec 64} {qi tl : BitVec 32}
    {slots : List LkEnvSlot} {P_rest : Mem 64 → Prop} {m0 m' : Mem 64}
    (h0 : (SfZoneEnvCoreAt rt H0 raw envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
      P_rest) m0)
    (hLe : LkHeapLeOn (fun q => ∃ o, H0 q = some o) H0 H')
    (hCore' : (SfZoneCore rt H' raw ⋆
      (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
       (if cap = 0#64 then emp
        else lkEnvSlots es slots ⋆
             region (es + BitVec.ofNat 64 (cap.toNat * 32))
               (allocCap (cap.toNat * 32) - cap.toNat * 32)) ⋆ P_rest)) m') :
    (SfZoneEnvCoreAt rt H' raw envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆ P_rest) m' := by
  obtain ⟨_, _, _, _, hZ0, _⟩ := sep_iff.mp h0
  rcases hZ0 with ⟨henvNe, hqi, htl, hsl, hc0, hcne, hcnt, hpwf, hsnd, hcmp, hunu, _⟩
  have hLeAll : H0 ⊆_heap H' := fun q o _ ho => hLe q o ⟨o, ho⟩ ho
  exact sep_mono (P := SfZoneCore rt H' raw ⋆
      lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
      (if cap = 0#64 then emp
       else lkEnvSlots es slots ⋆
            region (es + BitVec.ofNat 64 (cap.toNat * 32))
              (allocCap (cap.toNat * 32) - cap.toNat * 32)))
    (fun _ hx => ⟨henvNe, hqi, htl, hsl, hc0, hcne, hcnt, hpwf,
      fun ent hm hu => let ⟨nm, ci, hnm, hh, hci, hcn, hf⟩ := hsnd ent hm hu
        ⟨nm, ci, liveNameIn_mono hLeAll hnm, hh, liveCInfoIn_mono hLeAll hci, hcn, hf⟩,
      fun nm ci hf => let ⟨ent, hm, hu, hnm, hh, hci⟩ := hcmp nm ci hf
        ⟨ent, hm, hu, liveNameIn_mono hLeAll hnm, hh, liveCInfoIn_mono hLeAll hci⟩,
      hunu, hx⟩) (by fperm hCore')

private theorem zq_zoneEnvCoreAt_to_univ {rt envPtr opsPtr : BitVec 64} {addrs : LkTcCallbackAddrs}
    {ExtFrame : Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)} {H : LkHeapMap}
    {raw : RawMap} {lkenv : LkEnv} {es cap len tomb ver upGen : BitVec 64}
    {qi tl : BitVec 32} {slots : List LkEnvSlot} {errBuf pad : BitVec 32}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hKmF : KeepMetaOnFrame rt ExtFrame (SfScratchOwned (sfScratchOwn rt) kept))
    (hK : ∀ bp ∈ kept, raw bp.2 = some (allocCap bp.1.toNat))
    (hm : (SfZoneEnvCoreAt rt H raw envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
      lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F) m) :
    UnivEnvAt rt addrs opsPtr envPtr ExtFrame (SfScratchOwned (sfScratchOwn rt) kept)
      lkenv false H m := by
  have hOwn : SfScratchOwned (sfScratchOwn rt) kept m := fun bp hbp => by
    obtain ⟨m1, m2, hu, hd, hZ, _⟩ := sep_iff.mp (by fperm hm :
      (SfZoneEnvCoreAt rt H raw envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆ _) m)
    have hsep : (SfZoneCore rt H raw ⋆
        ((lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
          (if cap = 0#64 then emp
           else lkEnvSlots es slots ⋆
                region (es + BitVec.ofNat 64 (cap.toNat * 32))
                  (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆ Eq m2)) m := by
      have t : ((SfZoneCore rt H raw ⋆
          lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
          (if cap = 0#64 then emp
           else lkEnvSlots es slots ⋆
                region (es + BitVec.ofNat 64 (cap.toNat * 32))
                  (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆ Eq m2) m :=
        sep_iff.mpr ⟨m1, m2, hu, hd, hZ.2.2.2.2.2.2.2.2.2.2.2, rfl⟩
      fperm t
    exact sfZoneCore_scratchOwn_of_raw hsep (hK bp hbp)
  have h1 := sep_mono
    (P' := SfEnvLiveCoreAt rt H envPtr lkenv es cap len tomb ver upGen qi tl slots)
    (fun _ hx => sfZoneEnvCoreAt_to_sfEnvLiveCoreAt hx) (by fperm hm :
      (SfZoneEnvCoreAt rt H raw envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
       (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) m)
  exact ⟨hKmF, errBuf, pad, F, es, cap, len, tomb, ver, upGen, qi, tl, slots, hOwn, by fperm h1,
    fun h => Bool.noConfusion h⟩

private theorem zq_expEq_mono : SpecMono lkQuotMkExpectedEqTypeSpec :=
  fun ⟨_, _, ⟨⟩⟩ _ _ _ _ _ h hi => lkCps_mono lkIncSpec_mono h fun _ _ h1 =>
    lkCps_mono zq_levelMkParam_mono h1 fun ⟨u, ⟨⟩⟩ m2 h2 => by
      dsimp only at h2 ⊢; by_cases hu : u = 0#64
      · rw [ite_eq_left hu] at h2 ⊢; exact hi _ _ h2
      · rw [ite_eq_right hu] at h2 ⊢
        exact lkCps_mono lkExprMkSortSpec_mono_q h2 fun _ _ h3 =>
          lkCps_mono lkQuotMkRelTySpec_mono_q h3 fun _ _ h4 =>
            lkCps_mono lkQuotMkForallSpec_mono_q h4 fun r m' hr => hi r m' hr

private theorem zq_expR_mono : SpecMono lkQuotMkExpectedEqReflTypeSpec :=
  fun ⟨_, _, _, ⟨⟩⟩ _ _ _ _ _ h hi => lkCps_mono lkIncSpec_mono h fun _ _ h1 =>
    lkCps_mono zq_levelMkParam_mono h1 fun ⟨u, ⟨⟩⟩ m2 h2 => by
      dsimp only at h2 ⊢; by_cases hu : u = 0#64
      · rw [ite_eq_left hu] at h2 ⊢; exact hi _ _ h2
      · rw [ite_eq_right hu] at h2 ⊢
        exact lkCps_mono lkQuotMkConst1Spec_mono_q h2 fun _ _ h3 =>
          lkCps_mono lkExprMkBVarSpec_mono_q h3 fun _ _ h4 =>
          lkCps_mono lkExprMkBVarSpec_mono_q h4 fun _ _ h5 =>
          lkCps_mono lkExprMkBVarSpec_mono_q h5 fun _ _ h6 =>
          lkCps_mono lkQuotMkApp3Spec_mono_q h6 fun _ _ h7 =>
          lkCps_mono lkExprMkBVarSpec_mono_q h7 fun _ _ h8 =>
          lkCps_mono lkQuotMkForallSpec_mono_q h8 fun _ _ h9 =>
          lkCps_mono lkExprMkSortSpec_mono_q h9 fun _ _ h10 =>
          lkCps_mono lkQuotMkForallSpec_mono_q h10 fun r m' hr => hi r m' hr

private theorem zq_lkCps_to_spec {a b : List Ty} {S : Spec a b} {xs : Tup Val a} {m : Mem 64}
    {P : Post b} (h : lkCps S xs P m) : S xs m P (fun _ _ _ _ => False) := h

private theorem zq_spec_to_lkCps {a b : List Ty} {S : Spec a b} {xs : Tup Val a} {m : Mem 64}
    {P : Post b} (h : S xs m P (fun _ _ _ _ => False)) : lkCps S xs P m := h

private theorem zq_sfDecList_head {rt o : BitVec 64} {rest : List (BitVec 64)}
    {m : Mem 64} {Q : Post []} (h : sfDecListReal rt (o :: rest) Q m) :
    sfDecRealSpec (rt, o, ()) m (fun _ m' => sfDecListReal rt rest Q m')
      (fun _ _ _ _ => False) :=
  zq_lkCps_to_spec h

private theorem zq_sfDecList_cons_step {rt o : BitVec 64} {rest : List (BitVec 64)}
    {m : Mem 64} {Q2 : Post []} {P_mid : Post [i32]}
    (hStep : sfDecRealSpec (rt, o, ()) m P_mid (fun _ _ _ _ => False))
    (hK : ∀ r m', P_mid r m' → sfDecListReal rt rest Q2 m') :
    sfDecListReal rt (o :: rest) Q2 m :=
  zq_spec_to_lkCps (sfDecRealSpec_mono _ _ _ _ (fun _ _ _ _ => False) (fun _ _ _ _ => False)
    hStep hK)

private theorem zq_checkEqType_phase2 (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {rt pool envPtr opsPtr eqCtors nmEq strEq : BitVec 64} {addrs : LkTcCallbackAddrs}
    {ExtFrame : Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)}
    {lkenv : LkEnv} {H0 H3 : LkHeapMap} {raw : RawMap}
    {es cap len tomb ver upGen : BitVec 64} {qi tl : BitVec 32} {slots : List LkEnvSlot}
    {errBuf pad : BitVec 32} {F : Mem 64 → Prop} {iv : LkInductiveVal}
    {uEqNm reflNmVal : LkName} {onmU osU : LkHeapObj} {m8 : Mem 64} {Q Qpost : Post [.bool, i32]}
    (hKmF : KeepMetaOnFrame rt ExtFrame (SfScratchOwned (sfScratchOwn rt) kept))
    (hK : ∀ bp ∈ kept, raw bp.2 = some (allocCap bp.1.toNat))
    (hnmEq0 : nmEq ≠ 0#64) (hnmNeStr : nmEq ≠ strEq)
    (hH0nmNone : H0 nmEq = none) (hH0sNone : H0 strEq = none)
    (hH3nm : H3 nmEq = some onmU) (hH3s : H3 strEq = some osU)
    (hNmCh1 : onmU.pay.children = [1#64, strEq]) (hStrCh1 : osU.pay.children = [])
    (hNmRc1 : onmU.hdr.rc = 1#32) (hStrRc1 : osU.hdr.rc = 1#32)
    (hLe03 : H0 ⊆_heap H3)
    (hSnd0 : ∀ ent ∈ slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H0 ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H0 ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci)
    (hNmEq3 : LiveNameIn H3 nmEq (lkStrName1 "Eq"))
    (hEqCt0 : LiveLpsIn H0 eqCtors [reflNmVal])
    (hFindEq : lkenv.find? (lkStrName1 "Eq") = some (.inductInfo iv))
    (hEqLpsEq : iv.toConstantVal.levelParams = [uEqNm]) (hEqCtEq : iv.ctors = [reflNmVal])
    (hEqv1True : (lkExpectedEqType uEqNm).eqv iv.toConstantVal.type = true)
    (hCore0' : ∃ m0, (SfZoneEnvCoreAt rt H0 raw envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
      (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) m0)
    (hZone3 : (SfZoneCore rt H3 raw ⋆
      ((lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
        (if cap = 0#64 then emp
         else lkEnvSlots es slots ⋆
              region (es + BitVec.ofNat 64 (cap.toNat * 32))
                (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆
       (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
         addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F))) m8)
    (hErrP : ∀ e m', e ≠ 0#32 → Q (false, e, ()) m' → Qpost (false, e, ()) m')
    (hOkP : ∀ H' m', H0 ⊆_heap H' →
      (SfZoneEnvCoreAt rt H' raw envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
       lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
         addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F) m' →
      lkQuotCheckEqTypePure lkenv = true →
      Q (true, 0#32, ()) m' → Qpost (true, 0#32, ()) m')
    (h11 : lkCps lkListHeadSpec (eqCtors, ()) (fun (reflNm, ()) =>
      lkCps sfEnvFindRtLocalSpec (rt, pool, envPtr, reflNm, ()) (fun (rInfo, ()) m9 =>
      if rInfo = 0#64 then sfDecListReal rt [nmEq] (fun () m10 => Q (false, 1#32, ()) m10) m9
      else lkCps (lkCinfoCValFieldSpec 1) (rInfo, ()) (fun (rLps, ()) =>
      lkCps lkListLengthSpec (rLps, ()) (fun (nRL, ()) m10 =>
      if nRL ≠ 1#64 then sfDecListReal rt [nmEq] (fun () m11 => Q (false, 13#32, ()) m11) m10
      else lkCps lkListHeadSpec (rLps, ()) (fun (uRefl, ()) =>
      lkCps lkQuotMkExpectedEqReflTypeSpec (rt, nmEq, uRefl, ()) (fun (expR, ()) m11 =>
      if expR = 0#64 then sfDecListReal rt [nmEq] (fun () m12 => Q (false, 15#32, ()) m12) m11
      else lkCps (lkCinfoCValFieldSpec 2) (rInfo, ()) (fun (rTy, ()) =>
      lkCps lkExprEqvSpec (rt, pool, rTy, expR, ()) (fun (eq2, ()) m12 =>
      if eq2 = 2#32 then sfDecListReal rt [expR, nmEq] (fun () m13 => Q (false, 15#32, ()) m13) m12
      else if eq2 ≠ 1#32 then
        sfDecListReal rt [expR, nmEq] (fun () m13 => Q (false, 13#32, ()) m13) m12
      else sfDecListReal rt [expR, nmEq] (fun () m13 => Q (true, 0#32, ()) m13) m12))
        m11)) m10)) m9)) m8) :
    lkCps lkListHeadSpec (eqCtors, ()) (fun (reflNm, ()) =>
      lkCps sfEnvFindRtLocalSpec (rt, pool, envPtr, reflNm, ()) (fun (rInfo, ()) m9 =>
      if rInfo = 0#64 then sfDecListReal rt [nmEq] (fun () m10 => Qpost (false, 1#32, ()) m10) m9
      else lkCps (lkCinfoCValFieldSpec 1) (rInfo, ()) (fun (rLps, ()) =>
      lkCps lkListLengthSpec (rLps, ()) (fun (nRL, ()) m10 =>
      if nRL ≠ 1#64 then sfDecListReal rt [nmEq] (fun () m11 => Qpost (false, 13#32, ()) m11) m10
      else lkCps lkListHeadSpec (rLps, ()) (fun (uRefl, ()) =>
      lkCps lkQuotMkExpectedEqReflTypeSpec (rt, nmEq, uRefl, ()) (fun (expR, ()) m11 =>
      if expR = 0#64 then sfDecListReal rt [nmEq] (fun () m12 => Qpost (false, 15#32, ()) m12) m11
      else lkCps (lkCinfoCValFieldSpec 2) (rInfo, ()) (fun (rTy, ()) =>
      lkCps lkExprEqvSpec (rt, pool, rTy, expR, ()) (fun (eq2, ()) m12 =>
      if eq2 = 2#32 then
        sfDecListReal rt [expR, nmEq] (fun () m13 => Qpost (false, 15#32, ()) m13) m12
      else if eq2 ≠ 1#32 then
        sfDecListReal rt [expR, nmEq] (fun () m13 => Qpost (false, 13#32, ()) m13) m12
      else sfDecListReal rt [expR, nmEq] (fun () m13 => Qpost (true, 0#32, ()) m13) m12))
        m11)) m10)) m9)) m8 := by
  obtain ⟨m0, hC0⟩ := hCore0'
  let PRest := lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
    addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F
  have hFalseDec : ∀ {os : List (BitVec 64)} {e : BitVec 32} {mx : Mem 64}, e ≠ 0#32 →
      sfDecListReal rt os (fun () m' => Q (false, e, ()) m') mx →
      sfDecListReal rt os (fun () m' => Qpost (false, e, ()) m') mx := fun {os} _ _ he h =>
    sfDecListReal_mono rt os h fun m' hq => hErrP _ m' he hq
  have hCore3 : (SfZoneEnvCoreAt rt H3 raw envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
      PRest) m8 := zq_zoneEnvCoreAt_of_core_le hC0 (fun q o _ ho => hLe03 q o trivial ho) hZone3
  have hInv3 : LkLiveHeapInv rt H3 m8 := sfZoneCore_to_liveHeapInv hZone3
  rcases h11 with ⟨reflNm, Rrf, hmRefl, h12⟩
  have hReflNm3 : LiveNameIn H3 reflNm reflNmVal := by
    have hEqCt3 := liveLpsIn_mono hLe03 hEqCt0
    rcases hEqCt3 with ⟨hd0, _, hc0, hu0, _⟩
    have hEq := liveCtor_field_det hInv3 hc0 (idx := 0) (by simp) hmRefl
    exact hEq ▸ hu0
  refine ⟨reflNm, Rrf, hmRefl, ?_⟩
  refine lkCps_mono zq_findRt_mono (zq_findRt_step hLe03 hSnd0 hCore3 hReflNm3 h12) ?_
  rintro ⟨rInfo, ⟨⟩⟩ m9 ⟨h13, rfl, hRF, _⟩; dsimp only at h13 ⊢
  by_cases hr0 : rInfo = 0#64
  · rw [ite_eq_left hr0] at h13 ⊢; exact hFalseDec (by decide) h13
  rw [ite_eq_right hr0] at h13 ⊢
  obtain ⟨rci, hRCi0, hFindRefl⟩ := hRF hr0
  have hRCi3 : LiveCInfoIn H3 rInfo rci := liveCInfoIn_mono hLe03 hRCi0
  rcases h13 with ⟨vp3, cv3, rLps, R1c, R2c, R3c, hm1c, hm2c, hm3c, h14⟩
  have hRLps3 := zq_liveCInfoIn_extract_lps hInv3 hRCi3 hm1c hm2c hm3c
  refine ⟨vp3, cv3, rLps, R1c, R2c, R3c, hm1c, hm2c, hm3c, ?_⟩
  rcases h14 with ⟨nRL, hChRL, h15⟩; refine ⟨nRL, hChRL, ?_⟩
  by_cases hnrl1 : BitVec.ofNat 64 nRL ≠ 1#64
  · rw [ite_eq_left hnrl1] at h15 ⊢; exact hFalseDec (by decide) h15
  rw [ite_eq_right hnrl1] at h15 ⊢
  obtain ⟨uReflNm, hRLpsEq⟩ := zq_liveLpsIn_len1 hInv3 hRLps3 hChRL (Classical.not_not.mp hnrl1)
  rcases h15 with ⟨uRefl, RuR, hmUR, h16⟩
  have hURefl3 : LiveNameIn H3 uRefl uReflNm := by
    rw [hRLpsEq] at hRLps3
    rcases hRLps3 with ⟨hd0, _, hc0, hu0, _⟩
    have hEq := liveCtor_field_det hInv3 hc0 (idx := 0) (by simp) hmUR
    exact hEq ▸ hu0
  have hURefl0 : LiveNameIn H0 uRefl uReflNm := by
    have hCVal0 : rci.toConstantVal.Realizes H0 LkPersistMap.empty cv3 := by
      have step : ∀ {tag : Nat} {v0 : BitVec 64} {objs : List (BitVec 64)} {sc : List UInt8}
          {cv0 : BitVec 64} {cval : LkConstantVal},
          LkTwoZoneCtor H0 LkPersistMap.empty rInfo tag [v0] [] →
          LkTwoZoneCtor H0 LkPersistMap.empty v0 0 (cv0 :: objs) sc →
          cval.Realizes H0 LkPersistMap.empty cv0 → cval.Realizes H0 LkPersistMap.empty cv3 := by
        intro tag v0 objs sc cv0 cval hc1 hc2 hcv
        have hv : vp3 = v0 :=
          liveCtor_field_det hInv3 (zq_liftCtor hLe03 hc1) (idx := 0) (by simp) hm1c
        subst hv
        have hcvEq : cv3 = cv0 :=
          liveCtor_field_det hInv3 (zq_liftCtor hLe03 hc2) (idx := 0) (by simp) hm2c
        exact hcvEq ▸ hcv
      cases rci with
      | axInfo v => rcases hRCi0 with ⟨v0, hc1, cv0, hc2, hcv⟩; exact step hc1 hc2 hcv
      | defnInfo v => rcases hRCi0 with ⟨v0, hc1, cv0, _, _, _, hc2, hcv, _⟩; exact step hc1 hc2 hcv
      | thmInfo v => rcases hRCi0 with ⟨v0, hc1, cv0, _, _, hc2, hcv, _⟩; exact step hc1 hc2 hcv
      | opaqueInfo v => rcases hRCi0 with ⟨v0, hc1, cv0, _, _, hc2, hcv, _⟩; exact step hc1 hc2 hcv
      | quotInfo v => rcases hRCi0 with ⟨v0, hc1, cv0, hc2, hcv⟩; exact step hc1 hc2 hcv
      | inductInfo v =>
        rcases hRCi0 with ⟨v0, hc1, _, cv0, _, _, _, _, _, hc2, hcv, _⟩; exact step hc1 hc2 hcv
      | ctorInfo v =>
        rcases hRCi0 with ⟨v0, hc1, cv0, _, _, _, _, hc2, hcv, _⟩; exact step hc1 hc2 hcv
      | recInfo v =>
        rcases hRCi0 with ⟨v0, hc1, cv0, _, _, _, _, _, _, hc2, hcv, _⟩; exact step hc1 hc2 hcv
    obtain ⟨_, lp0, _, hc3, _, hl0, _⟩ := hCVal0
    have hlp : rLps = lp0 :=
      liveCtor_field_det hInv3 (zq_liftCtor hLe03 hc3) (idx := 1) (by simp) hm3c
    have hRLps0 : LiveLpsIn H0 rLps rci.toConstantVal.levelParams := hlp ▸ hl0
    rw [hRLpsEq] at hRLps0
    rcases hRLps0 with ⟨hd0, _, hc0, hu0, _⟩
    have hEq := liveCtor_field_det hInv3 (zq_liftCtor hLe03 hc0) (idx := 0) (by simp) hmUR
    exact hEq ▸ hu0
  refine ⟨uRefl, RuR, hmUR, ?_⟩
  have hNmNs : isTaggedScalar nmEq = false := (lkLiveHeapInv_wf hInv3 nmEq onmU hH3nm).2
  have hNmNeUR : nmEq ≠ uRefl := fun he => by
    have hns := hNmNs; rw [he] at hns
    obtain ⟨_, eo, heo⟩ := liveNameIn_heap_of_nonSc_q hURefl0 hns
    rw [← he, hH0nmNone] at heo; cases heo
  have hStrNeUR : strEq ≠ uRefl := fun he => by
    have hns : isTaggedScalar strEq = false := (lkLiveHeapInv_wf hInv3 strEq osU hH3s).2
    rw [he] at hns
    obtain ⟨_, eo, heo⟩ := liveNameIn_heap_of_nonSc_q hURefl0 hns
    rw [← he, hH0sNone] at heo; cases heo
  have hOldUR : uRefl = 0#64 ∨ isTaggedScalar uRefl = true ∨ ∃ eo, H3 uRefl = some eo := by
    by_cases hsc : isTaggedScalar uRefl = true; · exact Or.inr (Or.inl hsc)
    have hns : isTaggedScalar uRefl = false := Bool.eq_false_iff.mpr hsc
    exact Or.inr (Or.inr (liveNameIn_heap_of_nonSc_q hURefl3 hns).2)
  obtain ⟨live3, hH3Lv, _, hF3⟩ := sfZoneFresh_refl hZone3
  have hUniv3 := zq_zoneEnvCoreAt_to_univ hKmF hK (by fperm hCore3)
  have hExpRA := sfZoneFresh_quotMkExpectedEqReflType_step hnmEq0 hNmNs ⟨onmU, hH3nm⟩ hOldUR hF3 h16
  have hExpRB := univEnvAt_quotMkExpectedEqReflType_step hNmNeUR hUniv3 hNmEq3 hURefl3 h16
  refine lkCps_mono zq_expR_mono
    (zq_quotMkExpectedEqReflType_conj_nz hExpRA hExpRB) ?_
  rintro ⟨expR, ⟨⟩⟩ m11 ⟨⟨h17, hFreshR⟩, hUnivR⟩; dsimp only at h17 ⊢
  by_cases hexpr0 : expR = 0#64
  · rw [ite_eq_left hexpr0] at h17 ⊢; exact hFalseDec (by decide) h17
  rw [ite_eq_right hexpr0] at h17 ⊢
  obtain ⟨u2, eqU2, hu2Lv, heqU2Lv, hF11⟩ := hFreshR hexpr0
  obtain ⟨H4, _, _, _, _, _, hLe34, hExpR4, _, hEnv4, _⟩ := (hUnivR hexpr0).2 hexpr0
  have hInv4 := univEnvAt_to_liveHeapInv hEnv4
  rcases h17 with ⟨vp4, cv4, rTy, R1d, R2d, R3d, hm1d, hm2d, hm3d, h18⟩
  have hRCi4 : LiveCInfoIn H4 rInfo rci := liveCInfoIn_mono hLe34.1 hRCi3
  have hRTy4 := zq_liveCInfoIn_extract_type hInv4 hRCi4 hm1d hm2d hm3d
  refine ⟨vp4, cv4, rTy, R1d, R2d, R3d, hm1d, hm2d, hm3d, ?_⟩
  refine lkCps_mono lkExprEqvSpec_mono_s
    (zq_exprEqv_fresh_step (Or.inr (zq_expectedEqReflType_noLit uReflNm)) hF11 hInv4 hRTy4 hExpR4
      h18) ?_
  rintro ⟨eq2, ⟨⟩⟩ m12 ⟨h19, hF12, hEqv2⟩; dsimp only at h19 ⊢
  by_cases h2_2 : eq2 = 2#32
  · rw [ite_eq_left h2_2] at h19 ⊢; exact hFalseDec (by decide) h19
  rw [ite_eq_right h2_2] at h19 ⊢
  by_cases h2_ne1 : eq2 ≠ 1#32
  · rw [ite_eq_left h2_ne1] at h19 ⊢; exact hFalseDec (by decide) h19
  rw [ite_eq_right h2_ne1] at h19 ⊢
  have hEqv2True : rci.toConstantVal.type.eqv (lkExpectedEqReflType uReflNm) = true :=
    hEqv2 (Classical.not_not.mp h2_ne1)
  let parR : BitVec 64 → BitVec 64 := fun b => if b = nmEq then eqU2 else u2
  have hBR : ∀ b, ((b = uRefl ∧ uRefl ≠ 0#64 ∧ isTaggedScalar uRefl = false) ∨ b = nmEq) →
      live3 b ≠ none ∧ ((b = uRefl ∧ uRefl ≠ 0#64 ∧ isTaggedScalar uRefl = false) ∨ b = nmEq) ∧
      (∃ o0, H3 b = some o0) ∧ live3 (parR b) = none := by
    intro b hb
    rcases hb with ⟨hb, h0u, hnsu⟩ | hb
    · subst b
      obtain ⟨_, eo, heo⟩ := liveNameIn_heap_of_nonSc_q hURefl3 hnsu
      exact ⟨hH3Lv uRefl eo heo, Or.inl ⟨rfl, h0u, hnsu⟩, ⟨eo, heo⟩,
        by dsimp only [parR]; rw [ite_eq_right (Ne.symm hNmNeUR)]; exact hu2Lv⟩
    · subst b
      exact ⟨hH3Lv nmEq onmU hH3nm, Or.inr rfl, ⟨onmU, hH3nm⟩,
        by dsimp only [parR]; rw [ite_eq_left rfl]; exact heqU2Lv⟩
  have hER : ∀ x c,
      ((x = u2 ∧ c = uRefl ∧ uRefl ≠ 0#64 ∧ isTaggedScalar uRefl = false) ∨
       (x = eqU2 ∧ c = nmEq)) →
      ((c = uRefl ∧ uRefl ≠ 0#64 ∧ isTaggedScalar uRefl = false) ∨ c = nmEq) ∧ x = parR c := by
    rintro x c (⟨hx, hc, h0u, hnsu⟩ | ⟨hx, hc⟩)
    · subst x; subst c
      exact ⟨Or.inl ⟨rfl, h0u, hnsu⟩, by dsimp only [parR]; rw [ite_eq_right (Ne.symm hNmNeUR)]⟩
    · subst x; subst c
      exact ⟨Or.inr rfl, by dsimp only [parR]; rw [ite_eq_left rfl]⟩
  refine zq_sfDecList_cons_step (sfZoneFresh_drop_temp hnd (parent := parR) hBR hER hF12
      (zq_sfDecList_head h19))
    fun _ m12b ⟨h20, H5, hLe35, hUnm5, hB5, hZone5⟩ => ?_
  have hLe05 : LkHeapLeOn (fun q => ∃ o, H0 q = some o) H0 H5 :=
    fun q o _ ho =>
      let ⟨o3, h3, hp3, ht3, hot3, hcs3⟩ := hLe03 q o trivial ho
      let ⟨o5, h5, hp5, ht5, hot5, hcs5⟩ := hLe35 q o3 ⟨o3, h3⟩ h3
      ⟨o5, h5, hp5.trans hp3, ht5.trans ht3, hot5.trans hot3, hcs5.trans hcs3⟩
  have hH5s : H5 strEq = some osU := by
    have hnotM : ¬ ((strEq = uRefl ∧ uRefl ≠ 0#64 ∧ isTaggedScalar uRefl = false) ∨ strEq = nmEq) :=
      fun h => h.elim (fun h1 => hStrNeUR h1.1) (fun h2 => hnmNeStr h2.symm)
    rw [hUnm5 strEq (hH3Lv strEq osU hH3s) hnotM hnotM, hH3s]
  obtain ⟨oNm5, hH5nm, _, hPayNm5, _, _, _, hRc5⟩ := hB5 nmEq onmU (Or.inr rfl) hH3nm
  refine zq_sfDecList_cons_step
    (sfZoneCore_drop_nmEq_step hnd hnmNeStr hH0nmNone hH0sNone hLe05 hH5nm hH5s
      (by rw [hPayNm5, hNmCh1]) hStrCh1 hStrRc1 (hRc5 hNmRc1) hZone5 (zq_sfDecList_head h20))
    fun _ m13 ⟨hQ13, H6, hLe06, hZone6⟩ => ?_
  refine hOkP H6 m13 (fun q o _ ho => hLe06 q o ⟨o, ho⟩ ho)
    (by fperm (zq_zoneEnvCoreAt_of_core_le hC0 hLe06 hZone6)) ?_ hQ13
  unfold lkQuotCheckEqTypePure
  rw [hFindEq]; dsimp only
  rw [hEqLpsEq, hEqCtEq]; dsimp only
  simp only [hEqv1True, ↓reduceIte]
  rw [hFindRefl]; dsimp only
  have hRLpsCi : rci.levelParams = [uReflNm] := hRLpsEq
  rw [hRLpsCi]; dsimp only
  exact hEqv2True

private theorem zq_checkEqType_phase1b (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {rt pool envPtr opsPtr eqInfo eqCtors uEq nmEq strEq : BitVec 64} {addrs : LkTcCallbackAddrs}
    {ExtFrame : Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)}
    {lkenv : LkEnv} {H0 H1 : LkHeapMap} {raw : RawMap}
    {es cap len tomb ver upGen : BitVec 64} {qi tl : BitVec 32} {slots : List LkEnvSlot}
    {errBuf pad : BitVec 32} {F : Mem 64 → Prop} {iv : LkInductiveVal}
    {uEqNm reflNmVal : LkName} {onmU osU : LkHeapObj} {m1 : Mem 64} {Q Qpost : Post [.bool, i32]}
    (hKmF : KeepMetaOnFrame rt ExtFrame (SfScratchOwned (sfScratchOwn rt) kept))
    (hK : ∀ bp ∈ kept, raw bp.2 = some (allocCap bp.1.toNat))
    (hnmEq0 : nmEq ≠ 0#64) (hnmNeStr : nmEq ≠ strEq)
    (hH0nmNone : H0 nmEq = none) (hH0sNone : H0 strEq = none)
    (hH1nm : H1 nmEq = some onmU) (hH1s : H1 strEq = some osU)
    (hNmCh1 : onmU.pay.children = [1#64, strEq]) (hStrCh1 : osU.pay.children = [])
    (hNmRc1 : onmU.hdr.rc = 1#32) (hStrRc1 : osU.hdr.rc = 1#32)
    (hLe01 : H0 ⊆_heap H1)
    (hSnd0 : ∀ ent ∈ slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H0 ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H0 ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci)
    (hNmEq1 : LiveNameIn H1 nmEq (lkStrName1 "Eq"))
    (hCiEq0 : LiveCInfoIn H0 eqInfo (.inductInfo iv))
    (hUEq0 : LiveNameIn H0 uEq uEqNm) (hEqCt0 : LiveLpsIn H0 eqCtors [reflNmVal])
    (hFindEq : lkenv.find? (lkStrName1 "Eq") = some (.inductInfo iv))
    (hEqLpsEq : iv.toConstantVal.levelParams = [uEqNm]) (hEqCtEq : iv.ctors = [reflNmVal])
    (hCore0' : ∃ m0, (SfZoneEnvCoreAt rt H0 raw envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
      (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) m0)
    (hZone1r : (SfZoneCore rt H1 raw ⋆
      ((lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
        (if cap = 0#64 then emp
         else lkEnvSlots es slots ⋆
              region (es + BitVec.ofNat 64 (cap.toNat * 32))
                (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆
       (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
         addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F))) m1)
    (hErrP : ∀ e m', e ≠ 0#32 → Q (false, e, ()) m' → Qpost (false, e, ()) m')
    (hOkP : ∀ H' m', H0 ⊆_heap H' →
      (SfZoneEnvCoreAt rt H' raw envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
       lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
         addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F) m' →
      lkQuotCheckEqTypePure lkenv = true →
      Q (true, 0#32, ()) m' → Qpost (true, 0#32, ()) m')
    (h7 : lkCps lkQuotMkExpectedEqTypeSpec (rt, uEq, ()) (fun (expEq, ()) m6 =>
      if expEq = 0#64 then sfDecListReal rt [nmEq] (fun () m7 => Q (false, 15#32, ()) m7) m6
      else lkCps (lkCinfoCValFieldSpec 2) (eqInfo, ()) (fun (eqTy, ()) =>
      lkCps lkExprEqvSpec (rt, pool, expEq, eqTy, ()) (fun (eq1, ()) m7 =>
      if eq1 = 2#32 then sfDecListReal rt [expEq, nmEq] (fun () m8 => Q (false, 15#32, ()) m8) m7
      else if eq1 ≠ 1#32 then
        sfDecListReal rt [expEq, nmEq] (fun () m8 => Q (false, 13#32, ()) m8) m7
      else sfDecListReal rt [expEq] (fun () m8 =>
      lkCps lkListHeadSpec (eqCtors, ()) (fun (reflNm, ()) =>
      lkCps sfEnvFindRtLocalSpec (rt, pool, envPtr, reflNm, ()) (fun (rInfo, ()) m9 =>
      if rInfo = 0#64 then sfDecListReal rt [nmEq] (fun () m10 => Q (false, 1#32, ()) m10) m9
      else lkCps (lkCinfoCValFieldSpec 1) (rInfo, ()) (fun (rLps, ()) =>
      lkCps lkListLengthSpec (rLps, ()) (fun (nRL, ()) m10 =>
      if nRL ≠ 1#64 then sfDecListReal rt [nmEq] (fun () m11 => Q (false, 13#32, ()) m11) m10
      else lkCps lkListHeadSpec (rLps, ()) (fun (uRefl, ()) =>
      lkCps lkQuotMkExpectedEqReflTypeSpec (rt, nmEq, uRefl, ()) (fun (expR, ()) m11 =>
      if expR = 0#64 then sfDecListReal rt [nmEq] (fun () m12 => Q (false, 15#32, ()) m12) m11
      else lkCps (lkCinfoCValFieldSpec 2) (rInfo, ()) (fun (rTy, ()) =>
      lkCps lkExprEqvSpec (rt, pool, rTy, expR, ()) (fun (eq2, ()) m12 =>
      if eq2 = 2#32 then sfDecListReal rt [expR, nmEq] (fun () m13 => Q (false, 15#32, ()) m13) m12
      else if eq2 ≠ 1#32 then
        sfDecListReal rt [expR, nmEq] (fun () m13 => Q (false, 13#32, ()) m13) m12
      else sfDecListReal rt [expR, nmEq] (fun () m13 => Q (true, 0#32, ()) m13) m12))
        m11)) m10)) m9)) m8) m7)) m6) m1) :
    lkCps lkQuotMkExpectedEqTypeSpec (rt, uEq, ()) (fun (expEq, ()) m6 =>
      if expEq = 0#64 then sfDecListReal rt [nmEq] (fun () m7 => Qpost (false, 15#32, ()) m7) m6
      else lkCps (lkCinfoCValFieldSpec 2) (eqInfo, ()) (fun (eqTy, ()) =>
      lkCps lkExprEqvSpec (rt, pool, expEq, eqTy, ()) (fun (eq1, ()) m7 =>
      if eq1 = 2#32 then
        sfDecListReal rt [expEq, nmEq] (fun () m8 => Qpost (false, 15#32, ()) m8) m7
      else if eq1 ≠ 1#32 then
        sfDecListReal rt [expEq, nmEq] (fun () m8 => Qpost (false, 13#32, ()) m8) m7
      else sfDecListReal rt [expEq] (fun () m8 =>
      lkCps lkListHeadSpec (eqCtors, ()) (fun (reflNm, ()) =>
      lkCps sfEnvFindRtLocalSpec (rt, pool, envPtr, reflNm, ()) (fun (rInfo, ()) m9 =>
      if rInfo = 0#64 then sfDecListReal rt [nmEq] (fun () m10 => Qpost (false, 1#32, ()) m10) m9
      else lkCps (lkCinfoCValFieldSpec 1) (rInfo, ()) (fun (rLps, ()) =>
      lkCps lkListLengthSpec (rLps, ()) (fun (nRL, ()) m10 =>
      if nRL ≠ 1#64 then sfDecListReal rt [nmEq] (fun () m11 => Qpost (false, 13#32, ()) m11) m10
      else lkCps lkListHeadSpec (rLps, ()) (fun (uRefl, ()) =>
      lkCps lkQuotMkExpectedEqReflTypeSpec (rt, nmEq, uRefl, ()) (fun (expR, ()) m11 =>
      if expR = 0#64 then sfDecListReal rt [nmEq] (fun () m12 => Qpost (false, 15#32, ()) m12) m11
      else lkCps (lkCinfoCValFieldSpec 2) (rInfo, ()) (fun (rTy, ()) =>
      lkCps lkExprEqvSpec (rt, pool, rTy, expR, ()) (fun (eq2, ()) m12 =>
      if eq2 = 2#32 then
        sfDecListReal rt [expR, nmEq] (fun () m13 => Qpost (false, 15#32, ()) m13) m12
      else if eq2 ≠ 1#32 then
        sfDecListReal rt [expR, nmEq] (fun () m13 => Qpost (false, 13#32, ()) m13) m12
      else sfDecListReal rt [expR, nmEq] (fun () m13 => Qpost (true, 0#32, ()) m13) m12))
        m11)) m10)) m9)) m8) m7)) m6) m1 := by
  obtain ⟨m0, hC0⟩ := hCore0'
  let PRest := lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
    addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F
  have hFalseDec : ∀ {os : List (BitVec 64)} {e : BitVec 32} {mx : Mem 64}, e ≠ 0#32 →
      sfDecListReal rt os (fun () m' => Q (false, e, ()) m') mx →
      sfDecListReal rt os (fun () m' => Qpost (false, e, ()) m') mx := fun {os} _ _ he h =>
    sfDecListReal_mono rt os h fun m' hq => hErrP _ m' he hq
  have hCore1 : (SfZoneEnvCoreAt rt H1 raw envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
      PRest) m1 := zq_zoneEnvCoreAt_of_core_le hC0 (fun q o _ ho => hLe01 q o trivial ho) hZone1r
  have hInv1 : LkLiveHeapInv rt H1 m1 := sfZoneCore_to_liveHeapInv hZone1r
  have hUEq1 : LiveNameIn H1 uEq uEqNm := liveNameIn_mono hLe01 hUEq0
  have hOldUEq : uEq = 0#64 ∨ isTaggedScalar uEq = true ∨ ∃ eo, H1 uEq = some eo := by
    by_cases hsc : isTaggedScalar uEq = true; · exact Or.inr (Or.inl hsc)
    have hns : isTaggedScalar uEq = false := Bool.eq_false_iff.mpr hsc
    exact Or.inr (Or.inr (liveNameIn_heap_of_nonSc_q hUEq1 hns).2)
  obtain ⟨live1, hH1Lv, _, hF1⟩ := sfZoneFresh_refl hZone1r
  have hUniv1 := zq_zoneEnvCoreAt_to_univ hKmF hK (by fperm hCore1)
  have hExpA := sfZoneFresh_quotMkExpectedEqType_step hOldUEq hF1 h7
  have hExpB := univEnvAt_quotMkExpectedEqType_step hUniv1 hUEq1 h7
  refine lkCps_mono zq_expEq_mono (zq_quotMkExpectedEqType_conj_nz hExpA hExpB) ?_
  rintro ⟨expEq, ⟨⟩⟩ m6 ⟨⟨h8, hFreshEq⟩, hUnivEq⟩; dsimp only at h8 ⊢
  by_cases hexp0 : expEq = 0#64
  · rw [ite_eq_left hexp0] at h8 ⊢; exact hFalseDec (by decide) h8
  rw [ite_eq_right hexp0] at h8 ⊢
  obtain ⟨u1, hu1Lv, hF6⟩ := hFreshEq hexp0
  obtain ⟨H2, _, _, _, _, hLe12, hExpEq2, _, hEnv2, _⟩ := (hUnivEq hexp0).2 hexp0
  have hInv2 := univEnvAt_to_liveHeapInv hEnv2
  rcases h8 with ⟨vp2, cv2, eqTy, R1b, R2b, R3b, hm1b, hm2b, hm3b, h9⟩
  have hCiEq2 : LiveCInfoIn H2 eqInfo (.inductInfo iv) :=
    liveCInfoIn_mono (hLe01.trans hLe12.1) hCiEq0
  have hEqTy2 := zq_liveCInfoIn_extract_type hInv2 hCiEq2 hm1b hm2b hm3b
  refine ⟨vp2, cv2, eqTy, R1b, R2b, R3b, hm1b, hm2b, hm3b, ?_⟩
  refine lkCps_mono lkExprEqvSpec_mono_s
    (zq_exprEqv_fresh_step (Or.inl (zq_expectedEqType_noLit uEqNm)) hF6 hInv2 hExpEq2 hEqTy2 h9) ?_
  rintro ⟨eq1, ⟨⟩⟩ m7 ⟨h10, hF7, hEqv1⟩; dsimp only at h10 ⊢
  by_cases h1_2 : eq1 = 2#32
  · rw [ite_eq_left h1_2] at h10 ⊢; exact hFalseDec (by decide) h10
  rw [ite_eq_right h1_2] at h10 ⊢
  by_cases h1_ne1 : eq1 ≠ 1#32
  · rw [ite_eq_left h1_ne1] at h10 ⊢; exact hFalseDec (by decide) h10
  rw [ite_eq_right h1_ne1] at h10 ⊢
  have hEqv1True : (lkExpectedEqType uEqNm).eqv iv.toConstantVal.type = true :=
    hEqv1 (Classical.not_not.mp h1_ne1)
  have hB1 : ∀ b, (b = uEq ∧ uEq ≠ 0#64 ∧ isTaggedScalar uEq = false) →
      live1 b ≠ none ∧ (b = uEq ∧ uEq ≠ 0#64 ∧ isTaggedScalar uEq = false) ∧
      (∃ o0, H1 b = some o0) ∧ live1 u1 = none := by
    rintro b ⟨hb, h0u, hnsu⟩; subst b
    obtain ⟨_, eo, heo⟩ := liveNameIn_heap_of_nonSc_q hUEq1 hnsu
    exact ⟨hH1Lv uEq eo heo, ⟨rfl, h0u, hnsu⟩, ⟨eo, heo⟩, hu1Lv⟩
  refine zq_sfDecList_cons_step
    (sfZoneFresh_drop_temp hnd (parent := fun _ => u1) hB1
      (fun _ _ ⟨hx, hcu, h0u, hnsu⟩ => ⟨⟨hcu, h0u, hnsu⟩, hx⟩) hF7 (zq_sfDecList_head h10))
    fun _ m8 ⟨h11, H3, hLe13, hUnm3, _, hZone3⟩ => ?_
  have hLe03 : H0 ⊆_heap H3 := hLe01.trans (fun q o _ ho => hLe13 q o ⟨o, ho⟩ ho)
  have hNmNeUEq : nmEq ≠ uEq := fun he => by
    have hns : isTaggedScalar nmEq = false := (lkLiveHeapInv_wf hInv1 nmEq onmU hH1nm).2
    rw [he] at hns
    obtain ⟨_, eo, heo⟩ := liveNameIn_heap_of_nonSc_q hUEq0 hns
    rw [← he, hH0nmNone] at heo; cases heo
  have hStrNeUEq : strEq ≠ uEq := fun he => by
    have hns : isTaggedScalar strEq = false := (lkLiveHeapInv_wf hInv1 strEq osU hH1s).2
    rw [he] at hns
    obtain ⟨_, eo, heo⟩ := liveNameIn_heap_of_nonSc_q hUEq0 hns
    rw [← he, hH0sNone] at heo; cases heo
  have hH3nm : H3 nmEq = some onmU := by
    rw [hUnm3 nmEq (hH1Lv nmEq onmU hH1nm) (fun h => hNmNeUEq h.1) (fun h => hNmNeUEq h.1), hH1nm]
  have hH3s : H3 strEq = some osU := by
    rw [hUnm3 strEq (hH1Lv strEq osU hH1s) (fun h => hStrNeUEq h.1) (fun h => hStrNeUEq h.1), hH1s]
  have hNmEq3 : LiveNameIn H3 nmEq (lkStrName1 "Eq") :=
    liveNameIn_mono (fun q o _ ho => hLe13 q o ⟨o, ho⟩ ho) hNmEq1
  exact zq_checkEqType_phase2 hnd hKmF hK hnmEq0 hnmNeStr hH0nmNone hH0sNone hH3nm hH3s
    hNmCh1 hStrCh1 hNmRc1 hStrRc1 hLe03 hSnd0 hNmEq3 hEqCt0 hFindEq hEqLpsEq hEqCtEq hEqv1True
    ⟨m0, hC0⟩ hZone3 hErrP hOkP h11

private theorem zq_checkEqType_gen (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {rt pool envPtr opsPtr : BitVec 64} {addrs : LkTcCallbackAddrs}
    {ExtFrame : Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)}
    {lkenv : LkEnv} {H0 : LkHeapMap} {raw : RawMap}
    {es cap len tomb ver upGen : BitVec 64} {qi tl : BitVec 32} {slots : List LkEnvSlot}
    {errBuf pad : BitVec 32} {F : Mem 64 → Prop} {m : Mem 64} {Q Qpost : Post [.bool, i32]}
    (hKmF : KeepMetaOnFrame rt ExtFrame (SfScratchOwned (sfScratchOwn rt) kept))
    (hK : ∀ bp ∈ kept, raw bp.2 = some (allocCap bp.1.toNat))
    (hCore0 : (SfZoneEnvCoreAt rt H0 raw envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
      lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F) m)
    (hErrP : ∀ e m', e ≠ 0#32 → Q (false, e, ()) m' → Qpost (false, e, ()) m')
    (hOkP : ∀ H' m', H0 ⊆_heap H' →
      (SfZoneEnvCoreAt rt H' raw envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
       lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
         addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F) m' →
      lkQuotCheckEqTypePure lkenv = true →
      Q (true, 0#32, ()) m' → Qpost (true, 0#32, ()) m')
    (hSpec : sfLeanCheckEqTypeRealSpec lkExprEqvSpec sfEnvFindRtLocalSpec
      (rt, pool, envPtr, ()) m Q (fun _ _ _ _ => False)) :
    sfLeanCheckEqTypeRealSpec lkExprEqvSpec sfEnvFindRtLocalSpec
      (rt, pool, envPtr, ()) m Qpost (fun _ _ _ _ => False) := by
  let PEnv := lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
    (if cap = 0#64 then emp
     else lkEnvSlots es slots ⋆
          region (es + BitVec.ofNat 64 (cap.toNat * 32))
            (allocCap (cap.toNat * 32) - cap.toNat * 32))
  let PRest := lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
    addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F
  let PFoot := PEnv ⋆ PRest
  have hFalseDec : ∀ {os : List (BitVec 64)} {e : BitVec 32} {mx : Mem 64}, e ≠ 0#32 →
      sfDecListReal rt os (fun () m' => Q (false, e, ()) m') mx →
      sfDecListReal rt os (fun () m' => Qpost (false, e, ()) m') mx := fun {os} _ _ he h =>
    sfDecListReal_mono rt os h fun m' hq => hErrP _ m' he hq
  have hSnd0 : ∀ ent ∈ slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H0 ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H0 ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci := by
    obtain ⟨_, _, _, _, hZ0, _⟩ := sep_iff.mp (by fperm hCore0 :
      (SfZoneEnvCoreAt rt H0 raw envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆ PRest) m)
    exact hZ0.2.2.2.2.2.2.2.2.1
  have hZone0 : (SfZoneCore rt H0 raw ⋆ PFoot) m := by
    obtain ⟨mZ, mP, huZ, hdZ, hZ, hP⟩ := sep_iff.mp (by fperm hCore0 :
      (SfZoneEnvCoreAt rt H0 raw envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆ PRest) m)
    have t : ((SfZoneCore rt H0 raw ⋆ PEnv) ⋆ PRest) m :=
      sep_iff.mpr ⟨mZ, mP, huZ, hdZ, by fperm hZ.2.2.2.2.2.2.2.2.2.2.2, hP⟩
    fperm t
  have hUniv0 := zq_zoneEnvCoreAt_to_univ hKmF hK hCore0
  unfold sfLeanCheckEqTypeRealSpec at hSpec ⊢; dsimp only at hSpec ⊢
  by_cases hbad : rt = 0#64 ∨ envPtr = 0#64
  · rw [ite_eq_left hbad] at hSpec ⊢; exact hErrP _ _ (by decide) hSpec
  rw [ite_eq_right hbad] at hSpec ⊢
  have hNmA := sfZoneCore_quotMkNameExp_sc_step hZone0 hSpec
  have hNmB := univEnvAt_quotMkNameExp_real_step (by decide) hUniv0 (preNm := .anonymous) rfl hSpec
  refine lkCps_mono sfQuotMkNameExpRealSpec_mono (zq_sfQuotMkNameExpReal_conj_ok hNmB hNmA) ?_
  rintro ⟨ok, nmEq, err, ⟨⟩⟩ m1 ⟨⟨h1, hErr1, hResB⟩, hResA⟩; dsimp only at h1 ⊢
  cases ok
  · rw [ite_eq_left (by decide : (!false) = true)] at h1 ⊢; exact hErrP _ _ (hErr1 rfl) h1
  rw [ite_eq_right (by decide : ¬ (!true) = true)] at h1 ⊢
  obtain ⟨hnmEq0, H1u, strU, osU, onmU, _, _, _, hH1us, _, hH1unm, hOnmUCh, hLog01, _, hNmEqU,
    hEnv1u⟩ := hResB rfl
  obtain ⟨_, hResA1⟩ := hResA rfl
  obtain ⟨H1z, strEq, oNmZ, oStrZ, _, hnmNeStr, hH0nmNone, hH0sNone, hH1znm, hH1zs,
    hNmZCh, hNmZRc, hStrZCh, hStrZRc, hH1zEq, hZone1⟩ := hResA1 rfl
  have hInv1u := univEnvAt_to_liveHeapInv hEnv1u
  obtain ⟨RF1, hInv1uM⟩ := hInv1u
  obtain ⟨hZone1r, hAgree1, hChEq1⟩ := sfZoneCore_reconcile_core hZone1 hInv1uM
  let H1 := sfReconcileHeap H1z H1u
  have hLe01 : H0 ⊆_heap H1 := fun q o _ ho => by
    have hqNm : q ≠ nmEq := fun h => by rw [h, hH0nmNone] at ho; cases ho
    have hqS : q ≠ strEq := fun h => by rw [h, hH0sNone] at ho; cases ho
    have hz : H1z q = some o := by rw [hH1zEq q hqNm hqS, ho]
    obtain ⟨ou, hou, hpay, ht, hot, hcs⟩ := hLog01.1.1 q o trivial ho
    exact ⟨ou, hAgree1 q ou hou ⟨o, hz⟩, hpay, ht, hot, hcs⟩
  have hH1nm : H1 nmEq = some onmU := hAgree1 nmEq onmU hH1unm ⟨oNmZ, hH1znm⟩
  have hNmCh1 : onmU.pay.children = [1#64, strEq] :=
    (hChEq1 nmEq oNmZ onmU hH1znm hH1unm).symm.trans hNmZCh
  have hStrEqU : strU = strEq := by
    have hch := hOnmUCh.symm.trans hNmCh1
    injection hch with _ ht; injection ht
  subst strU
  have hH1s : H1 strEq = some osU := hAgree1 strEq osU hH1us ⟨oStrZ, hH1zs⟩
  have hStrCh1 : osU.pay.children = [] :=
    (hChEq1 strEq oStrZ osU hH1zs hH1us).symm.trans hStrZCh
  have hRcDet : ∀ {q : BitVec 64} {oz ou : LkHeapObj}, H1z q = some oz → H1u q = some ou →
      oz.hdr = ou.hdr := fun {q oz ou} hoz hou => by
    have hInvZ := sfZoneCore_to_liveHeapInv hZone1
    obtain ⟨Fz, hSz⟩ := lkLiveHeapInv_obj_sep hInvZ hoz
    obtain ⟨Fu, hSu⟩ := lkLiveHeapInv_obj_sep ⟨RF1, hInv1uM⟩ hou
    dsimp only [LkHeapObj.atPtr] at hSz hSu
    exact upHdrAt_det ⟨_, by fperm hSz⟩ ⟨_, by fperm hSu⟩
  have hNmRc1 : onmU.hdr.rc = 1#32 := by rw [← hRcDet hH1znm hH1unm]; exact hNmZRc
  have hStrRc1 : osU.hdr.rc = 1#32 := by rw [← hRcDet hH1zs hH1us]; exact hStrZRc
  have hEqNmEq : LkName.str .anonymous (lkQuotPackedBytes (0x0002000200007145#64 >>> 48).toNat
      (0x0002000200007145#64 &&& 0xFFFFFFFF#64)) = lkStrName1 "Eq" :=
    congrArg _ (packed_bytes_toUTF8 _ _ rfl)
  rw [hEqNmEq] at hNmEqU
  have hNmEq1 : LiveNameIn H1 nmEq (lkStrName1 "Eq") := by
    rcases hNmEqU with ⟨pp, sp, ⟨hp0, hpns, ⟨on2, hon2, htn2, hoth2, hpn2⟩ | ⟨_, hp, _⟩⟩, hpp, hsp⟩
    · rw [hH1unm] at hon2; injection hon2 with he; subst he
      have hch : [pp, sp] = [1#64, strEq] := by
        have : onmU.pay.children = [pp, sp] := by rw [hpn2]; rfl
        exact this.symm.trans hNmCh1
      injection hch with h1p ht; subst pp; injection ht with h2p _; subst sp
      refine ⟨1#64, strEq, ⟨hp0, hpns, Or.inl ⟨onmU, hH1nm, htn2, hoth2, hpn2⟩⟩, rfl, ?_⟩
      rcases hsp with ⟨s0, sns, slt, ⟨os2, sz, ac, ul, hos2, hts, hps, hsz⟩ | ⟨_, _, _, _, hp, _⟩⟩
      · rw [hH1us] at hos2; injection hos2 with he; subst he
        exact ⟨s0, sns, slt, Or.inl ⟨osU, sz, ac, ul, hH1s, hts, hps, hsz⟩⟩
      · cases hp
    · cases hp
  have hCore0' : (SfZoneEnvCoreAt rt H0 raw envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
      PRest) m := by fperm hCore0
  have hCore1 : (SfZoneEnvCoreAt rt H1 raw envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
      PRest) m1 :=
    zq_zoneEnvCoreAt_of_core_le hCore0' (fun q o _ ho => hLe01 q o trivial ho) hZone1r
  have hInv1 : LkLiveHeapInv rt H1 m1 := sfZoneCore_to_liveHeapInv hZone1r
  refine lkCps_mono zq_findRt_mono (zq_findRt_step hLe01 hSnd0 hCore1 hNmEq1 h1) ?_
  rintro ⟨eqInfo, ⟨⟩⟩ m2 ⟨h2, rfl, hEqF, _⟩; dsimp only at h2 ⊢
  by_cases heq0 : eqInfo = 0#64
  · rw [ite_eq_left heq0] at h2 ⊢; exact hFalseDec (by decide) h2
  rw [ite_eq_right heq0] at h2 ⊢
  obtain ⟨ciEq, hCiEq0, hFindEq⟩ := hEqF heq0
  have hCiEq1 : LiveCInfoIn H1 eqInfo ciEq := liveCInfoIn_mono hLe01 hCiEq0
  have hEqNs : isTaggedScalar eqInfo = false := by cases ciEq <;> exact hCiEq1.choose_spec.1.2.1
  dsimp only [lkCps, lkCinfoIsKindSpec, lkRhIsTagSpec, lkObjTagSpec] at h2 ⊢
  rw [ite_eq_right (by rw [hEqNs]; decide)] at h2 ⊢
  rcases h2 with ⟨hdrEq, RhEq, hmHdrEq, h3⟩; refine ⟨hdrEq, RhEq, hmHdrEq, ?_⟩
  by_cases his5 :
      (if (hdrEq.tag.setWidth 32 == 5#32) = true then (1#32 : BitVec 32) else 0#32) = 0#32
  · rw [ite_eq_left his5] at h3 ⊢; exact hFalseDec (by decide) h3
  rw [ite_eq_right his5] at h3 ⊢
  have hTag5 : hdrEq.tag.setWidth 32 = 5#32 := by
    by_cases ht : (hdrEq.tag.setWidth 32 == 5#32) = true
    · exact beq_iff_eq.mp ht
    · rw [ite_eq_right ht] at his5; exact absurd rfl his5
  obtain ⟨iv, rfl⟩ := zq_liveCInfoIn_tag_eq hInv1 hCiEq1 hmHdrEq hTag5
  rcases h3 with ⟨vp1, cv1, eqLps, R1a, R2a, R3a, hm1a, hm2a, hm3a, h4⟩
  have hEqLps1 := zq_liveCInfoIn_extract_lps hInv1 hCiEq1 hm1a hm2a hm3a
  have hEqLps0 : LiveLpsIn H0 eqLps iv.toConstantVal.levelParams := by
    rcases hCiEq0 with ⟨v0, hc1, _, cv0, _, _, _, _, _, hc2, ⟨_, lp0, _, hc3, _, hlps0, _⟩, _⟩
    have hv : vp1 = v0 :=
      liveCtor_field_det hInv1 (zq_liftCtor hLe01 hc1) (idx := 0) (by simp) hm1a
    subst hv
    have hcv : cv1 = cv0 :=
      liveCtor_field_det hInv1 (zq_liftCtor hLe01 hc2) (idx := 0) (by simp) hm2a
    subst hcv
    have hlp : eqLps = lp0 :=
      liveCtor_field_det hInv1 (zq_liftCtor hLe01 hc3) (idx := 1) (by simp) hm3a
    exact hlp ▸ hlps0
  refine ⟨vp1, cv1, eqLps, R1a, R2a, R3a, hm1a, hm2a, hm3a, ?_⟩
  rcases h4 with ⟨nLps, hChLps, h5⟩; refine ⟨nLps, hChLps, ?_⟩
  by_cases hn1 : BitVec.ofNat 64 nLps ≠ 1#64
  · rw [ite_eq_left hn1] at h5 ⊢; exact hFalseDec (by decide) h5
  rw [ite_eq_right hn1] at h5 ⊢
  obtain ⟨uEqNm, hEqLpsEq⟩ := zq_liveLpsIn_len1 hInv1 hEqLps1 hChLps (Classical.not_not.mp hn1)
  rcases h5 with ⟨eqVal, Rv, hmVal, eqCtors, Rct, hmCt, nCt, hChCt, h6⟩
  have hEqCt1 := zq_liveInductInfo_extract_ctors hInv1 hCiEq1 hmVal hmCt
  refine ⟨eqVal, Rv, hmVal, eqCtors, Rct, hmCt, nCt, hChCt, ?_⟩
  by_cases hct1 : BitVec.ofNat 64 nCt ≠ 1#64
  · rw [ite_eq_left hct1] at h6 ⊢; exact hFalseDec (by decide) h6
  rw [ite_eq_right hct1] at h6 ⊢
  obtain ⟨reflNmVal, hEqCtEq⟩ := zq_liveLpsIn_len1 hInv1 hEqCt1 hChCt (Classical.not_not.mp hct1)
  have hEqCt0 : LiveLpsIn H0 eqCtors [reflNmVal] := by
    rcases hCiEq0 with ⟨v0, hc1, _, _, _, _, _, cp0, _, hc2, _, _, _, _, hct0, _⟩
    have hv : eqVal = v0 :=
      liveCtor_field_det hInv1 (zq_liftCtor hLe01 hc1) (idx := 0) (by simp) hmVal
    subst hv
    have hcp : eqCtors = cp0 :=
      liveCtor_field_det hInv1 (zq_liftCtor hLe01 hc2) (idx := 4) (by simp) hmCt
    rw [hEqCtEq] at hct0; exact hcp ▸ hct0
  rcases h6 with ⟨uEq, RuEq, hmUEq, h7⟩
  have hUEq0 : LiveNameIn H0 uEq uEqNm := by
    dsimp only [LkConstInfo.toConstantVal] at hEqLpsEq
    rw [hEqLpsEq] at hEqLps0
    rcases hEqLps0 with ⟨hd0, _, hc0, hu0, _⟩
    have hEq : uEq = hd0 :=
      liveCtor_field_det hInv1 (zq_liftCtor hLe01 hc0) (idx := 0) (by simp) hmUEq
    exact hEq ▸ hu0
  refine ⟨uEq, RuEq, hmUEq, ?_⟩
  exact zq_checkEqType_phase1b hnd hKmF hK hnmEq0 hnmNeStr hH0nmNone hH0sNone hH1nm hH1s
    hNmCh1 hStrCh1 hNmRc1 hStrRc1 hLe01 hSnd0 hNmEq1 hCiEq0 hUEq0 hEqCt0 hFindEq hEqLpsEq hEqCtEq
    ⟨m, hCore0'⟩ hZone1r hErrP hOkP h7

public section

/-- **Zero-`ExtraLivePinSafe` `lean__check_eq_type` Walker (`sfZoneEnv_leanCheckEqType_step`):**
walks real-`sfDecRealSpec` `sfLeanCheckEqTypeRealSpec lkExprEqvSpec sfEnvFindRtLocalSpec` directly
on `SfZoneEnvCoreAt`, dropping `expEq`, `expR`, and `nmEq` via `sfZoneFresh_drop_temp` and
`sfZoneCore_drop_nmEq_step` with **ZERO `ExtraLivePinSafe`**! -/
theorem sfZoneEnv_leanCheckEqType_step (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {rt pool envPtr opsPtr : BitVec 64} {addrs : LkTcCallbackAddrs}
    {ExtFrame : Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)}
    {lkenv : LkEnv} {H0 : LkHeapMap} {raw : RawMap}
    {es cap len tomb ver upGen : BitVec 64} {qi tl : BitVec 32} {slots : List LkEnvSlot}
    {errBuf pad : BitVec 32} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [.bool, i32]}
    (hKmF : KeepMetaOnFrame rt ExtFrame (SfScratchOwned (sfScratchOwn rt) kept))
    (hK : ∀ bp ∈ kept, raw bp.2 = some (allocCap bp.1.toNat))
    (hCore0 : (SfZoneEnvCoreAt rt H0 raw envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
      lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F) m)
    (hSpec : sfLeanCheckEqTypeRealSpec lkExprEqvSpec sfEnvFindRtLocalSpec
      (rt, pool, envPtr, ()) m Q (fun _ _ _ _ => False)) :
    sfLeanCheckEqTypeRealSpec lkExprEqvSpec sfEnvFindRtLocalSpec
      (rt, pool, envPtr, ()) m
      (fun (ok, err, ()) m' => Q (ok, err, ()) m' ∧ (ok = false → err ≠ 0#32) ∧
        (ok = true → ∃ H', H0 ⊆_heap H' ∧
          (SfZoneEnvCoreAt rt H' raw envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
           lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
             addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F) m' ∧
          lkQuotCheckEqTypePure lkenv = true))
      (fun _ _ _ _ => False) :=
  zq_checkEqType_gen hnd hKmF hK hCore0
    (fun _ _ he hq => ⟨hq, fun _ => he, fun hc => Bool.noConfusion hc⟩)
    (fun H' _ hle hzm hcp hq => ⟨hq, fun hc => Bool.noConfusion hc, fun _ => ⟨H', hle, hzm, hcp⟩⟩)
    hSpec

end

#assert_std3 sfZoneEnv_leanCheckEqType_step

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpZoneQuot
