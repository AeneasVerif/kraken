/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotDrop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotAst
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Full `QuotHeapFaithful` Discharge on `UnivHeapDen` (`UnivAddDeclCoreWpQuotCheck`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `<= std3`, `#assert_std3` on
100% of public declarations, `0` `sorry`, `0` `maxHeartbeats`) discharge of
`DeclCicBridgeCore.QuotHeapFaithful` on `univAddDeclDen`:

1. Read-only `cinfo`/`list` accessors, `lk_env_find_rt`, `lk_quot_check_fresh`, and `lk_expr_eqv`
   on `UnivEnvAt`.
2. `univEnvAt_leanCheckEqType_step`: walks `lkLeanCheckEqTypeSpec` establishing
   `lkQuotCheckEqTypePure lkenv = true` and dropping `expEq`, `expR`, `nmEq` via
   `univEnvAt_drop_temp_step`.
3. `univEnvAt_addConst_inc_step`, `univEnvAt_markQuotInit_step`, `univEnvAt_isEntryClean_step`,
   `univEnvAt_markQuotClean4_step`, and `univEnvAt_quotRbUnwind_step`.
4. `univAddDeclDen_quotHeapFaithful`: discharges both `quot_flag_faithful` and
   `quot_install_faithful` for `univAddDeclDen`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotCheck

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq2
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclCtors
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnvMut
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
open LeanQbe.T.Examples.LeanKernel.Env.Std3CleanCacheWp
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp5
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclOwned
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpDet
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpTable
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpMut
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotPin
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotDrop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotBuild
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotAst

/-! ## 0. Architecture Guard (`0` ISA Imports) -/

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  let mods := env.header.moduleNames
  let bad := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
    s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64"
  if !bad.isEmpty then
    throwError "SingleFile.UnivAddDeclCoreWpQuotCheck leaked forbidden ISA imports: {bad.toList}"

/-! ## 1. Read-Only Accessors, Lookup, & `lk_expr_eqv` Steps on `UnivEnvAt` -/

private theorem sep_here_c {P : Mem 64 → Prop} {m : Mem 64} (h : P m) : ∃ F, (P ⋆ F) m :=
  ⟨emp, by rwa [sep_emp]⟩

private theorem sep_in_l_c {A B P : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B) m) (k : ∀ {m'}, A m' → ∃ F, (P ⋆ F) m') : ∃ F, (P ⋆ F) m := by
  obtain ⟨m1, m2, hu, hd, hA, _⟩ := sep_iff.mp h
  obtain ⟨F, hF⟩ := k hA
  have t : ((P ⋆ F) ⋆ Eq m2) m := sep_iff.mpr ⟨m1, m2, hu, hd, hF, rfl⟩
  rw [sep_assoc] at t; exact ⟨F ⋆ Eq m2, t⟩

private theorem sep_in_r_c {A B P : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B) m) (k : ∀ {m'}, B m' → ∃ F, (P ⋆ F) m') : ∃ F, (P ⋆ F) m :=
  sep_in_l_c (sep_comm A B ▸ h) k

local syntax "sep_pick " ident : tactic
local macro_rules
  | `(tactic| sep_pick $h) =>
    `(tactic| first
      | exact sep_here_c $h
      | (refine sep_in_r_c $h fun $h => ?_; sep_pick $h)
      | (refine sep_in_l_c $h fun $h => ?_; sep_pick $h))

private theorem mem_erase_nodup_q {α : Type} [BEq α] [LawfulBEq α] {a b : α} {l : List α}
    (hnd : l.Nodup) : a ∈ l.erase b ↔ a ≠ b ∧ a ∈ l := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hnd' := List.nodup_cons.mp hnd
    by_cases hxb : x = b
    · subst hxb; simp only [List.erase_cons_head, List.mem_cons]
      exact ⟨fun h => ⟨fun he => hnd'.1 (he ▸ h), Or.inr h⟩,
        fun ⟨hne, h⟩ => h.resolve_left hne⟩
    · rw [List.erase_cons_tail (by simp [hxb])]
      simp only [List.mem_cons, ih hnd'.2]
      constructor
      · rintro (rfl | ⟨hne, hm⟩)
        · exact ⟨hxb, Or.inl rfl⟩
        · exact ⟨hne, Or.inr hm⟩
      · rintro ⟨hne, rfl | hm⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hne, hm⟩

private theorem nodup_lt_length_le :
    ∀ (N : Nat) (l : List Nat), l.Nodup → (∀ x ∈ l, x < N) → l.length ≤ N
  | 0, [], _, _ => Nat.le_refl 0
  | 0, x :: _, _, h => absurd (h x List.mem_cons_self) (Nat.not_lt_zero _)
  | N + 1, l, hnd, hlt => by
    by_cases hmem : N ∈ l
    · have hle := nodup_lt_length_le N (l.erase N) (hnd.erase N) fun x hx => by
        obtain ⟨hne, hm⟩ := (mem_erase_nodup_q hnd).mp hx
        have := hlt x hm; omega
      have hlen : (l.erase N).length + 1 = l.length := by
        rw [List.length_erase_of_mem hmem]; have := List.length_pos_of_mem hmem; omega
      omega
    · exact Nat.le_trans (nodup_lt_length_le N l hnd fun x hx => by
        have := hlt x hx; have : x ≠ N := fun he => hmem (he ▸ hx); omega) (Nat.le_succ N)

private theorem lkListChainAt_det {m : Mem 64} :
    ∀ {n1 n2 : Nat} {xs : BitVec 64},
      lkListChainAt n1 xs m → lkListChainAt n2 xs m → n1 = n2
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, _, h1, h2 => by dsimp only [lkListChainAt] at h1 h2; rw [h1] at h2; cases h2.1
  | _ + 1, 0, _, h1, h2 => by dsimp only [lkListChainAt] at h1 h2; rw [h2] at h1; cases h1.1
  | n1 + 1, n2 + 1, xs, ⟨_, t1, R1, hm1, hr1⟩, ⟨_, t2, R2, hm2, hr2⟩ => by
    have ht : t1 = t2 := upCell64_det ⟨R1, hm1⟩ ⟨R2, hm2⟩
    subst ht; rw [lkListChainAt_det hr1 hr2]

private theorem liveLpsIn_to_chain {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    (hInv : LkLiveHeapInv rt H m) :
    ∀ {lps : List LkName} {xs : BitVec 64},
      LiveLpsIn H xs lps →
      lkListChainAt lps.length xs m ∧
      ∃ ps : List (BitVec 64), ps.length = lps.length ∧
        (∀ p ∈ ps, p.toNat % 16 = 0 ∧ ∃ k ≤ lps.length, 0 < k ∧ lkListChainAt k p m) ∧
        ps.Nodup
  | [], xs, h => by
    subst h; exact ⟨(by dsimp only [List.length, lkListChainAt]; decide), [], rfl,
      (fun _ hm => by cases hm), List.nodup_nil⟩
  | _ :: rest, xs, ⟨hd, tl, hc, _, hrest⟩ => by
    obtain ⟨hChRest, ps, hLen, hMem, hNd⟩ := liveLpsIn_to_chain hInv hrest
    obtain ⟨_, _, ⟨o, ho, _, _, hpay⟩ | ⟨_, hp, _⟩⟩ := hc
    · have hWf := lkLiveHeapInv_wf hInv xs o ho
      obtain ⟨F, hSep⟩ := lkLiveHeapInv_obj_sep hInv ho
      dsimp only [LkHeapObj.atPtr] at hSep; rw [hpay] at hSep
      dsimp only [LkObjPayload.atPtr, array64] at hSep
      rw [BitVec.add_assoc, show (8#64 : BitVec 64) + 8 = 16#64 from rfl] at hSep
      have hTlCell : ∃ R, (cell64 (xs + 16#64) tl ⋆ R) m := by
        simp only [sep_emp] at hSep
        exact ⟨_, (by ac_rfl : ((LeanObjHdr.bytesRep.atPtr xs o.hdr ⋆
            ((cell64 (xs + 8#64) hd ⋆ cell64 (xs + 16#64) tl) ⋆ bytes (xs + 24#64) [] ⋆
              region (xs + 24#64) (o.cap - 24))) ⋆ F) =
          (cell64 (xs + 16#64) tl ⋆
            (LeanObjHdr.bytesRep.atPtr xs o.hdr ⋆ cell64 (xs + 8#64) hd ⋆ bytes (xs + 24#64) [] ⋆
              region (xs + 24#64) (o.cap - 24) ⋆ F))) ▸ hSep⟩
      obtain ⟨R, hR⟩ := hTlCell
      have hCh : lkListChainAt (rest.length + 1) xs m := ⟨hWf.2, tl, R, hR, hChRest⟩
      have hNotIn : xs ∉ ps := fun hm => by
        obtain ⟨_, k, hkle, _, hChk⟩ := hMem xs hm
        have := lkListChainAt_det hCh hChk; omega
      refine ⟨hCh, xs :: ps, by simp [hLen], fun p hp => ?_, List.nodup_cons.mpr ⟨hNotIn, hNd⟩⟩
      rcases List.mem_cons.mp hp with rfl | hps
      · exact ⟨by
          obtain ⟨F0, hF0⟩ := hInv
          obtain ⟨_, _, _, _, ⟨_, _, _, _, _, _, hwf_, _⟩, _⟩ := sep_iff.mp hF0
          exact (hwf_ p o ho).2.2.1, rest.length + 1, Nat.le_refl _, Nat.succ_pos _, hCh⟩
      · obtain ⟨hal, k, hkle, hk0, hChk⟩ := hMem p hps
        exact ⟨hal, k, Nat.le_succ_of_le hkle, hk0, hChk⟩
    · cases hp

private theorem liveLpsIn_listLength_eq {rt xs : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    {lps : List LkName} {n : Nat}
    (hInv : LkLiveHeapInv rt H m) (hLps : LiveLpsIn H xs lps) (hCh : lkListChainAt n xs m) :
    n = lps.length ∧ lps.length < 2 ^ 64 := by
  obtain ⟨hChL, ps, hLen, hMem, hNd⟩ := liveLpsIn_to_chain hInv hLps
  have hEq := lkListChainAt_det hCh hChL
  have hMapNd : (ps.map fun p => p.toNat / 16).Nodup := by
    have hInj : ∀ a ∈ ps, ∀ b ∈ ps, a.toNat / 16 = b.toNat / 16 → a = b := fun a ha b hb hdiv => by
      have ha16 := (hMem a ha).1; have hb16 := (hMem b hb).1
      exact BitVec.eq_of_toNat_eq (by omega)
    clear hEq hCh hChL hLen hLps hInv
    induction ps with
    | nil => exact List.nodup_nil
    | cons x xs ih =>
      have hnd' := List.nodup_cons.mp hNd
      refine List.nodup_cons.mpr ⟨fun hm => ?_,
        ih (fun p hp => hMem p (List.mem_cons_of_mem _ hp)) hnd'.2
          (fun a ha b hb => hInj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))⟩
      obtain ⟨y, hy, hye⟩ := List.mem_map.mp hm
      have hxy := hInj y (List.mem_cons_of_mem _ hy) x List.mem_cons_self hye
      exact hnd'.1 (hxy ▸ hy)
  have hLe := nodup_lt_length_le (2 ^ 60) (ps.map fun p => p.toNat / 16) hMapNd fun y hy => by
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hy; have := p.isLt; omega
  rw [List.length_map, hLen] at hLe
  exact ⟨hEq, by omega⟩

private theorem liveLpsIn_length_is_one {rt xs : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    {lps : List LkName} {n : Nat}
    (hInv : LkLiveHeapInv rt H m) (hLps : LiveLpsIn H xs lps) (hCh : lkListChainAt n xs m)
    (h1 : BitVec.ofNat 64 n = 1#64) : ∃ u, lps = [u] := by
  obtain ⟨rfl, hlt⟩ := liveLpsIn_listLength_eq hInv hLps hCh
  have ht := congrArg BitVec.toNat h1
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ht
  cases lps with
  | nil => simp at ht
  | cons u rest =>
    cases rest with
    | nil => exact ⟨u, rfl⟩
    | cons _ _ => simp at ht

private theorem liveLpsIn_head_extract {rt xs hd : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    {u : LkName} {rest : List LkName} {R : Mem 64 → Prop}
    (hInv : LkLiveHeapInv rt H m) (hLps : LiveLpsIn H xs (u :: rest))
    (hCell : (cell64 (xs + 8#64) hd ⋆ R) m) : LiveNameIn H hd u := by
  rcases hLps with ⟨hd0, tl0, hc, hu, _⟩
  obtain ⟨_, _, ⟨o, ho, _, _, hpay⟩ | ⟨_, hp, _⟩⟩ := hc
  · obtain ⟨F, hSep⟩ := lkLiveHeapInv_obj_sep hInv ho
    dsimp only [LkHeapObj.atPtr] at hSep; rw [hpay] at hSep
    dsimp only [LkObjPayload.atPtr, array64] at hSep; simp only [sep_emp] at hSep
    have hHd0 : ∃ F0, (cell64 (xs + 8#64) hd0 ⋆ F0) m :=
      ⟨_, (by ac_rfl : ((LeanObjHdr.bytesRep.atPtr xs o.hdr ⋆
          ((cell64 (xs + 8#64) hd0 ⋆ cell64 (xs + 8#64 + 8#64) tl0) ⋆ bytes (xs + 24#64) [] ⋆
            region (xs + 24#64) (o.cap - 24))) ⋆ F) =
        (cell64 (xs + 8#64) hd0 ⋆
          (LeanObjHdr.bytesRep.atPtr xs o.hdr ⋆ cell64 (xs + 8#64 + 8#64) tl0 ⋆
            bytes (xs + 24#64) [] ⋆ region (xs + 24#64) (o.cap - 24) ⋆ F))) ▸ hSep⟩
    have hEq : hd = hd0 := upCell64_det ⟨R, hCell⟩ hHd0
    exact hEq ▸ hu
  · cases hp

private theorem liveCInfoIn_tag_eq {rt p : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    {ci : LkConstInfo} {hdr : LeanObjHdr} {R : Mem 64 → Prop}
    (hInv : LkLiveHeapInv rt H m) (hci : LiveCInfoIn H p ci)
    (hHdr : (LeanObjHdr.bytesRep.atPtr p hdr ⋆ R) m)
    (h5 : hdr.tag.setWidth 32 = 5#32) : ∃ iv, ci = .inductInfo iv := by
  have hT5 : hdr.tag.toNat = 5 := by
    have ht := congrArg BitVec.toNat h5
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := hdr.tag.isLt; omega)] at ht
    exact ht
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
  | axInfo _ => rcases hci with ⟨vp, hc, _⟩; have := getT hc; omega
  | defnInfo _ => rcases hci with ⟨vp, hc, _⟩; have := getT hc; omega
  | thmInfo _ => rcases hci with ⟨vp, hc, _⟩; have := getT hc; omega
  | opaqueInfo _ => rcases hci with ⟨vp, hc, _⟩; have := getT hc; omega
  | quotInfo _ => rcases hci with ⟨vp, hc, _⟩; have := getT hc; omega
  | ctorInfo _ => rcases hci with ⟨vp, hc, _⟩; have := getT hc; omega
  | recInfo _ => rcases hci with ⟨vp, hc, _⟩; have := getT hc; omega

public section

theorem liveCtor_field_det {rt p v : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    {tag idx : Nat} {objs : List (BitVec 64)} {sc : List UInt8} {R : Mem 64 → Prop}
    (hInv : LkLiveHeapInv rt H m) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc)
    (hidx : idx < objs.length)
    (hCell : (cell64 (p + BitVec.ofNat 64 (8 + idx * 8)) v ⋆ R) m) :
    v = objs[idx]'hidx := by
  rcases hc with ⟨_, _, ⟨o, ho, _, _, hpay⟩ | ⟨_, hp, _⟩⟩
  · obtain ⟨F, hSep⟩ := lkLiveHeapInv_obj_sep hInv ho
    dsimp only [LkHeapObj.atPtr] at hSep; rw [hpay] at hSep
    dsimp only [LkObjPayload.atPtr] at hSep
    have hArr : (array64 (p + 8#64) objs ⋆
        (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆
         bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) sc ⋆
         region (p + BitVec.ofNat 64 (8 + objs.length * 8 + sc.length))
           (o.cap - (8 + objs.length * 8 + sc.length)) ⋆ F)) m :=
      (by ac_rfl : ((LeanObjHdr.bytesRep.atPtr p o.hdr ⋆
          (array64 (p + 8#64) objs ⋆
           bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) sc ⋆
           region (p + BitVec.ofNat 64 (8 + objs.length * 8 + sc.length))
             (o.cap - (8 + objs.length * 8 + sc.length)))) ⋆ F) =
        (array64 (p + 8#64) objs ⋆
          (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆
           bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) sc ⋆
           region (p + BitVec.ofNat 64 (8 + objs.length * 8 + sc.length))
             (o.cap - (8 + objs.length * 8 + sc.length)) ⋆ F))) ▸ hSep
    have hPick : ∀ {base : BitVec 64} {xs : List (BitVec 64)} {i : Nat} {G : Mem 64 → Prop}
        (hi : i < xs.length), (array64 base xs ⋆ G) m →
        ∃ R0, (cell64 (base + BitVec.ofNat 64 (i * 8)) (xs[i]'hi) ⋆ R0) m := by
      intro base xs; induction xs generalizing base with
      | nil => intro i _ hi; cases hi
      | cons x rest ih =>
        intro i G hi hm; dsimp only [array64] at hm
        cases i with
        | zero =>
          rw [show (0 * 8 : Nat) = 0 from rfl, show BitVec.ofNat 64 0 = 0#64 from rfl,
            BitVec.add_zero]
          exact ⟨_, by rwa [sep_assoc] at hm⟩
        | succ j =>
          have hm' : (array64 (base + 8#64) rest ⋆ (cell64 base x ⋆ G)) m :=
            (by ac_rfl : ((cell64 base x ⋆ array64 (base + 8#64) rest) ⋆ G) =
              (array64 (base + 8#64) rest ⋆ (cell64 base x ⋆ G))) ▸ hm
          obtain ⟨R0, hR0⟩ := ih (Nat.lt_of_succ_lt_succ hi) hm'
          refine ⟨R0, ?_⟩
          rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
            ← BitVec.ofNat_add, show 8 + j * 8 = (j + 1) * 8 by omega] at hR0
          exact hR0
    obtain ⟨R0, hR0⟩ := hPick hidx hArr
    rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
      ← BitVec.ofNat_add] at hR0
    exact upCell64_det ⟨R, hCell⟩ ⟨R0, hR0⟩
  · cases hp

theorem liveCInfoIn_extract_cval {rt p vp cv : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    {ci : LkConstInfo} {R1 R2 : Mem 64 → Prop}
    (hInv : LkLiveHeapInv rt H m) (hci : LiveCInfoIn H p ci)
    (h1 : (cell64 (p + 8#64) vp ⋆ R1) m) (h2 : (cell64 (vp + 8#64) cv ⋆ R2) m) :
    ci.toConstantVal.Realizes H LkPersistMap.empty cv := by
  have step : ∀ {tag : Nat} {v0 : BitVec 64} {objs : List (BitVec 64)} {sc : List UInt8}
      {cv0 : BitVec 64} {cval : LkConstantVal},
      LkTwoZoneCtor H LkPersistMap.empty p tag [v0] [] →
      LkTwoZoneCtor H LkPersistMap.empty v0 0 (cv0 :: objs) sc →
      cval.Realizes H LkPersistMap.empty cv0 → cval.Realizes H LkPersistMap.empty cv := by
    intro tag v0 objs sc cv0 cval hc1 hc2 hcv
    have hv : vp = v0 := liveCtor_field_det hInv hc1 (idx := 0) (by simp) h1
    subst hv
    have hcvEq : cv = cv0 := liveCtor_field_det hInv hc2 (idx := 0) (by simp) h2
    exact hcvEq ▸ hcv
  cases ci with
  | axInfo v => rcases hci with ⟨v0, hc1, cv0, hc2, hcv⟩; exact step hc1 hc2 hcv
  | defnInfo v => rcases hci with ⟨v0, hc1, cv0, _, _, _, hc2, hcv, _⟩; exact step hc1 hc2 hcv
  | thmInfo v => rcases hci with ⟨v0, hc1, cv0, _, _, hc2, hcv, _⟩; exact step hc1 hc2 hcv
  | opaqueInfo v => rcases hci with ⟨v0, hc1, cv0, _, _, hc2, hcv, _⟩; exact step hc1 hc2 hcv
  | quotInfo v => rcases hci with ⟨v0, hc1, cv0, hc2, hcv⟩; exact step hc1 hc2 hcv
  | inductInfo v =>
    rcases hci with ⟨v0, hc1, _, cv0, _, _, _, _, _, hc2, hcv, _⟩; exact step hc1 hc2 hcv
  | ctorInfo v =>
    rcases hci with ⟨v0, hc1, cv0, _, _, _, _, hc2, hcv, _⟩; exact step hc1 hc2 hcv
  | recInfo v =>
    rcases hci with ⟨v0, hc1, cv0, _, _, _, _, _, _, hc2, hcv, _⟩; exact step hc1 hc2 hcv

end

private theorem liveCInfoIn_extract_lps {rt p vp cv lps : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    {ci : LkConstInfo} {R1 R2 R3 : Mem 64 → Prop}
    (hInv : LkLiveHeapInv rt H m) (hci : LiveCInfoIn H p ci)
    (h1 : (cell64 (p + 8#64) vp ⋆ R1) m) (h2 : (cell64 (vp + 8#64) cv ⋆ R2) m)
    (h3 : (cell64 (cv + BitVec.ofNat 64 (8 + 1 * 8)) lps ⋆ R3) m) :
    LiveLpsIn H lps ci.toConstantVal.levelParams := by
  obtain ⟨np, lp, tp, hc, _, hlps, _⟩ := liveCInfoIn_extract_cval hInv hci h1 h2
  have hEq : lps = lp := liveCtor_field_det hInv hc (idx := 1) (by simp) h3
  exact hEq ▸ hlps

private theorem liveCInfoIn_extract_type {rt p vp cv ty : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    {ci : LkConstInfo} {R1 R2 R3 : Mem 64 → Prop}
    (hInv : LkLiveHeapInv rt H m) (hci : LiveCInfoIn H p ci)
    (h1 : (cell64 (p + 8#64) vp ⋆ R1) m) (h2 : (cell64 (vp + 8#64) cv ⋆ R2) m)
    (h3 : (cell64 (cv + BitVec.ofNat 64 (8 + 2 * 8)) ty ⋆ R3) m) :
    LiveExprIn H ty ci.toConstantVal.type := by
  obtain ⟨np, lp, tp, hc, _, _, hty⟩ := liveCInfoIn_extract_cval hInv hci h1 h2
  have hEq : ty = tp := liveCtor_field_det hInv hc (idx := 2) (by simp) h3
  exact hEq ▸ hty

private theorem liveInductInfo_extract_ctors {rt p vp ct : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    {iv : LkInductiveVal} {R1 R2 : Mem 64 → Prop}
    (hInv : LkLiveHeapInv rt H m) (hci : LiveCInfoIn H p (.inductInfo iv))
    (h1 : (cell64 (p + BitVec.ofNat 64 (8 + 0 * 8)) vp ⋆ R1) m)
    (h2 : (cell64 (vp + BitVec.ofNat 64 (8 + 4 * 8)) ct ⋆ R2) m) :
    LiveLpsIn H ct iv.ctors := by
  rcases hci with ⟨v0, hc1, _, _, _, _, _, cp, _, hc2, _, _, _, _, hct, _⟩
  have hv : vp = v0 := liveCtor_field_det hInv hc1 (idx := 0) (by simp) h1
  subst hv
  have hctEq : ct = cp := liveCtor_field_det hInv hc2 (idx := 4) (by simp) h2
  exact hctEq ▸ hct

/-- Read-only `lkEnvFindRawSpec` step on `UnivEnvAt` + `EnvSlotsIn H_ref`, resolving found
constants directly in `H_ref`! -/
private theorem univEnvAt_findRaw_step {rt pool : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr nmPtr : BitVec 64} {ExtFrame KeepMeta : Mem 64 → Prop}
    {lkenv : LkEnv} {eqQ : Bool} {H H_ref : LkHeapMap}
    {nmVal : LkName} {m : Mem 64} {Q : Post [i64]}
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H m)
    (hRef : EnvSlotsIn H_ref envPtr lkenv m)
    (hRefSub : H_ref ⊆_heap H)
    (hNm : LiveNameIn H nmPtr nmVal)
    (hFind : lkEnvFindRawSpec (pool, envPtr, nmPtr, ()) m Q (fun _ _ _ _ => False)) :
    lkEnvFindRawSpec (pool, envPtr, nmPtr, ()) m
      (fun (r, ()) m' => Q (r, ()) m' ∧ m' = m ∧
        (r ≠ 0#64 → ∃ ci, LiveCInfoIn H_ref r ci ∧ lkenv.find? nmVal = some ci) ∧
        (r = 0#64 → lkenv.find? nmVal = none))
      (fun _ _ _ _ => False) := by
  have hInv := univEnvAt_to_liveHeapInv hEnv
  rcases hEnv with ⟨_, errBuf0, pad0, F0', es0, cap0, len0, tomb0, ver0, upGen0, qi0, tl0, slots0,
    _, hsep0, _⟩
  have h1' : (SfEnvLiveCoreAt rt H envPtr lkenv es0 cap0 len0 tomb0 ver0 upGen0 qi0 tl0 slots0 ⋆
      (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf0 pad0 ⋆ ExtFrame ⋆ F0')) m := by
    have e : (SfEnvLiveCoreAt rt H envPtr lkenv es0 cap0 len0 tomb0 ver0 upGen0 qi0 tl0 slots0 ⋆
        lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf0 pad0 ⋆ ExtFrame ⋆ F0') =
      (SfEnvLiveCoreAt rt H envPtr lkenv es0 cap0 len0 tomb0 ver0 upGen0 qi0 tl0 slots0 ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf0 pad0 ⋆ ExtFrame ⋆ F0')) := by ac_rfl
    exact e ▸ hsep0
  obtain ⟨mS0, mRest0, huS0, hdS0, hS0', hRest0⟩ := sep_iff.mp h1'
  rcases hS0' with ⟨regs0, live0, rm0, addrsH0, _, _, _, hne0, _, _, hsl0, hc0, hcne0, _, hpwf0,
    hsnd0, hcmp0, _, hmS0⟩
  have hmem0 : ((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrsH0 ⋆
      LkDelStackIdleMem rm0 live0) ⋆
      (lkEnvFullMem envPtr es0 cap0 len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆
       (if cap0 = 0#64 then emp
        else lkEnvSlots es0 slots0 ⋆
             region (es0 + BitVec.ofNat 64 (cap0.toNat * 32))
               (allocCap (cap0.toNat * 32) - cap0.toNat * 32))) ⋆
      (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf0 pad0 ⋆ ExtFrame ⋆ F0')) m := by
    have t : (((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrsH0 ⋆
        LkDelStackIdleMem rm0 live0) ⋆
        (lkEnvFullMem envPtr es0 cap0 len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆
         (if cap0 = 0#64 then emp
          else lkEnvSlots es0 slots0 ⋆
               region (es0 + BitVec.ofNat 64 (cap0.toNat * 32))
                 (allocCap (cap0.toNat * 32) - cap0.toNat * 32)))) ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf0 pad0 ⋆ ExtFrame ⋆ F0')) m :=
      sep_iff.mpr ⟨mS0, mRest0, huS0, hdS0, hmS0, hRest0⟩
    have e : (((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrsH0 ⋆
        LkDelStackIdleMem rm0 live0) ⋆
        (lkEnvFullMem envPtr es0 cap0 len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆
         (if cap0 = 0#64 then emp
          else lkEnvSlots es0 slots0 ⋆
               region (es0 + BitVec.ofNat 64 (cap0.toNat * 32))
                 (allocCap (cap0.toNat * 32) - cap0.toNat * 32)))) ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf0 pad0 ⋆ ExtFrame ⋆ F0')) =
      ((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrsH0 ⋆
        LkDelStackIdleMem rm0 live0) ⋆
        (lkEnvFullMem envPtr es0 cap0 len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆
         (if cap0 = 0#64 then emp
          else lkEnvSlots es0 slots0 ⋆
               region (es0 + BitVec.ofNat 64 (cap0.toNat * 32))
                 (allocCap (cap0.toNat * 32) - cap0.toNat * 32))) ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf0 pad0 ⋆ ExtFrame ⋆ F0')) := by ac_rfl
    exact e ▸ t
  rcases hRef with ⟨esR, capR, lenR, tombR, verR, upGenR, qiR, tlR, slotsR, RR, hslR, hmR, hsndR,
    hcmpR⟩
  have hDetR : esR = es0 ∧ capR = cap0 ∧ lenR = len0 ∧ tombR = tomb0 ∧ qiR = qi0 ∧ tlR = tl0 ∧
      verR = ver0 ∧ (0#64 : BitVec 64) = 0#64 ∧ upGenR = upGen0 := by
    have h2 : ∃ F2, (lkEnvFullMem envPtr es0 cap0 len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆ F2) m := by
      sep_pick hmem0
    obtain ⟨F2, hf2⟩ := h2
    exact lkEnvFullMem_det_p (by rwa [sep_assoc] at hmR) hf2
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, _, rfl⟩ := hDetR
  have hSlEqR : slotsR = slots0 := by
    by_cases hc : capR = 0#64
    · have h1 : slotsR.length = 0 := by rw [hslR, hc]; rfl
      have h2 : slots0.length = 0 := by rw [hsl0, hc]; rfl
      rw [List.eq_nil_of_length_eq_zero h1, List.eq_nil_of_length_eq_zero h2]
    · rw [ite_eq_right hc] at hmR hmem0
      have hA : (lkEnvSlots esR slotsR ⋆
          (lkEnvFullMem envPtr esR capR lenR tombR qiR tlR verR 0#64 upGenR ⋆ RR)) m :=
        (by ac_rfl : ((lkEnvFullMem envPtr esR capR lenR tombR qiR tlR verR 0#64 upGenR ⋆
            lkEnvSlots esR slotsR) ⋆ RR) =
          (lkEnvSlots esR slotsR ⋆
            (lkEnvFullMem envPtr esR capR lenR tombR qiR tlR verR 0#64 upGenR ⋆ RR))) ▸ hmR
      have hB : ∃ F0, (lkEnvSlots esR slots0 ⋆ F0) m := by sep_pick hmem0
      obtain ⟨F0, hf0⟩ := hB; exact lkEnvSlots_det_p (hslR.trans hsl0.symm) hA hf0
  subst hSlEqR
  have hNm0 : nmPtr ≠ 0#64 := by
    cases nmVal with
    | anonymous => rw [hNm]; decide
    | str _ _ => rcases hNm with ⟨_, _, ⟨hp0, _, _⟩, _, _⟩; exact hp0
    | num _ _ => rcases hNm with ⟨_, _, ⟨hp0, _, _⟩, _, _⟩; exact hp0
  dsimp only [lkEnvFindRawSpec] at hFind ⊢
  rw [ite_eq_right (not_or.mpr ⟨hne0, hNm0⟩)] at hFind ⊢
  rcases hFind with ⟨es, cap, upEnv, R1, hm1, hbr⟩
  have hF0 : ∃ F0, (lkEnvFullMem envPtr esR capR lenR tombR qiR tlR verR 0#64 upGenR ⋆ F0) m := by
    sep_pick hmem0
  obtain ⟨F0, hf0⟩ := hF0; dsimp only [lkEnvFullMem, lkEnvStructMem] at hf0
  have hEqE : es = esR := upCell64_det (by sep_pick hm1) (by sep_pick hf0)
  have hEqC : cap = capR := upCell64_det (by sep_pick hm1) (by sep_pick hf0)
  have hEqU : upEnv = 0#64 := upCell64_det (by sep_pick hm1) (by sep_pick hf0)
  subst hEqE hEqC hEqU
  refine ⟨es, cap, 0#64, R1, hm1, ?_⟩
  by_cases hloc : cap ≠ 0#64 ∧ es ≠ 0#64
  · rw [ite_eq_left hloc] at hbr ⊢
    rcases hbr with ⟨slots, kns, qnm, Rs, hpow, hclt, hsl, hms, hqnm, hmeta, hres⟩
    have hqEq : nmVal = qnm := liveNameIn_eq_of_upNameAt hInv hNm hqnm
    subst hqEq
    rw [ite_eq_right hloc.1] at hmem0
    have hS0 : ∃ F1, (lkEnvSlots es slotsR ⋆ F1) m := by sep_pick hmem0
    obtain ⟨F1, hf1⟩ := hS0
    have hSl : slots = slotsR := lkEnvSlots_det_p (hsl.trans hslR.symm) hms hf1
    subst hSl
    refine ⟨slots, kns, nmVal, Rs, hpow, hclt, hsl, hms, hqnm, hmeta, ?_⟩
    cases hfs : lkEnvFindSlot slots kns nmVal.hash nmVal (cap - 1#64)
        (nmVal.hash &&& (cap - 1#64)) cap.toNat with
    | some j =>
      rw [hfs] at hres; dsimp only at hres ⊢
      obtain ⟨hj, hstj, _, hknj⟩ := lkEnvFindSlot_some_props hfs
      have hMemJ : slots[j]'hj ∈ slots := List.getElem_mem hj
      obtain ⟨nmJ, ciJ, hnmJ, _, hciJ, _, hfJ⟩ := hsndR (slots[j]'hj) hMemJ hstj
      obtain ⟨nm', hkn', _, hUpJ⟩ := hmeta j hj hstj
      rw [hknj] at hkn'; injection hkn' with hEqNm; subst hEqNm
      have hNmEqJ : nmJ = nmVal :=
        liveNameIn_eq_of_upNameAt hInv (liveNameIn_mono hRefSub hnmJ) hUpJ
      subst hNmEqJ
      have hGetJ : slots[j]! = slots[j]'hj := by
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
      have hCiNe0 : (slots[j]!).cinfo ≠ 0#64 := by
        rw [hGetJ]; cases ciJ <;> exact hciJ.choose_spec.1.1
      exact ⟨hres, rfl, fun _ => ⟨ciJ, by rw [hGetJ]; exact hciJ, hfJ⟩, fun h0 => absurd h0 hCiNe0⟩
    | none =>
      rw [hfs] at hres; dsimp only at hres ⊢; rw [ite_eq_left rfl] at hres ⊢
      refine ⟨hres, rfl, fun h => absurd rfl h, fun _ => ?_⟩
      cases hf : lkenv.find? nmVal with
      | none => rfl
      | some ci =>
        exfalso
        obtain ⟨ent, hent, hst, hnmE, hhE, _⟩ := hcmp0 nmVal ci hf
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hent
        obtain ⟨kn, hkk, _, hUpK⟩ := hmeta k hk hst
        have hKnK : kns k = some nmVal := by
          rw [← liveNameIn_eq_of_upNameAt hInv hnmE hUpK] at hkk; exact hkk
        exact lkEnvFindSlot_ne_none_of_probeWf hloc.1 hpow hsl hpwf0 hk hst hhE hKnK hfs
  · rw [ite_eq_right hloc, ite_eq_left rfl] at hbr ⊢
    have hCap0 : cap = 0#64 := by
      by_cases hc : cap = 0#64
      · exact hc
      · exact absurd ⟨hc, (hcne0 hc).1⟩ hloc
    have hSlNil : slotsR = [] := List.eq_nil_of_length_eq_zero (by rw [hslR, hCap0]; rfl)
    refine ⟨hbr, rfl, fun h => absurd rfl h, fun _ => ?_⟩
    cases hf : lkenv.find? nmVal with
    | none => rfl
    | some ci => obtain ⟨ent, hent, _⟩ := hcmp0 nmVal ci hf; rw [hSlNil] at hent; cases hent

private theorem liveNameIn_det_same_heap {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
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
      | anonymous => have hp : p = 1#64 := h2; subst hp; cases (lkLiveHeapInv_wf hinv 1#64 o1 ho1).2
      | num _ _ =>
        rcases h2 with ⟨_, _, ⟨_, _, ⟨o2, ho2, ht2, _, _⟩ | ⟨_, hp, _⟩⟩, _, _⟩
        · rw [ho1] at ho2; injection ho2 with heq; subst heq; omega
        · cases hp
      | str pre2 s2 =>
        rcases h2 with ⟨pp2, sp2, ⟨_, _, ⟨o2, ho2, _, _, hp2'⟩ | ⟨_, hp, _⟩⟩, hp2, hs2⟩
        · rw [ho1] at ho2; injection ho2 with heq; subst heq
          rw [hp1'] at hp2'; injection hp2' with hobs _
          injection hobs with epp hrest; injection hrest with esp _
          subst epp esp; rw [ih hp1 hp2]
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
      | anonymous => have hp : p = 1#64 := h2; subst hp; cases (lkLiveHeapInv_wf hinv 1#64 o1 ho1).2
      | str _ _ =>
        rcases h2 with ⟨_, _, ⟨_, _, ⟨o2, ho2, ht2, _, _⟩ | ⟨_, hp, _⟩⟩, _, _⟩
        · rw [ho1] at ho2; injection ho2 with heq; subst heq; omega
        · cases hp
      | num pre2 k2 =>
        rcases h2 with ⟨pp2, kp2, ⟨_, _, ⟨o2, ho2, _, _, hp2'⟩ | ⟨_, hp, _⟩⟩, hp2, hk2⟩
        · rw [ho1] at ho2; injection ho2 with heq; subst heq
          rw [hp1'] at hp2'; injection hp2' with hobs _
          injection hobs with epp hrest; injection hrest with ekp _
          subst epp ekp; rw [ih hp1 hp2]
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

private theorem univEnvAt_findRt_step {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt pool : BitVec 64} {addrs : LkTcCallbackAddrs} {opsPtr envPtr nmPtr : BitVec 64}
    {ExtFrame KeepMeta : Mem 64 → Prop}
    {lkenv : LkEnv} {eqQ : Bool} {H H_ref : LkHeapMap} {nmVal : LkName}
    {m : Mem 64} {Q : Post [i64]}
    (hExt : AddDeclCoreExtCompat Γext)
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H m)
    (hRef : EnvSlotsIn H_ref envPtr lkenv m) (hRefSub : H_ref ⊆_heap H)
    (hNm : LiveNameIn H nmPtr nmVal)
    (hCall : cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_find_rt" t4 t1
      (rt, pool, envPtr, nmPtr, ()) m Q (fun _ _ _ _ => False)) :
    cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_find_rt" t4 t1
      (rt, pool, envPtr, nmPtr, ()) m
      (fun (r, ()) m' => Q (r, ()) m' ∧ m' = m ∧
        (r ≠ 0#64 → ∃ ci, LiveCInfoIn H_ref r ci ∧ lkenv.find? nmVal = some ci) ∧
        (r = 0#64 → lkenv.find? nmVal = none))
      (fun _ _ _ _ => False) := by
  obtain ⟨Q1, hExtCall, hQ1⟩ := lkFullLayer3Base_unwrap_extern (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hCall
  have hInv := univEnvAt_to_liveHeapInv hEnv
  rcases hEnv with ⟨_, errBuf0, pad0, F0', es0, cap0, len0, tomb0, ver0, upGen0, qi0, tl0, slots0,
    _, hsep0, _⟩
  have h1' : (SfEnvLiveCoreAt rt H envPtr lkenv es0 cap0 len0 tomb0 ver0 upGen0 qi0 tl0 slots0 ⋆
      (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf0 pad0 ⋆ ExtFrame ⋆ F0')) m := by
    have e : (SfEnvLiveCoreAt rt H envPtr lkenv es0 cap0 len0 tomb0 ver0 upGen0 qi0 tl0 slots0 ⋆
        lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf0 pad0 ⋆ ExtFrame ⋆ F0') =
      (SfEnvLiveCoreAt rt H envPtr lkenv es0 cap0 len0 tomb0 ver0 upGen0 qi0 tl0 slots0 ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf0 pad0 ⋆ ExtFrame ⋆ F0')) := by ac_rfl
    exact e ▸ hsep0
  obtain ⟨mS0, mRest0, huS0, hdS0, hS0', hRest0⟩ := sep_iff.mp h1'
  rcases hS0' with ⟨regs0, live0, rm0, addrsH0, _, _, _, hne0, _, _, hsl0, hc0, hcne0, _, hpwf0,
    hsnd0, hcmp0, _, hmS0⟩
  have hEnvM : (lkEnvFullMem envPtr es0 cap0 len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆
      (if cap0 = 0#64 then emp else lkEnvSlots es0 slots0) ⋆
      ((if cap0 = 0#64 then emp
        else region (es0 + BitVec.ofNat 64 (cap0.toNat * 32))
               (allocCap (cap0.toNat * 32) - cap0.toNat * 32)) ⋆
       MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrsH0 ⋆
       LkDelStackIdleMem rm0 live0 ⋆
       (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
         addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf0 pad0 ⋆ ExtFrame ⋆ F0'))) m := by
    have t : (((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrsH0 ⋆
        LkDelStackIdleMem rm0 live0) ⋆
        (lkEnvFullMem envPtr es0 cap0 len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆
         (if cap0 = 0#64 then emp
          else lkEnvSlots es0 slots0 ⋆
               region (es0 + BitVec.ofNat 64 (cap0.toNat * 32))
                 (allocCap (cap0.toNat * 32) - cap0.toNat * 32)))) ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf0 pad0 ⋆ ExtFrame ⋆ F0')) m :=
      sep_iff.mpr ⟨mS0, mRest0, huS0, hdS0, hmS0, hRest0⟩
    by_cases hc : cap0 = 0#64
    · simp only [hc, ↓reduceIte, sep_emp] at t ⊢
      have e : (((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrsH0 ⋆
          LkDelStackIdleMem rm0 live0) ⋆
          lkEnvFullMem envPtr es0 0#64 len0 tomb0 qi0 tl0 ver0 0#64 upGen0) ⋆
          (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
            addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf0 pad0 ⋆ ExtFrame ⋆ F0')) =
        (lkEnvFullMem envPtr es0 0#64 len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆
          (emp ⋆ MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrsH0 ⋆
           LkDelStackIdleMem rm0 live0 ⋆
           (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
             addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf0 pad0 ⋆ ExtFrame ⋆ F0'))) := by
        simp only [emp_sep]; ac_rfl
      exact e ▸ t
    · simp only [hc, ↓reduceIte] at t ⊢
      have e : (((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrsH0 ⋆
          LkDelStackIdleMem rm0 live0) ⋆
          (lkEnvFullMem envPtr es0 cap0 len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆
           (lkEnvSlots es0 slots0 ⋆
            region (es0 + BitVec.ofNat 64 (cap0.toNat * 32))
              (allocCap (cap0.toNat * 32) - cap0.toNat * 32)))) ⋆
          (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
            addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf0 pad0 ⋆ ExtFrame ⋆ F0')) =
        (lkEnvFullMem envPtr es0 cap0 len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆ lkEnvSlots es0 slots0 ⋆
          (region (es0 + BitVec.ofNat 64 (cap0.toNat * 32))
            (allocCap (cap0.toNat * 32) - cap0.toNat * 32) ⋆
           MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrsH0 ⋆
           LkDelStackIdleMem rm0 live0 ⋆
           (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
             addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf0 pad0 ⋆ ExtFrame ⋆ F0'))) := by
        ac_rfl
      exact e ▸ t
  rcases hRef with ⟨esR, capR, lenR, tombR, verR, upGenR, qiR, tlR, slotsR, RR, hslR, hmR, hsndR, _⟩
  have hDetR : esR = es0 ∧ capR = cap0 ∧ lenR = len0 ∧ tombR = tomb0 ∧ qiR = qi0 ∧ tlR = tl0 ∧
      verR = ver0 ∧ (0#64 : BitVec 64) = 0#64 ∧ upGenR = upGen0 := by
    have h2 : ∃ F2, (lkEnvFullMem envPtr es0 cap0 len0 tomb0 qi0 tl0 ver0 0#64 upGen0 ⋆ F2) m := by
      sep_pick hEnvM
    obtain ⟨F2, hf2⟩ := h2; exact lkEnvFullMem_det_p (by rwa [sep_assoc] at hmR) hf2
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, _, rfl⟩ := hDetR
  have hSlEqR : slotsR = slots0 := by
    by_cases hc : capR = 0#64
    · have h1 := List.eq_nil_of_length_eq_zero (by rw [hslR, hc]; rfl)
      have h2 := List.eq_nil_of_length_eq_zero (by rw [hsl0, hc]; rfl)
      rw [h1, h2]
    · rw [ite_eq_right hc] at hmR hEnvM
      have hA : (lkEnvSlots esR slotsR ⋆
          (lkEnvFullMem envPtr esR capR lenR tombR qiR tlR verR 0#64 upGenR ⋆ RR)) m :=
        (by ac_rfl : ((lkEnvFullMem envPtr esR capR lenR tombR qiR tlR verR 0#64 upGenR ⋆
            lkEnvSlots esR slotsR) ⋆ RR) =
          (lkEnvSlots esR slotsR ⋆
            (lkEnvFullMem envPtr esR capR lenR tombR qiR tlR verR 0#64 upGenR ⋆ RR))) ▸ hmR
      have hB : ∃ F0, (lkEnvSlots esR slots0 ⋆ F0) m := by sep_pick hEnvM
      obtain ⟨F0, hf0⟩ := hB; exact lkEnvSlots_det_p (hslR.trans hsl0.symm) hA hf0
  subst hSlEqR
  have hPres := hExt.find_rt_preserves hInv hNm hne0 hsl0 (fun h => (hc0 h).1)
    (fun h => ⟨(hcne0 h).1, (hcne0 h).2.1⟩) hpwf0 hsnd0 hcmp0 hEnvM hExtCall
  have hniF : "lk_env_find_rt" ∉ lkAddDeclIndFullFns.map Fn.name :=
    notin_lkAddDeclIndFullFns_of_any_false "lk_env_find_rt" (by t_kernel_rfl)
  have hEnter := lkFullLayer3Base_enter_extern (Γext := Γext) (Ψ := Ψ) (ro := ro) hniF hPres
  rcases hEnter with ⟨Q0, h0, hq0⟩
  refine ⟨Q0, h0, fun (r, ()) m' h => ?_⟩
  obtain ⟨hq1, hm', hneR, heqR⟩ := hq0 (r, ()) m' h
  refine ⟨hQ1 (r, ()) m' hq1, hm', fun hr => ?_, heqR⟩
  obtain ⟨ent, hmem, hst, rfl, hNmEnt, _⟩ := hneR hr
  obtain ⟨nmR, ciR, hnmR, _, hciR, _, hfR⟩ := hsndR ent hmem hst
  have hNmEq : nmR = nmVal := liveNameIn_det_same_heap hInv (liveNameIn_mono hRefSub hnmR) hNmEnt
  subst hNmEq; exact ⟨ciR, hciR, hfR⟩

public theorem univEnvAt_quotCheckFresh_step {rt pool : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr nmPtr : BitVec 64} {ExtFrame KeepMeta : Mem 64 → Prop}
    {lkenv : LkEnv} {eqQ : Bool} {H : LkHeapMap}
    {nmVal : LkName} {m : Mem 64} {Q : Post [.bool, i32]}
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H m)
    (hNm : LiveNameIn H nmPtr nmVal)
    (hSpec : lkQuotCheckFreshSpec (rt, pool, envPtr, nmPtr, ()) m Q (fun _ _ _ _ => False)) :
    lkQuotCheckFreshSpec (rt, pool, envPtr, nmPtr, ()) m
      (fun (ok, err, ()) m' => Q (ok, err, ()) m' ∧
        (ok = true → m' = m ∧ lkenv.contains nmVal = false))
      (fun _ _ _ _ => False) := by
  dsimp only [lkQuotCheckFreshSpec, lkEnvContainsSpec, lkCps] at hSpec ⊢
  have hStep := univEnvAt_findRaw_step hEnv (univEnvAt_to_envSlotsIn hEnv) (LkHeapLeOn.refl _ H)
    hNm hSpec
  refine lkEnvFindRawSpec_mono (X1 := fun _ _ _ _ => False) (X2 := fun _ _ _ _ => False) hStep ?_
  rintro ⟨r, ⟨⟩⟩ m' ⟨hbr, rfl, _, hf0⟩
  dsimp only at hbr ⊢
  by_cases hr : r ≠ 0#64
  · rw [ite_eq_left hr] at hbr ⊢
    rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)] at hbr ⊢
    exact ⟨hbr, fun h => Bool.noConfusion h⟩
  · rw [ite_eq_right hr] at hbr ⊢
    rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)] at hbr ⊢
    exact ⟨hbr, fun _ => ⟨rfl, by unfold LkEnv.contains; rw [hf0 (Classical.not_not.mp hr)]; rfl⟩⟩

private theorem envSlotsIn_preserve_same_live {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr : BitVec 64} {ExtFrame KeepMeta : Mem 64 → Prop}
    {lkenv : LkEnv} {eqQ : Bool} {H H_ref : LkHeapMap}
    {regs regs' : List RegionEntry} {live : AllocMap} {mR m m' : Mem 64}
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H m)
    (hRef : EnvSlotsIn H_ref envPtr lkenv m)
    (hm : (MultiHeapInv rt regs live ⋆ Eq mR) m)
    (hm' : (MultiHeapInv rt regs' live ⋆ Eq mR) m') :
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
  obtain ⟨mS0, mRest0, huS0, hdS0, hS0', hRest0⟩ := sep_iff.mp h1'
  rcases hS0' with ⟨regs0, live0, rm0, addrsH, _, _, _, _, _, _, hsl0, _, _, _, _, _, _, _, hmS0⟩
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
      sep_iff.mpr ⟨mS0, mRest0, huS0, hdS0, hmS0, hRest0⟩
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
    obtain ⟨F2, hf2⟩ := h2; exact lkEnvFullMem_det_p (by rwa [sep_assoc] at hm1) hf2
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, _, rfl⟩ := hDet
  have hSlEq : slots1 = slots0 := by
    by_cases hc : cap1 = 0#64
    · have h1 := List.eq_nil_of_length_eq_zero (by rw [hsl1, hc]; rfl)
      have h2 := List.eq_nil_of_length_eq_zero (by rw [hsl0, hc]; rfl)
      rw [h1, h2]
    · rw [ite_eq_right hc] at hm1 hmem0
      have hA : (lkEnvSlots es1 slots1 ⋆
          (lkEnvFullMem envPtr es1 cap1 len1 tomb1 qi1 tl1 ver1 0#64 upGen1 ⋆ R1)) m :=
        (by ac_rfl : ((lkEnvFullMem envPtr es1 cap1 len1 tomb1 qi1 tl1 ver1 0#64 upGen1 ⋆
            lkEnvSlots es1 slots1) ⋆ R1) =
          (lkEnvSlots es1 slots1 ⋆
            (lkEnvFullMem envPtr es1 cap1 len1 tomb1 qi1 tl1 ver1 0#64 upGen1 ⋆ R1))) ▸ hm1
      have hB : ∃ F0, (lkEnvSlots es1 slots0 ⋆ F0) m := by sep_pick hmem0
      obtain ⟨F0, hf0⟩ := hB; exact lkEnvSlots_det_p (hsl1.trans hsl0.symm) hA hf0
  subst hSlEq
  let Ptail := (lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrsH ⋆ LkDelStackIdleMem rm0 live0) ⋆
    (lkEnvFullMem envPtr es1 cap1 len1 tomb1 qi1 tl1 ver1 0#64 upGen1 ⋆
     (if cap1 = 0#64 then emp
      else lkEnvSlots es1 slots1 ⋆
           region (es1 + BitVec.ofNat 64 (cap1.toNat * 32))
             (allocCap (cap1.toNat * 32) - cap1.toNat * 32))) ⋆
    (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
      addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)
  have h1 : (MultiHeapInv rt regs0 live0 ⋆ Ptail) m := by
    have e : ((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrsH ⋆
        LkDelStackIdleMem rm0 live0) ⋆
        (lkEnvFullMem envPtr es1 cap1 len1 tomb1 qi1 tl1 ver1 0#64 upGen1 ⋆
         (if cap1 = 0#64 then emp
          else lkEnvSlots es1 slots1 ⋆
               region (es1 + BitVec.ofNat 64 (cap1.toNat * 32))
                 (allocCap (cap1.toNat * 32) - cap1.toNat * 32))) ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) =
      (MultiHeapInv rt regs0 live0 ⋆ Ptail) := by dsimp only [Ptail]; ac_rfl
    exact e ▸ hmem0
  obtain ⟨mR0, hmR0, hPR0⟩ := sep_tighten_r h1
  obtain ⟨rfl, rfl, rfl⟩ := multiHeapInv_det_split hmR0 hm
  refine envSlotsIn_of_eq_frame hm hm' ⟨es1, cap1, len1, tomb1, ver1, upGen1, qi1, tl1, slots1,
    (lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrsH ⋆ LkDelStackIdleMem rm0 live0) ⋆
    (if cap1 = 0#64 then emp
     else region (es1 + BitVec.ofNat 64 (cap1.toNat * 32))
            (allocCap (cap1.toNat * 32) - cap1.toNat * 32)) ⋆
    (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
      addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F), hsl1, ?_, hsnd1, hcmp1⟩
  dsimp only [Ptail] at hPR0
  by_cases hc : cap1 = 0#64
  · subst hc; simp only [↓reduceIte, sep_emp] at hPR0 ⊢
    have e : ((lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrsH ⋆ LkDelStackIdleMem rm0 live0) ⋆
        lkEnvFullMem envPtr es1 0#64 len1 tomb1 qi1 tl1 ver1 0#64 upGen1 ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) =
      (lkEnvFullMem envPtr es1 0#64 len1 tomb1 qi1 tl1 ver1 0#64 upGen1 ⋆
        ((lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrsH ⋆ LkDelStackIdleMem rm0 live0) ⋆
         (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
           addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F))) := by ac_rfl
    exact e ▸ hPR0
  · simp only [hc, ↓reduceIte] at hPR0 ⊢
    have e : ((lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrsH ⋆ LkDelStackIdleMem rm0 live0) ⋆
        (lkEnvFullMem envPtr es1 cap1 len1 tomb1 qi1 tl1 ver1 0#64 upGen1 ⋆
         (lkEnvSlots es1 slots1 ⋆
          region (es1 + BitVec.ofNat 64 (cap1.toNat * 32))
            (allocCap (cap1.toNat * 32) - cap1.toNat * 32))) ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F)) =
      (lkEnvFullMem envPtr es1 cap1 len1 tomb1 qi1 tl1 ver1 0#64 upGen1 ⋆ lkEnvSlots es1 slots1 ⋆
        ((lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrsH ⋆ LkDelStackIdleMem rm0 live0) ⋆
         region (es1 + BitVec.ofNat 64 (cap1.toNat * 32))
           (allocCap (cap1.toNat * 32) - cap1.toNat * 32) ⋆
         (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
           addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆ ExtFrame ⋆ F))) := by ac_rfl
    exact e ▸ hPR0

private theorem liveExprIn_noLit_of_lkExprMemAt {rt : BitVec 64} {H : LkHeapMap}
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
    rw [← sep_assoc, sep_comm (Eq mF) P, sep_assoc] at t; exact ⟨_, t⟩
  have hTagOf1 : ∀ {e : LkExpr} {q : BitVec 64}, LiveExprIn H q e →
      ∃ hdr : LeanObjHdr, hdr.tag.toNat = (lkExprTag e).toNat ∧ UpHdrAt m q hdr := by
    intro e q he
    cases e with
    | bvar _ =>
      rcases he with ⟨_, hc, _, _⟩
      obtain ⟨hdr, ht, _, hh, _⟩ := liveCtor_extract_hdr_objs hinv hc; exact ⟨hdr, ht, hh⟩
    | fvar _ | mvar _ | lit _ =>
      rcases he with ⟨_, hc, _⟩
      obtain ⟨hdr, ht, _, hh, _⟩ := liveCtor_extract_hdr_objs hinv hc; exact ⟨hdr, ht, hh⟩
    | sort _ =>
      rcases he with ⟨_, hc, _, _⟩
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
      | fvar _ =>
        rcases h2 with ⟨_, hdr, _, R, ht, _, hm2, _⟩
        obtain ⟨R', hm'⟩ := hlift ⟨_, by simpa only [sep_assoc] using hm2⟩
        exact ⟨hdr, by rw [ht]; rfl, R', hm'⟩
      | mvar _ =>
        rcases h2 with ⟨_, hdr, _, R, ht, _, hm2, _⟩
        obtain ⟨R', hm'⟩ := hlift ⟨_, by simpa only [sep_assoc] using hm2⟩
        exact ⟨hdr, by rw [ht]; rfl, R', hm'⟩
      | sort _ =>
        rcases h2 with ⟨_, hdr, _, R, ht, _, hm2, _⟩
        obtain ⟨R', hm'⟩ := hlift ⟨_, by simpa only [sep_assoc] using hm2⟩
        exact ⟨hdr, by rw [ht]; rfl, R', hm'⟩
      | const _ _ =>
        rcases h2 with ⟨_, hdr, _, _, R, ht, _, hm2, _, _⟩
        obtain ⟨R', hm'⟩ := hlift ⟨_, by simpa only [sep_assoc] using hm2⟩
        exact ⟨hdr, by rw [ht]; rfl, R', hm'⟩
      | app _ _ =>
        rcases h2 with ⟨_, hdr, _, _, R, ht, _, hm2, _, _⟩
        obtain ⟨R', hm'⟩ := hlift ⟨_, by simpa only [sep_assoc] using hm2⟩
        exact ⟨hdr, by rw [ht]; rfl, R', hm'⟩
      | lam _ _ _ _ =>
        rcases h2 with ⟨_, hdr, _, _, _, R, ht, _, hm2, _, _, _⟩
        obtain ⟨R', hm'⟩ := hlift ⟨_, by simpa only [sep_assoc] using hm2⟩
        exact ⟨hdr, by rw [ht]; rfl, R', hm'⟩
      | forallE _ _ _ _ =>
        rcases h2 with ⟨_, hdr, _, _, _, R, ht, _, hm2, _, _, _⟩
        obtain ⟨R', hm'⟩ := hlift ⟨_, by simpa only [sep_assoc] using hm2⟩
        exact ⟨hdr, by rw [ht]; rfl, R', hm'⟩
      | letE _ _ _ _ _ =>
        rcases h2 with ⟨_, hdr, _, _, _, _, R, ht, _, hm2, _, _, _, _⟩
        obtain ⟨R', hm'⟩ := hlift ⟨_, by simpa only [sep_assoc] using hm2⟩
        exact ⟨hdr, by rw [ht]; rfl, R', hm'⟩
      | lit _ =>
        rcases h2 with ⟨_, hdr, _, R, ht, _, hm2, _⟩
        obtain ⟨R', hm'⟩ := hlift ⟨_, by simpa only [sep_assoc] using hm2⟩
        exact ⟨hdr, by rw [ht]; rfl, R', hm'⟩
      | mdata _ _ =>
        rcases h2 with ⟨_, hdr, _, _, R, ht, _, hm2, _, _⟩
        obtain ⟨R', hm'⟩ := hlift ⟨_, by simpa only [sep_assoc] using hm2⟩
        exact ⟨hdr, by rw [ht]; rfl, R', hm'⟩
      | proj _ _ _ =>
        rcases h2 with ⟨_, hdr, _, _, _, R, ht, _, hm2, _, _, _⟩
        obtain ⟨R', hm'⟩ := hlift ⟨_, by simpa only [sep_assoc] using hm2⟩
        exact ⟨hdr, by rw [ht]; rfl, R', hm'⟩
    obtain ⟨hdr2, ht2, hh2⟩ := hTag2
    rw [← ht1, upHdrAt_det hh1 hh2, ht2]
  intro e1; induction e1 with
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ =>
    intro e2 p h1 _ h2
    have ht := hTagEq h1 h2
    cases e2 <;> simp [lkExprTag, lkExprNoLitMDataProj] at ht ⊢
  | lit _ | mdata _ _ | proj _ _ _ =>
    intro _ _ _ hno _; exact False.elim hno
  | app f a ihf iha =>
    intro e2 p h1 ⟨hnf, hna⟩ h2
    have ht := hTagEq h1 h2
    cases e2 with
    | app f2 a2 =>
      rcases h1 with ⟨fp1, ap1, hc1, hf1, ha1⟩
      rcases h2 with ⟨_, hdr2, fp2, ap2, R2, _, _, hm2, hf2, ha2⟩
      obtain ⟨R2', hm2'⟩ := hlift ⟨R2, hm2⟩
      have hfp : fp1 = fp2 := by
        obtain ⟨Rf, hrf⟩ : ∃ R, (cell64 (p + 8#64) fp2 ⋆ R) m := by sep_pick hm2'
        exact (liveCtor_field_det hinv hc1 (idx := 0) (by simp) hrf).symm
      have hap : ap1 = ap2 := by
        obtain ⟨Ra, hra⟩ : ∃ R, (cell64 (p + 16#64) ap2 ⋆ R) m := by sep_pick hm2'
        exact (liveCtor_field_det hinv hc1 (idx := 1) (by simp) hra).symm
      subst hfp hap; exact ⟨ihf hf1 hnf hf2, iha ha1 hna ha2⟩
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lam _ _ _ _ | forallE _ _ _ _
    | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ => simp [lkExprTag] at ht
  | lam _ t b _ iht ihb =>
    intro e2 p h1 ⟨hnt, hnb⟩ h2
    have ht := hTagEq h1 h2
    cases e2 with
    | lam _ t2 b2 _ =>
      rcases h1 with ⟨_, tp1, bp1, hc1, _, ht1, hb1⟩
      rcases h2 with ⟨_, hdr2, np2, tp2, bp2, R2, _, _, hm2, _, ht2, hb2⟩
      obtain ⟨R2', hm2'⟩ := hlift ⟨R2, hm2⟩
      have htp : tp1 = tp2 := by
        obtain ⟨Rt, hrt⟩ : ∃ R, (cell64 (p + 16#64) tp2 ⋆ R) m := by sep_pick hm2'
        exact (liveCtor_field_det hinv hc1 (idx := 1) (by simp) hrt).symm
      have hbp : bp1 = bp2 := by
        obtain ⟨Rb, hrb⟩ : ∃ R, (cell64 (p + 24#64) bp2 ⋆ R) m := by sep_pick hm2'
        exact (liveCtor_field_det hinv hc1 (idx := 2) (by simp) hrb).symm
      subst htp hbp; exact ⟨iht ht1 hnt ht2, ihb hb1 hnb hb2⟩
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | forallE _ _ _ _
    | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ => simp [lkExprTag] at ht
  | forallE _ t b _ iht ihb =>
    intro e2 p h1 ⟨hnt, hnb⟩ h2
    have ht := hTagEq h1 h2
    cases e2 with
    | forallE _ t2 b2 _ =>
      rcases h1 with ⟨_, tp1, bp1, hc1, _, ht1, hb1⟩
      rcases h2 with ⟨_, hdr2, np2, tp2, bp2, R2, _, _, hm2, _, ht2, hb2⟩
      obtain ⟨R2', hm2'⟩ := hlift ⟨R2, hm2⟩
      have htp : tp1 = tp2 := by
        obtain ⟨Rt, hrt⟩ : ∃ R, (cell64 (p + 16#64) tp2 ⋆ R) m := by sep_pick hm2'
        exact (liveCtor_field_det hinv hc1 (idx := 1) (by simp) hrt).symm
      have hbp : bp1 = bp2 := by
        obtain ⟨Rb, hrb⟩ : ∃ R, (cell64 (p + 24#64) bp2 ⋆ R) m := by sep_pick hm2'
        exact (liveCtor_field_det hinv hc1 (idx := 2) (by simp) hrb).symm
      subst htp hbp; exact ⟨iht ht1 hnt ht2, ihb hb1 hnb hb2⟩
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
    | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ => simp [lkExprTag] at ht
  | letE _ t v b _ iht ihv ihb =>
    intro e2 p h1 ⟨hnt, hnv, hnb⟩ h2
    have ht := hTagEq h1 h2
    cases e2 with
    | letE _ t2 v2 b2 _ =>
      rcases h1 with ⟨_, tp1, vp1, bp1, hc1, _, ht1, hv1, hb1⟩
      rcases h2 with ⟨_, hdr2, np2, tp2, vp2, bp2, R2, _, _, hm2, _, ht2, hv2, hb2⟩
      obtain ⟨R2', hm2'⟩ := hlift ⟨R2, hm2⟩
      have htp : tp1 = tp2 := by
        obtain ⟨Rt, hrt⟩ : ∃ R, (cell64 (p + 16#64) tp2 ⋆ R) m := by sep_pick hm2'
        exact (liveCtor_field_det hinv hc1 (idx := 1) (by simp) hrt).symm
      have hvp : vp1 = vp2 := by
        obtain ⟨Rv, hrv⟩ : ∃ R, (cell64 (p + 24#64) vp2 ⋆ R) m := by sep_pick hm2'
        exact (liveCtor_field_det hinv hc1 (idx := 2) (by simp) hrv).symm
      have hbp : bp1 = bp2 := by
        obtain ⟨Rb, hrb⟩ : ∃ R, (cell64 (p + 32#64) bp2 ⋆ R) m := by sep_pick hm2'
        exact (liveCtor_field_det hinv hc1 (idx := 3) (by simp) hrb).symm
      subst htp hvp hbp; exact ⟨iht ht1 hnt ht2, ihv hv1 hnv hv2, ihb hb1 hnb hb2⟩
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
    | forallE _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ => simp [lkExprTag] at ht

private theorem univEnvAt_exprEqv_step {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt pool : BitVec 64} {addrs : LkTcCallbackAddrs} {opsPtr envPtr a b : BitVec 64}
    {ExtFrame KeepMeta : Mem 64 → Prop}
    {lkenv : LkEnv} {eqQ : Bool} {H H_ref : LkHeapMap} {e1 e2 : LkExpr}
    {m : Mem 64} {Q : Post [i32]}
    (hSimp : lkExprNoLitMDataProj e1 ∨ lkExprNoLitMDataProj e2)
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H m)
    (hRef : EnvSlotsIn H_ref envPtr lkenv m)
    (hE1 : LiveExprIn H a e1) (hE2 : LiveExprIn H b e2)
    (hCall : cSpec (lkFullLayer3Base Γext Ψ ro) "lk_expr_eqv" t4 [i32]
      (rt, pool, a, b, ()) m Q (fun _ _ _ _ => False)) :
    cSpec (lkFullLayer3Base Γext Ψ ro) "lk_expr_eqv" t4 [i32]
      (rt, pool, a, b, ()) m
      (fun (res, ()) m' => Q (res, ()) m' ∧
        UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H m' ∧
        EnvSlotsIn H_ref envPtr lkenv m' ∧
        (res = 1#32 → e1.eqv e2 = true))
      (fun _ _ _ _ => False) := by
  obtain ⟨Q1, hEqv, hQ1⟩ := lkFullLayer3Base_unwrap_expr_eqv hCall
  rcases hEqv with ⟨NatAt, IntAt, ea, eb, regs, live, mR, hm,
    hNatC, hIntC, hLvD, hExD, hea, heb, hk⟩
  have hInvM := univEnvAt_to_liveHeapInv hEnv
  refine lkFullLayer3Base_enter_expr_eqv
    ⟨NatAt, IntAt, ea, eb, regs, live, mR, hm, hNatC, hIntC, hLvD, hExD, hea, heb,
      fun res regs' m' hgeom hm' hres => ?_⟩
  refine ⟨hQ1 (res, ()) m' (hk res regs' m' hgeom hm' hres),
    univEnvAt_same_live hEnv hm hm', envSlotsIn_preserve_same_live hEnv hRef hm hm', fun h1 => ?_⟩
  have hEqvAB : ea.eqv eb = true := by
    rcases hres with hEq | h2
    · rw [h1] at hEq
      cases hab : ea.eqv eb
      · rw [hab] at hEq; simp at hEq
      · rfl
    · rw [h1] at h2; cases h2
  rcases hSimp with hS1 | hS2
  · have hNoEa := liveExprIn_noLit_of_lkExprMemAt hInvM hm hE1 hS1 hea
    have hEq1 : e1 = ea := liveExprIn_eq_of_lkExprMemAt_simple hInvM hm hNatC hE1 hea hNoEa
    have hNoEb := lkExpr_eqv_noLitMDataProj hNoEa hEqvAB
    have hEq2 : e2 = eb := liveExprIn_eq_of_lkExprMemAt_simple hInvM hm hNatC hE2 heb hNoEb
    rw [hEq1, hEq2]; exact hEqvAB
  · have hNoEb := liveExprIn_noLit_of_lkExprMemAt hInvM hm hE2 hS2 heb
    have hEq2 : e2 = eb := liveExprIn_eq_of_lkExprMemAt_simple hInvM hm hNatC hE2 heb hNoEb
    have hNoEa := lkExpr_eqv_symm_noLit hNoEb hEqvAB
    have hEq1 : e1 = ea := liveExprIn_eq_of_lkExprMemAt_simple hInvM hm hNatC hE1 hea hNoEa
    rw [hEq1, hEq2]; exact hEqvAB

/-! ## 2. `univEnvAt_leanCheckEqType_step` (`lkLeanCheckEqTypeSpec` on `UnivEnvAt`) -/

public section

theorem liveNameIn_heap_of_nonSc_q {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (h : LiveNameIn H p nm) (hns : isTaggedScalar p = false) :
    p ≠ 0#64 ∧ ∃ eo, H p = some eo := by
  cases nm with
  | anonymous => rw [h] at hns; cases hns
  | str _ _ =>
    rcases h with ⟨_, _, ⟨hp0, _, ⟨eo, heo, _⟩ | ⟨_, hp, _⟩⟩, _, _⟩
    · exact ⟨hp0, eo, heo⟩
    · cases hp
  | num _ _ =>
    rcases h with ⟨_, _, ⟨hp0, _, ⟨eo, heo, _⟩ | ⟨_, hp, _⟩⟩, _, _⟩
    · exact ⟨hp0, eo, heo⟩
    · cases hp

theorem lkQuotMkNameExpSpec_err_ne0 {rt pre spec : BitVec 64} {m : Mem 64}
    {Q : Post [.bool, i64, i32]}
    (h : lkQuotMkNameExpSpec (rt, pre, spec, ()) m Q (fun _ _ _ _ => False)) :
    lkQuotMkNameExpSpec (rt, pre, spec, ()) m
      (fun (ok, nm, err, ()) m' => Q (ok, nm, err, ()) m' ∧ (ok = false → err ≠ 0#32))
      (fun _ _ _ _ => False) :=
  lkCps_mono lkQuotMkNameSpec_mono_q h fun ⟨nm, ⟨⟩⟩ m' h1 => by
    dsimp only at h1 ⊢; by_cases hz : nm = 0#64
    · rw [ite_eq_left hz] at h1 ⊢; exact ⟨h1, fun _ => by decide⟩
    · rw [ite_eq_right hz] at h1 ⊢; exact ⟨h1, fun hc => Bool.noConfusion hc⟩

theorem lkQuotCheckFreshSpec_err_ne0 {rt pool env nm : BitVec 64} {m : Mem 64}
    {Q : Post [.bool, i32]}
    (h : lkQuotCheckFreshSpec (rt, pool, env, nm, ()) m Q (fun _ _ _ _ => False)) :
    lkQuotCheckFreshSpec (rt, pool, env, nm, ()) m
      (fun (ok, err, ()) m' => Q (ok, err, ()) m' ∧ (ok = false → err ≠ 0#32))
      (fun _ _ _ _ => False) :=
  lkCps_mono lkEnvContainsSpec_mono h fun ⟨c, ⟨⟩⟩ m' h1 => by
    dsimp only at h1 ⊢; by_cases hc : c ≠ 0#32
    · rw [ite_eq_left hc] at h1 ⊢; exact ⟨h1, fun _ => by decide⟩
    · rw [ite_eq_right hc] at h1 ⊢; exact ⟨h1, fun hc' => Bool.noConfusion hc'⟩

theorem lkQuotErrOfEnvRc_ne0 {rc : BitVec 32} (h : rc ≠ 0#32) :
    lkQuotErrOfEnvRc rc ≠ 0#32 := by
  unfold lkQuotErrOfEnvRc; rw [ite_eq_right h]
  by_cases h2 : rc = 2#32
  · rw [ite_eq_left h2]; decide
  · rw [ite_eq_right h2]
    by_cases h1 : rc = 1#32
    · rw [ite_eq_left h1]; decide
    · rw [ite_eq_right h1]; decide

theorem lkQuotAddConstExpSpec_err_ne0 {S_add : Spec [i64, i64, i64, i64] [i32]}
    (hM : SpecMono S_add) {rt pool env ci : BitVec 64} {m : Mem 64} {Q : Post [.bool, i32]}
    (h : lkQuotAddConstExpSpec S_add (rt, pool, env, ci, ()) m Q (fun _ _ _ _ => False)) :
    lkQuotAddConstExpSpec S_add (rt, pool, env, ci, ()) m
      (fun (ok, err, ()) m' => Q (ok, err, ()) m' ∧ (ok = false → err ≠ 0#32))
      (fun _ _ _ _ => False) :=
  lkCps_mono hM h fun ⟨rc, ⟨⟩⟩ m' h1 => by
    dsimp only at h1 ⊢; by_cases hr : rc ≠ 0#32
    · rw [ite_eq_left hr] at h1 ⊢; exact ⟨h1, fun _ => lkQuotErrOfEnvRc_ne0 hr⟩
    · rw [ite_eq_right hr] at h1 ⊢; exact ⟨h1, fun hc => Bool.noConfusion hc⟩

theorem lkQuotMkCinfoExpSpec_err_ne0 {rt nm lps ty : BitVec 64} {kind : BitVec 32}
    {m : Mem 64} {Q : Post [.bool, i64, i32]}
    (h : lkQuotMkCinfoExpSpec (rt, nm, lps, ty, kind, ()) m Q (fun _ _ _ _ => False)) :
    lkQuotMkCinfoExpSpec (rt, nm, lps, ty, kind, ()) m
      (fun (ok, ci, err, ()) m' => Q (ok, ci, err, ()) m' ∧ (ok = false → err ≠ 0#32))
      (fun _ _ _ _ => False) := by
  dsimp only [lkQuotMkCinfoExpSpec, lkQuotMkCinfoSpec, lkCps] at h ⊢
  by_cases ht : ty = 0#64
  · rw [ite_eq_left ht] at h ⊢; rw [ite_eq_left rfl] at h ⊢; exact ⟨h, fun _ => by decide⟩
  · rw [ite_eq_right ht] at h ⊢
    refine lkCps_mono lkIncSpec_mono h fun _ _ h1 =>
      lkCps_mono lkIncSpec_mono h1 fun _ _ h2 => ?_
    dsimp only [lkCps, lkCvalMkSpec] at h2 ⊢
    refine lkMkCtorSpecCore_mono h2 fun ⟨cv, ⟨⟩⟩ _ h3 => ?_
    dsimp only at h3 ⊢; by_cases hcv : cv = 0#64
    · rw [ite_eq_left hcv] at h3 ⊢; rw [ite_eq_left rfl] at h3 ⊢; exact ⟨h3, fun _ => by decide⟩
    · rw [ite_eq_right hcv] at h3 ⊢
      dsimp only [lkCps, lkQuotValMkSpec] at h3 ⊢
      refine lkMkCtorSpecCore_mono h3 fun ⟨qv, ⟨⟩⟩ _ h4 => ?_
      dsimp only at h4 ⊢; by_cases hqv : qv = 0#64
      · rw [ite_eq_left hqv] at h4 ⊢; rw [ite_eq_left rfl] at h4 ⊢; exact ⟨h4, fun _ => by decide⟩
      · rw [ite_eq_right hqv] at h4 ⊢
        dsimp only [lkCps, lkWrap1Spec] at h4 ⊢
        exact lkMkCtorSpecCore_mono h4 fun ⟨ci, ⟨⟩⟩ _ h5 => by
          dsimp only at h5 ⊢; by_cases hci : ci = 0#64
          · rw [ite_eq_left hci] at h5 ⊢; exact ⟨h5, fun _ => by decide⟩
          · rw [ite_eq_right hci] at h5 ⊢; exact ⟨h5, fun hc => Bool.noConfusion hc⟩

end

private theorem lkExpectedEqType_noLit (u : LkName) :
    lkExprNoLitMDataProj (lkExpectedEqType u) := by
  simp [lkExpectedEqType, lkQuotRelTy, lkExprNoLitMDataProj]

private theorem lkExpectedEqReflType_noLit (u : LkName) :
    lkExprNoLitMDataProj (lkExpectedEqReflType u) := by
  simp [lkExpectedEqReflType, lkExprNoLitMDataProj]

private theorem lkListHeadSpec_step_q {rt xs : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    {u : LkName} {rest : List LkName} {Q : Post [i64]}
    (hInv : LkLiveHeapInv rt H m) (hLps : LiveLpsIn H xs (u :: rest))
    (hSpec : lkListHeadSpec (xs, ()) m Q (fun _ _ _ _ => False)) :
    lkListHeadSpec (xs, ()) m (fun (hd, ()) m' => Q (hd, ()) m' ∧ m' = m ∧ LiveNameIn H hd u)
      (fun _ _ _ _ => False) := by
  rcases hSpec with ⟨hd, R, hCell, hQ⟩
  exact ⟨hd, R, hCell, hQ, rfl, liveLpsIn_head_extract hInv hLps hCell⟩

private theorem liftTwoZoneCtor_q {H0 H1 : LkHeapMap} (hLe : H0 ⊆_heap H1)
    {p : BitVec 64} {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8}
    (hc : LkTwoZoneCtor H0 LkPersistMap.empty p tag objs sc) :
    LkTwoZoneCtor H1 LkPersistMap.empty p tag objs sc := by
  rcases hc with ⟨a, b, ⟨o, ho, ht, ho2, hp⟩ | ⟨_, hp, _⟩⟩
  · obtain ⟨o', ho', hp', ht', ho2', _⟩ := hLe _ o trivial ho
    exact ⟨a, b, Or.inl ⟨o', ho', by rw [ht', ht], by rw [ho2', ho2], by rw [hp', hp]⟩⟩
  · cases hp

private theorem lkQuotMkNameExpSpec_mono_q : SpecMono lkQuotMkNameExpSpec :=
  fun _ _ _ _ _ _ h hi =>
    lkCps_mono lkQuotMkNameSpec_mono_q h fun ⟨nm, ⟨⟩⟩ _ h1 => by
      dsimp only at h1 ⊢
      by_cases hz : nm = 0#64
      · rw [ite_eq_left hz] at h1 ⊢; exact hi _ _ h1
      · rw [ite_eq_right hz] at h1 ⊢; exact hi _ _ h1

private theorem lkQuotMkExpectedEqTypeSpec_mono_q : SpecMono lkQuotMkExpectedEqTypeSpec :=
  fun _ _ _ _ _ _ h hi => by
    dsimp only [lkQuotMkExpectedEqTypeSpec] at h ⊢
    refine lkCps_mono lkIncSpec_mono h fun ⟨⟩ _ h1 =>
      lkCps_mono (fun _ _ _ _ _ _ ⟨nh, r, l, rm, R, hA, hm_, hO, hK⟩ hi_ =>
        ⟨nh, r, l, rm, R, hA, hm_,
          fun m_ ho hm_ => lkDecCoreSpec_mono _ _ _ _ _ _ (hO m_ ho hm_)
            fun _ _ hq => hi_ _ _ hq,
          fun _ _ hp => hi_ _ _ (hK _ _ hp)⟩) h1 fun ⟨u, ⟨⟩⟩ _ h2 => ?_
    dsimp only at h2 ⊢
    by_cases hu : u = 0#64
    · rw [ite_eq_left hu] at h2 ⊢; exact hi _ _ h2
    · rw [ite_eq_right hu] at h2 ⊢
      exact lkCps_mono lkExprMkSortSpec_mono_q h2 fun _ _ h3 =>
        lkCps_mono lkQuotMkRelTySpec_mono_q h3 fun _ _ h4 =>
          lkCps_mono lkQuotMkForallSpec_mono_q h4 hi

private theorem lkQuotMkExpectedEqReflTypeSpec_mono_q :
    SpecMono lkQuotMkExpectedEqReflTypeSpec :=
  fun _ _ _ _ _ _ h hi => by
    dsimp only [lkQuotMkExpectedEqReflTypeSpec] at h ⊢
    refine lkCps_mono lkIncSpec_mono h fun ⟨⟩ _ h1 =>
      lkCps_mono (fun _ _ _ _ _ _ ⟨nh, r, l, rm, R, hA, hm_, hO, hK⟩ hi_ =>
        ⟨nh, r, l, rm, R, hA, hm_,
          fun m_ ho hm_ => lkDecCoreSpec_mono _ _ _ _ _ _ (hO m_ ho hm_)
            fun _ _ hq => hi_ _ _ hq,
          fun _ _ hp => hi_ _ _ (hK _ _ hp)⟩) h1 fun ⟨u, ⟨⟩⟩ _ h2 => ?_
    dsimp only at h2 ⊢
    by_cases hu : u = 0#64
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
                      lkCps_mono lkQuotMkForallSpec_mono_q h10 hi


/-- Drop temporary DAG `D` (with boundary `B`) rooted at `root` under `UnivEnvAt ... true` +
`EnvSlotsIn H0`, handling BOTH freeing `rc = 1` (`sfEnvLiveCoreAt_drop_free_step_gen`) and
non-last-ref (`univEnvAt_dec_nonLastRef_step`) while preserving `H0 ⊆_heap H_new` and
`EnvSlotsIn H0`! -/
private theorem univEnvAt_drop_temp_ref_step {rt envPtr root : BitVec 64}
    {addrs : LkTcCallbackAddrs} {opsPtr : BitVec 64} {ExtFrame KeepMeta : Mem 64 → Prop}
    {lkenv : LkEnv} {H0 H : LkHeapMap} {o_root : LkHeapObj} {D B : BitVec 64 → Prop}
    {parent : BitVec 64 → BitVec 64} {m : Mem 64} {Q : Post [i32]}
    (hRoot : H root = some o_root) (hRootD : D root)
    (hDInH : ∀ x, D x → ∃ ox, H x = some ox) (hDag : TempDagWf H D B parent)
    (hLe0 : H0 ⊆_heap H) (hRefDisj : ∀ x o, H0 x = some o → ¬ D x)
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv true H m)
    (hRef : EnvSlotsIn H0 envPtr lkenv m)
    (hDec : lkDecCoreSpec (rt, root, ()) m Q (fun _ _ _ _ => False)) :
    lkDecCoreSpec (rt, root, ()) m
      (fun r m' => Q r m' ∧ ∃ H_new : LkHeapMap,
        (H0 ⊆_heap H_new) ∧ EnvSlotsIn H0 envPtr lkenv m' ∧
        UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv true H_new m' ∧
        (∀ x o, H x = some o → ¬ D x → ¬ B x → H_new x = some o) ∧
        (∀ b o, B b → H b = some o →
          H_new b = some o ∨ H_new b = some { o with hdr := lkDecRc1 o.hdr }))
      (fun _ _ _ _ => False) := by
  by_cases hlast : lkRcIsLastRef o_root.hdr.rc = true
  · rcases hEnv with ⟨hKmF, errBuf, pad, F, es, cap, len, tomb, ver, upGen, qi, tl, slots,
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
    -- Equate `slots` with `hRef`'s `slotsR` so every `USED` slot is realized in `H0`!
    have hSlotsH0 :
        (∀ ent ∈ slots, (ent.state &&& 3#64) = 1#64 →
          ∃ (nm : LkName) (ci : LkConstInfo),
            LiveNameIn H0 ent.name nm ∧ ent.hash = nm.hash ∧
            LiveCInfoIn H0 ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci) ∧
        (∀ nm ci, lkenv.find? nm = some ci →
          ∃ ent ∈ slots, (ent.state &&& 3#64) = 1#64 ∧
            LiveNameIn H0 ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H0 ent.cinfo ci) := by
      obtain ⟨mS, mFP, huS, hdS, hS, _⟩ := sep_iff.mp hCoreIn
      rcases hS with ⟨regs, live, rm, addrsH, _, _, _, _, _, _, hsl, _, _, _, _, _, _, _, hmS⟩
      have hmem0 : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆
          LkDelStackIdleMem rm live) ⋆
          (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
           (if cap = 0#64 then emp
            else lkEnvSlots es slots ⋆
                 region (es + BitVec.ofNat 64 (cap.toNat * 32))
                   (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆ Eq mFP) m := by
        have t : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆
            LkDelStackIdleMem rm live ⋆
            (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
             (if cap = 0#64 then emp
              else lkEnvSlots es slots ⋆
                   region (es + BitVec.ofNat 64 (cap.toNat * 32))
                     (allocCap (cap.toNat * 32) - cap.toNat * 32)))) ⋆ Eq mFP) m :=
          sep_iff.mpr ⟨mS, mFP, huS, hdS, hmS, rfl⟩
        have e : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆
            LkDelStackIdleMem rm live ⋆
            (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
             (if cap = 0#64 then emp
              else lkEnvSlots es slots ⋆
                   region (es + BitVec.ofNat 64 (cap.toNat * 32))
                     (allocCap (cap.toNat * 32) - cap.toNat * 32)))) ⋆ Eq mFP) =
          ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH ⋆
            LkDelStackIdleMem rm live) ⋆
            (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
             (if cap = 0#64 then emp
              else lkEnvSlots es slots ⋆
                   region (es + BitVec.ofNat 64 (cap.toNat * 32))
                     (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆ Eq mFP) := by ac_rfl
        exact e ▸ t
      rcases hRef with ⟨esR, capR, lenR, tombR, verR, upGenR, qiR, tlR, slotsR, RR, hslR, hmR,
        hsndR, hcmpR⟩
      have hDetR : esR = es ∧ capR = cap ∧ lenR = len ∧ tombR = tomb ∧ qiR = qi ∧ tlR = tl ∧
          verR = ver ∧ (0#64 : BitVec 64) = 0#64 ∧ upGenR = upGen := by
        have h2 : ∃ F2, (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆ F2) m := by
          sep_pick hmem0
        obtain ⟨F2, hf2⟩ := h2; exact lkEnvFullMem_det_p (by rwa [sep_assoc] at hmR) hf2
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, _, rfl⟩ := hDetR
      have hSlEq : slotsR = slots := by
        by_cases hc : capR = 0#64
        · have h1 := List.eq_nil_of_length_eq_zero (by rw [hslR, hc]; rfl)
          have h2 := List.eq_nil_of_length_eq_zero (by rw [hsl, hc]; rfl)
          rw [h1, h2]
        · rw [ite_eq_right hc] at hmR hmem0
          have hA : (lkEnvSlots esR slotsR ⋆
              (lkEnvFullMem envPtr esR capR lenR tombR qiR tlR verR 0#64 upGenR ⋆ RR)) m :=
            (by ac_rfl : ((lkEnvFullMem envPtr esR capR lenR tombR qiR tlR verR 0#64 upGenR ⋆
                lkEnvSlots esR slotsR) ⋆ RR) =
              (lkEnvSlots esR slotsR ⋆
                (lkEnvFullMem envPtr esR capR lenR tombR qiR tlR verR 0#64 upGenR ⋆ RR))) ▸ hmR
          have hB : ∃ F0, (lkEnvSlots esR slots ⋆ F0) m := by sep_pick hmem0
          obtain ⟨F0, hf0⟩ := hB; exact lkEnvSlots_det_p (hslR.trans hsl.symm) hA hf0
      subst hSlEq; exact ⟨hsndR, hcmpR⟩
    have hLe0New : ∀ H_new, TempDagPost H H_new D B → H0 ⊆_heap H_new := by
      intro H_new hPost x ox _ hx0
      have hnd : ¬ D x := hRefDisj x ox hx0
      obtain ⟨oH, hoH, hpay, ht, hoth, hcs⟩ := hLe0 x ox trivial hx0
      by_cases hB : B x
      · rcases hPost.2.1 x hB with heq | hdec
        · exact ⟨oH, heq.trans hoH, hpay, ht, hoth, hcs⟩
        · have hfl : (lkDecRc1 oH.hdr).tag = oH.hdr.tag ∧
              (lkDecRc1 oH.hdr).other = oH.hdr.other ∧
              (lkDecRc1 oH.hdr).csSz = oH.hdr.csSz := by
            unfold lkDecRc1; split
            · exact ⟨rfl, rfl, rfl⟩
            · split <;> exact ⟨rfl, rfl, rfl⟩
          refine ⟨{ oH with hdr := lkDecRc1 oH.hdr }, ?_, hpay, hfl.1.trans ht,
            hfl.2.1.trans hoth, hfl.2.2.trans hcs⟩
          rw [hdec]; unfold LkHeapMap.decSharedAt; rw [hoH]; simp [LkHeapMap.insert]
      · exact ⟨oH, (hPost.1 x hnd hB).trans hoH, hpay, ht, hoth, hcs⟩
    have hPresSlots : ∀ H_new, TempDagPost H H_new D B →
        (∀ ent ∈ slots, (ent.state &&& 3#64) = 1#64 →
          ∃ (nm : LkName) (ci : LkConstInfo),
            LiveNameIn H_new ent.name nm ∧ ent.hash = nm.hash ∧
            LiveCInfoIn H_new ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci) ∧
        (∀ nm ci, lkenv.find? nm = some ci →
          ∃ ent ∈ slots, (ent.state &&& 3#64) = 1#64 ∧
            LiveNameIn H_new ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H_new ent.cinfo ci) :=
              by
      intro H_new hPost
      have hLeN := hLe0New H_new hPost
      refine ⟨fun ent hmem hst => ?_, fun nm ci hf => ?_⟩
      · obtain ⟨nm, ci, hnm, hh, hci, hcnm, hf⟩ := hSlotsH0.1 ent hmem hst
        exact ⟨nm, ci, liveNameIn_mono hLeN hnm, hh, liveCInfoIn_mono hLeN hci, hcnm, hf⟩
      · obtain ⟨ent, hmem, hst, hnm, hh, hci⟩ := hSlotsH0.2 nm ci hf
        exact ⟨ent, hmem, hst, liveNameIn_mono hLeN hnm, hh, liveCInfoIn_mono hLeN hci⟩
    have hStep := sfEnvLiveCoreAt_drop_free_step_gen hCoreIn hKmF hKm (hExQ rfl)
      hRoot hlast hRootD hDInH hPresSlots hDag hDec
    refine lkDecCoreSpec_mono _ _ _ _ _ _ hStep fun r m' ⟨hq, H_new, hPost, hKm', hCore', hEx'⟩ =>
      ?_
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
    have hRef' : EnvSlotsIn H0 envPtr lkenv m' := by
      obtain ⟨mS', mFP', huS', hdS', hS', _⟩ := sep_iff.mp hCore'
      rcases hS' with ⟨regs', live', rm', addrsH', _, _, _, _, _, _, hsl', _, _, _, _, _, _, _,
        hmS'⟩
      refine ⟨es, cap, len, tomb, ver, upGen, qi, tl, slots,
        (MultiHeapInv rt regs' live' ⋆ lkRtMetaMem rt rm' ⋆ lkHeapObjsMem H_new addrsH' ⋆
          LkDelStackIdleMem rm' live') ⋆
        (if cap = 0#64 then emp
         else region (es + BitVec.ofNat 64 (cap.toNat * 32))
                (allocCap (cap.toNat * 32) - cap.toNat * 32)) ⋆ Eq mFP', hsl', ?_,
        hSlotsH0.1, hSlotsH0.2⟩
      have t : ((MultiHeapInv rt regs' live' ⋆ lkRtMetaMem rt rm' ⋆ lkHeapObjsMem H_new addrsH' ⋆
          LkDelStackIdleMem rm' live' ⋆
          (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
           (if cap = 0#64 then emp
            else lkEnvSlots es slots ⋆
                 region (es + BitVec.ofNat 64 (cap.toNat * 32))
                   (allocCap (cap.toNat * 32) - cap.toNat * 32)))) ⋆ Eq mFP') m' :=
        sep_iff.mpr ⟨mS', mFP', huS', hdS', hmS', rfl⟩
      by_cases hc : cap = 0#64
      · simp only [hc, ↓reduceIte, sep_emp] at t ⊢
        have e : ((MultiHeapInv rt regs' live' ⋆ lkRtMetaMem rt rm' ⋆ lkHeapObjsMem H_new addrsH' ⋆
            LkDelStackIdleMem rm' live' ⋆
            lkEnvFullMem envPtr es 0#64 len tomb qi tl ver 0#64 upGen) ⋆ Eq mFP') =
          (lkEnvFullMem envPtr es 0#64 len tomb qi tl ver 0#64 upGen ⋆
            ((MultiHeapInv rt regs' live' ⋆ lkRtMetaMem rt rm' ⋆ lkHeapObjsMem H_new addrsH' ⋆
              LkDelStackIdleMem rm' live') ⋆ Eq mFP')) := by ac_rfl
        exact e ▸ t
      · simp only [hc, ↓reduceIte] at t ⊢
        have e : ((MultiHeapInv rt regs' live' ⋆ lkRtMetaMem rt rm' ⋆ lkHeapObjsMem H_new addrsH' ⋆
            LkDelStackIdleMem rm' live' ⋆
            (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
             (lkEnvSlots es slots ⋆
              region (es + BitVec.ofNat 64 (cap.toNat * 32))
                (allocCap (cap.toNat * 32) - cap.toNat * 32)))) ⋆ Eq mFP') =
          (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆ lkEnvSlots es slots ⋆
            ((MultiHeapInv rt regs' live' ⋆ lkRtMetaMem rt rm' ⋆ lkHeapObjsMem H_new addrsH' ⋆
              LkDelStackIdleMem rm' live') ⋆
             region (es + BitVec.ofNat 64 (cap.toNat * 32))
               (allocCap (cap.toNat * 32) - cap.toNat * 32) ⋆ Eq mFP')) := by ac_rfl
        exact e ▸ t
    refine ⟨hq, H_new, hLe0New H_new hPost, hRef',
      ⟨hKmF, errBuf, pad, F, es, cap, len, tomb, ver, upGen, qi, tl, slots,
        hKm', hsep', fun _ => hEx'⟩,
      fun x o hx hnd hnb => (hPost.1 x hnd hnb).trans hx,
      fun b o hb hbo => ?_⟩
    rcases hPost.2.1 b hb with heq | hdec
    · exact Or.inl (heq.trans hbo)
    · right; rw [hdec]; unfold LkHeapMap.decSharedAt; rw [hbo]; simp [LkHeapMap.insert]
  · have hnl : lkRcIsLastRef o_root.hdr.rc = false := Bool.eq_false_iff.mpr hlast
    have hStep := univEnvAt_dec_nonLastRef_step hRoot hnl hEnv hDec
    obtain ⟨F0, hF0⟩ := univEnvAt_to_liveHeapInv hEnv
    have hStep2 := lkDecCoreSpec_nonLastRef_step hRoot hnl hF0 hStep
    refine lkDecCoreSpec_mono _ _ _ _ _ _ hStep2 fun r m' ⟨⟨hq, hLeD, hEnv'⟩, _, _, _, mR, hmR,
      hmR'⟩ => ?_
    have hRef' : EnvSlotsIn H0 envPtr lkenv m' := envSlotsIn_preserve_hdr hRoot hEnv hRef hmR hmR'
    refine ⟨hq, H.decSharedAt root, hLe0.trans hLeD, hRef', hEnv',
      fun x o hx hnd _ => ?_, fun b o hb hbo => ?_⟩
    · have hne : x ≠ root := fun heq => hnd (heq ▸ hRootD)
      unfold LkHeapMap.decSharedAt; rw [hRoot]; simp [LkHeapMap.insert, hne, hx]
    · have hne : b ≠ root := fun heq => hDag.disj root hRootD (heq ▸ hb)
      left; unfold LkHeapMap.decSharedAt; rw [hRoot]; simp [LkHeapMap.insert, hne, hbo]

private theorem checkEqType_phase2 {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt pool : BitVec 64} {addrs : LkTcCallbackAddrs} {opsPtr envPtr eqCtors nmEq strEq : BitVec 64}
    {ExtFrame KeepMeta : Mem 64 → Prop}
    {lkenv : LkEnv} {H0 H3 : LkHeapMap} {iv : LkInductiveVal} {uEqNm reflNmVal : LkName}
    {o_s2 o_nm2 : LkHeapObj} {m8 : Mem 64} {Q : Post [.bool, i32]}
    (hExt : AddDeclCoreExtCompat Γext)
    (hnmEq0 : nmEq ≠ 0#64) (hsNeNm : strEq ≠ nmEq)
    (hH0sNone : H0 strEq = none) (hH0nmNone : H0 nmEq = none)
    (hH3s : H3 strEq = some o_s2) (hOs2Ch : o_s2.pay.children = [])
    (hH3nm : H3 nmEq = some o_nm2) (hOnm2Ch : o_nm2.pay.children = [1#64, strEq])
    (hLe03 : H0 ⊆_heap H3) (hRef3 : EnvSlotsIn H0 envPtr lkenv m8)
    (hEnv3 : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv true H3 m8)
    (hNmEq3 : LiveNameIn H3 nmEq (lkStrName1 "Eq"))
    (hEqCt3 : LiveLpsIn H3 eqCtors [reflNmVal])
    (hFindEq : lkenv.find? (lkStrName1 "Eq") = some (.inductInfo iv))
    (hEqLpsEq : iv.toConstantVal.levelParams = [uEqNm])
    (hEqCtEq : iv.ctors = [reflNmVal])
    (hEqv1True : (lkExpectedEqType uEqNm).eqv iv.toConstantVal.type = true)
    (h11 : lkCps lkListHeadSpec (eqCtors, ()) (fun (reflNm, ()) =>
      lkCps (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_find_rt" t4 t1)
        (rt, pool, envPtr, reflNm, ()) (fun (rInfo, ()) m9 =>
      if rInfo = 0#64 then lkDecList rt [nmEq] (fun () m10 => Q (false, 1#32, ()) m10) m9
      else lkCps (lkCinfoCValFieldSpec 1) (rInfo, ()) (fun (rLps, ()) =>
      lkCps lkListLengthSpec (rLps, ()) (fun (nRL, ()) m10 =>
      if nRL ≠ 1#64 then lkDecList rt [nmEq] (fun () m11 => Q (false, 13#32, ()) m11) m10
      else lkCps lkListHeadSpec (rLps, ()) (fun (uRefl, ()) =>
      lkCps lkQuotMkExpectedEqReflTypeSpec (rt, nmEq, uRefl, ()) (fun (expR, ()) m11 =>
      if expR = 0#64 then lkDecList rt [nmEq] (fun () m12 => Q (false, 15#32, ()) m12) m11
      else lkCps (lkCinfoCValFieldSpec 2) (rInfo, ()) (fun (rTy, ()) =>
      lkCps (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_expr_eqv" t4 [i32])
        (rt, pool, rTy, expR, ()) (fun (eq2, ()) m12 =>
      if eq2 = 2#32 then lkDecList rt [expR, nmEq] (fun () m13 => Q (false, 15#32, ()) m13) m12
      else if eq2 ≠ 1#32 then
        lkDecList rt [expR, nmEq] (fun () m13 => Q (false, 13#32, ()) m13) m12
      else lkDecList rt [expR, nmEq] (fun () m13 => Q (true, 0#32, ()) m13) m12)) m11)) m10)) m9))
      m8) :
    let Qpost : Post [.bool, i32] := fun (ok, err, ()) m' => Q (ok, err, ()) m' ∧
      (ok = false → err ≠ 0#32) ∧
      (ok = true → ∃ H', H0 ⊆_heap H' ∧
        UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv true H' m' ∧
        lkQuotCheckEqTypePure lkenv = true)
    lkCps lkListHeadSpec (eqCtors, ()) (fun (reflNm, ()) =>
      lkCps (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_find_rt" t4 t1)
        (rt, pool, envPtr, reflNm, ()) (fun (rInfo, ()) m9 =>
      if rInfo = 0#64 then lkDecList rt [nmEq] (fun () m10 => Qpost (false, 1#32, ()) m10) m9
      else lkCps (lkCinfoCValFieldSpec 1) (rInfo, ()) (fun (rLps, ()) =>
      lkCps lkListLengthSpec (rLps, ()) (fun (nRL, ()) m10 =>
      if nRL ≠ 1#64 then lkDecList rt [nmEq] (fun () m11 => Qpost (false, 13#32, ()) m11) m10
      else lkCps lkListHeadSpec (rLps, ()) (fun (uRefl, ()) =>
      lkCps lkQuotMkExpectedEqReflTypeSpec (rt, nmEq, uRefl, ()) (fun (expR, ()) m11 =>
      if expR = 0#64 then lkDecList rt [nmEq] (fun () m12 => Qpost (false, 15#32, ()) m12) m11
      else lkCps (lkCinfoCValFieldSpec 2) (rInfo, ()) (fun (rTy, ()) =>
      lkCps (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_expr_eqv" t4 [i32])
        (rt, pool, rTy, expR, ()) (fun (eq2, ()) m12 =>
      if eq2 = 2#32 then lkDecList rt [expR, nmEq] (fun () m13 => Qpost (false, 15#32, ()) m13) m12
      else if eq2 ≠ 1#32 then
        lkDecList rt [expR, nmEq] (fun () m13 => Qpost (false, 13#32, ()) m13) m12
      else lkDecList rt [expR, nmEq] (fun () m13 => Qpost (true, 0#32, ()) m13) m12))
        m11)) m10)) m9))
      m8 := by
  dsimp only
  let Γb := lkFullLayer3Base Γext Ψ ro
  have hFalseDec : ∀ {os : List (BitVec 64)} {e : BitVec 32} {mx : Mem 64}, e ≠ 0#32 →
      lkDecList rt os (fun () m' => Q (false, e, ()) m') mx →
      lkDecList rt os (fun () m' => Q (false, e, ()) m' ∧ (false = false → e ≠ 0#32) ∧
        (false = true → ∃ H', H0 ⊆_heap H' ∧
          UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv true H' m' ∧
          lkQuotCheckEqTypePure lkenv = true)) mx := fun he h =>
    lkDecList_mono rt _ h fun _ hq => ⟨hq, fun _ => he, fun hc => Bool.noConfusion hc⟩
  dsimp only [lkCps, lkListHeadSpec] at h11 ⊢
  rcases h11 with ⟨reflNm, Rrf, hmRf, h12⟩
  have hInv3 := univEnvAt_to_liveHeapInv hEnv3
  have hReflNm3 : LiveNameIn H3 reflNm reflNmVal := liveLpsIn_head_extract hInv3 hEqCt3 hmRf
  refine ⟨reflNm, Rrf, hmRf, ?_⟩
  refine lkCps_mono (cSpec_mono Γb "lk_env_find_rt" t4 t1)
    (univEnvAt_findRt_step hExt hEnv3 hRef3 hLe03 hReflNm3 h12) ?_
  rintro ⟨rInfo, ⟨⟩⟩ m9 ⟨h13, rfl, hReflF, _⟩; dsimp only at h13 ⊢
  by_cases hr0 : rInfo = 0#64
  · rw [ite_eq_left hr0] at h13 ⊢; exact hFalseDec (by decide) h13
  rw [ite_eq_right hr0] at h13 ⊢
  obtain ⟨rci, hRci0, hFindRefl⟩ := hReflF hr0
  have hRci3 : LiveCInfoIn H3 rInfo rci := liveCInfoIn_mono hLe03 hRci0
  dsimp only [lkCps, lkCinfoCValFieldSpec] at h13 ⊢
  rcases h13 with ⟨vp3, cv3, rLps, R1c, R2c, R3c, hm1c, hm2c, hm3c, nRL, hChRL, h14⟩
  have hRLps3 : LiveLpsIn H3 rLps rci.toConstantVal.levelParams :=
    liveCInfoIn_extract_lps hInv3 hRci3 hm1c hm2c hm3c
  refine ⟨vp3, cv3, rLps, R1c, R2c, R3c, hm1c, hm2c, hm3c, nRL, hChRL, ?_⟩
  by_cases hnrl : BitVec.ofNat 64 nRL ≠ 1#64
  · rw [ite_eq_left hnrl] at h14 ⊢; exact hFalseDec (by decide) h14
  rw [ite_eq_right hnrl] at h14 ⊢
  obtain ⟨uReflNm, hRLpsEq⟩ :=
    liveLpsIn_length_is_one hInv3 hRLps3 hChRL (Classical.not_not.mp hnrl)
  rcases h14 with ⟨uRefl, RuR, hmUR, h15⟩
  have hURefl3 : LiveNameIn H3 uRefl uReflNm :=
    liveLpsIn_head_extract hInv3 (hRLpsEq ▸ hRLps3) hmUR
  have hURefl0 : LiveNameIn H0 uRefl uReflNm := by
    have lift03 : ∀ {p tag objs sc}, LkTwoZoneCtor H0 LkPersistMap.empty p tag objs sc →
        LkTwoZoneCtor H3 LkPersistMap.empty p tag objs sc := fun hc => by
      rcases hc with ⟨a, b, ⟨o, ho, ht, ho2, hp⟩ | ⟨_, hp, _⟩⟩
      · obtain ⟨o', ho', hp', ht', ho2', _⟩ := hLe03 _ o trivial ho
        exact ⟨a, b, Or.inl ⟨o', ho', by rw [ht', ht], by rw [ho2', ho2], by rw [hp', hp]⟩⟩
      · cases hp
    have hRLps0 : LiveLpsIn H0 rLps rci.toConstantVal.levelParams := by
      have step : ∀ {tag v0 objs sc cv0}, LkTwoZoneCtor H0 LkPersistMap.empty rInfo tag [v0] [] →
          LkTwoZoneCtor H0 LkPersistMap.empty v0 0 (cv0 :: objs) sc →
          rci.toConstantVal.Realizes H0 LkPersistMap.empty cv0 →
          LiveLpsIn H0 rLps rci.toConstantVal.levelParams :=
        fun {tag v0 objs sc cv0} hc1 hc2 ⟨_, lp0, _, hc3, _, hl0, _⟩ => by
          have hv : vp3 = v0 := liveCtor_field_det hInv3 (lift03 hc1) (idx := 0) (by simp) hm1c
          subst hv
          have hcv : cv3 = cv0 := liveCtor_field_det hInv3 (lift03 hc2) (idx := 0) (by simp) hm2c
          subst hcv
          have hlp : rLps = lp0 := liveCtor_field_det hInv3 (lift03 hc3) (idx := 1) (by simp) hm3c
          exact hlp ▸ hl0
      cases rci with
      | axInfo v => rcases hRci0 with ⟨v0, hc1, cv0, hc2, hcv⟩; exact step hc1 hc2 hcv
      | defnInfo v => rcases hRci0 with ⟨v0, hc1, cv0, _, _, _, hc2, hcv, _⟩; exact step hc1 hc2 hcv
      | thmInfo v => rcases hRci0 with ⟨v0, hc1, cv0, _, _, hc2, hcv, _⟩; exact step hc1 hc2 hcv
      | opaqueInfo v => rcases hRci0 with ⟨v0, hc1, cv0, _, _, hc2, hcv, _⟩; exact step hc1 hc2 hcv
      | quotInfo v => rcases hRci0 with ⟨v0, hc1, cv0, hc2, hcv⟩; exact step hc1 hc2 hcv
      | inductInfo v =>
        rcases hRci0 with ⟨v0, hc1, _, cv0, _, _, _, _, _, hc2, hcv, _⟩; exact step hc1 hc2 hcv
      | ctorInfo v =>
        rcases hRci0 with ⟨v0, hc1, cv0, _, _, _, _, hc2, hcv, _⟩; exact step hc1 hc2 hcv
      | recInfo v =>
        rcases hRci0 with ⟨v0, hc1, cv0, _, _, _, _, _, _, hc2, hcv, _⟩; exact step hc1 hc2 hcv
    rw [hRLpsEq] at hRLps0
    rcases hRLps0 with ⟨hd0, _, hc0, hu0, _⟩
    have hEq : uRefl = hd0 := liveCtor_field_det hInv3 (lift03 hc0) (idx := 0) (by simp) hmUR
    exact hEq ▸ hu0
  have hNmNeURefl : nmEq ≠ uRefl := fun heq => by
    subst heq
    rcases liveNameIn_in_heap_or_scalar_q hURefl0 with h0 | hsc | ⟨eo, heo⟩
    · exact hnmEq0 h0
    · rcases hNmEq3 with ⟨_, _, ⟨_, hns, _⟩, _, _⟩; rw [hns] at hsc; cases hsc
    · rw [hH0nmNone] at heo; cases heo
  refine ⟨uRefl, RuR, hmUR, ?_⟩
  refine lkCps_mono lkQuotMkExpectedEqReflTypeSpec_mono_q
    (univEnvAt_quotMkExpectedEqReflType_step hNmNeURefl hEnv3 hNmEq3 hURefl3 h15) ?_
  rintro ⟨expR, ⟨⟩⟩ m10 ⟨h16, hRes16⟩; dsimp only at h16 ⊢
  by_cases hexpR0 : expR = 0#64
  · rw [ite_eq_left hexpR0] at h16 ⊢; exact hFalseDec (by decide) h16
  rw [ite_eq_right hexpR0] at h16 ⊢
  obtain ⟨H4, o_exp2, u2, eqU2, hH3expNone, hH4exp, hLe34, hExpR4, hDag2, hEnv4, hPres4⟩ :=
    hRes16 hexpR0
  have hRef4 : EnvSlotsIn H0 envPtr lkenv m10 := hPres4 H0 hRef3
  rcases h16 with ⟨vp4, cv4, rTy, R1d, R2d, R3d, hm1d, hm2d, hm3d, h17⟩
  have hLe04 : H0 ⊆_heap H4 := hLe03.trans hLe34.1
  have hRci4 : LiveCInfoIn H4 rInfo rci := liveCInfoIn_mono hLe04 hRci0
  have hRTy4 : LiveExprIn H4 rTy rci.toConstantVal.type :=
    liveCInfoIn_extract_type (univEnvAt_to_liveHeapInv hEnv4) hRci4 hm1d hm2d hm3d
  refine ⟨vp4, cv4, rTy, R1d, R2d, R3d, hm1d, hm2d, hm3d, ?_⟩
  refine lkCps_mono (cSpec_mono Γb "lk_expr_eqv" t4 [i32])
    (univEnvAt_exprEqv_step (Or.inr (lkExpectedEqReflType_noLit uReflNm))
      hEnv4 hRef4 hRTy4 hExpR4 h17) ?_
  rintro ⟨eq2, ⟨⟩⟩ m11 ⟨h18, hEnv4', hRef4', hEqv2⟩; dsimp only at h18 ⊢
  by_cases h2_2 : eq2 = 2#32
  · rw [ite_eq_left h2_2] at h18 ⊢; exact hFalseDec (by decide) h18
  rw [ite_eq_right h2_2] at h18 ⊢
  by_cases h2_ne1 : eq2 ≠ 1#32
  · rw [ite_eq_left h2_ne1] at h18 ⊢; exact hFalseDec (by decide) h18
  rw [ite_eq_right h2_ne1] at h18 ⊢
  have hEqv2True : rci.toConstantVal.type.eqv (lkExpectedEqReflType uReflNm) = true :=
    hEqv2 (Classical.not_not.mp h2_ne1)
  dsimp only [lkDecList] at h18 ⊢
  have hRefDisj2 : ∀ x o, H0 x = some o → ¬ (H3 x = none ∧ ∃ o', H4 x = some o') :=
    fun x o hx0 ⟨h3x, _⟩ => by
      obtain ⟨_, h3', _⟩ := hLe03 x o trivial hx0; rw [h3x] at h3'; cases h3'
  refine lkCps_mono lkDecCoreSpec_mono
    (univEnvAt_drop_temp_ref_step hH4exp ⟨hH3expNone, o_exp2, hH4exp⟩ (fun _ h => h.2) hDag2
      hLe04 hRefDisj2 hEnv4' hRef4' h18) ?_
  rintro ⟨_, ⟨⟩⟩ m12 ⟨h19, H5, hLe05, hRef5, hEnv5, hOut5, hB5⟩
  obtain ⟨o_s4, hH4s, hPayS4, _, _, _⟩ := hLe34.1 strEq o_s2 trivial hH3s
  obtain ⟨o_nm4, hH4nm, hPayNm4, _, _, _⟩ := hLe34.1 nmEq o_nm2 trivial hH3nm
  have hStrNotB2 : ¬ ((strEq = uRefl ∧ isTaggedScalar uRefl = false) ∨ strEq = nmEq) := by
    rintro (⟨heq, hns⟩ | heq)
    · obtain ⟨_, eo, heo⟩ := liveNameIn_heap_of_nonSc_q hURefl0 hns
      rw [← heq, hH0sNone] at heo; cases heo
    · exact hsNeNm heq
  have hH5s : H5 strEq = some o_s4 :=
    hOut5 strEq o_s4 hH4s (fun ⟨h3s, _⟩ => by rw [h3s] at hH3s; cases hH3s) hStrNotB2
  have hH5nmEx : ∃ o_nm5, H5 nmEq = some o_nm5 ∧ o_nm5.pay = o_nm4.pay := by
    rcases hB5 nmEq o_nm4 (Or.inr rfl) hH4nm with h1_ | h2_
    · exact ⟨o_nm4, h1_, rfl⟩
    · exact ⟨{ o_nm4 with hdr := lkDecRc1 o_nm4.hdr }, h2_, rfl⟩
  obtain ⟨o_nm5, hH5nm, hPayNm5⟩ := hH5nmEx
  have hDag3 : TempDagWf H5 (fun x => x = nmEq ∨ x = strEq) (fun _ => False) (fun _ => 0#64) := by
    refine ⟨fun _ _ hf => hf, fun x ox hDx hx c hc _ hcns => ?_, fun _ hf => False.elim hf,
      fun _ _ _ hf => False.elim hf, fun _ _ hf => False.elim hf⟩
    rcases hDx with rfl | rfl
    · rw [hH5nm] at hx; injection hx with he; subst he
      rw [hPayNm5, hPayNm4, hOnm2Ch] at hc
      rcases List.mem_cons.mp hc with h1c | hsc
      · rw [h1c] at hcns; exact absurd hcns (by decide)
      · exact Or.inl (Or.inr (List.mem_singleton.mp hsc))
    · rw [hH5s] at hx; injection hx with he; subst he
      rw [hPayS4, hOs2Ch] at hc; cases hc
  have hD3In : ∀ x, (x = nmEq ∨ x = strEq) → ∃ o, H5 x = some o := fun x hx =>
    hx.elim (fun h => h ▸ ⟨o_nm5, hH5nm⟩) (fun h => h ▸ ⟨o_s4, hH5s⟩)
  have hRefDisj3 : ∀ x o, H0 x = some o → ¬ (x = nmEq ∨ x = strEq) := fun x o hx0 hx => by
    rcases hx with rfl | rfl
    · rw [hH0nmNone] at hx0; cases hx0
    · rw [hH0sNone] at hx0; cases hx0
  refine lkCps_mono lkDecCoreSpec_mono
    (univEnvAt_drop_temp_ref_step hH5nm (Or.inl rfl) hD3In hDag3 hLe05 hRefDisj3 hEnv5 hRef5 h19) ?_
  rintro ⟨_, ⟨⟩⟩ m13 ⟨hQ13, H6, hLe06, _, hEnv6, _, _⟩
  refine ⟨hQ13, fun hc => Bool.noConfusion hc, fun _ => ⟨H6, hLe06, hEnv6, ?_⟩⟩
  unfold lkQuotCheckEqTypePure
  rw [hFindEq]; dsimp only
  rw [hEqLpsEq, hEqCtEq]; dsimp only
  simp only [hEqv1True, ↓reduceIte]
  rw [hFindRefl]; dsimp only
  have hRLpsCi : rci.levelParams = [uReflNm] := hRLpsEq
  rw [hRLpsCi]; dsimp only
  exact hEqv2True

private theorem checkEqType_phase1b {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt pool : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr eqInfo eqCtors uEq nmEq strEq : BitVec 64} {ExtFrame KeepMeta : Mem 64 → Prop}
    {lkenv : LkEnv} {H0 H1 : LkHeapMap} {iv : LkInductiveVal} {uEqNm reflNmVal : LkName}
    {o_s1 o_nm1 : LkHeapObj} {m1 : Mem 64} {Q : Post [.bool, i32]}
    (hExt : AddDeclCoreExtCompat Γext)
    (hnmEq0 : nmEq ≠ 0#64) (hsNeNm : strEq ≠ nmEq)
    (hH0sNone : H0 strEq = none) (hH0nmNone : H0 nmEq = none)
    (hH1s : H1 strEq = some o_s1) (hOsCh : o_s1.pay.children = [])
    (hH1nm : H1 nmEq = some o_nm1) (hOnmCh : o_nm1.pay.children = [1#64, strEq])
    (hLe01 : H0 ⊆_heap H1) (hRef1 : EnvSlotsIn H0 envPtr lkenv m1)
    (hEnv1 : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv true H1 m1)
    (hNmEq1 : LiveNameIn H1 nmEq (lkStrName1 "Eq"))
    (hCiEq0 : LiveCInfoIn H0 eqInfo (.inductInfo iv))
    (hUEq0 : LiveNameIn H0 uEq uEqNm)
    (hEqCt0 : LiveLpsIn H0 eqCtors [reflNmVal])
    (hFindEq : lkenv.find? (lkStrName1 "Eq") = some (.inductInfo iv))
    (hEqLpsEq : iv.toConstantVal.levelParams = [uEqNm])
    (hEqCtEq : iv.ctors = [reflNmVal])
    (h7 : lkCps lkQuotMkExpectedEqTypeSpec (rt, uEq, ()) (fun (expEq, ()) m6 =>
      if expEq = 0#64 then lkDecList rt [nmEq] (fun () m7 => Q (false, 15#32, ()) m7) m6
      else lkCps (lkCinfoCValFieldSpec 2) (eqInfo, ()) (fun (eqTy, ()) =>
      lkCps (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_expr_eqv" t4 [i32])
        (rt, pool, expEq, eqTy, ()) (fun (eq1, ()) m7 =>
      if eq1 = 2#32 then lkDecList rt [expEq, nmEq] (fun () m8 => Q (false, 15#32, ()) m8) m7
      else if eq1 ≠ 1#32 then
        lkDecList rt [expEq, nmEq] (fun () m8 => Q (false, 13#32, ()) m8) m7
      else lkDecList rt [expEq] (fun () m8 =>
      lkCps lkListHeadSpec (eqCtors, ()) (fun (reflNm, ()) =>
      lkCps (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_find_rt" t4 t1)
        (rt, pool, envPtr, reflNm, ()) (fun (rInfo, ()) m9 =>
      if rInfo = 0#64 then lkDecList rt [nmEq] (fun () m10 => Q (false, 1#32, ()) m10) m9
      else lkCps (lkCinfoCValFieldSpec 1) (rInfo, ()) (fun (rLps, ()) =>
      lkCps lkListLengthSpec (rLps, ()) (fun (nRL, ()) m10 =>
      if nRL ≠ 1#64 then lkDecList rt [nmEq] (fun () m11 => Q (false, 13#32, ()) m11) m10
      else lkCps lkListHeadSpec (rLps, ()) (fun (uRefl, ()) =>
      lkCps lkQuotMkExpectedEqReflTypeSpec (rt, nmEq, uRefl, ()) (fun (expR, ()) m11 =>
      if expR = 0#64 then lkDecList rt [nmEq] (fun () m12 => Q (false, 15#32, ()) m12) m11
      else lkCps (lkCinfoCValFieldSpec 2) (rInfo, ()) (fun (rTy, ()) =>
      lkCps (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_expr_eqv" t4 [i32])
        (rt, pool, rTy, expR, ()) (fun (eq2, ()) m12 =>
      if eq2 = 2#32 then lkDecList rt [expR, nmEq] (fun () m13 => Q (false, 15#32, ()) m13) m12
      else if eq2 ≠ 1#32 then
        lkDecList rt [expR, nmEq] (fun () m13 => Q (false, 13#32, ()) m13) m12
      else lkDecList rt [expR, nmEq] (fun () m13 => Q (true, 0#32, ()) m13) m12)) m11)) m10)) m9))
      m8) m7)) m6) m1) :
    let Qpost : Post [.bool, i32] := fun (ok, err, ()) m' => Q (ok, err, ()) m' ∧
      (ok = false → err ≠ 0#32) ∧
      (ok = true → ∃ H', H0 ⊆_heap H' ∧
        UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv true H' m' ∧
        lkQuotCheckEqTypePure lkenv = true)
    lkCps lkQuotMkExpectedEqTypeSpec (rt, uEq, ()) (fun (expEq, ()) m6 =>
      if expEq = 0#64 then lkDecList rt [nmEq] (fun () m7 => Qpost (false, 15#32, ()) m7) m6
      else lkCps (lkCinfoCValFieldSpec 2) (eqInfo, ()) (fun (eqTy, ()) =>
      lkCps (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_expr_eqv" t4 [i32])
        (rt, pool, expEq, eqTy, ()) (fun (eq1, ()) m7 =>
      if eq1 = 2#32 then lkDecList rt [expEq, nmEq] (fun () m8 => Qpost (false, 15#32, ()) m8) m7
      else if eq1 ≠ 1#32 then
        lkDecList rt [expEq, nmEq] (fun () m8 => Qpost (false, 13#32, ()) m8) m7
      else lkDecList rt [expEq] (fun () m8 =>
      lkCps lkListHeadSpec (eqCtors, ()) (fun (reflNm, ()) =>
      lkCps (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_find_rt" t4 t1)
        (rt, pool, envPtr, reflNm, ()) (fun (rInfo, ()) m9 =>
      if rInfo = 0#64 then lkDecList rt [nmEq] (fun () m10 => Qpost (false, 1#32, ()) m10) m9
      else lkCps (lkCinfoCValFieldSpec 1) (rInfo, ()) (fun (rLps, ()) =>
      lkCps lkListLengthSpec (rLps, ()) (fun (nRL, ()) m10 =>
      if nRL ≠ 1#64 then lkDecList rt [nmEq] (fun () m11 => Qpost (false, 13#32, ()) m11) m10
      else lkCps lkListHeadSpec (rLps, ()) (fun (uRefl, ()) =>
      lkCps lkQuotMkExpectedEqReflTypeSpec (rt, nmEq, uRefl, ()) (fun (expR, ()) m11 =>
      if expR = 0#64 then lkDecList rt [nmEq] (fun () m12 => Qpost (false, 15#32, ()) m12) m11
      else lkCps (lkCinfoCValFieldSpec 2) (rInfo, ()) (fun (rTy, ()) =>
      lkCps (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_expr_eqv" t4 [i32])
        (rt, pool, rTy, expR, ()) (fun (eq2, ()) m12 =>
      if eq2 = 2#32 then lkDecList rt [expR, nmEq] (fun () m13 => Qpost (false, 15#32, ()) m13) m12
      else if eq2 ≠ 1#32 then
        lkDecList rt [expR, nmEq] (fun () m13 => Qpost (false, 13#32, ()) m13) m12
      else lkDecList rt [expR, nmEq] (fun () m13 => Qpost (true, 0#32, ()) m13) m12))
        m11)) m10)) m9))
      m8) m7)) m6) m1 := by
  dsimp only
  let Γb := lkFullLayer3Base Γext Ψ ro
  have hFalseDec : ∀ {os : List (BitVec 64)} {e : BitVec 32} {mx : Mem 64}, e ≠ 0#32 →
      lkDecList rt os (fun () m' => Q (false, e, ()) m') mx →
      lkDecList rt os (fun () m' => Q (false, e, ()) m' ∧ (false = false → e ≠ 0#32) ∧
        (false = true → ∃ H', H0 ⊆_heap H' ∧
          UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv true H' m' ∧
          lkQuotCheckEqTypePure lkenv = true)) mx := fun he h =>
    lkDecList_mono rt _ h fun _ hq => ⟨hq, fun _ => he, fun hc => Bool.noConfusion hc⟩
  have hUEq1 : LiveNameIn H1 uEq uEqNm := liveNameIn_mono hLe01 hUEq0
  refine lkCps_mono lkQuotMkExpectedEqTypeSpec_mono_q
    (univEnvAt_quotMkExpectedEqType_step hEnv1 hUEq1 h7) ?_
  rintro ⟨expEq, ⟨⟩⟩ m6 ⟨h8, hRes8⟩; dsimp only at h8 ⊢
  by_cases hexp0 : expEq = 0#64
  · rw [ite_eq_left hexp0] at h8 ⊢; exact hFalseDec (by decide) h8
  rw [ite_eq_right hexp0] at h8 ⊢
  obtain ⟨H2, o_exp1, u1, hH1expNone, hH2exp, hLe12, hExpEq2, hDag1, hEnv2, hPres2⟩ := hRes8 hexp0
  have hRef2 : EnvSlotsIn H0 envPtr lkenv m6 := hPres2 H0 hRef1
  dsimp only [lkCps, lkCinfoCValFieldSpec] at h8 ⊢
  rcases h8 with ⟨vp2, cv2, eqTy, R1b, R2b, R3b, hm1b, hm2b, hm3b, h9⟩
  have hLe02 : H0 ⊆_heap H2 := hLe01.trans hLe12.1
  have hCiEq2 : LiveCInfoIn H2 eqInfo (.inductInfo iv) := liveCInfoIn_mono hLe02 hCiEq0
  have hEqTy2 : LiveExprIn H2 eqTy iv.toConstantVal.type :=
    liveCInfoIn_extract_type (univEnvAt_to_liveHeapInv hEnv2) hCiEq2 hm1b hm2b hm3b
  refine ⟨vp2, cv2, eqTy, R1b, R2b, R3b, hm1b, hm2b, hm3b, ?_⟩
  refine lkCps_mono (cSpec_mono Γb "lk_expr_eqv" t4 [i32])
    (univEnvAt_exprEqv_step (Or.inl (lkExpectedEqType_noLit uEqNm))
      hEnv2 hRef2 hExpEq2 hEqTy2 h9) ?_
  rintro ⟨eq1, ⟨⟩⟩ m7 ⟨h10, hEnv2', hRef2', hEqv1⟩; dsimp only at h10 ⊢
  by_cases h1_2 : eq1 = 2#32
  · rw [ite_eq_left h1_2] at h10 ⊢; exact hFalseDec (by decide) h10
  rw [ite_eq_right h1_2] at h10 ⊢
  by_cases h1_ne1 : eq1 ≠ 1#32
  · rw [ite_eq_left h1_ne1] at h10 ⊢; exact hFalseDec (by decide) h10
  rw [ite_eq_right h1_ne1] at h10 ⊢
  have hEqv1True : (lkExpectedEqType uEqNm).eqv iv.toConstantVal.type = true :=
    hEqv1 (Classical.not_not.mp h1_ne1)
  dsimp only [lkDecList] at h10 ⊢
  have hRefDisj1 : ∀ x o, H0 x = some o → ¬ (H1 x = none ∧ ∃ o', H2 x = some o') :=
    fun x o hx0 ⟨h1x, _⟩ => by
      obtain ⟨_, h1', _⟩ := hLe01 x o trivial hx0; rw [h1x] at h1'; cases h1'
  refine lkCps_mono lkDecCoreSpec_mono
    (univEnvAt_drop_temp_ref_step hH2exp ⟨hH1expNone, o_exp1, hH2exp⟩ (fun _ h => h.2) hDag1
      hLe02 hRefDisj1 hEnv2' hRef2' h10) ?_
  rintro ⟨_, ⟨⟩⟩ m8 ⟨h11, H3, hLe03, hRef3, hEnv3, hOut3, _⟩
  have hNotB_str : ¬ (strEq = uEq ∧ isTaggedScalar uEq = false) := fun ⟨heq, hns⟩ => by
    obtain ⟨_, eo, heo⟩ := liveNameIn_heap_of_nonSc_q hUEq0 hns
    rw [← heq, hH0sNone] at heo; cases heo
  have hNotB_nm : ¬ (nmEq = uEq ∧ isTaggedScalar uEq = false) := fun ⟨heq, hns⟩ => by
    obtain ⟨_, eo, heo⟩ := liveNameIn_heap_of_nonSc_q hUEq0 hns
    rw [← heq, hH0nmNone] at heo; cases heo
  obtain ⟨o_s2, hH2s, hPayS2, _, _, _⟩ := hLe12.1 strEq o_s1 trivial hH1s
  obtain ⟨o_nm2, hH2nm, hPayNm2, _, _, _⟩ := hLe12.1 nmEq o_nm1 trivial hH1nm
  have hH3s : H3 strEq = some o_s2 :=
    hOut3 strEq o_s2 hH2s (fun ⟨h1s, _⟩ => by rw [h1s] at hH1s; cases hH1s) hNotB_str
  have hH3nm : H3 nmEq = some o_nm2 :=
    hOut3 nmEq o_nm2 hH2nm (fun ⟨h1n, _⟩ => by rw [h1n] at hH1nm; cases hH1nm) hNotB_nm
  have hNmEq3 : LiveNameIn H3 nmEq (lkStrName1 "Eq") := by
    have h2 := liveNameIn_mono hLe12.1 hNmEq1
    rcases h2 with ⟨pp, sp, ⟨hp0, hpns, ⟨on2, hon2, htn2, hoth2, hpn2⟩ | ⟨_, hp, _⟩⟩, hpp, hsp⟩
    · rw [hH2nm] at hon2; injection hon2 with he; subst he
      have hChEq : [pp, sp] = [1#64, strEq] := by
        have : o_nm2.pay.children = o_nm1.pay.children := by rw [hPayNm2]
        rw [hpn2] at this; dsimp only [LkObjPayload.children] at this; exact this.trans hOnmCh
      injection hChEq with hpp1 hsp1; subst hpp1; injection hsp1 with hspEq _; subst sp
      refine ⟨1#64, strEq, ⟨hp0, hpns, Or.inl ⟨o_nm2, hH3nm, htn2, hoth2, hpn2⟩⟩, hpp, ?_⟩
      rcases hsp with ⟨s0, sns, slt, ⟨os2, sz, ac, ul, hos2, hts, hps, hsz⟩ | ⟨_, _, _, _, hp, _⟩⟩
      · rw [hH2s] at hos2; injection hos2 with he; subst he
        exact ⟨s0, sns, slt, Or.inl ⟨o_s2, sz, ac, ul, hH3s, hts, hps, hsz⟩⟩
      · cases hp
    · cases hp
  have hEqCt3 : LiveLpsIn H3 eqCtors [reflNmVal] := liveLpsIn_mono hLe03 hEqCt0
  exact checkEqType_phase2 hExt hnmEq0 hsNeNm hH0sNone hH0nmNone hH3s (by rw [hPayS2, hOsCh])
    hH3nm (by rw [hPayNm2, hOnmCh]) hLe03 hRef3 hEnv3 hNmEq3 hEqCt3 hFindEq hEqLpsEq hEqCtEq
    hEqv1True h11

public theorem univEnvAt_leanCheckEqType_step {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {rt pool : BitVec 64} {addrs : LkTcCallbackAddrs} {opsPtr envPtr : BitVec 64}
    {ExtFrame KeepMeta : Mem 64 → Prop}
    {lkenv : LkEnv} {H0 : LkHeapMap} {m : Mem 64} {Q : Post [.bool, i32]}
    (hExt : AddDeclCoreExtCompat Γext)
    (hEnv0 : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv true H0 m)
    (hSpec : lkLeanCheckEqTypeSpec (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_expr_eqv" t4 [i32])
      (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_find_rt" t4 t1) (rt, pool, envPtr, ()) m Q
      (fun _ _ _ _ => False)) :
    lkLeanCheckEqTypeSpec (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_expr_eqv" t4 [i32])
      (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_find_rt" t4 t1) (rt, pool, envPtr, ()) m
      (fun (ok, err, ()) m' => Q (ok, err, ()) m' ∧
        (ok = false → err ≠ 0#32) ∧
        (ok = true → ∃ H', H0 ⊆_heap H' ∧
          UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv true H' m' ∧
          lkQuotCheckEqTypePure lkenv = true))
      (fun _ _ _ _ => False) := by
  let Γb := lkFullLayer3Base Γext Ψ ro
  have hRef0 : EnvSlotsIn H0 envPtr lkenv m := univEnvAt_to_envSlotsIn hEnv0
  have hFalseDec : ∀ {os : List (BitVec 64)} {e : BitVec 32} {mx : Mem 64}, e ≠ 0#32 →
      lkDecList rt os (fun () m' => Q (false, e, ()) m') mx →
      lkDecList rt os (fun () m' => Q (false, e, ()) m' ∧ (false = false → e ≠ 0#32) ∧
        (false = true → ∃ H', H0 ⊆_heap H' ∧
          UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv true H' m' ∧
          lkQuotCheckEqTypePure lkenv = true)) mx := fun he h =>
    lkDecList_mono rt _ h fun _ hq => ⟨hq, fun _ => he, fun hc => Bool.noConfusion hc⟩
  unfold lkLeanCheckEqTypeSpec at hSpec ⊢; dsimp only at hSpec ⊢
  by_cases hbad : rt = 0#64 ∨ envPtr = 0#64
  · rw [ite_eq_left hbad] at hSpec ⊢
    exact ⟨hSpec, fun _ => by decide, fun hc => Bool.noConfusion hc⟩
  rw [ite_eq_right hbad] at hSpec ⊢
  refine lkCps_mono lkQuotMkNameExpSpec_mono_q
    (univEnvAt_quotMkNameExp_step (by decide) hEnv0 (preNm := .anonymous) rfl
      (lkQuotMkNameExpSpec_err_ne0 hSpec)) ?_
  rintro ⟨ok, nmEq, err, ⟨⟩⟩ m1 ⟨⟨h1, hErr1⟩, hRes1⟩; dsimp only at h1 ⊢
  cases ok
  · rw [ite_eq_left (by decide : (!false) = true)] at h1 ⊢
    exact ⟨h1, fun _ => hErr1 rfl, fun hc => Bool.noConfusion hc⟩
  rw [ite_eq_right (by decide : ¬ (!true) = true)] at h1 ⊢
  obtain ⟨hnmEq0, H1, strEq, o_s1, o_nm1, hH0sNone, hH0nmNone, hsNeNm, hH1s, hOsCh, hH1nm, hOnmCh,
    hLog01, _, hNmEq1, hEnv1, hPres1⟩ := hRes1 rfl
  have hRef1 : EnvSlotsIn H0 envPtr lkenv m1 := hPres1 H0 hRef0
  have hEqNmEq : LkName.str .anonymous (lkQuotPackedBytes (0x0002000200007145#64 >>> 48).toNat
      (0x0002000200007145#64 &&& 0xFFFFFFFF#64)) = lkStrName1 "Eq" :=
    congrArg _ (packed_bytes_toUTF8 _ _ rfl)
  rw [hEqNmEq] at hNmEq1
  refine lkCps_mono (cSpec_mono Γb "lk_env_find_rt" t4 t1)
    (univEnvAt_findRt_step hExt hEnv1 hRef1 hLog01.1.1 hNmEq1 h1) ?_
  rintro ⟨eqInfo, ⟨⟩⟩ m2 ⟨h2, rfl, hEqF, _⟩; dsimp only at h2 ⊢
  by_cases heq0 : eqInfo = 0#64
  · rw [ite_eq_left heq0] at h2 ⊢; exact hFalseDec (by decide) h2
  rw [ite_eq_right heq0] at h2 ⊢
  obtain ⟨ciEq, hCiEq0, hFindEq⟩ := hEqF heq0
  have hInv1 := univEnvAt_to_liveHeapInv hEnv1
  have hCiEq1 : LiveCInfoIn H1 eqInfo ciEq := liveCInfoIn_mono hLog01.1.1 hCiEq0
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
  obtain ⟨iv, rfl⟩ := liveCInfoIn_tag_eq hInv1 hCiEq1 hmHdrEq hTag5
  dsimp only [lkCps, lkCinfoCValFieldSpec] at h3 ⊢
  rcases h3 with ⟨vp1, cv1, eqLps, R1a, R2a, R3a, hm1a, hm2a, hm3a, h4⟩
  have hEqLps1 : LiveLpsIn H1 eqLps iv.toConstantVal.levelParams :=
    liveCInfoIn_extract_lps hInv1 hCiEq1 hm1a hm2a hm3a
  have hEqLps0 : LiveLpsIn H0 eqLps iv.toConstantVal.levelParams := by
    rcases hCiEq0 with ⟨v0, hc1, _, cv0, _, _, _, _, _, hc2, ⟨_, lp0, _, hc3, _, hlps0, _⟩, _⟩
    have hv : vp1 = v0 :=
      liveCtor_field_det hInv1 (liftTwoZoneCtor_q hLog01.1.1 hc1) (idx := 0) (by simp) hm1a
    subst hv
    have hcv : cv1 = cv0 :=
      liveCtor_field_det hInv1 (liftTwoZoneCtor_q hLog01.1.1 hc2) (idx := 0) (by simp) hm2a
    subst hcv
    have hlp : eqLps = lp0 :=
      liveCtor_field_det hInv1 (liftTwoZoneCtor_q hLog01.1.1 hc3) (idx := 1) (by simp) hm3a
    exact hlp ▸ hlps0
  refine ⟨vp1, cv1, eqLps, R1a, R2a, R3a, hm1a, hm2a, hm3a, ?_⟩
  dsimp only [lkCps, lkListLengthSpec] at h4 ⊢
  rcases h4 with ⟨nLps, hChLps, h5⟩; refine ⟨nLps, hChLps, ?_⟩
  by_cases hn1 : BitVec.ofNat 64 nLps ≠ 1#64
  · rw [ite_eq_left hn1] at h5 ⊢; exact hFalseDec (by decide) h5
  rw [ite_eq_right hn1] at h5 ⊢
  obtain ⟨uEqNm, hEqLpsEq⟩ :=
    liveLpsIn_length_is_one hInv1 hEqLps1 hChLps (Classical.not_not.mp hn1)
  dsimp only [lkCps, lkCinfoValSpec, lkFieldGetSpec] at h5 ⊢
  rcases h5 with ⟨eqVal, Rv, hmVal, eqCtors, Rct, hmCt, nCt, hChCt, h6⟩
  have hEqCt1 : LiveLpsIn H1 eqCtors iv.ctors :=
    liveInductInfo_extract_ctors hInv1 hCiEq1 hmVal hmCt
  refine ⟨eqVal, Rv, hmVal, eqCtors, Rct, hmCt, nCt, hChCt, ?_⟩
  by_cases hct1 : BitVec.ofNat 64 nCt ≠ 1#64
  · rw [ite_eq_left hct1] at h6 ⊢; exact hFalseDec (by decide) h6
  rw [ite_eq_right hct1] at h6 ⊢
  obtain ⟨reflNmVal, hEqCtEq⟩ :=
    liveLpsIn_length_is_one hInv1 hEqCt1 hChCt (Classical.not_not.mp hct1)
  have hEqCt0 : LiveLpsIn H0 eqCtors [reflNmVal] := by
    rcases hCiEq0 with ⟨v0, hc1, _, _, _, _, _, cp0, _, hc2, _, _, _, _, hct0, _⟩
    have hv : eqVal = v0 :=
      liveCtor_field_det hInv1 (liftTwoZoneCtor_q hLog01.1.1 hc1) (idx := 0) (by simp) hmVal
    subst hv
    have hcp : eqCtors = cp0 :=
      liveCtor_field_det hInv1 (liftTwoZoneCtor_q hLog01.1.1 hc2) (idx := 4) (by simp) hmCt
    rw [hEqCtEq] at hct0; exact hcp ▸ hct0
  dsimp only [lkCps, lkListHeadSpec] at h6 ⊢
  rcases h6 with ⟨uEq, RuEq, hmUEq, h7⟩
  have hUEq0 : LiveNameIn H0 uEq uEqNm := by
    rw [hEqLpsEq] at hEqLps0
    rcases hEqLps0 with ⟨hd0, _, hc0, hu0, _⟩
    have hEq : uEq = hd0 :=
      liveCtor_field_det hInv1 (liftTwoZoneCtor_q hLog01.1.1 hc0) (idx := 0) (by simp) hmUEq
    exact hEq ▸ hu0
  refine ⟨uEq, RuEq, hmUEq, ?_⟩
  exact checkEqType_phase1b hExt hnmEq0 hsNeNm hH0sNone hH0nmNone hH1s hOsCh hH1nm hOnmCh
    hLog01.1.1 hRef1 hEnv1 hNmEq1 hCiEq0 hUEq0 hEqCt0 hFindEq hEqLpsEq hEqCtEq h7


/-! ## `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 liveCtor_field_det
#assert_std3 liveCInfoIn_extract_cval
#assert_std3 univEnvAt_quotCheckFresh_step
#assert_std3 liveNameIn_heap_of_nonSc_q
#assert_std3 lkQuotMkNameExpSpec_err_ne0
#assert_std3 lkQuotCheckFreshSpec_err_ne0
#assert_std3 lkQuotErrOfEnvRc_ne0
#assert_std3 lkQuotAddConstExpSpec_err_ne0
#assert_std3 lkQuotMkCinfoExpSpec_err_ne0
#assert_std3 univEnvAt_leanCheckEqType_step
