/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.Image
public import LeanQbe.T.Native.RoPortable
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Amd64.Native.ByteSemRo
import LeanQbeTest.T.Lk4fSingleFileRoImgMono
import LeanQbe.T.Amd64.AsmV2.InstrSound6
import LeanQbe.T.Amd64.AsmV2.Sound
import Std.Data.HashMap.Lemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# General Sharded Kernel `RoCodeImage` Existence Engine (`Lk4fSingleFileRoImgExistBase`)

Arch-isolated (`0` Arm64 imports, `<= std3`, `0` `sorry`, `0` `native_decide`, `0` `maxHeartbeats`)
general bridge lifting sharded `Amd64.AsmV2.ImageCheck` (`DirChainOk` / `CheckImageOk`) directly
to propositional equality on `Amd64.Native.assembleX64RoCodeImage`, `CodeImage.checkValid`,
`RoCodeImage.nxValid`, `checkRoImgConformsAt`, and positive in-bounds code-offset checks — with
**zero** kernel `HashMap` evaluation and **zero** kernel `ByteArray` materialization of `.text`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileRoImgExistBase

open Std
open Kraken (Labels Layout)
open LeanQbe.T
open LeanQbe.T.Asm
open LeanQbe.T.Native
open LeanQbe.T.Amd64
open LeanQbe.T.Amd64.AsmV2
open LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native
open LeanQbeTest.T.Lk4fSingleFileRoImgMono

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSingleFileRoImgExistBase"

/-! ## 1. Non-Empty Label Sorting & `pass1Layout` Reconstruction from `checkDirs` -/

private theorem labelKey_injective' {s t : String} (h : labelKey s = labelKey t) : s = t :=
  String.toByteArray_inj.mp (ByteArray.ext (Array.toList_inj.mp (encodeBytes_injective h)))

private theorem nonempty_of_labelKey_gt_one {s : String} (h : 1 < labelKey s) :
    s.isEmpty = false := by
  by_cases hem : s.isEmpty = true
  · have hs : s = "" := String.isEmpty_iff.mp hem
    subst hs
    have hk : labelKey "" = 1 := by decide
    omega
  · exact Bool.eq_false_iff.mpr hem

/-- Strengthen `sortedFrom t nL 1 0 = true` to `sortedFrom t nL 1 1 = true` via a single-key check
on rank 1 (`nL = 0 ∨ 1 < sortedLastKey t 1`). -/
public theorem sortedFrom_gt_one_of_zero {t : LabelTree} {nL : Nat}
    (h0 : sortedFrom t nL 1 0 = true) (hmin : nL = 0 ∨ 1 < sortedLastKey t 1) :
    sortedFrom t nL 1 1 = true := by
  cases nL with
  | zero => rfl
  | succ k =>
    have hgt : 1 < sortedLastKey t 1 := by
      rcases hmin with h | h
      · cases h
      · exact h
    unfold sortedFrom at h0 ⊢
    unfold sortedLastKey at hgt
    cases ha : t.get? 1 with
    | none => rw [ha] at h0; cases h0
    | some a =>
      rw [ha] at h0 hgt; dsimp only at h0 hgt ⊢
      cases he : t.get? a.sorted with
      | none => rw [he] at h0; cases h0
      | some e =>
        rw [he] at h0 hgt; dsimp only at h0 hgt ⊢
        simp only [Bool.and_eq_true, Nat.blt_eq] at h0 ⊢
        exact ⟨hgt, h0.2⟩

private theorem sortedFrom_spec' (t : LabelTree) :
    ∀ (fuel r prev : Nat), sortedFrom t fuel r prev = true →
      ∀ r', r ≤ r' → r' < r + fuel →
        ∃ a e, t.get? r' = some a ∧ t.get? a.sorted = some e ∧
          prev < labelKey e.name ∧
          ∀ r'', r' < r'' → r'' < r + fuel →
            ∃ a' e', t.get? r'' = some a' ∧ t.get? a'.sorted = some e' ∧
              labelKey e.name < labelKey e'.name := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ h1 h2; omega
  | succ fuel ih =>
    intro r prev h r' h1 h2
    unfold sortedFrom at h
    cases ha : t.get? r with
    | none => rw [ha] at h; cases h
    | some a =>
      rw [ha] at h; dsimp only at h
      cases he : t.get? a.sorted with
      | none => rw [he] at h; cases h
      | some e =>
        rw [he] at h; simp only [Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨hprev, hrest⟩ := h
        have ih' := ih (r + 1) (labelKey e.name) hrest
        by_cases hr : r' = r
        · subst hr
          refine ⟨a, e, ha, he, hprev, fun r'' h3 h4 => ?_⟩
          obtain ⟨a', e', ha', he', hlt, _⟩ := ih' r'' (by omega) (by omega)
          exact ⟨a', e', ha', he', hlt⟩
        · obtain ⟨a', e', ha', he', hlt, hnext⟩ := ih' r' (by omega) (by omega)
          exact ⟨a', e', ha', he', Nat.lt_trans hprev hlt, fun r'' h3 h4 => hnext r'' h3 (by omega)⟩

private theorem label_nonempty_and_unique {t : LabelTree} {N : Nat}
    (hs : sortedFrom t N 1 1 = true) :
    (∀ {k : Nat} {e : LabelEntry}, t.get? k = some e → e.rank ≤ N →
      (t.get? e.rank).map (·.sorted) = some k → e.name.isEmpty = false) ∧
    (∀ {k₁ k₂ : Nat} {e₁ e₂ : LabelEntry},
      t.get? k₁ = some e₁ → t.get? k₂ = some e₂ → e₁.rank ≤ N → e₂.rank ≤ N →
      (t.get? e₁.rank).map (·.sorted) = some k₁ →
      (t.get? e₂.rank).map (·.sorted) = some k₂ →
      e₁.name = e₂.name → k₁ = k₂) := by
  have hpos : ∀ {e : LabelEntry} {k : Nat},
      (t.get? e.rank).map (·.sorted) = some k → 1 ≤ e.rank := by
    intro e k hb; cases h0 : e.rank with
    | zero => rw [h0] at hb; cases hb
    | succ _ => omega
  have hne : ∀ {k : Nat} {e : LabelEntry}, t.get? k = some e → e.rank ≤ N →
      (t.get? e.rank).map (·.sorted) = some k → e.name.isEmpty = false := by
    intro k e hk hr hb
    obtain ⟨a, e0, ha, he0, hgt1, _⟩ := sortedFrom_spec' t N 1 1 hs e.rank (hpos hb) (by omega)
    rw [ha] at hb; simp only [Option.map_some, Option.some.injEq] at hb
    rw [hb, hk] at he0; cases he0
    exact nonempty_of_labelKey_gt_one hgt1
  refine ⟨hne, fun {k₁ k₂ e₁ e₂} hk₁ hk₂ hr₁ hr₂ hb₁ hb₂ hname => ?_⟩
  have hat : ∀ {e : LabelEntry} {k : Nat}, t.get? k = some e → e.rank ≤ N →
      (t.get? e.rank).map (·.sorted) = some k →
      ∀ r'', e.rank < r'' → r'' < 1 + N → ∀ {e' : LabelEntry} {k' : Nat},
        t.get? k' = some e' → (t.get? r'').map (·.sorted) = some k' →
        labelKey e.name < labelKey e'.name := by
    intro e k hk hr hb
    obtain ⟨a, e0, ha, he0, _, hnext⟩ := sortedFrom_spec' t N 1 1 hs e.rank (hpos hb) (by omega)
    rw [ha] at hb; simp only [Option.map_some, Option.some.injEq] at hb
    rw [hb, hk] at he0; cases he0
    intro r'' h1 h2 e' k' hk' hb'
    obtain ⟨a', e0', ha', he0', hlt⟩ := hnext r'' h1 h2
    rw [ha'] at hb'; simp only [Option.map_some, Option.some.injEq] at hb'
    rw [hb', hk'] at he0'; cases he0'; exact hlt
  rcases Nat.lt_trichotomy e₁.rank e₂.rank with hlt | heq | hgt
  · have := hat hk₁ hr₁ hb₁ e₂.rank hlt (by omega) hk₂ hb₂; rw [hname] at this; omega
  · rw [heq, hb₂] at hb₁; exact (Option.some.inj hb₁).symm
  · have := hat hk₂ hr₂ hb₂ e₁.rank hgt (by omega) hk₁ hb₁; rw [hname] at this; omega

/-- Invariant linking `pass1Aux`'s `Std.HashMap` to the labels visited in `1 .. li - 1`. -/
private def SeenMap (t : LabelTree) (nL li : Nat) (map : Std.HashMap String Nat) : Prop :=
  (∀ k, 1 ≤ k → k < li →
    ∃ e, t.get? k = some e ∧ e.rank ≤ nL ∧ (t.get? e.rank).map (·.sorted) = some k ∧
      map[e.name]? = some e.off) ∧
  (∀ s off, map[s]? = some off →
    ∃ k e, 1 ≤ k ∧ k < li ∧ t.get? k = some e ∧ e.rank ≤ nL ∧
      (t.get? e.rank).map (·.sorted) = some k ∧ e.name = s ∧ e.off = off)

private theorem seenMap_empty (t : LabelTree) (nL : Nat) :
    SeenMap t nL 1 ({} : Std.HashMap String Nat) :=
  ⟨fun _ h1 h2 => by omega, fun _ _ h => by simp at h⟩

private theorem checkDirs_acc_subset (rc : RelaxChoices) (t : LabelTree) (nL n : Nat) :
    ∀ (ds : Kraken.X64.Program) (hs : List Nat) (pc br li pc1 br1 li1 : Nat)
      (acc col : List (String × Nat)),
      checkDirs rc t nL n ds hs pc br li acc = some (pc1, br1, li1, col) →
      ∀ p ∈ acc, p ∈ col := by
  intro ds; induction ds with
  | nil =>
    intro _ _ _ _ _ _ _ _ _ h
    dsimp only [checkDirs] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, _, _, rfl⟩; exact fun _ hp => hp
  | cons d rest ih =>
    intro hs pc br li pc1 br1 li1 acc col h
    cases d with
    | label l =>
      dsimp only [checkDirs] at h
      cases hg : t.get? li with
      | none => rw [hg] at h; cases h
      | some e =>
        rw [hg] at h; dsimp only at h
        split at h
        · intro p hp; exact ih hs pc br (li + 1) pc1 br1 li1 ((l, li) :: acc) col h p
            (List.mem_cons_of_mem _ hp)
        · cases h
    | byteArray a =>
      dsimp only [checkDirs] at h
      split at h
      · exact ih hs (pc + a.data.toList.length) br li pc1 br1 li1 acc col h
      · cases h
    | word w e =>
      dsimp only [checkDirs] at h
      cases hw : evalWordBytesX64 w e with
      | none => rw [hw] at h; cases h
      | some bs =>
        rw [hw] at h; dsimp only at h
        split at h
        · exact ih hs (pc + bs.length) br li pc1 br1 li1 acc col h
        · cases h
    | instr ins =>
      cases hs with
      | nil => dsimp only [checkDirs] at h; cases h
      | cons hh hs' =>
        dsimp only [checkDirs] at h
        cases ht : instrTarget ins with
        | none =>
          rw [ht] at h; dsimp only at h
          cases henc : encodeDirectiveAt rc (hintLookup t nL hh) pc br (.instr ins) with
          | error _ => rw [henc] at h; cases h
          | ok r =>
            rw [henc] at h; dsimp only at h
            split at h
            · exact ih hs' (pc + r.1.length) r.2 li pc1 br1 li1 acc col h
            · cases h
        | some sym =>
          rw [ht] at h; dsimp only at h
          cases hg : (if hh ≤ nL then t.get? hh else none) with
          | none => rw [hg] at h; cases h
          | some e =>
            rw [hg] at h; dsimp only at h
            cases henc : encodeDirectiveAt rc (fun _ => some e.off) pc br (.instr ins) with
            | error _ => rw [henc] at h; cases h
            | ok r =>
              rw [henc] at h; dsimp only at h
              split at h
              · intro p hp
                exact ih hs' (pc + r.1.length) r.2 li pc1 br1 li1 ((sym, hh) :: acc) col h p
                  (List.mem_cons_of_mem _ hp)
              · cases h

private theorem instr_dirByteLen_of_encode {rc : RelaxChoices} {L : String → Option Nat}
    {pc br br' : Nat} {ins : Kraken.X64.Instr} {bs : List UInt8}
    (henc : encodeDirectiveAt rc L pc br (.instr ins) = .ok (bs, br')) :
    dirByteLen rc br (.instr ins) = .ok (bs.length, br') :=
  (encodeDirectiveAt_instr_sound (lookup := L) (0 : Int64)
    (labels := fun sym => match L sym with
      | some tpc => (0 : Int64) + Int64.ofNat tpc | none => 0)
    (fun _ _ h => by simp [h]) henc).1.1

private theorem pass1Aux_of_checkDirs {rc : RelaxChoices} {t : LabelTree} {nL n : Nat}
    (hsort : sortedFrom t nL 1 1 = true) :
    ∀ (ds : Kraken.X64.Program) (hints : List Nat) (pc0 br0 li0 pc1 br1 li1 : Nat)
      (acc col : List (String × Nat)) (map : Std.HashMap String Nat),
      1 ≤ li0 →
      (∀ p ∈ col, p.1 = t.name p.2) →
      SeenMap t nL li0 map →
      checkDirs rc t nL n ds hints pc0 br0 li0 acc = some (pc1, br1, li1, col) →
      ∃ lbls : Std.HashMap String Nat,
        pass1Aux rc ds pc0 br0 map = .ok (lbls, pc1) ∧ SeenMap t nL li1 lbls := by
  obtain ⟨hneLbl, huniqLbl⟩ := label_nonempty_and_unique hsort
  intro ds
  induction ds with
  | nil =>
    intro _ pc0 br0 li0 pc1 br1 li1 _ _ map _ _ hmap hwalk
    dsimp only [checkDirs] at hwalk; simp only [Option.some.injEq, Prod.mk.injEq] at hwalk
    rcases hwalk with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨map, rfl, hmap⟩
  | cons d rest ih =>
    intro hints pc0 br0 li0 pc1 br1 li1 acc col map hli0 hcol hmap hwalk
    cases d with
    | label l =>
      dsimp only [checkDirs] at hwalk
      cases hg : t.get? li0 with
      | none => rw [hg] at hwalk; cases hwalk
      | some e =>
        rw [hg] at hwalk; dsimp only at hwalk
        split at hwalk
        · next hc =>
          obtain ⟨hoff, hrank, hback⟩ := hc
          have hmem : (l, li0) ∈ col :=
            checkDirs_acc_subset rc t nL n rest hints pc0 br0 (li0 + 1) pc1 br1 li1
              ((l, li0) :: acc) col hwalk (l, li0) List.mem_cons_self
          have hlEq : l = e.name := by
            have hnm := hcol (l, li0) hmem
            dsimp only [LabelTree.name] at hnm; rw [hg] at hnm; exact hnm
          have hne : l.isEmpty = false := hlEq ▸ hneLbl hg hrank hback
          have hnotCont : map.contains l = false := by
            cases hc0 : map.contains l with
            | false => rfl
            | true =>
              rw [Std.HashMap.contains_eq_isSome_getElem?] at hc0
              cases hm0 : map[l]? with
              | none => simp [hm0] at hc0
              | some off0 =>
                obtain ⟨k0, e0, _, hk0lt, hgk0, hr0, hb0, hnm0, _⟩ := hmap.2 l off0 hm0
                have hkeq := huniqLbl hgk0 hg hr0 hrank hb0 hback (hnm0.trans hlEq)
                omega
          have hmap' : SeenMap t nL (li0 + 1) (map.insert l pc0) := by
            refine ⟨fun k hk1 hklt => ?_, fun s off hget => ?_⟩
            · by_cases hki : k = li0
              · subst hki
                refine ⟨e, hg, hrank, hback, ?_⟩
                rw [← hlEq, Std.HashMap.getElem?_insert_self, hoff]
              · obtain ⟨ek, hgk, hrk, hbk, hmk⟩ := hmap.1 k hk1 (by omega)
                refine ⟨ek, hgk, hrk, hbk, ?_⟩
                have hneSL : l ≠ ek.name := fun heq =>
                  hki (huniqLbl hgk hg hrk hrank hbk hback (heq.symm.trans hlEq))
                rw [Std.HashMap.getElem?_insert, beq_false_of_ne hneSL]; exact hmk
            · rw [Std.HashMap.getElem?_insert] at hget
              by_cases hls : l = s
              · subst hls; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hget
                exact ⟨li0, e, hli0, Nat.lt_succ_self _, hg, hrank, hback, hlEq.symm,
                  hoff.trans hget⟩
              · rw [beq_false_of_ne hls] at hget
                simp only [Bool.false_eq_true, ↓reduceIte] at hget
                obtain ⟨k0, e0, hk1, hklt, hgk, hr0, hb0, hnm0, hoff0⟩ := hmap.2 s off hget
                exact ⟨k0, e0, hk1, Nat.lt_succ_of_lt hklt, hgk, hr0, hb0, hnm0, hoff0⟩
          obtain ⟨lbls, hp1, hseen⟩ := ih hints pc0 br0 (li0 + 1) pc1 br1 li1 ((l, li0) :: acc) col
            (map.insert l pc0) (by omega) hcol hmap' hwalk
          refine ⟨lbls, ?_, hseen⟩
          unfold pass1Aux; dsimp only [bind, Except.bind]
          simp only [hne, hnotCont, Bool.false_eq_true, ↓reduceIte, dirByteLen, Nat.add_zero]
          exact hp1
        · cases hwalk
    | byteArray a =>
      dsimp only [checkDirs] at hwalk
      split at hwalk
      · obtain ⟨lbls, hp1, hseen⟩ :=
          ih hints (pc0 + a.data.toList.length) br0 li0 pc1 br1 li1 acc col map hli0 hcol hmap hwalk
        refine ⟨lbls, ?_, hseen⟩
        unfold pass1Aux; dsimp only [bind, Except.bind, dirByteLen]
        have hlen : a.size = a.data.toList.length := Array.length_toList.symm
        rw [hlen]; exact hp1
      · cases hwalk
    | word w e =>
      dsimp only [checkDirs] at hwalk
      cases hw : evalWordBytesX64 w e with
      | none => rw [hw] at hwalk; cases hwalk
      | some bs =>
        rw [hw] at hwalk; dsimp only at hwalk
        split at hwalk
        · obtain ⟨lbls, hp1, hseen⟩ :=
            ih hints (pc0 + bs.length) br0 li0 pc1 br1 li1 acc col map hli0 hcol hmap hwalk
          refine ⟨lbls, ?_, hseen⟩
          unfold pass1Aux; dsimp only [bind, Except.bind, dirByteLen]
          rw [hw]; exact hp1
        · cases hwalk
    | instr ins =>
      cases hints with
      | nil => dsimp only [checkDirs] at hwalk; cases hwalk
      | cons hh hints' =>
        dsimp only [checkDirs] at hwalk
        cases ht : instrTarget ins with
        | none =>
          rw [ht] at hwalk; dsimp only at hwalk
          cases henc : encodeDirectiveAt rc (hintLookup t nL hh) pc0 br0 (.instr ins) with
          | error _ => rw [henc] at hwalk; cases hwalk
          | ok r =>
            rw [henc] at hwalk; dsimp only at hwalk
            split at hwalk
            · obtain ⟨lbls, hp1, hseen⟩ :=
                ih hints' (pc0 + r.1.length) r.2 li0 pc1 br1 li1 acc col map hli0 hcol hmap hwalk
              refine ⟨lbls, ?_, hseen⟩
              unfold pass1Aux; dsimp only [bind, Except.bind]
              rw [instr_dirByteLen_of_encode henc]; exact hp1
            · cases hwalk
        | some sym =>
          rw [ht] at hwalk; dsimp only at hwalk
          cases hg : (if hh ≤ nL then t.get? hh else none) with
          | none => rw [hg] at hwalk; cases hwalk
          | some e =>
            rw [hg] at hwalk; dsimp only at hwalk
            cases henc : encodeDirectiveAt rc (fun _ => some e.off) pc0 br0 (.instr ins) with
            | error _ => rw [henc] at hwalk; cases hwalk
            | ok r =>
              rw [henc] at hwalk; dsimp only at hwalk
              split at hwalk
              · obtain ⟨lbls, hp1, hseen⟩ :=
                  ih hints' (pc0 + r.1.length) r.2 li0 pc1 br1 li1 ((sym, hh) :: acc) col map
                    hli0 hcol hmap hwalk
                refine ⟨lbls, ?_, hseen⟩
                unfold pass1Aux; dsimp only [bind, Except.bind]
                rw [instr_dirByteLen_of_encode henc]; exact hp1
              · cases hwalk

/-- Soundness of `DirChainOk` (public mirror of `ImageCheck.dirChainOk_sound`). -/
public theorem dirChainOk_sound_pub (rc : RelaxChoices) (t : LabelTree) (nL n : Nat) :
    ∀ (chunks : List Kraken.X64.Program) (pc0 pc1 br0 br1 li0 li1 : Nat)
      (acc : List (String × Nat)),
      (∀ p ∈ acc, p.1 = t.name p.2) →
      DirChainOk rc t nL n chunks pc0 pc1 br0 br1 li0 li1 →
      ∃ hs col,
        checkDirs rc t nL n chunks.flatten hs pc0 br0 li0 acc = some (pc1, br1, li1, col) ∧
        ∀ p ∈ col, p.1 = t.name p.2
  | [], pc0, pc1, br0, br1, li0, li1, acc, hacc, ⟨hpc, hbr, hli⟩ => by
    subst hpc hbr hli; exact ⟨[], acc, rfl, hacc⟩
  | ds :: rest, pc0, pc1, br0, br1, li0, li1, acc, hacc,
      ⟨hs, syms, pcMid, brMid, liMid, hchunk, hrest⟩ => by
    have h1 := checkDirs_acc rc t nL n ds hs pc0 br0 li0 acc _ hchunk.dirsOk
    have hacc' : ∀ p ∈ ImageWitness.expectedOf t syms ++ acc, p.1 = t.name p.2 := fun p hp =>
      match List.mem_append.mp hp with
      | .inl hp => ImageWitness.mem_expectedOf t syms p hp
      | .inr hp => hacc p hp
    obtain ⟨hsRest, col, h2, hcol⟩ :=
      dirChainOk_sound_pub rc t nL n rest pcMid pc1 brMid br1 liMid li1 _ hacc' hrest
    exact ⟨hs ++ hsRest, col, checkDirs_append_of rc t nL n hchunk.lenOk h1 h2, hcol⟩

/-- Append two `DirChainOk` segments cleanly (for `codeChunks ++ roChunks`). -/
public theorem dirChainOk_append {rc : RelaxChoices} {t : LabelTree} {nL n : Nat} :
    ∀ {c1 c2 : List Kraken.X64.Program} {pc0 pc1 pc2 br0 br1 br2 li0 li1 li2 : Nat},
      DirChainOk rc t nL n c1 pc0 pc1 br0 br1 li0 li1 →
      DirChainOk rc t nL n c2 pc1 pc2 br1 br2 li1 li2 →
      DirChainOk rc t nL n (c1 ++ c2) pc0 pc2 br0 br2 li0 li2
  | [], _, _, _, _, _, _, _, _, _, _, ⟨rfl, rfl, rfl⟩, h2 => h2
  | _ :: _, _, _, _, _, _, _, _, _, _, _, ⟨hs, syms, pm, bm, lm, hch, hrest⟩, h2 =>
    ⟨hs, syms, pm, bm, lm, hch, dirChainOk_append hrest h2⟩

/-- Reconstruct `pass1Layout rc prog = .ok (lbls, pc1)` from any prefix `DirChainOk`. -/
public theorem pass1Layout_of_dirChainOk {rc : RelaxChoices} {prog : Kraken.X64.Program}
    {chunks : List Kraken.X64.Program} {t : LabelTree} {nL n pc1 br1 li1 : Nat}
    (hprog : prog = chunks.flatten) (hsort : sortedFrom t nL 1 1 = true)
    (hchain : DirChainOk rc t nL n chunks 0 pc1 0 br1 1 li1) :
    ∃ lbls : Std.HashMap String Nat, pass1Layout rc prog = .ok (lbls, pc1) := by
  obtain ⟨hs, col, hwalk, hcol⟩ :=
    dirChainOk_sound_pub rc t nL n chunks 0 pc1 0 br1 1 li1 [] (fun _ h => nomatch h) hchain
  obtain ⟨lbls, hp1, _⟩ :=
    pass1Aux_of_checkDirs hsort prog hs 0 0 1 pc1 br1 li1 [] col {} (Nat.le_refl 1) hcol
      (seenMap_empty t nL) (hprog ▸ hwalk)
  exact ⟨lbls, hp1⟩

/-! ## 2. `emitProgAux` & `assembleX64CodeImage` Reconstruction from `CheckImageOk` -/

private theorem pushBytes_take_decodeBytes {n len pc : Nat} {bs : List UInt8} {acc : ByteArray}
    (hsh : n >>> (8 * len) = 1) (hsl : sliceOk n pc bs = true) (hle : pc + bs.length ≤ len)
    (hacc : acc.data.toList = (decodeBytes n).take pc) :
    (pushBytes acc bs).data.toList = (decodeBytes n).take (pc + bs.length) := by
  have hbl : byteLen n = len := byteLen_of_shiftRight_eq_one hsh
  have hslice : ((decodeBytes n).drop pc).take bs.length = bs := by
    rw [decodeBytes]
    exact (slice_decodeBytesAux_eq_iff n bs (hbl ▸ hle)).mpr (by simpa [sliceOk] using hsl)
  rw [pushBytes_data_toList, hacc, List.take_add, hslice]

private theorem checkDirs_pc_le {rc : RelaxChoices} {t : LabelTree} {nL n : Nat} :
    ∀ (ds : Kraken.X64.Program) (hs : List Nat) (pc0 br0 li0 pc1 br1 li1 : Nat)
      (acc col : List (String × Nat)),
      checkDirs rc t nL n ds hs pc0 br0 li0 acc = some (pc1, br1, li1, col) → pc0 ≤ pc1 := by
  intro ds; induction ds with
  | nil =>
    intro _ _ _ _ _ _ _ _ _ h
    dsimp only [checkDirs] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _, _, _⟩; exact Nat.le_refl _
  | cons d rest ih =>
    intro hs pc0 br0 li0 pc1 br1 li1 acc col h
    cases d with
    | label l =>
      dsimp only [checkDirs] at h
      cases hg : t.get? li0 with
      | none => rw [hg] at h; cases h
      | some e =>
        rw [hg] at h; dsimp only at h
        split at h
        · exact ih hs pc0 br0 (li0 + 1) pc1 br1 li1 _ col h
        · cases h
    | byteArray a =>
      dsimp only [checkDirs] at h
      split at h
      · exact Nat.le_trans (Nat.le_add_right _ _)
          (ih hs (pc0 + a.data.toList.length) br0 li0 pc1 br1 li1 acc col h)
      · cases h
    | word w e =>
      dsimp only [checkDirs] at h
      cases hw : evalWordBytesX64 w e with
      | none => rw [hw] at h; cases h
      | some bs =>
        rw [hw] at h; dsimp only at h
        split at h
        · exact Nat.le_trans (Nat.le_add_right _ _)
            (ih hs (pc0 + bs.length) br0 li0 pc1 br1 li1 acc col h)
        · cases h
    | instr ins =>
      cases hs with
      | nil => dsimp only [checkDirs] at h; cases h
      | cons hh hs' =>
        dsimp only [checkDirs] at h
        cases ht : instrTarget ins with
        | none =>
          rw [ht] at h; dsimp only at h
          cases henc : encodeDirectiveAt rc (hintLookup t nL hh) pc0 br0 (.instr ins) with
          | error _ => rw [henc] at h; cases h
          | ok r =>
            rw [henc] at h; dsimp only at h
            split at h
            · exact Nat.le_trans (Nat.le_add_right _ _)
                (ih hs' (pc0 + r.1.length) r.2 li0 pc1 br1 li1 acc col h)
            · cases h
        | some sym =>
          rw [ht] at h; dsimp only at h
          cases hg : (if hh ≤ nL then t.get? hh else none) with
          | none => rw [hg] at h; cases h
          | some e =>
            rw [hg] at h; dsimp only at h
            cases henc : encodeDirectiveAt rc (fun _ => some e.off) pc0 br0 (.instr ins) with
            | error _ => rw [henc] at h; cases h
            | ok r =>
              rw [henc] at h; dsimp only at h
              split at h
              · exact Nat.le_trans (Nat.le_add_right _ _)
                  (ih hs' (pc0 + r.1.length) r.2 li0 pc1 br1 li1 _ col h)
              · cases h

private theorem hintLookup_sub_seenMap {t : LabelTree} {nL hh : Nat}
    {lbls : Std.HashMap String Nat} (hseen : SeenMap t nL (nL + 1) lbls)
    {sym : String} {off : Nat} (hl : hintLookup t nL hh sym = some off) :
    lbls[sym]? = some off := by
  unfold hintLookup at hl
  split at hl
  · next hle =>
    cases hg : t.get? hh with
    | none => rw [hg] at hl; cases hl
    | some e =>
      rw [hg] at hl; dsimp only at hl
      cases hk : Nat.beq (labelKey sym) (labelKey e.name) with
      | false => rw [hk, Bool.cond_false] at hl; cases hl
      | true =>
        rw [hk, Bool.cond_true] at hl
        have hsym : sym = e.name := labelKey_injective' (Nat.eq_of_beq_eq_true hk)
        have hoff : e.off = off := Option.some.inj hl
        have hpos : 1 ≤ hh := by cases hh with | zero => cases hg | succ _ => omega
        obtain ⟨e', hg', _, _, hget⟩ := hseen.1 hh hpos (Nat.lt_succ_of_le hle)
        rw [hg] at hg'; cases hg'
        rw [hsym, ← hoff]; exact hget
  · cases hl

private theorem encodeDirectiveAt_target_congr' {rc : RelaxChoices} {L L' : String → Option Nat}
    {pc br : Nat} {ins : Kraken.X64.Instr} {sym : String}
    (ht : instrTarget ins = some sym) (hL : L sym = L' sym) :
    encodeDirectiveAt rc L pc br (.instr ins) = encodeDirectiveAt rc L' pc br (.instr ins) := by
  unfold instrTarget at ht; unfold encodeDirectiveAt
  cases hbr : isRelBranchInstr ins with
  | some b =>
    rcases b with ⟨_, _, res⟩; rw [hbr] at ht
    cases res with
    | error _ => cases ht
    | ok tgt =>
      cases tgt with
      | inr _ => cases ht
      | inl s =>
        simp only [Option.some.injEq] at ht; subst ht
        simp only [hbr, bind, Except.bind]; rw [hL]
  | none =>
    rw [hbr] at ht; dsimp only at ht ⊢
    cases hc : isRelCallInstr ins with
    | none => rw [hc] at ht; cases ht
    | some res =>
      rw [hc] at ht
      cases res with
      | error _ => cases ht
      | ok tgt =>
        cases tgt with
        | inr _ => cases ht
        | inl s =>
          simp only [Option.some.injEq] at ht; subst ht
          simp only [hbr, bind, Except.bind]; rw [hL]

private theorem emitProgAux_of_checkDirs {rc : RelaxChoices} {t : LabelTree} {nL n len : Nat}
    {lbls : Std.HashMap String Nat} (hsh : n >>> (8 * len) = 1)
    (hseen : SeenMap t nL (nL + 1) lbls) :
    ∀ (ds : Kraken.X64.Program) (hints : List Nat) (pc0 br0 li0 pc1 br1 li1 : Nat)
      (accCol col : List (String × Nat)) (buf : ByteArray),
      pc1 ≤ len →
      (∀ p ∈ col, p.1 = t.name p.2) →
      buf.data.toList = (decodeBytes n).take pc0 →
      checkDirs rc t nL n ds hints pc0 br0 li0 accCol = some (pc1, br1, li1, col) →
      ∃ out : ByteArray,
        emitProgAux rc (fun s => lbls[s]?) ds pc0 br0 buf = .ok out ∧
        out.data.toList = (decodeBytes n).take pc1 := by
  intro ds; induction ds with
  | nil =>
    intro _ pc0 br0 li0 pc1 br1 li1 _ _ buf _ _ hbuf hwalk
    dsimp only [checkDirs] at hwalk; simp only [Option.some.injEq, Prod.mk.injEq] at hwalk
    rcases hwalk with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨buf, rfl, hbuf⟩
  | cons d rest ih =>
    intro hints pc0 br0 li0 pc1 br1 li1 accCol col buf hpc1 hcol hbuf hwalk
    cases d with
    | label l =>
      dsimp only [checkDirs] at hwalk
      cases hg : t.get? li0 with
      | none => rw [hg] at hwalk; cases hwalk
      | some e =>
        rw [hg] at hwalk; dsimp only at hwalk
        split at hwalk
        · obtain ⟨out, hem, hout⟩ :=
            ih hints pc0 br0 (li0 + 1) pc1 br1 li1 ((l, li0) :: accCol) col buf hpc1 hcol hbuf hwalk
          refine ⟨out, ?_, hout⟩
          unfold emitProgAux; dsimp only [bind, Except.bind, encodeDirectiveAt, pushBytes]
          exact hem
        · cases hwalk
    | byteArray a =>
      dsimp only [checkDirs] at hwalk
      split at hwalk
      · next hsl =>
        have hstep := checkDirs_pc_le rest hints (pc0 + a.data.toList.length) br0 li0 pc1 br1 li1
          accCol col hwalk
        have hbuf' := pushBytes_take_decodeBytes hsh hsl (Nat.le_trans hstep hpc1) hbuf
        obtain ⟨out, hem, hout⟩ :=
          ih hints (pc0 + a.data.toList.length) br0 li0 pc1 br1 li1 accCol col
            (pushBytes buf a.data.toList) hpc1 hcol hbuf' hwalk
        refine ⟨out, ?_, hout⟩
        unfold emitProgAux; dsimp only [bind, Except.bind, encodeDirectiveAt]
        exact hem
      · cases hwalk
    | word w e =>
      dsimp only [checkDirs] at hwalk
      cases hw : evalWordBytesX64 w e with
      | none => rw [hw] at hwalk; cases hwalk
      | some bs =>
        rw [hw] at hwalk; dsimp only at hwalk
        split at hwalk
        · next hsl =>
          have hstep := checkDirs_pc_le rest hints (pc0 + bs.length) br0 li0 pc1 br1 li1
            accCol col hwalk
          have hbuf' := pushBytes_take_decodeBytes hsh hsl (Nat.le_trans hstep hpc1) hbuf
          obtain ⟨out, hem, hout⟩ :=
            ih hints (pc0 + bs.length) br0 li0 pc1 br1 li1 accCol col
              (pushBytes buf bs) hpc1 hcol hbuf' hwalk
          refine ⟨out, ?_, hout⟩
          unfold emitProgAux; dsimp only [bind, Except.bind, encodeDirectiveAt]
          rw [hw]; exact hem
        · cases hwalk
    | instr ins =>
      cases hints with
      | nil => dsimp only [checkDirs] at hwalk; cases hwalk
      | cons hh hints' =>
        dsimp only [checkDirs] at hwalk
        cases ht : instrTarget ins with
        | none =>
          rw [ht] at hwalk; dsimp only at hwalk
          cases henc : encodeDirectiveAt rc (hintLookup t nL hh) pc0 br0 (.instr ins) with
          | error _ => rw [henc] at hwalk; cases hwalk
          | ok r =>
            rw [henc] at hwalk; dsimp only at hwalk
            split at hwalk
            · next hsl =>
              have hstep := checkDirs_pc_le rest hints' (pc0 + r.1.length) r.2 li0 pc1 br1 li1
                accCol col hwalk
              have hbuf' := pushBytes_take_decodeBytes hsh hsl (Nat.le_trans hstep hpc1) hbuf
              have henc' : encodeDirectiveAt rc (fun s => lbls[s]?) pc0 br0 (.instr ins) = .ok r :=
                encodeDirectiveAt_mono (fun _ _ hl => hintLookup_sub_seenMap hseen hl) henc
              obtain ⟨out, hem, hout⟩ :=
                ih hints' (pc0 + r.1.length) r.2 li0 pc1 br1 li1 accCol col
                  (pushBytes buf r.1) hpc1 hcol hbuf' hwalk
              refine ⟨out, ?_, hout⟩
              unfold emitProgAux; dsimp only [bind, Except.bind]; rw [henc']; exact hem
            · cases hwalk
        | some sym =>
          rw [ht] at hwalk; dsimp only at hwalk
          cases hg : (if hh ≤ nL then t.get? hh else none) with
          | none => rw [hg] at hwalk; cases hwalk
          | some e =>
            rw [hg] at hwalk; dsimp only at hwalk
            cases henc : encodeDirectiveAt rc (fun _ => some e.off) pc0 br0 (.instr ins) with
            | error _ => rw [henc] at hwalk; cases hwalk
            | ok r =>
              rw [henc] at hwalk; dsimp only at hwalk
              split at hwalk
              · next hsl =>
                have hstep := checkDirs_pc_le rest hints' (pc0 + r.1.length) r.2 li0 pc1 br1 li1
                  ((sym, hh) :: accCol) col hwalk
                have hbuf' := pushBytes_take_decodeBytes hsh hsl (Nat.le_trans hstep hpc1) hbuf
                have hmem : (sym, hh) ∈ col :=
                  checkDirs_acc_subset rc t nL n rest hints' (pc0 + r.1.length) r.2 li0 pc1 br1 li1
                    ((sym, hh) :: accCol) col hwalk (sym, hh) List.mem_cons_self
                have hle : hh ≤ nL := by
                  by_cases hle : hh ≤ nL
                  · exact hle
                  · simp [hle] at hg
                have hgetT : t.get? hh = some e := by simpa [hle] using hg
                have hnm : sym = e.name := by
                  have h0 := hcol (sym, hh) hmem
                  dsimp only [LabelTree.name] at h0; rw [hgetT] at h0; exact h0
                have hpos : 1 ≤ hh := by cases hh with | zero => cases hgetT | succ _ => omega
                obtain ⟨e', hgetT', _, _, hlbl⟩ := hseen.1 hh hpos (Nat.lt_succ_of_le hle)
                rw [hgetT] at hgetT'; cases hgetT'
                have henc' :
                    encodeDirectiveAt rc (fun s => lbls[s]?) pc0 br0 (.instr ins) = .ok r := by
                  rw [encodeDirectiveAt_target_congr' (L' := fun _ => some e.off) ht
                    (by rw [hnm]; exact hlbl)]
                  exact henc
                obtain ⟨out, hem, hout⟩ :=
                  ih hints' (pc0 + r.1.length) r.2 li0 pc1 br1 li1 ((sym, hh) :: accCol) col
                    (pushBytes buf r.1) hpc1 hcol hbuf' hwalk
                refine ⟨out, ?_, hout⟩
                unfold emitProgAux; dsimp only [bind, Except.bind]; rw [henc']; exact hem
              · cases hwalk

private theorem entriesOk_seenMap_lookup {t : LabelTree} {nL : Nat}
    {lbls : Std.HashMap String Nat} (hseen : SeenMap t nL (nL + 1) lbls) :
    ∀ (es : List (String × Nat)) (hs : List Nat),
      entriesOk t nL es hs = true →
      (∀ p ∈ entryPairs es hs, p.1 = t.name p.2) →
      ∀ e ∈ es, lbls[e.1]? = some e.2
  | [], _, _, _, _, he => nomatch he
  | _ :: _, [], h, _, _, _ => by cases h
  | e0 :: es, h0 :: hs, h, hnm, e, he => by
    dsimp only [entriesOk] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨hle, hoff⟩, hrest⟩ := h
    rcases List.mem_cons.mp he with rfl | he'
    · cases hg : t.get? h0 with
      | none => rw [hg] at hoff; cases hoff
      | some en =>
        rw [hg] at hoff; simp only [Option.map_some, Option.some.injEq] at hoff
        have hpos : 1 ≤ h0 := by cases h0 with | zero => cases hg | succ _ => omega
        have hn0 : e.1 = en.name := by
          have := hnm (e.1, h0) List.mem_cons_self
          dsimp only [LabelTree.name] at this; rw [hg] at this; exact this
        obtain ⟨en', hg', _, _, hget⟩ := hseen.1 h0 hpos (Nat.lt_succ_of_le hle)
        rw [hg] at hg'; cases hg'; rw [hn0, ← hoff]; exact hget
    · exact entriesOk_seenMap_lookup hseen es hs hrest
        (fun p hp => hnm p (List.mem_cons_of_mem _ hp)) e he'

private theorem mapM_lbls_eq_entries {lbls : Std.HashMap String Nat} :
    ∀ (es : List (String × Nat)),
      (∀ e ∈ es, lbls[e.1]? = some e.2) →
      (es.map Prod.fst).mapM (fun g =>
        match lbls[g]? with
        | some off => Except.ok (g, off)
        | none => Except.error s!"assembleX64CodeImage: missing entry symbol '{g}'") = .ok es
  | [], _ => rfl
  | e :: rest, h => by
    simp only [List.map_cons, List.mapM_cons, bind, Except.bind,
      h e List.mem_cons_self,
      mapM_lbls_eq_entries rest (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    rfl

/-- **Pure Kernel Bridge (`CheckImageOk` → `assembleX64CodeImage`):** proves exact equality
`assembleX64CodeImage rc globals prog = .ok (CodeImage.ofNat .x86_64 n entries)` with zero
`HashMap` evaluation and zero `.text` `ByteArray` materialization. -/
public theorem assembleX64CodeImage_of_checkImageOk
    {rc : RelaxChoices} {prog : Kraken.X64.Program} {t : LabelTree} {nL n len : Nat}
    {entries : List (String × Nat)} {globals : List String}
    (hrc : rc.alignLoopHeaders = false)
    (hc : CheckImageOk rc prog t nL n len entries)
    (hmin : nL = 0 ∨ 1 < sortedLastKey t 1)
    (hval : CodeImage.checkValidNat n len entries globals = true)
    (hnames : entries.map Prod.fst = globals) :
    assembleX64CodeImage rc globals prog = .ok (CodeImage.ofNat .x86_64 n entries) := by
  have hsort1 : sortedFrom t nL 1 1 = true := sortedFrom_gt_one_of_zero hc.sorted_ok hmin
  obtain ⟨entryHints, hints, brFinal, col, hent, hwalk, hcol⟩ := hc.walk_exists
  obtain ⟨lbls, hp1, hseen⟩ :=
    pass1Aux_of_checkDirs hsort1 prog hints 0 0 1 len brFinal (nL + 1)
      (entryPairs entries entryHints) col {} (Nat.le_refl 1) hcol (seenMap_empty t nL) hwalk
  obtain ⟨out, hem, hout⟩ :=
    emitProgAux_of_checkDirs hc.shift_ok hseen prog hints 0 0 1 len brFinal (nL + 1)
      (entryPairs entries entryHints) col (ByteArray.emptyWithCapacity len) (Nat.le_refl len) hcol
      (by rfl) hwalk
  have hbl : byteLen n = len := byteLen_of_shiftRight_eq_one hc.shift_ok
  have houtEq : out = decodeByteArray n := by
    apply ByteArray.ext; apply Array.ext'
    rw [hout, decodeByteArray_data_toList,
      List.take_of_length_le (by rw [decodeBytes_length, hbl]; exact Nat.le_refl _)]
  have hp1' : pass1Layout rc prog = .ok (lbls, len) := hp1
  have hasmWith : assembleX64With rc prog none =
      .ok (CodeBlob.mkChecked .x86_64 (decodeByteArray n)) := by
    unfold assembleX64With; dsimp only [bind, Except.bind, placeEntryZero, pure, Except.pure]
    simp only [hrc, Bool.false_eq_true, ↓reduceIte]
    rw [hp1']; dsimp only
    simp only [hc.len_lt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hem, houtEq]
  obtain ⟨hsz, _, hlt40, hcv⟩ := CodeImage.checkValidNat_spec (arch := .x86_64) hval
  have hlt63 : (decodeByteArray n).size < 2 ^ 63 := by
    have h1 : (decodeByteArray n).size = len := hsz
    have h2 : maxCodeImageBytes < 2 ^ 63 := by decide
    omega
  have hentLbl : ∀ e ∈ entries, lbls[e.1]? = some e.2 :=
    entriesOk_seenMap_lookup hseen entries entryHints hent fun p hp =>
      hcol p (checkDirs_acc_subset rc t nL n prog hints 0 0 1 len brFinal (nL + 1)
        (entryPairs entries entryHints) col hwalk p hp)
  have hmapM : globals.mapM (fun g =>
      match lbls[g]? with
      | some off => Except.ok (g, off)
      | none =>
        Except.error s!"assembleX64CodeImage: missing entry symbol '{g}'") = .ok entries := by
    rw [← hnames]; exact mapM_lbls_eq_entries entries hentLbl
  unfold assembleX64CodeImage; dsimp only [bind, Except.bind]
  simp only [hrc, Bool.false_eq_true, ↓reduceIte]
  rw [hasmWith]; dsimp only
  rw [hp1']; dsimp only
  simp only [CodeBlob.mkChecked, hlt63, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  erw [hmapM]; dsimp only
  exact hcv

/-! ## 3. `Nat`-Literal `RoCodeImage`, Fast Structural Checkers & Master Existence Theorems -/

/-- `Nat`-literal-backed `RoCodeImage` whose `.text` is `decodeByteArray n` (never materialized in
the kernel). -/
@[expose] public def RoCodeImage.ofNat (arch : NativeArch) (n codeSize rodataOff : Nat)
    (entries : List (String × Nat))
    (roEntries : List (String × Nat × Nat × Nat))
    (roRelocs : List RoReloc) : RoCodeImage :=
  { arch, text := decodeByteArray n, codeSize, rodataOff, entries, roEntries, roRelocs }

public theorem RoCodeImage.ofNat_toCodeImage (arch : NativeArch) (n codeSize rodataOff : Nat)
    (entries : List (String × Nat)) (roEntries : List (String × Nat × Nat × Nat))
    (roRelocs : List RoReloc) :
    (RoCodeImage.ofNat arch n codeSize rodataOff entries roEntries roRelocs).toCodeImage =
      CodeImage.ofNat arch n entries := rfl

public theorem RoCodeImage.ofNat_text_size_of_shiftRight {arch : NativeArch}
    {n len codeSize rodataOff : Nat} {entries : List (String × Nat)}
    {roEntries : List (String × Nat × Nat × Nat)} {roRelocs : List RoReloc}
    (hsh : n >>> (8 * len) = 1) :
    (RoCodeImage.ofNat arch n codeSize rodataOff entries roEntries roRelocs).text.size = len :=
  CodeImage.ofNat_text_size_of_shiftRight (arch := arch) (entries := entries) hsh

public theorem RoCodeImage.ofNat_rodataList_of_shiftRight {arch : NativeArch}
    {n len codeSize rodataOff : Nat} {entries : List (String × Nat)}
    {roEntries : List (String × Nat × Nat × Nat)} {roRelocs : List RoReloc}
    (hsh : n >>> (8 * len) = 1) (hro : rodataOff ≤ len) :
    (RoCodeImage.ofNat arch n codeSize rodataOff entries roEntries roRelocs).rodataList =
      decodeBytesAux (n >>> (8 * rodataOff)) (len - rodataOff) := by
  have hbl : byteLen n = len := byteLen_of_shiftRight_eq_one hsh
  have hsz : (decodeByteArray n).size = len := by rw [decodeByteArray_size, hbl]
  change ((decodeByteArray n).extract rodataOff (decodeByteArray n).size).data.toList = _
  rw [hsz, byteArray_toList_extract, decodeByteArray_data_toList]
  exact slice_decodeBytesAux n (by omega)

/-- `Nat`-only version of `RoCodeImage.relocsValid` (never touches `text` bytes). -/
@[expose] public def relocsValidNat (len rodataOff : Nat)
    (entries : List (String × Nat)) (roEntries : List (String × Nat × Nat × Nat))
    (roRelocs : List RoReloc) (closedWorld : Bool := false) : Bool :=
  let roSz := len - rodataOff
  roRelocs.all (fun r =>
    decide (r.offset % 8 = 0 ∧ r.offset + 8 ≤ roSz) &&
    if r.isCode then !closedWorld || ((entries.find? (·.1 == r.target)).map (·.2)).isSome
    else ((roEntries.find? (·.1 == r.target)).map (·.2.1)).isSome) &&
  roRelocsPairwiseDisj roRelocs

/-- `Nat`-only version of `RoCodeImage.nxValid` (never touches `text` bytes). -/
@[expose] public def nxValidNat (len codeSize rodataOff : Nat)
    (entries : List (String × Nat)) (roEntries : List (String × Nat × Nat × Nat))
    (roRelocs : List RoReloc) (exports : List String) : Bool :=
  decide (codeSize ≤ rodataOff ∧ rodataOff ≤ len ∧ len < 2 ^ 63) &&
  exports.all (fun e => match (entries.find? (·.1 == e)).map (·.2) with
    | some off => decide (off < codeSize) | none => false) &&
  relocsValidNat len rodataOff entries roEntries roRelocs false

public theorem nxValid_of_nxValidNat {arch : NativeArch} {n len codeSize rodataOff : Nat}
    {entries : List (String × Nat)} {roEntries : List (String × Nat × Nat × Nat)}
    {roRelocs : List RoReloc} {exports : List String}
    (hsh : n >>> (8 * len) = 1)
    (h : nxValidNat len codeSize rodataOff entries roEntries roRelocs exports = true) :
    (RoCodeImage.ofNat arch n codeSize rodataOff entries roEntries roRelocs).nxValid exports =
      true := by
  have hsz : (RoCodeImage.ofNat arch n codeSize rodataOff entries roEntries roRelocs).text.size =
      len := RoCodeImage.ofNat_text_size_of_shiftRight hsh
  unfold RoCodeImage.nxValid RoCodeImage.relocsValid RoCodeImage.entry? RoCodeImage.roEntry?
  rw [hsz]
  exact h

/-- Exposed structural equality on `RoReloc` (avoids unexposed `instDecidableEqRoReloc` in
`module` mode). -/
@[expose] public def roRelocEqNat (a b : RoReloc) : Bool :=
  a.offset == b.offset && a.target == b.target &&
    a.addend == b.addend && a.isCode == b.isCode

private theorem roRelocEqNat_eq_decide (a b : RoReloc) :
    roRelocEqNat a b = decide (a = b) := by
  cases a; cases b
  apply Bool.eq_iff_iff.mpr
  simp [roRelocEqNat, Bool.and_eq_true, beq_iff_eq, and_assoc]

/-- Exposed `Nat`-friendly mirror of `relocMatchesAt` reducing cleanly in `module` mode. -/
@[expose] public def relocMatchesAtNat (relocs : List RoReloc) (r0 : RoReloc) : Bool :=
  relocs.any (fun r => roRelocEqNat r r0) &&
  relocs.all (fun r => roRelocEqNat r r0 || relocDisjoint r r0.offset (r0.offset + 8))

private theorem relocMatchesAtNat_eq (relocs : List RoReloc) (r0 : RoReloc) :
    relocMatchesAtNat relocs r0 = relocMatchesAt relocs r0 := by
  unfold relocMatchesAtNat relocMatchesAt
  have h1 : (fun r => roRelocEqNat r r0) = (fun r => decide (r = r0)) :=
    funext fun r => roRelocEqNat_eq_decide r r0
  have h2 : (fun r => roRelocEqNat r r0 || relocDisjoint r r0.offset (r0.offset + 8)) =
      (fun r => decide (r = r0) || relocDisjoint r r0.offset (r0.offset + 8)) :=
    funext fun r => by rw [roRelocEqNat_eq_decide]
  rw [h1, h2]

/-- `Nat`-only version of `checkRoItemsInImg` (operates directly on `roBytes` slice). -/
@[expose] public def checkRoItemsNat (entries : List (String × Nat))
    (roEntries : List (String × Nat × Nat × Nat)) (roRelocs : List RoReloc)
    (roBytes : List UInt8) : Nat → List RodataItem → Bool
  | _, [] => true
  | pos, .bytes d :: rest =>
    decide (pos + d.size ≤ roBytes.length) &&
    roRelocs.all (fun r => relocDisjoint r pos (pos + d.size)) &&
    ((roBytes.drop pos).take d.size == d.data.toList) &&
    checkRoItemsNat entries roEntries roRelocs roBytes (pos + d.size) rest
  | pos, .zero k :: rest =>
    decide (pos + k ≤ roBytes.length) &&
    roRelocs.all (fun r => relocDisjoint r pos (pos + k)) &&
    ((roBytes.drop pos).take k == List.replicate k 0) &&
    checkRoItemsNat entries roEntries roRelocs roBytes (pos + k) rest
  | pos, .fnPtr sym :: rest =>
    decide (pos + 8 ≤ roBytes.length) &&
    ((entries.find? (·.1 == sym)).map (·.2)).isSome &&
    relocMatchesAtNat roRelocs { offset := pos, target := sym, addend := 0, isCode := true } &&
    checkRoItemsNat entries roEntries roRelocs roBytes (pos + 8) rest
  | pos, .roPtr sym add :: rest =>
    decide (pos + 8 ≤ roBytes.length) &&
    ((entries.find? (·.1 == sym)).map (·.2)).isNone &&
    ((roEntries.find? (·.1 == sym)).map (·.2.1)).isSome &&
    relocMatchesAtNat roRelocs { offset := pos, target := sym, addend := add, isCode := false } &&
    checkRoItemsNat entries roEntries roRelocs roBytes (pos + 8) rest

/-- `Nat`-only version of `checkRoDefsInImgAt`. -/
@[expose] public def checkRoDefsNat (rodataOff : Nat) (entries : List (String × Nat))
    (roEntries : List (String × Nat × Nat × Nat)) (roRelocs : List RoReloc)
    (roBytes : List UInt8) : Nat → List RodataDef → Bool
  | _, [] => true
  | cursor, d :: ds =>
    match (roEntries.find? (·.1 == d.name)).map (·.2.1) with
    | none => false
    | some off =>
      let rel := off - rodataOff
      let sz := d.byteSize
      decide (0 < d.align ∧ 4096 % d.align = 0 ∧ off % d.align = 0 ∧
        rodataOff ≤ off ∧ cursor ≤ rel ∧ rel + sz ≤ roBytes.length) &&
      checkRoItemsNat entries roEntries roRelocs roBytes rel d.items &&
      checkRoDefsNat rodataOff entries roEntries roRelocs roBytes (rel + sz) ds

/-- `Nat`-only version of `checkRoImgConformsAt`: decodes ONLY the tiny `[rodataOff, len)` slice
via one native shift `n >>> (8 * rodataOff)`, never touching `.text` code bytes! -/
@[expose] public def checkRoImgConformsAtNat (n len rodataOff : Nat)
    (entries : List (String × Nat)) (roEntries : List (String × Nat × Nat × Nat))
    (roRelocs : List RoReloc) (ds : List RodataDef) : Bool :=
  decide (rodataOff ≤ len) &&
  listNodup (ds.map RodataDef.name) &&
  checkRoDefsNat rodataOff entries roEntries roRelocs
    (decodeBytesAux (n >>> (8 * rodataOff)) (len - rodataOff)) 0 ds

private theorem checkRoItemsNat_eq (arch : NativeArch) (n codeSize rodataOff : Nat)
    (entries : List (String × Nat)) (roEntries : List (String × Nat × Nat × Nat))
    (roRelocs : List RoReloc) (roBytes : List UInt8) :
    ∀ (pos : Nat) (items : List RodataItem),
      checkRoItemsInImg (RoCodeImage.ofNat arch n codeSize rodataOff entries roEntries roRelocs)
        roBytes pos items =
      checkRoItemsNat entries roEntries roRelocs roBytes pos items
  | _, [] => rfl
  | pos, .bytes d :: rest => by
    unfold checkRoItemsInImg checkRoItemsNat
    rw [checkRoItemsNat_eq arch n codeSize rodataOff entries roEntries roRelocs roBytes
      (pos + d.size) rest]; rfl
  | pos, .zero k :: rest => by
    unfold checkRoItemsInImg checkRoItemsNat
    rw [checkRoItemsNat_eq arch n codeSize rodataOff entries roEntries roRelocs roBytes
      (pos + k) rest]; rfl
  | pos, .fnPtr _ :: rest => by
    unfold checkRoItemsInImg checkRoItemsNat
    rw [relocMatchesAtNat_eq,
      checkRoItemsNat_eq arch n codeSize rodataOff entries roEntries roRelocs roBytes
        (pos + 8) rest]; rfl
  | pos, .roPtr _ _ :: rest => by
    unfold checkRoItemsInImg checkRoItemsNat
    rw [relocMatchesAtNat_eq,
      checkRoItemsNat_eq arch n codeSize rodataOff entries roEntries roRelocs roBytes
        (pos + 8) rest]; rfl

private theorem checkRoDefsNat_eq (arch : NativeArch) (n codeSize rodataOff : Nat)
    (entries : List (String × Nat)) (roEntries : List (String × Nat × Nat × Nat))
    (roRelocs : List RoReloc) (roBytes : List UInt8) :
    ∀ (cur : Nat) (ds : List RodataDef),
      checkRoDefsInImgAt (RoCodeImage.ofNat arch n codeSize rodataOff entries roEntries roRelocs)
        roBytes cur ds =
      checkRoDefsNat rodataOff entries roEntries roRelocs roBytes cur ds
  | _, [] => rfl
  | cur, d :: ds => by
    unfold checkRoDefsInImgAt checkRoDefsNat
    have hroE : (RoCodeImage.ofNat arch n codeSize rodataOff entries roEntries roRelocs).roEntry?
        d.name = (roEntries.find? (·.1 == d.name)).map (·.2.1) := rfl
    rw [hroE]
    cases (roEntries.find? (·.1 == d.name)).map (·.2.1) with
    | none => rfl
    | some off =>
      dsimp only
      rw [checkRoItemsNat_eq arch n codeSize rodataOff entries roEntries roRelocs roBytes,
        checkRoDefsNat_eq arch n codeSize rodataOff entries roEntries roRelocs roBytes]
      rfl

public theorem checkRoImgConformsAt_of_nat {arch : NativeArch} {n len codeSize rodataOff : Nat}
    {entries : List (String × Nat)} {roEntries : List (String × Nat × Nat × Nat)}
    {roRelocs : List RoReloc} {ds : List RodataDef}
    (hsh : n >>> (8 * len) = 1)
    (h : checkRoImgConformsAtNat n len rodataOff entries roEntries roRelocs ds = true) :
    checkRoImgConformsAt
      (RoCodeImage.ofNat arch n codeSize rodataOff entries roEntries roRelocs) ds = true := by
  have hro : rodataOff ≤ len := by
    unfold checkRoImgConformsAtNat at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1
  have hsz := RoCodeImage.ofNat_text_size_of_shiftRight (arch := arch) (codeSize := codeSize)
    (rodataOff := rodataOff) (entries := entries) (roEntries := roEntries)
    (roRelocs := roRelocs) hsh
  have hlist := RoCodeImage.ofNat_rodataList_of_shiftRight (arch := arch) (codeSize := codeSize)
    (rodataOff := rodataOff) (entries := entries) (roEntries := roEntries) (roRelocs := roRelocs)
    hsh hro
  unfold checkRoImgConformsAt
  rw [hsz, hlist, checkRoDefsNat_eq]
  exact h

/-- Generic positive in-bounds code-offset check on `RoCodeImage` (matches `checkSfCbOffsetsPos`
and `checkCodeOffsetsPos` definitionally). -/
@[expose] public def checkCodeOffsetsPosGen (img : RoCodeImage) (syms : List Sym) : Bool :=
  decide (img.codeSize ≤ img.text.size) &&
  syms.all fun s =>
    match img.entry? s with
    | some off => decide (0 < off ∧ off < img.codeSize)
    | none => false

/-- `Nat`-only version of `checkCodeOffsetsPosGen` (never touches `text` bytes). -/
@[expose] public def checkCodeOffsetsPosNat (len codeSize : Nat)
    (entries : List (String × Nat)) (syms : List Sym) : Bool :=
  decide (codeSize ≤ len) &&
  syms.all fun s =>
    match (entries.find? (·.1 == s)).map (·.2) with
    | some off => decide (0 < off ∧ off < codeSize)
    | none => false

public theorem checkCodeOffsetsPosGen_of_nat {arch : NativeArch} {n len codeSize rodataOff : Nat}
    {entries : List (String × Nat)} {roEntries : List (String × Nat × Nat × Nat)}
    {roRelocs : List RoReloc} {syms : List Sym}
    (hsh : n >>> (8 * len) = 1)
    (h : checkCodeOffsetsPosNat len codeSize entries syms = true) :
    checkCodeOffsetsPosGen
      (RoCodeImage.ofNat arch n codeSize rodataOff entries roEntries roRelocs) syms = true := by
  have hsz := RoCodeImage.ofNat_text_size_of_shiftRight (arch := arch) (codeSize := codeSize)
    (rodataOff := rodataOff) (entries := entries) (roEntries := roEntries)
    (roRelocs := roRelocs) hsh
  unfold checkCodeOffsetsPosGen RoCodeImage.entry?
  rw [hsz]; exact h

/-- **Master General Sharded `RoCodeImage` Assembly Theorem (`<= std3`, `0` `HashMap` eval, `0`
`.text` `ByteArray` materialization):** lifts a sharded `DirChainOk` on `codeChunks ++ roChunks`
directly into an exact `assembleX64RoCodeImage rc globals code ds = .ok img` witness. -/
public theorem assembleX64RoCodeImage_of_sharded
    {rc : RelaxChoices} {globals : List String} {code : Kraken.X64.Program}
    {codeChunks roChunks : List Kraken.X64.Program} {ds : List RodataDef}
    {roStart : Nat} {roDirs : Kraken.X64.Program}
    {roEntries : List (String × Nat × Nat × Nat)} {roRelocs : List RoReloc}
    {t : LabelTree} {nL n codeSize len brCode liCode brEnd : Nat}
    {allEntries fnEntries : List (String × Nat)} {entryHints : List Nat}
    (hrc : rc.alignLoopHeaders = false)
    (hcode : code = codeChunks.flatten)
    (hroDirs : roDirs = roChunks.flatten)
    (hpack : packRodataDirsX64 codeSize ds = .ok (roStart, roDirs, roEntries, roRelocs))
    (hdo : isDataOnlyProg roDirs = true)
    (hsh : n >>> (8 * len) = 1)
    (hsort : sortedFrom t nL 1 0 = true)
    (hmin : nL = 0 ∨ 1 < sortedLastKey t 1)
    (hent : entriesOk t nL allEntries entryHints = true)
    (hentNames : entryPairs allEntries entryHints = ImageWitness.expectedOf t entryHints)
    (hcodeChain : DirChainOk rc t nL n codeChunks 0 codeSize 0 brCode 1 liCode)
    (hroChain : DirChainOk rc t nL n roChunks codeSize len brCode brEnd liCode (nL + 1))
    (hvalFull : CodeImage.checkValidNat n len allEntries (globals ++ roEntries.map (·.1)) = true)
    (hnamesFull : allEntries.map Prod.fst = globals ++ roEntries.map (·.1))
    (hszEq : len = codeSize + dataOnlySize roDirs)
    (hroOffs : roEntries.all
      (fun e => (allEntries.find? (·.1 == e.1)).map (·.2) == some e.2.1) = true)
    (hfnEntries : globals.mapM (fun g =>
      match (allEntries.find? (·.1 == g)).map (·.2) with
      | some off => Except.ok (g, off)
      | none => Except.error s!"assembleX64RoCodeImage: missing entry '{g}'") = .ok fnEntries)
    (hnx : nxValidNat len codeSize roStart fnEntries roEntries roRelocs globals = true) :
    let img := RoCodeImage.ofNat .x86_64 n codeSize roStart fnEntries roEntries roRelocs
    assembleX64RoCodeImage rc globals code ds = .ok img ∧
    img.nxValid globals = true := by
  have hsort1 : sortedFrom t nL 1 1 = true := sortedFrom_gt_one_of_zero hsort hmin
  obtain ⟨lblsCode, hp1Code⟩ := pass1Layout_of_dirChainOk hcode hsort1 hcodeChain
  have hfullProg : code ++ roDirs = (codeChunks ++ roChunks).flatten := by
    rw [List.flatten_append, hcode, hroDirs]
  have hfullChain : DirChainOk rc t nL n (codeChunks ++ roChunks) 0 len 0 brEnd 1 (nL + 1) :=
    dirChainOk_append hcodeChain hroChain
  obtain ⟨hszFull, _, hlt40, _⟩ := CodeImage.checkValidNat_spec (arch := .x86_64) hvalFull
  have hlen64 : len < 2 ^ 64 := Nat.lt_trans hlt40 (by decide)
  have hcFull : CheckImageOk rc (code ++ roDirs) t nL n len allEntries :=
    CheckImageOk.of_chain hfullProg hsh hlen64 hsort hent hentNames hfullChain
  have hasmFull : assembleX64CodeImage rc (globals ++ roEntries.map (·.1)) (code ++ roDirs) =
      .ok (CodeImage.ofNat .x86_64 n allEntries) :=
    assembleX64CodeImage_of_checkImageOk hrc hcFull hmin hvalFull hnamesFull
  have hnxImg := nxValid_of_nxValidNat (arch := .x86_64) (codeSize := codeSize)
    (rodataOff := roStart) (entries := fnEntries) (roEntries := roEntries) (roRelocs := roRelocs)
    (exports := globals) hsh hnx
  refine ⟨?_, hnxImg⟩
  unfold assembleX64RoCodeImage; dsimp only [bind, Except.bind]
  rw [hp1Code]; dsimp only
  rw [hpack]; dsimp only
  simp only [hdo, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [hasmFull]; dsimp only
  have hszBne : ((CodeImage.ofNat .x86_64 n allEntries).text.size !=
      codeSize + dataOnlySize roDirs) = false := by
    rw [hszFull, hszEq]; simp
  simp only [hszBne, Bool.false_eq_true, ↓reduceIte, CodeImage.ofNat_entry?, hroOffs, Bool.not_true]
  erw [hfnEntries]; dsimp only
  change (if (RoCodeImage.ofNat .x86_64 n codeSize roStart fnEntries roEntries roRelocs).nxValid
      globals = true then _ else _) = _
  rw [hnxImg]; rfl

/-- **All-6-Conjuncts Sharded `RoCodeImage` Existence Theorem (`<= std3`):** simultaneously proves
`assembleX64RoCodeImage = .ok img`, `img.toCodeImage.checkValid = .ok img.toCodeImage`,
`img.nxValid = true`, `checkRoImgConformsAt img ds = true`, plus both positive-offset checks (e.g.
SingleFile callbacks + extra native-bin symbols), matching all 6 conjuncts of `lkSfNbX64Built`! -/
public theorem exists_roCodeImage_built6_of_sharded
    {rc : RelaxChoices} {globals : List String} {code : Kraken.X64.Program}
    {codeChunks roChunks : List Kraken.X64.Program} {ds : List RodataDef}
    {roStart : Nat} {roDirs : Kraken.X64.Program}
    {roEntries : List (String × Nat × Nat × Nat)} {roRelocs : List RoReloc}
    {t : LabelTree} {nL n codeSize len brCode liCode brEnd : Nat}
    {allEntries fnEntries : List (String × Nat)} {entryHints : List Nat}
    {symsA symsB : List Sym}
    (hrc : rc.alignLoopHeaders = false)
    (hcode : code = codeChunks.flatten)
    (hroDirs : roDirs = roChunks.flatten)
    (hpack : packRodataDirsX64 codeSize ds = .ok (roStart, roDirs, roEntries, roRelocs))
    (hdo : isDataOnlyProg roDirs = true)
    (hsh : n >>> (8 * len) = 1)
    (hsort : sortedFrom t nL 1 0 = true)
    (hmin : nL = 0 ∨ 1 < sortedLastKey t 1)
    (hent : entriesOk t nL allEntries entryHints = true)
    (hentNames : entryPairs allEntries entryHints = ImageWitness.expectedOf t entryHints)
    (hcodeChain : DirChainOk rc t nL n codeChunks 0 codeSize 0 brCode 1 liCode)
    (hroChain : DirChainOk rc t nL n roChunks codeSize len brCode brEnd liCode (nL + 1))
    (hvalFull : CodeImage.checkValidNat n len allEntries (globals ++ roEntries.map (·.1)) = true)
    (hnamesFull : allEntries.map Prod.fst = globals ++ roEntries.map (·.1))
    (hszEq : len = codeSize + dataOnlySize roDirs)
    (hroOffs : roEntries.all
      (fun e => (allEntries.find? (·.1 == e.1)).map (·.2) == some e.2.1) = true)
    (hfnEntries : globals.mapM (fun g =>
      match (allEntries.find? (·.1 == g)).map (·.2) with
      | some off => Except.ok (g, off)
      | none => Except.error s!"assembleX64RoCodeImage: missing entry '{g}'") = .ok fnEntries)
    (hnx : nxValidNat len codeSize roStart fnEntries roEntries roRelocs globals = true)
    (hvalFn : CodeImage.checkValidNat n len fnEntries globals = true)
    (hconf : checkRoImgConformsAtNat n len roStart fnEntries roEntries roRelocs ds = true)
    (hposA : checkCodeOffsetsPosNat len codeSize fnEntries symsA = true)
    (hposB : checkCodeOffsetsPosNat len codeSize fnEntries symsB = true) :
    let img := RoCodeImage.ofNat .x86_64 n codeSize roStart fnEntries roEntries roRelocs
    assembleX64RoCodeImage rc globals code ds = .ok img ∧
    img.toCodeImage.checkValid globals = .ok img.toCodeImage ∧
    img.nxValid globals = true ∧
    checkRoImgConformsAt img ds = true ∧
    checkCodeOffsetsPosGen img symsA = true ∧
    checkCodeOffsetsPosGen img symsB = true ∧
    img.rodataOff = roStart ∧
    img.text.size = len ∧
    img.roRelocs = roRelocs := by
  obtain ⟨hasm, hnxImg⟩ :=
    assembleX64RoCodeImage_of_sharded hrc hcode hroDirs hpack hdo hsh hsort hmin hent hentNames
      hcodeChain hroChain hvalFull hnamesFull hszEq hroOffs hfnEntries hnx
  have hcv := (CodeImage.checkValidNat_spec (arch := .x86_64) hvalFn).2.2.2
  have hcf := checkRoImgConformsAt_of_nat (arch := .x86_64) (codeSize := codeSize) hsh hconf
  have hpA := checkCodeOffsetsPosGen_of_nat (arch := .x86_64) (rodataOff := roStart)
    (roEntries := roEntries) (roRelocs := roRelocs) hsh hposA
  have hpB := checkCodeOffsetsPosGen_of_nat (arch := .x86_64) (rodataOff := roStart)
    (roEntries := roEntries) (roRelocs := roRelocs) hsh hposB
  have hsz := RoCodeImage.ofNat_text_size_of_shiftRight (arch := .x86_64) (codeSize := codeSize)
    (rodataOff := roStart) (entries := fnEntries) (roEntries := roEntries)
    (roRelocs := roRelocs) hsh
  exact ⟨hasm, hcv, hnxImg, hcf, hpA, hpB, rfl, hsz, rfl⟩

/-- Pure helper for `1 < k` proved by kernel `Nat.ble 2 k = true`. -/
public theorem nat_one_lt_of_ble {k : Nat} (h : Nat.ble 2 k = true) : 1 < k :=
  Nat.lt_of_succ_le (Nat.le_of_ble_eq_true h)

/-- Helper combining `List.flatten` of a singleton list. -/
public theorem roChain_flatten_singleton {α : Type} (x : List α) : x = [x].flatten := by
  simp

#assert_std3 nat_one_lt_of_ble
#assert_std3 roChain_flatten_singleton
#assert_std3 sortedFrom_gt_one_of_zero
#assert_std3 dirChainOk_sound_pub
#assert_std3 dirChainOk_append
#assert_std3 pass1Layout_of_dirChainOk
#assert_std3 assembleX64CodeImage_of_checkImageOk
#assert_std3 RoCodeImage.ofNat_toCodeImage
#assert_std3 RoCodeImage.ofNat_text_size_of_shiftRight
#assert_std3 RoCodeImage.ofNat_rodataList_of_shiftRight
#assert_std3 nxValid_of_nxValidNat
#assert_std3 checkRoImgConformsAt_of_nat
#assert_std3 checkCodeOffsetsPosGen_of_nat
#assert_std3 assembleX64RoCodeImage_of_sharded
#assert_std3 exists_roCodeImage_built6_of_sharded

end LeanQbeTest.T.Lk4fSingleFileRoImgExistBase
