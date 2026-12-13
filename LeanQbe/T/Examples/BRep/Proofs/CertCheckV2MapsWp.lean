/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.CertCheckV2
public import LeanQbe.T.Examples.BRep.Spec.CertCheckV2
import LeanQbe.T.Examples.BRep.Proofs.CertCheckV2Wp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2 WP Proofs — Cond2/Cond3 Sheet & Face Bijection Maps + Full `CertCheckV2` `SegCert`
  (`BRep/Proofs/CertCheckV2MapsWp.lean`)

Completes all `5` pure-GPR dual-arch proof-carrying verifiers in `BRep/Src/CertCheckV2.lean`
(`<= std3`, `0 sorry`, `#assert_std3`):
* `brep_check_disjoint_sheet_map_wp` (`3`)
* `brep_check_uv_face_cover_wp` (`5`)
* `brepCertCheckV2SegCert` (all `5/5` functions!)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Src.CertCheckV2
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## Private Load & Filter-Length Helpers -/

private theorem bv32_zext64_toNat_m (n : Nat) (hn : n < 2 ^ 32) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 n)).toNat = n := by
  have : (BitVec.zeroExtend 64 (BitVec.ofNat 32 n)).toNat = (n % 2 ^ 32) % 2 ^ 64 := by
    simp [BitVec.zeroExtend, BitVec.toNat_setWidth]
  rw [this, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)]

private theorem wp_load32_m {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a : BitVec 64} {v : BitVec 32} {k : BitVec 32 → Expr Val Cont rs}
    (h : loadVal m i32 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i32 (Arg.var a) k) m := ⟨v, h, hk⟩

private theorem filter_take_succ_len {α : Type} (p : α → Bool) (xs : List α)
    (i : Nat) (hi : i < xs.length) :
    ((xs.take (i + 1)).filter p).length =
      ((xs.take i).filter p).length + (if p (xs[i]'hi) then 1 else 0) := by
  rw [List.take_succ_eq_append_getElem hi, List.filter_append, List.length_append]
  cases hp : p (xs[i]'hi) <;> simp [hp]

private theorem sheetMapArrayAt_split {p : BitVec 64} :
    ∀ (es : List SheetMapEntryModel) (i : Nat) (hi : i < es.length),
      SheetMapArrayAt p es =
        (SheetMapEntryAt (p + BitVec.ofNat 64 (32 * i)) (es[i]'hi) ⋆
         (SheetMapArrayAt p (es.take i) ⋆
          SheetMapArrayAt (p + BitVec.ofNat 64 (32 * (i + 1))) (es.drop (i + 1))))
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | e :: rest, 0, _ => by
      funext m; simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero,
        List.take_zero, List.drop_succ_cons, List.drop_zero, SheetMapArrayAt]
      change (SheetMapEntryAt p e ⋆ SheetMapArrayAt (p + 32#64) rest) m =
        (SheetMapEntryAt p e ⋆ (emp ⋆ SheetMapArrayAt (p + 32#64) rest)) m
      exact propext ⟨fun hx => by fperm hx, fun hx => by fperm hx⟩
  | e :: rest, i + 1, hi => by
      have ih := sheetMapArrayAt_split (p := p + 32#64) rest i (Nat.lt_of_succ_lt_succ hi)
      funext m
      have h1 : p + 32#64 + BitVec.ofNat 64 (32 * i) = p + BitVec.ofNat 64 (32 * (i + 1)) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
      have h2 : p + 32#64 + BitVec.ofNat 64 (32 * (i + 1)) =
          p + BitVec.ofNat 64 (32 * (i + 1 + 1)) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
      simp only [List.getElem_cons_succ, List.take_succ_cons, List.drop_succ_cons]
      change (SheetMapEntryAt p e ⋆ SheetMapArrayAt (p + 32#64) rest) m =
        (SheetMapEntryAt (p + BitVec.ofNat 64 (32 * (i + 1)))
          (rest[i]'(Nat.lt_of_succ_lt_succ hi)) ⋆
         ((SheetMapEntryAt p e ⋆ SheetMapArrayAt (p + 32#64) (rest.take i)) ⋆
          SheetMapArrayAt (p + BitVec.ofNat 64 (32 * (i + 1 + 1))) (rest.drop (i + 1)))) m
      rw [ih, h1, h2]
      exact propext ⟨fun hx => by fperm hx, fun hx => by fperm hx⟩

private theorem sheetMapArrayAt_loads {p : BitVec 64} {es : List SheetMapEntryModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (SheetMapArrayAt p es ⋆ R) m) (k : BitVec 64) (hk : k.toNat < es.length) :
    let e := es[k.toNat]'hk
    let q := p + k * (32 : BitVec 64)
    e.originShell < 2 ^ 32 ∧ e.originSheet < 2 ^ 32 ∧ e.inOther < 2 ^ 32 ∧ e.kept < 2 ^ 32 ∧
    e.outSheet < 2 ^ 32 ∧ e.flipOrient < 2 ^ 32 ∧ e.rayInA < 2 ^ 32 ∧ e.rayInC < 2 ^ 32 ∧
    loadVal m i32 q = some (BitVec.ofNat 32 e.originShell) ∧
    loadVal m i32 (q + 4#64) = some (BitVec.ofNat 32 e.originSheet) ∧
    loadVal m i32 (q + 8#64) = some (BitVec.ofNat 32 e.inOther) ∧
    loadVal m i32 (q + 12#64) = some (BitVec.ofNat 32 e.kept) ∧
    loadVal m i32 (q + 16#64) = some (BitVec.ofNat 32 e.outSheet) ∧
    loadVal m i32 (q + 20#64) = some (BitVec.ofNat 32 e.flipOrient) ∧
    loadVal m i32 (q + 24#64) = some (BitVec.ofNat 32 e.rayInA) ∧
    loadVal m i32 (q + 28#64) = some (BitVec.ofNat 32 e.rayInC) := by
  dsimp only
  have hptr : p + k * (32 : BitVec 64) = p + BitVec.ofNat 64 (32 * k.toNat) := by
    congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
  rw [hptr]
  let q := p + BitVec.ofNat 64 (32 * k.toNat)
  have hsp := sheetMapArrayAt_split (p := p) es k.toNat hk
  have hm1 : (SheetMapEntryAt q (es[k.toNat]'hk) ⋆
      (SheetMapArrayAt p (es.take k.toNat) ⋆
       SheetMapArrayAt (p + BitVec.ofNat 64 (32 * (k.toNat + 1)))
         (es.drop (k.toNat + 1)) ⋆ R)) m := by
    rw [hsp] at hm; fperm hm
  rcases sep_iff.mp hm1 with ⟨mE, mR, hd, hu, ⟨h0, h1, h2, h3, h4, h5, h6, h7, hArr⟩, hmR⟩
  have harr : (array (t := i32) q
      [ BitVec.ofNat 32 (es[k.toNat]'hk).originShell, BitVec.ofNat 32 (es[k.toNat]'hk).originSheet
      , BitVec.ofNat 32 (es[k.toNat]'hk).inOther, BitVec.ofNat 32 (es[k.toNat]'hk).kept
      , BitVec.ofNat 32 (es[k.toNat]'hk).outSheet, BitVec.ofNat 32 (es[k.toNat]'hk).flipOrient
      , BitVec.ofNat 32 (es[k.toNat]'hk).rayInA, BitVec.ofNat 32 (es[k.toNat]'hk).rayInC ] ⋆
      (SheetMapArrayAt p (es.take k.toNat) ⋆
       SheetMapArrayAt (p + BitVec.ofNat 64 (32 * (k.toNat + 1)))
         (es.drop (k.toNat + 1)) ⋆ R)) m :=
    sep_iff.mpr ⟨mE, mR, hd, hu, hArr, hmR⟩
  refine ⟨h0, h1, h2, h3, h4, h5, h6, h7, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Ty.bytes, Ty.size, i32] using
      loadVal_array (t := i32) (i := 0) (by decide) (by simp) harr
  · simpa [Ty.bytes, Ty.size, i32] using
      loadVal_array (t := i32) (i := 1) (by decide) (by simp) harr
  · simpa [Ty.bytes, Ty.size, i32] using
      loadVal_array (t := i32) (i := 2) (by decide) (by simp) harr
  · simpa [Ty.bytes, Ty.size, i32] using
      loadVal_array (t := i32) (i := 3) (by decide) (by simp) harr
  · simpa [Ty.bytes, Ty.size, i32] using
      loadVal_array (t := i32) (i := 4) (by decide) (by simp) harr
  · simpa [Ty.bytes, Ty.size, i32] using
      loadVal_array (t := i32) (i := 5) (by decide) (by simp) harr
  · simpa [Ty.bytes, Ty.size, i32] using
      loadVal_array (t := i32) (i := 6) (by decide) (by simp) harr
  · simpa [Ty.bytes, Ty.size, i32] using
      loadVal_array (t := i32) (i := 7) (by decide) (by simp) harr

private theorem faceMapArrayAt_split {p : BitVec 64} :
    ∀ (es : List FaceMapEntryModel) (i : Nat) (hi : i < es.length),
      FaceMapArrayAt p es =
        (FaceMapEntryAt (p + BitVec.ofNat 64 (32 * i)) (es[i]'hi) ⋆
         (FaceMapArrayAt p (es.take i) ⋆
          FaceMapArrayAt (p + BitVec.ofNat 64 (32 * (i + 1))) (es.drop (i + 1))))
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | e :: rest, 0, _ => by
      funext m; simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero,
        List.take_zero, List.drop_succ_cons, List.drop_zero, FaceMapArrayAt]
      change (FaceMapEntryAt p e ⋆ FaceMapArrayAt (p + 32#64) rest) m =
        (FaceMapEntryAt p e ⋆ (emp ⋆ FaceMapArrayAt (p + 32#64) rest)) m
      exact propext ⟨fun hx => by fperm hx, fun hx => by fperm hx⟩
  | e :: rest, i + 1, hi => by
      have ih := faceMapArrayAt_split (p := p + 32#64) rest i (Nat.lt_of_succ_lt_succ hi)
      funext m
      have h1 : p + 32#64 + BitVec.ofNat 64 (32 * i) = p + BitVec.ofNat 64 (32 * (i + 1)) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
      have h2 : p + 32#64 + BitVec.ofNat 64 (32 * (i + 1)) =
          p + BitVec.ofNat 64 (32 * (i + 1 + 1)) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
      simp only [List.getElem_cons_succ, List.take_succ_cons, List.drop_succ_cons]
      change (FaceMapEntryAt p e ⋆ FaceMapArrayAt (p + 32#64) rest) m =
        (FaceMapEntryAt (p + BitVec.ofNat 64 (32 * (i + 1)))
          (rest[i]'(Nat.lt_of_succ_lt_succ hi)) ⋆
         ((FaceMapEntryAt p e ⋆ FaceMapArrayAt (p + 32#64) (rest.take i)) ⋆
          FaceMapArrayAt (p + BitVec.ofNat 64 (32 * (i + 1 + 1))) (rest.drop (i + 1)))) m
      rw [ih, h1, h2]
      exact propext ⟨fun hx => by fperm hx, fun hx => by fperm hx⟩

private theorem faceMapArrayAt_loads {p : BitVec 64} {es : List FaceMapEntryModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FaceMapArrayAt p es ⋆ R) m) (k : BitVec 64) (hk : k.toNat < es.length) :
    let e := es[k.toNat]'hk
    let q := p + k * (32 : BitVec 64)
    e.originShell < 2 ^ 32 ∧ e.originFace < 2 ^ 32 ∧ e.inOther < 2 ^ 32 ∧ e.kept < 2 ^ 32 ∧
    e.outFace < 2 ^ 32 ∧ e.flipOrient < 2 ^ 32 ∧ e.uvLoopsOk < 2 ^ 32 ∧ e.noCrossOk < 2 ^ 32 ∧
    loadVal m i32 q = some (BitVec.ofNat 32 e.originShell) ∧
    loadVal m i32 (q + 4#64) = some (BitVec.ofNat 32 e.originFace) ∧
    loadVal m i32 (q + 8#64) = some (BitVec.ofNat 32 e.inOther) ∧
    loadVal m i32 (q + 12#64) = some (BitVec.ofNat 32 e.kept) ∧
    loadVal m i32 (q + 16#64) = some (BitVec.ofNat 32 e.outFace) ∧
    loadVal m i32 (q + 20#64) = some (BitVec.ofNat 32 e.flipOrient) ∧
    loadVal m i32 (q + 24#64) = some (BitVec.ofNat 32 e.uvLoopsOk) ∧
    loadVal m i32 (q + 28#64) = some (BitVec.ofNat 32 e.noCrossOk) := by
  dsimp only
  have hptr : p + k * (32 : BitVec 64) = p + BitVec.ofNat 64 (32 * k.toNat) := by
    congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
  rw [hptr]
  let q := p + BitVec.ofNat 64 (32 * k.toNat)
  have hsp := faceMapArrayAt_split (p := p) es k.toNat hk
  have hm1 : (FaceMapEntryAt q (es[k.toNat]'hk) ⋆
      (FaceMapArrayAt p (es.take k.toNat) ⋆
       FaceMapArrayAt (p + BitVec.ofNat 64 (32 * (k.toNat + 1)))
         (es.drop (k.toNat + 1)) ⋆ R)) m := by
    rw [hsp] at hm; fperm hm
  rcases sep_iff.mp hm1 with ⟨mE, mR, hd, hu, ⟨h0, h1, h2, h3, h4, h5, h6, h7, hArr⟩, hmR⟩
  have harr : (array (t := i32) q
      [ BitVec.ofNat 32 (es[k.toNat]'hk).originShell, BitVec.ofNat 32 (es[k.toNat]'hk).originFace
      , BitVec.ofNat 32 (es[k.toNat]'hk).inOther, BitVec.ofNat 32 (es[k.toNat]'hk).kept
      , BitVec.ofNat 32 (es[k.toNat]'hk).outFace, BitVec.ofNat 32 (es[k.toNat]'hk).flipOrient
      , BitVec.ofNat 32 (es[k.toNat]'hk).uvLoopsOk, BitVec.ofNat 32 (es[k.toNat]'hk).noCrossOk ] ⋆
      (FaceMapArrayAt p (es.take k.toNat) ⋆
       FaceMapArrayAt (p + BitVec.ofNat 64 (32 * (k.toNat + 1)))
         (es.drop (k.toNat + 1)) ⋆ R)) m :=
    sep_iff.mpr ⟨mE, mR, hd, hu, hArr, hmR⟩
  refine ⟨h0, h1, h2, h3, h4, h5, h6, h7, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Ty.bytes, Ty.size, i32] using
      loadVal_array (t := i32) (i := 0) (by decide) (by simp) harr
  · simpa [Ty.bytes, Ty.size, i32] using
      loadVal_array (t := i32) (i := 1) (by decide) (by simp) harr
  · simpa [Ty.bytes, Ty.size, i32] using
      loadVal_array (t := i32) (i := 2) (by decide) (by simp) harr
  · simpa [Ty.bytes, Ty.size, i32] using
      loadVal_array (t := i32) (i := 3) (by decide) (by simp) harr
  · simpa [Ty.bytes, Ty.size, i32] using
      loadVal_array (t := i32) (i := 4) (by decide) (by simp) harr
  · simpa [Ty.bytes, Ty.size, i32] using
      loadVal_array (t := i32) (i := 5) (by decide) (by simp) harr
  · simpa [Ty.bytes, Ty.size, i32] using
      loadVal_array (t := i32) (i := 6) (by decide) (by simp) harr
  · simpa [Ty.bytes, Ty.size, i32] using
      loadVal_array (t := i32) (i := 7) (by decide) (by simp) harr

private theorem bv32_zext64_eq_m (x y : Nat) (hx : x < 2 ^ 32) (hy : y < 2 ^ 64)
    (heq : BitVec.zeroExtend 64 (BitVec.ofNat 32 x) = BitVec.ofNat 64 y) : x = y := by
  have h1 := congrArg BitVec.toNat heq
  rw [bv32_zext64_toNat_m _ hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hy] at h1; exact h1

private theorem bv32_zext64_ne_m (x y : Nat) (hx : x < 2 ^ 32) (hy : y < 2 ^ 64)
    (hne : BitVec.zeroExtend 64 (BitVec.ofNat 32 x) ≠ BitVec.ofNat 64 y) : x ≠ y := by
  intro heq; apply hne; apply BitVec.eq_of_toNat_eq
  rw [bv32_zext64_toNat_m _ hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hy]; exact heq

private def UvFaceEntryOk (opNat : Nat) (entries : List FaceMapEntryModel)
    (j : Nat) (hjL : j < entries.length) : Prop :=
  let e := entries[j]'hjL
  e.originShell ≤ 1 ∧ e.inOther ≤ 3 ∧ e.kept ≤ 1 ∧ e.flipOrient ≤ 1 ∧
  e.uvLoopsOk = 1 ∧ e.noCrossOk = 1 ∧
  (e.kept = 1 → e.outFace = ((entries.take j).filter fun x => x.kept == 1).length) ∧
  (e.kept = 1 ↔
    match opNat with
    | 0 => e.inOther = 0 ∨ (e.inOther = 2 ∧ e.originShell = 0)
    | 1 => e.inOther = 1 ∨ (e.inOther = 2 ∧ e.originShell = 0)
    | _ => (e.originShell = 0 ∧ (e.inOther = 0 ∨ e.inOther = 3)) ∨
           (e.originShell = 1 ∧ e.inOther = 1)) ∧
  (e.flipOrient = 1 ↔ opNat = 2 ∧ e.originShell = 1 ∧ e.inOther = 1)

private def SheetMapEntryOk (opNat nA : Nat) (entries : List SheetMapEntryModel)
    (j : Nat) (hjL : j < entries.length) : Prop :=
  let e := entries[j]'hjL
  (j < nA → e.originShell = 0 ∧ e.originSheet = j) ∧
  (nA ≤ j → e.originShell = 1 ∧ e.originSheet = j - nA) ∧
  e.inOther ≤ 1 ∧ e.kept ≤ 1 ∧ e.flipOrient ≤ 1 ∧
  e.rayInA ≤ 1 ∧ e.rayInC ≤ 1 ∧
  e.rayInA = (if e.originShell = 0 then 1 else e.inOther) ∧
  decide (e.rayInC = 1) =
    regOpBitBool opNat (decide (e.rayInA = 1))
      (decide ((if e.originShell = 0 then e.inOther else 1) = 1)) ∧
  (e.kept = 1 → e.outSheet = ((entries.take j).filter fun x => x.kept == 1).length) ∧
  (e.kept = 1 ↔
    match opNat with
    | 0 => e.inOther = 0
    | 1 => e.inOther = 1
    | _ => if e.originShell = 0 then e.inOther = 0 else e.inOther = 1) ∧
  (e.flipOrient = 1 ↔ opNat = 2 ∧ e.originShell = 1 ∧ e.inOther = 1)

private theorem exists_take_succ_iff {α : Type} {P : α → Prop} {xs : List α} {i : Nat}
    (hi : i < xs.length) :
    (∃ x ∈ xs.take (i + 1), P x) ↔ (∃ x ∈ xs.take i, P x) ∨ P (xs[i]'hi) := by
  rw [List.take_succ_eq_append_getElem hi]
  constructor
  · rintro ⟨x, hx, hPx⟩
    rcases List.mem_append.mp hx with hL | hR
    · exact Or.inl ⟨x, hL, hPx⟩
    · rw [List.mem_singleton] at hR; subst hR; exact Or.inr hPx
  · rintro (⟨x, hx, hPx⟩ | hPi)
    · exact ⟨x, List.mem_append_left _ hx, hPx⟩
    · exact ⟨xs[i]'hi, List.mem_append_right _ (List.mem_singleton.mpr rfl), hPi⟩

private theorem bv64_union_pos_of_ne {op nC : BitVec 64}
    (h : (op = 0#64 ∧ nC ≠ 0#64) ∨ op ≠ 0#64) : op.toNat = 0 → 0 < nC.toNat := by
  intro hop0
  rcases h with ⟨_, hne⟩ | hne
  · have : nC.toNat ≠ 0 := fun h0 => hne (BitVec.eq_of_toNat_eq h0)
    omega
  · exact absurd (BitVec.eq_of_toNat_eq (by simpa using hop0)) hne

/-! ## 1. `brep_check_uv_face_cover_wp` (`5`) -/

set_option maxHeartbeats 600000 in
public theorem brep_check_uv_face_cover_wp (Γ : Env) :
    ∀ xs m Q X, brepCheckUvFaceCoverSpec xs m Q X →
      Func.wp Γ brep_check_uv_face_cover.body xs m Q X := by
  dsimp [brep_check_uv_face_cover]
  rintro ⟨op, fmapPtr, nFmap, nFacesC, ⟨⟩⟩ m Q X ⟨entries, R, hLen, hLen56, hm, hQ⟩
  unfold Func.wp brep_check_uv_face_cover_body
  sym =>
    fsteps_nogrp
    all_goals try (ftactic =>
      first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
    ftactic =>
      have hopLe : op.toNat ≤ 2 := by
        have : ¬ (2 : BitVec 64).toNat < op.toNat := by assumption
        have h2 : (2 : BitVec 64).toNat = 2 := rfl; omega
      have hFmapPos : 0 < nFmap.toNat := by
        have hne : nFmap ≠ 0#64 := by assumption
        have : nFmap.toNat ≠ 0 := fun h0 => hne (BitVec.eq_of_toNat_eq h0)
        omega
      apply wp_join_group (ts := [])
        (P := fun () ml => m = ml ∧ (op.toNat = 0 → 0 < nFacesC.toNat))
      · rintro _Ju ⟨⟩ ml ⟨rfl, hUnionPos⟩
        dsimp only [Blocks.get]
        sym =>
          fsteps_nogrp
          ftactic =>
        floop_inv
          (inv := fun (outCnt, i, ()) ml =>
            ml = m ∧ i.toNat ≤ entries.length ∧
            outCnt.toNat = ((entries.take i.toNat).filter fun e => e.kept == 1).length ∧
            ∀ (j : Nat) (hj : j < i.toNat) (hjL : j < entries.length),
              UvFaceEntryOk op.toNat entries j hjL)
          (μ := fun (_, i, ()) => entries.length - i.toNat)
        · fjump
          exact ⟨rfl, Nat.zero_le _, by simp, fun j hj _ => by change j < 0 at hj; omega⟩
        rename_i ih hiLe hOutEq hOkCur
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hiLt : i.toNat < entries.length := by
                have hlt : i.toNat < nFmap.toNat := by assumption
                omega
              have hOutLeI : outCnt.toNat ≤ i.toNat := by
                rw [hOutEq]
                exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_take]; omega)
              have hLde := faceMapArrayAt_loads hm i hiLt
              rcases hLde with ⟨hSh32, _, hCls32, hKp32, hOut32, hFl32, hUv32, hNc32,
                hLdSh, _, hLdCls, hLdKp, hLdOut, hLdFl, hLdUv, hLdNc⟩
              let e := entries[i.toNat]'hiLt
              have hi1 : (i + 1).toNat = i.toNat + 1 := by
                change (i + 1#64).toNat = i.toNat + 1
                rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              have hOut1 : (outCnt + 1#64).toNat = outCnt.toNat + 1 := by
                rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              apply wp_load32_m hLdSh; sym => fsteps_nogrp; ftactic =>
              apply wp_load32_m hLdCls; sym => fsteps_nogrp; ftactic =>
              apply wp_load32_m hLdKp; sym => fsteps_nogrp; ftactic =>
              apply wp_load32_m hLdFl
              sym =>
                fsteps_nogrp
                all_goals try (ftactic =>
                  first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
                ftactic =>
              apply wp_load32_m hLdUv
              sym =>
                fsteps_nogrp
                all_goals try (ftactic =>
                  first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
                ftactic =>
              apply wp_load32_m hLdNc
              sym =>
                fsteps_nogrp
                all_goals try (ftactic =>
                  first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
                ftactic =>
              have hShLe : e.originShell ≤ 1 := by
                have h : ¬ (1 : BitVec 64).toNat < e.originShell % 2 ^ 32 % 2 ^ 64 := by assumption
                have h1 : e.originShell < 2 ^ 32 := hSh32
                have h1n : (1 : BitVec 64).toNat = 1 := rfl
                rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega)] at h; omega
              have hClsLe : e.inOther ≤ 3 := by
                have h : ¬ (3 : BitVec 64).toNat < e.inOther % 2 ^ 32 % 2 ^ 64 := by assumption
                have h1 : e.inOther < 2 ^ 32 := hCls32
                have h3n : (3 : BitVec 64).toNat = 3 := rfl
                rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega)] at h; omega
              have hKpLe : e.kept ≤ 1 := by
                have h : ¬ (1 : BitVec 64).toNat < e.kept % 2 ^ 32 % 2 ^ 64 := by assumption
                have h1 : e.kept < 2 ^ 32 := hKp32
                have h1n : (1 : BitVec 64).toNat = 1 := rfl
                rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega)] at h; omega
              have hFlLe : e.flipOrient ≤ 1 := by
                have h : ¬ (1 : BitVec 64).toNat < e.flipOrient % 2 ^ 32 % 2 ^ 64 := by assumption
                have h1 : e.flipOrient < 2 ^ 32 := hFl32
                have h1n : (1 : BitVec 64).toNat = 1 := rfl
                rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega)] at h; omega
              have hUv1 : e.uvLoopsOk = 1 := by
                have h : BitVec.ofNat 32 e.uvLoopsOk = 1#32 := by assumption
                have h1 := congrArg BitVec.toNat h
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hUv32] at h1; exact h1
              have hNc1 : e.noCrossOk = 1 := by
                have h : BitVec.ofNat 32 e.noCrossOk = 1#32 := by assumption
                have h1 := congrArg BitVec.toNat h
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNc32] at h1; exact h1
              let uvRuleK : Prop :=
                match op.toNat with
                | 0 => e.inOther = 0 ∨ (e.inOther = 2 ∧ e.originShell = 0)
                | 1 => e.inOther = 1 ∨ (e.inOther = 2 ∧ e.originShell = 0)
                | _ => (e.originShell = 0 ∧ (e.inOther = 0 ∨ e.inOther = 3)) ∨
                       (e.originShell = 1 ∧ e.inOther = 1)
              let uvRuleF : Prop := op.toNat = 2 ∧ e.originShell = 1 ∧ e.inOther = 1
              have hStep : ∀ (outNxt : BitVec 64),
                  outNxt.toNat = outCnt.toNat + (if e.kept == 1 then 1 else 0) →
                  (e.kept = 1 → e.outFace = outCnt.toNat) →
                  (e.kept = 1 ↔ uvRuleK) → (e.flipOrient = 1 ↔ uvRuleF) →
                  (m = m ∧ (i + 1).toNat ≤ entries.length ∧
                    outNxt.toNat =
                      ((entries.take (i + 1).toNat).filter fun e => e.kept == 1).length ∧
                    ∀ (j : Nat) (hj : j < (i + 1).toNat) (hjL : j < entries.length),
                      UvFaceEntryOk op.toNat entries j hjL) := by
                intro outNxt hOutN hOutF hKiff hFiff
                refine ⟨rfl, by rw [hi1]; omega, ?_, fun j hj hjL => ?_⟩
                · rw [hi1, filter_take_succ_len _ entries i.toNat hiLt, ← hOutEq]; exact hOutN
                · rw [hi1] at hj
                  by_cases hjEq : j = i.toNat
                  · subst hjEq
                    exact ⟨hShLe, hClsLe, hKpLe, hFlLe, hUv1, hNc1,
                      fun hk1 => by rw [hOutF hk1, hOutEq], hKiff, hFiff⟩
                  · exact hOkCur j (by omega) hjL
              apply wp_join_group (ts := [i64, i64])
                (P := fun (wk, wf, ()) ml =>
                  ml = m ∧ (wk = 0#64 ∨ wk = 1#64) ∧ (wf = 0#64 ∨ wf = 1#64) ∧
                  (wk = 1#64 ↔ uvRuleK) ∧ (wf = 1#64 ↔ uvRuleF))
              · rintro _J ⟨wk, wf, ⟨⟩⟩ ml ⟨rfl, hwk, hwf, hwkIff, hwfIff⟩
                dsimp only [Blocks.get]
                sym =>
                  fsteps_nogrp
                  all_goals try (ftactic =>
                    first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
                  ftactic =>
                have hKpEqWk : e.kept = wk.toNat := by
                  have h : BitVec.zeroExtend 64 (BitVec.ofNat 32 e.kept) = wk := by assumption
                  have h1 := congrArg BitVec.toNat h
                  rw [bv32_zext64_toNat_m _ hKp32] at h1; exact h1
                have hFlEqWf : e.flipOrient = wf.toNat := by
                  have h : BitVec.zeroExtend 64 (BitVec.ofNat 32 e.flipOrient) = wf := by assumption
                  have h1 := congrArg BitVec.toNat h
                  rw [bv32_zext64_toNat_m _ hFl32] at h1; exact h1
                have hKpIff : e.kept = 1 ↔ uvRuleK := by
                  rw [hKpEqWk, ← hwkIff]; rcases hwk with rfl | rfl <;> decide
                have hFlIff : e.flipOrient = 1 ↔ uvRuleF := by
                  rw [hFlEqWf, ← hwfIff]; rcases hwf with rfl | rfl <;> decide
                sym =>
                  fsteps
                  · ftactic =>
                      have hKp1 : e.kept = 1 :=
                        bv32_zext64_eq_m e.kept 1 hKp32 (by decide) (by assumption)
                      apply wp_load32_m hLdOut
                      sym =>
                        fsteps
                        all_goals try (ftactic =>
                          first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
                        · ftactic => rw [hi1]; omega
                        · ftactic =>
                            have hOutEqC : e.outFace = outCnt.toNat := by
                              have h : BitVec.zeroExtend 64 (BitVec.ofNat 32 e.outFace) =
                                  outCnt := by assumption
                              have h1 := congrArg BitVec.toNat h
                              rw [bv32_zext64_toNat_m _ hOut32] at h1; exact h1
                            exact hStep (outCnt + 1#64) (by simp [hKp1, hOut1])
                              (fun _ => hOutEqC) hKpIff hFlIff
                  · ftactic => rw [hi1]; omega
                  · ftactic =>
                      have hKp0 : e.kept = 0 := by
                        have hne := bv32_zext64_ne_m e.kept 1 hKp32 (by decide) (by assumption)
                        omega
                      exact hStep outCnt (by simp [hKp0])
                        (fun h => absurd h (by omega)) hKpIff hFlIff
              · intro J hJ
                have hCloseLeaf : ∀ (wk wf : BitVec 64),
                    (wk = 0#64 ∨ wk = 1#64) → (wf = 0#64 ∨ wf = 1#64) →
                    (wk = 1#64 ↔ uvRuleK) → (wf = 1#64 ↔ uvRuleF) →
                    J (wk, wf, ()) m :=
                  fun wk wf h1 h2 h3 h4 => hJ (wk, wf, ()) m ⟨rfl, h1, h2, h3, h4⟩
                let hEqC (y : Nat) := bv32_zext64_eq_m e.inOther y hCls32
                let hNeC (y : Nat) := bv32_zext64_ne_m e.inOther y hCls32
                let hEqS (y : Nat) := bv32_zext64_eq_m e.originShell y hSh32
                let hNeS (y : Nat) := bv32_zext64_ne_m e.originShell y hSh32
                clear hStep hOut1 hm hOkCur hQ
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hop0 : op = 0#64 := by assumption
                      subst hop0
                      sym =>
                        fsteps
                        all_goals (
                          ftactic =>
                            apply hCloseLeaf
                            · first | exact Or.inl rfl | exact Or.inr rfl
                            · first | exact Or.inl rfl | exact Or.inr rfl
                            · dsimp only [uvRuleK]
                              have : (0#64 : BitVec 64).toNat = 0 := rfl; simp only [this]
                              try (have := hEqC 0 (by decide) (by assumption))
                              try (have := hNeC 0 (by decide) (by assumption))
                              try (have := hEqC 2 (by decide) (by assumption))
                              try (have := hNeC 2 (by decide) (by assumption))
                              try (have := hEqS 0 (by decide) (by assumption))
                              try (have := hNeS 0 (by decide) (by assumption))
                              constructor <;> intro h <;> first
                                | exact absurd h (by decide) | omega
                                | (left; omega) | (right; omega) | rfl
                            · dsimp only [uvRuleF]
                              have : (0#64 : BitVec 64).toNat = 0 := rfl; simp only [this]
                              constructor <;> intro h <;> first
                                | exact absurd h (by decide) | omega)
                  · ftactic =>
                      apply wp_join_group (ts := [i64, i64])
                        (P := fun (wk, wf, ()) ml =>
                          ml = m ∧ (wk = 0#64 ∨ wk = 1#64) ∧ (wf = 0#64 ∨ wf = 1#64) ∧
                          (wk = 1#64 ↔ uvRuleK) ∧ (wf = 1#64 ↔ uvRuleF))
                      · rintro _J2 ⟨wk, wf, ⟨⟩⟩ ml hInv
                        dsimp only [Blocks.get]; exact hJ (wk, wf, ()) ml hInv
                      · intro J2 hJ2
                        have hClose2 : ∀ (wk wf : BitVec 64),
                            (wk = 0#64 ∨ wk = 1#64) → (wf = 0#64 ∨ wf = 1#64) →
                            (wk = 1#64 ↔ uvRuleK) → (wf = 1#64 ↔ uvRuleF) →
                            J2 (wk, wf, ()) m :=
                          fun wk wf h1 h2 h3 h4 => hJ2 (wk, wf, ()) m ⟨rfl, h1, h2, h3, h4⟩
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hop1 : op = 1#64 := by assumption
                              subst hop1
                              sym =>
                                fsteps
                                all_goals (
                                  ftactic =>
                                    apply hClose2
                                    · first | exact Or.inl rfl | exact Or.inr rfl
                                    · first | exact Or.inl rfl | exact Or.inr rfl
                                    · dsimp only [uvRuleK]
                                      have : (1#64 : BitVec 64).toNat = 1 := rfl; simp only [this]
                                      try (have := hEqC 1 (by decide) (by assumption))
                                      try (have := hNeC 1 (by decide) (by assumption))
                                      try (have := hEqC 2 (by decide) (by assumption))
                                      try (have := hNeC 2 (by decide) (by assumption))
                                      try (have := hEqS 0 (by decide) (by assumption))
                                      try (have := hNeS 0 (by decide) (by assumption))
                                      constructor <;> intro h <;> first
                                        | exact absurd h (by decide) | omega
                                        | (left; omega) | (right; omega) | rfl
                                    · dsimp only [uvRuleF]
                                      have : (1#64 : BitVec 64).toNat = 1 := rfl; simp only [this]
                                      constructor <;> intro h <;> first
                                        | exact absurd h (by decide) | omega)
                          · ftactic =>
                              have hne0 : op ≠ 0#64 := by assumption
                              have hne1 : op ≠ 1#64 := by assumption
                              have hop2 : op = 2#64 := by
                                apply BitVec.eq_of_toNat_eq
                                have h0 : op.toNat ≠ 0 :=
                                  fun h => hne0 (BitVec.eq_of_toNat_eq (by simpa using h))
                                have h1 : op.toNat ≠ 1 :=
                                  fun h => hne1 (BitVec.eq_of_toNat_eq (by simpa using h))
                                change op.toNat = 2; omega
                              subst hop2
                              sym =>
                                fsteps
                                all_goals (
                                  ftactic =>
                                    apply hClose2
                                    · first | exact Or.inl rfl | exact Or.inr rfl
                                    · first | exact Or.inl rfl | exact Or.inr rfl
                                    · dsimp only [uvRuleK]
                                      have : (2#64 : BitVec 64).toNat = 2 := rfl; simp only [this]
                                      try (have := hEqC 0 (by decide) (by assumption))
                                      try (have := hNeC 0 (by decide) (by assumption))
                                      try (have := hEqC 1 (by decide) (by assumption))
                                      try (have := hNeC 1 (by decide) (by assumption))
                                      try (have := hEqC 3 (by decide) (by assumption))
                                      try (have := hNeC 3 (by decide) (by assumption))
                                      try (have := hEqS 0 (by decide) (by assumption))
                                      try (have := hNeS 0 (by decide) (by assumption))
                                      constructor <;> intro h <;> first
                                        | exact absurd h (by decide) | omega
                                        | (left; refine ⟨by omega, by omega⟩)
                                        | (right; refine ⟨by omega, by omega⟩) | rfl
                                    · dsimp only [uvRuleF]
                                      have : (2#64 : BitVec 64).toNat = 2 := rfl; simp only [this]
                                      try (have := hEqC 1 (by decide) (by assumption))
                                      try (have := hNeC 1 (by decide) (by assumption))
                                      try (have := hEqS 0 (by decide) (by assumption))
                                      try (have := hNeS 0 (by decide) (by assumption))
                                      constructor <;> intro h <;> first
                                        | exact absurd h (by decide) | omega | rfl
                                        | exact ⟨trivial, by omega, by omega⟩)
          · ftactic => exact Or.inr rfl
          · ftactic => intro h; exact absurd h (by decide)
          · ftactic => exact Or.inl rfl
          · ftactic =>
              intro _
              have hiEq : i.toNat = entries.length := by
                have hge : ¬ i.toNat < nFmap.toNat := by assumption
                omega
              have hOutC : outCnt = nFacesC := by assumption
              have hFiltEq : (entries.filter fun e => e.kept == 1).length = nFacesC.toNat := by
                rw [← hOutC, hOutEq, hiEq, List.take_length]
              exact ⟨hopLe, hFmapPos, hUnionPos, hFiltEq, fun j hj => hOkCur j (by omega) hj⟩
      · intro Ju hJu
        sym =>
          fsteps_nogrp
          all_goals try (ftactic =>
            first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
          · ftactic =>
              exact ⟨rfl, bv64_union_pos_of_ne (Or.inl ⟨by assumption, by assumption⟩)⟩
          · ftactic =>
              exact ⟨rfl, bv64_union_pos_of_ne (Or.inr (by assumption))⟩

#assert_std3 brep_check_uv_face_cover_wp

/-! ## 2. `brep_check_disjoint_sheet_map_wp` (`3`) -/

private theorem bv64_op2_of_le2 {op : BitVec 64} (hle : op.toNat ≤ 2)
    (hne0 : op ≠ 0#64) (hne1 : op ≠ 1#64) : op = 2#64 := by
  apply BitVec.eq_of_toNat_eq
  have h0 : op.toNat ≠ 0 := fun h => hne0 (BitVec.eq_of_toNat_eq (by simpa using h))
  have h1 : op.toNat ≠ 1 := fun h => hne1 (BitVec.eq_of_toNat_eq (by simpa using h))
  change op.toNat = 2; omega

private theorem sheet_any_out_step {entries : List SheetMapEntryModel}
    {i anyOut anyOut' : BitVec 64}
    (hiLt : i.toNat < entries.length)
    (hCur : anyOut ≠ 0#64 ↔ ∃ x ∈ entries.take i.toNat, x.inOther = 0)
    (hStep : anyOut' ≠ 0#64 ↔ (anyOut ≠ 0#64) ∨ (entries[i.toNat]'hiLt).inOther = 0) :
    anyOut' ≠ 0#64 ↔ ∃ x ∈ entries.take (i.toNat + 1), x.inOther = 0 := by
  rw [exists_take_succ_iff hiLt, hStep, ← hCur]

set_option maxHeartbeats 800000 in
public theorem brep_check_disjoint_sheet_map_wp (Γ : Env)
    (hBit : Γ.Has "brep_check_regop_bit" brepCheckRegopBitSpec) :
    ∀ xs m Q X, brepCheckDisjointSheetMapSpec xs m Q X →
      Func.wp Γ brep_check_disjoint_sheet_map.body xs m Q X := by
  dsimp [brep_check_disjoint_sheet_map]
  rintro ⟨op, mapPtr, nMap, nSheetsA, nSheetsB, nSheetsC, ⟨⟩⟩ m Q X
    ⟨entries, R, hLen, hLen56, hm, hQ⟩
  unfold Func.wp brep_check_disjoint_sheet_map_body
  sym =>
    fsteps_nogrp
    all_goals try (ftactic =>
      first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
    ftactic =>
      have hopLe : op.toNat ≤ 2 := by
        have : ¬ (2 : BitVec 64).toNat < op.toNat := by assumption
        have h2 : (2 : BitVec 64).toNat = 2 := rfl; omega
      have hMapPos : 0 < nMap.toNat := by
        have hne : nMap ≠ 0#64 := by assumption
        have : nMap.toNat ≠ 0 := fun h0 => hne (BitVec.eq_of_toNat_eq h0)
        omega
      have hAPos : 0 < nSheetsA.toNat := by
        have hne : nSheetsA ≠ 0#64 := by assumption
        have : nSheetsA.toNat ≠ 0 := fun h0 => hne (BitVec.eq_of_toNat_eq h0)
        omega
      have hBPos : 0 < nSheetsB.toNat := by
        have hne : nSheetsB ≠ 0#64 := by assumption
        have : nSheetsB.toNat ≠ 0 := fun h0 => hne (BitVec.eq_of_toNat_eq h0)
        omega
      have h268 : (268435455 : BitVec 64).toNat = 268435455 := rfl
      have hALe : nSheetsA.toNat ≤ 0x0FFFFFFF := by
        have : ¬ (268435455 : BitVec 64).toNat < nSheetsA.toNat := by assumption
        omega
      have hBLe : nSheetsB.toNat ≤ 0x0FFFFFFF := by
        have : ¬ (268435455 : BitVec 64).toNat < nSheetsB.toNat := by assumption
        omega
      apply wp_join_group (ts := [])
        (P := fun () ml => m = ml ∧ (op.toNat = 0 → 0 < nSheetsC.toNat))
      · rintro _Ju ⟨⟩ ml ⟨rfl, hUnionPos⟩
        dsimp only [Blocks.get]
        sym =>
          fsteps_nogrp
          all_goals try (ftactic =>
            first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
          ftactic =>
        have hMapEqSum : entries.length = nSheetsA.toNat + nSheetsB.toNat := by
          have heq : nMap = nSheetsA + nSheetsB := by assumption
          have h1 := congrArg BitVec.toNat heq
          rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)] at h1; omega
        floop_inv
          (inv := fun (outCnt, anyOut, i, ()) ml =>
            ml = m ∧ i.toNat ≤ entries.length ∧
            outCnt.toNat = ((entries.take i.toNat).filter fun e => e.kept == 1).length ∧
            (anyOut ≠ 0#64 ↔ ∃ x ∈ entries.take i.toNat, x.inOther = 0) ∧
            ∀ (j : Nat) (hj : j < i.toNat) (hjL : j < entries.length),
              SheetMapEntryOk op.toNat nSheetsA.toNat entries j hjL)
          (μ := fun (_, _, i, ()) => entries.length - i.toNat)
        · fjump
          exact ⟨rfl, Nat.zero_le _, by simp, by simp,
            fun j hj _ => by change j < 0 at hj; omega⟩
        rename_i ih hiLe hOutEq hOutAnyCur hOkCur
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hiLt : i.toNat < entries.length := by
                have hlt : i.toNat < nMap.toNat := by assumption
                omega
              have hOutLeI : outCnt.toNat ≤ i.toNat := by
                rw [hOutEq]
                exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_take]; omega)
              have hLde := sheetMapArrayAt_loads hm i hiLt
              rcases hLde with ⟨hSh32, hIdx32, hOth32, hKp32, hOut32, hFl32, hRa32, hRc32,
                hLdSh, hLdIdx, hLdOth, hLdKp, hLdOut, hLdFl, hLdRa, hLdRc⟩
              let e := entries[i.toNat]'hiLt
              have hi1 : (i + 1).toNat = i.toNat + 1 := by
                change (i + 1#64).toNat = i.toNat + 1
                rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              have hOut1 : (outCnt + 1#64).toNat = outCnt.toNat + 1 := by
                rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              apply wp_load32_m hLdSh; sym => fsteps_nogrp; ftactic =>
              apply wp_load32_m hLdIdx; sym => fsteps_nogrp; ftactic =>
              apply wp_load32_m hLdOth; sym => fsteps_nogrp; ftactic =>
              apply wp_load32_m hLdKp; sym => fsteps_nogrp; ftactic =>
              apply wp_load32_m hLdFl
              sym =>
                fsteps_nogrp
                all_goals try (ftactic =>
                  first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
                ftactic =>
              have hOthLe : e.inOther ≤ 1 := by
                have h : ¬ (1 : BitVec 64).toNat < e.inOther % 2 ^ 32 % 2 ^ 64 := by assumption
                have h1 : e.inOther < 2 ^ 32 := hOth32
                have h1n : (1 : BitVec 64).toNat = 1 := rfl
                rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega)] at h; omega
              have hKpLe : e.kept ≤ 1 := by
                have h : ¬ (1 : BitVec 64).toNat < e.kept % 2 ^ 32 % 2 ^ 64 := by assumption
                have h1 : e.kept < 2 ^ 32 := hKp32
                have h1n : (1 : BitVec 64).toNat = 1 := rfl
                rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega)] at h; omega
              have hFlLe : e.flipOrient ≤ 1 := by
                have h : ¬ (1 : BitVec 64).toNat < e.flipOrient % 2 ^ 32 % 2 ^ 64 := by assumption
                have h1 : e.flipOrient < 2 ^ 32 := hFl32
                have h1n : (1 : BitVec 64).toNat = 1 := rfl
                rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega)] at h; omega
              -- Join 1: shell/sheet ordering check
              apply wp_join_group (ts := [])
                (P := fun () ml =>
                  m = ml ∧ e.originShell ≤ 1 ∧
                  (i.toNat < nSheetsA.toNat → e.originShell = 0 ∧ e.originSheet = i.toNat) ∧
                  (nSheetsA.toNat ≤ i.toNat →
                    e.originShell = 1 ∧ e.originSheet = i.toNat - nSheetsA.toNat))
              · rintro _J0 ⟨⟩ ml ⟨rfl, hShLe, hOrdA, hOrdB⟩
                dsimp only [Blocks.get]
                -- Join 1b: any_outside flag update (`if (in_oth == 0ULL) any_outside = 1ULL`)
                apply wp_join_group (ts := [i64])
                  (P := fun (anyOut', ()) ml =>
                    m = ml ∧
                    (anyOut' ≠ 0#64 ↔ ∃ x ∈ entries.take (i.toNat + 1), x.inOther = 0))
                · rintro _Ja ⟨anyOut', ⟨⟩⟩ ml ⟨rfl, hOutAnyNxt⟩
                  let shRuleK : Prop :=
                    match op.toNat with
                    | 0 => e.inOther = 0
                    | 1 => e.inOther = 1
                    | _ => if e.originShell = 0 then e.inOther = 0 else e.inOther = 1
                  let shRuleF : Prop := op.toNat = 2 ∧ e.originShell = 1 ∧ e.inOther = 1
                  -- Join 2: want_kept, want_flip
                  apply wp_join_group (ts := [i64, i64])
                    (P := fun (wk, wf, ()) ml =>
                      m = ml ∧ (wk = 0#64 ∨ wk = 1#64) ∧ (wf = 0#64 ∨ wf = 1#64) ∧
                      (wk = 1#64 ↔ shRuleK) ∧ (wf = 1#64 ↔ shRuleF))
                  · rintro _J1 ⟨wk, wf, ⟨⟩⟩ ml ⟨rfl, hwk, hwf, hwkIff, hwfIff⟩
                    sym =>
                      fsteps_nogrp
                      all_goals try (ftactic =>
                        first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
                      ftactic =>
                    have hKpEqWk : e.kept = wk.toNat := by
                      have h : BitVec.zeroExtend 64 (BitVec.ofNat 32 e.kept) = wk := by assumption
                      have h1 := congrArg BitVec.toNat h
                      rw [bv32_zext64_toNat_m _ hKp32] at h1; exact h1
                    have hFlEqWf : e.flipOrient = wf.toNat := by
                      have h : BitVec.zeroExtend 64 (BitVec.ofNat 32 e.flipOrient) = wf := by
                        assumption
                      have h1 := congrArg BitVec.toNat h
                      rw [bv32_zext64_toNat_m _ hFl32] at h1; exact h1
                    have hKpIff : e.kept = 1 ↔ shRuleK := by
                      rw [hKpEqWk, ← hwkIff]; rcases hwk with rfl | rfl <;> decide
                    have hFlIff : e.flipOrient = 1 ↔ shRuleF := by
                      rw [hFlEqWf, ← hwfIff]; rcases hwf with rfl | rfl <;> decide
                    -- Join 3: if (kept == 1) check out_sheet == outCnt; outCnt++
                    apply wp_join_group (ts := [i64])
                      (P := fun (outNxt, ()) ml =>
                        m = ml ∧
                        outNxt.toNat = outCnt.toNat + (if e.kept == 1 then 1 else 0) ∧
                        (e.kept = 1 → e.outSheet = outCnt.toNat))
                    · rintro _J2 ⟨outNxt, ⟨⟩⟩ ml ⟨rfl, hOutN, hOutS⟩
                      apply wp_load32_m hLdRa; sym => fsteps_nogrp; ftactic =>
                      apply wp_load32_m hLdRc
                      sym =>
                        fsteps
                        all_goals try (ftactic =>
                          first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
                        · ftactic =>
                            -- sh == 0: exp_ra = 1, rb = in_oth
                            have hSh0 : e.originShell = 0 :=
                              bv32_zext64_eq_m e.originShell 0 hSh32 (by decide) (by assumption)
                            have hRaEq : e.rayInA = 1 :=
                              bv32_zext64_eq_m e.rayInA 1 hRa32 (by decide) (by assumption)
                            apply wp_call_of_spec; apply hBit; dsimp only [vals, Arg.val]
                            intro rc hrc hiff
                            rcases hrc with rfl | rfl
                            · have hbitOk := hiff.mp rfl
                              rw [bv32_zext64_toNat_m _ hRa32, bv32_zext64_toNat_m _ hOth32,
                                bv32_zext64_toNat_m _ hRc32] at hbitOk
                              sym =>
                                fsteps_nogrp
                                · ftactic => rw [hi1]; omega
                                · ftactic =>
                                    refine ⟨rfl, by rw [hi1]; omega, ?_,
                                      by rw [hi1]; exact hOutAnyNxt, fun j hj hjL => ?_⟩
                                    · rw [hi1, filter_take_succ_len _ entries i.toNat hiLt,
                                        ← hOutEq]; exact hOutN
                                    · rw [hi1] at hj
                                      by_cases hjEq : j = i.toNat
                                      · subst hjEq
                                        dsimp only [SheetMapEntryOk]
                                        dsimp only [e] at hSh0 hRaEq
                                        refine ⟨hOrdA, hOrdB, hOthLe, hKpLe, hFlLe,
                                          hbitOk.2.1, hbitOk.2.2.2.1,
                                          by simp [hSh0, hRaEq],
                                          by simp [hSh0]; exact hbitOk.2.2.2.2,
                                          fun hk1 => by rw [hOutS hk1, hOutEq], hKpIff, hFlIff⟩
                                      · exact hOkCur j (by omega) hjL
                            · sym =>
                                fsteps_nogrp
                                all_goals try (ftactic =>
                                  first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
                        · ftactic =>
                            -- sh == 1: exp_ra = in_oth, rb = 1
                            have hSh1 : e.originShell = 1 := by
                              have hne :=
                                bv32_zext64_ne_m e.originShell 0 hSh32 (by decide) (by assumption)
                              omega
                            have hRaEq : e.rayInA = e.inOther := by
                              have h : BitVec.zeroExtend 64 (BitVec.ofNat 32 e.rayInA) =
                                  BitVec.zeroExtend 64 (BitVec.ofNat 32 e.inOther) := by assumption
                              have h1 := congrArg BitVec.toNat h
                              rw [bv32_zext64_toNat_m _ hRa32,
                                bv32_zext64_toNat_m _ hOth32] at h1; exact h1
                            apply wp_call_of_spec; apply hBit; dsimp only [vals, Arg.val]
                            intro rc hrc hiff
                            rcases hrc with rfl | rfl
                            · have hbitOk := hiff.mp rfl
                              rw [bv32_zext64_toNat_m _ hRa32,
                                show (1 : BitVec 64).toNat = 1 from rfl,
                                bv32_zext64_toNat_m _ hRc32] at hbitOk
                              sym =>
                                fsteps_nogrp
                                · ftactic => rw [hi1]; omega
                                · ftactic =>
                                    refine ⟨rfl, by rw [hi1]; omega, ?_,
                                      by rw [hi1]; exact hOutAnyNxt, fun j hj hjL => ?_⟩
                                    · rw [hi1, filter_take_succ_len _ entries i.toNat hiLt,
                                        ← hOutEq]; exact hOutN
                                    · rw [hi1] at hj
                                      by_cases hjEq : j = i.toNat
                                      · subst hjEq
                                        dsimp only [SheetMapEntryOk]
                                        dsimp only [e] at hSh1 hRaEq
                                        refine ⟨hOrdA, hOrdB, hOthLe, hKpLe, hFlLe,
                                          hbitOk.2.1, hbitOk.2.2.2.1,
                                          by simp [hSh1, hRaEq],
                                          by simp [hSh1]; exact hbitOk.2.2.2.2,
                                          fun hk1 => by rw [hOutS hk1, hOutEq], hKpIff, hFlIff⟩
                                      · exact hOkCur j (by omega) hjL
                            · sym =>
                                fsteps_nogrp
                                all_goals try (ftactic =>
                                  first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
                    · intro J2 hJ2
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hKp1 : e.kept = 1 :=
                              bv32_zext64_eq_m e.kept 1 hKp32 (by decide) (by assumption)
                            apply wp_load32_m hLdOut
                            sym =>
                              fsteps_nogrp
                              all_goals try (ftactic =>
                                first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
                              ftactic =>
                                have hOutEqC : e.outSheet = outCnt.toNat := by
                                  have h : BitVec.zeroExtend 64 (BitVec.ofNat 32 e.outSheet) =
                                      outCnt := by assumption
                                  have h1 := congrArg BitVec.toNat h
                                  rw [bv32_zext64_toNat_m _ hOut32] at h1; exact h1
                                exact ⟨rfl, by simp [hKp1, hOut1], fun _ => hOutEqC⟩
                        · ftactic =>
                            have hKp0 : e.kept = 0 := by
                              have hne :=
                                bv32_zext64_ne_m e.kept 1 hKp32 (by decide) (by assumption)
                              omega
                            exact ⟨rfl, by simp [hKp0], fun h => absurd h (by omega)⟩
                  · intro J1 hJ1
                    have hOthCases : e.inOther = 0 ∨ e.inOther = 1 := by omega
                    have hCloseSh : ∀ (wk wf : BitVec 64),
                        (wk = 0#64 ∨ wk = 1#64) → (wf = 0#64 ∨ wf = 1#64) →
                        (wk = 1#64 ↔ shRuleK) → (wf = 1#64 ↔ shRuleF) →
                        J1 (wk, wf, ()) m :=
                      fun wk wf h1 h2 h3 h4 => hJ1 (wk, wf, ()) m ⟨rfl, h1, h2, h3, h4⟩
                    sym =>
                      fsteps
                      · ftactic =>
                          have hop0 : op = 0#64 := by assumption
                          subst hop0
                          apply hCloseSh
                          · rcases hOthCases with hO | hO <;> (dsimp only [e] at hO; simp [hO])
                          · exact Or.inl rfl
                          · dsimp only [shRuleK]
                            rcases hOthCases with hO | hO <;> (dsimp only [e] at hO ⊢; simp [hO])
                          · dsimp only [shRuleF]
                            exact ⟨fun h => absurd h (by decide), fun h => absurd h.1 (by decide)⟩
                      · ftactic =>
                          have hop1 : op = 1#64 := by assumption
                          subst hop1
                          apply hCloseSh
                          · rcases hOthCases with hO | hO <;> (dsimp only [e] at hO; simp [hO])
                          · exact Or.inl rfl
                          · dsimp only [shRuleK]
                            rcases hOthCases with hO | hO <;> (dsimp only [e] at hO ⊢; simp [hO])
                          · dsimp only [shRuleF]
                            exact ⟨fun h => absurd h (by decide), fun h => absurd h.1 (by decide)⟩
                      · ftactic =>
                          have hop2 := bv64_op2_of_le2 hopLe (by assumption) (by assumption)
                          have hSh0 : e.originShell = 0 :=
                            bv32_zext64_eq_m e.originShell 0 hSh32 (by decide) (by assumption)
                          subst hop2
                          apply hCloseSh
                          · rcases hOthCases with hO | hO <;> (dsimp only [e] at hO; simp [hO])
                          · exact Or.inl rfl
                          · dsimp only [shRuleK]
                            rcases hOthCases with hO | hO <;>
                              (dsimp only [e] at hO hSh0 ⊢; simp [hO, hSh0])
                          · dsimp only [shRuleF]; simp [hSh0]
                      · ftactic =>
                          have hop2 := bv64_op2_of_le2 hopLe (by assumption) (by assumption)
                          have hSh1 : e.originShell = 1 := by
                            have hne :=
                              bv32_zext64_ne_m e.originShell 0 hSh32 (by decide) (by assumption)
                            omega
                          subst hop2
                          apply hCloseSh
                          · rcases hOthCases with hO | hO <;> (dsimp only [e] at hO; simp [hO])
                          · rcases hOthCases with hO | hO <;> (dsimp only [e] at hO; simp [hO])
                          · dsimp only [shRuleK]
                            rcases hOthCases with hO | hO <;>
                              (dsimp only [e] at hO hSh1 ⊢; simp [hO, hSh1])
                          · dsimp only [shRuleF]
                            rcases hOthCases with hO | hO <;>
                              (dsimp only [e] at hO hSh1 ⊢; simp [hO, hSh1])
                · intro Ja hJa
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hOth0 :=
                          bv32_zext64_eq_m e.inOther 0 hOth32 (by decide) (by assumption)
                        exact ⟨rfl, sheet_any_out_step hiLt hOutAnyCur
                          (by dsimp only [e] at hOth0; simp [hOth0])⟩
                    · ftactic =>
                        have hOthNe :=
                          bv32_zext64_ne_m e.inOther 0 hOth32 (by decide) (by assumption)
                        exact ⟨rfl, sheet_any_out_step hiLt hOutAnyCur
                          (by dsimp only [e] at hOthNe; simp [hOthNe])⟩
              · intro J0 hJ0
                sym =>
                  fsteps
                  all_goals try (ftactic =>
                    first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
                  · ftactic =>
                      have hSh0 :=
                        bv32_zext64_eq_m e.originShell 0 hSh32 (by decide) (by assumption)
                      have hIdxEq : e.originSheet = i.toNat := by
                        have h1 := congrArg BitVec.toNat
                          (by assumption : BitVec.zeroExtend 64 (BitVec.ofNat 32 e.originSheet) = i)
                        rw [bv32_zext64_toNat_m _ hIdx32] at h1; exact h1
                      exact ⟨rfl, by omega, fun _ => ⟨hSh0, hIdxEq⟩, fun h => by omega⟩
                  · ftactic =>
                      have hGeA : ¬ i.toNat < nSheetsA.toNat := by assumption
                      have hSh1 :=
                        bv32_zext64_eq_m e.originShell 1 hSh32 (by decide) (by assumption)
                      have hIdxEq : e.originSheet = i.toNat - nSheetsA.toNat := by
                        have h1 := congrArg BitVec.toNat (by assumption :
                          BitVec.zeroExtend 64 (BitVec.ofNat 32 e.originSheet) = i - nSheetsA)
                        rw [bv32_zext64_toNat_m _ hIdx32,
                          BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))] at h1; exact h1
                      exact ⟨rfl, by omega, fun h => by omega, fun _ => ⟨hSh1, hIdxEq⟩⟩
          · ftactic => exact Or.inr rfl
          · ftactic => intro h; exact absurd h (by decide)
          · ftactic => exact Or.inr rfl
          · ftactic => intro h; exact absurd h (by decide)
          · ftactic => exact Or.inl rfl
          · ftactic =>
              intro _
              have hiEq : i.toNat = entries.length := by
                have hge : ¬ i.toNat < nMap.toNat := by assumption
                omega
              have hOutC : outCnt = nSheetsC := by assumption
              have hFiltEq :
                  (entries.filter fun e => e.kept == 1).length = nSheetsC.toNat := by
                rw [← hOutC, hOutEq, hiEq, List.take_length]
              have hAnyOut : ∃ e ∈ entries, e.inOther = 0 := by
                rw [hiEq, List.take_length] at hOutAnyCur
                exact hOutAnyCur.mp (by assumption)
              exact ⟨hopLe, hMapPos, hAPos, hBPos, hUnionPos, hMapEqSum, hFiltEq,
                hAnyOut, fun j hj => hOkCur j (by omega) hj⟩
      · intro Ju hJu
        sym =>
          fsteps_nogrp
          all_goals try (ftactic =>
            first | exact Or.inr rfl | (intro h; exact absurd h (by decide)))
          · ftactic =>
              exact ⟨rfl, bv64_union_pos_of_ne (Or.inl ⟨by assumption, by assumption⟩)⟩
          · ftactic =>
              exact ⟨rfl, bv64_union_pos_of_ne (Or.inr (by assumption))⟩

#assert_std3 brep_check_disjoint_sheet_map_wp

/-! ## 3. Full `SegCert` for All `5` Stage-2a Proof-Carrying Boolean Verifiers -/

public theorem brepCertCheckV2SegCert :
    SegCert [] brepCertCheckV2_fns brepCertCheckV2Specs := by
  intro Γ _ hOwn
  have hBit : Γ.Has "brep_check_regop_bit" brepCheckRegopBitSpec :=
    hOwn.has (e := ⟨"brep_check_regop_bit", [i64, i64, i64, i64], [i64],
      brepCheckRegopBitSpec, false⟩)
      (by simp [brepCertCheckV2Specs]) (by xfree)
  exact ⟨⟨⟨rfl, rfl, rfl⟩, brep_check_regop_bit_wp Γ⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_check_bvh_cover_tree_wp Γ⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_check_disjoint_sheet_map_wp Γ hBit⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_check_ray_samples_all_wp Γ hBit⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_check_uv_face_cover_wp Γ⟩,
         trivial⟩

#assert_std3 brepCertCheckV2SegCert

end LeanQbe.T.Examples.BRep.Proofs
