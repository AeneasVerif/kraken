/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.UvArrange
public import LeanQbe.T.Examples.BRep.Spec.UvArrange
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Examples.BRep.Proofs.UvArrangeMath
import LeanQbe.T.Examples.BRep.Proofs.UvArrangeCoreWp
import LeanQbe.T.Logic.CanonicalEnv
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
# FrameCalc V2 WP Proofs, `ModuleOk` & `QbeUnit` for Stage 2a 2D UV Arrangement
  (`BRep/Proofs/UvArrangeWp.lean`)

`Γ`-parametric `FrameCalc` V2 (`framecalc.check`, `framecalc.foldPk`, `<= std3`, `0 sorry`,
`0 bv_decide`, `0 native_decide`, `#assert_std3` on every public theorem) WP proofs for functions
`5`–`8` in `BRep/Src/UvArrange.lean` (importing functions `1`–`4` from
`BRep/Proofs/UvArrangeCoreWp.lean`), plus closed `brepUvArrangeSegCert`, `brepUvArrangeMod_ok`, and
`brepUvArrangeUnit : QbeUnit` ready for dual-arch `Amd64` + `Arm64` `Realization byteSem`!
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Native
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.UvArrange
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## Private BitVec & Separation-Logic Load Helpers -/

private theorem bv32_zext64_toNat_uv2 (n : Nat) (hn : n < 2 ^ 32) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 n)).toNat = n := by
  have : (BitVec.zeroExtend 64 (BitVec.ofNat 32 n)).toNat = (n % 2 ^ 32) % 2 ^ 64 := by
    simp [BitVec.zeroExtend, BitVec.toNat_setWidth]
  rw [this, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)]

private theorem bv32_ofNat_eq_iff2 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    BitVec.ofNat 32 a = BitVec.ofNat 32 b ↔ a = b := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
    exact this
  · intro h; subst h; rfl

private theorem bv32_zext64_eq_iff2 {a : Nat} (ha : a < 2 ^ 32) (b : BitVec 64) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 a) = b ↔ a = b.toNat := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [bv32_zext64_toNat_uv2 _ ha] at this
    exact this
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [bv32_zext64_toNat_uv2 _ ha]; exact h

private theorem wp_load32_uv2 {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a : BitVec 64} {v : BitVec 32} {k : BitVec 32 → Expr Val Cont rs}
    (h : loadVal m i32 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i32 (Arg.var a) k) m := ⟨v, h, hk⟩

private theorem wp_load64_uv2 {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a : BitVec 64} {v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (h : loadVal m i64 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64 (Arg.var a) k) m := ⟨v, h, hk⟩

private theorem slt_true_toInt {a b : BitVec 64} (h : a.slt b = true) : a.toInt < b.toInt :=
  BitVec.slt_iff_toInt_lt.mp h

private theorem slt_false_toInt {a b : BitVec 64} (h : a.slt b = false) : b.toInt ≤ a.toInt := by
  by_cases hlt : a.toInt < b.toInt
  · exact absurd (BitVec.slt_iff_toInt_lt.mpr hlt) (by rw [h]; decide)
  · omega

private theorem not_uvInCoordRange_of_slt_lo {x : BitVec 64}
    (h : x.slt (0#64 - 0x3FFFFFFFFFFFFFFF#64) = true) : ¬ uvInCoordRange x.toInt := by
  have hlt := slt_true_toInt h
  have hnlim : (0#64 - 0x3FFFFFFFFFFFFFFF#64 : BitVec 64).toInt = -uvCoordLimit := by decide
  rw [hnlim] at hlt
  intro hr; unfold uvInCoordRange uvCoordLimit at hr; unfold uvCoordLimit at hlt; omega

private theorem not_uvInCoordRange_of_slt_hi {x : BitVec 64}
    (h : (0x3FFFFFFFFFFFFFFF#64 : BitVec 64).slt x = true) : ¬ uvInCoordRange x.toInt := by
  have hlt := slt_true_toInt h
  have hlim : (0x3FFFFFFFFFFFFFFF#64 : BitVec 64).toInt = uvCoordLimit := by decide
  rw [hlim] at hlt
  intro hr; unfold uvInCoordRange uvCoordLimit at hr; unfold uvCoordLimit at hlt; omega

private theorem uvInCoordRange_of_slt_false {x : BitVec 64}
    (hlo : x.slt (0#64 - 0x3FFFFFFFFFFFFFFF#64) = false)
    (hhi : (0x3FFFFFFFFFFFFFFF#64 : BitVec 64).slt x = false) : uvInCoordRange x.toInt := by
  have h1 := slt_false_toInt hlo
  have h2 := slt_false_toInt hhi
  have hnlim : (0#64 - 0x3FFFFFFFFFFFFFFF#64 : BitVec 64).toInt = -uvCoordLimit := by decide
  have hlim : (0x3FFFFFFFFFFFFFFF#64 : BitVec 64).toInt = uvCoordLimit := by decide
  rw [hnlim] at h1; rw [hlim] at h2
  exact ⟨h1, h2⟩

private theorem uvHalfEdgeArrayAt_split2 {p : BitVec 64} :
    ∀ (hes : List UvHalfEdgeModel) (i : Nat) (hi : i < hes.length),
      UvHalfEdgeArrayAt p hes =
        (UvHalfEdgeAt (p + BitVec.ofNat 64 (32 * i)) (hes[i]'hi) ⋆
         (UvHalfEdgeArrayAt p (hes.take i) ⋆
          UvHalfEdgeArrayAt (p + BitVec.ofNat 64 (32 * (i + 1))) (hes.drop (i + 1))))
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | h :: rest, 0, _ => by
      funext m; simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero,
        List.take_zero, List.drop_succ_cons, List.drop_zero, UvHalfEdgeArrayAt]
      change (UvHalfEdgeAt p h ⋆ UvHalfEdgeArrayAt (p + 32#64) rest) m =
        (UvHalfEdgeAt p h ⋆ (emp ⋆ UvHalfEdgeArrayAt (p + 32#64) rest)) m
      exact propext ⟨fun hx => by fperm hx, fun hx => by fperm hx⟩
  | h :: rest, i + 1, hi => by
      have ih := uvHalfEdgeArrayAt_split2 (p := p + 32#64) rest i (Nat.lt_of_succ_lt_succ hi)
      funext m
      have h1 : p + 32#64 + BitVec.ofNat 64 (32 * i) = p + BitVec.ofNat 64 (32 * (i + 1)) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
      have h2 : p + 32#64 + BitVec.ofNat 64 (32 * (i + 1)) =
          p + BitVec.ofNat 64 (32 * (i + 1 + 1)) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
      simp only [List.getElem_cons_succ, List.take_succ_cons, List.drop_succ_cons]
      change (UvHalfEdgeAt p h ⋆ UvHalfEdgeArrayAt (p + 32#64) rest) m =
        (UvHalfEdgeAt (p + BitVec.ofNat 64 (32 * (i + 1))) (rest[i]'(Nat.lt_of_succ_lt_succ hi)) ⋆
         ((UvHalfEdgeAt p h ⋆ UvHalfEdgeArrayAt (p + 32#64) (rest.take i)) ⋆
          UvHalfEdgeArrayAt (p + BitVec.ofNat 64 (32 * (i + 1 + 1))) (rest.drop (i + 1)))) m
      rw [ih, h1, h2]
      exact propext ⟨fun hx => by fperm hx, fun hx => by fperm hx⟩

private theorem uvHalfEdgeArrayAt_loads2 {p : BitVec 64} {hes : List UvHalfEdgeModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (UvHalfEdgeArrayAt p hes ⋆ R) m) (k : BitVec 64) (hk : k.toNat < hes.length) :
    let h := hes[k.toNat]'hk
    let q := p + k * (32 : BitVec 64)
    h.vFrom < 2 ^ 32 ∧ h.vTo < 2 ^ 32 ∧ h.twin < 2 ^ 32 ∧ h.next < 2 ^ 32 ∧
    h.prev < 2 ^ 32 ∧ h.loopId < 2 ^ 32 ∧ h.polyHandle < 2 ^ 32 ∧
    loadVal m i32 q = some (BitVec.ofNat 32 h.vFrom) ∧
    loadVal m i32 (q + 4#64) = some (BitVec.ofNat 32 h.vTo) ∧
    loadVal m i32 (q + 8#64) = some (BitVec.ofNat 32 h.twin) ∧
    loadVal m i32 (q + 12#64) = some (BitVec.ofNat 32 h.next) ∧
    loadVal m i32 (q + 16#64) = some (BitVec.ofNat 32 h.prev) ∧
    loadVal m i32 (q + 20#64) = some (BitVec.ofNat 32 h.loopId) ∧
    loadVal m i32 (q + 24#64) = some h.flags ∧
    loadVal m i32 (q + 28#64) = some (BitVec.ofNat 32 h.polyHandle) := by
  dsimp only
  have hptr : p + k * (32 : BitVec 64) = p + BitVec.ofNat 64 (32 * k.toNat) := by
    congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
  rw [hptr]
  let q := p + BitVec.ofNat 64 (32 * k.toNat)
  have hsp := uvHalfEdgeArrayAt_split2 (p := p) hes k.toNat hk
  have hm1 : (UvHalfEdgeAt q (hes[k.toNat]'hk) ⋆
      (UvHalfEdgeArrayAt p (hes.take k.toNat) ⋆
       UvHalfEdgeArrayAt (p + BitVec.ofNat 64 (32 * (k.toNat + 1)))
         (hes.drop (k.toNat + 1)) ⋆ R)) m := by
    rw [hsp] at hm; fperm hm
  rcases sep_iff.mp hm1 with ⟨mE, mR, hd, hu, ⟨h0, h1, h2, h3, h4, h5, h6, hArr⟩, hmR⟩
  have harr : (array (t := i32) q
      [ BitVec.ofNat 32 (hes[k.toNat]'hk).vFrom, BitVec.ofNat 32 (hes[k.toNat]'hk).vTo
      , BitVec.ofNat 32 (hes[k.toNat]'hk).twin, BitVec.ofNat 32 (hes[k.toNat]'hk).next
      , BitVec.ofNat 32 (hes[k.toNat]'hk).prev, BitVec.ofNat 32 (hes[k.toNat]'hk).loopId
      , (hes[k.toNat]'hk).flags, BitVec.ofNat 32 (hes[k.toNat]'hk).polyHandle ] ⋆
      (UvHalfEdgeArrayAt p (hes.take k.toNat) ⋆
       UvHalfEdgeArrayAt (p + BitVec.ofNat 64 (32 * (k.toNat + 1)))
         (hes.drop (k.toNat + 1)) ⋆ R)) m :=
    sep_iff.mpr ⟨mE, mR, hd, hu, hArr, hmR⟩
  refine ⟨h0, h1, h2, h3, h4, h5, h6, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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

private theorem uvVert2ArrayAt_split {p : BitVec 64} :
    ∀ (vs : List UvVert2Model) (i : Nat) (hi : i < vs.length),
      UvVert2ArrayAt p vs =
        (UvVert2At (p + BitVec.ofNat 64 (16 * i)) (vs[i]'hi) ⋆
         (UvVert2ArrayAt p (vs.take i) ⋆
          UvVert2ArrayAt (p + BitVec.ofNat 64 (16 * (i + 1))) (vs.drop (i + 1))))
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | v :: rest, 0, _ => by
      funext m; simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero,
        List.take_zero, List.drop_succ_cons, List.drop_zero, UvVert2ArrayAt]
      change (UvVert2At p v ⋆ UvVert2ArrayAt (p + 16#64) rest) m =
        (UvVert2At p v ⋆ (emp ⋆ UvVert2ArrayAt (p + 16#64) rest)) m
      exact propext ⟨fun hx => by fperm hx, fun hx => by fperm hx⟩
  | v :: rest, i + 1, hi => by
      have ih := uvVert2ArrayAt_split (p := p + 16#64) rest i (Nat.lt_of_succ_lt_succ hi)
      funext m
      have h1 : p + 16#64 + BitVec.ofNat 64 (16 * i) = p + BitVec.ofNat 64 (16 * (i + 1)) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
      have h2 : p + 16#64 + BitVec.ofNat 64 (16 * (i + 1)) =
          p + BitVec.ofNat 64 (16 * (i + 1 + 1)) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
      simp only [List.getElem_cons_succ, List.take_succ_cons, List.drop_succ_cons]
      change (UvVert2At p v ⋆ UvVert2ArrayAt (p + 16#64) rest) m =
        (UvVert2At (p + BitVec.ofNat 64 (16 * (i + 1))) (rest[i]'(Nat.lt_of_succ_lt_succ hi)) ⋆
         ((UvVert2At p v ⋆ UvVert2ArrayAt (p + 16#64) (rest.take i)) ⋆
          UvVert2ArrayAt (p + BitVec.ofNat 64 (16 * (i + 1 + 1))) (rest.drop (i + 1)))) m
      rw [ih, h1, h2]
      exact propext ⟨fun hx => by fperm hx, fun hx => by fperm hx⟩

private theorem uvVert2ArrayAt_loads {p : BitVec 64} {vs : List UvVert2Model}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (UvVert2ArrayAt p vs ⋆ R) m) (k : BitVec 64) (hk : k.toNat < vs.length) :
    let v := vs[k.toNat]'hk
    let q := p + k * (16 : BitVec 64)
    loadVal m i64 q = some v.u ∧ loadVal m i64 (q + 8#64) = some v.v := by
  dsimp only
  have hptr : p + k * (16 : BitVec 64) = p + BitVec.ofNat 64 (16 * k.toNat) := by
    congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
  rw [hptr]
  let q := p + BitVec.ofNat 64 (16 * k.toNat)
  have hsp := uvVert2ArrayAt_split (p := p) vs k.toNat hk
  have hm1 : (cell64 q (vs[k.toNat]'hk).u ⋆ (cell64 (q + 8#64) (vs[k.toNat]'hk).v ⋆
      (UvVert2ArrayAt p (vs.take k.toNat) ⋆
       UvVert2ArrayAt (p + BitVec.ofNat 64 (16 * (k.toNat + 1)))
         (vs.drop (k.toNat + 1)) ⋆ R))) m := by
    rw [hsp] at hm; unfold UvVert2At at hm; fperm hm
  have hm2 : (cell64 (q + 8#64) (vs[k.toNat]'hk).v ⋆ (cell64 q (vs[k.toNat]'hk).u ⋆
      (UvVert2ArrayAt p (vs.take k.toNat) ⋆
       UvVert2ArrayAt (p + BitVec.ofNat 64 (16 * (k.toNat + 1)))
         (vs.drop (k.toNat + 1)) ⋆ R))) m := by
    fperm hm1
  exact ⟨loadVal_cell64 hm1, loadVal_cell64 hm2⟩

private theorem uvLoopDescArrayAt_split {p : BitVec 64} :
    ∀ (ls : List UvLoopDescModel) (i : Nat) (hi : i < ls.length),
      UvLoopDescArrayAt p ls =
        (UvLoopDescAt (p + BitVec.ofNat 64 (32 * i)) (ls[i]'hi) ⋆
         (UvLoopDescArrayAt p (ls.take i) ⋆
          UvLoopDescArrayAt (p + BitVec.ofNat 64 (32 * (i + 1))) (ls.drop (i + 1))))
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | l :: rest, 0, _ => by
      funext m; simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero,
        List.take_zero, List.drop_succ_cons, List.drop_zero, UvLoopDescArrayAt]
      change (UvLoopDescAt p l ⋆ UvLoopDescArrayAt (p + 32#64) rest) m =
        (UvLoopDescAt p l ⋆ (emp ⋆ UvLoopDescArrayAt (p + 32#64) rest)) m
      exact propext ⟨fun hx => by fperm hx, fun hx => by fperm hx⟩
  | l :: rest, i + 1, hi => by
      have ih := uvLoopDescArrayAt_split (p := p + 32#64) rest i (Nat.lt_of_succ_lt_succ hi)
      funext m
      have h1 : p + 32#64 + BitVec.ofNat 64 (32 * i) = p + BitVec.ofNat 64 (32 * (i + 1)) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
      have h2 : p + 32#64 + BitVec.ofNat 64 (32 * (i + 1)) =
          p + BitVec.ofNat 64 (32 * (i + 1 + 1)) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
      simp only [List.getElem_cons_succ, List.take_succ_cons, List.drop_succ_cons]
      change (UvLoopDescAt p l ⋆ UvLoopDescArrayAt (p + 32#64) rest) m =
        (UvLoopDescAt (p + BitVec.ofNat 64 (32 * (i + 1))) (rest[i]'(Nat.lt_of_succ_lt_succ hi)) ⋆
         ((UvLoopDescAt p l ⋆ UvLoopDescArrayAt (p + 32#64) (rest.take i)) ⋆
          UvLoopDescArrayAt (p + BitVec.ofNat 64 (32 * (i + 1 + 1))) (rest.drop (i + 1)))) m
      rw [ih, h1, h2]
      exact propext ⟨fun hx => by fperm hx, fun hx => by fperm hx⟩

private theorem uvLoopDescArrayAt_loads {p : BitVec 64} {ls : List UvLoopDescModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (UvLoopDescArrayAt p ls ⋆ R) m) (k : BitVec 64) (hk : k.toNat < ls.length) :
    let l := ls[k.toNat]'hk
    let q := p + k * (32 : BitVec 64)
    l.faceId < 2 ^ 32 ∧ l.orient < 2 ^ 32 ∧ l.enclosingLoop < 2 ^ 32 ∧ l.firstHe < 2 ^ 32 ∧
    l.edgeCnt < 2 ^ 32 ∧ l.probeHe < 2 ^ 32 ∧ l.minVert < 2 ^ 32 ∧
    loadVal m i32 q = some (BitVec.ofNat 32 l.faceId) ∧
    loadVal m i32 (q + 4#64) = some (BitVec.ofNat 32 l.orient) ∧
    loadVal m i32 (q + 8#64) = some (BitVec.ofNat 32 l.enclosingLoop) ∧
    loadVal m i32 (q + 12#64) = some (BitVec.ofNat 32 l.firstHe) ∧
    loadVal m i32 (q + 16#64) = some (BitVec.ofNat 32 l.edgeCnt) ∧
    loadVal m i32 (q + 20#64) = some l.flags := by
  dsimp only
  have hptr : p + k * (32 : BitVec 64) = p + BitVec.ofNat 64 (32 * k.toNat) := by
    congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
  rw [hptr]
  let q := p + BitVec.ofNat 64 (32 * k.toNat)
  have hsp := uvLoopDescArrayAt_split (p := p) ls k.toNat hk
  have hm1 : (UvLoopDescAt q (ls[k.toNat]'hk) ⋆
      (UvLoopDescArrayAt p (ls.take k.toNat) ⋆
       UvLoopDescArrayAt (p + BitVec.ofNat 64 (32 * (k.toNat + 1)))
         (ls.drop (k.toNat + 1)) ⋆ R)) m := by
    rw [hsp] at hm; fperm hm
  rcases sep_iff.mp hm1 with ⟨mE, mR, hd, hu, ⟨h0, h1, h2, h3, h4, h5, h6, hArr⟩, hmR⟩
  have harr : (array (t := i32) q
      [ BitVec.ofNat 32 (ls[k.toNat]'hk).faceId, BitVec.ofNat 32 (ls[k.toNat]'hk).orient
      , BitVec.ofNat 32 (ls[k.toNat]'hk).enclosingLoop, BitVec.ofNat 32 (ls[k.toNat]'hk).firstHe
      , BitVec.ofNat 32 (ls[k.toNat]'hk).edgeCnt, (ls[k.toNat]'hk).flags
      , BitVec.ofNat 32 (ls[k.toNat]'hk).probeHe, BitVec.ofNat 32 (ls[k.toNat]'hk).minVert ] ⋆
      (UvLoopDescArrayAt p (ls.take k.toNat) ⋆
       UvLoopDescArrayAt (p + BitVec.ofNat 64 (32 * (k.toNat + 1)))
         (ls.drop (k.toNat + 1)) ⋆ R)) m :=
    sep_iff.mpr ⟨mE, mR, hd, hu, hArr, hmR⟩
  refine ⟨h0, h1, h2, h3, h4, h5, h6, ?_, ?_, ?_, ?_, ?_, ?_⟩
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

private theorem coplanarFaceDescAt_loads {p : BitVec 64} {f : CoplanarFaceDescModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (CoplanarFaceDescAt p f ⋆ R) m) :
    f.surfId < 2 ^ 32 ∧ f.surfKind < 2 ^ 32 ∧ f.orientBit < 2 ^ 32 ∧ f.originShell < 2 ^ 32 ∧
    f.originClass < 2 ^ 32 ∧ f.kept < 2 ^ 32 ∧ f.heFirst < 2 ^ 32 ∧ f.heCnt < 2 ^ 32 ∧
    loadVal m i32 p = some (BitVec.ofNat 32 f.surfId) ∧
    loadVal m i32 (p + 4#64) = some (BitVec.ofNat 32 f.surfKind) ∧
    loadVal m i32 (p + 8#64) = some (BitVec.ofNat 32 f.orientBit) ∧
    loadVal m i32 (p + 12#64) = some (BitVec.ofNat 32 f.originShell) ∧
    loadVal m i32 (p + 16#64) = some (BitVec.ofNat 32 f.originClass) ∧
    loadVal m i32 (p + 20#64) = some (BitVec.ofNat 32 f.kept) ∧
    loadVal m i32 (p + 24#64) = some (BitVec.ofNat 32 f.heFirst) ∧
    loadVal m i32 (p + 28#64) = some (BitVec.ofNat 32 f.heCnt) := by
  rcases sep_iff.mp hm with ⟨mF, mR, hd, hu, ⟨h0, h1, h2, h3, h4, h5, h6, h7, hArr⟩, hmR⟩
  have harr : (array (t := i32) p
      [ BitVec.ofNat 32 f.surfId, BitVec.ofNat 32 f.surfKind
      , BitVec.ofNat 32 f.orientBit, BitVec.ofNat 32 f.originShell
      , BitVec.ofNat 32 f.originClass, BitVec.ofNat 32 f.kept
      , BitVec.ofNat 32 f.heFirst, BitVec.ofNat 32 f.heCnt ] ⋆ R) m :=
    sep_iff.mpr ⟨mF, mR, hd, hu, hArr, hmR⟩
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

/-! ## 5. `brep_uv_can_merge_collinear_wp` (`5`) -/

private theorem canMerge_reject_iff {P : Prop} (h : ¬ P) :
    (0#64 : BitVec 64) = 1#64 ↔ P :=
  ⟨fun hc => absurd hc (by decide), fun hp => absurd hp h⟩

set_option maxHeartbeats 800000 in
public theorem brep_uv_can_merge_collinear_wp (Γ : Env)
    (hMul : Γ.Has "brep_i64_mul_eq_i128" brepI64MulEqI128Spec) :
    ∀ xs m Q X, brepUvCanMergeCollinearSpec xs m Q X →
      Func.wp Γ brep_uv_can_merge_collinear.body xs m Q X := by
  dsimp [brep_uv_can_merge_collinear]
  rintro ⟨hesPtr, nHe, vertsPtr, nVerts, e1, ⟨⟩⟩ m Q X
    ⟨hes, verts, R, hLenH, hLenH56, hLenV, hLenV56, hm, hQ⟩
  have hmH : (UvHalfEdgeArrayAt hesPtr hes ⋆ (UvVert2ArrayAt vertsPtr verts ⋆ R)) m := by fperm hm
  have hmV : (UvVert2ArrayAt vertsPtr verts ⋆ (UvHalfEdgeArrayAt hesPtr hes ⋆ R)) m := by fperm hm
  unfold Func.wp brep_uv_can_merge_collinear_body
  sym =>
    fsteps_nogrp
    · ftactic => exact Or.inl rfl
    · ftactic =>
        have hge : nHe.toNat ≤ e1.toNat := by assumption
        exact canMerge_reject_iff fun ⟨he1, _⟩ => by omega
    · ftactic => intro hc; exact absurd hc (by decide)
    ftactic =>
      have he1Lt : e1.toNat < hes.length := by
        have : ¬ nHe.toNat ≤ e1.toNat := by assumption
        omega
      rcases uvHalfEdgeArrayAt_loads2 hmH e1 he1Lt with
        ⟨hVf1_32, hVt1_32, _, hNx1_32, _, hLp1_32, _,
         hLdVf1, hLdVt1, _, hLdNx1, _, hLdLp1, hLdFl1, _⟩
      let h1 := hes[e1.toNat]'he1Lt
      apply wp_load32_uv2 hLdNx1
    fsteps_nogrp
    · ftactic => exact Or.inl rfl
    · ftactic =>
        have hge : nHe.toNat ≤ h1.next % 2 ^ 32 % 2 ^ 64 := by assumption
        rw [Nat.mod_eq_of_lt hNx1_32, Nat.mod_eq_of_lt (by omega)] at hge
        exact canMerge_reject_iff fun ⟨_, he2, _⟩ => by omega
    · ftactic => intro hc; exact absurd hc (by decide)
    · ftactic => exact Or.inl rfl
    · ftactic =>
        have heq : BitVec.zeroExtend 64 (BitVec.ofNat 32 h1.next) = e1 := by assumption
        have hnxEq : h1.next = e1.toNat := (bv32_zext64_eq_iff2 hNx1_32 e1).mp heq
        exact canMerge_reject_iff fun ⟨_, _, hne, _⟩ => absurd hnxEq hne
    · ftactic => intro hc; exact absurd hc (by decide)
    ftactic =>
      have he2Lt : h1.next < hes.length := by
        have hlt : ¬ nHe.toNat ≤ h1.next % 2 ^ 32 % 2 ^ 64 := by assumption
        rw [Nat.mod_eq_of_lt hNx1_32, Nat.mod_eq_of_lt (by omega)] at hlt; dsimp only [h1]; omega
      have hE2Ne : h1.next ≠ e1.toNat := fun heq =>
        (by assumption : BitVec.zeroExtend 64 (BitVec.ofNat 32 h1.next) ≠ e1)
          ((bv32_zext64_eq_iff2 hNx1_32 e1).mpr heq)
      let e2K : BitVec 64 := BitVec.zeroExtend 64 (BitVec.ofNat 32 h1.next)
      have he2K : e2K.toNat = h1.next := bv32_zext64_toNat_uv2 _ hNx1_32
      have he2KLt : e2K.toNat < hes.length := by omega
      rcases uvHalfEdgeArrayAt_loads2 hmH e2K he2KLt with
        ⟨hVf2_32, hVt2_32, _, _, hPr2_32, hLp2_32, _,
         hLdVf2, hLdVt2, _, _, hLdPr2, hLdLp2, hLdFl2, _⟩
      have hE2Idx : hes[e2K.toNat]'he2KLt = hes[h1.next]'he2Lt := by congr 1
      let h2 := hes[h1.next]'he2Lt
      apply wp_load32_uv2 hLdPr2
    fsteps_nogrp
    · ftactic => exact Or.inl rfl
    · ftactic =>
        have hne : BitVec.zeroExtend 64 (BitVec.ofNat 32 (hes[e2K.toNat]'he2KLt).prev) ≠ e1 :=
          by assumption
        exact canMerge_reject_iff fun ⟨_, _, _, hpr, _⟩ => by
          apply hne; rw [hE2Idx]
          exact (bv32_zext64_eq_iff2 (by rw [← hE2Idx]; exact hPr2_32) e1).mpr hpr
    · ftactic => intro hc; exact absurd hc (by decide)
    ftactic => apply wp_load32_uv2 hLdLp1
    fsteps_nogrp
    ftactic => apply wp_load32_uv2 hLdLp2
    fsteps_nogrp
    · ftactic => exact Or.inl rfl
    · ftactic =>
        have hne : BitVec.ofNat 32 h1.loopId ≠ BitVec.ofNat 32 (hes[e2K.toNat]'he2KLt).loopId :=
          by assumption
        exact canMerge_reject_iff fun ⟨_, _, _, _, hlp, _⟩ => by
          apply hne; rw [hE2Idx]
          exact (bv32_ofNat_eq_iff2 hLp1_32 (by rw [← hE2Idx]; exact hLp2_32)).mpr hlp
    · ftactic => intro hc; exact absurd hc (by decide)
    ftactic => apply wp_load32_uv2 hLdVt1
    fsteps_nogrp
    ftactic => apply wp_load32_uv2 hLdVf2
    fsteps_nogrp
    · ftactic => exact Or.inl rfl
    · ftactic =>
        have hne : BitVec.ofNat 32 h1.vTo ≠ BitVec.ofNat 32 (hes[e2K.toNat]'he2KLt).vFrom :=
          by assumption
        exact canMerge_reject_iff fun ⟨_, _, _, _, _, hvt, _⟩ => by
          apply hne; rw [hE2Idx]
          exact (bv32_ofNat_eq_iff2 hVt1_32 (by rw [← hE2Idx]; exact hVf2_32)).mpr hvt
    · ftactic => intro hc; exact absurd hc (by decide)
    ftactic => apply wp_load32_uv2 hLdFl1
    fsteps_nogrp
    ftactic => apply wp_load32_uv2 hLdFl2
    fsteps_nogrp
    · ftactic => exact Or.inl rfl
    · ftactic =>
        have hne : h1.flags ≠ (hes[e2K.toNat]'he2KLt).flags := by assumption
        exact canMerge_reject_iff fun ⟨_, _, _, _, _, _, hfl, _⟩ => hne (by rw [hE2Idx]; exact hfl)
    · ftactic => intro hc; exact absurd hc (by decide)
    · ftactic => exact Or.inl rfl
    · ftactic =>
        have hne : h1.flags &&& 15#32 ≠ 10#32 := by assumption
        exact canMerge_reject_iff fun ⟨_, _, _, _, _, _, _, hflm, _⟩ => hne hflm
    · ftactic => intro hc; exact absurd hc (by decide)
    ftactic => apply wp_load32_uv2 hLdVf1
    fsteps_nogrp
    ftactic => apply wp_load32_uv2 hLdVt1
    fsteps_nogrp
    ftactic => apply wp_load32_uv2 hLdVt2
    fsteps_nogrp
    · ftactic => exact Or.inl rfl
    · ftactic =>
        have hge : nVerts.toNat ≤ h1.vFrom % 2 ^ 32 % 2 ^ 64 := by assumption
        rw [Nat.mod_eq_of_lt hVf1_32, Nat.mod_eq_of_lt (by omega)] at hge
        exact canMerge_reject_iff fun ⟨_, _, _, _, _, _, _, _, hv0, _⟩ => by omega
    · ftactic => intro hc; exact absurd hc (by decide)
    · ftactic => exact Or.inl rfl
    · ftactic =>
        have hge : nVerts.toNat ≤ h1.vTo % 2 ^ 32 % 2 ^ 64 := by assumption
        rw [Nat.mod_eq_of_lt hVt1_32, Nat.mod_eq_of_lt (by omega)] at hge
        exact canMerge_reject_iff fun ⟨_, _, _, _, _, _, _, _, _, hv1, _⟩ => by omega
    · ftactic => intro hc; exact absurd hc (by decide)
    · ftactic => exact Or.inl rfl
    · ftactic =>
        have hge : nVerts.toNat ≤ (hes[e2K.toNat]'he2KLt).vTo % 2 ^ 32 % 2 ^ 64 := by assumption
        rw [Nat.mod_eq_of_lt hVt2_32, Nat.mod_eq_of_lt (by omega)] at hge
        exact canMerge_reject_iff fun ⟨_, _, _, _, _, _, _, _, _, _, hv2, _⟩ => by
          rw [hE2Idx] at hge; dsimp only [h1] at hge; omega
    · ftactic => intro hc; exact absurd hc (by decide)
    ftactic =>
      have hv0Lt : h1.vFrom < verts.length := by
        have hlt : ¬ nVerts.toNat ≤ h1.vFrom % 2 ^ 32 % 2 ^ 64 := by assumption
        rw [Nat.mod_eq_of_lt hVf1_32, Nat.mod_eq_of_lt (by omega)] at hlt; dsimp only [h1]; omega
      have hv1Lt : h1.vTo < verts.length := by
        have hlt : ¬ nVerts.toNat ≤ h1.vTo % 2 ^ 32 % 2 ^ 64 := by assumption
        rw [Nat.mod_eq_of_lt hVt1_32, Nat.mod_eq_of_lt (by omega)] at hlt; dsimp only [h1]; omega
      have hv2Lt : h2.vTo < verts.length := by
        have hlt : ¬ nVerts.toNat ≤ (hes[e2K.toNat]'he2KLt).vTo % 2 ^ 32 % 2 ^ 64 := by assumption
        rw [Nat.mod_eq_of_lt hVt2_32, Nat.mod_eq_of_lt (by omega), hE2Idx] at hlt
        dsimp only [h2]; omega
      let k0 : BitVec 64 := BitVec.zeroExtend 64 (BitVec.ofNat 32 h1.vFrom)
      let k1 : BitVec 64 := BitVec.zeroExtend 64 (BitVec.ofNat 32 h1.vTo)
      let k2 : BitVec 64 := BitVec.zeroExtend 64 (BitVec.ofNat 32 (hes[e2K.toNat]'he2KLt).vTo)
      have hk0 : k0.toNat = h1.vFrom := bv32_zext64_toNat_uv2 _ hVf1_32
      have hk1 : k1.toNat = h1.vTo := bv32_zext64_toNat_uv2 _ hVt1_32
      have hk2 : k2.toNat = h2.vTo := by rw [bv32_zext64_toNat_uv2 _ hVt2_32, hE2Idx]
      have hk0Lt : k0.toNat < verts.length := by omega
      have hk1Lt : k1.toNat < verts.length := by omega
      have hk2Lt : k2.toNat < verts.length := by omega
      obtain ⟨hLdU0, hLdV0⟩ := uvVert2ArrayAt_loads hmV k0 hk0Lt
      obtain ⟨hLdU1, hLdV1⟩ := uvVert2ArrayAt_loads hmV k1 hk1Lt
      obtain ⟨hLdU2, hLdV2⟩ := uvVert2ArrayAt_loads hmV k2 hk2Lt
      have hp0Idx : verts[k0.toNat]'hk0Lt = verts[h1.vFrom]'hv0Lt := by congr 1
      have hp1Idx : verts[k1.toNat]'hk1Lt = verts[h1.vTo]'hv1Lt := by congr 1
      have hp2Idx : verts[k2.toNat]'hk2Lt = verts[h2.vTo]'hv2Lt := by congr 1
      have hPr2Eq : h2.prev = e1.toNat := by
        have h : BitVec.zeroExtend 64 (BitVec.ofNat 32 (hes[e2K.toNat]'he2KLt).prev) = e1 :=
          by assumption
        dsimp only [h2]; rw [← hE2Idx]; exact (bv32_zext64_eq_iff2 hPr2_32 e1).mp h
      have hLpEq : h1.loopId = h2.loopId := by
        have h : BitVec.ofNat 32 h1.loopId = BitVec.ofNat 32 (hes[e2K.toNat]'he2KLt).loopId :=
          by assumption
        dsimp only [h2]; rw [← hE2Idx]; exact (bv32_ofNat_eq_iff2 hLp1_32 hLp2_32).mp h
      have hVtEq : h1.vTo = h2.vFrom := by
        have h : BitVec.ofNat 32 h1.vTo = BitVec.ofNat 32 (hes[e2K.toNat]'he2KLt).vFrom :=
          by assumption
        dsimp only [h2]; rw [← hE2Idx]; exact (bv32_ofNat_eq_iff2 hVt1_32 hVf2_32).mp h
      have hFlEq : h1.flags = h2.flags := by
        have h : h1.flags = (hes[e2K.toNat]'he2KLt).flags := by assumption
        dsimp only [h2]; rw [← hE2Idx]; exact h
      have hFlMask : h1.flags &&& 15#32 = uvHeLineFlag ||| uvHeActiveFlag := by assumption
      apply wp_load64_uv2 hLdU0
    fsteps_nogrp
    ftactic => apply wp_load64_uv2 hLdV0
    fsteps_nogrp
    ftactic => apply wp_load64_uv2 hLdU1
    fsteps_nogrp
    ftactic => apply wp_load64_uv2 hLdV1
    fsteps_nogrp
    ftactic => apply wp_load64_uv2 hLdU2
    fsteps_nogrp
    ftactic => apply wp_load64_uv2 hLdV2
    fsteps_nogrp
    · ftactic => exact Or.inl rfl
    · ftactic =>
        have hn := not_uvInCoordRange_of_slt_lo (by assumption)
        rw [hp0Idx] at hn
        exact canMerge_reject_iff fun ⟨_, _, _, _, _, _, _, _, _, _, _, hr, _⟩ => hn hr
    · ftactic => intro hc; exact absurd hc (by decide)
    · ftactic => exact Or.inl rfl
    · ftactic =>
        have hn := not_uvInCoordRange_of_slt_hi (by assumption)
        rw [hp0Idx] at hn
        exact canMerge_reject_iff fun ⟨_, _, _, _, _, _, _, _, _, _, _, hr, _⟩ => hn hr
    · ftactic => intro hc; exact absurd hc (by decide)
    · ftactic => exact Or.inl rfl
    · ftactic =>
        have hn := not_uvInCoordRange_of_slt_lo (by assumption)
        rw [hp0Idx] at hn
        exact canMerge_reject_iff fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, hr, _⟩ => hn hr
    · ftactic => intro hc; exact absurd hc (by decide)
    · ftactic => exact Or.inl rfl
    · ftactic =>
        have hn := not_uvInCoordRange_of_slt_hi (by assumption)
        rw [hp0Idx] at hn
        exact canMerge_reject_iff fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, hr, _⟩ => hn hr
    · ftactic => intro hc; exact absurd hc (by decide)
    · ftactic => exact Or.inl rfl
    · ftactic =>
        have hn := not_uvInCoordRange_of_slt_lo (by assumption)
        rw [hp1Idx] at hn
        exact canMerge_reject_iff fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hr, _⟩ => hn hr
    · ftactic => intro hc; exact absurd hc (by decide)
    · ftactic => exact Or.inl rfl
    · ftactic =>
        have hn := not_uvInCoordRange_of_slt_hi (by assumption)
        rw [hp1Idx] at hn
        exact canMerge_reject_iff fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hr, _⟩ => hn hr
    · ftactic => intro hc; exact absurd hc (by decide)
    · ftactic => exact Or.inl rfl
    · ftactic =>
        have hn := not_uvInCoordRange_of_slt_lo (by assumption)
        rw [hp1Idx] at hn
        exact canMerge_reject_iff fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hr, _⟩ => hn hr
    · ftactic => intro hc; exact absurd hc (by decide)
    · ftactic => exact Or.inl rfl
    · ftactic =>
        have hn := not_uvInCoordRange_of_slt_hi (by assumption)
        rw [hp1Idx] at hn
        exact canMerge_reject_iff fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hr, _⟩ => hn hr
    · ftactic => intro hc; exact absurd hc (by decide)
    · ftactic => exact Or.inl rfl
    · ftactic =>
        have hn := not_uvInCoordRange_of_slt_lo (by assumption)
        rw [hp2Idx] at hn
        exact canMerge_reject_iff fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hr, _⟩ => hn hr
    · ftactic => intro hc; exact absurd hc (by decide)
    · ftactic => exact Or.inl rfl
    · ftactic =>
        have hn := not_uvInCoordRange_of_slt_hi (by assumption)
        rw [hp2Idx] at hn
        exact canMerge_reject_iff fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hr, _⟩ => hn hr
    · ftactic => intro hc; exact absurd hc (by decide)
    · ftactic => exact Or.inl rfl
    · ftactic =>
        have hn := not_uvInCoordRange_of_slt_lo (by assumption)
        rw [hp2Idx] at hn
        exact canMerge_reject_iff
          fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hr, _⟩ => hn hr
    · ftactic => intro hc; exact absurd hc (by decide)
    · ftactic => exact Or.inl rfl
    · ftactic =>
        have hn := not_uvInCoordRange_of_slt_hi (by assumption)
        rw [hp2Idx] at hn
        exact canMerge_reject_iff
          fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hr, _⟩ => hn hr
    · ftactic => intro hc; exact absurd hc (by decide)
    ftactic =>
      have hRu0 : uvInCoordRange (verts[h1.vFrom]'hv0Lt).u.toInt := by
        rw [← hp0Idx]; exact uvInCoordRange_of_slt_false (by assumption) (by assumption)
      have hRv0 : uvInCoordRange (verts[h1.vFrom]'hv0Lt).v.toInt := by
        rw [← hp0Idx]; exact uvInCoordRange_of_slt_false (by assumption) (by assumption)
      have hRu1 : uvInCoordRange (verts[h1.vTo]'hv1Lt).u.toInt := by
        rw [← hp1Idx]; exact uvInCoordRange_of_slt_false (by assumption) (by assumption)
      have hRv1 : uvInCoordRange (verts[h1.vTo]'hv1Lt).v.toInt := by
        rw [← hp1Idx]; exact uvInCoordRange_of_slt_false (by assumption) (by assumption)
      have hRu2 : uvInCoordRange (verts[h2.vTo]'hv2Lt).u.toInt := by
        rw [← hp2Idx]; exact uvInCoordRange_of_slt_false (by assumption) (by assumption)
      have hRv2 : uvInCoordRange (verts[h2.vTo]'hv2Lt).v.toInt := by
        rw [← hp2Idx]; exact uvInCoordRange_of_slt_false (by assumption) (by assumption)
      let p0 := verts[h1.vFrom]'hv0Lt
      let p1 := verts[h1.vTo]'hv1Lt
      let p2 := verts[h2.vTo]'hv2Lt
      have hDu1 := bv64_sub_toInt_of_range hRu0 hRu1
      have hDv1 := bv64_sub_toInt_of_range hRv0 hRv1
      have hDu2 := bv64_sub_toInt_of_range hRu1 hRu2
      have hDv2 := bv64_sub_toInt_of_range hRv1 hRv2
      apply wp_call_of_spec; apply hMul; dsimp only [vals, Arg.val, brepI64MulEqI128Spec]
      intro rc hrc hiff
      rcases hrc with rfl | rfl
      · sym =>
          fsteps
          · ftactic => exact Or.inl rfl
          · ftactic =>
              exact canMerge_reject_iff
                fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcol, _⟩ => by
                have h1eq : (0#64 : BitVec 64) = 1#64 := hiff.mpr (by
                  rw [hp0Idx, hp1Idx, hp2Idx, hDu1.1, hDv2.1, hDv1.1, hDu2.1]; exact hcol)
                exact absurd h1eq (by decide)
          · ftactic => intro hc; exact absurd hc (by decide)
      · have hCol : uvCollinearInt p0.u.toInt p0.v.toInt p1.u.toInt p1.v.toInt
            p2.u.toInt p2.v.toInt := by
          have hmul := hiff.mp rfl
          rw [hp0Idx, hp1Idx, hp2Idx, hDu1.1, hDv2.1, hDv1.1, hDu2.1] at hmul; exact hmul
        let q0 := verts[k0.toNat]'hk0Lt
        let q1 := verts[k1.toNat]'hk1Lt
        let q2 := verts[k2.toNat]'hk2Lt
        have hFwdIff := uvForwardMono_iff_xor_of_collinear hCol
          (du1 := q1.u - q0.u) (dv1 := q1.v - q0.v) (du2 := q2.u - q1.u) (dv2 := q2.v - q1.v)
          (by dsimp only [q0, q1]; rw [hp0Idx, hp1Idx]; exact hDu1.1)
          (by dsimp only [q0, q1]; rw [hp0Idx, hp1Idx]; exact hDv1.1)
          (by dsimp only [q1, q2]; rw [hp1Idx, hp2Idx]; exact hDu2.1)
          (by dsimp only [q1, q2]; rw [hp1Idx, hp2Idx]; exact hDv2.1)
        have hMergeOf :
            uvForwardMonoInt p0.u.toInt p0.v.toInt p1.u.toInt p1.v.toInt p2.u.toInt p2.v.toInt →
            CanMergeCollinear hes verts e1.toNat := fun hfwd =>
          ⟨he1Lt, he2Lt, hE2Ne, hPr2Eq, hLpEq, hVtEq, hFlEq, hFlMask,
           hv0Lt, hv1Lt, hv2Lt, hRu0, hRv0, hRu1, hRv1, hRu2, hRv2, hCol, hfwd⟩
        have hBetOf :
            uvForwardMonoInt p0.u.toInt p0.v.toInt p1.u.toInt p1.v.toInt p2.u.toInt p2.v.toInt →
            ∃ (he1 : e1.toNat < hes.length) (he2 : (hes[e1.toNat]'he1).next < hes.length)
              (hv0 : (hes[e1.toNat]'he1).vFrom < verts.length)
              (hv1 : (hes[e1.toNat]'he1).vTo < verts.length)
              (hv2 : (hes[(hes[e1.toNat]'he1).next]'he2).vTo < verts.length),
              let r0 := verts[(hes[e1.toNat]'he1).vFrom]'hv0
              let r1 := verts[(hes[e1.toNat]'he1).vTo]'hv1
              let r2 := verts[(hes[(hes[e1.toNat]'he1).next]'he2).vTo]'hv2
              uvStrictBetweenInt r0.u.toInt r0.v.toInt r1.u.toInt r1.v.toInt
                r2.u.toInt r2.v.toInt :=
          fun hfwd => ⟨he1Lt, he2Lt, hv0Lt, hv1Lt, hv2Lt,
            uvCollinear_forward_implies_strictBetween hCol hfwd⟩
        clear hiff hm hmH hmV
        sym =>
          fsteps
          · ftactic => exact Or.inl rfl
          · ftactic =>
              have hdu1Ne : q1.u - q0.u ≠ 0#64 := by assumption
              have hdu2Eq : q2.u - q1.u = 0#64 := by assumption
              exact canMerge_reject_iff
                fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfwd⟩ => by
                have h := hFwdIff.mp hfwd; simp only [hdu1Ne] at h; exact absurd hdu2Eq h.1
          · ftactic => intro hc; exact absurd hc (by decide)
          · ftactic => exact Or.inr rfl
          · ftactic =>
              have hdu1Ne : q1.u - q0.u ≠ 0#64 := by assumption
              have hfwd := hFwdIff.mpr (by
                simp only [hdu1Ne]
                exact ⟨by assumption, by assumption⟩)
              exact ⟨fun _ => hMergeOf hfwd, fun _ => rfl⟩
          · ftactic =>
              have hdu1Ne : q1.u - q0.u ≠ 0#64 := by assumption
              have hfwd := hFwdIff.mpr (by
                simp only [hdu1Ne]
                exact ⟨by assumption, by assumption⟩)
              intro _; exact hBetOf hfwd
          · ftactic => exact Or.inl rfl
          · ftactic =>
              have hdu1Ne : q1.u - q0.u ≠ 0#64 := by assumption
              have hxorNe : (((q1.u - q0.u) ^^^ (q2.u - q1.u)) >>> 63#64) ≠ 0#64 := by assumption
              exact canMerge_reject_iff
                fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfwd⟩ => by
                have h := hFwdIff.mp hfwd; simp only [hdu1Ne] at h; exact absurd h.2 hxorNe
          · ftactic => intro hc; exact absurd hc (by decide)
          · ftactic => exact Or.inl rfl
          · ftactic =>
              have hdu1Eq : q1.u - q0.u = 0#64 := by assumption
              have hdv1Eq : q1.v - q0.v = 0#64 := by assumption
              exact canMerge_reject_iff
                fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfwd⟩ => by
                have h := hFwdIff.mp hfwd
                simp only [hdu1Eq, not_true_eq_false, ↓reduceIte] at h; exact absurd hdv1Eq h.1
          · ftactic => intro hc; exact absurd hc (by decide)
          · ftactic => exact Or.inl rfl
          · ftactic =>
              have hdu1Eq : q1.u - q0.u = 0#64 := by assumption
              have hdv2Eq : q2.v - q1.v = 0#64 := by assumption
              exact canMerge_reject_iff
                fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfwd⟩ => by
                have h := hFwdIff.mp hfwd
                simp only [hdu1Eq, not_true_eq_false, ↓reduceIte] at h; exact absurd hdv2Eq h.2.1
          · ftactic => intro hc; exact absurd hc (by decide)
          · ftactic => exact Or.inr rfl
          · ftactic =>
              have hdu1Eq : q1.u - q0.u = 0#64 := by assumption
              have hfwd := hFwdIff.mpr (by
                simp only [hdu1Eq, not_true_eq_false, ↓reduceIte]
                exact ⟨by assumption, by assumption, by assumption⟩)
              exact ⟨fun _ => hMergeOf hfwd, fun _ => rfl⟩
          · ftactic =>
              have hdu1Eq : q1.u - q0.u = 0#64 := by assumption
              have hfwd := hFwdIff.mpr (by
                simp only [hdu1Eq, not_true_eq_false, ↓reduceIte]
                exact ⟨by assumption, by assumption, by assumption⟩)
              intro _; exact hBetOf hfwd
          · ftactic => exact Or.inl rfl
          · ftactic =>
              have hdu1Eq : q1.u - q0.u = 0#64 := by assumption
              have hxorNe : (((q1.v - q0.v) ^^^ (q2.v - q1.v)) >>> 63#64) ≠ 0#64 := by assumption
              exact canMerge_reject_iff
                fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfwd⟩ => by
                have h := hFwdIff.mp hfwd
                simp only [hdu1Eq, not_true_eq_false, ↓reduceIte] at h
                exact absurd h.2.2 hxorNe
          · ftactic => intro hc; exact absurd hc (by decide)

#assert_std3 brep_uv_can_merge_collinear_wp

/-! ## 6. `brep_uv_cw_hole_probe_edge_wp` (`6`) -/

private def CwEnterInv (hes : List UvHalfEdgeModel) (sk : List (BitVec 64))
    (nHe targetLoop minVert : BitVec 64) (upto : Nat)
    (bestE bestKey tie : BitVec 64) : Prop :=
  (bestE = nHe ∨
    ∃ (_ : bestE.toNat < upto) (hbL : bestE.toNat < hes.length) (hbs : bestE.toNat < sk.length),
      (hes[bestE.toNat]'hbL).isActive ∧
      (hes[bestE.toNat]'hbL).loopId = targetLoop.toNat ∧
      (hes[bestE.toNat]'hbL).vTo = minVert.toNat ∧
      bestKey = sk[bestE.toNat]'hbs) ∧
  (bestE = nHe →
    ∀ (j : Nat) (_ : j < upto) (hjL : j < hes.length),
      ¬ ((hes[j]'hjL).isActive ∧ (hes[j]'hjL).loopId = targetLoop.toNat ∧
         (hes[j]'hjL).vTo = minVert.toNat)) ∧
  (bestE ≠ nHe →
    ∀ (j : Nat) (_ : j < upto) (hjL : j < hes.length) (hjs : j < sk.length),
      (hes[j]'hjL).isActive → (hes[j]'hjL).loopId = targetLoop.toNat →
      (hes[j]'hjL).vTo = minVert.toNat →
      bestKey ≤ sk[j]'hjs ∧ (tie = 0#64 → j ≠ bestE.toNat → bestKey < sk[j]'hjs)) ∧
  (bestE ≠ nHe → tie ≠ 0#64 →
    ∃ (j : Nat) (_ : j < upto) (hjL : j < hes.length) (hjs : j < sk.length),
      j ≠ bestE.toNat ∧ (hes[j]'hjL).isActive ∧
      (hes[j]'hjL).loopId = targetLoop.toNat ∧
      (hes[j]'hjL).vTo = minVert.toNat ∧
      sk[j]'hjs = bestKey)

private def CwOutInv (hes : List UvHalfEdgeModel) (sk : List (BitVec 64))
    (targetLoop minVert : BitVec 64) (upto : Nat)
    (hasOut minOutKey : BitVec 64) : Prop :=
  (hasOut = 0#64 ∨ hasOut = 1#64) ∧
  (hasOut = 0#64 →
    ∀ (j : Nat) (_ : j < upto) (hjL : j < hes.length),
      ¬ ((hes[j]'hjL).isActive ∧ (hes[j]'hjL).loopId = targetLoop.toNat ∧
         (hes[j]'hjL).vFrom = minVert.toNat)) ∧
  (hasOut = 1#64 →
    (∃ (j : Nat) (_ : j < upto) (hjL : j < hes.length) (hjs : j < sk.length),
      (hes[j]'hjL).isActive ∧ (hes[j]'hjL).loopId = targetLoop.toNat ∧
      (hes[j]'hjL).vFrom = minVert.toNat ∧ minOutKey = sk[j]'hjs) ∧
    ∀ (j : Nat) (_ : j < upto) (hjL : j < hes.length) (hjs : j < sk.length),
      (hes[j]'hjL).isActive → (hes[j]'hjL).loopId = targetLoop.toNat →
      (hes[j]'hjL).vFrom = minVert.toNat → minOutKey ≤ sk[j]'hjs)

private theorem cwEnterInv_skip {hes : List UvHalfEdgeModel} {sk : List (BitVec 64)}
    {nHe lp mv : BitVec 64} {i : Nat} {hi : i < hes.length} {be bk tie : BitVec 64}
    (hInv : CwEnterInv hes sk nHe lp mv i be bk tie)
    (hSkip : ¬ ((hes[i]'hi).isActive ∧ (hes[i]'hi).loopId = lp.toNat ∧
      (hes[i]'hi).vTo = mv.toNat)) :
    CwEnterInv hes sk nHe lp mv (i + 1) be bk tie := by
  rcases hInv with ⟨hB, hNone, hMin, hTie⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases hB with rfl | ⟨hb, hbL, hbs, h1, h2, h3, h4⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨by omega, hbL, hbs, h1, h2, h3, h4⟩
  · intro heq j hj hjL
    by_cases hje : j = i
    · subst hje; exact hSkip
    · exact hNone heq j (by omega) hjL
  · intro hne j hj hjL hjs h1 h2 h3
    by_cases hje : j = i
    · subst hje; exact absurd ⟨h1, h2, h3⟩ hSkip
    · exact hMin hne j (by omega) hjL hjs h1 h2 h3
  · intro hne ht
    obtain ⟨j, hj, hjL, hjs, h1, h2, h3, h4, h5⟩ := hTie hne ht
    exact ⟨j, by omega, hjL, hjs, h1, h2, h3, h4, h5⟩

private theorem cwOutInv_skip {hes : List UvHalfEdgeModel} {sk : List (BitVec 64)}
    {lp mv : BitVec 64} {i : Nat} {hi : i < hes.length} {ho mok : BitVec 64}
    (hInv : CwOutInv hes sk lp mv i ho mok)
    (hSkip : ¬ ((hes[i]'hi).isActive ∧ (hes[i]'hi).loopId = lp.toNat ∧
      (hes[i]'hi).vFrom = mv.toNat)) :
    CwOutInv hes sk lp mv (i + 1) ho mok := by
  rcases hInv with ⟨hBit, h0, h1⟩
  refine ⟨hBit, ?_, ?_⟩
  · intro hz j hj hjL
    by_cases hje : j = i
    · subst hje; exact hSkip
    · exact h0 hz j (by omega) hjL
  · intro h1eq
    obtain ⟨⟨j0, hj0, hj0L, hj0s, ha, hb, hc, hd⟩, hall⟩ := h1 h1eq
    refine ⟨⟨j0, by omega, hj0L, hj0s, ha, hb, hc, hd⟩, fun j hj hjL hjs h1' h2' h3' => ?_⟩
    by_cases hje : j = i
    · subst hje; exact absurd ⟨h1', h2', h3'⟩ hSkip
    · exact hall j (by omega) hjL hjs h1' h2' h3'

set_option maxHeartbeats 800000 in
public theorem brep_uv_cw_hole_probe_edge_wp (Γ : Env) :
    ∀ xs m Q X, brepUvCwHoleProbeEdgeSpec xs m Q X →
      Func.wp Γ brep_uv_cw_hole_probe_edge.body xs m Q X := by
  dsimp [brep_uv_cw_hole_probe_edge]
  rintro ⟨hesPtr, slabPtr, nHe, targetLoop, minVert, ⟨⟩⟩ m Q X
    ⟨hes, slabKeys, R, hLenH, hLenS, hLen56, hm, hQ⟩
  have hmH : (UvHalfEdgeArrayAt hesPtr hes ⋆ (array64 slabPtr slabKeys ⋆ R)) m := by fperm hm
  have hmS : (array64 slabPtr slabKeys ⋆ (UvHalfEdgeArrayAt hesPtr hes ⋆ R)) m := by fperm hm
  unfold Func.wp brep_uv_cw_hole_probe_edge_body
  sym =>
    fsteps_nogrp
    ftactic =>
      floop_inv
        (inv := fun (bestE, bestKey, tie, hasOut, minOutKey, i, ()) ml =>
          ml = m ∧ i.toNat ≤ hes.length ∧
          CwEnterInv hes slabKeys nHe targetLoop minVert i.toNat bestE bestKey tie ∧
          CwOutInv hes slabKeys targetLoop minVert i.toNat hasOut minOutKey)
        (μ := fun (_, _, _, _, _, i, ()) => hes.length - i.toNat)
      · fjump
        refine ⟨rfl, Nat.zero_le _, ?_, ?_⟩
        · refine ⟨Or.inl rfl, fun _ j hj _ => by change j < 0 at hj; omega,
            fun hne => absurd rfl hne, fun hne => absurd rfl hne⟩
        · refine ⟨Or.inl rfl, fun _ j hj _ => by change j < 0 at hj; omega,
            fun h1 => absurd h1 (by decide)⟩
      · rename_i ih hiLe hEnt hOut
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hiLt : i.toNat < hes.length := by
                have : i.toNat < nHe.toNat := by assumption
                omega
              have hiS : i.toNat < slabKeys.length := by omega
              have hi1 : (i + 1).toNat = i.toNat + 1 := by
                change (i + 1#64).toNat = i.toNat + 1
                rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              rcases uvHalfEdgeArrayAt_loads2 hmH i hiLt with
                ⟨hVf32, hVt32, _, _, _, hLp32, _,
                 hLdVf, hLdVt, _, _, _, hLdLp, hLdFl, _⟩
              have hLdSk : loadVal m i64 (slabPtr + i * 8#64) = some (slabKeys[i.toNat]'hiS) := by
                have hptr : slabPtr + i * 8#64 = slabPtr + BitVec.ofNat 64 (8 * i.toNat) := by
                  congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
                rw [hptr]; exact loadVal_array64 hiS hmS
              let h := hes[i.toNat]'hiLt
              let sk := slabKeys[i.toNat]'hiS
              apply wp_join_group (ts := [i64, i64, i64, i64, i64])
                (P := fun (be, bk, t, ho, mok, ()) ml =>
                  ml = m ∧
                  CwEnterInv hes slabKeys nHe targetLoop minVert (i.toNat + 1) be bk t ∧
                  CwOutInv hes slabKeys targetLoop minVert (i.toNat + 1) ho mok)
              · rintro _J ⟨be, bk, t, ho, mok, ⟨⟩⟩ ml ⟨rfl, hE1, hO1⟩
                dsimp only [Blocks.get]
                sym =>
                  fsteps
                  · ftactic => omega
                  · ftactic =>
                      exact ⟨rfl, by rw [hi1]; omega, by rw [hi1]; exact hE1,
                        by rw [hi1]; exact hO1⟩
              · intro Jout hJout
                apply wp_load32_uv2 hLdFl
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hAct : h.isActive := by assumption
                      apply wp_load32_uv2 hLdLp
                    fsteps_nogrp
                    · ftactic =>
                        have hLpEq : h.loopId = targetLoop.toNat := by
                          have h1 : BitVec.zeroExtend 64 (BitVec.ofNat 32 h.loopId) = targetLoop :=
                            by assumption
                          exact (bv32_zext64_eq_iff2 hLp32 targetLoop).mp h1
                        apply wp_load64_uv2 hLdSk
                      fsteps_nogrp
                      ftactic =>
                        apply wp_join_group (ts := [i64, i64, i64])
                          (P := fun (be, bk, t, ()) ml =>
                            ml = m ∧
                            CwEnterInv hes slabKeys nHe targetLoop minVert (i.toNat + 1) be bk t)
                        · rintro _Jin ⟨be, bk, t, ⟨⟩⟩ ml ⟨rfl, hE1⟩
                          dsimp only [Blocks.get]
                          sym =>
                            fsteps
                            ftactic => apply wp_load32_uv2 hLdVf
                            fsteps
                            · ftactic =>
                                have hVfEq : h.vFrom = minVert.toNat :=
                                  (bv32_zext64_eq_iff2 hVf32 minVert).mp (by assumption)
                                have hho0 : hasOut = 0#64 := by assumption
                                refine ⟨rfl, hE1, Or.inr rfl, fun hc => absurd hc (by decide),
                                  fun _ => ?_⟩
                                refine ⟨⟨i.toNat, by omega, hiLt, hiS, hAct, hLpEq, hVfEq, rfl⟩,
                                  fun j hj hjL hjs ha hb hc => ?_⟩
                                by_cases hje : j = i.toNat
                                · subst hje; exact BitVec.le_refl _
                                · exact absurd ⟨ha, hb, hc⟩ (hOut.2.1 hho0 j (by omega) hjL)
                            · ftactic =>
                                have hVfEq : h.vFrom = minVert.toNat :=
                                  (bv32_zext64_eq_iff2 hVf32 minVert).mp (by assumption)
                                have hho1 : hasOut = 1#64 := by
                                  have hne : hasOut ≠ 0#64 := by assumption
                                  rcases hOut.1 with h0 | h1
                                  · exact absurd h0 hne
                                  · exact h1
                                have hlt : sk < minOutKey := BitVec.lt_def.mpr (by assumption)
                                refine ⟨rfl, hE1, Or.inr rfl, fun hc => absurd hc (by decide),
                                  fun _ => ?_⟩
                                refine ⟨⟨i.toNat, by omega, hiLt, hiS, hAct, hLpEq, hVfEq, rfl⟩,
                                  fun j hj hjL hjs ha hb hc => ?_⟩
                                by_cases hje : j = i.toNat
                                · subst hje; exact BitVec.le_refl _
                                · have hle := (hOut.2.2 hho1).2 j (by omega) hjL hjs ha hb hc
                                  exact BitVec.le_trans (BitVec.le_of_lt hlt) hle
                            · ftactic =>
                                have hVfEq : h.vFrom = minVert.toNat :=
                                  (bv32_zext64_eq_iff2 hVf32 minVert).mp (by assumption)
                                have hho1 : hasOut = 1#64 := by
                                  have hne : hasOut ≠ 0#64 := by assumption
                                  rcases hOut.1 with h0 | h1
                                  · exact absurd h0 hne
                                  · exact h1
                                have hge : minOutKey ≤ sk := by
                                  have hnl : ¬ sk.toNat < minOutKey.toNat := by assumption
                                  rw [BitVec.le_def]; omega
                                refine ⟨rfl, hE1, hOut.1,
                                  fun hc => absurd (hho1.symm.trans hc) (by decide), fun _ => ?_⟩
                                obtain ⟨⟨j0, hj0, hj0L, hj0s, ha0, hb0, hc0, hd0⟩, hall⟩ :=
                                  hOut.2.2 hho1
                                refine ⟨⟨j0, by omega, hj0L, hj0s, ha0, hb0, hc0, hd0⟩,
                                  fun j hj hjL hjs ha hb hc => ?_⟩
                                by_cases hje : j = i.toNat
                                · subst hje; exact hge
                                · exact hall j (by omega) hjL hjs ha hb hc
                            · ftactic =>
                                have hVfNe : h.vFrom ≠ minVert.toNat := fun heq =>
                                  (by assumption :
                                    BitVec.zeroExtend 64 (BitVec.ofNat 32 h.vFrom) ≠ minVert)
                                    ((bv32_zext64_eq_iff2 hVf32 minVert).mpr heq)
                                exact ⟨rfl, hE1, cwOutInv_skip hOut (fun ⟨_, _, hf⟩ => hVfNe hf)⟩
                        · intro Jin hJin
                          apply wp_load32_uv2 hLdVt
                          sym =>
                            fsteps
                            · ftactic =>
                                have hVtEq : h.vTo = minVert.toNat :=
                                  (bv32_zext64_eq_iff2 hVt32 minVert).mp (by assumption)
                                have hbeEq : bestE = nHe := by assumption
                                have hiNeN : i ≠ nHe := fun heq => by
                                  have := congrArg BitVec.toNat heq; omega
                                refine ⟨rfl, Or.inr ⟨by omega, hiLt, hiS, hAct, hLpEq, hVtEq, rfl⟩,
                                  fun hc => absurd hc hiNeN, ?_, fun _ ht => absurd rfl ht⟩
                                intro _ j hj hjL hjs ha hb hc
                                by_cases hje : j = i.toNat
                                · subst hje; exact ⟨BitVec.le_refl _, fun _ hne => absurd rfl hne⟩
                                · exact absurd ⟨ha, hb, hc⟩ (hEnt.2.1 hbeEq j (by omega) hjL)
                            · ftactic =>
                                have hVtEq : h.vTo = minVert.toNat :=
                                  (bv32_zext64_eq_iff2 hVt32 minVert).mp (by assumption)
                                have hbeNe : bestE ≠ nHe := by assumption
                                have hlt : sk < bestKey := BitVec.lt_def.mpr (by assumption)
                                have hiNeN : i ≠ nHe := fun heq => by
                                  have := congrArg BitVec.toNat heq; omega
                                refine ⟨rfl, Or.inr ⟨by omega, hiLt, hiS, hAct, hLpEq, hVtEq, rfl⟩,
                                  fun hc => absurd hc hiNeN, ?_, fun _ ht => absurd rfl ht⟩
                                intro _ j hj hjL hjs ha hb hc
                                by_cases hje : j = i.toNat
                                · subst hje; exact ⟨BitVec.le_refl _, fun _ hne => absurd rfl hne⟩
                                · have hle := (hEnt.2.2.1 hbeNe j (by omega) hjL hjs ha hb hc).1
                                  have hltj : sk < slabKeys[j]'hjs := by
                                    rw [BitVec.lt_def] at hlt ⊢; rw [BitVec.le_def] at hle; omega
                                  exact ⟨BitVec.le_of_lt hltj, fun _ _ => hltj⟩
                            · ftactic =>
                                have hVtEq : h.vTo = minVert.toNat :=
                                  (bv32_zext64_eq_iff2 hVt32 minVert).mp (by assumption)
                                have hbeNe : bestE ≠ nHe := by assumption
                                have hskEq : sk = bestKey := by assumption
                                rcases hEnt.1 with hEq | ⟨hb, hbL, hbs, hba, hbl, hbv, hbk⟩
                                · exact absurd hEq hbeNe
                                · refine ⟨rfl, Or.inr ⟨by omega, hbL, hbs, hba, hbl, hbv, hbk⟩,
                                    fun hc => absurd hc hbeNe, ?_, ?_⟩
                                  · intro _ j hj hjL hjs ha hb' hc
                                    by_cases hje : j = i.toNat
                                    · subst hje; dsimp only [sk] at hskEq
                                      exact ⟨by rw [hskEq]; exact BitVec.le_refl _,
                                        fun h0 => absurd h0 (by decide)⟩
                                    · exact ⟨(hEnt.2.2.1 hbeNe j (by omega) hjL hjs ha hb' hc).1,
                                        fun h0 => absurd h0 (by decide)⟩
                                  · intro _ _
                                    exact ⟨i.toNat, by omega, hiLt, hiS, by omega, hAct, hLpEq,
                                      hVtEq, hskEq⟩
                            · ftactic =>
                                have hVtEq : h.vTo = minVert.toNat :=
                                  (bv32_zext64_eq_iff2 hVt32 minVert).mp (by assumption)
                                have hbeNe : bestE ≠ nHe := by assumption
                                have hgt : bestKey < sk := by
                                  have hnl : ¬ sk.toNat < bestKey.toNat := by assumption
                                  have hne : sk ≠ bestKey := by assumption
                                  have hneN : sk.toNat ≠ bestKey.toNat :=
                                    fun h => hne (BitVec.eq_of_toNat_eq h)
                                  rw [BitVec.lt_def]; omega
                                rcases hEnt.1 with hEq | ⟨hb, hbL, hbs, hba, hbl, hbv, hbk⟩
                                · exact absurd hEq hbeNe
                                · refine ⟨rfl, Or.inr ⟨by omega, hbL, hbs, hba, hbl, hbv, hbk⟩,
                                    fun hc => absurd hc hbeNe, ?_, ?_⟩
                                  · intro _ j hj hjL hjs ha hb' hc
                                    by_cases hje : j = i.toNat
                                    · subst hje; exact ⟨BitVec.le_of_lt hgt, fun _ _ => hgt⟩
                                    · exact hEnt.2.2.1 hbeNe j (by omega) hjL hjs ha hb' hc
                                  · intro _ ht
                                    obtain ⟨j, hj, hjL, hjs, h1, h2, h3, h4, h5⟩ :=
                                      hEnt.2.2.2 hbeNe ht
                                    exact ⟨j, by omega, hjL, hjs, h1, h2, h3, h4, h5⟩
                            · ftactic =>
                                have hVtNe : h.vTo ≠ minVert.toNat := fun heq =>
                                  (by assumption :
                                    BitVec.zeroExtend 64 (BitVec.ofNat 32 h.vTo) ≠ minVert)
                                    ((bv32_zext64_eq_iff2 hVt32 minVert).mpr heq)
                                exact ⟨rfl, cwEnterInv_skip hEnt (fun ⟨_, _, ht⟩ => hVtNe ht)⟩
                    · ftactic =>
                        have hLpNe : h.loopId ≠ targetLoop.toNat := fun heq =>
                          (by assumption :
                            BitVec.zeroExtend 64 (BitVec.ofNat 32 h.loopId) ≠ targetLoop)
                            ((bv32_zext64_eq_iff2 hLp32 targetLoop).mpr heq)
                        exact ⟨rfl, cwEnterInv_skip hEnt (fun ⟨_, hl, _⟩ => hLpNe hl),
                          cwOutInv_skip hOut (fun ⟨_, hl, _⟩ => hLpNe hl)⟩
                  · ftactic =>
                      have hAct0 : h.flags &&& 8#32 = 0#32 := by assumption
                      exact ⟨rfl, cwEnterInv_skip hEnt (fun ⟨ha, _, _⟩ => ha hAct0),
                        cwOutInv_skip hOut (fun ⟨ha, _, _⟩ => ha hAct0)⟩
          · ftactic => omega
          · ftactic => intro hlt; omega
          · ftactic =>
              have hiEq : i.toNat = hes.length := by
                have hge : ¬ i.toNat < nHe.toNat := by assumption
                omega
              have hbeEq : bestE = nHe := by assumption
              rintro _ ⟨e, heL, _, hact, hlp, hvt, _⟩
              exact hEnt.2.1 hbeEq e (by omega) heL ⟨hact, hlp, hvt⟩
          · ftactic => omega
          · ftactic => intro hlt; omega
          · ftactic =>
              have hiEq : i.toNat = hes.length := by
                have hge : ¬ i.toNat < nHe.toNat := by assumption
                omega
              have hbeNe : bestE ≠ nHe := by assumption
              have htNe : tie ≠ 0#64 := by assumption
              rcases hEnt.1 with hEq | ⟨hb, hbL, hbs, hba, hbl, hbv, hbk⟩
              · exact absurd hEq hbeNe
              · obtain ⟨j, hj, hjL, hjs, hjNe, hja, hjl, hjv, hjk⟩ := hEnt.2.2.2 hbeNe htNe
                rintro _ ⟨e, heL, hesS, hact, hlp, hvt, _, hmin⟩
                have hle := (hEnt.2.2.1 hbeNe e (by omega) heL hesS hact hlp hvt).1
                by_cases heB : e = bestE.toNat
                · have hlt := hmin j hjL hjs (by omega) ⟨hja, hjl, Or.inl hjv⟩
                  rw [hjk] at hlt; rw [BitVec.lt_def] at hlt; rw [BitVec.le_def] at hle; omega
                · have hlt := hmin bestE.toNat hbL hbs (by omega) ⟨hba, hbl, Or.inl hbv⟩
                  rw [← hbk] at hlt; rw [BitVec.lt_def] at hlt; rw [BitVec.le_def] at hle; omega
          · ftactic => omega
          · ftactic => intro hlt; omega
          · ftactic =>
              have hiEq : i.toNat = hes.length := by
                have hge : ¬ i.toNat < nHe.toNat := by assumption
                omega
              have hbeNe : bestE ≠ nHe := by assumption
              have hho1 : hasOut = 1#64 := by
                have hne : hasOut ≠ 0#64 := by assumption
                rcases hOut.1 with h0 | h1
                · exact absurd h0 hne
                · exact h1
              have hge : minOutKey ≤ bestKey := BitVec.le_def.mpr (by assumption)
              obtain ⟨⟨jo, hjo, hjoL, hjos, ha, hl, hf, hkey⟩, _⟩ := hOut.2.2 hho1
              rintro _ ⟨e, heL, hesS, hact, hlp, hvt, hvfNe, hmin⟩
              have hle := (hEnt.2.2.1 hbeNe e (by omega) heL hesS hact hlp hvt).1
              have hne : jo ≠ e := fun heq => by subst heq; exact hvfNe hf
              have hlt := hmin jo hjoL hjos hne ⟨ha, hl, Or.inr hf⟩
              rw [← hkey] at hlt; rw [BitVec.lt_def] at hlt; rw [BitVec.le_def] at hle hge; omega
          · ftactic =>
              have hbeNe : bestE ≠ nHe := by assumption
              rcases hEnt.1 with hEq | ⟨hb, _, _⟩
              · exact absurd hEq hbeNe
              · omega
          · ftactic =>
              have hiEq : i.toNat = hes.length := by
                have hge : ¬ i.toNat < nHe.toNat := by assumption
                omega
              have hbeNe : bestE ≠ nHe := by assumption
              have ht0 : tie = 0#64 := by assumption
              rcases hEnt.1 with hEq | ⟨hb, hbL, hbs, hba, hbl, hbv, hbk⟩
              · exact absurd hEq hbeNe
              · intro _
                have hOutLt : ∀ (j : Nat) (hjL : j < hes.length) (hjs : j < slabKeys.length),
                    (hes[j]'hjL).isActive → (hes[j]'hjL).loopId = targetLoop.toNat →
                    (hes[j]'hjL).vFrom = minVert.toNat → bestKey < slabKeys[j]'hjs := by
                  intro j hjL hjs ha hl hf
                  rcases hOut.1 with h0 | h1
                  · exact absurd ⟨ha, hl, hf⟩ (hOut.2.1 h0 j (by omega) hjL)
                  · have hlt : bestKey < minOutKey := by
                      have hltN : ¬ minOutKey.toNat ≤ bestKey.toNat := by assumption
                      rw [BitVec.lt_def]; omega
                    have hle := (hOut.2.2 h1).2 j (by omega) hjL hjs ha hl hf
                    rw [BitVec.lt_def] at hlt ⊢; rw [BitVec.le_def] at hle; omega
                have hVfNe : (hes[bestE.toNat]'hbL).vFrom ≠ minVert.toNat := by
                  intro hf
                  have hlt := hOutLt bestE.toNat hbL hbs hba hbl hf
                  rw [hbk, BitVec.lt_def] at hlt; omega
                refine ⟨hbL, hbs, hba, hbl, hbv, hVfNe, fun j hjL hjs hjNe ⟨hja, hjl, hinc⟩ => ?_⟩
                rw [← hbk]
                rcases hinc with hvt | hvf
                · exact (hEnt.2.2.1 hbeNe j (by omega) hjL hjs hja hjl hvt).2 ht0 hjNe
                · exact hOutLt j hjL hjs hja hjl hvf
          · ftactic =>
              have hbeNe : bestE ≠ nHe := by assumption
              rcases hEnt.1 with hEq | ⟨hb, _, _⟩
              · exact absurd hEq hbeNe
              · intro heq; omega
          · ftactic =>
              have hbeNe : bestE ≠ nHe := by assumption
              rcases hEnt.1 with hEq | ⟨hb, _, _⟩
              · exact absurd hEq hbeNe
              · omega
          · ftactic =>
              have hiEq : i.toNat = hes.length := by
                have hge : ¬ i.toNat < nHe.toNat := by assumption
                omega
              have hbeNe : bestE ≠ nHe := by assumption
              have ht0 : tie = 0#64 := by assumption
              have hho0 : hasOut = 0#64 := by assumption
              rcases hEnt.1 with hEq | ⟨hb, hbL, hbs, hba, hbl, hbv, hbk⟩
              · exact absurd hEq hbeNe
              · intro _
                have hVfNe : (hes[bestE.toNat]'hbL).vFrom ≠ minVert.toNat := fun hf =>
                  hOut.2.1 hho0 bestE.toNat (by omega) hbL ⟨hba, hbl, hf⟩
                refine ⟨hbL, hbs, hba, hbl, hbv, hVfNe, fun j hjL hjs hjNe ⟨hja, hjl, hinc⟩ => ?_⟩
                rw [← hbk]
                rcases hinc with hvt | hvf
                · exact (hEnt.2.2.1 hbeNe j (by omega) hjL hjs hja hjl hvt).2 ht0 hjNe
                · exact absurd ⟨hja, hjl, hvf⟩ (hOut.2.1 hho0 j (by omega) hjL)
          · ftactic =>
              have hbeNe : bestE ≠ nHe := by assumption
              rcases hEnt.1 with hEq | ⟨hb, _, _⟩
              · exact absurd hEq hbeNe
              · intro heq; omega

#assert_std3 brep_uv_cw_hole_probe_edge_wp

/-! ## 7. `brep_uv_check_face_nesting_wp` (`7`) -/

private def NestInv (loops : List UvLoopDescModel) (faceId faceHeCnt : Nat) (upto : Nat)
    (outerCnt outerIdx holeCnt holeEnc sumHe : BitVec 64) : Prop :=
  upto ≤ loops.length ∧
  sumHe.toNat = uvLoopEdgeSum (loops.take upto) ∧
  sumHe.toNat ≤ faceHeCnt ∧
  (∀ (j : Nat) (_ : j < upto) (hjL : j < loops.length),
    let l := loops[j]'hjL
    l.faceId = faceId ∧ l.edgeCnt ≥ l.minEdges ∧ l.firstHe = uvLoopEdgeSum (loops.take j)) ∧
  (outerCnt = 0#64 ∨ outerCnt = 1#64) ∧
  (outerCnt = 0#64 → ∀ (j : Nat) (_ : j < upto) (hjL : j < loops.length),
    (loops[j]'hjL).orient = uvLoopCwOrient) ∧
  (outerCnt = 1#64 →
    ∃ (_ : outerIdx.toNat < upto) (hoL : outerIdx.toNat < loops.length),
      (loops[outerIdx.toNat]'hoL).orient = uvLoopCcwOrient ∧
      (loops[outerIdx.toNat]'hoL).enclosingLoop = outerIdx.toNat ∧
      ∀ (j : Nat) (_ : j < upto) (hjL : j < loops.length),
        j ≠ outerIdx.toNat → (loops[j]'hjL).orient = uvLoopCwOrient) ∧
  holeCnt.toNat ≤ upto ∧
  (holeCnt = 0#64 → ∀ (j : Nat) (_ : j < upto) (hjL : j < loops.length),
    (loops[j]'hjL).orient = uvLoopCcwOrient) ∧
  (holeCnt ≠ 0#64 →
    holeEnc.toNat < loops.length ∧
    (∃ (jh : Nat) (_ : jh < upto) (hjhL : jh < loops.length),
      (loops[jh]'hjhL).orient = uvLoopCwOrient) ∧
    ∀ (j : Nat) (_ : j < upto) (hjL : j < loops.length),
      (loops[j]'hjL).orient = uvLoopCwOrient →
      (loops[j]'hjL).enclosingLoop = holeEnc.toNat ∧ (loops[j]'hjL).enclosingLoop ≠ j)

private theorem nestInv_step_outer {loops : List UvLoopDescModel} {faceId faceHeCnt : Nat}
    {outerCnt outerIdx holeCnt holeEnc sumHe sumHe' i : BitVec 64} {hiLt : i.toNat < loops.length}
    (hNInv : NestInv loops faceId faceHeCnt i.toNat outerCnt outerIdx holeCnt holeEnc sumHe)
    (hSumNxt : sumHe'.toNat = uvLoopEdgeSum (loops.take (i.toNat + 1)))
    (hSumLe : sumHe'.toNat ≤ faceHeCnt)
    (hAllNew : ∀ (j : Nat) (_ : j < i.toNat + 1) (hjL : j < loops.length),
      let lj := loops[j]'hjL
      lj.faceId = faceId ∧ lj.edgeCnt ≥ lj.minEdges ∧ lj.firstHe = uvLoopEdgeSum (loops.take j))
    (hoc0 : outerCnt = 0#64)
    (hOr1 : (loops[i.toNat]'hiLt).orient = 1)
    (hEncEq : (loops[i.toNat]'hiLt).enclosingLoop = i.toNat) :
    NestInv loops faceId faceHeCnt (i.toNat + 1) 1#64 i holeCnt holeEnc sumHe' := by
  refine ⟨by omega, hSumNxt, hSumLe, hAllNew,
    Or.inr rfl, fun hc => absurd hc (by decide), ?_,
    by have := hNInv.2.2.2.2.2.2.2.1; omega, ?_, ?_⟩
  · intro _
    refine ⟨by omega, hiLt, hOr1, hEncEq, fun j hj hjL hne => ?_⟩
    exact hNInv.2.2.2.2.2.1 hoc0 j (by omega) hjL
  · intro hh0 j hj hjL
    by_cases hje : j = i.toNat
    · subst hje; exact hOr1
    · exact hNInv.2.2.2.2.2.2.2.2.1 hh0 j (by omega) hjL
  · intro hhne
    obtain ⟨hLt, ⟨jh, hjh, hjhL, hjhO⟩, hallH⟩ := hNInv.2.2.2.2.2.2.2.2.2 hhne
    refine ⟨hLt, ⟨jh, by omega, hjhL, hjhO⟩, fun j hj hjL hcw => ?_⟩
    by_cases hje : j = i.toNat
    · subst hje; rw [hOr1] at hcw; exact absurd hcw (by decide)
    · exact hallH j (by omega) hjL hcw

private theorem nestInv_step_first_hole {loops : List UvLoopDescModel} {faceId faceHeCnt : Nat}
    {outerCnt outerIdx holeCnt holeEnc sumHe sumHe' i : BitVec 64} {hiLt : i.toNat < loops.length}
    (hNInv : NestInv loops faceId faceHeCnt i.toNat outerCnt outerIdx holeCnt holeEnc sumHe)
    (hSumNxt : sumHe'.toNat = uvLoopEdgeSum (loops.take (i.toNat + 1)))
    (hSumLe : sumHe'.toNat ≤ faceHeCnt)
    (hAllNew : ∀ (j : Nat) (_ : j < i.toNat + 1) (hjL : j < loops.length),
      let lj := loops[j]'hjL
      lj.faceId = faceId ∧ lj.edgeCnt ≥ lj.minEdges ∧ lj.firstHe = uvLoopEdgeSum (loops.take j))
    (hhc0 : holeCnt = 0#64)
    (hOr0 : (loops[i.toNat]'hiLt).orient = 0)
    (hEnc32 : (loops[i.toNat]'hiLt).enclosingLoop < 2 ^ 32)
    (hEncLt : (loops[i.toNat]'hiLt).enclosingLoop < loops.length)
    (hEncNe : (loops[i.toNat]'hiLt).enclosingLoop ≠ i.toNat) :
    NestInv loops faceId faceHeCnt (i.toNat + 1) outerCnt outerIdx (holeCnt + 1#64)
      (BitVec.setWidth 64 (BitVec.ofNat 32 (loops[i.toNat]'hiLt).enclosingLoop)) sumHe' := by
  have hEncK : (BitVec.zeroExtend 64
      (BitVec.ofNat 32 (loops[i.toNat]'hiLt).enclosingLoop)).toNat =
      (loops[i.toNat]'hiLt).enclosingLoop := bv32_zext64_toNat_uv2 _ hEnc32
  have hhc1 : (holeCnt + 1#64).toNat = 1 := by rw [hhc0]; rfl
  refine ⟨by omega, hSumNxt, hSumLe, hAllNew,
    hNInv.2.2.2.2.1, ?_, ?_, by rw [hhc1]; omega,
    fun hc => by rw [hhc0] at hc; exact absurd hc (by decide), ?_⟩
  · intro hoc0 j hj hjL
    by_cases hje : j = i.toNat
    · subst hje; exact hOr0
    · exact hNInv.2.2.2.2.2.1 hoc0 j (by omega) hjL
  · intro hoc1
    obtain ⟨ho, hoL, hor, hoe, hall⟩ := hNInv.2.2.2.2.2.2.1 hoc1
    refine ⟨by omega, hoL, hor, hoe, fun j hj hjL hne => ?_⟩
    by_cases hje : j = i.toNat
    · subst hje; exact hOr0
    · exact hall j (by omega) hjL hne
  · intro _
    refine ⟨by change (BitVec.zeroExtend 64 _).toNat < loops.length; rw [hEncK]; exact hEncLt,
      ⟨i.toNat, by omega, hiLt, hOr0⟩, fun j hj hjL hcw => ?_⟩
    by_cases hje : j = i.toNat
    · subst hje
      exact ⟨by change (loops[i.toNat]'hiLt).enclosingLoop = (BitVec.zeroExtend 64 _).toNat
                exact hEncK.symm, hEncNe⟩
    · have hccw := hNInv.2.2.2.2.2.2.2.2.1 hhc0 j (by omega) hjL
      rw [hccw] at hcw; exact absurd hcw (by decide)

private theorem nestInv_step_next_hole {loops : List UvLoopDescModel} {faceId faceHeCnt : Nat}
    {outerCnt outerIdx holeCnt holeEnc sumHe sumHe' i : BitVec 64} {hiLt : i.toNat < loops.length}
    (hNInv : NestInv loops faceId faceHeCnt i.toNat outerCnt outerIdx holeCnt holeEnc sumHe)
    (hLenLe : loops.length ≤ 0x0FFFFFFF)
    (hSumNxt : sumHe'.toNat = uvLoopEdgeSum (loops.take (i.toNat + 1)))
    (hSumLe : sumHe'.toNat ≤ faceHeCnt)
    (hAllNew : ∀ (j : Nat) (_ : j < i.toNat + 1) (hjL : j < loops.length),
      let lj := loops[j]'hjL
      lj.faceId = faceId ∧ lj.edgeCnt ≥ lj.minEdges ∧ lj.firstHe = uvLoopEdgeSum (loops.take j))
    (hhcNe : holeCnt ≠ 0#64)
    (hOr0 : (loops[i.toNat]'hiLt).orient = 0)
    (hEncEq : (loops[i.toNat]'hiLt).enclosingLoop = holeEnc.toNat)
    (hEncNe : (loops[i.toNat]'hiLt).enclosingLoop ≠ i.toNat) :
    NestInv loops faceId faceHeCnt (i.toNat + 1) outerCnt outerIdx (holeCnt + 1#64)
      holeEnc sumHe' := by
  have hhcLe := hNInv.2.2.2.2.2.2.2.1
  have hhc1 : (holeCnt + 1#64).toNat = holeCnt.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hhc1Ne : holeCnt + 1#64 ≠ 0#64 := fun hc => by
    have := congrArg BitVec.toNat hc
    have h0n : (0#64 : BitVec 64).toNat = 0 := rfl
    rw [hhc1, h0n] at this; omega
  obtain ⟨hLt, ⟨jh, hjh, hjhL, hjhO⟩, hallH⟩ := hNInv.2.2.2.2.2.2.2.2.2 hhcNe
  refine ⟨by omega, hSumNxt, hSumLe, hAllNew,
    hNInv.2.2.2.2.1, ?_, ?_, by omega, fun hc => absurd hc hhc1Ne, ?_⟩
  · intro hoc0 j hj hjL
    by_cases hje : j = i.toNat
    · subst hje; exact hOr0
    · exact hNInv.2.2.2.2.2.1 hoc0 j (by omega) hjL
  · intro hoc1
    obtain ⟨ho, hoL, hor, hoe, hall⟩ := hNInv.2.2.2.2.2.2.1 hoc1
    refine ⟨by omega, hoL, hor, hoe, fun j hj hjL hne => ?_⟩
    by_cases hje : j = i.toNat
    · subst hje; exact hOr0
    · exact hall j (by omega) hjL hne
  · intro _
    refine ⟨hLt, ⟨jh, by omega, hjhL, hjhO⟩, fun j hj hjL hcw => ?_⟩
    by_cases hje : j = i.toNat
    · subst hje; exact ⟨hEncEq, hEncNe⟩
    · exact hallH j (by omega) hjL hcw

private theorem nestInv_finish_ok {loops : List UvLoopDescModel} {faceId : Nat}
    {faceHeCnt outerCnt outerIdx holeCnt holeEnc sumHe : BitVec 64}
    (hNInv : NestInv loops faceId faceHeCnt.toNat loops.length
      outerCnt outerIdx holeCnt holeEnc sumHe)
    (hNeNil : loops ≠ []) (hLenLe : loops.length ≤ 0x0FFFFFFF)
    (hHeLe : faceHeCnt.toNat ≤ 0x0FFFFFFF)
    (hoc1 : outerCnt = 1#64) (hsum : sumHe = faceHeCnt)
    (hHoles : holeCnt = 0#64 ∨ (holeCnt ≠ 0#64 ∧ holeEnc = outerIdx)) :
    FaceNestingValid loops faceId faceHeCnt.toNat := by
  have hsumEq : uvLoopEdgeSum loops = faceHeCnt.toNat := by
    rw [← hsum, hNInv.2.1, List.take_length]
  obtain ⟨ho, hoL, hor, hoe, hallO⟩ := hNInv.2.2.2.2.2.2.1 hoc1
  refine ⟨hNeNil, hLenLe, hHeLe, hsumEq,
    fun j hj => hNInv.2.2.2.1 j hj hj, outerIdx.toNat, hoL, hor, hoe, fun j hj hne => ?_⟩
  have hcw := hallO j hj hj hne
  rcases hHoles with hhc0 | ⟨hhcNe, hEncEq⟩
  · have hccw := hNInv.2.2.2.2.2.2.2.2.1 hhc0 j hj hj
    rw [hccw] at hcw; exact absurd hcw (by decide)
  · obtain ⟨_, _, hallH⟩ := hNInv.2.2.2.2.2.2.2.2.2 hhcNe
    have henc := (hallH j hj hj hcw).1
    rw [hEncEq] at henc; exact ⟨hcw, henc⟩

set_option maxHeartbeats 800000 in
public theorem brep_uv_check_face_nesting_wp (Γ : Env) :
    ∀ xs m Q X, brepUvCheckFaceNestingSpec xs m Q X →
      Func.wp Γ brep_uv_check_face_nesting.body xs m Q X := by
  dsimp [brep_uv_check_face_nesting]
  rintro ⟨loopsPtr, nLoops, faceId, faceHeCnt, ⟨⟩⟩ m Q X ⟨loops, R, hLen, hLen56, hm, hQ⟩
  unfold Func.wp brep_uv_check_face_nesting_body
  sym =>
    fsteps_nogrp
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have h0 : nLoops = 0#64 := by assumption
        exact ⟨fun hc => absurd hc (by decide), fun hV => by
          exfalso; apply hV.1
          have : loops.length = 0 := by rw [hLen, h0]; rfl
          exact List.eq_nil_of_length_eq_zero this⟩
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have hgt : (0x0FFFFFFF#64 : BitVec 64).toNat < nLoops.toNat := by assumption
        have hc : (0x0FFFFFFF#64 : BitVec 64).toNat = 0x0FFFFFFF := rfl
        exact ⟨fun hc => absurd hc (by decide), fun hV => by have := hV.2.1; omega⟩
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have hgt : (0x0FFFFFFF#64 : BitVec 64).toNat < faceHeCnt.toNat := by assumption
        have hc : (0x0FFFFFFF#64 : BitVec 64).toNat = 0x0FFFFFFF := rfl
        exact ⟨fun hc => absurd hc (by decide), fun hV => by have := hV.2.2.1; omega⟩
    · ftactic =>
        have hNeNil : loops ≠ [] := fun hnil => by
          have hne : nLoops ≠ 0#64 := by assumption
          apply hne; apply BitVec.eq_of_toNat_eq; rw [← hLen, hnil]; rfl
        have hLenLe : loops.length ≤ 0x0FFFFFFF := by
          have : ¬ (0x0FFFFFFF#64 : BitVec 64).toNat < nLoops.toNat := by assumption
          have hc : (0x0FFFFFFF#64 : BitVec 64).toNat = 0x0FFFFFFF := rfl; omega
        have hHeLe : faceHeCnt.toNat ≤ 0x0FFFFFFF := by
          have : ¬ (0x0FFFFFFF#64 : BitVec 64).toNat < faceHeCnt.toNat := by assumption
          have hc : (0x0FFFFFFF#64 : BitVec 64).toNat = 0x0FFFFFFF := rfl; omega
        floop_inv
          (inv := fun (outerCnt, outerIdx, holeCnt, holeEnc, sumHe, i, ()) ml =>
            ml = m ∧ NestInv loops faceId.toNat faceHeCnt.toNat i.toNat
              outerCnt outerIdx holeCnt holeEnc sumHe)
          (μ := fun (_, _, _, _, _, i, ()) => loops.length - i.toNat)
        · fjump
          refine ⟨rfl, Nat.zero_le _, by simp [uvLoopEdgeSum], Nat.zero_le _,
            fun j hj _ => by change j < 0 at hj; omega,
            Or.inl rfl, fun _ j hj _ => by change j < 0 at hj; omega,
            fun h1 => absurd h1 (by decide), Nat.zero_le _,
            fun _ j hj _ => by change j < 0 at hj; omega,
            fun hne => absurd rfl hne⟩
        · rename_i ih hNInv
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hiLt : i.toNat < loops.length := by
                  have : i.toNat < nLoops.toNat := by assumption
                  omega
                have hi1 : (i + 1).toNat = i.toNat + 1 := by
                  change (i + 1#64).toNat = i.toNat + 1
                  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
                rcases uvLoopDescArrayAt_loads hm i hiLt with
                  ⟨hFid32, hOr32, hEnc32, hFhe32, hEcnt32, _, _,
                   hLdFid, hLdOr, hLdEnc, hLdFhe, hLdEcnt, hLdFl⟩
                let l := loops[i.toNat]'hiLt
                apply wp_load32_uv2 hLdFid
              fsteps_nogrp
              · ftactic => exact Or.inr rfl
              · ftactic =>
                  have hne : BitVec.zeroExtend 64 (BitVec.ofNat 32 l.faceId) ≠ faceId :=
                    by assumption
                  exact ⟨fun hc => absurd hc (by decide), fun hV => by
                    exfalso; apply hne
                    exact (bv32_zext64_eq_iff2 hFid32 faceId).mpr (hV.2.2.2.2.1 i.toNat hiLt).1⟩
              ftactic =>
                have hFidEq : l.faceId = faceId.toNat :=
                  (bv32_zext64_eq_iff2 hFid32 faceId).mp (by assumption)
                apply wp_load32_uv2 hLdOr
              fsteps_nogrp
              ftactic => apply wp_load32_uv2 hLdEnc
              fsteps_nogrp
              ftactic => apply wp_load32_uv2 hLdFhe
              fsteps_nogrp
              ftactic => apply wp_load32_uv2 hLdEcnt
              fsteps_nogrp
              ftactic => apply wp_load32_uv2 hLdFl
              fsteps_nogrp
              · ftactic => exact Or.inr rfl
              · ftactic =>
                  have hlt : l.edgeCnt % 2 ^ 32 % 2 ^ 64 < (2 : BitVec 64).toNat := by assumption
                  have h2 : (2 : BitVec 64).toNat = 2 := rfl
                  rw [Nat.mod_eq_of_lt hEcnt32, Nat.mod_eq_of_lt (by omega)] at hlt
                  exact ⟨fun hc => absurd hc (by decide), fun hV => by
                    have hge := (hV.2.2.2.2.1 i.toNat hiLt).2.1
                    unfold UvLoopDescModel.minEdges at hge; split at hge <;> omega⟩
              ftactic =>
                have hEcntGe2 : 2 ≤ l.edgeCnt := by
                  have hnl : ¬ l.edgeCnt % 2 ^ 32 % 2 ^ 64 < (2 : BitVec 64).toNat := by assumption
                  have h2 : (2 : BitVec 64).toNat = 2 := rfl
                  rw [Nat.mod_eq_of_lt hEcnt32, Nat.mod_eq_of_lt (by omega)] at hnl
                  dsimp only [l]; omega
                refine FC.Ext.wp_join0_same (l.edgeCnt ≥ l.minEdges) ?_ ?_; rotate_left
              · ftactic => intro Jmin hJmin
                fsteps
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    have hFl0 : l.flags &&& 1#32 = 0#32 := by assumption
                    have hlt3 : l.edgeCnt % 2 ^ 32 % 2 ^ 64 < (3 : BitVec 64).toNat := by assumption
                    have h3 : (3 : BitVec 64).toNat = 3 := rfl
                    rw [Nat.mod_eq_of_lt hEcnt32, Nat.mod_eq_of_lt (by omega)] at hlt3
                    exact ⟨fun hc => absurd hc (by decide), fun hV => by
                      have hge := (hV.2.2.2.2.1 i.toNat hiLt).2.1
                      dsimp only [l] at hFl0 hlt3
                      unfold UvLoopDescModel.minEdges at hge
                      simp only [uvLoopCurvedFlag, hFl0, ne_eq, not_true_eq_false, ↓reduceIte]
                        at hge
                      omega⟩
                · ftactic =>
                    have hFl0 : l.flags &&& 1#32 = 0#32 := by assumption
                    have hge3 : 3 ≤ l.edgeCnt := by
                      have hnl : ¬ l.edgeCnt % 2 ^ 32 % 2 ^ 64 < (3 : BitVec 64).toNat :=
                        by assumption
                      have h3 : (3 : BitVec 64).toNat = 3 := rfl
                      rw [Nat.mod_eq_of_lt hEcnt32, Nat.mod_eq_of_lt (by omega)] at hnl
                      dsimp only [l]; omega
                    unfold UvLoopDescModel.minEdges
                    simp only [uvLoopCurvedFlag, hFl0, ne_eq, not_true_eq_false, ↓reduceIte]
                    exact hge3
                · ftactic =>
                    have hFlNe : l.flags &&& 1#32 ≠ 0#32 := by assumption
                    unfold UvLoopDescModel.minEdges
                    simp only [uvLoopCurvedFlag, hFlNe, ne_eq, not_false_eq_true, ↓reduceIte]
                    exact hEcntGe2
              ftactic => intro _ hMinOk
              fsteps_nogrp
              · ftactic => exact Or.inr rfl
              · ftactic =>
                  have hne : BitVec.zeroExtend 64 (BitVec.ofNat 32 l.firstHe) ≠ sumHe :=
                    by assumption
                  exact ⟨fun hc => absurd hc (by decide), fun hV => by
                    exfalso; apply hne
                    have hfhe := (hV.2.2.2.2.1 i.toNat hiLt).2.2
                    exact (bv32_zext64_eq_iff2 hFhe32 sumHe).mpr (by rw [hfhe, ← hNInv.2.1])⟩
              · ftactic => exact Or.inr rfl
              · ftactic =>
                  have hgt : (faceHeCnt - sumHe).toNat < l.edgeCnt % 2 ^ 32 % 2 ^ 64 :=
                    by assumption
                  rw [Nat.mod_eq_of_lt hEcnt32, Nat.mod_eq_of_lt (by omega)] at hgt
                  have hsub : (faceHeCnt - sumHe).toNat = faceHeCnt.toNat - sumHe.toNat :=
                    BitVec.toNat_sub_of_le (BitVec.le_def.mpr hNInv.2.2.1)
                  rw [hsub] at hgt
                  exact ⟨fun hc => absurd hc (by decide), fun hV => by
                    have hle := uvLoopEdgeSum_take_le loops (i.toNat + 1)
                    rw [uvLoopEdgeSum_take_succ loops i.toNat hiLt, hV.2.2.2.1, ← hNInv.2.1] at hle
                    omega⟩
              ftactic =>
                have hFheEq : l.firstHe = uvLoopEdgeSum (loops.take i.toNat) := by
                  have h1 := (bv32_zext64_eq_iff2 hFhe32 sumHe).mp (by assumption)
                  rw [h1, hNInv.2.1]
                have hEcntLeRem : l.edgeCnt ≤ faceHeCnt.toNat - sumHe.toNat := by
                  have hng : ¬ (faceHeCnt - sumHe).toNat < l.edgeCnt % 2 ^ 32 % 2 ^ 64 :=
                    by assumption
                  rw [Nat.mod_eq_of_lt hEcnt32, Nat.mod_eq_of_lt (by omega),
                      BitVec.toNat_sub_of_le (BitVec.le_def.mpr hNInv.2.2.1)] at hng
                  dsimp only [l]; omega
                have hSumNxt :
                    (sumHe + BitVec.zeroExtend 64 (BitVec.ofNat 32 l.edgeCnt)).toNat =
                      uvLoopEdgeSum (loops.take (i.toNat + 1)) := by
                  rw [BitVec.toNat_add, bv32_zext64_toNat_uv2 _ hEcnt32,
                      Nat.mod_eq_of_lt (by omega), hNInv.2.1,
                      uvLoopEdgeSum_take_succ loops i.toNat hiLt]
                have hSumLe :
                    (sumHe + BitVec.zeroExtend 64 (BitVec.ofNat 32 l.edgeCnt)).toNat ≤
                      faceHeCnt.toNat := by
                  rw [BitVec.toNat_add, bv32_zext64_toNat_uv2 _ hEcnt32,
                      Nat.mod_eq_of_lt (by omega)]; omega
                have hAllNew : ∀ (j : Nat) (_ : j < i.toNat + 1) (hjL : j < loops.length),
                    let lj := loops[j]'hjL
                    lj.faceId = faceId.toNat ∧ lj.edgeCnt ≥ lj.minEdges ∧
                    lj.firstHe = uvLoopEdgeSum (loops.take j) := by
                  intro j hj hjL
                  by_cases hje : j = i.toNat
                  · subst hje; exact ⟨hFidEq, hMinOk, hFheEq⟩
                  · exact hNInv.2.2.2.1 j (by omega) hjL
                apply wp_join_group (ts := [i64, i64, i64, i64])
                  (P := fun (oc, oi, hc, he, ()) ml =>
                    ml = m ∧
                    NestInv loops faceId.toNat faceHeCnt.toNat (i.toNat + 1)
                      oc oi hc he (sumHe + BitVec.zeroExtend 64 (BitVec.ofNat 32 l.edgeCnt)))
                · rintro _J ⟨oc, oi, hc, he, ⟨⟩⟩ ml ⟨rfl, hN1⟩
                  dsimp only [Blocks.get]
                  sym =>
                    fsteps
                    · ftactic => omega
                    · ftactic => exact ⟨rfl, by rw [hi1]; exact hN1⟩
                · intro Jst hJst
                  sym =>
                    fsteps
                    · ftactic => exact Or.inr rfl
                    · ftactic =>
                        have hOr1 : l.orient = 1 :=
                          (bv32_zext64_eq_iff2 hOr32 1#64).mp (by assumption)
                        have hoc1 : outerCnt = 1#64 := by
                          have hne : outerCnt ≠ 0#64 := by assumption
                          rcases hNInv.2.2.2.2.1 with h0 | h1
                          · exact absurd h0 hne
                          · exact h1
                        obtain ⟨ho, hoL, hor, _⟩ := hNInv.2.2.2.2.2.2.1 hoc1
                        exact ⟨fun hc => absurd hc (by decide), fun hV => by
                          have heq := faceNestingValid_unique_outer hV hoL hiLt hor hOr1; omega⟩
                    · ftactic => exact Or.inr rfl
                    · ftactic =>
                        have hOr1 : l.orient = 1 :=
                          (bv32_zext64_eq_iff2 hOr32 1#64).mp (by assumption)
                        have hne : BitVec.zeroExtend 64 (BitVec.ofNat 32 l.enclosingLoop) ≠ i :=
                          by assumption
                        exact ⟨fun hc => absurd hc (by decide), fun hV => by
                          exfalso; have hV0 := hV
                          obtain ⟨_, _, _, _, _, oi, hoi, hoiO, hoiE, _⟩ := hV
                          have heq := faceNestingValid_unique_outer hV0 hiLt hoi hOr1 hoiO
                          have hli : l.enclosingLoop = i.toNat := by
                            dsimp only [l]
                            have h1 : loops[i.toNat]'hiLt = loops[oi]'hoi := by congr 1
                            rw [h1, hoiE, ← heq]
                          exact hne ((bv32_zext64_eq_iff2 hEnc32 i).mpr hli)⟩
                    · ftactic =>
                        have hOr1 : l.orient = 1 :=
                          (bv32_zext64_eq_iff2 hOr32 1#64).mp (by assumption)
                        have hoc0 : outerCnt = 0#64 := by assumption
                        have hEncEq : l.enclosingLoop = i.toNat :=
                          (bv32_zext64_eq_iff2 hEnc32 i).mp (by assumption)
                        exact ⟨rfl, nestInv_step_outer hNInv hSumNxt hSumLe hAllNew
                          hoc0 hOr1 hEncEq⟩
                    · ftactic => exact Or.inr rfl
                    · ftactic =>
                        have hne1 : l.orient ≠ 1 := fun h =>
                          (by assumption : BitVec.zeroExtend 64 (BitVec.ofNat 32 l.orient) ≠ 1#64)
                            ((bv32_zext64_eq_iff2 hOr32 1#64).mpr h)
                        have hne0 : l.orient ≠ 0 := fun h =>
                          (by assumption : BitVec.zeroExtend 64 (BitVec.ofNat 32 l.orient) ≠ 0#64)
                            ((bv32_zext64_eq_iff2 hOr32 0#64).mpr h)
                        exact ⟨fun hc => absurd hc (by decide), fun hV => by
                          exfalso; obtain ⟨_, _, _, _, _, oi, hoi, hoiO, _, hallH⟩ := hV
                          by_cases hio : i.toNat = oi
                          · subst hio; exact hne1 hoiO
                          · exact hne0 (hallH i.toNat hiLt hio).1⟩
                    · ftactic => exact Or.inr rfl
                    · ftactic =>
                        have hOr0 : l.orient = 0 :=
                          (bv32_zext64_eq_iff2 hOr32 0#64).mp (by assumption)
                        have hge : nLoops.toNat ≤ l.enclosingLoop % 2 ^ 32 % 2 ^ 64 := by assumption
                        rw [Nat.mod_eq_of_lt hEnc32, Nat.mod_eq_of_lt (by omega)] at hge
                        exact ⟨fun hc => absurd hc (by decide), fun hV => by
                          exfalso; obtain ⟨_, _, _, _, _, oi, hoi, hoiO, _, hallH⟩ := hV
                          have hne : i.toNat ≠ oi := fun h => by
                            subst h; rw [hOr0] at hoiO; exact absurd hoiO (by decide)
                          have := (hallH i.toNat hiLt hne).2; omega⟩
                    · ftactic => exact Or.inr rfl
                    · ftactic =>
                        have hOr0 : l.orient = 0 :=
                          (bv32_zext64_eq_iff2 hOr32 0#64).mp (by assumption)
                        have heq : l.enclosingLoop = i.toNat :=
                          (bv32_zext64_eq_iff2 hEnc32 i).mp (by assumption)
                        exact ⟨fun hc => absurd hc (by decide), fun hV => by
                          exfalso; obtain ⟨_, _, _, _, _, oi, hoi, hoiO, _, hallH⟩ := hV
                          have hne : i.toNat ≠ oi := fun h => by
                            subst h; rw [hOr0] at hoiO; exact absurd hoiO (by decide)
                          have := (hallH i.toNat hiLt hne).2; dsimp only [l] at heq; omega⟩
                    · ftactic =>
                        have hOr0 : l.orient = 0 :=
                          (bv32_zext64_eq_iff2 hOr32 0#64).mp (by assumption)
                        have hEncLt : l.enclosingLoop < loops.length := by
                          have hlt : ¬ nLoops.toNat ≤ l.enclosingLoop % 2 ^ 32 % 2 ^ 64 :=
                            by assumption
                          rw [Nat.mod_eq_of_lt hEnc32, Nat.mod_eq_of_lt (by omega)] at hlt
                          dsimp only [l]; omega
                        have hEncNe : l.enclosingLoop ≠ i.toNat := fun h => by
                          have hne : BitVec.zeroExtend 64 (BitVec.ofNat 32 l.enclosingLoop) ≠ i :=
                            by assumption
                          exact hne ((bv32_zext64_eq_iff2 hEnc32 i).mpr h)
                        exact ⟨rfl, nestInv_step_first_hole hNInv hSumNxt hSumLe hAllNew
                          (by assumption) hOr0 hEnc32 hEncLt hEncNe⟩
                    · ftactic => exact Or.inr rfl
                    · ftactic =>
                        have hOr0 : l.orient = 0 :=
                          (bv32_zext64_eq_iff2 hOr32 0#64).mp (by assumption)
                        have hhcNe : holeCnt ≠ 0#64 := by assumption
                        have hne :
                            BitVec.zeroExtend 64 (BitVec.ofNat 32 l.enclosingLoop) ≠ holeEnc :=
                          by assumption
                        obtain ⟨_, ⟨jh, hjh, hjhL, hjhO⟩, hallH⟩ := hNInv.2.2.2.2.2.2.2.2.2 hhcNe
                        exact ⟨fun hc => absurd hc (by decide), fun hV => by
                          exfalso; obtain ⟨_, _, _, _, _, oi, hoi, hoiO, _, hallV⟩ := hV
                          have hneI : i.toNat ≠ oi := fun h => by
                            subst h; rw [hOr0] at hoiO; exact absurd hoiO (by decide)
                          have hneJ : jh ≠ oi := fun h => by
                            subst h; rw [hjhO] at hoiO; exact absurd hoiO (by decide)
                          have h1 := (hallV i.toNat hiLt hneI).2
                          have h2 := (hallV jh hjhL hneJ).2
                          have h3 := (hallH jh hjh hjhL hjhO).1
                          exact hne ((bv32_zext64_eq_iff2 hEnc32 holeEnc).mpr (by omega))⟩
                    · ftactic =>
                        have hOr0 : l.orient = 0 :=
                          (bv32_zext64_eq_iff2 hOr32 0#64).mp (by assumption)
                        have hEncNe : l.enclosingLoop ≠ i.toNat := fun h => by
                          have hne : BitVec.zeroExtend 64 (BitVec.ofNat 32 l.enclosingLoop) ≠ i :=
                            by assumption
                          exact hne ((bv32_zext64_eq_iff2 hEnc32 i).mpr h)
                        have hEncEq : l.enclosingLoop = holeEnc.toNat :=
                          (bv32_zext64_eq_iff2 hEnc32 holeEnc).mp (by assumption)
                        exact ⟨rfl, nestInv_step_next_hole hNInv hLenLe hSumNxt hSumLe hAllNew
                          (by assumption) hOr0 hEncEq hEncNe⟩
            · ftactic => exact Or.inr rfl
            · ftactic =>
                have hiEq : i.toNat = loops.length := by
                  have hge : ¬ i.toNat < nLoops.toNat := by assumption
                  have hle := hNInv.1; omega
                have hoc0 : outerCnt = 0#64 := by
                  have hne : outerCnt ≠ 1#64 := by assumption
                  rcases hNInv.2.2.2.2.1 with h0 | h1
                  · exact h0
                  · exact absurd h1 hne
                exact ⟨fun hc => absurd hc (by decide), fun hV => by
                  exfalso; obtain ⟨_, _, _, _, _, oi, hoi, hoiO, _⟩ := hV
                  have hcw := hNInv.2.2.2.2.2.1 hoc0 oi (by omega) hoi
                  rw [hoiO] at hcw; exact absurd hcw (by decide)⟩
            · ftactic => exact Or.inr rfl
            · ftactic =>
                have hiEq : i.toNat = loops.length := by
                  have hge : ¬ i.toNat < nLoops.toNat := by assumption
                  have hle := hNInv.1; omega
                have hne : sumHe ≠ faceHeCnt := by assumption
                have hsumEq : sumHe.toNat = uvLoopEdgeSum loops := by
                  rw [hNInv.2.1, hiEq, List.take_length]
                exact ⟨fun hc => absurd hc (by decide), fun hV => by
                  exfalso; apply hne; apply BitVec.eq_of_toNat_eq
                  rw [hsumEq, hV.2.2.2.1]⟩
            · ftactic => exact Or.inr rfl
            · ftactic =>
                have hiEq : i.toNat = loops.length := by
                  have hge : ¬ i.toNat < nLoops.toNat := by assumption
                  have hle := hNInv.1; omega
                have hoc1 : outerCnt = 1#64 := by assumption
                have hhcNe : holeCnt ≠ 0#64 := by assumption
                have hEncNe : holeEnc ≠ outerIdx := by assumption
                obtain ⟨ho, hoL, hor, _⟩ := hNInv.2.2.2.2.2.2.1 hoc1
                obtain ⟨_, ⟨jh, hjh, hjhL, hjhO⟩, hallH⟩ := hNInv.2.2.2.2.2.2.2.2.2 hhcNe
                exact ⟨fun hc => absurd hc (by decide), fun hV => by
                  exfalso; have hV0 := hV
                  obtain ⟨_, _, _, _, _, oi, hoi, hoiO, _, hallV⟩ := hV
                  have heqOi := faceNestingValid_unique_outer hV0 hoL hoi hor hoiO
                  have hneJ : jh ≠ oi := fun h => by
                    subst h; rw [hjhO] at hoiO; exact absurd hoiO (by decide)
                  have h1 := (hallV jh hjhL hneJ).2
                  have h2 := (hallH jh hjh hjhL hjhO).1
                  apply hEncNe; apply BitVec.eq_of_toNat_eq; omega⟩
            · ftactic => exact Or.inl rfl
            · ftactic =>
                have hiEq : i.toNat = loops.length := by
                  have hge : ¬ i.toNat < nLoops.toNat := by assumption
                  have hle := hNInv.1; omega
                rw [hiEq] at hNInv
                exact ⟨fun _ => nestInv_finish_ok hNInv hNeNil hLenLe hHeLe (by assumption)
                  (by assumption) (Or.inr ⟨by assumption, by assumption⟩), fun _ => rfl⟩
            · ftactic => exact Or.inl rfl
            · ftactic =>
                have hiEq : i.toNat = loops.length := by
                  have hge : ¬ i.toNat < nLoops.toNat := by assumption
                  have hle := hNInv.1; omega
                rw [hiEq] at hNInv
                exact ⟨fun _ => nestInv_finish_ok hNInv hNeNil hLenLe hHeLe (by assumption)
                  (by assumption) (Or.inl (by assumption)), fun _ => rfl⟩

#assert_std3 brep_uv_check_face_nesting_wp

/-! ## 8. `brep_coplanar_faces_mergeable_wp` (`8`) -/

set_option maxHeartbeats 600000 in
public theorem brep_coplanar_faces_mergeable_wp (Γ : Env) :
    ∀ xs m Q X, brepCoplanarFacesMergeableSpec xs m Q X →
      Func.wp Γ brep_coplanar_faces_mergeable.body xs m Q X := by
  dsimp [brep_coplanar_faces_mergeable]
  rintro ⟨f1Ptr, f2Ptr, hesPtr, nHe, e1, ⟨⟩⟩ m Q X ⟨f1, f2, hes, R, hLen, hLen56, hm, hQ⟩
  have hmF1 : (CoplanarFaceDescAt f1Ptr f1 ⋆
      (CoplanarFaceDescAt f2Ptr f2 ⋆ UvHalfEdgeArrayAt hesPtr hes ⋆ R)) m := by fperm hm
  have hmF2 : (CoplanarFaceDescAt f2Ptr f2 ⋆
      (CoplanarFaceDescAt f1Ptr f1 ⋆ UvHalfEdgeArrayAt hesPtr hes ⋆ R)) m := by fperm hm
  have hmH : (UvHalfEdgeArrayAt hesPtr hes ⋆
      (CoplanarFaceDescAt f1Ptr f1 ⋆ CoplanarFaceDescAt f2Ptr f2 ⋆ R)) m := by fperm hm
  rcases coplanarFaceDescAt_loads hmF1 with
    ⟨hS1_32, hK1_32, hO1_32, hSh1_32, hCl1_32, hKp1_32, hHf1_32, hHc1_32,
     hLdS1, hLdK1, hLdO1, hLdSh1, hLdCl1, hLdKp1, hLdHf1, hLdHc1⟩
  rcases coplanarFaceDescAt_loads hmF2 with
    ⟨hS2_32, hK2_32, hO2_32, hSh2_32, hCl2_32, hKp2_32, hHf2_32, hHc2_32,
     hLdS2, hLdK2, hLdO2, hLdSh2, hLdCl2, hLdKp2, hLdHf2, hLdHc2⟩
  unfold Func.wp brep_coplanar_faces_mergeable_body
  apply wp_load32_uv2 hLdKp1
  sym =>
    fsteps_nogrp
    · ftactic => exact Or.inl rfl
    · ftactic =>
        have hne : BitVec.ofNat 32 f1.kept ≠ 1#32 := by assumption
        exact canMerge_reject_iff fun hM =>
          hne ((bv32_ofNat_eq_iff2 hKp1_32 (by decide)).mpr hM.1)
    ftactic =>
      have hKp1 : f1.kept = 1 := (bv32_ofNat_eq_iff2 hKp1_32 (by decide)).mp (by assumption)
      apply wp_load32_uv2 hLdKp2
    fsteps_nogrp
    · ftactic => exact Or.inl rfl
    · ftactic =>
        have hne : BitVec.ofNat 32 f2.kept ≠ 1#32 := by assumption
        exact canMerge_reject_iff fun hM =>
          hne ((bv32_ofNat_eq_iff2 hKp2_32 (by decide)).mpr hM.2.1)
    ftactic =>
      have hKp2 : f2.kept = 1 := (bv32_ofNat_eq_iff2 hKp2_32 (by decide)).mp (by assumption)
      apply wp_load32_uv2 hLdK1
    fsteps_nogrp
    · ftactic => exact Or.inl rfl
    · ftactic =>
        have hne : BitVec.ofNat 32 f1.surfKind ≠ 1#32 := by assumption
        exact canMerge_reject_iff fun hM =>
          hne ((bv32_ofNat_eq_iff2 hK1_32 (by decide)).mpr hM.2.2.1)
    ftactic =>
      have hK1 : f1.surfKind = surfKindPlane :=
        (bv32_ofNat_eq_iff2 hK1_32 (by decide)).mp (by assumption)
      apply wp_load32_uv2 hLdK2
    fsteps_nogrp
    · ftactic => exact Or.inl rfl
    · ftactic =>
        have hne : BitVec.ofNat 32 f2.surfKind ≠ 1#32 := by assumption
        exact canMerge_reject_iff fun hM =>
          hne ((bv32_ofNat_eq_iff2 hK2_32 (by decide)).mpr hM.2.2.2.1)
    ftactic =>
      have hK2 : f2.surfKind = surfKindPlane :=
        (bv32_ofNat_eq_iff2 hK2_32 (by decide)).mp (by assumption)
      apply wp_load32_uv2 hLdS1
    fsteps_nogrp
    ftactic => apply wp_load32_uv2 hLdS2
    fsteps_nogrp
    · ftactic => exact Or.inl rfl
    · ftactic =>
        have hne : BitVec.ofNat 32 f1.surfId ≠ BitVec.ofNat 32 f2.surfId := by assumption
        exact canMerge_reject_iff fun hM =>
          hne ((bv32_ofNat_eq_iff2 hS1_32 hS2_32).mpr hM.2.2.2.2.1)
    ftactic =>
      have hSidEq : f1.surfId = f2.surfId := (bv32_ofNat_eq_iff2 hS1_32 hS2_32).mp (by assumption)
      apply wp_load32_uv2 hLdO1
    fsteps_nogrp
    · ftactic => exact Or.inl rfl
    · ftactic =>
        have hgt : (1#32 : BitVec 32).toNat < f1.orientBit % 2 ^ 32 := by assumption
        have h1n : (1#32 : BitVec 32).toNat = 1 := rfl
        rw [Nat.mod_eq_of_lt hO1_32, h1n] at hgt
        exact canMerge_reject_iff fun hM => by have := hM.2.2.2.2.2.1; omega
    ftactic =>
      have hO1Le : f1.orientBit ≤ 1 := by
        have hng : ¬ (1#32 : BitVec 32).toNat < f1.orientBit % 2 ^ 32 := by assumption
        have h1n : (1#32 : BitVec 32).toNat = 1 := rfl
        rw [Nat.mod_eq_of_lt hO1_32, h1n] at hng; omega
      apply wp_load32_uv2 hLdO2
    fsteps_nogrp
    · ftactic => exact Or.inl rfl
    · ftactic =>
        have hne : BitVec.ofNat 32 f1.orientBit ≠ BitVec.ofNat 32 f2.orientBit := by assumption
        exact canMerge_reject_iff fun hM =>
          hne ((bv32_ofNat_eq_iff2 hO1_32 hO2_32).mpr hM.2.2.2.2.2.2.1)
    ftactic =>
      have hOEq : f1.orientBit = f2.orientBit :=
        (bv32_ofNat_eq_iff2 hO1_32 hO2_32).mp (by assumption)
      apply wp_load32_uv2 hLdSh1
    fsteps_nogrp
    · ftactic => exact Or.inl rfl
    · ftactic =>
        have hgt : (1#32 : BitVec 32).toNat < f1.originShell % 2 ^ 32 := by assumption
        have h1n : (1#32 : BitVec 32).toNat = 1 := rfl
        rw [Nat.mod_eq_of_lt hSh1_32, h1n] at hgt
        exact canMerge_reject_iff fun hM => by have := hM.2.2.2.2.2.2.2.1; omega
    ftactic =>
      have hSh1Le : f1.originShell ≤ 1 := by
        have hng : ¬ (1#32 : BitVec 32).toNat < f1.originShell % 2 ^ 32 := by assumption
        have h1n : (1#32 : BitVec 32).toNat = 1 := rfl
        rw [Nat.mod_eq_of_lt hSh1_32, h1n] at hng; omega
      apply wp_load32_uv2 hLdSh2
    fsteps_nogrp
    · ftactic => exact Or.inl rfl
    · ftactic =>
        have hne : BitVec.ofNat 32 f1.originShell ≠ BitVec.ofNat 32 f2.originShell := by assumption
        exact canMerge_reject_iff fun hM =>
          hne ((bv32_ofNat_eq_iff2 hSh1_32 hSh2_32).mpr hM.2.2.2.2.2.2.2.2.1)
    ftactic =>
      have hShEq : f1.originShell = f2.originShell :=
        (bv32_ofNat_eq_iff2 hSh1_32 hSh2_32).mp (by assumption)
      apply wp_load32_uv2 hLdCl1
    fsteps_nogrp
    · ftactic => exact Or.inl rfl
    · ftactic =>
        have hgt : (3#32 : BitVec 32).toNat < f1.originClass % 2 ^ 32 := by assumption
        have h3n : (3#32 : BitVec 32).toNat = 3 := rfl
        rw [Nat.mod_eq_of_lt hCl1_32, h3n] at hgt
        exact canMerge_reject_iff fun hM => by have := hM.2.2.2.2.2.2.2.2.2.1; omega
    ftactic =>
      have hCl1Le : f1.originClass ≤ 3 := by
        have hng : ¬ (3#32 : BitVec 32).toNat < f1.originClass % 2 ^ 32 := by assumption
        have h3n : (3#32 : BitVec 32).toNat = 3 := rfl
        rw [Nat.mod_eq_of_lt hCl1_32, h3n] at hng; omega
      apply wp_load32_uv2 hLdCl2
    fsteps_nogrp
    · ftactic => exact Or.inl rfl
    · ftactic =>
        have hne : BitVec.ofNat 32 f1.originClass ≠ BitVec.ofNat 32 f2.originClass := by assumption
        exact canMerge_reject_iff fun hM =>
          hne ((bv32_ofNat_eq_iff2 hCl1_32 hCl2_32).mpr hM.2.2.2.2.2.2.2.2.2.2.1)
    · ftactic => exact Or.inl rfl
    · ftactic =>
        have hge : nHe.toNat ≤ e1.toNat := by assumption
        exact canMerge_reject_iff fun hM => by
          obtain ⟨he1, _⟩ := hM.2.2.2.2.2.2.2.2.2.2.2; omega
    ftactic =>
      have hClEq : f1.originClass = f2.originClass :=
        (bv32_ofNat_eq_iff2 hCl1_32 hCl2_32).mp (by assumption)
      have he1Lt : e1.toNat < hes.length := by
        have hlt : ¬ nHe.toNat ≤ e1.toNat := by assumption
        omega
      rcases uvHalfEdgeArrayAt_loads2 hmH e1 he1Lt with
        ⟨hVf1_32, hVt1_32, hTw1_32, _, _, _, _,
         hLdVf1, hLdVt1, hLdTw1, _, _, _, hLdFl1, _⟩
      let h1 := hes[e1.toNat]'he1Lt
      apply wp_load32_uv2 hLdTw1
    fsteps_nogrp
    · ftactic => exact Or.inl rfl
    · ftactic =>
        have hge : nHe.toNat ≤ h1.twin % 2 ^ 32 % 2 ^ 64 := by assumption
        rw [Nat.mod_eq_of_lt hTw1_32, Nat.mod_eq_of_lt (by omega)] at hge
        exact canMerge_reject_iff fun hM => by
          obtain ⟨_, he2, _⟩ := hM.2.2.2.2.2.2.2.2.2.2.2; omega
    · ftactic => exact Or.inl rfl
    · ftactic =>
        have heq : BitVec.zeroExtend 64 (BitVec.ofNat 32 h1.twin) = e1 := by assumption
        exact canMerge_reject_iff fun hM => by
          obtain ⟨_, _, hne, _⟩ := hM.2.2.2.2.2.2.2.2.2.2.2
          exact hne ((bv32_zext64_eq_iff2 hTw1_32 e1).mp heq)
    ftactic =>
      have he2Lt : h1.twin < hes.length := by
        have hlt : ¬ nHe.toNat ≤ h1.twin % 2 ^ 32 % 2 ^ 64 := by assumption
        rw [Nat.mod_eq_of_lt hTw1_32, Nat.mod_eq_of_lt (by omega)] at hlt; dsimp only [h1]; omega
      have hTwNe : h1.twin ≠ e1.toNat := fun heq =>
        (by assumption : BitVec.zeroExtend 64 (BitVec.ofNat 32 h1.twin) ≠ e1)
          ((bv32_zext64_eq_iff2 hTw1_32 e1).mpr heq)
      let e2K : BitVec 64 := BitVec.zeroExtend 64 (BitVec.ofNat 32 h1.twin)
      have he2K : e2K.toNat = h1.twin := bv32_zext64_toNat_uv2 _ hTw1_32
      have he2KLt : e2K.toNat < hes.length := by omega
      rcases uvHalfEdgeArrayAt_loads2 hmH e2K he2KLt with
        ⟨hVf2_32, hVt2_32, hTw2_32, _, _, _, _,
         hLdVf2, hLdVt2, hLdTw2, _, _, _, hLdFl2, _⟩
      have hE2Idx : hes[e2K.toNat]'he2KLt = hes[h1.twin]'he2Lt := by congr 1
      let h2 := hes[h1.twin]'he2Lt
      apply wp_load32_uv2 hLdTw2
    fsteps_nogrp
    · ftactic => exact Or.inl rfl
    · ftactic =>
        have hne : BitVec.zeroExtend 64 (BitVec.ofNat 32 (hes[e2K.toNat]'he2KLt).twin) ≠ e1 :=
          by assumption
        exact canMerge_reject_iff fun hM => by
          obtain ⟨_, _, _, hinv, _⟩ := hM.2.2.2.2.2.2.2.2.2.2.2
          apply hne; rw [hE2Idx]
          exact (bv32_zext64_eq_iff2 (by rw [← hE2Idx]; exact hTw2_32) e1).mpr hinv
    ftactic =>
      have hTwInv : h2.twin = e1.toNat := by
        have h := (bv32_zext64_eq_iff2 hTw2_32 e1).mp (by assumption)
        dsimp only [h2]; rw [← hE2Idx]; exact h
      apply wp_load32_uv2 hLdVf2
    fsteps_nogrp
    ftactic => apply wp_load32_uv2 hLdVt1
    fsteps_nogrp
    · ftactic => exact Or.inl rfl
    · ftactic =>
        have hne : BitVec.ofNat 32 (hes[e2K.toNat]'he2KLt).vFrom ≠ BitVec.ofNat 32 h1.vTo :=
          by assumption
        exact canMerge_reject_iff fun hM => by
          obtain ⟨_, _, _, _, hvf, _⟩ := hM.2.2.2.2.2.2.2.2.2.2.2
          apply hne; rw [hE2Idx]
          exact (bv32_ofNat_eq_iff2 (by rw [← hE2Idx]; exact hVf2_32) hVt1_32).mpr hvf
    ftactic =>
      have hVfEq : h2.vFrom = h1.vTo := by
        have h := (bv32_ofNat_eq_iff2 hVf2_32 hVt1_32).mp (by assumption)
        dsimp only [h2]; rw [← hE2Idx]; exact h
      apply wp_load32_uv2 hLdVt2
    fsteps_nogrp
    ftactic => apply wp_load32_uv2 hLdVf1
    fsteps_nogrp
    · ftactic => exact Or.inl rfl
    · ftactic =>
        have hne : BitVec.ofNat 32 (hes[e2K.toNat]'he2KLt).vTo ≠ BitVec.ofNat 32 h1.vFrom :=
          by assumption
        exact canMerge_reject_iff fun hM => by
          obtain ⟨_, _, _, _, _, hvt, _⟩ := hM.2.2.2.2.2.2.2.2.2.2.2
          apply hne; rw [hE2Idx]
          exact (bv32_ofNat_eq_iff2 (by rw [← hE2Idx]; exact hVt2_32) hVf1_32).mpr hvt
    ftactic =>
      have hVtEq : h2.vTo = h1.vFrom := by
        have h := (bv32_ofNat_eq_iff2 hVt2_32 hVf1_32).mp (by assumption)
        dsimp only [h2]; rw [← hE2Idx]; exact h
      apply wp_load32_uv2 hLdFl1
    fsteps_nogrp
    ftactic => apply wp_load32_uv2 hLdFl2
    fsteps_nogrp
    · ftactic => exact Or.inl rfl
    · ftactic =>
        have h0 : h1.flags &&& 8#32 = 0#32 := by assumption
        exact canMerge_reject_iff fun hM => by
          obtain ⟨_, _, _, _, _, _, ha1, _⟩ := hM.2.2.2.2.2.2.2.2.2.2.2; exact ha1 h0
    · ftactic => exact Or.inl rfl
    · ftactic =>
        have h0 : (hes[e2K.toNat]'he2KLt).flags &&& 8#32 = 0#32 := by assumption
        exact canMerge_reject_iff fun hM => by
          obtain ⟨_, _, _, _, _, _, _, ha2, _⟩ := hM.2.2.2.2.2.2.2.2.2.2.2
          rw [hE2Idx] at h0; exact ha2 h0
    · ftactic => exact Or.inl rfl
    · ftactic =>
        have hp : h1.flags &&& 1#32 ≠ 0#32 := by assumption
        exact canMerge_reject_iff fun hM => by
          obtain ⟨_, _, _, _, _, _, _, _, hnp1, _⟩ := hM.2.2.2.2.2.2.2.2.2.2.2; exact hnp1 hp
    · ftactic => exact Or.inl rfl
    · ftactic =>
        have hp : (hes[e2K.toNat]'he2KLt).flags &&& 1#32 ≠ 0#32 := by assumption
        exact canMerge_reject_iff fun hM => by
          obtain ⟨_, _, _, _, _, _, _, _, _, hnp2, _⟩ := hM.2.2.2.2.2.2.2.2.2.2.2
          rw [hE2Idx] at hp; exact hnp2 hp
    ftactic =>
      have hA1 : h1.isActive := by assumption
      have hA2 : h2.isActive := by
        have h : (hes[e2K.toNat]'he2KLt).flags &&& 8#32 ≠ 0#32 := by assumption
        rw [hE2Idx] at h; exact h
      have hNP1 : ¬ h1.isPole := fun hp => hp (by assumption : h1.flags &&& 1#32 = 0#32)
      have hNP2 : ¬ h2.isPole := fun hp => by
        have h : (hes[e2K.toNat]'he2KLt).flags &&& 1#32 = 0#32 := by assumption
        rw [hE2Idx] at h; exact hp h
      apply wp_load32_uv2 hLdHf1
    fsteps_nogrp
    ftactic => apply wp_load32_uv2 hLdHc1
    fsteps_nogrp
    ftactic => apply wp_load32_uv2 hLdHf2
    fsteps_nogrp
    ftactic => apply wp_load32_uv2 hLdHc2
    fsteps
    · ftactic => exact Or.inl rfl
    · ftactic =>
        -- s1 > n_he
        have hgt : nHe.toNat < f1.heFirst % 2 ^ 32 % 2 ^ 64 := by assumption
        rw [Nat.mod_eq_of_lt hHf1_32, Nat.mod_eq_of_lt (by omega)] at hgt
        exact canMerge_reject_iff fun hM => by
          obtain ⟨_, _, _, _, _, _, _, _, _, _, hub1, _⟩ := hM.2.2.2.2.2.2.2.2.2.2.2; omega
    · ftactic => exact Or.inl rfl
    · ftactic =>
        -- s1 <= n_he, c1 > n_he - s1
        have hle1 : ¬ nHe.toNat < f1.heFirst % 2 ^ 32 % 2 ^ 64 := by assumption
        rw [Nat.mod_eq_of_lt hHf1_32, Nat.mod_eq_of_lt (by omega)] at hle1
        have hgt : (2 ^ 64 - f1.heFirst % 2 ^ 32 % 2 ^ 64 + nHe.toNat) % 2 ^ 64 <
            f1.heCnt % 2 ^ 32 % 2 ^ 64 := by assumption
        rw [Nat.mod_eq_of_lt hHf1_32, Nat.mod_eq_of_lt (show f1.heFirst < 2 ^ 64 by omega),
            Nat.mod_eq_of_lt hHc1_32, Nat.mod_eq_of_lt (show f1.heCnt < 2 ^ 64 by omega)] at hgt
        exact canMerge_reject_iff fun hM => by
          obtain ⟨_, _, _, _, _, _, _, _, _, _, hub1, _⟩ := hM.2.2.2.2.2.2.2.2.2.2.2; omega
    · ftactic => exact Or.inl rfl
    · ftactic =>
        -- s2 > n_he
        have hgt : nHe.toNat < f2.heFirst % 2 ^ 32 % 2 ^ 64 := by assumption
        rw [Nat.mod_eq_of_lt hHf2_32, Nat.mod_eq_of_lt (by omega)] at hgt
        exact canMerge_reject_iff fun hM => by
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hub2, _⟩ := hM.2.2.2.2.2.2.2.2.2.2.2; omega
    · ftactic => exact Or.inl rfl
    · ftactic =>
        -- s2 <= n_he, c2 > n_he - s2
        have hle2 : ¬ nHe.toNat < f2.heFirst % 2 ^ 32 % 2 ^ 64 := by assumption
        rw [Nat.mod_eq_of_lt hHf2_32, Nat.mod_eq_of_lt (by omega)] at hle2
        have hgt : (2 ^ 64 - f2.heFirst % 2 ^ 32 % 2 ^ 64 + nHe.toNat) % 2 ^ 64 <
            f2.heCnt % 2 ^ 32 % 2 ^ 64 := by assumption
        rw [Nat.mod_eq_of_lt hHf2_32, Nat.mod_eq_of_lt (show f2.heFirst < 2 ^ 64 by omega),
            Nat.mod_eq_of_lt hHc2_32, Nat.mod_eq_of_lt (show f2.heCnt < 2 ^ 64 by omega)] at hgt
        exact canMerge_reject_iff fun hM => by
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hub2, _⟩ := hM.2.2.2.2.2.2.2.2.2.2.2; omega
    · ftactic => exact Or.inl rfl
    · ftactic =>
        have hlt : e1.toNat < f1.heFirst % 2 ^ 32 % 2 ^ 64 := by assumption
        rw [Nat.mod_eq_of_lt hHf1_32, Nat.mod_eq_of_lt (by omega)] at hlt
        exact canMerge_reject_iff fun hM => by
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hs1, _⟩ := hM.2.2.2.2.2.2.2.2.2.2.2; omega
    · ftactic => exact Or.inl rfl
    · ftactic =>
        have hge : (f1.heFirst % 2 ^ 32 + f1.heCnt % 2 ^ 32) % 2 ^ 64 ≤ e1.toNat := by assumption
        rw [Nat.mod_eq_of_lt hHf1_32, Nat.mod_eq_of_lt hHc1_32, Nat.mod_eq_of_lt (by omega)] at hge
        exact canMerge_reject_iff fun hM => by
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, he1b, _⟩ := hM.2.2.2.2.2.2.2.2.2.2.2; omega
    · ftactic => exact Or.inl rfl
    · ftactic =>
        have hlt : h1.twin % 2 ^ 32 % 2 ^ 64 < f2.heFirst % 2 ^ 32 % 2 ^ 64 := by assumption
        rw [Nat.mod_eq_of_lt hTw1_32, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt hHf2_32, Nat.mod_eq_of_lt (by omega)] at hlt
        exact canMerge_reject_iff fun hM => by
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hs2, _⟩ := hM.2.2.2.2.2.2.2.2.2.2.2
          omega
    · ftactic => exact Or.inl rfl
    · ftactic =>
        have hge : (f2.heFirst % 2 ^ 32 + f2.heCnt % 2 ^ 32) % 2 ^ 64 ≤
            h1.twin % 2 ^ 32 % 2 ^ 64 := by assumption
        rw [Nat.mod_eq_of_lt hHf2_32, Nat.mod_eq_of_lt hHc2_32,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hTw1_32,
            Nat.mod_eq_of_lt (by omega)] at hge
        exact canMerge_reject_iff fun hM => by
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he2b, _⟩ := hM.2.2.2.2.2.2.2.2.2.2.2
          omega
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have hle1 : ¬ nHe.toNat < f1.heFirst % 2 ^ 32 % 2 ^ 64 := by assumption
        have hle2 : ¬ nHe.toNat < f2.heFirst % 2 ^ 32 % 2 ^ 64 := by assumption
        rw [Nat.mod_eq_of_lt hHf1_32, Nat.mod_eq_of_lt (by omega)] at hle1
        rw [Nat.mod_eq_of_lt hHf2_32, Nat.mod_eq_of_lt (by omega)] at hle2
        have hc1 : ¬ (2 ^ 64 - f1.heFirst % 2 ^ 32 % 2 ^ 64 + nHe.toNat) % 2 ^ 64 <
            f1.heCnt % 2 ^ 32 % 2 ^ 64 := by assumption
        have hc2 : ¬ (2 ^ 64 - f2.heFirst % 2 ^ 32 % 2 ^ 64 + nHe.toNat) % 2 ^ 64 <
            f2.heCnt % 2 ^ 32 % 2 ^ 64 := by assumption
        rw [Nat.mod_eq_of_lt hHf1_32, Nat.mod_eq_of_lt (show f1.heFirst < 2 ^ 64 by omega),
            Nat.mod_eq_of_lt hHc1_32, Nat.mod_eq_of_lt (show f1.heCnt < 2 ^ 64 by omega)] at hc1
        rw [Nat.mod_eq_of_lt hHf2_32, Nat.mod_eq_of_lt (show f2.heFirst < 2 ^ 64 by omega),
            Nat.mod_eq_of_lt hHc2_32, Nat.mod_eq_of_lt (show f2.heCnt < 2 ^ 64 by omega)] at hc2
        have h1' : ¬ e1.toNat < f1.heFirst % 2 ^ 32 % 2 ^ 64 := by assumption
        have h2' : ¬ (f1.heFirst % 2 ^ 32 + f1.heCnt % 2 ^ 32) % 2 ^ 64 ≤ e1.toNat := by assumption
        have h3' : ¬ h1.twin % 2 ^ 32 % 2 ^ 64 < f2.heFirst % 2 ^ 32 % 2 ^ 64 := by assumption
        have h4' : ¬ (f2.heFirst % 2 ^ 32 + f2.heCnt % 2 ^ 32) % 2 ^ 64 ≤
            h1.twin % 2 ^ 32 % 2 ^ 64 := by assumption
        have hdisj : (f1.heFirst % 2 ^ 32 + f1.heCnt % 2 ^ 32) % 2 ^ 64 ≤
            f2.heFirst % 2 ^ 32 % 2 ^ 64 := by assumption
        rw [Nat.mod_eq_of_lt hHf1_32, Nat.mod_eq_of_lt (by omega)] at h1'
        rw [Nat.mod_eq_of_lt hHf1_32, Nat.mod_eq_of_lt hHc1_32,
            Nat.mod_eq_of_lt (by omega)] at h2' hdisj
        rw [Nat.mod_eq_of_lt hTw1_32, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt hHf2_32, Nat.mod_eq_of_lt (by omega)] at h3'
        rw [Nat.mod_eq_of_lt hHf2_32, Nat.mod_eq_of_lt hHc2_32,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hTw1_32,
            Nat.mod_eq_of_lt (by omega)] at h4'
        rw [Nat.mod_eq_of_lt hHf2_32, Nat.mod_eq_of_lt (by omega)] at hdisj
        exact ⟨fun _ => ⟨hKp1, hKp2, hK1, hK2, hSidEq, hO1Le, hOEq, hSh1Le, hShEq, hCl1Le, hClEq,
          he1Lt, he2Lt, hTwNe, hTwInv, hVfEq, hVtEq, hA1, hA2, hNP1, hNP2,
          by omega, by omega, by omega, by omega, by omega, by omega, Or.inl hdisj⟩, fun _ => rfl⟩
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have hle1 : ¬ nHe.toNat < f1.heFirst % 2 ^ 32 % 2 ^ 64 := by assumption
        have hle2 : ¬ nHe.toNat < f2.heFirst % 2 ^ 32 % 2 ^ 64 := by assumption
        rw [Nat.mod_eq_of_lt hHf1_32, Nat.mod_eq_of_lt (by omega)] at hle1
        rw [Nat.mod_eq_of_lt hHf2_32, Nat.mod_eq_of_lt (by omega)] at hle2
        have hc1 : ¬ (2 ^ 64 - f1.heFirst % 2 ^ 32 % 2 ^ 64 + nHe.toNat) % 2 ^ 64 <
            f1.heCnt % 2 ^ 32 % 2 ^ 64 := by assumption
        have hc2 : ¬ (2 ^ 64 - f2.heFirst % 2 ^ 32 % 2 ^ 64 + nHe.toNat) % 2 ^ 64 <
            f2.heCnt % 2 ^ 32 % 2 ^ 64 := by assumption
        rw [Nat.mod_eq_of_lt hHf1_32, Nat.mod_eq_of_lt (show f1.heFirst < 2 ^ 64 by omega),
            Nat.mod_eq_of_lt hHc1_32, Nat.mod_eq_of_lt (show f1.heCnt < 2 ^ 64 by omega)] at hc1
        rw [Nat.mod_eq_of_lt hHf2_32, Nat.mod_eq_of_lt (show f2.heFirst < 2 ^ 64 by omega),
            Nat.mod_eq_of_lt hHc2_32, Nat.mod_eq_of_lt (show f2.heCnt < 2 ^ 64 by omega)] at hc2
        have h1' : ¬ e1.toNat < f1.heFirst % 2 ^ 32 % 2 ^ 64 := by assumption
        have h2' : ¬ (f1.heFirst % 2 ^ 32 + f1.heCnt % 2 ^ 32) % 2 ^ 64 ≤ e1.toNat := by assumption
        have h3' : ¬ h1.twin % 2 ^ 32 % 2 ^ 64 < f2.heFirst % 2 ^ 32 % 2 ^ 64 := by assumption
        have h4' : ¬ (f2.heFirst % 2 ^ 32 + f2.heCnt % 2 ^ 32) % 2 ^ 64 ≤
            h1.twin % 2 ^ 32 % 2 ^ 64 := by assumption
        have hdisj : (f2.heFirst % 2 ^ 32 + f2.heCnt % 2 ^ 32) % 2 ^ 64 ≤
            f1.heFirst % 2 ^ 32 % 2 ^ 64 := by assumption
        rw [Nat.mod_eq_of_lt hHf1_32, Nat.mod_eq_of_lt (by omega)] at h1' hdisj
        rw [Nat.mod_eq_of_lt hHf1_32, Nat.mod_eq_of_lt hHc1_32, Nat.mod_eq_of_lt (by omega)] at h2'
        rw [Nat.mod_eq_of_lt hTw1_32, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt hHf2_32, Nat.mod_eq_of_lt (by omega)] at h3'
        rw [Nat.mod_eq_of_lt hHf2_32, Nat.mod_eq_of_lt hHc2_32,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hTw1_32,
            Nat.mod_eq_of_lt (by omega)] at h4'
        rw [Nat.mod_eq_of_lt hHf2_32, Nat.mod_eq_of_lt hHc2_32,
            Nat.mod_eq_of_lt (by omega)] at hdisj
        exact ⟨fun _ => ⟨hKp1, hKp2, hK1, hK2, hSidEq, hO1Le, hOEq, hSh1Le, hShEq, hCl1Le, hClEq,
          he1Lt, he2Lt, hTwNe, hTwInv, hVfEq, hVtEq, hA1, hA2, hNP1, hNP2,
          by omega, by omega, by omega, by omega, by omega, by omega, Or.inr hdisj⟩, fun _ => rfl⟩
    · ftactic => exact Or.inl rfl
    · ftactic =>
        have hnd1 : ¬ (f1.heFirst % 2 ^ 32 + f1.heCnt % 2 ^ 32) % 2 ^ 64 ≤
            f2.heFirst % 2 ^ 32 % 2 ^ 64 := by assumption
        have hnd2 : ¬ (f2.heFirst % 2 ^ 32 + f2.heCnt % 2 ^ 32) % 2 ^ 64 ≤
            f1.heFirst % 2 ^ 32 % 2 ^ 64 := by assumption
        rw [Nat.mod_eq_of_lt hHf1_32, Nat.mod_eq_of_lt hHc1_32,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hHf2_32,
            Nat.mod_eq_of_lt (by omega)] at hnd1
        rw [Nat.mod_eq_of_lt hHf2_32, Nat.mod_eq_of_lt hHc2_32,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hHf1_32,
            Nat.mod_eq_of_lt (by omega)] at hnd2
        exact canMerge_reject_iff fun hM => by
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hdj⟩ := hM.2.2.2.2.2.2.2.2.2.2.2
          rcases hdj with h | h <;> omega

#assert_std3 brep_coplanar_faces_mergeable_wp

/-! ## 9. Closed Whole-Module `SegCert`, `ModuleOk` & `QbeUnit` (`8` Functions, `0` Externs) -/

public theorem brepUvArrangeSegCert :
    SegCert [] brepUvArrange_fns brepUvArrangeSpecs := by
  intro Γ _ hOwn
  have hWid : Γ.Has "brep_key_widen_sat" brepKeyWidenSatSpec :=
    hOwn.has (e := ⟨"brep_key_widen_sat", [i64, i64, i64], [i64], brepKeyWidenSatSpec, false⟩)
      (by simp [brepUvArrangeSpecs]) (by xfree)
  have hMul : Γ.Has "brep_i64_mul_eq_i128" brepI64MulEqI128Spec :=
    hOwn.has (e := ⟨"brep_i64_mul_eq_i128", [i64, i64, i64, i64], [i64],
      brepI64MulEqI128Spec, false⟩)
      (by simp [brepUvArrangeSpecs]) (by xfree)
  exact ⟨⟨⟨rfl, rfl, rfl⟩, brep_key_widen_sat_wp Γ⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_ivbox3_widen_ulp_wp Γ hWid⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_i64_mul_eq_i128_wp Γ⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_uv_dcel_check_twins_wp Γ⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_uv_can_merge_collinear_wp Γ hMul⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_uv_cw_hole_probe_edge_wp Γ⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_uv_check_face_nesting_wp Γ⟩,
         ⟨⟨rfl, rfl, rfl⟩, brep_coplanar_faces_mergeable_wp Γ⟩,
         trivial⟩

@[expose] public def brepUvArrangeEnv : Env :=
  Env.ofTable brepUvArrangeSpecs

public theorem brepUvArrangeMod_checkAcyclic : brepUvArrangeMod.checkAcyclic = true := by
  decide +kernel

public theorem brepUvArrange_allFns_wf : AllFns Fn.Wf brepUvArrangeMod.fns := by
  simp only [AllFns, brepUvArrangeMod, brepUvArrange_fns]
  exact ⟨brep_key_widen_sat_wf, brep_ivbox3_widen_ulp_wf,
    brep_i64_mul_eq_i128_wf, brep_uv_dcel_check_twins_wf,
    brep_uv_can_merge_collinear_wf, brep_uv_cw_hole_probe_edge_wf,
    brep_uv_check_face_nesting_wf, brep_coplanar_faces_mergeable_wf, trivial⟩

public theorem brepUvArrangeSpecs_sigs :
    brepUvArrangeSpecs.map SpecEntry.sig = brepUvArrangeMod.fns.map Fn.sig := by
  rfl

/-- Unconditional closed `8`-function `ModuleOk` for Stage-2a `UvArrange` (`<= std3`, `0 sorry`). -/
public theorem brepUvArrangeMod_ok :
    ModuleOk brepUvArrangeEnv brepUvArrangeMod :=
  ModuleOk.ofCanonicalSigs brepUvArrangeMod_checkAcyclic brepUvArrange_allFns_wf
    brepUvArrangeSpecs_sigs fun Γ hSat => brepUvArrangeSegCert Γ (Env.Sat.nil Γ) hSat

/-- Closed `QbeUnit` ready for dual-arch `Amd64` + `Arm64` `Realization byteSem`! -/
@[expose] public def brepUvArrangeUnit : QbeUnit :=
  ⟨brepUvArrangeMod, brepUvArrangeEnv, brepUvArrangeMod_ok⟩

#assert_std3 brepUvArrangeSegCert
#assert_std3 brepUvArrangeMod_checkAcyclic
#assert_std3 brepUvArrange_allFns_wf
#assert_std3 brepUvArrangeSpecs_sigs
#assert_std3 brepUvArrangeMod_ok
#assert_std3 brepUvArrangeUnit

end LeanQbe.T.Examples.BRep.Proofs
