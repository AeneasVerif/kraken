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

private theorem bv64_add_stride (p : BitVec 64) (c i : Nat) :
    p + BitVec.ofNat 64 c + BitVec.ofNat 64 (c * i) = p + BitVec.ofNat 64 (c * (i + 1)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ, Nat.add_comm]

private theorem bv64_mul_stride (p k : BitVec 64) (c : Nat) :
    p + k * BitVec.ofNat 64 c = p + BitVec.ofNat 64 (c * k.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mul_comm, Nat.mod_mul_mod]

private theorem bv64_add1_toNat {i : BitVec 64} (hi : i.toNat + 1 < 2 ^ 64) :
    (i + 1#64).toNat = i.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hi]

private theorem bv32_zext64_toNat_uv2 (n : Nat) (hn : n < 2 ^ 32) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 n)).toNat = n := by
  rw [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (Nat.lt_trans hn (by decide))]

private theorem zext32_lt {a b : Nat} (ha : a < 2 ^ 32)
    (h : (BitVec.zeroExtend 64 (BitVec.ofNat 32 a)).toNat < b) : a < b :=
  bv32_zext64_toNat_uv2 a ha ▸ h

private theorem zext32_le {a b : Nat} (ha : a < 2 ^ 32)
    (h : (BitVec.zeroExtend 64 (BitVec.ofNat 32 a)).toNat ≤ b) : a ≤ b :=
  bv32_zext64_toNat_uv2 a ha ▸ h

private theorem le_zext32 {a b : Nat} (ha : a < 2 ^ 32)
    (h : b ≤ (BitVec.zeroExtend 64 (BitVec.ofNat 32 a)).toNat) : b ≤ a :=
  bv32_zext64_toNat_uv2 a ha ▸ h

private theorem lt_zext32 {a b : Nat} (ha : a < 2 ^ 32)
    (h : b < (BitVec.zeroExtend 64 (BitVec.ofNat 32 a)).toNat) : b < a :=
  bv32_zext64_toNat_uv2 a ha ▸ h

private theorem zext32_add_toNat {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 a) +
     BitVec.zeroExtend 64 (BitVec.ofNat 32 b)).toNat = a + b := by
  rw [BitVec.toNat_add, bv32_zext64_toNat_uv2 a ha, bv32_zext64_toNat_uv2 b hb,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add ha hb) (by decide))]

private theorem bv32_le {a b : Nat} (ha : a < 2 ^ 32)
    (h : (BitVec.ofNat 32 a).toNat ≤ b) : a ≤ b := by
  rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha] at h

private theorem lt_bv32 {a b : Nat} (ha : a < 2 ^ 32)
    (h : b < (BitVec.ofNat 32 a).toNat) : b < a := by
  rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha] at h

private theorem bv32_ofNat_eq_iff2 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    BitVec.ofNat 32 a = BitVec.ofNat 32 b ↔ a = b := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  · intro h; subst h; rfl

private theorem bv32_zext64_eq_iff2 {a : Nat} (ha : a < 2 ^ 32) (b : BitVec 64) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 a) = b ↔ a = b.toNat := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rwa [bv32_zext64_toNat_uv2 _ ha] at this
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

private theorem slt_false_toInt {a b : BitVec 64} (h : a.slt b = false) : b.toInt ≤ a.toInt :=
  Int.not_lt.mp fun hlt => Bool.false_ne_true (h.symm.trans (BitVec.slt_iff_toInt_lt.mpr hlt))

private theorem not_uvCoord_lo {x : BitVec 64}
    (h : x.slt (0#64 - 0x3FFFFFFFFFFFFFFF#64) = true) : ¬ uvInCoordRange x.toInt := by
  have hlt := BitVec.slt_iff_toInt_lt.mp h
  have hn : (0#64 - 0x3FFFFFFFFFFFFFFF#64 : BitVec 64).toInt = -uvCoordLimit := by decide
  rw [hn] at hlt; exact fun hr => Int.not_le.mpr hlt hr.1

private theorem not_uvCoord_hi {x : BitVec 64}
    (h : (0x3FFFFFFFFFFFFFFF#64 : BitVec 64).slt x = true) : ¬ uvInCoordRange x.toInt := by
  have hlt := BitVec.slt_iff_toInt_lt.mp h
  have hl : (0x3FFFFFFFFFFFFFFF#64 : BitVec 64).toInt = uvCoordLimit := by decide
  rw [hl] at hlt; exact fun hr => Int.not_le.mpr hlt hr.2

private theorem uvCoord_of_bounds {x : BitVec 64}
    (hlo : x.slt (0#64 - 0x3FFFFFFFFFFFFFFF#64) = false)
    (hhi : (0x3FFFFFFFFFFFFFFF#64 : BitVec 64).slt x = false) : uvInCoordRange x.toInt := by
  have h1 := slt_false_toInt hlo
  have h2 := slt_false_toInt hhi
  have hn : (0#64 - 0x3FFFFFFFFFFFFFFF#64 : BitVec 64).toInt = -uvCoordLimit := by decide
  have hl : (0x3FFFFFFFFFFFFFFF#64 : BitVec 64).toInt = uvCoordLimit := by decide
  rw [hn] at h1; rw [hl] at h2; exact ⟨h1, h2⟩

private theorem loadVal_array8_i32 {p : BitVec 64} {v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h : (array (t := i32) p [v0, v1, v2, v3, v4, v5, v6, v7] ⋆ R) m) :
    loadVal m i32 p = some v0 ∧ loadVal m i32 (p + 4#64) = some v1 ∧
    loadVal m i32 (p + 8#64) = some v2 ∧ loadVal m i32 (p + 12#64) = some v3 ∧
    loadVal m i32 (p + 16#64) = some v4 ∧ loadVal m i32 (p + 20#64) = some v5 ∧
    loadVal m i32 (p + 24#64) = some v6 ∧ loadVal m i32 (p + 28#64) = some v7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Ty.bytes, Ty.size, i32] using loadVal_array (t := i32) (i := 0) (by decide) (by simp) h
  · simpa [Ty.bytes, Ty.size, i32] using loadVal_array (t := i32) (i := 1) (by decide) (by simp) h
  · simpa [Ty.bytes, Ty.size, i32] using loadVal_array (t := i32) (i := 2) (by decide) (by simp) h
  · simpa [Ty.bytes, Ty.size, i32] using loadVal_array (t := i32) (i := 3) (by decide) (by simp) h
  · simpa [Ty.bytes, Ty.size, i32] using loadVal_array (t := i32) (i := 4) (by decide) (by simp) h
  · simpa [Ty.bytes, Ty.size, i32] using loadVal_array (t := i32) (i := 5) (by decide) (by simp) h
  · simpa [Ty.bytes, Ty.size, i32] using loadVal_array (t := i32) (i := 6) (by decide) (by simp) h
  · simpa [Ty.bytes, Ty.size, i32] using loadVal_array (t := i32) (i := 7) (by decide) (by simp) h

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
      simp only [List.getElem_cons_succ, List.take_succ_cons, List.drop_succ_cons]
      change (UvHalfEdgeAt p h ⋆ UvHalfEdgeArrayAt (p + 32#64) rest) m =
        (UvHalfEdgeAt (p + BitVec.ofNat 64 (32 * (i + 1))) (rest[i]'(Nat.lt_of_succ_lt_succ hi)) ⋆
         ((UvHalfEdgeAt p h ⋆ UvHalfEdgeArrayAt (p + 32#64) (rest.take i)) ⋆
          UvHalfEdgeArrayAt (p + BitVec.ofNat 64 (32 * (i + 1 + 1))) (rest.drop (i + 1)))) m
      rw [ih, bv64_add_stride p 32 i, bv64_add_stride p 32 (i + 1)]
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
  have hptr : p + k * (32 : BitVec 64) = p + BitVec.ofNat 64 (32 * k.toNat) :=
    bv64_mul_stride p k 32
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
  exact ⟨h0, h1, h2, h3, h4, h5, h6, loadVal_array8_i32 harr⟩

private theorem uvHalfEdgeArrayAt_loads_at {p : BitVec 64} {hes : List UvHalfEdgeModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (UvHalfEdgeArrayAt p hes ⋆ R) m)
    (k : BitVec 64) {idx : Nat} (hkEq : k.toNat = idx) (hLt : idx < hes.length) :
    let h := hes[idx]'hLt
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
  subst hkEq; exact uvHalfEdgeArrayAt_loads2 hm k hLt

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
      simp only [List.getElem_cons_succ, List.take_succ_cons, List.drop_succ_cons]
      change (UvVert2At p v ⋆ UvVert2ArrayAt (p + 16#64) rest) m =
        (UvVert2At (p + BitVec.ofNat 64 (16 * (i + 1))) (rest[i]'(Nat.lt_of_succ_lt_succ hi)) ⋆
         ((UvVert2At p v ⋆ UvVert2ArrayAt (p + 16#64) (rest.take i)) ⋆
          UvVert2ArrayAt (p + BitVec.ofNat 64 (16 * (i + 1 + 1))) (rest.drop (i + 1)))) m
      rw [ih, bv64_add_stride p 16 i, bv64_add_stride p 16 (i + 1)]
      exact propext ⟨fun hx => by fperm hx, fun hx => by fperm hx⟩

private theorem uvVert2ArrayAt_loads {p : BitVec 64} {vs : List UvVert2Model}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (UvVert2ArrayAt p vs ⋆ R) m) (k : BitVec 64) (hk : k.toNat < vs.length) :
    let v := vs[k.toNat]'hk
    let q := p + k * (16 : BitVec 64)
    loadVal m i64 q = some v.u ∧ loadVal m i64 (q + 8#64) = some v.v := by
  dsimp only
  have hptr : p + k * (16 : BitVec 64) = p + BitVec.ofNat 64 (16 * k.toNat) :=
    bv64_mul_stride p k 16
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

private theorem uvVert2ArrayAt_loads_at {p : BitVec 64} {vs : List UvVert2Model}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (UvVert2ArrayAt p vs ⋆ R) m)
    (k : BitVec 64) {idx : Nat} (hkEq : k.toNat = idx) (hLt : idx < vs.length) :
    let v := vs[idx]'hLt
    let q := p + k * (16 : BitVec 64)
    loadVal m i64 q = some v.u ∧ loadVal m i64 (q + 8#64) = some v.v := by
  subst hkEq; exact uvVert2ArrayAt_loads hm k hLt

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
      simp only [List.getElem_cons_succ, List.take_succ_cons, List.drop_succ_cons]
      change (UvLoopDescAt p l ⋆ UvLoopDescArrayAt (p + 32#64) rest) m =
        (UvLoopDescAt (p + BitVec.ofNat 64 (32 * (i + 1))) (rest[i]'(Nat.lt_of_succ_lt_succ hi)) ⋆
         ((UvLoopDescAt p l ⋆ UvLoopDescArrayAt (p + 32#64) (rest.take i)) ⋆
          UvLoopDescArrayAt (p + BitVec.ofNat 64 (32 * (i + 1 + 1))) (rest.drop (i + 1)))) m
      rw [ih, bv64_add_stride p 32 i, bv64_add_stride p 32 (i + 1)]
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
  have hptr : p + k * (32 : BitVec 64) = p + BitVec.ofNat 64 (32 * k.toNat) :=
    bv64_mul_stride p k 32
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
  obtain ⟨l0, l1, l2, l3, l4, l5, _, _⟩ := loadVal_array8_i32 harr
  exact ⟨h0, h1, h2, h3, h4, h5, h6, l0, l1, l2, l3, l4, l5⟩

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
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, loadVal_array8_i32 harr⟩

/-! ## 5. `brep_uv_can_merge_collinear_wp` (`5`) -/

private theorem canMerge_reject_iff {P : Prop} (h : ¬ P) :
    (0#64 : BitVec 64) = 1#64 ↔ P :=
  ⟨fun hc => absurd hc (by decide), fun hp => absurd hp h⟩

private theorem canMerge_he1 {hes : List UvHalfEdgeModel} {verts : List UvVert2Model} {e1 : Nat}
    (hM : CanMergeCollinear hes verts e1) : e1 < hes.length :=
  hM.elim fun h _ => h

private theorem canMerge_he2 {hes : List UvHalfEdgeModel} {verts : List UvVert2Model} {e1 : Nat}
    (he1 : e1 < hes.length) (hM : CanMergeCollinear hes verts e1) :
    (hes[e1]'he1).next < hes.length :=
  hM.elim fun _ h2 => h2.elim fun h _ => h

private theorem canMerge_edges {hes : List UvHalfEdgeModel} {verts : List UvVert2Model} {e1 : Nat}
    (he1 : e1 < hes.length) (he2 : (hes[e1]'he1).next < hes.length)
    (hM : CanMergeCollinear hes verts e1) :
    let h1 := hes[e1]'he1
    let h2 := hes[h1.next]'he2
    h1.next ≠ e1 ∧ h2.prev = e1 ∧ h1.loopId = h2.loopId ∧ h1.vTo = h2.vFrom ∧
    h1.flags = h2.flags ∧ (h1.flags &&& 15#32) = (uvHeLineFlag ||| uvHeActiveFlag) :=
  hM.elim fun _ h2 => h2.elim fun _ h =>
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

private theorem canMerge_verts {hes : List UvHalfEdgeModel} {verts : List UvVert2Model} {e1 : Nat}
    (he1 : e1 < hes.length) (he2 : (hes[e1]'he1).next < hes.length)
    (hM : CanMergeCollinear hes verts e1) :
    let h1 := hes[e1]'he1
    let h2 := hes[h1.next]'he2
    h1.vFrom < verts.length ∧ h1.vTo < verts.length ∧ h2.vTo < verts.length :=
  hM.elim fun _ h2 => h2.elim fun _ h =>
    h.2.2.2.2.2.2.elim fun hv0 h' => h'.elim fun hv1 h'' => h''.elim fun hv2 _ => ⟨hv0, hv1, hv2⟩

private theorem canMerge_geom {hes : List UvHalfEdgeModel} {verts : List UvVert2Model} {e1 : Nat}
    (he1 : e1 < hes.length) (he2 : (hes[e1]'he1).next < hes.length)
    (hv0 : (hes[e1]'he1).vFrom < verts.length) (hv1 : (hes[e1]'he1).vTo < verts.length)
    (hv2 : (hes[(hes[e1]'he1).next]'he2).vTo < verts.length)
    (hM : CanMergeCollinear hes verts e1) :
    let p0 := verts[(hes[e1]'he1).vFrom]'hv0
    let p1 := verts[(hes[e1]'he1).vTo]'hv1
    let p2 := verts[(hes[(hes[e1]'he1).next]'he2).vTo]'hv2
    uvInCoordRange p0.u.toInt ∧ uvInCoordRange p0.v.toInt ∧
    uvInCoordRange p1.u.toInt ∧ uvInCoordRange p1.v.toInt ∧
    uvInCoordRange p2.u.toInt ∧ uvInCoordRange p2.v.toInt ∧
    uvCollinearInt p0.u.toInt p0.v.toInt p1.u.toInt p1.v.toInt p2.u.toInt p2.v.toInt ∧
    uvForwardMonoInt p0.u.toInt p0.v.toInt p1.u.toInt p1.v.toInt p2.u.toInt p2.v.toInt :=
  hM.elim fun _ h2 => h2.elim fun _ h =>
    h.2.2.2.2.2.2.elim fun _ h' => h'.elim fun _ h'' => h''.elim fun _ g => g

public theorem brep_uv_can_merge_collinear_wp (Γ : Env)
    (hMul : Γ.Has "brep_i64_mul_eq_i128" brepI64MulEqI128Spec) :
    ∀ xs m Q X, brepUvCanMergeCollinearSpec xs m Q X →
      Func.wp Γ brep_uv_can_merge_collinear.body xs m Q X := by
  dsimp [brep_uv_can_merge_collinear]
  rintro ⟨hesPtr, nHe, vertsPtr, nVerts, e1, ⟨⟩⟩ m Q X
    ⟨hes, verts, R, hLenH, hLenH56, hLenV, hLenV56, hm, hQ⟩
  have hmH : (UvHalfEdgeArrayAt hesPtr hes ⋆ (UvVert2ArrayAt vertsPtr verts ⋆ R)) m := by fperm hm
  have hmV : (UvVert2ArrayAt vertsPtr verts ⋆ (UvHalfEdgeArrayAt hesPtr hes ⋆ R)) m := by fperm hm
  have hRej : ¬ CanMergeCollinear hes verts e1.toNat → Q (0#64, ()) m := fun h =>
    hQ 0#64 (Or.inl rfl) (canMerge_reject_iff h) (fun hc => absurd hc (by decide))
  unfold Func.wp brep_uv_can_merge_collinear_body
  fguard_ok (fun h => hRej fun hM => Nat.not_lt.mpr h (hLenH ▸ canMerge_he1 hM)) => he1LtN
  have he1Lt : e1.toNat < hes.length := hLenH.symm ▸ he1LtN
  rcases uvHalfEdgeArrayAt_loads2 hmH e1 he1Lt with
    ⟨hVf1_32, hVt1_32, _, hNx1_32, _, hLp1_32, _, hLdVf1, hLdVt1, _, hLdNx1, _, hLdLp1, hLdFl1, _⟩
  let h1 := hes[e1.toNat]'he1Lt
  fsteps_straight; apply wp_load32_uv2 hLdNx1
  fguard_ok (fun h => hRej fun hM =>
    Nat.not_lt.mpr (le_zext32 hNx1_32 h) (hLenH ▸ canMerge_he2 he1Lt hM)) => he2LtN
  have he2Lt : h1.next < hes.length := hLenH.symm ▸ zext32_lt hNx1_32 he2LtN
  fguard_ok (fun h => hRej fun hM =>
    (canMerge_edges he1Lt he2Lt hM).1 ((bv32_zext64_eq_iff2 hNx1_32 e1).mp h)) => he2NeBv
  have hE2Ne : h1.next ≠ e1.toNat := fun heq => he2NeBv ((bv32_zext64_eq_iff2 hNx1_32 e1).mpr heq)
  let e2K : BitVec 64 := BitVec.zeroExtend 64 (BitVec.ofNat 32 h1.next)
  rcases uvHalfEdgeArrayAt_loads_at hmH e2K (bv32_zext64_toNat_uv2 _ hNx1_32) he2Lt with
    ⟨hVf2_32, hVt2_32, _, _, hPr2_32, hLp2_32, _, hLdVf2, hLdVt2, _, _, hLdPr2, hLdLp2, hLdFl2, _⟩
  let h2 := hes[h1.next]'he2Lt
  fsteps_straight; apply wp_load32_uv2 hLdPr2
  fguard_ok (fun h => hRej fun hM =>
    h ((bv32_zext64_eq_iff2 hPr2_32 e1).mpr (canMerge_edges he1Lt he2Lt hM).2.1)) => hPr2Bv
  have hPr2Eq : h2.prev = e1.toNat := (bv32_zext64_eq_iff2 hPr2_32 e1).mp hPr2Bv
  fsteps_straight; apply wp_load32_uv2 hLdLp1; fsteps_straight; apply wp_load32_uv2 hLdLp2
  fguard_ok (fun h => hRej fun hM =>
    h ((bv32_ofNat_eq_iff2 hLp1_32 hLp2_32).mpr (canMerge_edges he1Lt he2Lt hM).2.2.1)) => hLpBv
  have hLpEq : h1.loopId = h2.loopId := (bv32_ofNat_eq_iff2 hLp1_32 hLp2_32).mp hLpBv
  fsteps_straight; apply wp_load32_uv2 hLdVt1; fsteps_straight; apply wp_load32_uv2 hLdVf2
  fguard_ok (fun h => hRej fun hM =>
    h ((bv32_ofNat_eq_iff2 hVt1_32 hVf2_32).mpr (canMerge_edges he1Lt he2Lt hM).2.2.2.1)) => hVtBv
  have hVtEq : h1.vTo = h2.vFrom := (bv32_ofNat_eq_iff2 hVt1_32 hVf2_32).mp hVtBv
  fsteps_straight; apply wp_load32_uv2 hLdFl1; fsteps_straight; apply wp_load32_uv2 hLdFl2
  fguard_ok (fun h => hRej fun hM => h (canMerge_edges he1Lt he2Lt hM).2.2.2.2.1) => hFlEq
  fguard_ok (fun h => hRej fun hM => h (canMerge_edges he1Lt he2Lt hM).2.2.2.2.2) => hFlMask
  fsteps_straight; apply wp_load32_uv2 hLdVf1
  fsteps_straight; apply wp_load32_uv2 hLdVt1
  fsteps_straight; apply wp_load32_uv2 hLdVt2
  fguard_ok (fun h => hRej fun hM =>
    Nat.not_lt.mpr (le_zext32 hVf1_32 h) (hLenV ▸ (canMerge_verts he1Lt he2Lt hM).1)) => hv0LtN
  fguard_ok (fun h => hRej fun hM =>
    Nat.not_lt.mpr (le_zext32 hVt1_32 h) (hLenV ▸ (canMerge_verts he1Lt he2Lt hM).2.1)) => hv1LtN
  fguard_ok (fun h => hRej fun hM =>
    Nat.not_lt.mpr (le_zext32 hVt2_32 h) (hLenV ▸ (canMerge_verts he1Lt he2Lt hM).2.2)) => hv2LtN
  have hv0Lt : h1.vFrom < verts.length := hLenV.symm ▸ zext32_lt hVf1_32 hv0LtN
  have hv1Lt : h1.vTo < verts.length := hLenV.symm ▸ zext32_lt hVt1_32 hv1LtN
  have hv2Lt : h2.vTo < verts.length := hLenV.symm ▸ zext32_lt hVt2_32 hv2LtN
  obtain ⟨hLdU0, hLdV0⟩ := uvVert2ArrayAt_loads_at hmV
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 h1.vFrom)) (bv32_zext64_toNat_uv2 _ hVf1_32) hv0Lt
  obtain ⟨hLdU1, hLdV1⟩ := uvVert2ArrayAt_loads_at hmV
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 h1.vTo)) (bv32_zext64_toNat_uv2 _ hVt1_32) hv1Lt
  obtain ⟨hLdU2, hLdV2⟩ := uvVert2ArrayAt_loads_at hmV
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 h2.vTo)) (bv32_zext64_toNat_uv2 _ hVt2_32) hv2Lt
  let p0 := verts[h1.vFrom]'hv0Lt
  let p1 := verts[h1.vTo]'hv1Lt
  let p2 := verts[h2.vTo]'hv2Lt
  let hGeom := fun hM => canMerge_geom he1Lt he2Lt hv0Lt hv1Lt hv2Lt hM
  fsteps_straight; apply wp_load64_uv2 hLdU0
  fsteps_straight; apply wp_load64_uv2 hLdV0
  fsteps_straight; apply wp_load64_uv2 hLdU1
  fsteps_straight; apply wp_load64_uv2 hLdV1
  fsteps_straight; apply wp_load64_uv2 hLdU2
  fsteps_straight; apply wp_load64_uv2 hLdV2
  fguard_ok (fun h => hRej fun hM => not_uvCoord_lo h (hGeom hM).1) => hu0Lo
  fguard_ok (fun h => hRej fun hM => not_uvCoord_hi h (hGeom hM).1) => hu0Hi
  fguard_ok (fun h => hRej fun hM => not_uvCoord_lo h (hGeom hM).2.1) => hv0Lo
  fguard_ok (fun h => hRej fun hM => not_uvCoord_hi h (hGeom hM).2.1) => hv0Hi
  fguard_ok (fun h => hRej fun hM => not_uvCoord_lo h (hGeom hM).2.2.1) => hu1Lo
  fguard_ok (fun h => hRej fun hM => not_uvCoord_hi h (hGeom hM).2.2.1) => hu1Hi
  fguard_ok (fun h => hRej fun hM => not_uvCoord_lo h (hGeom hM).2.2.2.1) => hv1Lo
  fguard_ok (fun h => hRej fun hM => not_uvCoord_hi h (hGeom hM).2.2.2.1) => hv1Hi
  fguard_ok (fun h => hRej fun hM => not_uvCoord_lo h (hGeom hM).2.2.2.2.1) => hu2Lo
  fguard_ok (fun h => hRej fun hM => not_uvCoord_hi h (hGeom hM).2.2.2.2.1) => hu2Hi
  fguard_ok (fun h => hRej fun hM => not_uvCoord_lo h (hGeom hM).2.2.2.2.2.1) => hv2Lo
  fguard_ok (fun h => hRej fun hM => not_uvCoord_hi h (hGeom hM).2.2.2.2.2.1) => hv2Hi
  have hRu0 := uvCoord_of_bounds hu0Lo hu0Hi
  have hRv0 := uvCoord_of_bounds hv0Lo hv0Hi
  have hRu1 := uvCoord_of_bounds hu1Lo hu1Hi
  have hRv1 := uvCoord_of_bounds hv1Lo hv1Hi
  have hRu2 := uvCoord_of_bounds hu2Lo hu2Hi
  have hRv2 := uvCoord_of_bounds hv2Lo hv2Hi
  have hDu1 := bv64_sub_toInt_of_range hRu0 hRu1
  have hDv1 := bv64_sub_toInt_of_range hRv0 hRv1
  have hDu2 := bv64_sub_toInt_of_range hRu1 hRu2
  have hDv2 := bv64_sub_toInt_of_range hRv1 hRv2
  fsteps_straight; apply wp_call_of_spec; apply hMul
  dsimp only [vals, Arg.val, brepI64MulEqI128Spec]
  intro rc hrc hiff
  rcases hrc with rfl | rfl
  · fguard; fsteps_straight
    exact hRej fun hM => absurd (hiff.mpr (by
      rw [hDu1.1, hDv2.1, hDv1.1, hDu2.1]; exact (hGeom hM).2.2.2.2.2.2.1)) (by decide)
  · fguard
    have hCol : uvCollinearInt p0.u.toInt p0.v.toInt p1.u.toInt p1.v.toInt
        p2.u.toInt p2.v.toInt := by
      have hmul := hiff.mp rfl
      rwa [hDu1.1, hDv2.1, hDv1.1, hDu2.1] at hmul
    have hFwdIff := uvForwardMono_iff_xor_of_collinear hCol hDu1.1 hDv1.1 hDu2.1 hDv2.1
    dsimp only [p0, p1, p2] at hFwdIff
    have hAccept : uvForwardMonoInt p0.u.toInt p0.v.toInt p1.u.toInt p1.v.toInt
        p2.u.toInt p2.v.toInt → Q (1#64, ()) m := fun hfwd =>
      hQ 1#64 (Or.inr rfl)
        ⟨fun _ => ⟨he1Lt, he2Lt, hE2Ne, hPr2Eq, hLpEq, hVtEq, hFlEq, hFlMask,
           hv0Lt, hv1Lt, hv2Lt, hRu0, hRv0, hRu1, hRv1, hRu2, hRv2, hCol, hfwd⟩,
         fun _ => rfl⟩
        (fun _ => ⟨he1Lt, he2Lt, hv0Lt, hv1Lt, hv2Lt,
          uvCollinear_forward_implies_strictBetween hCol hfwd⟩)
    fguard_split hdu1Ne hdu1Eq
    · rw [ite_eq_left hdu1Ne] at hFwdIff
      fguard_ok (fun hdu2Eq => hRej fun hM =>
        (hFwdIff.mp (hGeom hM).2.2.2.2.2.2.2).1 hdu2Eq) => hdu2Ne
      fguard_split hxor0 hxorNe
      · fsteps_straight; exact hAccept (hFwdIff.mpr ⟨hdu2Ne, hxor0⟩)
      · fsteps_straight; exact hRej fun hM => hxorNe (hFwdIff.mp (hGeom hM).2.2.2.2.2.2.2).2
    · rw [ite_eq_right fun h => h hdu1Eq] at hFwdIff
      fguard_ok (fun hdv1Eq => hRej fun hM =>
        (hFwdIff.mp (hGeom hM).2.2.2.2.2.2.2).1 hdv1Eq) => hdv1Ne
      fguard_ok (fun hdv2Eq => hRej fun hM =>
        (hFwdIff.mp (hGeom hM).2.2.2.2.2.2.2).2.1 hdv2Eq) => hdv2Ne
      fguard_split hxor0 hxorNe
      · fsteps_straight; exact hAccept (hFwdIff.mpr ⟨hdv1Ne, hdv2Ne, hxor0⟩)
      · fsteps_straight; exact hRej fun hM => hxorNe (hFwdIff.mp (hGeom hM).2.2.2.2.2.2.2).2.2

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
    · exact Or.inr ⟨Nat.lt_succ_of_lt hb, hbL, hbs, h1, h2, h3, h4⟩
  · intro heq j hj hjL
    by_cases hje : j = i
    · subst hje; exact hSkip
    · exact hNone heq j (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hje) hjL
  · intro hne j hj hjL hjs h1 h2 h3
    by_cases hje : j = i
    · subst hje; exact absurd ⟨h1, h2, h3⟩ hSkip
    · exact hMin hne j (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hje) hjL hjs h1 h2 h3
  · intro hne ht
    obtain ⟨j, hj, hjL, hjs, h1, h2, h3, h4, h5⟩ := hTie hne ht
    exact ⟨j, Nat.lt_succ_of_lt hj, hjL, hjs, h1, h2, h3, h4, h5⟩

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
    · exact h0 hz j (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hje) hjL
  · intro h1eq
    obtain ⟨⟨j0, hj0, hj0L, hj0s, ha, hb, hc, hd⟩, hall⟩ := h1 h1eq
    refine ⟨⟨j0, Nat.lt_succ_of_lt hj0, hj0L, hj0s, ha, hb, hc, hd⟩,
      fun j hj hjL hjs h1' h2' h3' => ?_⟩
    by_cases hje : j = i
    · subst hje; exact absurd ⟨h1', h2', h3'⟩ hSkip
    · exact hall j (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hje) hjL hjs h1' h2' h3'

private theorem cwOutInv_hit {hes : List UvHalfEdgeModel} {sks : List (BitVec 64)}
    {lp mv ho mok : BitVec 64} {i : BitVec 64} {hiL : i.toNat < hes.length}
    {hiS : i.toNat < sks.length} (hOut : CwOutInv hes sks lp mv i.toNat ho mok)
    (hAct : (hes[i.toNat]'hiL).isActive) (hLp : (hes[i.toNat]'hiL).loopId = lp.toNat)
    (hVf : (hes[i.toNat]'hiL).vFrom = mv.toNat)
    (hBetter : ho = 0#64 ∨ (ho ≠ 0#64 ∧ sks[i.toNat]'hiS < mok)) :
    CwOutInv hes sks lp mv (i.toNat + 1) 1#64 (sks[i.toNat]'hiS) := by
  refine ⟨Or.inr rfl, fun hc => absurd hc (by decide), fun _ =>
    ⟨⟨i.toNat, Nat.lt_succ_self _, hiL, hiS, hAct, hLp, hVf, rfl⟩,
     fun j hj hjL hjs ha hb hc => ?_⟩⟩
  by_cases hje : j = i.toNat
  · subst hje; exact BitVec.le_refl _
  · have hjLt := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hje
    rcases hBetter with hho0 | ⟨hne, hlt⟩
    · exact absurd ⟨ha, hb, hc⟩ (hOut.2.1 hho0 j hjLt hjL)
    · have hho1 : ho = 1#64 := hOut.1.resolve_left hne
      exact BitVec.le_trans (BitVec.le_of_lt hlt) ((hOut.2.2 hho1).2 j hjLt hjL hjs ha hb hc)

private theorem cwOutInv_keep {hes : List UvHalfEdgeModel} {sks : List (BitVec 64)}
    {lp mv ho mok : BitVec 64} {i : BitVec 64} {hiS : i.toNat < sks.length}
    (hOut : CwOutInv hes sks lp mv i.toNat ho mok) (hne : ho ≠ 0#64)
    (hge : mok ≤ sks[i.toNat]'hiS) :
    CwOutInv hes sks lp mv (i.toNat + 1) ho mok := by
  have hho1 : ho = 1#64 := hOut.1.resolve_left hne
  refine ⟨hOut.1, fun hc => absurd (hho1.symm.trans hc) (by decide), fun _ => ?_⟩
  obtain ⟨⟨j0, hj0, hj0L, hj0s, ha0, hb0, hc0, hd0⟩, hall⟩ := hOut.2.2 hho1
  refine ⟨⟨j0, Nat.lt_succ_of_lt hj0, hj0L, hj0s, ha0, hb0, hc0, hd0⟩,
    fun j hj hjL hjs ha hb hc => ?_⟩
  by_cases hje : j = i.toNat
  · subst hje; exact hge
  · exact hall j (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hje) hjL hjs ha hb hc

private theorem cwEnterInv_newBest {hes : List UvHalfEdgeModel} {sks : List (BitVec 64)}
    {nHe lp mv be bk tie i : BitVec 64} {hiL : i.toNat < hes.length} {hiS : i.toNat < sks.length}
    (hEnt : CwEnterInv hes sks nHe lp mv i.toNat be bk tie) (hiNeN : i ≠ nHe)
    (hAct : (hes[i.toNat]'hiL).isActive) (hLp : (hes[i.toNat]'hiL).loopId = lp.toNat)
    (hVt : (hes[i.toNat]'hiL).vTo = mv.toNat)
    (hBetter : be = nHe ∨ (be ≠ nHe ∧ sks[i.toNat]'hiS < bk)) :
    CwEnterInv hes sks nHe lp mv (i.toNat + 1) i (sks[i.toNat]'hiS) 0#64 := by
  refine ⟨Or.inr ⟨Nat.lt_succ_self _, hiL, hiS, hAct, hLp, hVt, rfl⟩,
    fun hc => absurd hc hiNeN, ?_, fun _ ht => absurd rfl ht⟩
  intro _ j hj hjL hjs ha hb hc
  by_cases hje : j = i.toNat
  · subst hje; exact ⟨BitVec.le_refl _, fun _ hne => absurd rfl hne⟩
  · have hjLt := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hje
    rcases hBetter with hbeEq | ⟨hbeNe, hlt⟩
    · exact absurd ⟨ha, hb, hc⟩ (hEnt.2.1 hbeEq j hjLt hjL)
    · have hle := (hEnt.2.2.1 hbeNe j hjLt hjL hjs ha hb hc).1
      have hltj : sks[i.toNat]'hiS < sks[j]'hjs :=
        BitVec.lt_def.mpr (Nat.lt_of_lt_of_le (BitVec.lt_def.mp hlt) (BitVec.le_def.mp hle))
      exact ⟨BitVec.le_of_lt hltj, fun _ _ => hltj⟩

private theorem cwEnterInv_tie {hes : List UvHalfEdgeModel} {sks : List (BitVec 64)}
    {nHe lp mv be bk tie i : BitVec 64} {hiL : i.toNat < hes.length} {hiS : i.toNat < sks.length}
    (hEnt : CwEnterInv hes sks nHe lp mv i.toNat be bk tie) (hbeNe : be ≠ nHe)
    (hAct : (hes[i.toNat]'hiL).isActive) (hLp : (hes[i.toNat]'hiL).loopId = lp.toNat)
    (hVt : (hes[i.toNat]'hiL).vTo = mv.toNat) (hskEq : sks[i.toNat]'hiS = bk) :
    CwEnterInv hes sks nHe lp mv (i.toNat + 1) be bk 1#64 := by
  rcases hEnt.1 with hEq | ⟨hb, hbL, hbs, hba, hbl, hbv, hbk⟩
  · exact absurd hEq hbeNe
  · refine ⟨Or.inr ⟨Nat.lt_succ_of_lt hb, hbL, hbs, hba, hbl, hbv, hbk⟩,
      fun hc => absurd hc hbeNe, ?_, fun _ _ =>
        ⟨i.toNat, Nat.lt_succ_self _, hiL, hiS, Nat.ne_of_gt hb, hAct, hLp, hVt, hskEq⟩⟩
    intro _ j hj hjL hjs ha hb' hc
    by_cases hje : j = i.toNat
    · subst hje; exact ⟨hskEq ▸ BitVec.le_refl _, fun h0 => absurd h0 (by decide)⟩
    · exact ⟨(hEnt.2.2.1 hbeNe j (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hje)
        hjL hjs ha hb' hc).1, fun h0 => absurd h0 (by decide)⟩

private theorem cwEnterInv_gt {hes : List UvHalfEdgeModel} {sks : List (BitVec 64)}
    {nHe lp mv be bk tie i : BitVec 64} {hiS : i.toNat < sks.length}
    (hEnt : CwEnterInv hes sks nHe lp mv i.toNat be bk tie) (hbeNe : be ≠ nHe)
    (hgt : bk < sks[i.toNat]'hiS) :
    CwEnterInv hes sks nHe lp mv (i.toNat + 1) be bk tie := by
  rcases hEnt.1 with hEq | ⟨hb, hbL, hbs, hba, hbl, hbv, hbk⟩
  · exact absurd hEq hbeNe
  · refine ⟨Or.inr ⟨Nat.lt_succ_of_lt hb, hbL, hbs, hba, hbl, hbv, hbk⟩,
      fun hc => absurd hc hbeNe, ?_, fun _ ht => ?_⟩
    · intro _ j hj hjL hjs ha hb' hc
      by_cases hje : j = i.toNat
      · subst hje; exact ⟨BitVec.le_of_lt hgt, fun _ _ => hgt⟩
      · exact hEnt.2.2.1 hbeNe j (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hje) hjL hjs ha hb' hc
    · obtain ⟨j, hj, hjL, hjs, h1, h2, h3, h4, h5⟩ := hEnt.2.2.2 hbeNe ht
      exact ⟨j, Nat.lt_succ_of_lt hj, hjL, hjs, h1, h2, h3, h4, h5⟩

private theorem cwProbe_none_of_tie {hes : List UvHalfEdgeModel} {sks : List (BitVec 64)}
    {nHe lp mv be bk tie : BitVec 64}
    (hEnt : CwEnterInv hes sks nHe lp mv hes.length be bk tie)
    (hbeNe : be ≠ nHe) (htNe : tie ≠ 0#64) :
    ¬ ∃ e, UvCwHoleProbeValid hes sks lp.toNat mv.toNat e := by
  rcases hEnt.1 with hEq | ⟨_, hbL, hbs, hba, hbl, hbv, hbk⟩
  · exact absurd hEq hbeNe
  · obtain ⟨j, _, hjL, hjs, hjNe, hja, hjl, hjv, hjk⟩ := hEnt.2.2.2 hbeNe htNe
    rintro ⟨e, heL, hesS, hact, hlp, hvt, _, hmin⟩
    have hle := BitVec.le_def.mp (hEnt.2.2.1 hbeNe e heL heL hesS hact hlp hvt).1
    by_cases heB : e = be.toNat
    · have hlt := BitVec.lt_def.mp (hmin j hjL hjs (heB ▸ hjNe) ⟨hja, hjl, Or.inl hjv⟩)
      rw [hjk] at hlt; exact Nat.not_lt.mpr hle hlt
    · have hlt := BitVec.lt_def.mp (hmin be.toNat hbL hbs (Ne.symm heB) ⟨hba, hbl, Or.inl hbv⟩)
      rw [← hbk] at hlt; exact Nat.not_lt.mpr hle hlt

private theorem cwProbe_none_of_out {hes : List UvHalfEdgeModel} {sks : List (BitVec 64)}
    {nHe lp mv be bk tie ho mok : BitVec 64}
    (hEnt : CwEnterInv hes sks nHe lp mv hes.length be bk tie)
    (hOut : CwOutInv hes sks lp mv hes.length ho mok)
    (hbeNe : be ≠ nHe) (hhoNe : ho ≠ 0#64) (hge : mok ≤ bk) :
    ¬ ∃ e, UvCwHoleProbeValid hes sks lp.toNat mv.toNat e := by
  have hho1 : ho = 1#64 := hOut.1.resolve_left hhoNe
  obtain ⟨⟨jo, _, hjoL, hjos, ha, hl, hf, hkey⟩, _⟩ := hOut.2.2 hho1
  rintro ⟨e, heL, hesS, hact, hlp, hvt, hvfNe, hmin⟩
  have hle := BitVec.le_def.mp (hEnt.2.2.1 hbeNe e heL heL hesS hact hlp hvt).1
  have hne : jo ≠ e := fun heq => hvfNe (heq ▸ hf)
  have hlt := BitVec.lt_def.mp (hmin jo hjoL hjos hne ⟨ha, hl, Or.inr hf⟩)
  rw [← hkey] at hlt
  exact Nat.not_lt.mpr (Nat.le_trans (BitVec.le_def.mp hge) hle) hlt

private theorem cwProbe_finish_ok {hes : List UvHalfEdgeModel} {sks : List (BitVec 64)}
    {nHe lp mv be bk tie ho mok : BitVec 64}
    (hEnt : CwEnterInv hes sks nHe lp mv hes.length be bk tie)
    (hOut : CwOutInv hes sks lp mv hes.length ho mok)
    (hbeNe : be ≠ nHe) (ht0 : tie = 0#64) (hOutOk : ho = 0#64 ∨ bk < mok) :
    be.toNat < hes.length ∧ UvCwHoleProbeValid hes sks lp.toNat mv.toNat be.toNat := by
  rcases hEnt.1 with hEq | ⟨_, hbL, hbs, hba, hbl, hbv, hbk⟩
  · exact absurd hEq hbeNe
  · have hOutLt : ∀ (j : Nat) (hjL : j < hes.length) (hjs : j < sks.length),
        (hes[j]'hjL).isActive → (hes[j]'hjL).loopId = lp.toNat →
        (hes[j]'hjL).vFrom = mv.toNat → bk < sks[j]'hjs := by
      intro j hjL hjs ha hl hf
      rcases hOutOk with hho0 | hlt
      · exact absurd ⟨ha, hl, hf⟩ (hOut.2.1 hho0 j hjL hjL)
      · rcases hOut.1 with h0 | h1
        · exact absurd ⟨ha, hl, hf⟩ (hOut.2.1 h0 j hjL hjL)
        · exact BitVec.lt_def.mpr (Nat.lt_of_lt_of_le (BitVec.lt_def.mp hlt)
            (BitVec.le_def.mp ((hOut.2.2 h1).2 j hjL hjL hjs ha hl hf)))
    have hVfNe : (hes[be.toNat]'hbL).vFrom ≠ mv.toNat := fun hf => by
      have hlt := hOutLt be.toNat hbL hbs hba hbl hf
      rw [hbk] at hlt; exact Nat.lt_irrefl _ (BitVec.lt_def.mp hlt)
    refine ⟨hbL, hbL, hbs, hba, hbl, hbv, hVfNe, fun j hjL hjs hjNe ⟨hja, hjl, hinc⟩ => ?_⟩
    rw [← hbk]
    rcases hinc with hvt | hvf
    · exact (hEnt.2.2.1 hbeNe j hjL hjL hjs hja hjl hvt).2 ht0 hjNe
    · exact hOutLt j hjL hjs hja hjl hvf

public theorem brep_uv_cw_hole_probe_edge_wp (Γ : Env) :
    ∀ xs m Q X, brepUvCwHoleProbeEdgeSpec xs m Q X →
      Func.wp Γ brep_uv_cw_hole_probe_edge.body xs m Q X := by
  dsimp [brep_uv_cw_hole_probe_edge]
  rintro ⟨hesPtr, slabPtr, nHe, targetLoop, minVert, ⟨⟩⟩ m Q X
    ⟨hes, slabKeys, R, hLenH, hLenS, hLen56, hm, hQ⟩
  have hmH : (UvHalfEdgeArrayAt hesPtr hes ⋆ (array64 slabPtr slabKeys ⋆ R)) m := by fperm hm
  have hmS : (array64 slabPtr slabKeys ⋆ (UvHalfEdgeArrayAt hesPtr hes ⋆ R)) m := by fperm hm
  have hRetNone : (¬ ∃ e, UvCwHoleProbeValid hes slabKeys targetLoop.toNat minVert.toNat e) →
      Q (nHe, ()) m := fun hNone =>
    hQ nHe (Nat.le_of_eq hLenH.symm) (fun hlt => absurd (hLenH ▸ hlt) (Nat.lt_irrefl _))
      (fun _ => hNone)
  unfold Func.wp brep_uv_cw_hole_probe_edge_body
  fsteps_straight
  floop_inv
    (inv := fun (bestE, bestKey, tie, hasOut, minOutKey, i, ()) ml =>
      ml = m ∧ i.toNat ≤ hes.length ∧
      CwEnterInv hes slabKeys nHe targetLoop minVert i.toNat bestE bestKey tie ∧
      CwOutInv hes slabKeys targetLoop minVert i.toNat hasOut minOutKey)
    (μ := fun (_, _, _, _, _, i, ()) => hes.length - i.toNat)
  · fjump
    refine ⟨rfl, Nat.zero_le _, ?_, ?_⟩
    · exact ⟨Or.inl rfl, fun _ _ hj _ => absurd hj (Nat.not_lt_zero _),
        fun hne => absurd rfl hne, fun hne => absurd rfl hne⟩
    · exact ⟨Or.inl rfl, fun _ _ hj _ => absurd hj (Nat.not_lt_zero _),
        fun h1 => absurd h1 (by decide)⟩
  · rename_i ih hiLe hEnt hOut
    fguard_split hiLtN hiGeN
    · have hiLt : i.toNat < hes.length := hLenH.symm ▸ hiLtN
      have hiS : i.toNat < slabKeys.length := hLenS.symm ▸ hiLtN
      have hi1 : (i + 1).toNat = i.toNat + 1 :=
        bv64_add1_toNat (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hiLt)
          (Nat.lt_trans hLen56 (by decide)))
      rcases uvHalfEdgeArrayAt_loads2 hmH i hiLt with
        ⟨hVf32, hVt32, _, _, _, hLp32, _, hLdVf, hLdVt, _, _, _, hLdLp, hLdFl, _⟩
      have hLdSk : loadVal m i64 (slabPtr + i * 8#64) = some (slabKeys[i.toNat]'hiS) := by
        rw [bv64_mul_stride slabPtr i 8]; exact loadVal_array64 hiS hmS
      let h := hes[i.toNat]'hiLt
      let sk := slabKeys[i.toNat]'hiS
      fsteps_straight
      apply wp_join_group (ts := [i64, i64, i64, i64, i64])
        (P := fun (be, bk, t, ho, mok, ()) ml =>
          ml = m ∧
          CwEnterInv hes slabKeys nHe targetLoop minVert (i.toNat + 1) be bk t ∧
          CwOutInv hes slabKeys targetLoop minVert (i.toNat + 1) ho mok)
      · rintro _J ⟨be, bk, t, ho, mok, ⟨⟩⟩ ml ⟨rfl, hE1, hO1⟩
        dsimp only [Blocks.get]; fsteps_straight
        apply ih
        · dsimp only; rw [hi1]; exact Nat.sub_lt_sub_left hiLt (Nat.lt_succ_self _)
        · dsimp only; rw [hi1]; exact ⟨rfl, Nat.succ_le_of_lt hiLt, hE1, hO1⟩
      · intro Jout hJout
        fsteps_straight; apply wp_load32_uv2 hLdFl
        fguard_split hAct hAct0
        · fsteps_straight; apply wp_load32_uv2 hLdLp
          fguard_split hLpBv hLpNeBv
          · have hLpEq : h.loopId = targetLoop.toNat :=
              (bv32_zext64_eq_iff2 hLp32 targetLoop).mp hLpBv
            fsteps_straight; apply wp_load64_uv2 hLdSk; fsteps_straight
            apply wp_join_group (ts := [i64, i64, i64])
              (P := fun (be, bk, t, ()) ml =>
                ml = m ∧ CwEnterInv hes slabKeys nHe targetLoop minVert (i.toNat + 1) be bk t)
            · rintro _Jin ⟨be, bk, t, ⟨⟩⟩ ml ⟨rfl, hE1⟩
              dsimp only [Blocks.get]
              refine wp_unroll_group fun _ _ => ?_
              fsteps_straight; apply wp_load32_uv2 hLdVf
              fguard_split hVfBv hVfNeBv
              · have hVfEq : h.vFrom = minVert.toNat :=
                  (bv32_zext64_eq_iff2 hVf32 minVert).mp hVfBv
                fguard_split hho0 hhoNe
                · fsteps_straight; apply hJout
                  exact ⟨rfl, hE1, cwOutInv_hit hOut hAct hLpEq hVfEq (Or.inl hho0)⟩
                · fguard_split hlt hge
                  · fsteps_straight; apply hJout
                    exact ⟨rfl, hE1,
                      cwOutInv_hit hOut hAct hLpEq hVfEq (Or.inr ⟨hhoNe, BitVec.lt_def.mpr hlt⟩)⟩
                  · fsteps_straight; apply hJout
                    exact ⟨rfl, hE1, cwOutInv_keep hOut hhoNe (BitVec.le_def.mpr hge)⟩
              · fsteps_straight; apply hJout
                have hVfNe : h.vFrom ≠ minVert.toNat := fun heq =>
                  hVfNeBv ((bv32_zext64_eq_iff2 hVf32 minVert).mpr heq)
                exact ⟨rfl, hE1, cwOutInv_skip hOut fun ⟨_, _, hf⟩ => hVfNe hf⟩
            · intro Jin hJin
              fsteps_straight; apply wp_load32_uv2 hLdVt
              fguard_split hVtBv hVtNeBv
              · have hVtEq : h.vTo = minVert.toNat :=
                  (bv32_zext64_eq_iff2 hVt32 minVert).mp hVtBv
                have hiNeN : i ≠ nHe := fun heq => Nat.ne_of_lt hiLtN (congrArg BitVec.toNat heq)
                fguard_split hbeEq hbeNe
                · fsteps_straight
                  exact hJin _ m ⟨rfl,
                    cwEnterInv_newBest hEnt hiNeN hAct hLpEq hVtEq (Or.inl hbeEq)⟩
                · fguard_split hlt hge
                  · fsteps_straight
                    exact hJin _ m ⟨rfl, cwEnterInv_newBest hEnt hiNeN hAct hLpEq hVtEq
                      (Or.inr ⟨hbeNe, BitVec.lt_def.mpr hlt⟩)⟩
                  · fguard_split hskEq hskNe
                    · fsteps_straight
                      exact hJin _ m ⟨rfl, cwEnterInv_tie hEnt hbeNe hAct hLpEq hVtEq hskEq⟩
                    · fsteps_straight
                      have hgt : bestKey < sk := BitVec.lt_def.mpr
                        (Nat.lt_of_le_of_ne hge fun heq => hskNe (BitVec.eq_of_toNat_eq heq.symm))
                      exact hJin _ m ⟨rfl, cwEnterInv_gt hEnt hbeNe hgt⟩
              · fsteps_straight
                have hVtNe : h.vTo ≠ minVert.toNat := fun heq =>
                  hVtNeBv ((bv32_zext64_eq_iff2 hVt32 minVert).mpr heq)
                exact hJin _ m ⟨rfl, cwEnterInv_skip hEnt fun ⟨_, _, ht⟩ => hVtNe ht⟩
          · fsteps_straight
            have hLpNe : h.loopId ≠ targetLoop.toNat := fun heq =>
              hLpNeBv ((bv32_zext64_eq_iff2 hLp32 targetLoop).mpr heq)
            exact hJout _ m ⟨rfl, cwEnterInv_skip hEnt fun ⟨_, hl, _⟩ => hLpNe hl,
              cwOutInv_skip hOut fun ⟨_, hl, _⟩ => hLpNe hl⟩
        · fsteps_straight
          exact hJout _ m ⟨rfl, cwEnterInv_skip hEnt fun ⟨ha, _, _⟩ => ha hAct0,
            cwOutInv_skip hOut fun ⟨ha, _, _⟩ => ha hAct0⟩
    · have hiEq : i.toNat = hes.length := Nat.le_antisymm hiLe (hLenH ▸ hiGeN)
      rw [hiEq] at hEnt hOut
      fguard_ok (fun hbeEq => hRetNone fun ⟨e, heL, _, hact, hlp, hvt, _⟩ =>
        hEnt.2.1 hbeEq e heL heL ⟨hact, hlp, hvt⟩) => hbeNe
      fguard_ok (fun htNe => hRetNone (cwProbe_none_of_tie hEnt hbeNe htNe)) => ht0
      have hRetBest : hasOut = 0#64 ∨ bestKey < minOutKey → Q (bestE, ()) m := fun hOk => by
        obtain ⟨hbL, hVal⟩ := cwProbe_finish_ok hEnt hOut hbeNe ht0 hOk
        exact hQ bestE (Nat.le_of_lt hbL) (fun _ => hVal) (fun h => absurd h (Nat.ne_of_lt hbL))
      fguard_split hhoNe hho0
      · fguard_ok (fun hge =>
          hRetNone (cwProbe_none_of_out hEnt hOut hbeNe hhoNe (BitVec.le_def.mpr hge))) => hlt
        fsteps_straight; exact hRetBest (Or.inr (BitVec.lt_def.mpr hlt))
      · fsteps_straight; exact hRetBest (Or.inl hho0)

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
  refine ⟨Nat.succ_le_of_lt hiLt, hSumNxt, hSumLe, hAllNew,
    Or.inr rfl, fun hc => absurd hc (by decide), ?_,
    Nat.le_succ_of_le hNInv.2.2.2.2.2.2.2.1, ?_, ?_⟩
  · intro _
    refine ⟨Nat.lt_succ_self _, hiLt, hOr1, hEncEq, fun j hj hjL hne =>
      hNInv.2.2.2.2.2.1 hoc0 j (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hne) hjL⟩
  · intro hh0 j hj hjL
    by_cases hje : j = i.toNat
    · subst hje; exact hOr1
    · exact hNInv.2.2.2.2.2.2.2.2.1 hh0 j (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hje) hjL
  · intro hhne
    obtain ⟨hLt, ⟨jh, hjh, hjhL, hjhO⟩, hallH⟩ := hNInv.2.2.2.2.2.2.2.2.2 hhne
    refine ⟨hLt, ⟨jh, Nat.lt_succ_of_lt hjh, hjhL, hjhO⟩, fun j hj hjL hcw => ?_⟩
    by_cases hje : j = i.toNat
    · subst hje; rw [hOr1] at hcw; exact absurd hcw (by decide)
    · exact hallH j (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hje) hjL hcw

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
  refine ⟨Nat.succ_le_of_lt hiLt, hSumNxt, hSumLe, hAllNew,
    hNInv.2.2.2.2.1, ?_, ?_, hhc1.symm ▸ Nat.succ_le_succ (Nat.zero_le _),
    fun hc => by rw [hhc0] at hc; exact absurd hc (by decide), ?_⟩
  · intro hoc0 j hj hjL
    by_cases hje : j = i.toNat
    · subst hje; exact hOr0
    · exact hNInv.2.2.2.2.2.1 hoc0 j (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hje) hjL
  · intro hoc1
    obtain ⟨ho, hoL, hor, hoe, hall⟩ := hNInv.2.2.2.2.2.2.1 hoc1
    refine ⟨Nat.lt_succ_of_lt ho, hoL, hor, hoe, fun j hj hjL hne => ?_⟩
    by_cases hje : j = i.toNat
    · subst hje; exact hOr0
    · exact hall j (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hje) hjL hne
  · intro _
    refine ⟨by change (BitVec.zeroExtend 64 _).toNat < loops.length; rw [hEncK]; exact hEncLt,
      ⟨i.toNat, Nat.lt_succ_self _, hiLt, hOr0⟩, fun j hj hjL hcw => ?_⟩
    by_cases hje : j = i.toNat
    · subst hje
      exact ⟨by change (loops[i.toNat]'hiLt).enclosingLoop = (BitVec.zeroExtend 64 _).toNat
                exact hEncK.symm, hEncNe⟩
    · have hccw := hNInv.2.2.2.2.2.2.2.2.1 hhc0 j
        (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hje) hjL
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
  have hhc1 : (holeCnt + 1#64).toNat = holeCnt.toNat + 1 :=
    bv64_add1_toNat (Nat.lt_of_le_of_lt
      (Nat.succ_le_succ (Nat.le_trans hhcLe (Nat.le_trans (Nat.le_of_lt hiLt) hLenLe)))
      (by decide))
  have hhc1Ne : holeCnt + 1#64 ≠ 0#64 := fun hc => by
    have := congrArg BitVec.toNat hc
    rw [hhc1] at this; exact Nat.succ_ne_zero _ this
  obtain ⟨hLt, ⟨jh, hjh, hjhL, hjhO⟩, hallH⟩ := hNInv.2.2.2.2.2.2.2.2.2 hhcNe
  refine ⟨Nat.succ_le_of_lt hiLt, hSumNxt, hSumLe, hAllNew,
    hNInv.2.2.2.2.1, ?_, ?_, hhc1.symm ▸ Nat.succ_le_succ hhcLe, fun hc => absurd hc hhc1Ne, ?_⟩
  · intro hoc0 j hj hjL
    by_cases hje : j = i.toNat
    · subst hje; exact hOr0
    · exact hNInv.2.2.2.2.2.1 hoc0 j (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hje) hjL
  · intro hoc1
    obtain ⟨ho, hoL, hor, hoe, hall⟩ := hNInv.2.2.2.2.2.2.1 hoc1
    refine ⟨Nat.lt_succ_of_lt ho, hoL, hor, hoe, fun j hj hjL hne => ?_⟩
    by_cases hje : j = i.toNat
    · subst hje; exact hOr0
    · exact hall j (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hje) hjL hne
  · intro _
    refine ⟨hLt, ⟨jh, Nat.lt_succ_of_lt hjh, hjhL, hjhO⟩, fun j hj hjL hcw => ?_⟩
    by_cases hje : j = i.toNat
    · subst hje; exact ⟨hEncEq, hEncNe⟩
    · exact hallH j (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hje) hjL hcw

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
  obtain ⟨_, hoL, hor, hoe, hallO⟩ := hNInv.2.2.2.2.2.2.1 hoc1
  refine ⟨hNeNil, hLenLe, hHeLe, hsumEq,
    fun j hj => hNInv.2.2.2.1 j hj hj, outerIdx.toNat, hoL, hor, hoe, fun j hj hne => ?_⟩
  have hcw := hallO j hj hj hne
  rcases hHoles with hhc0 | ⟨hhcNe, hEncEq⟩
  · have hccw := hNInv.2.2.2.2.2.2.2.2.1 hhc0 j hj hj
    rw [hccw] at hcw; exact absurd hcw (by decide)
  · obtain ⟨_, _, hallH⟩ := hNInv.2.2.2.2.2.2.2.2.2 hhcNe
    have henc := (hallH j hj hj hcw).1
    rw [hEncEq] at henc; exact ⟨hcw, henc⟩

private theorem faceNesting_outer_enc_eq {loops : List UvLoopDescModel} {fid fcnt i : Nat}
    (hi : i < loops.length) (hOr1 : (loops[i]'hi).orient = 1)
    (hV : FaceNestingValid loops fid fcnt) : (loops[i]'hi).enclosingLoop = i := by
  rcases hV.2.2.2.2.2 with ⟨oi, hoi, hoiO, hoiE, _⟩
  have heq := faceNestingValid_unique_outer hV hi hoi hOr1 hoiO
  subst heq; exact hoiE

private theorem faceNesting_hole_enc_eq {loops : List UvLoopDescModel} {fid fcnt i : Nat}
    (hi : i < loops.length) (hOr0 : (loops[i]'hi).orient = 0)
    (hV : FaceNestingValid loops fid fcnt) :
    ∃ (oi : Nat) (_ : oi < loops.length),
      (loops[oi]'(by assumption)).orient = 1 ∧ (loops[i]'hi).enclosingLoop = oi ∧ i ≠ oi := by
  rcases hV.2.2.2.2.2 with ⟨oi, hoi, hoiO, _, hall⟩
  have hne : i ≠ oi := fun h => by subst h; rw [hOr0] at hoiO; exact absurd hoiO (by decide)
  exact ⟨oi, hoi, hoiO, (hall i hi hne).2, hne⟩

public theorem brep_uv_check_face_nesting_wp (Γ : Env) :
    ∀ xs m Q X, brepUvCheckFaceNestingSpec xs m Q X →
      Func.wp Γ brep_uv_check_face_nesting.body xs m Q X := by
  dsimp [brep_uv_check_face_nesting]
  rintro ⟨loopsPtr, nLoops, faceId, faceHeCnt, ⟨⟩⟩ m Q X ⟨loops, R, hLen, hLen56, hm, hQ⟩
  have hFail : ¬ FaceNestingValid loops faceId.toNat faceHeCnt.toNat → Q (6#64, ()) m := fun h =>
    hQ 6#64 (Or.inr rfl) ⟨fun hc => absurd hc (by decide), fun hV => absurd hV h⟩
  have hOk : FaceNestingValid loops faceId.toNat faceHeCnt.toNat → Q (1#64, ()) m := fun h =>
    hQ 1#64 (Or.inl rfl) ⟨fun _ => h, fun _ => rfl⟩
  unfold Func.wp brep_uv_check_face_nesting_body
  fguard_ok (fun h0 => hFail fun hV =>
    hV.1 (List.eq_nil_of_length_eq_zero (by rw [hLen, h0]; rfl))) => hnLoopsNe
  fguard_ok (fun hgt => hFail fun hV => Nat.not_lt.mpr (hLen ▸ hV.2.1) hgt) => hnLoopsLe
  fguard_ok (fun hgt => hFail fun hV => Nat.not_lt.mpr hV.2.2.1 hgt) => hHeLe
  have hNeNil : loops ≠ [] := fun hnil =>
    hnLoopsNe (BitVec.eq_of_toNat_eq (by rw [← hLen, hnil]; rfl))
  have hLenLe : loops.length ≤ 0x0FFFFFFF := hLen.symm ▸ hnLoopsLe
  fsteps_straight
  floop_inv
    (inv := fun (outerCnt, outerIdx, holeCnt, holeEnc, sumHe, i, ()) ml =>
      ml = m ∧ NestInv loops faceId.toNat faceHeCnt.toNat i.toNat
        outerCnt outerIdx holeCnt holeEnc sumHe)
    (μ := fun (_, _, _, _, _, i, ()) => loops.length - i.toNat)
  · fjump
    refine ⟨rfl, Nat.zero_le _, by simp [uvLoopEdgeSum], Nat.zero_le _,
      fun _ hj _ => absurd hj (Nat.not_lt_zero _),
      Or.inl rfl, fun _ _ hj _ => absurd hj (Nat.not_lt_zero _),
      fun h1 => absurd h1 (by decide), Nat.zero_le _,
      fun _ _ hj _ => absurd hj (Nat.not_lt_zero _), fun hne => absurd rfl hne⟩
  · rename_i ih hNInv
    fguard_split hiLtN hiGeN
    · have hiLt : i.toNat < loops.length := hLen.symm ▸ hiLtN
      have hi1 : (i + 1).toNat = i.toNat + 1 :=
        bv64_add1_toNat (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hiLt)
          (Nat.lt_trans hLen56 (by decide)))
      rcases uvLoopDescArrayAt_loads hm i hiLt with
        ⟨hFid32, hOr32, hEnc32, hFhe32, hEcnt32, _, _,
         hLdFid, hLdOr, hLdEnc, hLdFhe, hLdEcnt, hLdFl⟩
      let l := loops[i.toNat]'hiLt
      fsteps_straight; apply wp_load32_uv2 hLdFid
      fguard_ok (fun hne => hFail fun hV =>
        hne ((bv32_zext64_eq_iff2 hFid32 faceId).mpr (hV.2.2.2.2.1 i.toNat hiLt).1)) => hFidBv
      have hFidEq : l.faceId = faceId.toNat := (bv32_zext64_eq_iff2 hFid32 faceId).mp hFidBv
      fsteps_straight; apply wp_load32_uv2 hLdOr
      fsteps_straight; apply wp_load32_uv2 hLdEnc
      fsteps_straight; apply wp_load32_uv2 hLdFhe
      fsteps_straight; apply wp_load32_uv2 hLdEcnt
      fsteps_straight; apply wp_load32_uv2 hLdFl
      fguard_ok (fun hlt => hFail fun hV => by
        have hlt' := zext32_lt hEcnt32 hlt
        have hge := (hV.2.2.2.2.1 i.toNat hiLt).2.1
        unfold UvLoopDescModel.minEdges at hge; split at hge
        · exact Nat.not_lt.mpr hge hlt'
        · exact Nat.not_lt.mpr (Nat.le_of_succ_le hge) hlt') => hEcntGe2Bv
      have hEcntGe2 : 2 ≤ l.edgeCnt := le_zext32 hEcnt32 hEcntGe2Bv
      fsteps_straight
      refine FC.Ext.wp_join0_same (l.edgeCnt ≥ l.minEdges) ?_ ?_; rotate_left
      · intro _ hJmin
        fguard_split hFl0 hFlNe
        · fguard_ok (fun hlt3 => hFail fun hV => by
            have hlt3' := zext32_lt hEcnt32 hlt3
            have hge := (hV.2.2.2.2.1 i.toNat hiLt).2.1
            unfold UvLoopDescModel.minEdges at hge
            simp only [uvLoopCurvedFlag, hFl0, ne_eq, not_true_eq_false, ↓reduceIte] at hge
            exact Nat.not_lt.mpr hge hlt3') => hGe3Bv
          fsteps_straight
          exact hJmin (by
            unfold UvLoopDescModel.minEdges uvLoopCurvedFlag; dsimp only [l]
            rw [ite_eq_right fun h => h hFl0]
            exact le_zext32 hEcnt32 hGe3Bv)
        · fsteps_straight
          exact hJmin (by
            unfold UvLoopDescModel.minEdges uvLoopCurvedFlag; dsimp only [l]
            rw [ite_eq_left hFlNe]; exact hEcntGe2)
      intro _ hMinOk
      fguard_ok (fun hne => hFail fun hV =>
        hne ((bv32_zext64_eq_iff2 hFhe32 sumHe).mpr
          ((hV.2.2.2.2.1 i.toNat hiLt).2.2.trans hNInv.2.1.symm))) => hFheBv
      have hSub : (faceHeCnt - sumHe).toNat = faceHeCnt.toNat - sumHe.toNat :=
        BitVec.toNat_sub_of_le (BitVec.le_def.mpr hNInv.2.2.1)
      fguard_ok (fun hgt => hFail fun hV => by
        have hgt' := lt_zext32 hEcnt32 (hSub ▸ hgt)
        have hle := uvLoopEdgeSum_take_le loops (i.toNat + 1)
        rw [uvLoopEdgeSum_take_succ loops i.toNat hiLt, hV.2.2.2.1, ← hNInv.2.1] at hle
        exact Nat.not_lt.mpr (Nat.le_sub_of_add_le' hle) hgt') => hEcntLeRemBv
      have hFheEq : l.firstHe = uvLoopEdgeSum (loops.take i.toNat) := by
        rw [(bv32_zext64_eq_iff2 hFhe32 sumHe).mp hFheBv, hNInv.2.1]
      have hEcntLeRem : l.edgeCnt ≤ faceHeCnt.toNat - sumHe.toNat :=
        hSub ▸ zext32_le hEcnt32 hEcntLeRemBv
      have hSumLe0 : sumHe.toNat + l.edgeCnt ≤ faceHeCnt.toNat :=
        Nat.add_comm _ _ ▸ Nat.add_le_of_le_sub hNInv.2.2.1 hEcntLeRem
      have hSumLt64 : sumHe.toNat + l.edgeCnt < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.le_trans hSumLe0 hHeLe) (by decide)
      have hSumNxt :
          (sumHe + BitVec.zeroExtend 64 (BitVec.ofNat 32 l.edgeCnt)).toNat =
            uvLoopEdgeSum (loops.take (i.toNat + 1)) := by
        rw [BitVec.toNat_add, bv32_zext64_toNat_uv2 _ hEcnt32, Nat.mod_eq_of_lt hSumLt64,
            hNInv.2.1, uvLoopEdgeSum_take_succ loops i.toNat hiLt]
      have hSumLe :
          (sumHe + BitVec.zeroExtend 64 (BitVec.ofNat 32 l.edgeCnt)).toNat ≤ faceHeCnt.toNat := by
        rw [BitVec.toNat_add, bv32_zext64_toNat_uv2 _ hEcnt32, Nat.mod_eq_of_lt hSumLt64]
        exact hSumLe0
      have hAllNew : ∀ (j : Nat) (_ : j < i.toNat + 1) (hjL : j < loops.length),
          let lj := loops[j]'hjL
          lj.faceId = faceId.toNat ∧ lj.edgeCnt ≥ lj.minEdges ∧
          lj.firstHe = uvLoopEdgeSum (loops.take j) := by
        intro j hj hjL
        by_cases hje : j = i.toNat
        · subst hje; exact ⟨hFidEq, hMinOk, hFheEq⟩
        · exact hNInv.2.2.2.1 j (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hje) hjL
      fsteps_straight
      apply wp_join_group (ts := [i64, i64, i64, i64])
        (P := fun (oc, oi, hc, he, ()) ml =>
          ml = m ∧ NestInv loops faceId.toNat faceHeCnt.toNat (i.toNat + 1)
            oc oi hc he (sumHe + BitVec.zeroExtend 64 (BitVec.ofNat 32 l.edgeCnt)))
      · rintro _J ⟨oc, oi, hc, he, ⟨⟩⟩ ml ⟨rfl, hN1⟩
        dsimp only [Blocks.get]; fsteps_straight
        apply ih
        · dsimp only; rw [hi1]; exact Nat.sub_lt_sub_left hiLt (Nat.lt_succ_self _)
        · dsimp only; rw [hi1]; exact ⟨rfl, hN1⟩
      · intro Jst hJst
        fguard_split hOr1Bv hOrNe1Bv
        · have hOr1 : l.orient = 1 := (bv32_zext64_eq_iff2 hOr32 1#64).mp hOr1Bv
          fguard_ok (fun hocNe => hFail fun hV => by
            obtain ⟨ho, hoL, hor, _⟩ := hNInv.2.2.2.2.2.2.1 (hNInv.2.2.2.2.1.resolve_left hocNe)
            exact Nat.ne_of_lt ho (faceNestingValid_unique_outer hV hoL hiLt hor hOr1)) => hoc0
          fguard_ok (fun hne => hFail fun hV =>
            hne ((bv32_zext64_eq_iff2 hEnc32 i).mpr
              (faceNesting_outer_enc_eq hiLt hOr1 hV))) => hEncBv
          fsteps_straight
          exact hJst _ m ⟨rfl, nestInv_step_outer hNInv hSumNxt hSumLe hAllNew
            hoc0 hOr1 ((bv32_zext64_eq_iff2 hEnc32 i).mp hEncBv)⟩
        · fguard_ok (fun hOrNe0Bv => hFail fun hV => by
            rcases hV.2.2.2.2.2 with ⟨oi, hoi, hoiO, _, hallH⟩
            by_cases hio : i.toNat = oi
            · subst hio; exact hOrNe1Bv ((bv32_zext64_eq_iff2 hOr32 1#64).mpr hoiO)
            · exact hOrNe0Bv
                ((bv32_zext64_eq_iff2 hOr32 0#64).mpr (hallH i.toNat hiLt hio).1)) => hOr0Bv
          have hOr0 : l.orient = 0 := (bv32_zext64_eq_iff2 hOr32 0#64).mp hOr0Bv
          fguard_ok (fun hge => hFail fun hV => by
            obtain ⟨_, hoi, _, henc, _⟩ := faceNesting_hole_enc_eq hiLt hOr0 hV
            exact Nat.not_lt.mpr (le_zext32 hEnc32 hge) (hLen ▸ henc ▸ hoi)) => hEncLtN
          fguard_ok (fun heq => hFail fun hV => by
            obtain ⟨_, _, _, henc, hne⟩ := faceNesting_hole_enc_eq hiLt hOr0 hV
            exact hne (((bv32_zext64_eq_iff2 hEnc32 i).mp heq).symm.trans henc)) => hEncNeBv
          have hEncLt : l.enclosingLoop < loops.length := hLen.symm ▸ zext32_lt hEnc32 hEncLtN
          have hEncNe : l.enclosingLoop ≠ i.toNat := fun h =>
            hEncNeBv ((bv32_zext64_eq_iff2 hEnc32 i).mpr h)
          fguard_split hhc0 hhcNe
          · fsteps_straight
            exact hJst _ m ⟨rfl, nestInv_step_first_hole hNInv hSumNxt hSumLe hAllNew
              hhc0 hOr0 hEnc32 hEncLt hEncNe⟩
          · fguard_ok (fun hne => hFail fun hV => by
              obtain ⟨_, ⟨jh, hjh, hjhL, hjhO⟩, hallH⟩ := hNInv.2.2.2.2.2.2.2.2.2 hhcNe
              obtain ⟨oi, hoi, hoiO, hencI, _⟩ := faceNesting_hole_enc_eq hiLt hOr0 hV
              obtain ⟨oi', hoi', hoiO', hencJ, _⟩ := faceNesting_hole_enc_eq hjhL hjhO hV
              have hEqOi := faceNestingValid_unique_outer hV hoi hoi' hoiO hoiO'
              have hEqEnc := (hallH jh hjh hjhL hjhO).1
              exact hne ((bv32_zext64_eq_iff2 hEnc32 holeEnc).mpr
                (hencI.trans (hEqOi.trans (hencJ.symm.trans hEqEnc))))) => hEncEqBv
            fsteps_straight
            exact hJst _ m ⟨rfl, nestInv_step_next_hole hNInv hLenLe hSumNxt hSumLe hAllNew
              hhcNe hOr0 ((bv32_zext64_eq_iff2 hEnc32 holeEnc).mp hEncEqBv) hEncNe⟩
    · have hiEq : i.toNat = loops.length := Nat.le_antisymm hNInv.1 (hLen ▸ hiGeN)
      rw [hiEq] at hNInv
      fguard_ok (fun hocNe => hFail fun hV => by
        have hoc0 : outerCnt = 0#64 := hNInv.2.2.2.2.1.resolve_right hocNe
        rcases hV.2.2.2.2.2 with ⟨oi, hoi, hoiO, _⟩
        have hcw := hNInv.2.2.2.2.2.1 hoc0 oi hoi hoi
        rw [hoiO] at hcw; exact absurd hcw (by decide)) => hoc1
      fguard_ok (fun hne => hFail fun hV =>
        hne (BitVec.eq_of_toNat_eq (by rw [hNInv.2.1, List.take_length, hV.2.2.2.1]))) => hsumEq
      fguard_split hhcNe hhc0
      · fguard_ok (fun hEncNe => hFail fun hV => by
          obtain ⟨_, hoL, hor, _⟩ := hNInv.2.2.2.2.2.2.1 hoc1
          obtain ⟨_, ⟨jh, hjh, hjhL, hjhO⟩, hallH⟩ := hNInv.2.2.2.2.2.2.2.2.2 hhcNe
          obtain ⟨oi, hoi, hoiO, hencJ, _⟩ := faceNesting_hole_enc_eq hjhL hjhO hV
          have hEqOi := faceNestingValid_unique_outer hV hoL hoi hor hoiO
          exact hEncNe (BitVec.eq_of_toNat_eq
            ((hallH jh hjh hjhL hjhO).1.symm.trans (hencJ.trans hEqOi.symm)))) => hEncEq
        fsteps_straight
        exact hOk (nestInv_finish_ok hNInv hNeNil hLenLe hHeLe hoc1 hsumEq (Or.inr ⟨hhcNe, hEncEq⟩))
      · fsteps_straight
        exact hOk (nestInv_finish_ok hNInv hNeNil hLenLe hHeLe hoc1 hsumEq (Or.inl hhc0))

#assert_std3 brep_uv_check_face_nesting_wp

/-! ## 8. `brep_coplanar_faces_mergeable_wp` (`8`) -/

private theorem coplanar_he1 {f1 f2 : CoplanarFaceDescModel} {hes : List UvHalfEdgeModel} {e1 : Nat}
    (hM : CoplanarFacesMergeable f1 f2 hes e1) : e1 < hes.length :=
  hM.2.2.2.2.2.2.2.2.2.2.2.elim fun h _ => h

private theorem coplanar_he2 {f1 f2 : CoplanarFaceDescModel} {hes : List UvHalfEdgeModel} {e1 : Nat}
    (he1 : e1 < hes.length) (hM : CoplanarFacesMergeable f1 f2 hes e1) :
    (hes[e1]'he1).twin < hes.length :=
  hM.2.2.2.2.2.2.2.2.2.2.2.elim fun _ h2 => h2.elim fun h _ => h

private theorem coplanar_body {f1 f2 : CoplanarFaceDescModel} {hes : List UvHalfEdgeModel}
    {e1 : Nat} (he1 : e1 < hes.length) (he2 : (hes[e1]'he1).twin < hes.length)
    (hM : CoplanarFacesMergeable f1 f2 hes e1) :
    let h1 := hes[e1]'he1
    let h2 := hes[h1.twin]'he2
    h1.twin ≠ e1 ∧ h2.twin = e1 ∧ h2.vFrom = h1.vTo ∧ h2.vTo = h1.vFrom ∧
    h1.isActive ∧ h2.isActive ∧ ¬ h1.isPole ∧ ¬ h2.isPole ∧
    f1.heFirst + f1.heCnt ≤ hes.length ∧ f2.heFirst + f2.heCnt ≤ hes.length ∧
    f1.heFirst ≤ e1 ∧ e1 < f1.heFirst + f1.heCnt ∧
    f2.heFirst ≤ h1.twin ∧ h1.twin < f2.heFirst + f2.heCnt ∧
    (f1.heFirst + f1.heCnt ≤ f2.heFirst ∨ f2.heFirst + f2.heCnt ≤ f1.heFirst) :=
  hM.2.2.2.2.2.2.2.2.2.2.2.elim fun _ h2 => h2.elim fun _ b => b

private theorem coplanar_range_fail {s c n : Nat} {nBv : BitVec 64}
    (hs32 : s < 2 ^ 32) (hc32 : c < 2 ^ 32) (hn : n = nBv.toNat)
    (hsLe : (BitVec.zeroExtend 64 (BitVec.ofNat 32 s)).toNat ≤ nBv.toNat)
    (hgt : (nBv - BitVec.zeroExtend 64 (BitVec.ofNat 32 s)).toNat <
      (BitVec.zeroExtend 64 (BitVec.ofNat 32 c)).toNat) : ¬ (s + c ≤ n) := by
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hsLe), bv32_zext64_toNat_uv2 s hs32,
      bv32_zext64_toNat_uv2 c hc32, ← hn] at hgt
  exact fun h => Nat.not_lt.mpr (Nat.le_sub_of_add_le' h) hgt

private theorem coplanar_range_ok {s c n : Nat} {nBv : BitVec 64}
    (hs32 : s < 2 ^ 32) (hc32 : c < 2 ^ 32) (hn : n = nBv.toNat)
    (hsLe : (BitVec.zeroExtend 64 (BitVec.ofNat 32 s)).toNat ≤ nBv.toNat)
    (hle : (BitVec.zeroExtend 64 (BitVec.ofNat 32 c)).toNat ≤
      (nBv - BitVec.zeroExtend 64 (BitVec.ofNat 32 s)).toNat) : s + c ≤ n := by
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hsLe), bv32_zext64_toNat_uv2 s hs32,
      bv32_zext64_toNat_uv2 c hc32, ← hn] at hle
  exact Nat.add_comm _ _ ▸ Nat.add_le_of_le_sub (hn.symm ▸ zext32_le hs32 hsLe) hle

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
  have hRej : ¬ CoplanarFacesMergeable f1 f2 hes e1.toNat → Q (0#64, ()) m := fun h =>
    hQ 0#64 (Or.inl rfl) (canMerge_reject_iff h)
  unfold Func.wp brep_coplanar_faces_mergeable_body
  apply wp_load32_uv2 hLdKp1
  fguard_ok (fun h => hRej fun hM =>
    h ((bv32_ofNat_eq_iff2 hKp1_32 (by decide)).mpr hM.1)) => hKp1Bv
  have hKp1 : f1.kept = 1 := (bv32_ofNat_eq_iff2 hKp1_32 (by decide)).mp hKp1Bv
  fsteps_straight; apply wp_load32_uv2 hLdKp2
  fguard_ok (fun h => hRej fun hM =>
    h ((bv32_ofNat_eq_iff2 hKp2_32 (by decide)).mpr hM.2.1)) => hKp2Bv
  have hKp2 : f2.kept = 1 := (bv32_ofNat_eq_iff2 hKp2_32 (by decide)).mp hKp2Bv
  fsteps_straight; apply wp_load32_uv2 hLdK1
  fguard_ok (fun h => hRej fun hM =>
    h ((bv32_ofNat_eq_iff2 hK1_32 (by decide)).mpr hM.2.2.1)) => hK1Bv
  have hK1 : f1.surfKind = surfKindPlane := (bv32_ofNat_eq_iff2 hK1_32 (by decide)).mp hK1Bv
  fsteps_straight; apply wp_load32_uv2 hLdK2
  fguard_ok (fun h => hRej fun hM =>
    h ((bv32_ofNat_eq_iff2 hK2_32 (by decide)).mpr hM.2.2.2.1)) => hK2Bv
  have hK2 : f2.surfKind = surfKindPlane := (bv32_ofNat_eq_iff2 hK2_32 (by decide)).mp hK2Bv
  fsteps_straight; apply wp_load32_uv2 hLdS1; fsteps_straight; apply wp_load32_uv2 hLdS2
  fguard_ok (fun h => hRej fun hM =>
    h ((bv32_ofNat_eq_iff2 hS1_32 hS2_32).mpr hM.2.2.2.2.1)) => hSidBv
  have hSidEq : f1.surfId = f2.surfId := (bv32_ofNat_eq_iff2 hS1_32 hS2_32).mp hSidBv
  fsteps_straight; apply wp_load32_uv2 hLdO1
  fguard_ok (fun h => hRej fun hM => Nat.not_lt.mpr hM.2.2.2.2.2.1 (lt_bv32 hO1_32 h)) => hO1LeBv
  have hO1Le : f1.orientBit ≤ 1 := bv32_le hO1_32 hO1LeBv
  fsteps_straight; apply wp_load32_uv2 hLdO2
  fguard_ok (fun h => hRej fun hM =>
    h ((bv32_ofNat_eq_iff2 hO1_32 hO2_32).mpr hM.2.2.2.2.2.2.1)) => hOBv
  have hOEq : f1.orientBit = f2.orientBit := (bv32_ofNat_eq_iff2 hO1_32 hO2_32).mp hOBv
  fsteps_straight; apply wp_load32_uv2 hLdSh1
  fguard_ok (fun h => hRej fun hM =>
    Nat.not_lt.mpr hM.2.2.2.2.2.2.2.1 (lt_bv32 hSh1_32 h)) => hSh1LeBv
  have hSh1Le : f1.originShell ≤ 1 := bv32_le hSh1_32 hSh1LeBv
  fsteps_straight; apply wp_load32_uv2 hLdSh2
  fguard_ok (fun h => hRej fun hM =>
    h ((bv32_ofNat_eq_iff2 hSh1_32 hSh2_32).mpr hM.2.2.2.2.2.2.2.2.1)) => hShBv
  have hShEq : f1.originShell = f2.originShell := (bv32_ofNat_eq_iff2 hSh1_32 hSh2_32).mp hShBv
  fsteps_straight; apply wp_load32_uv2 hLdCl1
  fguard_ok (fun h => hRej fun hM =>
    Nat.not_lt.mpr hM.2.2.2.2.2.2.2.2.2.1 (lt_bv32 hCl1_32 h)) => hCl1LeBv
  have hCl1Le : f1.originClass ≤ 3 := bv32_le hCl1_32 hCl1LeBv
  fsteps_straight; apply wp_load32_uv2 hLdCl2
  fguard_ok (fun h => hRej fun hM =>
    h ((bv32_ofNat_eq_iff2 hCl1_32 hCl2_32).mpr hM.2.2.2.2.2.2.2.2.2.2.1)) => hClBv
  have hClEq : f1.originClass = f2.originClass := (bv32_ofNat_eq_iff2 hCl1_32 hCl2_32).mp hClBv
  fguard_ok (fun h => hRej fun hM => Nat.not_lt.mpr h (hLen ▸ coplanar_he1 hM)) => he1LtN
  have he1Lt : e1.toNat < hes.length := hLen.symm ▸ he1LtN
  rcases uvHalfEdgeArrayAt_loads2 hmH e1 he1Lt with
    ⟨hVf1_32, hVt1_32, hTw1_32, _, _, _, _, hLdVf1, hLdVt1, hLdTw1, _, _, _, hLdFl1, _⟩
  let h1 := hes[e1.toNat]'he1Lt
  fsteps_straight; apply wp_load32_uv2 hLdTw1
  fguard_ok (fun h => hRej fun hM =>
    Nat.not_lt.mpr (le_zext32 hTw1_32 h) (hLen ▸ coplanar_he2 he1Lt hM)) => he2LtN
  have he2Lt : h1.twin < hes.length := hLen.symm ▸ zext32_lt hTw1_32 he2LtN
  let hBody := fun (hM : CoplanarFacesMergeable f1 f2 hes e1.toNat) =>
    coplanar_body he1Lt he2Lt hM
  fguard_ok (fun h => hRej fun hM =>
    (hBody hM).1 ((bv32_zext64_eq_iff2 hTw1_32 e1).mp h)) => hTwNeBv
  have hTwNe : h1.twin ≠ e1.toNat := fun heq => hTwNeBv ((bv32_zext64_eq_iff2 hTw1_32 e1).mpr heq)
  let e2K : BitVec 64 := BitVec.zeroExtend 64 (BitVec.ofNat 32 h1.twin)
  rcases uvHalfEdgeArrayAt_loads_at hmH e2K (bv32_zext64_toNat_uv2 _ hTw1_32) he2Lt with
    ⟨hVf2_32, hVt2_32, hTw2_32, _, _, _, _, hLdVf2, hLdVt2, hLdTw2, _, _, _, hLdFl2, _⟩
  let h2 := hes[h1.twin]'he2Lt
  fsteps_straight; apply wp_load32_uv2 hLdTw2
  fguard_ok (fun h => hRej fun hM =>
    h ((bv32_zext64_eq_iff2 hTw2_32 e1).mpr (hBody hM).2.1)) => hTw2Bv
  have hTwInv : h2.twin = e1.toNat := (bv32_zext64_eq_iff2 hTw2_32 e1).mp hTw2Bv
  fsteps_straight; apply wp_load32_uv2 hLdVf2; fsteps_straight; apply wp_load32_uv2 hLdVt1
  fguard_ok (fun h => hRej fun hM =>
    h ((bv32_ofNat_eq_iff2 hVf2_32 hVt1_32).mpr (hBody hM).2.2.1)) => hVfBv
  have hVfEq : h2.vFrom = h1.vTo := (bv32_ofNat_eq_iff2 hVf2_32 hVt1_32).mp hVfBv
  fsteps_straight; apply wp_load32_uv2 hLdVt2; fsteps_straight; apply wp_load32_uv2 hLdVf1
  fguard_ok (fun h => hRej fun hM =>
    h ((bv32_ofNat_eq_iff2 hVt2_32 hVf1_32).mpr (hBody hM).2.2.2.1)) => hVtBv
  have hVtEq : h2.vTo = h1.vFrom := (bv32_ofNat_eq_iff2 hVt2_32 hVf1_32).mp hVtBv
  fsteps_straight; apply wp_load32_uv2 hLdFl1; fsteps_straight; apply wp_load32_uv2 hLdFl2
  fguard_ok (fun h => hRej fun hM => (hBody hM).2.2.2.2.1 h) => hA1
  fguard_ok (fun h => hRej fun hM => (hBody hM).2.2.2.2.2.1 h) => hA2
  fguard_ok (fun h => hRej fun hM => (hBody hM).2.2.2.2.2.2.1 h) => hNP1Bv
  fguard_ok (fun h => hRej fun hM => (hBody hM).2.2.2.2.2.2.2.1 h) => hNP2Bv
  have hNP1 : ¬ h1.isPole := fun hp => hp hNP1Bv
  have hNP2 : ¬ h2.isPole := fun hp => hp hNP2Bv
  fsteps_straight; apply wp_load32_uv2 hLdHf1
  fsteps_straight; apply wp_load32_uv2 hLdHc1
  fsteps_straight; apply wp_load32_uv2 hLdHf2
  fsteps_straight; apply wp_load32_uv2 hLdHc2
  fguard_ok (fun h => hRej fun hM =>
    Nat.not_lt.mpr (hLen ▸ Nat.le_trans (Nat.le_add_right _ _)
      (hBody hM).2.2.2.2.2.2.2.2.1) (lt_zext32 hHf1_32 h)) => hs1Le
  fguard_ok (fun h => hRej fun hM =>
    coplanar_range_fail hHf1_32 hHc1_32 hLen hs1Le h (hBody hM).2.2.2.2.2.2.2.2.1) => hc1Le
  fguard_ok (fun h => hRej fun hM =>
    Nat.not_lt.mpr (hLen ▸ Nat.le_trans (Nat.le_add_right _ _)
      (hBody hM).2.2.2.2.2.2.2.2.2.1) (lt_zext32 hHf2_32 h)) => hs2Le
  fguard_ok (fun h => hRej fun hM =>
    coplanar_range_fail hHf2_32 hHc2_32 hLen hs2Le h (hBody hM).2.2.2.2.2.2.2.2.2.1) => hc2Le
  have hUb1 := coplanar_range_ok hHf1_32 hHc1_32 hLen hs1Le hc1Le
  have hUb2 := coplanar_range_ok hHf2_32 hHc2_32 hLen hs2Le hc2Le
  fguard_ok (fun h => hRej fun hM =>
    Nat.not_le.mpr (lt_zext32 hHf1_32 h) (hBody hM).2.2.2.2.2.2.2.2.2.2.1) => hs1E1Bv
  fguard_ok (fun h => hRej fun hM =>
    Nat.not_lt.mpr (zext32_add_toNat hHf1_32 hHc1_32 ▸ h)
      (hBody hM).2.2.2.2.2.2.2.2.2.2.2.1) => he1B1Bv
  fguard_ok (fun h => hRej fun hM =>
    Nat.not_le.mpr (bv32_zext64_toNat_uv2 _ hTw1_32 ▸ bv32_zext64_toNat_uv2 _ hHf2_32 ▸ h)
      (hBody hM).2.2.2.2.2.2.2.2.2.2.2.2.1) => hs2E2Bv
  fguard_ok (fun h => hRej fun hM =>
    Nat.not_lt.mpr (zext32_add_toNat hHf2_32 hHc2_32 ▸ bv32_zext64_toNat_uv2 _ hTw1_32 ▸ h)
      (hBody hM).2.2.2.2.2.2.2.2.2.2.2.2.2.1) => he2B2Bv
  have hs1E1 : f1.heFirst ≤ e1.toNat := zext32_le hHf1_32 hs1E1Bv
  have he1B1 : e1.toNat < f1.heFirst + f1.heCnt := zext32_add_toNat hHf1_32 hHc1_32 ▸ he1B1Bv
  have hs2E2 : f2.heFirst ≤ h1.twin :=
    bv32_zext64_toNat_uv2 _ hTw1_32 ▸ bv32_zext64_toNat_uv2 _ hHf2_32 ▸ hs2E2Bv
  have he2B2 : h1.twin < f2.heFirst + f2.heCnt :=
    zext32_add_toNat hHf2_32 hHc2_32 ▸ bv32_zext64_toNat_uv2 _ hTw1_32 ▸ he2B2Bv
  have hAcc : f1.heFirst + f1.heCnt ≤ f2.heFirst ∨ f2.heFirst + f2.heCnt ≤ f1.heFirst →
      Q (1#64, ()) m := fun hdj =>
    hQ 1#64 (Or.inr rfl) ⟨fun _ => ⟨hKp1, hKp2, hK1, hK2, hSidEq, hO1Le, hOEq, hSh1Le, hShEq,
      hCl1Le, hClEq, he1Lt, he2Lt, hTwNe, hTwInv, hVfEq, hVtEq, hA1, hA2, hNP1, hNP2,
      hUb1, hUb2, hs1E1, he1B1, hs2E2, he2B2, hdj⟩, fun _ => rfl⟩
  fguard_split hdj1 hnd1
  · fsteps_straight
    exact hAcc (Or.inl (zext32_add_toNat hHf1_32 hHc1_32 ▸ bv32_zext64_toNat_uv2 _ hHf2_32 ▸ hdj1))
  · fguard_split hdj2 hnd2
    · fsteps_straight
      exact hAcc (Or.inr
        (zext32_add_toNat hHf2_32 hHc2_32 ▸ bv32_zext64_toNat_uv2 _ hHf1_32 ▸ hdj2))
    · fsteps_straight
      exact hRej fun hM => by
        rcases (hBody hM).2.2.2.2.2.2.2.2.2.2.2.2.2.2 with h | h
        · exact Nat.not_le.mpr
            (zext32_add_toNat hHf1_32 hHc1_32 ▸ bv32_zext64_toNat_uv2 _ hHf2_32 ▸ hnd1) h
        · exact Nat.not_le.mpr
            (zext32_add_toNat hHf2_32 hHc2_32 ▸ bv32_zext64_toNat_uv2 _ hHf1_32 ▸ hnd2) h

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
