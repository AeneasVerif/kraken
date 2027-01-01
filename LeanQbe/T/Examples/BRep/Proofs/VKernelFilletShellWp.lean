/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelFillet
public import LeanQbe.T.Examples.BRep.Spec.VKernelFillet
public import LeanQbe.T.Examples.BRep.Proofs.VKernelFilletMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelFilletCoreWp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2.10 Shell & Rounded-Box WP Proofs (`10`–`15`) (`VKernelFilletShellWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`) WP proofs for functions `10`–`15`:
10. `vkFillet_check_shell_watertight_wp`
11. `vkFillet_write_he_wp`
12. `vkFillet_emit_rbox_verts_wp`
13. `vkFillet_emit_rbox_surfs_wp`
14. `vkFillet_emit_rbox_topo_wp`
15. `vkFillet_produce_rounded_box_wp`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.VKernelFillet
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC

/-! ## 1. Reusable Separation-Logic Array, Slot-Split, & BitVec Helpers -/

public theorem vkFillet_bv64_step_left (s k : Nat) :
    BitVec.ofNat 64 s + BitVec.ofNat 64 (s * k) = BitVec.ofNat 64 (s * (k + 1)) := by
  rw [← BitVec.ofNat_add, Nat.add_comm, ← Nat.mul_succ]

public theorem vkFillet_bv64_step_right (s k : Nat) :
    BitVec.ofNat 64 (s * k) + BitVec.ofNat 64 s = BitVec.ofNat 64 (s * (k + 1)) := by
  rw [← BitVec.ofNat_add, ← Nat.mul_succ]

public theorem vkFillet_bv64_mul_stride (s : Nat) (base i : BitVec 64) :
    base + i * BitVec.ofNat 64 s = base + BitVec.ofNat 64 (s * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mul_comm,
    Nat.mod_mul_mod]

public theorem vkFillet_bv64_shl_stride (sh : Nat) (base i : BitVec 64) (hsh : sh < 64) :
    base + (i <<< BitVec.ofNat 64 sh) = base + BitVec.ofNat 64 (2 ^ sh * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  change (i <<< (BitVec.ofNat 64 sh).toNat).toNat = _
  rw [BitVec.toNat_shiftLeft, vkFillet_bv64_ofNat_toNat (Nat.lt_trans hsh (by decide)),
    BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mul_comm]

public theorem vkFillet_vertArray_append {p : BitVec 64} (xs ys : List VkFilletVertModel) :
    VkFilletVertArrayAt p (xs ++ ys) =
      (VkFilletVertArrayAt p xs ⋆
        VkFilletVertArrayAt (p + BitVec.ofNat 64 (32 * xs.length)) ys) := by
  induction xs generalizing p with
  | nil =>
    funext m; simp only [List.nil_append, VkFilletVertArrayAt, List.length_nil, Nat.mul_zero,
      BitVec.add_zero]; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | cons x xs ih =>
    funext m
    have hp : p + 32#64 + BitVec.ofNat 64 (32 * xs.length) =
        p + BitVec.ofNat 64 (32 * (xs.length + 1)) := by
      rw [BitVec.add_assoc]; exact congrArg (p + ·) (vkFillet_bv64_step_left 32 xs.length)
    simp only [List.cons_append, VkFilletVertArrayAt, List.length_cons]
    rw [ih (p := p + 32#64), hp]; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem vkFillet_vertSlots_split {p : BitVec 64} (a b : Nat) :
    VkFilletVertSlots p (a + b) =
      (VkFilletVertSlots p a ⋆ VkFilletVertSlots (p + BitVec.ofNat 64 (32 * a)) b) := by
  induction a generalizing p with
  | zero =>
    funext m; simp only [Nat.zero_add, VkFilletVertSlots, Nat.mul_zero, BitVec.add_zero]
    exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | succ k ih =>
    funext m
    have hp : p + 32#64 + BitVec.ofNat 64 (32 * k) = p + BitVec.ofNat 64 (32 * (k + 1)) := by
      rw [BitVec.add_assoc]; exact congrArg (p + ·) (vkFillet_bv64_step_left 32 k)
    rw [Nat.succ_add]; simp only [VkFilletVertSlots]; rw [ih (p := p + 32#64), hp]
    exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem vkFillet_surfArray_append {p : BitVec 64} (xs ys : List VkFilletSurfModel) :
    VkFilletSurfArrayAt p (xs ++ ys) =
      (VkFilletSurfArrayAt p xs ⋆
        VkFilletSurfArrayAt (p + BitVec.ofNat 64 (128 * xs.length)) ys) := by
  induction xs generalizing p with
  | nil =>
    funext m; simp only [List.nil_append, VkFilletSurfArrayAt, List.length_nil, Nat.mul_zero,
      BitVec.add_zero]; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | cons x xs ih =>
    funext m
    have hp : p + 128#64 + BitVec.ofNat 64 (128 * xs.length) =
        p + BitVec.ofNat 64 (128 * (xs.length + 1)) := by
      rw [BitVec.add_assoc]; exact congrArg (p + ·) (vkFillet_bv64_step_left 128 xs.length)
    simp only [List.cons_append, VkFilletSurfArrayAt, List.length_cons]
    rw [ih (p := p + 128#64), hp]; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem vkFillet_surfSlots_split {p : BitVec 64} (a b : Nat) :
    VkFilletSurfSlots p (a + b) =
      (VkFilletSurfSlots p a ⋆ VkFilletSurfSlots (p + BitVec.ofNat 64 (128 * a)) b) := by
  induction a generalizing p with
  | zero =>
    funext m; simp only [Nat.zero_add, VkFilletSurfSlots, Nat.mul_zero, BitVec.add_zero]
    exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | succ k ih =>
    funext m
    have hp : p + 128#64 + BitVec.ofNat 64 (128 * k) = p + BitVec.ofNat 64 (128 * (k + 1)) := by
      rw [BitVec.add_assoc]; exact congrArg (p + ·) (vkFillet_bv64_step_left 128 k)
    rw [Nat.succ_add]; simp only [VkFilletSurfSlots]; rw [ih (p := p + 128#64), hp]
    exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem vkFillet_faceArray_append {p : BitVec 64} (xs ys : List VkFilletFaceModel) :
    VkFilletFaceArrayAt p (xs ++ ys) =
      (VkFilletFaceArrayAt p xs ⋆
        VkFilletFaceArrayAt (p + BitVec.ofNat 64 (32 * xs.length)) ys) := by
  induction xs generalizing p with
  | nil =>
    funext m; simp only [List.nil_append, VkFilletFaceArrayAt, List.length_nil, Nat.mul_zero,
      BitVec.add_zero]; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | cons x xs ih =>
    funext m
    have hp : p + 32#64 + BitVec.ofNat 64 (32 * xs.length) =
        p + BitVec.ofNat 64 (32 * (xs.length + 1)) := by
      rw [BitVec.add_assoc]; exact congrArg (p + ·) (vkFillet_bv64_step_left 32 xs.length)
    simp only [List.cons_append, VkFilletFaceArrayAt, List.length_cons]
    rw [ih (p := p + 32#64), hp]; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem vkFillet_faceSlots_split {p : BitVec 64} (a b : Nat) :
    VkFilletFaceSlots p (a + b) =
      (VkFilletFaceSlots p a ⋆ VkFilletFaceSlots (p + BitVec.ofNat 64 (32 * a)) b) := by
  induction a generalizing p with
  | zero =>
    funext m; simp only [Nat.zero_add, VkFilletFaceSlots, Nat.mul_zero, BitVec.add_zero]
    exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | succ k ih =>
    funext m
    have hp : p + 32#64 + BitVec.ofNat 64 (32 * k) = p + BitVec.ofNat 64 (32 * (k + 1)) := by
      rw [BitVec.add_assoc]; exact congrArg (p + ·) (vkFillet_bv64_step_left 32 k)
    rw [Nat.succ_add]; simp only [VkFilletFaceSlots]; rw [ih (p := p + 32#64), hp]
    exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem vkFillet_heArray_append {p : BitVec 64} (xs ys : List VkFilletHeModel) :
    VkFilletHeArrayAt p (xs ++ ys) =
      (VkFilletHeArrayAt p xs ⋆ VkFilletHeArrayAt (p + BitVec.ofNat 64 (64 * xs.length)) ys) := by
  induction xs generalizing p with
  | nil =>
    funext m; simp only [List.nil_append, VkFilletHeArrayAt, List.length_nil, Nat.mul_zero,
      BitVec.add_zero]; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | cons x xs ih =>
    funext m
    have hp : p + 64#64 + BitVec.ofNat 64 (64 * xs.length) =
        p + BitVec.ofNat 64 (64 * (xs.length + 1)) := by
      rw [BitVec.add_assoc]; exact congrArg (p + ·) (vkFillet_bv64_step_left 64 xs.length)
    simp only [List.cons_append, VkFilletHeArrayAt, List.length_cons]
    rw [ih (p := p + 64#64), hp]; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem vkFillet_heSlots_split {p : BitVec 64} (a b : Nat) :
    VkFilletHeSlots p (a + b) =
      (VkFilletHeSlots p a ⋆ VkFilletHeSlots (p + BitVec.ofNat 64 (64 * a)) b) := by
  induction a generalizing p with
  | zero =>
    funext m; simp only [Nat.zero_add, VkFilletHeSlots, Nat.mul_zero, BitVec.add_zero]
    exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | succ k ih =>
    funext m
    have hp : p + 64#64 + BitVec.ofNat 64 (64 * k) = p + BitVec.ofNat 64 (64 * (k + 1)) := by
      rw [BitVec.add_assoc]; exact congrArg (p + ·) (vkFillet_bv64_step_left 64 k)
    rw [Nat.succ_add]; simp only [VkFilletHeSlots]; rw [ih (p := p + 64#64), hp]
    exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem vkFillet_vertSlot_store {p : BitVec 64} (v : VkFilletVertModel)
    (hx : vkFilletInI64Range v.x) (hy : vkFilletInI64Range v.y)
    (hz : vkFilletInI64Range v.z) (hp : v.pad < 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkFilletVertSlot p ⋆ R) m) :
    let vs := [BitVec.ofInt 64 v.x, BitVec.ofInt 64 v.y, BitVec.ofInt 64 v.z,
      BitVec.ofNat 64 v.pad]
    vkFilletStoreSeqOk m p 0 vs ∧ (VkFilletVertAt p v ⋆ R) (vkFilletStoreSeq m p 0 vs) := by
  dsimp only
  obtain ⟨mA, mB, hu, hdj, ⟨ws, hlen, harr⟩, hB⟩ := sep_iff.mp hm
  have hmA : (array64 p ws ⋆ R) m := sep_iff.mpr ⟨mA, mB, hu, hdj, harr, hB⟩
  obtain ⟨hok, hm'⟩ := vkFillet_array64_storeSeq0 (vs := [BitVec.ofInt 64 v.x,
    BitVec.ofInt 64 v.y, BitVec.ofInt 64 v.z, BitVec.ofNat 64 v.pad]) (by simp [hlen]) hmA
  refine ⟨hok, ?_⟩
  obtain ⟨m1, m2, hu', hdj', h1, h2⟩ := sep_iff.mp hm'
  exact sep_iff.mpr ⟨m1, m2, hu', hdj', ⟨hx, hy, hz, hp, h1⟩, h2⟩

public theorem vkFillet_vertSlots_append_one {base : BitVec 64} {xs : List VkFilletVertModel}
    {rem : Nat} (hrem : 0 < rem) (v : VkFilletVertModel)
    (hx : vkFilletInI64Range v.x) (hy : vkFilletInI64Range v.y)
    (hz : vkFilletInI64Range v.z) (hp : v.pad < 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkFilletVertArrayAt base xs ⋆
      VkFilletVertSlots (base + BitVec.ofNat 64 (32 * xs.length)) rem ⋆ R) m) :
    let p := base + BitVec.ofNat 64 (32 * xs.length)
    let vs := [BitVec.ofInt 64 v.x, BitVec.ofInt 64 v.y, BitVec.ofInt 64 v.z,
      BitVec.ofNat 64 v.pad]
    vkFilletStoreSeqOk m p 0 vs ∧
    (VkFilletVertArrayAt base (xs ++ [v]) ⋆
      VkFilletVertSlots (base + BitVec.ofNat 64 (32 * (xs.length + 1))) (rem - 1) ⋆ R)
      (vkFilletStoreSeq m p 0 vs) := by
  dsimp only
  obtain ⟨k, rfl⟩ : ∃ k, rem = k + 1 := ⟨rem - 1, by omega⟩
  simp only [VkFilletVertSlots, Nat.add_sub_cancel] at hm ⊢
  obtain ⟨hok, hm'⟩ := vkFillet_vertSlot_store v hx hy hz hp
    (fperm% hm : (VkFilletVertSlot (base + BitVec.ofNat 64 (32 * xs.length)) ⋆ _) m)
  refine ⟨hok, ?_⟩
  rw [vkFillet_vertArray_append]; simp only [VkFilletVertArrayAt]
  have hptr : base + BitVec.ofNat 64 (32 * xs.length) + 32#64 =
      base + BitVec.ofNat 64 (32 * (xs.length + 1)) := by
    rw [BitVec.add_assoc]; exact congrArg (base + ·) (vkFillet_bv64_step_right 32 xs.length)
  rw [← hptr]; fperm hm'

public theorem vkFillet_surfSlot_store {p : BitVec 64} (s : VkFilletSurfModel)
    (hk : s.kind < 2 ^ 64) (hor : vkFilletInI64Range s.orient)
    (hox : vkFilletInI64Range s.ox) (hoy : vkFilletInI64Range s.oy) (hoz : vkFilletInI64Range s.oz)
    (hax : vkFilletInI64Range s.ax) (hay : vkFilletInI64Range s.ay) (haz : vkFilletInI64Range s.az)
    (hrx : vkFilletInI64Range s.rx) (hry : vkFilletInI64Range s.ry) (hrz : vkFilletInI64Range s.rz)
    (hrm : vkFilletInI64Range s.rMaj) (hrn : vkFilletInI64Range s.rMin)
    (hsl : vkFilletInI64Range s.spanLo) (hsh : vkFilletInI64Range s.spanHi)
    (htg : s.tag < 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkFilletSurfSlot p ⋆ R) m) :
    let vs :=
      [ BitVec.ofNat 64 s.kind, BitVec.ofInt 64 s.orient, BitVec.ofInt 64 s.ox
      , BitVec.ofInt 64 s.oy, BitVec.ofInt 64 s.oz, BitVec.ofInt 64 s.ax
      , BitVec.ofInt 64 s.ay, BitVec.ofInt 64 s.az, BitVec.ofInt 64 s.rx
      , BitVec.ofInt 64 s.ry, BitVec.ofInt 64 s.rz, BitVec.ofInt 64 s.rMaj
      , BitVec.ofInt 64 s.rMin, BitVec.ofInt 64 s.spanLo, BitVec.ofInt 64 s.spanHi
      , BitVec.ofNat 64 s.tag ]
    vkFilletStoreSeqOk m p 0 vs ∧ (VkFilletSurfAt p s ⋆ R) (vkFilletStoreSeq m p 0 vs) := by
  dsimp only
  obtain ⟨mA, mB, hu, hdj, ⟨ws, hlen, harr⟩, hB⟩ := sep_iff.mp hm
  have hmA : (array64 p ws ⋆ R) m := sep_iff.mpr ⟨mA, mB, hu, hdj, harr, hB⟩
  obtain ⟨hok, hm'⟩ := vkFillet_array64_storeSeq0 (vs :=
    [ BitVec.ofNat 64 s.kind, BitVec.ofInt 64 s.orient, BitVec.ofInt 64 s.ox
    , BitVec.ofInt 64 s.oy, BitVec.ofInt 64 s.oz, BitVec.ofInt 64 s.ax
    , BitVec.ofInt 64 s.ay, BitVec.ofInt 64 s.az, BitVec.ofInt 64 s.rx
    , BitVec.ofInt 64 s.ry, BitVec.ofInt 64 s.rz, BitVec.ofInt 64 s.rMaj
    , BitVec.ofInt 64 s.rMin, BitVec.ofInt 64 s.spanLo, BitVec.ofInt 64 s.spanHi
    , BitVec.ofNat 64 s.tag ]) (by simp [hlen]) hmA
  refine ⟨hok, ?_⟩
  obtain ⟨m1, m2, hu', hdj', h1, h2⟩ := sep_iff.mp hm'
  exact sep_iff.mpr ⟨m1, m2, hu', hdj',
    ⟨hk, hor, hox, hoy, hoz, hax, hay, haz, hrx, hry, hrz, hrm, hrn, hsl, hsh, htg, h1⟩, h2⟩

public theorem vkFillet_surfSlots_append_one {base : BitVec 64} {xs : List VkFilletSurfModel}
    {rem : Nat} (hrem : 0 < rem) (s : VkFilletSurfModel)
    (hk : s.kind < 2 ^ 64) (hor : vkFilletInI64Range s.orient)
    (hox : vkFilletInI64Range s.ox) (hoy : vkFilletInI64Range s.oy) (hoz : vkFilletInI64Range s.oz)
    (hax : vkFilletInI64Range s.ax) (hay : vkFilletInI64Range s.ay) (haz : vkFilletInI64Range s.az)
    (hrx : vkFilletInI64Range s.rx) (hry : vkFilletInI64Range s.ry) (hrz : vkFilletInI64Range s.rz)
    (hrm : vkFilletInI64Range s.rMaj) (hrn : vkFilletInI64Range s.rMin)
    (hsl : vkFilletInI64Range s.spanLo) (hsh : vkFilletInI64Range s.spanHi)
    (htg : s.tag < 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkFilletSurfArrayAt base xs ⋆
      VkFilletSurfSlots (base + BitVec.ofNat 64 (128 * xs.length)) rem ⋆ R) m) :
    let p := base + BitVec.ofNat 64 (128 * xs.length)
    let vs :=
      [ BitVec.ofNat 64 s.kind, BitVec.ofInt 64 s.orient, BitVec.ofInt 64 s.ox
      , BitVec.ofInt 64 s.oy, BitVec.ofInt 64 s.oz, BitVec.ofInt 64 s.ax
      , BitVec.ofInt 64 s.ay, BitVec.ofInt 64 s.az, BitVec.ofInt 64 s.rx
      , BitVec.ofInt 64 s.ry, BitVec.ofInt 64 s.rz, BitVec.ofInt 64 s.rMaj
      , BitVec.ofInt 64 s.rMin, BitVec.ofInt 64 s.spanLo, BitVec.ofInt 64 s.spanHi
      , BitVec.ofNat 64 s.tag ]
    vkFilletStoreSeqOk m p 0 vs ∧
    (VkFilletSurfArrayAt base (xs ++ [s]) ⋆
      VkFilletSurfSlots (base + BitVec.ofNat 64 (128 * (xs.length + 1))) (rem - 1) ⋆ R)
      (vkFilletStoreSeq m p 0 vs) := by
  dsimp only
  obtain ⟨k, rfl⟩ : ∃ k, rem = k + 1 := ⟨rem - 1, by omega⟩
  simp only [VkFilletSurfSlots, Nat.add_sub_cancel] at hm ⊢
  obtain ⟨hok, hm'⟩ := vkFillet_surfSlot_store s hk hor hox hoy hoz hax hay haz hrx hry hrz
    hrm hrn hsl hsh htg
    (fperm% hm : (VkFilletSurfSlot (base + BitVec.ofNat 64 (128 * xs.length)) ⋆ _) m)
  refine ⟨hok, ?_⟩
  rw [vkFillet_surfArray_append]; simp only [VkFilletSurfArrayAt]
  have hptr : base + BitVec.ofNat 64 (128 * xs.length) + 128#64 =
      base + BitVec.ofNat 64 (128 * (xs.length + 1)) := by
    rw [BitVec.add_assoc]; exact congrArg (base + ·) (vkFillet_bv64_step_right 128 xs.length)
  rw [← hptr]; fperm hm'

public theorem vkFillet_faceSlot_store {p : BitVec 64} (fc : VkFilletFaceModel)
    (h0 : fc.surfId < 2 ^ 64) (h1 : fc.firstHe < 2 ^ 64)
    (h2 : fc.nHes < 2 ^ 64) (h3 : fc.tag < 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkFilletFaceSlot p ⋆ R) m) :
    let vs := [BitVec.ofNat 64 fc.surfId, BitVec.ofNat 64 fc.firstHe,
      BitVec.ofNat 64 fc.nHes, BitVec.ofNat 64 fc.tag]
    vkFilletStoreSeqOk m p 0 vs ∧ (VkFilletFaceAt p fc ⋆ R) (vkFilletStoreSeq m p 0 vs) := by
  dsimp only
  obtain ⟨mA, mB, hu, hdj, ⟨ws, hlen, harr⟩, hB⟩ := sep_iff.mp hm
  have hmA : (array64 p ws ⋆ R) m := sep_iff.mpr ⟨mA, mB, hu, hdj, harr, hB⟩
  obtain ⟨hok, hm'⟩ := vkFillet_array64_storeSeq0 (vs := [BitVec.ofNat 64 fc.surfId,
    BitVec.ofNat 64 fc.firstHe, BitVec.ofNat 64 fc.nHes, BitVec.ofNat 64 fc.tag])
    (by simp [hlen]) hmA
  refine ⟨hok, ?_⟩
  obtain ⟨m1, m2, hu', hdj', hA', hB'⟩ := sep_iff.mp hm'
  exact sep_iff.mpr ⟨m1, m2, hu', hdj', ⟨h0, h1, h2, h3, hA'⟩, hB'⟩

public theorem vkFillet_faceSlots_append_one {base : BitVec 64} {xs : List VkFilletFaceModel}
    {rem : Nat} (hrem : 0 < rem) (fc : VkFilletFaceModel)
    (h0 : fc.surfId < 2 ^ 64) (h1 : fc.firstHe < 2 ^ 64)
    (h2 : fc.nHes < 2 ^ 64) (h3 : fc.tag < 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkFilletFaceArrayAt base xs ⋆
      VkFilletFaceSlots (base + BitVec.ofNat 64 (32 * xs.length)) rem ⋆ R) m) :
    let p := base + BitVec.ofNat 64 (32 * xs.length)
    let vs := [BitVec.ofNat 64 fc.surfId, BitVec.ofNat 64 fc.firstHe,
      BitVec.ofNat 64 fc.nHes, BitVec.ofNat 64 fc.tag]
    vkFilletStoreSeqOk m p 0 vs ∧
    (VkFilletFaceArrayAt base (xs ++ [fc]) ⋆
      VkFilletFaceSlots (base + BitVec.ofNat 64 (32 * (xs.length + 1))) (rem - 1) ⋆ R)
      (vkFilletStoreSeq m p 0 vs) := by
  dsimp only
  obtain ⟨k, rfl⟩ : ∃ k, rem = k + 1 := ⟨rem - 1, by omega⟩
  simp only [VkFilletFaceSlots, Nat.add_sub_cancel] at hm ⊢
  obtain ⟨hok, hm'⟩ := vkFillet_faceSlot_store fc h0 h1 h2 h3
    (fperm% hm : (VkFilletFaceSlot (base + BitVec.ofNat 64 (32 * xs.length)) ⋆ _) m)
  refine ⟨hok, ?_⟩
  rw [vkFillet_faceArray_append]; simp only [VkFilletFaceArrayAt]
  have hptr : base + BitVec.ofNat 64 (32 * xs.length) + 32#64 =
      base + BitVec.ofNat 64 (32 * (xs.length + 1)) := by
    rw [BitVec.add_assoc]; exact congrArg (base + ·) (vkFillet_bv64_step_right 32 xs.length)
  rw [← hptr]; fperm hm'

public theorem vkFillet_countsSlot_store {p : BitVec 64} (c : VkFilletCountsModel)
    (h0 : c.nVerts < 2 ^ 64) (h1 : c.nSurfs < 2 ^ 64) (h2 : c.nFaces < 2 ^ 64)
    (h3 : c.nEdges < 2 ^ 64) (h4 : c.nHes < 2 ^ 64) (h5 : vkFilletInI64Range c.euler)
    (h6 : c.nCyls < 2 ^ 64) (h7 : c.nSpheres < 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkFilletCountsSlot p ⋆ R) m) :
    let vs := [BitVec.ofNat 64 c.nVerts, BitVec.ofNat 64 c.nSurfs, BitVec.ofNat 64 c.nFaces,
      BitVec.ofNat 64 c.nEdges, BitVec.ofNat 64 c.nHes, BitVec.ofInt 64 c.euler,
      BitVec.ofNat 64 c.nCyls, BitVec.ofNat 64 c.nSpheres]
    vkFilletStoreSeqOk m p 0 vs ∧ (VkFilletCountsAt p c ⋆ R) (vkFilletStoreSeq m p 0 vs) := by
  dsimp only
  obtain ⟨mA, mB, hu, hdj, ⟨ws, hlen, harr⟩, hB⟩ := sep_iff.mp hm
  have hmA : (array64 p ws ⋆ R) m := sep_iff.mpr ⟨mA, mB, hu, hdj, harr, hB⟩
  obtain ⟨hok, hm'⟩ := vkFillet_array64_storeSeq0 (vs := [BitVec.ofNat 64 c.nVerts,
    BitVec.ofNat 64 c.nSurfs, BitVec.ofNat 64 c.nFaces, BitVec.ofNat 64 c.nEdges,
    BitVec.ofNat 64 c.nHes, BitVec.ofInt 64 c.euler, BitVec.ofNat 64 c.nCyls,
    BitVec.ofNat 64 c.nSpheres]) (by simp [hlen]) hmA
  refine ⟨hok, ?_⟩
  obtain ⟨m1, m2, hu', hdj', hA', hB'⟩ := sep_iff.mp hm'
  exact sep_iff.mpr ⟨m1, m2, hu', hdj', ⟨h0, h1, h2, h3, h4, h5, h6, h7, hA'⟩, hB'⟩

public theorem vkFillet_boxRoAt_frame {P R : Mem 64 → Prop} {m : Mem 64}
    {p : BitVec 64} {b : VkFilletBoxModel}
    (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → VkFilletBoxRoAt p b mR) :
    VkFilletBoxRoAt p b m := by
  obtain ⟨mP, mR, hu, hdj, hPm, hRm⟩ := sep_iff.mp hm
  have hEq : (Eq mR ⋆ P) m := by
    have h1 : (P ⋆ Eq mR) m := sep_iff.mpr ⟨mP, mR, hu, hdj, hPm, rfl⟩; fperm h1
  rcases hR mR hRm with ⟨h0, h1, h2, h3, h4, h5, h6, h7, l0, l1, l2, l3, l4, l5, l6, l7⟩
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, loadVal_frame hEq l0, loadVal_frame hEq l1,
    loadVal_frame hEq l2, loadVal_frame hEq l3, loadVal_frame hEq l4, loadVal_frame hEq l5,
    loadVal_frame hEq l6, loadVal_frame hEq l7⟩

public theorem vkFillet_shellBufsRoAt_frame {P R : Mem 64 → Prop} {m : Mem 64}
    {p vPtr sPtr fPtr hPtr : BitVec 64} {vCap sCap fCap hCap : Nat}
    (hm : (P ⋆ R) m)
    (hR : ∀ mR, R mR → VkFilletShellBufsRoAt p vPtr sPtr fPtr hPtr vCap sCap fCap hCap mR) :
    VkFilletShellBufsRoAt p vPtr sPtr fPtr hPtr vCap sCap fCap hCap m := by
  obtain ⟨mP, mR, hu, hdj, hPm, hRm⟩ := sep_iff.mp hm
  have hEq : (Eq mR ⋆ P) m := by
    have h1 : (P ⋆ Eq mR) m := sep_iff.mpr ⟨mP, mR, hu, hdj, hPm, rfl⟩; fperm h1
  rcases hR mR hRm with ⟨h0, h1, h2, h3, l0, l1, l2, l3, l4, l5, l6, l7⟩
  exact ⟨h0, h1, h2, h3, loadVal_frame hEq l0, loadVal_frame hEq l1,
    loadVal_frame hEq l2, loadVal_frame hEq l3, loadVal_frame hEq l4, loadVal_frame hEq l5,
    loadVal_frame hEq l6, loadVal_frame hEq l7⟩

public theorem vkFillet_pack32_lo {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    ((BitVec.ofNat 64 a ||| (BitVec.ofNat 64 b <<< 32#64)) &&& 0xFFFFFFFF#64).toNat = a := by
  have ha64 : a < 2 ^ 64 := Nat.lt_trans ha (by decide)
  have hb64 : b < 2 ^ 64 := Nat.lt_trans hb (by decide)
  have hsh : (BitVec.ofNat 64 b <<< 32#64).toNat = (b * 2 ^ 32) % 2 ^ 64 := by
    change (BitVec.ofNat 64 b <<< (32#64 : BitVec 64).toNat).toNat = _
    rw [BitVec.toNat_shiftLeft, vkFillet_bv64_ofNat_toNat hb64,
      show (32#64 : BitVec 64).toNat = 32 from rfl, Nat.shiftLeft_eq]
  rw [BitVec.toNat_and, BitVec.toNat_or, hsh, vkFillet_bv64_ofNat_toNat ha64,
    show (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 from by decide]
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.or_mod_two_pow]
  have hb0 : b * 2 ^ 32 % 2 ^ 64 % 2 ^ 32 = 0 := by
    have hlt : b * 2 ^ 32 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt, Nat.mul_mod_left]
  rw [hb0, Nat.or_zero, Nat.mod_eq_of_lt ha]

public theorem vkFillet_pack32_hi {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    ((BitVec.ofNat 64 a ||| (BitVec.ofNat 64 b <<< 32#64)) >>> 32#64).toNat = b := by
  have ha64 : a < 2 ^ 64 := Nat.lt_trans ha (by decide)
  have hb64 : b < 2 ^ 64 := Nat.lt_trans hb (by decide)
  have hsh : (BitVec.ofNat 64 b <<< 32#64).toNat = b * 2 ^ 32 := by
    change (BitVec.ofNat 64 b <<< (32#64 : BitVec 64).toNat).toNat = _
    rw [BitVec.toNat_shiftLeft, vkFillet_bv64_ofNat_toNat hb64,
      show (32#64 : BitVec 64).toNat = 32 from rfl, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega)]
  change ((BitVec.ofNat 64 a ||| (BitVec.ofNat 64 b <<< 32#64)) >>>
    (32#64 : BitVec 64).toNat).toNat = b
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_or, hsh, vkFillet_bv64_ofNat_toNat ha64,
    show (32#64 : BitVec 64).toNat = 32 from rfl]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_shiftRight, Nat.testBit_or, Nat.mul_comm, Nat.testBit_two_pow_mul]
  have ha0 : a.testBit (32 + i) = false := Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))
  simp [ha0]

public theorem vkFillet_call_write_he_append {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {m : Mem 64} {base : BitVec 64} {xs : List VkFilletHeModel} {rem : Nat}
    {a0 a1 a2 a3 a4 a5 : Arg Val i64} {R : Mem 64 → Prop}
    (hWriteHe : Γ.Has "brep_vkfillet_write_he" vkFilletWriteHeSpec)
    (hm : (VkFilletHeArrayAt base xs ⋆
      VkFilletHeSlots (base + BitVec.ofNat 64 (64 * xs.length)) rem ⋆ R) m)
    (hBase : a0.val = base) (hrem : 0 < rem)
    (hIdx : a1.val.toNat = xs.length) (he : VkFilletHeModel)
    (hEq : he = ⟨(a2.val &&& 0xFFFFFFFF#64).toNat, (a2.val >>> 32#64).toNat,
      (a3.val &&& 0xFFFFFFFF#64).toNat, (a3.val >>> 32#64).toNat,
      (a4.val &&& 0xFFFFFFFF#64).toNat, (a4.val >>> 32#64).toNat,
      (a5.val &&& 0xFFFFFFFF#64).toNat, (a5.val >>> 32#64).toNat⟩)
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : ∀ m', (VkFilletHeArrayAt base (xs ++ [he]) ⋆
      VkFilletHeSlots (base + BitVec.ofNat 64 (64 * (xs.length + 1))) (rem - 1) ⋆ R) m' →
      wp Γ Q X (k (1#64, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
      "brep_vkfillet_write_he" (a0, a1, a2, a3, a4, a5, ()) k) m := by
  subst hBase hEq
  obtain ⟨r', rfl⟩ : ∃ r', rem = r' + 1 := ⟨rem - 1, by omega⟩
  simp only [VkFilletHeSlots] at hm ⊢
  apply wp_call_of_spec; apply hWriteHe
  dsimp only [vals, vkFilletWriteHeSpec]
  refine ⟨VkFilletHeArrayAt a0.val xs ⋆
    VkFilletHeSlots (a0.val + BitVec.ofNat 64 (64 * xs.length) + 64#64) r' ⋆ R,
    by rw [hIdx]; fperm hm, fun m' hm' => ?_⟩
  apply hk m'
  rw [vkFillet_heArray_append]; simp only [VkFilletHeArrayAt]
  have hptr : a0.val + BitVec.ofNat 64 (64 * xs.length) + 64#64 =
      a0.val + BitVec.ofNat 64 (64 * (xs.length + 1)) := by
    rw [BitVec.add_assoc]; exact congrArg (a0.val + ·) (vkFillet_bv64_step_right 64 xs.length)
  rw [hIdx] at hm'; rw [← hptr]; fperm hm'

public theorem vkFillet_call_write_he_append_off {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {m : Mem 64} {hesPtr : BitVec 64} {off : Nat} {xs : List VkFilletHeModel} {rem : Nat}
    {a0 a1 a2 a3 a4 a5 : Arg Val i64}
    (hWriteHe : Γ.Has "brep_vkfillet_write_he" vkFilletWriteHeSpec)
    (hBase : a0.val = hesPtr) (hrem : 0 < rem)
    (hIdx : a1.val.toNat = off + xs.length) (he : VkFilletHeModel)
    (hEq : he = ⟨(a2.val &&& 0xFFFFFFFF#64).toNat, (a2.val >>> 32#64).toNat,
      (a3.val &&& 0xFFFFFFFF#64).toNat, (a3.val >>> 32#64).toNat,
      (a4.val &&& 0xFFFFFFFF#64).toNat, (a4.val >>> 32#64).toNat,
      (a5.val &&& 0xFFFFFFFF#64).toNat, (a5.val >>> 32#64).toNat⟩)
    {R : Mem 64 → Prop}
    (hm : (VkFilletHeArrayAt (hesPtr + BitVec.ofNat 64 (64 * off)) xs ⋆
      VkFilletHeSlots (hesPtr + BitVec.ofNat 64 (64 * (off + xs.length))) rem ⋆ R) m)
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : ∀ m', (VkFilletHeArrayAt (hesPtr + BitVec.ofNat 64 (64 * off)) (xs ++ [he]) ⋆
      VkFilletHeSlots (hesPtr + BitVec.ofNat 64 (64 * (off + (xs.length + 1)))) (rem - 1) ⋆ R) m' →
      wp Γ Q X (k (1#64, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
      "brep_vkfillet_write_he" (a0, a1, a2, a3, a4, a5, ()) k) m := by
  subst hBase hEq
  obtain ⟨r', rfl⟩ : ∃ r', rem = r' + 1 := ⟨rem - 1, by omega⟩
  simp only [VkFilletHeSlots] at hm ⊢
  apply wp_call_of_spec; apply hWriteHe
  dsimp only [vals, vkFilletWriteHeSpec]
  refine ⟨VkFilletHeArrayAt (a0.val + BitVec.ofNat 64 (64 * off)) xs ⋆
    VkFilletHeSlots (a0.val + BitVec.ofNat 64 (64 * (off + xs.length)) + 64#64) r' ⋆ R,
    by rw [hIdx]; fperm hm, fun m' hm' => ?_⟩
  apply hk m'
  rw [vkFillet_heArray_append]; simp only [VkFilletHeArrayAt]
  have hptr1 : a0.val + BitVec.ofNat 64 (64 * off) + BitVec.ofNat 64 (64 * xs.length) =
      a0.val + BitVec.ofNat 64 (64 * (off + xs.length)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add]
  have hptr2 : a0.val + BitVec.ofNat 64 (64 * (off + xs.length)) + 64#64 =
      a0.val + BitVec.ofNat 64 (64 * (off + (xs.length + 1))) := by
    rw [BitVec.add_assoc, show off + (xs.length + 1) = (off + xs.length) + 1 by omega]
    exact congrArg (a0.val + ·) (vkFillet_bv64_step_right 64 (off + xs.length))
  rw [hIdx] at hm'; rw [hptr1, ← hptr2]; fperm hm'

public theorem vkFillet_call_write_he_take {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {m : Mem 64} {hesPtr : BitVec 64} {off n rem : Nat} {ys : List VkFilletHeModel}
    {a0 a1 a2 a3 a4 a5 : Arg Val i64} {R : Mem 64 → Prop}
    (hWriteHe : Γ.Has "brep_vkfillet_write_he" vkFilletWriteHeSpec)
    (hm : (VkFilletHeArrayAt (hesPtr + BitVec.ofNat 64 (64 * off)) (ys.take n) ⋆
      VkFilletHeSlots (hesPtr + BitVec.ofNat 64 (64 * (off + n))) (rem + 1) ⋆ R) m)
    (hBase : a0.val = hesPtr) (hIdx : a1.val.toNat = off + n) (hLt : n < ys.length)
    (hEq : ys[n]'hLt = ⟨(a2.val &&& 0xFFFFFFFF#64).toNat, (a2.val >>> 32#64).toNat,
      (a3.val &&& 0xFFFFFFFF#64).toNat, (a3.val >>> 32#64).toNat,
      (a4.val &&& 0xFFFFFFFF#64).toNat, (a4.val >>> 32#64).toNat,
      (a5.val &&& 0xFFFFFFFF#64).toNat, (a5.val >>> 32#64).toNat⟩)
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : ∀ m', (VkFilletHeArrayAt (hesPtr + BitVec.ofNat 64 (64 * off)) (ys.take (n + 1)) ⋆
      VkFilletHeSlots (hesPtr + BitVec.ofNat 64 (64 * (off + (n + 1)))) rem ⋆ R) m' →
      wp Γ Q X (k (1#64, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
      "brep_vkfillet_write_he" (a0, a1, a2, a3, a4, a5, ()) k) m := by
  have hLen : (ys.take n).length = n := by rw [List.length_take]; omega
  have hm' : (VkFilletHeArrayAt (hesPtr + BitVec.ofNat 64 (64 * off)) (ys.take n) ⋆
      VkFilletHeSlots (hesPtr + BitVec.ofNat 64 (64 * (off + (ys.take n).length)))
        (rem + 1) ⋆ R) m := by rwa [hLen]
  refine vkFillet_call_write_he_append_off (off := off) (xs := ys.take n) (rem := rem + 1)
    hWriteHe hBase (Nat.succ_pos rem) (by rw [hLen]; exact hIdx) (ys[n]'hLt) hEq hm' fun m' h' => ?_
  apply hk m'
  rw [List.take_succ_eq_append_getElem hLt]
  simpa only [hLen, Nat.add_sub_cancel] using h'

public theorem vkFillet_call_write_plane_append {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {m : Mem 64} {base : BitVec 64} {xs : List VkFilletSurfModel} {rem : Nat}
    {a0 a1 a2 a3 a4 a5 : Arg Val i64} {R : Mem 64 → Prop}
    (hWritePl : Γ.Has "brep_vkfillet_write_plane" vkFilletWritePlaneSpec)
    (hm : (VkFilletSurfArrayAt base xs ⋆
      VkFilletSurfSlots (base + BitVec.ofNat 64 (128 * xs.length)) rem ⋆ R) m)
    (hBase : a0.val = base) (hrem : 0 < rem)
    (hIdx : a1.val.toNat = xs.length)
    (ox oy oz : Int) (hox : vkFilletInI64Range ox) (hoy : vkFilletInI64Range oy)
    (hoz : vkFilletInI64Range oz)
    (hoxBv : a2.val = BitVec.ofInt 64 ox) (hoyBv : a3.val = BitVec.ofInt 64 oy)
    (hozBv : a4.val = BitVec.ofInt 64 oz) (hDir : a5.val.toNat < 6)
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : ∀ m', (VkFilletSurfArrayAt base
        (xs ++ [vkFilletPlaneSurfOfDir ox oy oz a5.val.toNat]) ⋆
      VkFilletSurfSlots (base + BitVec.ofNat 64 (128 * (xs.length + 1))) (rem - 1) ⋆ R) m' →
      wp Γ Q X (k (1#64, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
      "brep_vkfillet_write_plane" (a0, a1, a2, a3, a4, a5, ()) k) m := by
  subst hBase
  obtain ⟨r', rfl⟩ : ∃ r', rem = r' + 1 := ⟨rem - 1, by omega⟩
  simp only [VkFilletSurfSlots] at hm ⊢
  apply wp_call_of_spec; apply hWritePl
  dsimp only [vals, vkFilletWritePlaneSpec]
  refine ⟨ox, oy, oz, VkFilletSurfArrayAt a0.val xs ⋆
    VkFilletSurfSlots (a0.val + BitVec.ofNat 64 (128 * xs.length) + 128#64) r' ⋆ R,
    hox, hoy, hoz, hoxBv, hoyBv, hozBv, hDir, by rw [hIdx]; fperm hm, fun m' hm' => ?_⟩
  apply hk m'
  rw [vkFillet_surfArray_append]; simp only [VkFilletSurfArrayAt]
  have hptr : a0.val + BitVec.ofNat 64 (128 * xs.length) + 128#64 =
      a0.val + BitVec.ofNat 64 (128 * (xs.length + 1)) := by
    rw [BitVec.add_assoc]; exact congrArg (a0.val + ·) (vkFillet_bv64_step_right 128 xs.length)
  rw [hIdx] at hm'; rw [← hptr]; fperm hm'

/-! ## 2. Function 10: `vkFillet_check_shell_watertight_wp` -/

private theorem faceRo_at_bv {base : BitVec 64} {faces : List VkFilletFaceModel} {m : Mem 64}
    (hArr : VkFilletFaceRoArrayAt base faces m) (i : BitVec 64) (hi : i.toNat < faces.length) :
    VkFilletFaceRoAt (base + i * 32#64) (faces[i.toNat]'hi) m := by
  rw [vkFillet_bv64_mul_stride 32]; exact hArr.2 i.toNat hi

private theorem heRo_at_bv {base : BitVec 64} {hes : List VkFilletHeModel} {m : Mem 64}
    (hArr : VkFilletHeRoArrayAt base hes m) (i : BitVec 64) (hi : i.toNat < hes.length) :
    VkFilletHeRoAt (base + i * 64#64) (hes[i.toNat]'hi) m := by
  rw [vkFillet_bv64_mul_stride 64]; exact hArr.2 i.toNat hi

private theorem faceRo_take {base : BitVec 64} {faces : List VkFilletFaceModel} {m : Mem 64}
    {n : Nat} (hArr : VkFilletFaceRoArrayAt base faces m) (hn : n ≤ faces.length) :
    VkFilletFaceRoArrayAt base (faces.take n) m := by
  have hLen := hArr.1
  refine ⟨by rw [List.length_take]; omega, fun i hi => ?_⟩
  rw [List.length_take] at hi
  have hi' : i < faces.length := by omega
  simpa only [List.getElem_take] using hArr.2 i hi'

private theorem heRo_take {base : BitVec 64} {hes : List VkFilletHeModel} {m : Mem 64}
    {n : Nat} (hArr : VkFilletHeRoArrayAt base hes m) (hn : n ≤ hes.length) :
    VkFilletHeRoArrayAt base (hes.take n) m := by
  have hLen := hArr.1
  refine ⟨by rw [List.length_take]; omega, fun i hi => ?_⟩
  rw [List.length_take] at hi
  have hi' : i < hes.length := by omega
  simpa only [List.getElem_take] using hArr.2 i hi'

private theorem faceSumHes_take_succ (faces : List VkFilletFaceModel) (f : Nat)
    (hf : f < faces.length) :
    vkFilletFaceSumHes (faces.take (f + 1)) =
      vkFilletFaceSumHes (faces.take f) + (faces[f]'hf).nHes := by
  unfold vkFilletFaceSumHes
  rw [List.take_succ_eq_append_getElem hf, List.foldl_append]; rfl

private theorem faceSumHes_foldl_ge (xs : List VkFilletFaceModel) (acc : Nat) :
    acc ≤ xs.foldl (fun a fc => a + fc.nHes) acc := by
  induction xs generalizing acc with
  | nil => exact Nat.le_refl _
  | cons hd tl ih => exact Nat.le_trans (Nat.le_add_right _ _) (ih _)

private theorem faceSumHes_take_le (faces : List VkFilletFaceModel) (n : Nat) :
    vkFilletFaceSumHes (faces.take n) ≤ vkFilletFaceSumHes faces := by
  have hEq : faces.take n ++ faces.drop n = faces := List.take_append_drop n faces
  have hGe := faceSumHes_foldl_ge (faces.drop n) (vkFilletFaceSumHes (faces.take n))
  unfold vkFilletFaceSumHes at hGe ⊢
  rw [← List.foldl_append, hEq] at hGe
  exact hGe

private def WatertightFaceAll (faces : List VkFilletFaceModel) (hes : List VkFilletHeModel)
    (cnt : VkFilletCountsModel) (n : Nat) : Prop :=
  ∀ (f : Nat) (_hf : f < n) (hfL : f < faces.length),
    let fc := faces[f]'hfL
    fc.surfId < cnt.nSurfs ∧ 3 ≤ fc.nHes ∧ fc.firstHe < cnt.nHes ∧
    vkFilletHeWalk hes fc.firstHe fc.nHes = fc.firstHe ∧
    (∀ (k : Nat), k < fc.nHes →
      let cur := vkFilletHeWalk hes fc.firstHe k
      (0 < k → cur ≠ fc.firstHe) ∧
      ∃ (hc : cur < hes.length), (hes[cur]'hc).face = f)

private def WatertightHeAll (hes : List VkFilletHeModel) (cnt : VkFilletCountsModel)
    (n : Nat) : Prop :=
  ∀ (k : Nat) (_hk : k < n) (hkL : k < hes.length),
    let e := hes[k]'hkL
    e.v0 < cnt.nVerts ∧ e.v1 < cnt.nVerts ∧ e.v0 ≠ e.v1 ∧
    e.twin < hes.length ∧ e.twin ≠ k ∧
    e.next < hes.length ∧ e.prev < hes.length ∧
    e.face < cnt.nFaces ∧ e.edgeId < cnt.nEdges ∧ e.flags ≤ 1 ∧
    (∃ (ht : e.twin < hes.length),
      let te := hes[e.twin]'ht
      te.twin = k ∧ te.v0 = e.v1 ∧ te.v1 = e.v0 ∧
      te.edgeId = e.edgeId ∧ te.flags = e.flags ∧ te.face ≠ e.face) ∧
    (∃ (hn : e.next < hes.length),
      let ne := hes[e.next]'hn
      ne.prev = k ∧ ne.v0 = e.v1 ∧ ne.face = e.face) ∧
    (∃ (hp : e.prev < hes.length),
      let pe := hes[e.prev]'hp
      pe.next = k ∧ pe.face = e.face)

private theorem heWalk_lt {hes : List VkFilletHeModel} {cnt : VkFilletCountsModel}
    (hAllH : WatertightHeAll hes cnt hes.length) {start : Nat} (hs : start < hes.length) :
    ∀ k, vkFilletHeWalk hes start k < hes.length
  | 0 => hs
  | k + 1 => by
    have ih := heWalk_lt hAllH hs k
    unfold vkFilletHeWalk vkFilletHeStep
    rw [List.getElem?_eq_getElem ih]
    exact (hAllH _ ih ih).2.2.2.2.2.1

private theorem heWalk_step_eq {hes : List VkFilletHeModel} {start k : Nat}
    (hc : vkFilletHeWalk hes start k < hes.length) :
    (hes[vkFilletHeWalk hes start k]'hc).next = vkFilletHeWalk hes start (k + 1) := by
  change _ = vkFilletHeStep hes (vkFilletHeWalk hes start k)
  unfold vkFilletHeStep
  rw [List.getElem?_eq_getElem hc]

private theorem watertight_hdr_of_wt {faces : List VkFilletFaceModel} {hes : List VkFilletHeModel}
    {cnt : VkFilletCountsModel} (h : VkFilletShellWatertight faces hes cnt) :
    4 ≤ cnt.nVerts ∧ 4 ≤ cnt.nSurfs ∧ 4 ≤ cnt.nFaces ∧ 6 ≤ cnt.nEdges ∧
    cnt.nHes ≤ vkFilletMaxHes ∧ cnt.nHes = 2 * cnt.nEdges ∧
    cnt.nVerts ≤ vkFilletMaxHes ∧ cnt.nSurfs ≤ vkFilletMaxHes ∧
    cnt.nFaces ≤ vkFilletMaxHes ∧ cnt.euler = 2 ∧
    (cnt.nVerts : Int) - (cnt.nEdges : Int) + (cnt.nFaces : Int) = cnt.euler := by
  rcases h with ⟨h1, h2, h3, h4, _, _, h6, h7, h8, h9, h10, _⟩
  unfold vkFilletMaxHes at *
  exact ⟨h1, h2, h3, h4, h7, h6, by omega, h8, by omega, h10, h9.symm⟩

private theorem watertight_bv_sub_aux {a b c : BitVec 64} (h : a - b + c = 2#64) :
    b = a + c - 2#64 := by
  have h1 := congrArg (fun x => x + b - 2#64) h
  have h2 : a - b + c + b - 2#64 = a + c - 2#64 := by
    congr 1; rw [BitVec.add_assoc, BitVec.add_comm c b, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  have h3 : (2#64 : BitVec 64) + b - 2#64 = b := by rw [BitVec.add_comm, BitVec.add_sub_cancel]
  rw [h2, h3] at h1; exact h1.symm

private theorem watertight_nat_eq {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (heq : BitVec.ofNat 64 a = BitVec.ofNat 64 b) : a = b := by
  have h1 := congrArg BitVec.toNat heq
  rwa [vkFillet_bv64_ofNat_toNat ha, vkFillet_bv64_ofNat_toNat hb] at h1

private theorem watertight_nat_bv {a : Nat} {x : BitVec 64} (ha : a < 2 ^ 64)
    (heq : BitVec.ofNat 64 a = x) : a = x.toNat := by
  have h1 := congrArg BitVec.toNat heq; rwa [vkFillet_bv64_ofNat_toNat ha] at h1

private theorem wt_wp_add64_vv {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (.let_ { sig := [i64, i64], code := .add i64, args := (.var a, .var b, ()) } k) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, lift2]; exact hk

private theorem wt_wp_add64_vi {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (.let_ { sig := [i64, i64], code := .add i64, args := (.var a, .imm b, ()) } k) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, lift2]; exact hk

private theorem wt_wp_sub64_vv {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a - b, ())) m) :
    wp Γ Q X (.let_ { sig := [i64, i64], code := .sub i64, args := (.var a, .var b, ()) } k) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, lift2]; exact hk

private theorem wt_wp_ld_off {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base off v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (h : loadVal m i64 (base + off) = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ { sig := [i64, i64], code := .add i64, args := (.var base, .imm off, ()) }
      fun p => .load i64 (.var p.1) k) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, lift2]; exact ⟨v, h, hk⟩

private theorem wt_wp_ld_idx0 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base idx stride v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (h : loadVal m i64 (base + idx * stride) = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ { sig := [i64, i64], code := .mul i64, args := (.var idx, .imm stride, ()) }
      fun p => .let_ { sig := [i64, i64], code := .add i64, args := (.var base, .var p.1, ()) }
      fun q => .load i64 (.var q.1) k) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, lift2]; exact ⟨v, h, hk⟩

private theorem wt_wp_ld_idx {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base idx stride off v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (h : loadVal m i64 (base + idx * stride + off) = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ { sig := [i64, i64], code := .mul i64, args := (.var idx, .imm stride, ()) }
      fun p => .let_ { sig := [i64, i64], code := .add i64, args := (.var base, .var p.1, ()) }
      fun q => .let_ { sig := [i64, i64], code := .add i64, args := (.var q.1, .imm off, ()) }
      fun r => .load i64 (.var r.1) k) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, lift2]; exact ⟨v, h, hk⟩

private theorem wt_wp_ult_vv {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {t e : Expr Val Cont rs}
    (hT : a.toNat < b.toNat → wp Γ Q X t m) (hF : b.toNat ≤ a.toNat → wp Γ Q X e m) :
    wp Γ Q X (.let_
      { sig := [i64, i64], code := .cmp .ult i64 .bool rfl, args := (.var a, .var b, ()) }
      fun p => .jnz (.var p.1) t e) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, liftCmp, CmpOp.evalBits, Arg.val]
  refine ⟨fun h => hT (BitVec.ult_iff_toNat_lt.mp h), fun h => hF ?_⟩
  have hnt : ¬ a.toNat < b.toNat := fun hlt => by rw [BitVec.ult_iff_toNat_lt.mpr hlt] at h; cases h
  omega

private theorem wt_wp_ult_vi {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {t e : Expr Val Cont rs}
    (hT : a.toNat < b.toNat → wp Γ Q X t m) (hF : b.toNat ≤ a.toNat → wp Γ Q X e m) :
    wp Γ Q X (.let_
      { sig := [i64, i64], code := .cmp .ult i64 .bool rfl, args := (.var a, .imm b, ()) }
      fun p => .jnz (.var p.1) t e) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, liftCmp, CmpOp.evalBits, Arg.val]
  refine ⟨fun h => hT (BitVec.ult_iff_toNat_lt.mp h), fun h => hF ?_⟩
  have hnt : ¬ a.toNat < b.toNat := fun hlt => by rw [BitVec.ult_iff_toNat_lt.mpr hlt] at h; cases h
  omega

private theorem wt_wp_ugt_vv {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {t e : Expr Val Cont rs}
    (hT : b.toNat < a.toNat → wp Γ Q X t m) (hF : a.toNat ≤ b.toNat → wp Γ Q X e m) :
    wp Γ Q X (.let_
      { sig := [i64, i64], code := .cmp .ugt i64 .bool rfl, args := (.var a, .var b, ()) }
      fun p => .jnz (.var p.1) t e) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, liftCmp, CmpOp.evalBits, Arg.val]
  refine ⟨fun h => hT (BitVec.ult_iff_toNat_lt.mp h), fun h => hF ?_⟩
  have hnt : ¬ b.toNat < a.toNat := fun hlt => by rw [BitVec.ult_iff_toNat_lt.mpr hlt] at h; cases h
  omega

private theorem wt_wp_ugt_vi {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {t e : Expr Val Cont rs}
    (hT : b.toNat < a.toNat → wp Γ Q X t m) (hF : a.toNat ≤ b.toNat → wp Γ Q X e m) :
    wp Γ Q X (.let_
      { sig := [i64, i64], code := .cmp .ugt i64 .bool rfl, args := (.var a, .imm b, ()) }
      fun p => .jnz (.var p.1) t e) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, liftCmp, CmpOp.evalBits, Arg.val]
  refine ⟨fun h => hT (BitVec.ult_iff_toNat_lt.mp h), fun h => hF ?_⟩
  have hnt : ¬ b.toNat < a.toNat := fun hlt => by rw [BitVec.ult_iff_toNat_lt.mpr hlt] at h; cases h
  omega

private theorem wt_wp_uge_vv {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {t e : Expr Val Cont rs}
    (hT : b.toNat ≤ a.toNat → wp Γ Q X t m) (hF : a.toNat < b.toNat → wp Γ Q X e m) :
    wp Γ Q X (.let_
      { sig := [i64, i64], code := .cmp .uge i64 .bool rfl, args := (.var a, .var b, ()) }
      fun p => .jnz (.var p.1) t e) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, liftCmp, CmpOp.evalBits, Arg.val]
  refine ⟨fun h => hT (BitVec.ule_iff_toNat_le.mp h), fun h => hF ?_⟩
  have hnt : ¬ b.toNat ≤ a.toNat := fun hle => by rw [BitVec.ule_iff_toNat_le.mpr hle] at h; cases h
  omega

private theorem wt_wp_eq_vv {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {t e : Expr Val Cont rs}
    (hT : a = b → wp Γ Q X t m) (hF : a ≠ b → wp Γ Q X e m) :
    wp Γ Q X (.let_
      { sig := [i64, i64], code := .cmp .eq i64 .bool rfl, args := (.var a, .var b, ()) }
      fun p => .jnz (.var p.1) t e) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, liftCmp, CmpOp.evalBits]
  exact ⟨fun h => hT (of_decide_eq_true h), fun h => hF (of_decide_eq_false h)⟩

private theorem wt_wp_ne_vv {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {t e : Expr Val Cont rs}
    (hT : a ≠ b → wp Γ Q X t m) (hF : a = b → wp Γ Q X e m) :
    wp Γ Q X (.let_
      { sig := [i64, i64], code := .cmp .ne i64 .bool rfl, args := (.var a, .var b, ()) }
      fun p => .jnz (.var p.1) t e) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, liftCmp, CmpOp.evalBits]
  exact ⟨fun h => hT (of_decide_eq_true h),
    fun h => hF (Decidable.byContradiction (of_decide_eq_false h))⟩

private theorem wt_wp_ne_vi {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {t e : Expr Val Cont rs}
    (hT : a ≠ b → wp Γ Q X t m) (hF : a = b → wp Γ Q X e m) :
    wp Γ Q X (.let_
      { sig := [i64, i64], code := .cmp .ne i64 .bool rfl, args := (.var a, .imm b, ()) }
      fun p => .jnz (.var p.1) t e) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, liftCmp, CmpOp.evalBits]
  exact ⟨fun h => hT (of_decide_eq_true h),
    fun h => hF (Decidable.byContradiction (of_decide_eq_false h))⟩

private theorem wt_ne_bv {a : Nat} {x : BitVec 64} (ha : a < 2 ^ 64)
    (hne : BitVec.ofNat 64 a ≠ x) (heq : a = x.toNat) : False :=
  hne (BitVec.eq_of_toNat_eq (by rw [vkFillet_bv64_ofNat_toNat ha, heq]))

private theorem wt_ne_nat {a b : Nat} (hne : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b)
    (heq : a = b) : False :=
  hne (congrArg _ heq)

private theorem heRo_at_ofNat {hPtr : BitVec 64} {hes : List VkFilletHeModel} {m : Mem 64}
    (hArr : VkFilletHeRoArrayAt hPtr hes m) {idx : Nat} (hi64 : idx < 2 ^ 64)
    (hi : idx < hes.length) :
    VkFilletHeRoAt (hPtr + BitVec.ofNat 64 idx * 64#64) (hes[idx]'hi) m := by
  rw [vkFillet_bv64_mul_stride 64, vkFillet_bv64_ofNat_toNat hi64]; exact hArr.2 idx hi

private theorem watertight_hdr_from_checks {cnt : VkFilletCountsModel}
    (hne64 : cnt.nEdges < 2 ^ 64) (hnh64 : cnt.nHes < 2 ^ 64) (heuR : vkFilletInI64Range cnt.euler)
    (hNv4 : 4 ≤ cnt.nVerts) (hNs4 : 4 ≤ cnt.nSurfs) (hNf4 : 4 ≤ cnt.nFaces) (hNe6 : 6 ≤ cnt.nEdges)
    (hNhMax : cnt.nHes ≤ 4096)
    (hnh2 : BitVec.ofNat 64 cnt.nHes = BitVec.ofNat 64 cnt.nEdges + BitVec.ofNat 64 cnt.nEdges)
    (hNvMax : cnt.nVerts ≤ 4096) (hNsMax : cnt.nSurfs ≤ 4096) (hNfMax : cnt.nFaces ≤ 4096)
    (heu2 : BitVec.ofInt 64 cnt.euler = 2#64)
    (hc : BitVec.ofNat 64 cnt.nVerts - BitVec.ofNat 64 cnt.nEdges + BitVec.ofNat 64 cnt.nFaces =
      BitVec.ofInt 64 cnt.euler) :
    4 ≤ cnt.nVerts ∧ 4 ≤ cnt.nSurfs ∧ 4 ≤ cnt.nFaces ∧ 6 ≤ cnt.nEdges ∧
    cnt.nHes ≤ vkFilletMaxHes ∧ cnt.nHes = 2 * cnt.nEdges ∧
    cnt.nVerts ≤ vkFilletMaxHes ∧ cnt.nSurfs ≤ vkFilletMaxHes ∧
    cnt.nFaces ≤ vkFilletMaxHes ∧ cnt.euler = 2 ∧
    (cnt.nVerts : Int) - (cnt.nEdges : Int) + (cnt.nFaces : Int) = cnt.euler := by
  have hEu2 : cnt.euler = 2 :=
    (vkFillet_bv64_ofInt_eq_iff heuR ⟨by decide, by decide⟩).mp heu2
  have hNeTo := vkFillet_bv64_ofNat_toNat hne64
  have hNhTo := vkFillet_bv64_ofNat_toNat hnh64
  have hNeMax : cnt.nEdges < 2 ^ 63 := by
    have hSub : (BitVec.ofNat 64 cnt.nEdges).toNat =
        (BitVec.ofNat 64 (cnt.nVerts + cnt.nFaces - 2)).toNat := by
      have : BitVec.ofNat 64 cnt.nEdges =
          BitVec.ofNat 64 cnt.nVerts + BitVec.ofNat 64 cnt.nFaces - 2#64 :=
        watertight_bv_sub_aux (by rw [hc, hEu2]; rfl)
      rw [this, ← BitVec.ofNat_add]; congr 1; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, vkFillet_bv64_ofNat_toNat (by decide),
        vkFillet_bv64_ofNat_toNat (by omega), vkFillet_bv64_ofNat_toNat (by omega)]; omega
    rw [hNeTo, vkFillet_bv64_ofNat_toNat (by omega)] at hSub; omega
  have hNhEq : cnt.nHes = 2 * cnt.nEdges := by
    have hEq := congrArg BitVec.toNat hnh2
    rw [BitVec.toNat_add, hNhTo, hNeTo, Nat.mod_eq_of_lt (by omega)] at hEq; omega
  have hEuEq : (cnt.nVerts : Int) - (cnt.nEdges : Int) + (cnt.nFaces : Int) = cnt.euler := by
    have h1 : BitVec.ofInt 64 ((cnt.nVerts : Int) - (cnt.nEdges : Int) + (cnt.nFaces : Int)) =
        BitVec.ofInt 64 cnt.euler := by
      rw [← vkFillet_bv64_ofInt_add, ← vkFillet_bv64_ofInt_sub]; exact hc
    exact (vkFillet_bv64_ofInt_eq_iff ⟨by omega, by omega⟩ heuR).mp h1
  unfold vkFilletMaxHes
  exact ⟨hNv4, hNs4, hNf4, hNe6, hNhMax, hNhEq, hNvMax, hNsMax, hNfMax, hEu2, hEuEq⟩

public theorem vkFillet_check_shell_watertight_wp (Γ : Env) :
    ∀ xs m Q X, vkFilletCheckShellWatertightSpec xs m Q X →
      Func.wp Γ brep_vkfillet_check_shell_watertight.body xs m Q X := by
  dsimp only [brep_vkfillet_check_shell_watertight]
  rintro ⟨bufsPtr, cntPtr, ⟨⟩⟩ m Q X
    ⟨vPtr, sPtr, fPtr, hPtr, vCap, sCap, fCap, hCap, faces, hes, cnt,
      hBufs, hCnt, hFCapEq, hHCapEq, hFArr, hHArr, hQ⟩
  let hdrOk := 4 ≤ cnt.nVerts ∧ 4 ≤ cnt.nSurfs ∧ 4 ≤ cnt.nFaces ∧ 6 ≤ cnt.nEdges ∧
    cnt.nHes ≤ vkFilletMaxHes ∧ cnt.nHes = 2 * cnt.nEdges ∧
    cnt.nVerts ≤ vkFilletMaxHes ∧ cnt.nSurfs ≤ vkFilletMaxHes ∧
    cnt.nFaces ≤ vkFilletMaxHes ∧ cnt.euler = 2 ∧
    (cnt.nVerts : Int) - (cnt.nEdges : Int) + (cnt.nFaces : Int) = cnt.euler
  let capOk := cnt.nVerts ≤ vCap ∧ cnt.nSurfs ≤ sCap ∧ cnt.nFaces ≤ fCap ∧ cnt.nHes ≤ hCap
  let P := VkFilletShellWatertight (faces.take cnt.nFaces) (hes.take cnt.nHes) cnt
  have hFailHdr : ¬ hdrOk → Q (6#64, ()) m := fun hN =>
    hQ 6#64 (Or.inr (Or.inr rfl))
      ⟨fun h => absurd h (by decide), fun h => absurd h.1 hN⟩
      ⟨fun h => absurd h (by decide), fun h => absurd (watertight_hdr_of_wt h.2) hN⟩
  have hFailCap : hdrOk → ¬ capOk → Q (5#64, ()) m := fun hH hN =>
    hQ 5#64 (Or.inr (Or.inl rfl))
      ⟨fun _ => ⟨hH, hN⟩, fun _ => rfl⟩
      ⟨fun h => absurd h (by decide), fun h => absurd h.1 hN⟩
  have hFailWt : capOk → ¬ P → Q (6#64, ()) m := fun hC hN =>
    hQ 6#64 (Or.inr (Or.inr rfl))
      ⟨fun h => absurd h (by decide), fun h => absurd hC h.2⟩
      ⟨fun h => absurd h (by decide), fun h => absurd h.2 hN⟩
  have hOkWt : capOk → P → Q (1#64, ()) m := fun hC hW =>
    hQ 1#64 (Or.inl rfl)
      ⟨fun h => absurd h (by decide), fun h => absurd hC h.2⟩
      ⟨fun _ => ⟨hC, hW⟩, fun _ => rfl⟩
  clear hQ
  rcases hCnt with ⟨hnv64, hns64, hnf64, hne64, hnh64, heuR, _, _,
    lnv, lns, lnf, lne, lnh, leu, _, _⟩
  rcases hBufs with ⟨hvCap64, hsCap64, hfCap64, hhCap64, _, lvCap, _, lsCap,
    lfPtr, lfCap, lhPtr, lhCap⟩
  have hNvTo := vkFillet_bv64_ofNat_toNat hnv64
  have hNsTo := vkFillet_bv64_ofNat_toNat hns64
  have hNfTo := vkFillet_bv64_ofNat_toNat hnf64
  have hNeTo := vkFillet_bv64_ofNat_toNat hne64
  have hNhTo := vkFillet_bv64_ofNat_toNat hnh64
  have h1To : (1 : BitVec 64).toNat = 1 := rfl
  have h3To : (3 : BitVec 64).toNat = 3 := rfl
  have h4To : (4 : BitVec 64).toNat = 4 := rfl
  have h6To : (6 : BitVec 64).toNat = 6 := rfl
  have hMTo : (4096 : BitVec 64).toNat = 4096 := rfl
  unfold Func.wp brep_vkfillet_check_shell_watertight_body
  refine vkFillet_wp_load64 lnv ?_; refine wt_wp_ld_off lns ?_; refine wt_wp_ld_off lnf ?_
  refine wt_wp_ld_off lne ?_; refine wt_wp_ld_off lnh ?_; refine wt_wp_ld_off leu ?_
  refine wt_wp_ult_vi (fun c => hFailHdr fun h => by
    rw [hNvTo, h4To] at c; have := h.1; omega) fun cnv => ?_
  refine wt_wp_ult_vi (fun c => hFailHdr fun h => by
    rw [hNsTo, h4To] at c; have := h.2.1; omega) fun cns => ?_
  refine wt_wp_ult_vi (fun c => hFailHdr fun h => by
    rw [hNfTo, h4To] at c; have := h.2.2.1; omega) fun cnf => ?_
  refine wt_wp_ult_vi (fun c => hFailHdr fun h => by
    rw [hNeTo, h6To] at c; have := h.2.2.2.1; omega) fun cne => ?_
  refine wt_wp_ugt_vi (fun c => hFailHdr fun h => by
    rw [hNhTo, hMTo] at c; have := h.2.2.2.2.1; unfold vkFilletMaxHes at this; omega) fun cnh => ?_
  refine wt_wp_add64_vv ?_
  refine wt_wp_ne_vv (fun c => hFailHdr fun h =>
    c (by rw [← BitVec.ofNat_add, ← Nat.two_mul, ← h.2.2.2.2.2.1])) fun hnh2 => ?_
  refine wt_wp_ugt_vi (fun c => hFailHdr fun h => by
    rw [hNvTo, hMTo] at c; have := h.2.2.2.2.2.2.1; unfold vkFilletMaxHes at this
    omega) fun cnvM => ?_
  refine wt_wp_ugt_vi (fun c => hFailHdr fun h => by
    rw [hNsTo, hMTo] at c; have := h.2.2.2.2.2.2.2.1; unfold vkFilletMaxHes at this
    omega) fun cnsM => ?_
  refine wt_wp_ugt_vi (fun c => hFailHdr fun h => by
    rw [hNfTo, hMTo] at c; have := h.2.2.2.2.2.2.2.2.1; unfold vkFilletMaxHes at this
    omega) fun cnfM => ?_
  refine wt_wp_ne_vi (fun c => hFailHdr fun h =>
    c (by rw [h.2.2.2.2.2.2.2.2.2.1]; rfl)) fun heu2 => ?_
  refine wt_wp_sub64_vv ?_; refine wt_wp_add64_vv ?_
  refine wt_wp_ne_vv (fun c => hFailHdr fun h => by
    apply c; have h1 : BitVec.ofNat 64 cnt.nVerts = BitVec.ofInt 64 (cnt.nVerts : Int) := rfl
    have h2 : BitVec.ofNat 64 cnt.nEdges = BitVec.ofInt 64 (cnt.nEdges : Int) := rfl
    have h3 : BitVec.ofNat 64 cnt.nFaces = BitVec.ofInt 64 (cnt.nFaces : Int) := rfl
    rw [h1, h2, h3, vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_add,
      h.2.2.2.2.2.2.2.2.2.2]) fun hEuBv => ?_
  have hHdr : hdrOk := watertight_hdr_from_checks hne64 hnh64 heuR
    (by rw [hNvTo, h4To] at cnv; exact cnv) (by rw [hNsTo, h4To] at cns; exact cns)
    (by rw [hNfTo, h4To] at cnf; exact cnf) (by rw [hNeTo, h6To] at cne; exact cne)
    (by rw [hNhTo, hMTo] at cnh; exact cnh) hnh2 (by rw [hNvTo, hMTo] at cnvM; exact cnvM)
    (by rw [hNsTo, hMTo] at cnsM; exact cnsM) (by rw [hNfTo, hMTo] at cnfM; exact cnfM) heu2 hEuBv
  clear cnv cns cnf cne cnh hnh2 cnvM cnsM cnfM heu2 hEuBv hFailHdr heuR
  refine wt_wp_ld_off lvCap ?_
  refine wt_wp_ult_vv (fun c => hFailCap hHdr fun h => by
    rw [vkFillet_bv64_ofNat_toNat hvCap64, hNvTo] at c; have := h.1; omega) fun cVc => ?_
  refine wt_wp_ld_off lsCap ?_
  refine wt_wp_ult_vv (fun c => hFailCap hHdr fun h => by
    rw [vkFillet_bv64_ofNat_toNat hsCap64, hNsTo] at c; have := h.2.1; omega) fun cSc => ?_
  refine wt_wp_ld_off lfCap ?_
  refine wt_wp_ult_vv (fun c => hFailCap hHdr fun h => by
    rw [vkFillet_bv64_ofNat_toNat hfCap64, hNfTo] at c; have := h.2.2.1; omega) fun cFc => ?_
  refine wt_wp_ld_off lhCap ?_
  refine wt_wp_ult_vv (fun c => hFailCap hHdr fun h => by
    rw [vkFillet_bv64_ofNat_toNat hhCap64, hNhTo] at c; have := h.2.2.2; omega) fun cHc => ?_
  have hCapOk : capOk := ⟨by rw [vkFillet_bv64_ofNat_toNat hvCap64, hNvTo] at cVc; exact cVc,
    by rw [vkFillet_bv64_ofNat_toNat hsCap64, hNsTo] at cSc; exact cSc,
    by rw [vkFillet_bv64_ofNat_toNat hfCap64, hNfTo] at cFc; exact cFc,
    by rw [vkFillet_bv64_ofNat_toNat hhCap64, hNhTo] at cHc; exact cHc⟩
  have hFail : ¬ VkFilletShellWatertight (faces.take cnt.nFaces) (hes.take cnt.nHes) cnt →
      Q (6#64, ()) m := hFailWt hCapOk
  have hOk : VkFilletShellWatertight (faces.take cnt.nFaces) (hes.take cnt.nHes) cnt →
      Q (1#64, ()) m := hOkWt hCapOk
  have hFLen : cnt.nFaces = (faces.take cnt.nFaces).length := by
    rw [List.length_take, hFCapEq]; have := hCapOk.2.2.1; omega
  have hHLen : cnt.nHes = (hes.take cnt.nHes).length := by
    rw [List.length_take, hHCapEq]; have := hCapOk.2.2.2; omega
  have hFArr' : VkFilletFaceRoArrayAt fPtr (faces.take cnt.nFaces) m :=
    faceRo_take hFArr (hFCapEq.symm ▸ hCapOk.2.2.1)
  have hHArr' : VkFilletHeRoArrayAt hPtr (hes.take cnt.nHes) m :=
    heRo_take hHArr (hHCapEq.symm ▸ hCapOk.2.2.2)
  clear cVc cSc cFc cHc hFailCap hFailWt hOkWt hCapOk capOk P hFArr hHArr hFCapEq hHCapEq
    hvCap64 hsCap64 hfCap64 hhCap64 lvCap lsCap lfCap lhCap vCap sCap fCap hCap
  generalize faces.take cnt.nFaces = faces' at hFail hOk hFLen hFArr'
  generalize hes.take cnt.nHes = hes' at hFail hOk hHLen hHArr'
  clear faces hes
  refine wt_wp_ld_off lfPtr ?_; refine wt_wp_ld_off lhPtr ?_
  apply wp_while_record_pure (proj := fun h : BitVec 64 => (h, ()))
    (μ := fun h => hes'.length - h.toNat)
    (Inv := fun h => h.toNat ≤ hes'.length ∧ WatertightHeAll hes' cnt h.toNat)
  · intro J hJ; exact hJ 0#64 ⟨Nat.zero_le _, fun _ hk _ => absurd hk (Nat.not_lt_zero _)⟩
  intro J h ⟨hhLe, hPreH⟩ ihH; dsimp only [Blocks.get]
  refine wt_wp_ult_vv (fun hhLtBv => ?_) (fun hhGeBv => ?_)
  · have hhLt : h.toNat < hes'.length := by rw [hNhTo, hHLen] at hhLtBv; exact hhLtBv
    rcases heRo_at_bv hHArr' h hhLt with ⟨hv0_64, hv1_64, htw64, hnx64, hpv64, hfc64, hfl64,
      hed64, lv0, lv1, ltw, lnx, lpv, lfc, lfl, led⟩
    let e := hes'[h.toNat]'hhLt
    have hv0To := vkFillet_bv64_ofNat_toNat hv0_64
    have hv1To := vkFillet_bv64_ofNat_toNat hv1_64
    have htwTo := vkFillet_bv64_ofNat_toNat htw64
    have hnxTo := vkFillet_bv64_ofNat_toNat hnx64
    have hpvTo := vkFillet_bv64_ofNat_toNat hpv64
    have hfcTo := vkFillet_bv64_ofNat_toNat hfc64
    have hflTo := vkFillet_bv64_ofNat_toNat hfl64
    have hedTo := vkFillet_bv64_ofNat_toNat hed64
    refine wt_wp_ld_idx0 lv0 ?_; refine wt_wp_ld_idx lv1 ?_; refine wt_wp_ld_idx ltw ?_
    refine wt_wp_ld_idx lnx ?_; refine wt_wp_ld_idx lpv ?_; refine wt_wp_ld_idx lfc ?_
    refine wt_wp_ld_idx lfl ?_; refine wt_wp_ld_idx led ?_
    refine wt_wp_uge_vv (fun c => hFail fun H => by
      rw [hv0To, hNvTo] at c; have := (H.2.2.2.2.2.2.2.2.2.2.2.2.2 h.toNat hhLt).1
      omega) fun hv0Ok => ?_
    refine wt_wp_uge_vv (fun c => hFail fun H => by
      rw [hv1To, hNvTo] at c; have := (H.2.2.2.2.2.2.2.2.2.2.2.2.2 h.toNat hhLt).2.1
      omega) fun hv1Ok => ?_
    refine wt_wp_eq_vv (fun c => hFail fun H =>
      (H.2.2.2.2.2.2.2.2.2.2.2.2.2 h.toNat hhLt).2.2.1 (watertight_nat_eq hv0_64 hv1_64 c))
      fun cvne => ?_
    refine wt_wp_uge_vv (fun c => hFail fun H => by
      rw [htwTo, hNhTo] at c; have := hHLen ▸ (H.2.2.2.2.2.2.2.2.2.2.2.2.2 h.toNat hhLt).2.2.2.1
      omega) fun htwOk => ?_
    refine wt_wp_eq_vv (fun c => hFail fun H =>
      (H.2.2.2.2.2.2.2.2.2.2.2.2.2 h.toNat hhLt).2.2.2.2.1 (watertight_nat_bv htw64 c))
      fun ctwne => ?_
    refine wt_wp_uge_vv (fun c => hFail fun H => by
      rw [hnxTo, hNhTo] at c
      have := hHLen ▸ (H.2.2.2.2.2.2.2.2.2.2.2.2.2 h.toNat hhLt).2.2.2.2.2.1; omega) fun hnxOk => ?_
    refine wt_wp_uge_vv (fun c => hFail fun H => by
      rw [hpvTo, hNhTo] at c
      have := hHLen ▸ (H.2.2.2.2.2.2.2.2.2.2.2.2.2 h.toNat hhLt).2.2.2.2.2.2.1
      omega) fun hpvOk => ?_
    refine wt_wp_uge_vv (fun c => hFail fun H => by
      rw [hfcTo, hNfTo] at c; have := (H.2.2.2.2.2.2.2.2.2.2.2.2.2 h.toNat hhLt).2.2.2.2.2.2.2.1
      omega) fun hfcOk => ?_
    refine wt_wp_uge_vv (fun c => hFail fun H => by
      rw [hedTo, hNeTo] at c; have := (H.2.2.2.2.2.2.2.2.2.2.2.2.2 h.toNat hhLt).2.2.2.2.2.2.2.2.1
      omega) fun hedOk => ?_
    refine wt_wp_ugt_vi (fun c => hFail fun H => by
      rw [hflTo, h1To] at c
      have := (H.2.2.2.2.2.2.2.2.2.2.2.2.2 h.toNat hhLt).2.2.2.2.2.2.2.2.2.1; omega) fun hflOk => ?_
    rw [hv0To, hNvTo] at hv0Ok; rw [hv1To, hNvTo] at hv1Ok
    rw [htwTo, hNhTo, hHLen] at htwOk; rw [hnxTo, hNhTo, hHLen] at hnxOk
    rw [hpvTo, hNhTo, hHLen] at hpvOk; rw [hfcTo, hNfTo] at hfcOk
    rw [hedTo, hNeTo] at hedOk; rw [hflTo, h1To] at hflOk
    rcases heRo_at_ofNat hHArr' htw64 htwOk with
      ⟨htv0_64, htv1_64, httw64, _, _, htfc64, htfl64, hted64,
       ltv0, ltv1, lttw, _, _, ltfc, ltfl, lted⟩
    rcases heRo_at_ofNat hHArr' hnx64 hnxOk with
      ⟨hnv0_64, _, _, _, hnpv64, hnfc64, _, _, lnv0, _, _, _, lnpv, lnfc, _, _⟩
    rcases heRo_at_ofNat hHArr' hpv64 hpvOk with
      ⟨_, _, _, hpnx64, _, hpfc64, _, _, _, _, _, lpnx, _, lpfc, _, _⟩
    refine wt_wp_ld_idx lttw ?_; refine wt_wp_ne_vv (fun c => hFail fun H =>
      let ⟨_, h1, _⟩ := (H.2.2.2.2.2.2.2.2.2.2.2.2.2 h.toNat hhLt).2.2.2.2.2.2.2.2.2.2.1
      wt_ne_bv httw64 c h1) fun ettw => ?_
    refine wt_wp_ld_idx0 ltv0 ?_; refine wt_wp_ne_vv (fun c => hFail fun H =>
      let ⟨_, _, h1, _⟩ := (H.2.2.2.2.2.2.2.2.2.2.2.2.2 h.toNat hhLt).2.2.2.2.2.2.2.2.2.2.1
      wt_ne_nat c h1) fun etv0 => ?_
    refine wt_wp_ld_idx ltv1 ?_; refine wt_wp_ne_vv (fun c => hFail fun H =>
      let ⟨_, _, _, h1, _⟩ := (H.2.2.2.2.2.2.2.2.2.2.2.2.2 h.toNat hhLt).2.2.2.2.2.2.2.2.2.2.1
      wt_ne_nat c h1) fun etv1 => ?_
    refine wt_wp_ld_idx lted ?_; refine wt_wp_ne_vv (fun c => hFail fun H =>
      let ⟨_, _, _, _, h1, _⟩ := (H.2.2.2.2.2.2.2.2.2.2.2.2.2 h.toNat hhLt).2.2.2.2.2.2.2.2.2.2.1
      wt_ne_nat c h1) fun eted => ?_
    refine wt_wp_ld_idx ltfl ?_; refine wt_wp_ne_vv (fun c => hFail fun H =>
      let ⟨_, _, _, _, _, h1, _⟩ :=
        (H.2.2.2.2.2.2.2.2.2.2.2.2.2 h.toNat hhLt).2.2.2.2.2.2.2.2.2.2.1
      wt_ne_nat c h1) fun etfl => ?_
    refine wt_wp_ld_idx ltfc ?_; refine wt_wp_eq_vv (fun c => hFail fun H =>
      let ⟨_, _, _, _, _, _, h1⟩ :=
        (H.2.2.2.2.2.2.2.2.2.2.2.2.2 h.toNat hhLt).2.2.2.2.2.2.2.2.2.2.1
      h1 (watertight_nat_eq htfc64 hfc64 c)) fun etfc => ?_
    refine wt_wp_ld_idx lnpv ?_; refine wt_wp_ne_vv (fun c => hFail fun H =>
      let ⟨_, h1, _⟩ := (H.2.2.2.2.2.2.2.2.2.2.2.2.2 h.toNat hhLt).2.2.2.2.2.2.2.2.2.2.2.1
      wt_ne_bv hnpv64 c h1) fun enpv => ?_
    refine wt_wp_ld_idx0 lnv0 ?_; refine wt_wp_ne_vv (fun c => hFail fun H =>
      let ⟨_, _, h1, _⟩ := (H.2.2.2.2.2.2.2.2.2.2.2.2.2 h.toNat hhLt).2.2.2.2.2.2.2.2.2.2.2.1
      wt_ne_nat c h1) fun env0 => ?_
    refine wt_wp_ld_idx lnfc ?_; refine wt_wp_ne_vv (fun c => hFail fun H =>
      let ⟨_, _, _, h1⟩ := (H.2.2.2.2.2.2.2.2.2.2.2.2.2 h.toNat hhLt).2.2.2.2.2.2.2.2.2.2.2.1
      wt_ne_nat c h1) fun enfc => ?_
    refine wt_wp_ld_idx lpnx ?_; refine wt_wp_ne_vv (fun c => hFail fun H =>
      let ⟨_, h1, _⟩ := (H.2.2.2.2.2.2.2.2.2.2.2.2.2 h.toNat hhLt).2.2.2.2.2.2.2.2.2.2.2.2
      wt_ne_bv hpnx64 c h1) fun epnx => ?_
    refine wt_wp_ld_idx lpfc ?_; refine wt_wp_ne_vv (fun c => hFail fun H =>
      let ⟨_, _, h1⟩ := (H.2.2.2.2.2.2.2.2.2.2.2.2.2 h.toNat hhLt).2.2.2.2.2.2.2.2.2.2.2.2
      wt_ne_nat c h1) fun epfc => ?_
    refine wt_wp_add64_vi ?_
    have hStep := vkFillet_bv64_add1_toNat (x := h) (by omega)
    refine ihH (h + 1) (by rw [hStep]; exact Nat.sub_succ_lt_self hes'.length h.toNat hhLt)
      ⟨by omega, fun k hk hkL => ?_⟩
    rw [hStep] at hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact hPreH k hlt hkL
    · exact ⟨hv0Ok, hv1Ok, fun heq => cvne (congrArg _ heq), htwOk,
        fun heq => wt_ne_bv htw64 ctwne heq, hnxOk, hpvOk, hfcOk, hedOk, hflOk,
        ⟨htwOk, watertight_nat_bv httw64 ettw, watertight_nat_eq htv0_64 hv1_64 etv0,
          watertight_nat_eq htv1_64 hv0_64 etv1, watertight_nat_eq hted64 hed64 eted,
          watertight_nat_eq htfl64 hfl64 etfl, fun heq => etfc (congrArg _ heq)⟩,
        ⟨hnxOk, watertight_nat_bv hnpv64 enpv, watertight_nat_eq hnv0_64 hv1_64 env0,
          watertight_nat_eq hnfc64 hfc64 enfc⟩,
        ⟨hpvOk, watertight_nat_bv hpnx64 epnx, watertight_nat_eq hpfc64 hfc64 epfc⟩⟩
  · have hhEnd : h.toNat = hes'.length := by
      dsimp only at hhGeBv; rw [hNhTo, hHLen] at hhGeBv; omega
    have hAllH : WatertightHeAll hes' cnt hes'.length := hhEnd ▸ hPreH
    have hDone : vkFilletFaceSumHes faces' = cnt.nHes →
        WatertightFaceAll faces' hes' cnt faces'.length → Q (1#64, ()) m := fun hSum hAllF =>
      hOk ⟨hHdr.1, hHdr.2.1, hHdr.2.2.1, hHdr.2.2.2.1, hFLen, hHLen, hHdr.2.2.2.2.2.1,
        hHdr.2.2.2.2.1, hHdr.2.2.2.2.2.2.2.1, hHdr.2.2.2.2.2.2.2.2.2.2.symm,
        hHdr.2.2.2.2.2.2.2.2.2.1, hSum, fun k hk => hAllF k hk hk, fun k hk => hAllH k hk hk⟩
    apply wp_while_record_pure (proj := fun st : BitVec 64 × BitVec 64 => (st.1, st.2, ()))
      (μ := fun st => faces'.length - st.1.toNat)
      (Inv := fun st => st.1.toNat ≤ faces'.length ∧
        st.2.toNat = vkFilletFaceSumHes (faces'.take st.1.toNat) ∧ st.2.toNat ≤ cnt.nHes ∧
        WatertightFaceAll faces' hes' cnt st.1.toNat)
    · intro JF hJF
      exact hJF (0#64, 0#64) ⟨Nat.zero_le _, rfl, Nat.zero_le _,
        fun _ hk _ => absurd hk (Nat.not_lt_zero _)⟩
    intro JF ⟨f, sumF⟩ ⟨hfLe, hSumEq, hSumLe, hPreF⟩ ihF
    dsimp only [Blocks.get] at hfLe hSumEq hSumLe hPreF ⊢
    refine wt_wp_ult_vv (fun hfLtBv => ?_) (fun hfGeBv => ?_)
    · have hfLt : f.toNat < faces'.length := by
        dsimp only at hfLtBv; rw [hNfTo, hFLen] at hfLtBv; exact hfLtBv
      rcases faceRo_at_bv hFArr' f hfLt with ⟨hsid64, hfhe64, hfnh64, _, lsid, lfhe, lfnh, _⟩
      let fc := faces'[f.toNat]'hfLt
      have hSidTo := vkFillet_bv64_ofNat_toNat hsid64
      have hFheTo := vkFillet_bv64_ofNat_toNat hfhe64
      have hFnhTo := vkFillet_bv64_ofNat_toNat hfnh64
      refine wt_wp_ld_idx0 lsid ?_; refine wt_wp_ld_idx lfhe ?_; refine wt_wp_ld_idx lfnh ?_
      refine wt_wp_uge_vv (fun c => hFail fun H => by
        rw [hSidTo, hNsTo] at c; have := (H.2.2.2.2.2.2.2.2.2.2.2.2.1 f.toNat hfLt).1
        omega) fun hSidOk => ?_
      refine wt_wp_ult_vi (fun c => hFail fun H => by
        rw [hFnhTo, h3To] at c; have := (H.2.2.2.2.2.2.2.2.2.2.2.2.1 f.toNat hfLt).2.1
        omega) fun hFnhOk => ?_
      refine wt_wp_uge_vv (fun c => hFail fun H => by
        rw [hFheTo, hNhTo] at c; have := (H.2.2.2.2.2.2.2.2.2.2.2.2.1 f.toNat hfLt).2.2.1
        omega) fun hFheOk => ?_
      refine wt_wp_sub64_vv ?_
      have hRemTo : (BitVec.ofNat 64 cnt.nHes - sumF).toNat = cnt.nHes - sumF.toNat := by
        rw [BitVec.toNat_sub, hNhTo]; omega
      refine wt_wp_ugt_vv (fun c => hFail fun H => by
        rw [hFnhTo, hRemTo] at c
        have hTot := H.2.2.2.2.2.2.2.2.2.2.2.1
        have hLe := faceSumHes_take_le faces' (f.toNat + 1)
        rw [faceSumHes_take_succ faces' f.toNat hfLt, ← hSumEq] at hLe; omega) fun hSumNextLe => ?_
      rw [hSidTo, hNsTo] at hSidOk; rw [hFnhTo, h3To] at hFnhOk
      rw [hFheTo, hNhTo] at hFheOk; rw [hFnhTo, hRemTo] at hSumNextLe
      have hFheLt : fc.firstHe < hes'.length := hHLen ▸ hFheOk
      refine wt_wp_add64_vv ?_
      rcases heRo_at_ofNat hHArr' hfhe64 hFheLt with
        ⟨_, _, _, h0nx64, _, h0fc64, _, _, _, _, _, l0nx, _, l0fc, _, _⟩
      refine wt_wp_ld_idx l0fc ?_
      refine wt_wp_ne_vv (fun c => hFail fun H => by
        rcases ((H.2.2.2.2.2.2.2.2.2.2.2.2.1 f.toNat hfLt).2.2.2.2 0 (by omega)).2 with ⟨_, hFc0⟩
        exact wt_ne_bv h0fc64 c hFc0) fun hFc0Bv => ?_
      have hFc0Ok : (hes'[fc.firstHe]'hFheLt).face = f.toNat := watertight_nat_bv h0fc64 hFc0Bv
      refine wt_wp_ld_idx l0nx ?_
      apply wp_while_record_pure (proj := fun st : BitVec 64 × BitVec 64 => (st.1, st.2, ()))
        (μ := fun st => fc.nHes - st.2.toNat)
        (Inv := fun st => 1 ≤ st.2.toNat ∧ st.2.toNat ≤ fc.nHes ∧
          st.1.toNat = vkFilletHeWalk hes' fc.firstHe st.2.toNat ∧
          ∀ j, j < st.2.toNat → (0 < j → vkFilletHeWalk hes' fc.firstHe j ≠ fc.firstHe) ∧
            ∃ hc : vkFilletHeWalk hes' fc.firstHe j < hes'.length,
              (hes'[vkFilletHeWalk hes' fc.firstHe j]'hc).face = f.toNat)
      · intro JK hJK
        refine hJK (BitVec.ofNat 64 (hes'[fc.firstHe]'hFheLt).next, 1)
          ⟨by dsimp only; rw [h1To]; decide,
           by dsimp only [fc] at hFnhOk ⊢; rw [h1To]; omega,
           by dsimp only; rw [vkFillet_bv64_ofNat_toNat h0nx64]
              exact heWalk_step_eq (k := 0) hFheLt,
           fun j hj => ?_⟩
        dsimp only at hj; rw [h1To] at hj; have hj0 : j = 0 := by omega
        subst hj0; exact ⟨fun h => absurd h (Nat.lt_irrefl 0), hFheLt, hFc0Ok⟩
      intro JK ⟨cur, k⟩ ⟨hkGe1, hkLe, hCurEq, hPreK⟩ ihK
      dsimp only [Blocks.get] at hkGe1 hkLe hCurEq hPreK ⊢
      refine wt_wp_ult_vv (fun hkLtBv => ?_) (fun hkGeBv => ?_)
      · have hkLt : k.toNat < fc.nHes := by
          dsimp only at hkLtBv; rw [hFnhTo] at hkLtBv; exact hkLtBv
        have hCurLt : cur.toNat < hes'.length := hCurEq ▸ heWalk_lt hAllH hFheLt k.toNat
        rcases heRo_at_bv hHArr' cur hCurLt with ⟨_, _, _, hcnx64, _, hcfc64, _, _,
          _, _, _, lcnx, _, lcfc, _, _⟩
        refine wt_wp_eq_vv (fun c => hFail fun H => by
          have hP := (H.2.2.2.2.2.2.2.2.2.2.2.2.1 f.toNat hfLt).2.2.2.2 k.toNat hkLt
          have hEq := congrArg BitVec.toNat c; rw [hCurEq, hFheTo] at hEq
          exact hP.1 (by omega) hEq) fun hCurNe => ?_
        refine wt_wp_ld_idx lcfc ?_
        refine wt_wp_ne_vv (fun c => hFail fun H => by
          rcases ((H.2.2.2.2.2.2.2.2.2.2.2.2.1 f.toNat hfLt).2.2.2.2 k.toNat hkLt).2 with
            ⟨hc', hFcEq⟩
          have hIdxEq : hes'[cur.toNat]'hCurLt =
              hes'[vkFilletHeWalk hes' fc.firstHe k.toNat]'hc' := by congr 1
          exact wt_ne_bv hcfc64 c (by rw [hIdxEq, hFcEq])) fun hFcEqBv => ?_
        refine wt_wp_ld_idx lcnx ?_; refine wt_wp_add64_vi ?_
        have hWalkLt : vkFilletHeWalk hes' fc.firstHe k.toNat < hes'.length :=
          heWalk_lt hAllH hFheLt k.toNat
        have hStepK := vkFillet_bv64_add1_toNat (x := k)
          (by dsimp only [fc] at hkLt; omega)
        refine ihK (BitVec.ofNat 64 (hes'[cur.toNat]'hCurLt).next, k + 1)
          (by dsimp only; rw [hStepK]; exact Nat.sub_succ_lt_self fc.nHes k.toNat hkLt)
          ⟨by dsimp only; rw [hStepK]; omega, by dsimp only; rw [hStepK]; omega, by
            dsimp only; rw [hStepK, vkFillet_bv64_ofNat_toNat hcnx64, ← heWalk_step_eq hWalkLt]
            congr 2,
           fun j hj => ?_⟩
        dsimp only at hj; rw [hStepK] at hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact hPreK j hlt
        · refine ⟨fun _ hEq => hCurNe (BitVec.eq_of_toNat_eq (by rw [hCurEq, hFheTo, hEq])),
            hWalkLt, ?_⟩
          have hIdxEq : hes'[cur.toNat]'hCurLt =
              hes'[vkFilletHeWalk hes' fc.firstHe k.toNat]'hWalkLt := by congr 1
          rw [← hIdxEq]; exact watertight_nat_bv hcfc64 hFcEqBv
      · have hkEnd : k.toNat = fc.nHes := by
          dsimp only [fc] at hkLe hkGeBv ⊢; rw [hFnhTo] at hkGeBv; omega
        rw [hkEnd] at hCurEq hPreK
        refine wt_wp_ne_vv (fun c => hFail fun H => by
          have hCyc := (H.2.2.2.2.2.2.2.2.2.2.2.2.1 f.toNat hfLt).2.2.2.1
          exact c (BitVec.eq_of_toNat_eq (by rw [hCurEq, hFheTo, hCyc]))) fun hCurEnd => ?_
        refine wt_wp_add64_vi ?_
        have hCycOk : vkFilletHeWalk hes' fc.firstHe fc.nHes = fc.firstHe := by
          have hEq := congrArg BitVec.toNat hCurEnd; rwa [hCurEq, hFheTo] at hEq
        have hStepF := vkFillet_bv64_add1_toNat (x := f) (by omega)
        have hSumNextBv : (sumF + BitVec.ofNat 64 fc.nHes).toNat =
            vkFilletFaceSumHes (faces'.take (f.toNat + 1)) := by
          rw [BitVec.toNat_add, hFnhTo, Nat.mod_eq_of_lt (by omega),
            faceSumHes_take_succ faces' f.toNat hfLt, hSumEq]
        refine ihF (f + 1, sumF + BitVec.ofNat 64 fc.nHes)
          (by dsimp only; rw [hStepF]; exact Nat.sub_succ_lt_self faces'.length f.toNat hfLt)
          ⟨by dsimp only; omega, by dsimp only; rwa [hStepF],
           by dsimp only; rw [hSumNextBv, faceSumHes_take_succ faces' f.toNat hfLt]; omega,
           fun j hj hjL => ?_⟩
        dsimp only at hj; rw [hStepF] at hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact hPreF j hlt hjL
        · exact ⟨hSidOk, hFnhOk, hFheOk, hCycOk, hPreK⟩
    · have hfEnd : f.toNat = faces'.length := by
        dsimp only at hfGeBv; rw [hNfTo, hFLen] at hfGeBv; omega
      rw [hfEnd] at hSumEq hPreF; rw [List.take_length] at hSumEq
      refine wt_wp_ne_vv (fun c => hFail fun H => by
        have hTot := H.2.2.2.2.2.2.2.2.2.2.2.1
        exact c (BitVec.eq_of_toNat_eq (by rw [hSumEq, hNhTo, hTot]))) fun hSumEqBv => ?_
      have hSumTot : vkFilletFaceSumHes faces' = cnt.nHes := by
        have hEq := congrArg BitVec.toNat hSumEqBv; rwa [hSumEq, hNhTo] at hEq
      exact hDone hSumTot hPreF

/-! ## 3. Function 11: `vkFillet_write_he_wp` -/

public theorem vkFillet_write_he_wp (Γ : Env) :
    ∀ xs m Q X, vkFilletWriteHeSpec xs m Q X →
      Func.wp Γ brep_vkfillet_write_he.body xs m Q X := by
  dsimp only [brep_vkfillet_write_he]
  rintro ⟨hesPtr, idxBv, w0, w1, w2, w3, ⟨⟩⟩ m Q X ⟨R, hm0, hQ⟩
  let p := hesPtr + BitVec.ofNat 64 (64 * idxBv.toNat)
  let he : VkFilletHeModel :=
    ⟨ (w0 &&& 0xFFFFFFFF#64).toNat, (w0 >>> 32#64).toNat
    , (w1 &&& 0xFFFFFFFF#64).toNat, (w1 >>> 32#64).toNat
    , (w2 &&& 0xFFFFFFFF#64).toNat, (w2 >>> 32#64).toNat
    , (w3 &&& 0xFFFFFFFF#64).toNat, (w3 >>> 32#64).toNat ⟩
  obtain ⟨mA, mB, hu, hdj, ⟨ws, hlen, harr⟩, hB⟩ := sep_iff.mp hm0
  have hmArr : (array64 p ws ⋆ R) m := sep_iff.mpr ⟨mA, mB, hu, hdj, harr, hB⟩
  let vs : List (BitVec 64) :=
    [ w0 &&& 0xFFFFFFFF#64, w0 >>> 32#64, w1 &&& 0xFFFFFFFF#64, w1 >>> 32#64
    , w2 &&& 0xFFFFFFFF#64, w2 >>> 32#64, w3 &&& 0xFFFFFFFF#64, w3 >>> 32#64 ]
  obtain ⟨hStOk, hmFin⟩ := vkFillet_array64_storeSeq0 (vs := vs) (by simp [vs, hlen]) hmArr
  clear hmArr harr hm0
  simp only [vs, vkFilletStoreSeqOk, vkFilletStoreSeq, BitVec.add_zero] at hStOk hmFin
  rcases hStOk with ⟨o0, o1, o2, o3, o4, o5, o6, o7, _⟩
  have hPeq : hesPtr + idxBv * (64 : BitVec 64) = p := vkFillet_bv64_mul_stride 64 hesPtr idxBv
  unfold Func.wp brep_vkfillet_write_he_body
  sym =>
  fsteps_nogrp; ftactic => (dsimp only; rw [hPeq]; apply vkFillet_wp_store64 o0)
  fsteps_nogrp; ftactic => (dsimp only; apply vkFillet_wp_store64 o1)
  fsteps_nogrp; ftactic => (dsimp only; apply vkFillet_wp_store64 o2)
  fsteps_nogrp; ftactic => (dsimp only; apply vkFillet_wp_store64 o3)
  fsteps_nogrp; ftactic => (dsimp only; apply vkFillet_wp_store64 o4)
  fsteps_nogrp; ftactic => (dsimp only; apply vkFillet_wp_store64 o5)
  fsteps_nogrp; ftactic => (dsimp only; apply vkFillet_wp_store64 o6)
  fsteps_nogrp; ftactic => (dsimp only; apply vkFillet_wp_store64 o7)
  fsteps_nogrp; ftactic =>
  obtain ⟨m1, m2, hu', hdj', hA', hB'⟩ := sep_iff.mp hmFin
  refine sep_iff.mpr ⟨m1, m2, hu', hdj', ?_, hB'⟩
  have hOf : ∀ x : BitVec 64, BitVec.ofNat 64 x.toNat = x := fun x =>
    BitVec.eq_of_toNat_eq (vkFillet_bv64_ofNat_toNat x.isLt)
  refine ⟨(w0 &&& 0xFFFFFFFF#64).isLt, (w0 >>> 32#64).isLt,
    (w1 &&& 0xFFFFFFFF#64).isLt, (w1 >>> 32#64).isLt,
    (w2 &&& 0xFFFFFFFF#64).isLt, (w2 >>> 32#64).isLt,
    (w3 &&& 0xFFFFFFFF#64).isLt, (w3 >>> 32#64).isLt, ?_⟩
  simpa only [he, hOf] using hA'

/-! ## 3b. Function 11b: `vkFillet_write_plane_wp` -/

public theorem vkFillet_write_plane_wp (Γ : Env) :
    ∀ xs m Q X, vkFilletWritePlaneSpec xs m Q X →
      Func.wp Γ brep_vkfillet_write_plane.body xs m Q X := by
  dsimp only [brep_vkfillet_write_plane]
  rintro ⟨surfsPtr, idxBv, oxBv, oyBv, ozBv, dirBv, ⟨⟩⟩ m Q X
    ⟨ox, oy, oz, R, hoxR, hoyR, hozR, rfl, rfl, rfl, hDir, hm0, hQ⟩
  have hDirCases : ∃ d : Nat, dirBv = BitVec.ofNat 64 d ∧
      (d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5) := by
    match hd : dirBv.toNat, hDir with
    | 0, _ => exact ⟨0, BitVec.eq_of_toNat_eq hd, Or.inl rfl⟩
    | 1, _ => exact ⟨1, BitVec.eq_of_toNat_eq hd, Or.inr (Or.inl rfl)⟩
    | 2, _ => exact ⟨2, BitVec.eq_of_toNat_eq hd, Or.inr (Or.inr (Or.inl rfl))⟩
    | 3, _ => exact ⟨3, BitVec.eq_of_toNat_eq hd, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
    | 4, _ => exact ⟨4, BitVec.eq_of_toNat_eq hd, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
    | 5, _ => exact ⟨5, BitVec.eq_of_toNat_eq hd, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩
  have h0R : vkFilletInI64Range 0 := ⟨by decide, by decide⟩
  have h1R : vkFilletInI64Range 1 := ⟨by decide, by decide⟩
  have hm1R : vkFilletInI64Range (-1) := ⟨by decide, by decide⟩
  have hK0 : (0 : Nat) < 2 ^ 64 := by decide
  have hK1 : (1 : Nat) < 2 ^ 64 := by decide
  have hPeq : surfsPtr + idxBv * (128 : BitVec 64) =
      surfsPtr + BitVec.ofNat 64 (128 * idxBv.toNat) := by
    change surfsPtr + idxBv * 128#64 = _; exact vkFillet_bv64_mul_stride 128 surfsPtr idxBv
  unfold Func.wp brep_vkfillet_write_plane_body
  rcases hDirCases with ⟨d, rfl, hd⟩
  rcases hd with hd | hd | hd | hd | hd | hd <;> (
    obtain ⟨hSt, hmFin⟩ := vkFillet_surfSlot_store
      (vkFilletPlaneSurfOfDir ox oy oz d)
      (by rw [hd]; exact hK1) (by rw [hd]; exact h1R)
      (by rw [hd]; exact hoxR) (by rw [hd]; exact hoyR) (by rw [hd]; exact hozR)
      (by rw [hd]; dsimp [vkFilletPlaneSurfOfDir]; first | exact h0R | exact h1R | exact hm1R)
      (by rw [hd]; dsimp [vkFilletPlaneSurfOfDir]; first | exact h0R | exact h1R | exact hm1R)
      (by rw [hd]; dsimp [vkFilletPlaneSurfOfDir]; first | exact h0R | exact h1R | exact hm1R)
      (by rw [hd]; dsimp [vkFilletPlaneSurfOfDir]; first | exact h0R | exact h1R)
      (by rw [hd]; dsimp [vkFilletPlaneSurfOfDir]; first | exact h0R | exact h1R)
      (by rw [hd]; exact h0R) (by rw [hd]; exact h0R) (by rw [hd]; exact h0R)
      (by rw [hd]; exact h0R) (by rw [hd]; exact h0R) (by rw [hd]; exact hK0) hm0
    rw [hd] at hSt hmFin hQ ⊢
    simp only [vkFilletStoreSeqOk, BitVec.add_zero] at hSt
    simp only [vkFilletStoreSeq, BitVec.add_zero] at hmFin
    clear hm0
    obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, _⟩ := hSt
    sym =>
    fsteps_nogrp; ftactic => (dsimp only; rw [hPeq]; apply vkFillet_wp_store64_arg s0)
    fsteps_nogrp; ftactic => (dsimp only; apply vkFillet_wp_store64_arg s1)
    fsteps_nogrp; ftactic => (dsimp only; apply vkFillet_wp_store64_arg s2)
    fsteps_nogrp; ftactic => (dsimp only; apply vkFillet_wp_store64_arg s3)
    fsteps_nogrp; ftactic => (dsimp only; apply vkFillet_wp_store64_arg s4)
    fsteps_nogrp; ftactic => (dsimp only; apply vkFillet_wp_store64_arg s5)
    fsteps_nogrp; ftactic => (dsimp only; apply vkFillet_wp_store64_arg s6)
    fsteps_nogrp; ftactic => (dsimp only; apply vkFillet_wp_store64_arg s7)
    fsteps_nogrp; ftactic => (dsimp only; apply vkFillet_wp_store64_arg s8)
    fsteps_nogrp; ftactic => (dsimp only; apply vkFillet_wp_store64_arg s9)
    fsteps_nogrp; ftactic => (dsimp only; apply vkFillet_wp_store64_arg s10)
    fsteps_nogrp; ftactic => (dsimp only; apply vkFillet_wp_store64_arg s11)
    fsteps_nogrp; ftactic => (dsimp only; apply vkFillet_wp_store64_arg s12)
    fsteps_nogrp; ftactic => (dsimp only; apply vkFillet_wp_store64_arg s13)
    fsteps_nogrp; ftactic => (dsimp only; apply vkFillet_wp_store64_arg s14)
    fsteps_nogrp; ftactic => (dsimp only; apply vkFillet_wp_store64_arg s15)
    fsteps_nogrp; ftactic => exact hmFin)

/-! ## 4. Function 12: `vkFillet_emit_rbox_verts_wp` -/

private theorem rbox_corner_verts_in_i64 {b : VkFilletBoxModel} (hb : b.Valid) (c : Nat) :
    let ix : Int := (c % 2 : Nat); let iy : Int := ((c / 2) % 2 : Nat)
    let iz : Int := ((c / 4) % 2 : Nat)
    let bx := b.x0 + ix * (b.x1 - b.x0); let by_ := b.y0 + iy * (b.y1 - b.y0)
    let bz := b.z0 + iz * (b.z1 - b.z0)
    let sx := (2 * ix - 1) * b.r; let sy := (2 * iy - 1) * b.r; let sz := (2 * iz - 1) * b.r
    vkFilletInI64Range bx ∧ vkFilletInI64Range by_ ∧ vkFilletInI64Range bz ∧
    vkFilletInI64Range (bx + sx) ∧ vkFilletInI64Range (by_ + sy) ∧
    vkFilletInI64Range (bz + sz) := by
  dsimp only
  rcases hb with ⟨hx0, hx1, hy0, hy1, hz0, hz1, _, _, _, hr, _, _⟩
  unfold vkFilletInCoord vkFilletValidRadius vkFilletCoordBound vkFilletInI64Range at *
  have h01 : ∀ n : Nat, ((n % 2 : Nat) : Int) = 0 ∨ ((n % 2 : Nat) : Int) = 1 :=
    fun n => by omega
  rcases h01 c with hix | hix <;> rcases h01 (c / 2) with hiy | hiy <;>
    rcases h01 (c / 4) with hiz | hiz <;> simp only [hix, hiy, hiz] <;>
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem rboxVerts_len_prefix (b : VkFilletBoxModel) (n : Nat) :
    ((List.range n).flatMap (vkFilletRboxCornerVerts b)).length = 3 * n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp [vkFilletRboxCornerVerts]; omega

private theorem bv64_bit0_eq (c : BitVec 64) :
    c &&& (1 : BitVec 64) = BitVec.ofInt 64 (c.toNat % 2 : Nat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (1 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]
  change c.toNat % 2 = (BitVec.ofNat 64 (c.toNat % 2)).toNat
  rw [vkFillet_bv64_ofNat_toNat (by omega)]

private theorem bv64_bit1_eq (c : BitVec 64) :
    (c >>> (1 : Nat)) &&& (1 : BitVec 64) = BitVec.ofInt 64 ((c.toNat / 2) % 2 : Nat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one,
    show (1 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]
  change (c.toNat / 2) % 2 = (BitVec.ofNat 64 ((c.toNat / 2) % 2)).toNat
  rw [vkFillet_bv64_ofNat_toNat (by omega)]

private theorem bv64_bit2_eq (c : BitVec 64) :
    (c >>> (2 : Nat)) &&& (1 : BitVec 64) = BitVec.ofInt 64 ((c.toNat / 4) % 2 : Nat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    show (1 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]
  change (c.toNat / 4) % 2 = (BitVec.ofNat 64 ((c.toNat / 4) % 2)).toNat
  rw [vkFillet_bv64_ofNat_toNat (by omega)]

public theorem vkFillet_emit_rbox_verts_wp (Γ : Env) :
    ∀ xs m Q X, vkFilletEmitRboxVertsSpec xs m Q X →
      Func.wp Γ brep_vkfillet_emit_rbox_verts.body xs m Q X := by
  dsimp only [brep_vkfillet_emit_rbox_verts]
  rintro ⟨boxPtr, vertsPtr, ⟨⟩⟩ m Q X ⟨b, R, hbV, hm0, hRro, hQ⟩
  rcases vkFillet_boxRoAt_frame hm0 hRro with
    ⟨_, _, _, _, _, _, _, _, lx0, lx1, ly0, ly1, lz0, lz1, lr, _⟩
  have h8 : (8 : BitVec 64).toNat = 8 := rfl
  have hK0 : (0 : Nat) < 2 ^ 64 := by decide
  unfold Func.wp brep_vkfillet_emit_rbox_verts_body
  sym =>
  fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 lx0; clear lx0)
  fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 lx1; clear lx1)
  fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 ly0; clear ly0)
  fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 ly1; clear ly1)
  fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 lz0; clear lz0)
  fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 lz1; clear lz1)
  fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 lr; clear lr)
  fsteps_nogrp; ftactic =>
  floop_inv
    (inv := fun (c, ()) ml =>
      c.toNat ≤ 8 ∧
      (VkFilletVertArrayAt vertsPtr ((List.range c.toNat).flatMap (vkFilletRboxCornerVerts b)) ⋆
       VkFilletVertSlots (vertsPtr + BitVec.ofNat 64 (32 * (3 * c.toNat))) (24 - 3 * c.toNat) ⋆
       R) ml)
    (μ := fun (c, ()) => 8 - c.toNat)
  · fjump; refine ⟨Nat.zero_le _, ?_⟩
    have h0 : (0 : BitVec 64).toNat = 0 := rfl
    rw [h0]
    simp only [List.range_zero, List.flatMap_nil, VkFilletVertArrayAt, Nat.mul_zero,
      BitVec.add_zero, Nat.sub_zero]; fperm hm0
  rename_i ih hcLe hml
  sym =>
  fsteps_nogrp
  · ftactic =>
      have hcLt : c.toNat < 8 := by rw [h8] at hc; exact hc
      let xs := (List.range c.toNat).flatMap (vkFilletRboxCornerVerts b)
      have hxsLen : xs.length = 3 * c.toNat := rboxVerts_len_prefix b c.toNat
      have hB := rbox_corner_verts_in_i64 hbV c.toNat
      let ix : Int := (c.toNat % 2 : Nat); let iy : Int := ((c.toNat / 2) % 2 : Nat)
      let iz : Int := ((c.toNat / 4) % 2 : Nat)
      let bx := b.x0 + ix * (b.x1 - b.x0); let by_ := b.y0 + iy * (b.y1 - b.y0)
      let bz := b.z0 + iz * (b.z1 - b.z0)
      let sx := (2 * ix - 1) * b.r; let sy := (2 * iy - 1) * b.r; let sz := (2 * iz - 1) * b.r
      let v0 : VkFilletVertModel := ⟨bx + sx, by_, bz, 0⟩
      let v1 : VkFilletVertModel := ⟨bx, by_ + sy, bz, 0⟩
      let v2 : VkFilletVertModel := ⟨bx, by_, bz + sz, 0⟩
      rw [← hxsLen] at hml
      obtain ⟨hSt0, hm1⟩ := vkFillet_vertSlots_append_one (by omega : 0 < 24 - xs.length) v0
        hB.2.2.2.1 hB.2.1 hB.2.2.1 hK0 hml
      have hxs1 : (xs ++ [v0]).length = xs.length + 1 := by simp
      rw [← hxs1] at hm1
      obtain ⟨hSt1, hm2⟩ := vkFillet_vertSlots_append_one (by omega : 0 < 24 - xs.length - 1) v1
        hB.1 hB.2.2.2.2.1 hB.2.2.1 hK0 hm1
      have hxs2 : ((xs ++ [v0]) ++ [v1]).length = (xs ++ [v0]).length + 1 := by simp
      rw [← hxs2] at hm2
      obtain ⟨hSt2, hm3⟩ := vkFillet_vertSlots_append_one (by omega : 0 < 24 - xs.length - 1 - 1) v2
        hB.1 hB.2.1 hB.2.2.2.2.2 hK0 hm2
      simp only [vkFilletStoreSeqOk, vkFilletStoreSeq, BitVec.add_zero] at hSt0 hSt1 hSt2
      simp only [vkFilletStoreSeq, BitVec.add_zero] at hm1 hm2 hm3
      rcases hSt0 with ⟨a0, a1, a2, a3, _⟩
      rcases hSt1 with ⟨b0, b1, b2, b3, _⟩
      rcases hSt2 with ⟨c0, c1, c2, c3, _⟩
      have hk0 : vertsPtr + (c + c + c) * (32 : BitVec 64) =
          vertsPtr + BitVec.ofNat 64 (32 * xs.length) := by
        change vertsPtr + (c + c + c) * 32#64 = _
        rw [vkFillet_bv64_mul_stride 32, hxsLen]; congr 2
        simp only [BitVec.toNat_add]; omega
      have hk1 : vertsPtr + (c + c + c + (1 : BitVec 64)) * (32 : BitVec 64) =
          vertsPtr + BitVec.ofNat 64 (32 * (xs ++ [v0]).length) := by
        change vertsPtr + (c + c + c + (1 : BitVec 64)) * 32#64 = _
        rw [vkFillet_bv64_mul_stride 32, hxs1, hxsLen]; congr 2
        simp only [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl]; omega
      have hk2 : vertsPtr + (c + c + c + (2 : BitVec 64)) * (32 : BitVec 64) =
          vertsPtr + BitVec.ofNat 64 (32 * ((xs ++ [v0]) ++ [v1]).length) := by
        change vertsPtr + (c + c + c + (2 : BitVec 64)) * 32#64 = _
        rw [vkFillet_bv64_mul_stride 32, hxs2, hxs1, hxsLen]; congr 2
        simp only [BitVec.toNat_add, show (2 : BitVec 64).toNat = 2 from rfl]; omega
      have hBx : BitVec.ofInt 64 b.x0 + (c &&& (1 : BitVec 64)) *
          (BitVec.ofInt 64 b.x1 - BitVec.ofInt 64 b.x0) = BitVec.ofInt 64 bx := by
        rw [bv64_bit0_eq, vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_mul,
          vkFillet_bv64_ofInt_add]
      have hBy : BitVec.ofInt 64 b.y0 + ((c >>> (1 : Nat)) &&& (1 : BitVec 64)) *
          (BitVec.ofInt 64 b.y1 - BitVec.ofInt 64 b.y0) = BitVec.ofInt 64 by_ := by
        rw [bv64_bit1_eq, vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_mul,
          vkFillet_bv64_ofInt_add]
      have hBz : BitVec.ofInt 64 b.z0 + ((c >>> (2 : Nat)) &&& (1 : BitVec 64)) *
          (BitVec.ofInt 64 b.z1 - BitVec.ofInt 64 b.z0) = BitVec.ofInt 64 bz := by
        rw [bv64_bit2_eq, vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_mul,
          vkFillet_bv64_ofInt_add]
      have hSx : ((c &&& (1 : BitVec 64)) + (c &&& (1 : BitVec 64)) - (1 : BitVec 64)) *
          BitVec.ofInt 64 b.r = BitVec.ofInt 64 sx := by
        rw [bv64_bit0_eq, vkFillet_bv64_ofInt_add,
          show (1 : BitVec 64) = BitVec.ofInt 64 1 from rfl,
          vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_mul]
        congr 1; dsimp [sx]; congr 1; omega
      have hSy : (((c >>> (1 : Nat)) &&& (1 : BitVec 64)) +
          ((c >>> (1 : Nat)) &&& (1 : BitVec 64)) - (1 : BitVec 64)) *
          BitVec.ofInt 64 b.r = BitVec.ofInt 64 sy := by
        rw [bv64_bit1_eq, vkFillet_bv64_ofInt_add,
          show (1 : BitVec 64) = BitVec.ofInt 64 1 from rfl,
          vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_mul]
        congr 1; dsimp [sy]; congr 1; omega
      have hSz : (((c >>> (2 : Nat)) &&& (1 : BitVec 64)) +
          ((c >>> (2 : Nat)) &&& (1 : BitVec 64)) - (1 : BitVec 64)) *
          BitVec.ofInt 64 b.r = BitVec.ofInt 64 sz := by
        rw [bv64_bit2_eq, vkFillet_bv64_ofInt_add,
          show (1 : BitVec 64) = BitVec.ofInt 64 1 from rfl,
          vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_mul]
        congr 1; dsimp [sz]; congr 1; omega
      have hAddx : BitVec.ofInt 64 bx + BitVec.ofInt 64 sx = BitVec.ofInt 64 (bx + sx) :=
        vkFillet_bv64_ofInt_add _ _
      have hAddy : BitVec.ofInt 64 by_ + BitVec.ofInt 64 sy = BitVec.ofInt 64 (by_ + sy) :=
        vkFillet_bv64_ofInt_add _ _
      have hAddz : BitVec.ofInt 64 bz + BitVec.ofInt 64 sz = BitVec.ofInt 64 (bz + sz) :=
        vkFillet_bv64_ofInt_add _ _
      clear hml hm1 hm2
      sym =>
      fsteps_nogrp; ftactic => (dsimp only; rw [hk0, hBx, hSx, hAddx]; apply vkFillet_wp_store64 a0)
      fsteps_nogrp; ftactic => (dsimp only; rw [hk0, hBy]; apply vkFillet_wp_store64 a1)
      fsteps_nogrp; ftactic => (dsimp only; rw [hk0, hBz]; apply vkFillet_wp_store64 a2)
      fsteps_nogrp; ftactic => (dsimp only; rw [hk0]; apply vkFillet_wp_store64_arg a3)
      fsteps_nogrp; ftactic => (dsimp only; rw [hk1]; apply vkFillet_wp_store64 b0)
      fsteps_nogrp; ftactic => (dsimp only; rw [hk1, hSy, hAddy]; apply vkFillet_wp_store64 b1)
      fsteps_nogrp; ftactic => (dsimp only; rw [hk1]; apply vkFillet_wp_store64 b2)
      fsteps_nogrp; ftactic => (dsimp only; rw [hk1]; apply vkFillet_wp_store64_arg b3)
      fsteps_nogrp; ftactic => (dsimp only; rw [hk2]; apply vkFillet_wp_store64 c0)
      fsteps_nogrp; ftactic => (dsimp only; rw [hk2]; apply vkFillet_wp_store64 c1)
      fsteps_nogrp; ftactic => (dsimp only; rw [hk2, hSz, hAddz]; apply vkFillet_wp_store64 c2)
      fsteps_nogrp; ftactic => (dsimp only; rw [hk2]; apply vkFillet_wp_store64_arg c3)
      fsteps_nogrp
      · ftactic =>
          have h1 := vkFillet_bv64_add1_toNat (x := c) (by omega)
          rw [h1]; exact Nat.sub_succ_lt_self 8 c.toNat hcLt
      ftactic =>
      have hStep := vkFillet_bv64_add1_toNat (x := c) (by omega)
      refine ⟨by omega, ?_⟩
      rw [hStep, List.range_succ, List.flatMap_append]
      have hEqL : ((xs ++ [v0]) ++ [v1]) ++ [v2] =
          (List.range c.toNat).flatMap (vkFilletRboxCornerVerts b) ++
            [c.toNat].flatMap (vkFilletRboxCornerVerts b) := by
        simp only [xs, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          vkFilletRboxCornerVerts, v0, v1, v2, List.append_assoc]; rfl
      have hLen3 : ((xs ++ [v0]) ++ [v1]).length + 1 = 3 * (c.toNat + 1) := by omega
      have hRem3 : 24 - xs.length - 1 - 1 - 1 = 24 - 3 * (c.toNat + 1) := by omega
      rw [hEqL, hLen3, hRem3] at hm3; exact hm3
  ftactic =>
  have hcEnd : c.toNat = 8 := by rw [h8] at hc; omega
  rw [hcEnd] at hml
  simp only [Nat.sub_self, VkFilletVertSlots] at hml
  sym => fsteps_nogrp; ftactic =>
  unfold vkFilletRboxVerts; fperm hml

/-! ## 5. Function 13: `vkFillet_emit_rbox_surfs_wp` -/

private theorem rbox_box_arith_in_i64 {b : VkFilletBoxModel} (hb : b.Valid) :
    vkFilletInI64Range (b.x0 - b.r) ∧ vkFilletInI64Range (b.x1 + b.r) ∧
    vkFilletInI64Range (b.y0 - b.r) ∧ vkFilletInI64Range (b.y1 + b.r) ∧
    vkFilletInI64Range (b.z0 - b.r) ∧ vkFilletInI64Range (b.z1 + b.r) ∧
    vkFilletInI64Range (b.x1 - b.x0) ∧ vkFilletInI64Range (b.y1 - b.y0) ∧
    vkFilletInI64Range (b.z1 - b.z0) := by
  rcases hb with ⟨hx0, hx1, hy0, hy1, hz0, hz1, _, _, _, hr, _, _⟩
  unfold vkFilletInCoord vkFilletValidRadius vkFilletCoordBound vkFilletInI64Range at *
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega⟩

private theorem rbox_corner_coord_in_i64 {b : VkFilletBoxModel} (hb : b.Valid) (k : Nat) :
    let ix : Int := (k % 2 : Nat); let iy : Int := ((k / 2) % 2 : Nat)
    let iz : Int := ((k / 4) % 2 : Nat)
    vkFilletInI64Range (b.x0 + ix * (b.x1 - b.x0)) ∧
    vkFilletInI64Range (b.y0 + ix * (b.y1 - b.y0)) ∧
    vkFilletInI64Range (b.y0 + iy * (b.y1 - b.y0)) ∧
    vkFilletInI64Range (b.z0 + iy * (b.z1 - b.z0)) ∧
    vkFilletInI64Range (b.z0 + iz * (b.z1 - b.z0)) := by
  dsimp only
  rcases hb with ⟨hx0, hx1, hy0, hy1, hz0, hz1, _, _, _, _, _, _⟩
  unfold vkFilletInCoord vkFilletCoordBound vkFilletInI64Range at *
  have h01 : ∀ n : Nat, ((n % 2 : Nat) : Int) = 0 ∨ ((n % 2 : Nat) : Int) = 1 :=
    fun n => by omega
  rcases h01 k with h1 | h1 <;> rcases h01 (k / 2) with h2 | h2 <;>
    rcases h01 (k / 4) with h3 | h3 <;> simp only [h1, h2, h3] <;>
    refine ⟨by omega, by omega, by omega, by omega, by omega⟩

public theorem vkFillet_wp_let_add64 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a.val + b.val, ())) m) :
    wp Γ Q X (.let_ { sig := [i64, i64], code := .add i64, args := (a, b, ()) } k) m := by
  rw [wp_let]; exact h

public theorem vkFillet_wp_let_mul64 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a.val * b.val, ())) m) :
    wp Γ Q X (.let_ { sig := [i64, i64], code := .mul i64, args := (a, b, ()) } k) m := by
  rw [wp_let]; exact h

local macro "flet_eval" : tactic =>
  `(tactic| repeat first | apply vkFillet_wp_let_add64 | apply vkFillet_wp_let_mul64)

local macro "fstore1 " s:ident hp:ident : tactic =>
  `(tactic| (flet_eval; dsimp only [Arg.val]; rw [$hp:ident]; apply vkFillet_wp_store64_arg $s))

local macro "fstore1v " s:ident hp:ident hv:ident : tactic =>
  `(tactic| (
    flet_eval; dsimp only [Arg.val]; rw [$hp:ident]; try rw [$hv:ident]
    apply vkFillet_wp_store64_arg $s))

local macro "fstore16_surf " hok:ident hp:ident hx:ident hy:ident hz:ident : tactic =>
  `(tactic| (
    obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, _⟩ := $hok
    dsimp only; rw [$hp:ident]; apply vkFillet_wp_store64_arg s0
    fstore1 s1 $hp; fstore1v s2 $hp $hx; fstore1v s3 $hp $hy; fstore1v s4 $hp $hz
    fstore1 s5 $hp; fstore1 s6 $hp; fstore1 s7 $hp; fstore1 s8 $hp; fstore1 s9 $hp
    fstore1 s10 $hp; fstore1 s11 $hp; fstore1 s12 $hp; fstore1 s13 $hp
    fstore1 s14 $hp; fstore1 s15 $hp))

public theorem vkFillet_emit_rbox_surfs_wp (Γ : Env)
    (hWritePl : Γ.Has "brep_vkfillet_write_plane" vkFilletWritePlaneSpec) :
    ∀ xs m Q X, vkFilletEmitRboxSurfsSpec xs m Q X →
      Func.wp Γ brep_vkfillet_emit_rbox_surfs.body xs m Q X := by
  dsimp only [brep_vkfillet_emit_rbox_surfs]
  rintro ⟨boxPtr, surfsPtr, ⟨⟩⟩ m Q X ⟨b, R, hbV, hm0, hRro, hQ⟩
  rcases vkFillet_boxRoAt_frame hm0 hRro with ⟨hx0R, hx1R, hy0R, hy1R, hz0R, hz1R, hrR, _,
    lx0, lx1, ly0, ly1, lz0, lz1, lr, _⟩
  have hAr := rbox_box_arith_in_i64 hbV
  have h0R : vkFilletInI64Range 0 := ⟨by decide, by decide⟩
  have h1R : vkFilletInI64Range 1 := ⟨by decide, by decide⟩
  have hK1 : (1 : Nat) < 2 ^ 64 := by decide
  have hK2 : (2 : Nat) < 2 ^ 64 := by decide
  have hK4 : (4 : Nat) < 2 ^ 64 := by decide
  have h0Bv : (0 : BitVec 64).toNat = 0 := rfl
  have h4Bv : (4 : BitVec 64).toNat = 4 := rfl
  have h8Bv : (8 : BitVec 64).toNat = 8 := rfl
  have hP0 : (VkFilletSurfArrayAt surfsPtr [] ⋆
      VkFilletSurfSlots (surfsPtr + BitVec.ofNat 64 (128 * 0)) 26 ⋆ R) m := by
    simp only [VkFilletSurfArrayAt, Nat.mul_zero, BitVec.add_zero]; fperm hm0
  clear hm0
  unfold Func.wp brep_vkfillet_emit_rbox_surfs_body
  sym =>
  fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 lx0; clear lx0)
  fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 lx1; clear lx1)
  fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 ly0; clear ly0)
  fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 ly1; clear ly1)
  fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 lz0; clear lz0)
  fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 lz1; clear lz1)
  fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 lr; clear lr)
  fsteps_nogrp; ftactic =>
  apply vkFillet_call_write_plane_append hWritePl hP0 rfl (by decide) (by simp)
    b.x0 b.y0 (b.z0 - b.r) hx0R hy0R hAr.2.2.2.2.1 rfl rfl
    (by dsimp only [Arg.val]; exact vkFillet_bv64_ofInt_sub _ _) (by decide)
  intro _ m1; clear hP0
  sym => fsteps_nogrp; ftactic =>
  apply vkFillet_call_write_plane_append hWritePl m1 rfl (by decide) (by simp)
    b.x0 b.y0 (b.z1 + b.r) hx0R hy0R hAr.2.2.2.2.2.1 rfl rfl
    (by dsimp only [Arg.val]; exact vkFillet_bv64_ofInt_add _ _) (by decide)
  intro _ m2; clear m1
  sym => fsteps_nogrp; ftactic =>
  apply vkFillet_call_write_plane_append hWritePl m2 rfl (by decide) (by simp)
    b.x0 (b.y0 - b.r) b.z0 hx0R hAr.2.2.1 hz0R rfl
    (by dsimp only [Arg.val]; exact vkFillet_bv64_ofInt_sub _ _) rfl (by decide)
  intro _ m3; clear m2
  sym => fsteps_nogrp; ftactic =>
  apply vkFillet_call_write_plane_append hWritePl m3 rfl (by decide) (by simp)
    b.x0 (b.y1 + b.r) b.z0 hx0R hAr.2.2.2.1 hz0R rfl
    (by dsimp only [Arg.val]; exact vkFillet_bv64_ofInt_add _ _) rfl (by decide)
  intro _ m4; clear m3
  sym => fsteps_nogrp; ftactic =>
  apply vkFillet_call_write_plane_append hWritePl m4 rfl (by decide) (by simp)
    (b.x0 - b.r) b.y0 b.z0 hAr.1 hy0R hz0R
    (by dsimp only [Arg.val]; exact vkFillet_bv64_ofInt_sub _ _) rfl rfl (by decide)
  intro _ m5; clear m4
  sym => fsteps_nogrp; ftactic =>
  apply vkFillet_call_write_plane_append hWritePl m5 rfl (by decide) (by simp)
    (b.x1 + b.r) b.y0 b.z0 hAr.2.1 hy0R hz0R
    (by dsimp only [Arg.val]; exact vkFillet_bv64_ofInt_add _ _) rfl rfl (by decide)
  intro _ m6; clear m5
  have m6' : (VkFilletSurfArrayAt surfsPtr (vkFilletRboxPlaneSurfs b) ⋆
      VkFilletSurfSlots (surfsPtr + BitVec.ofNat 64 (128 * 6)) 20 ⋆ R) _ := m6
  clear m6
  have hTriv : (0 : Nat) = 0 := rfl
  sym => fsteps_nogrp; ftactic =>
  -- Loop 1: 4 Z-cylinders (6..9)
  floop_inv
    (inv := fun (qz, ()) ml =>
      qz.toNat ≤ 4 ∧
      (VkFilletSurfArrayAt surfsPtr (vkFilletRboxPlaneSurfs b ++
        (List.range qz.toNat).map (vkFilletRboxZCylSurf b)) ⋆
       VkFilletSurfSlots (surfsPtr + BitVec.ofNat 64 (128 * (6 + qz.toNat))) (20 - qz.toNat) ⋆
       R) ml)
    (μ := fun (qz, ()) => 4 - qz.toNat)
  · fjump; refine ⟨Nat.zero_le _, ?_⟩
    rw [h0Bv]
    simpa only [List.range_zero, List.map_nil, List.append_nil, Nat.add_zero, Nat.sub_zero]
      using m6'
  rename_i ih1 hqzLe hml1
  sym =>
  fsteps_nogrp
  · ftactic =>
      have hqzLt : qz.toNat < 4 := by rw [h4Bv] at hc; exact hc
      let xs := vkFilletRboxPlaneSurfs b ++ (List.range qz.toNat).map (vkFilletRboxZCylSurf b)
      have hxsLen : xs.length = 6 + qz.toNat := by simp [xs, vkFilletRboxPlaneSurfs]; omega
      have hC := rbox_corner_coord_in_i64 hbV qz.toNat
      have hOxR : vkFilletInI64Range (b.x0 + (qz.toNat % 2 : Nat) * (b.x1 - b.x0)) := hC.1
      have hOyR : vkFilletInI64Range (b.y0 + ((qz.toNat / 2) % 2 : Nat) * (b.y1 - b.y0)) := hC.2.2.1
      rw [← hxsLen] at hml1
      obtain ⟨st, hm'⟩ := vkFillet_surfSlots_append_one (by omega : 0 < 20 - qz.toNat)
        (vkFilletRboxZCylSurf b qz.toNat) hK2 h1R hOxR hOyR hz0R h0R h0R h1R h1R h0R h0R
        hrR h0R hz0R hz1R hK1 hml1
      simp only [vkFilletStoreSeqOk, BitVec.add_zero] at st
      simp only [vkFilletStoreSeq, BitVec.add_zero] at hm'
      have hPtr : surfsPtr + ((6 : BitVec 64) + qz) * (128 : BitVec 64) =
          surfsPtr + BitVec.ofNat 64 (128 * xs.length) := by
        change surfsPtr + ((6 : BitVec 64) + qz) * 128#64 = _
        rw [vkFillet_bv64_mul_stride 128, hxsLen]; congr 2
        rw [BitVec.toNat_add, show (6 : BitVec 64).toNat = 6 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hOx : BitVec.ofInt 64 b.x0 + (qz &&& (1 : BitVec 64)) *
          (BitVec.ofInt 64 b.x1 - BitVec.ofInt 64 b.x0) =
          BitVec.ofInt 64 (vkFilletRboxZCylSurf b qz.toNat).ox := by
        rw [bv64_bit0_eq, vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_mul,
          vkFillet_bv64_ofInt_add]; rfl
      have hOy : BitVec.ofInt 64 b.y0 + (qz >>> (1 : Nat)) *
          (BitVec.ofInt 64 b.y1 - BitVec.ofInt 64 b.y0) =
          BitVec.ofInt 64 (vkFilletRboxZCylSurf b qz.toNat).oy := by
        have hsr : qz >>> (1 : Nat) = BitVec.ofInt 64 ((qz.toNat / 2) % 2 : Nat) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
          change qz.toNat / 2 = (BitVec.ofNat 64 ((qz.toNat / 2) % 2)).toNat
          rw [vkFillet_bv64_ofNat_toNat (by omega)]; omega
        rw [hsr, vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_add]; rfl
      clear hml1
      fstore16_surf st hPtr hOx hOy hTriv
      sym =>
      fsteps_nogrp
      · ftactic =>
          have h1 := vkFillet_bv64_add1_toNat (x := qz) (by omega)
          rw [h1]; exact Nat.sub_succ_lt_self 4 qz.toNat hqzLt
      ftactic =>
      have hStep := vkFillet_bv64_add1_toNat (x := qz) (by omega)
      refine ⟨by omega, ?_⟩
      rw [hStep, List.range_succ, List.map_append, List.map_singleton, ← List.append_assoc]
      have hL : xs.length + 1 = 6 + (qz.toNat + 1) := by omega
      have hR' : 20 - qz.toNat - 1 = 20 - (qz.toNat + 1) := by omega
      rw [hL, hR'] at hm'; exact hm'
  ftactic =>
  have hqzEnd : qz.toNat = 4 := by rw [h4Bv] at hc; omega
  rw [hqzEnd] at hml1; clear ih1 hqzLe hqzEnd hc
  sym => fsteps_nogrp; ftactic =>
  -- Loop 2: 4 X-cylinders (10..13)
  let pref1 := vkFilletRboxPlaneSurfs b ++ (List.range 4).map (vkFilletRboxZCylSurf b)
  floop_inv
    (inv := fun (qx, ()) ml =>
      qx.toNat ≤ 4 ∧
      (VkFilletSurfArrayAt surfsPtr (pref1 ++ (List.range qx.toNat).map (vkFilletRboxXCylSurf b)) ⋆
       VkFilletSurfSlots (surfsPtr + BitVec.ofNat 64 (128 * (10 + qx.toNat))) (16 - qx.toNat) ⋆
       R) ml)
    (μ := fun (qx, ()) => 4 - qx.toNat)
  · fjump; refine ⟨Nat.zero_le _, ?_⟩
    rw [h0Bv]
    simpa only [pref1, List.range_zero, List.map_nil, List.append_nil, Nat.add_zero,
      Nat.sub_zero] using hml1
  rename_i ih2 hqxLe hml2
  sym =>
  fsteps_nogrp
  · ftactic =>
      have hqxLt : qx.toNat < 4 := by rw [h4Bv] at hc; exact hc
      let xs := pref1 ++ (List.range qx.toNat).map (vkFilletRboxXCylSurf b)
      have hxsLen : xs.length = 10 + qx.toNat := by simp [xs, pref1, vkFilletRboxPlaneSurfs]; omega
      have hC := rbox_corner_coord_in_i64 hbV qx.toNat
      have hOyR : vkFilletInI64Range (b.y0 + (qx.toNat % 2 : Nat) * (b.y1 - b.y0)) := hC.2.1
      have hOzR : vkFilletInI64Range
          (b.z0 + ((qx.toNat / 2) % 2 : Nat) * (b.z1 - b.z0)) := hC.2.2.2.1
      rw [← hxsLen] at hml2
      obtain ⟨st, hm'⟩ := vkFillet_surfSlots_append_one (by omega : 0 < 16 - qx.toNat)
        (vkFilletRboxXCylSurf b qx.toNat) hK2 h1R hx0R hOyR hOzR h1R h0R h0R h0R h1R h0R
        hrR h0R hx0R hx1R hK1 hml2
      simp only [vkFilletStoreSeqOk, BitVec.add_zero] at st
      simp only [vkFilletStoreSeq, BitVec.add_zero] at hm'
      have hPtr : surfsPtr + ((10 : BitVec 64) + qx) * (128 : BitVec 64) =
          surfsPtr + BitVec.ofNat 64 (128 * xs.length) := by
        change surfsPtr + ((10 : BitVec 64) + qx) * 128#64 = _
        rw [vkFillet_bv64_mul_stride 128, hxsLen]; congr 2
        rw [BitVec.toNat_add, show (10 : BitVec 64).toNat = 10 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hOy : BitVec.ofInt 64 b.y0 + (qx &&& (1 : BitVec 64)) *
          (BitVec.ofInt 64 b.y1 - BitVec.ofInt 64 b.y0) =
          BitVec.ofInt 64 (vkFilletRboxXCylSurf b qx.toNat).oy := by
        rw [bv64_bit0_eq, vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_mul,
          vkFillet_bv64_ofInt_add]; rfl
      have hOz : BitVec.ofInt 64 b.z0 + (qx >>> (1 : Nat)) *
          (BitVec.ofInt 64 b.z1 - BitVec.ofInt 64 b.z0) =
          BitVec.ofInt 64 (vkFilletRboxXCylSurf b qx.toNat).oz := by
        have hsr : qx >>> (1 : Nat) = BitVec.ofInt 64 ((qx.toNat / 2) % 2 : Nat) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
          change qx.toNat / 2 = (BitVec.ofNat 64 ((qx.toNat / 2) % 2)).toNat
          rw [vkFillet_bv64_ofNat_toNat (by omega)]; omega
        rw [hsr, vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_add]; rfl
      clear hml2
      fstore16_surf st hPtr hTriv hOy hOz
      sym =>
      fsteps_nogrp
      · ftactic =>
          have h1 := vkFillet_bv64_add1_toNat (x := qx) (by omega)
          rw [h1]; exact Nat.sub_succ_lt_self 4 qx.toNat hqxLt
      ftactic =>
      have hStep := vkFillet_bv64_add1_toNat (x := qx) (by omega)
      refine ⟨by omega, ?_⟩
      rw [hStep, List.range_succ, List.map_append, List.map_singleton, ← List.append_assoc]
      have hL : xs.length + 1 = 10 + (qx.toNat + 1) := by omega
      have hR' : 16 - qx.toNat - 1 = 16 - (qx.toNat + 1) := by omega
      rw [hL, hR'] at hm'; exact hm'
  ftactic =>
  have hqxEnd : qx.toNat = 4 := by rw [h4Bv] at hc; omega
  rw [hqxEnd] at hml2; clear ih2 hqxLe hqxEnd hc
  sym => fsteps_nogrp; ftactic =>
  -- Loop 3: 4 Y-cylinders (14..17)
  let pref2 := pref1 ++ (List.range 4).map (vkFilletRboxXCylSurf b)
  floop_inv
    (inv := fun (qy, ()) ml =>
      qy.toNat ≤ 4 ∧
      (VkFilletSurfArrayAt surfsPtr (pref2 ++ (List.range qy.toNat).map (vkFilletRboxYCylSurf b)) ⋆
       VkFilletSurfSlots (surfsPtr + BitVec.ofNat 64 (128 * (14 + qy.toNat))) (12 - qy.toNat) ⋆
       R) ml)
    (μ := fun (qy, ()) => 4 - qy.toNat)
  · fjump; refine ⟨Nat.zero_le _, ?_⟩
    rw [h0Bv]
    simpa only [pref2, List.range_zero, List.map_nil, List.append_nil, Nat.add_zero,
      Nat.sub_zero] using hml2
  rename_i ih3 hqyLe hml3
  sym =>
  fsteps_nogrp
  · ftactic =>
      have hqyLt : qy.toNat < 4 := by rw [h4Bv] at hc; exact hc
      let xs := pref2 ++ (List.range qy.toNat).map (vkFilletRboxYCylSurf b)
      have hxsLen : xs.length = 14 + qy.toNat := by
        simp [xs, pref2, pref1, vkFilletRboxPlaneSurfs]; omega
      have hC := rbox_corner_coord_in_i64 hbV qy.toNat
      have hOxR : vkFilletInI64Range (b.x0 + (qy.toNat % 2 : Nat) * (b.x1 - b.x0)) := hC.1
      have hOzR : vkFilletInI64Range
          (b.z0 + ((qy.toNat / 2) % 2 : Nat) * (b.z1 - b.z0)) := hC.2.2.2.1
      rw [← hxsLen] at hml3
      obtain ⟨st, hm'⟩ := vkFillet_surfSlots_append_one (by omega : 0 < 12 - qy.toNat)
        (vkFilletRboxYCylSurf b qy.toNat) hK2 h1R hOxR hy0R hOzR h0R h1R h0R h0R h0R h1R
        hrR h0R hy0R hy1R hK1 hml3
      simp only [vkFilletStoreSeqOk, BitVec.add_zero] at st
      simp only [vkFilletStoreSeq, BitVec.add_zero] at hm'
      have hPtr : surfsPtr + ((14 : BitVec 64) + qy) * (128 : BitVec 64) =
          surfsPtr + BitVec.ofNat 64 (128 * xs.length) := by
        change surfsPtr + ((14 : BitVec 64) + qy) * 128#64 = _
        rw [vkFillet_bv64_mul_stride 128, hxsLen]; congr 2
        rw [BitVec.toNat_add, show (14 : BitVec 64).toNat = 14 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hOx : BitVec.ofInt 64 b.x0 + (qy &&& (1 : BitVec 64)) *
          (BitVec.ofInt 64 b.x1 - BitVec.ofInt 64 b.x0) =
          BitVec.ofInt 64 (vkFilletRboxYCylSurf b qy.toNat).ox := by
        rw [bv64_bit0_eq, vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_mul,
          vkFillet_bv64_ofInt_add]; rfl
      have hOz : BitVec.ofInt 64 b.z0 + (qy >>> (1 : Nat)) *
          (BitVec.ofInt 64 b.z1 - BitVec.ofInt 64 b.z0) =
          BitVec.ofInt 64 (vkFilletRboxYCylSurf b qy.toNat).oz := by
        have hsr : qy >>> (1 : Nat) = BitVec.ofInt 64 ((qy.toNat / 2) % 2 : Nat) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
          change qy.toNat / 2 = (BitVec.ofNat 64 ((qy.toNat / 2) % 2)).toNat
          rw [vkFillet_bv64_ofNat_toNat (by omega)]; omega
        rw [hsr, vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_mul, vkFillet_bv64_ofInt_add]; rfl
      clear hml3
      fstore16_surf st hPtr hOx hTriv hOz
      sym =>
      fsteps_nogrp
      · ftactic =>
          have h1 := vkFillet_bv64_add1_toNat (x := qy) (by omega)
          rw [h1]; exact Nat.sub_succ_lt_self 4 qy.toNat hqyLt
      ftactic =>
      have hStep := vkFillet_bv64_add1_toNat (x := qy) (by omega)
      refine ⟨by omega, ?_⟩
      rw [hStep, List.range_succ, List.map_append, List.map_singleton, ← List.append_assoc]
      have hL : xs.length + 1 = 14 + (qy.toNat + 1) := by omega
      have hR' : 12 - qy.toNat - 1 = 12 - (qy.toNat + 1) := by omega
      rw [hL, hR'] at hm'; exact hm'
  ftactic =>
  have hqyEnd : qy.toNat = 4 := by rw [h4Bv] at hc; omega
  rw [hqyEnd] at hml3; clear ih3 hqyLe hqyEnd hc
  sym => fsteps_nogrp; ftactic =>
  -- Loop 4: 8 corner octant-spheres (18..25)
  let pref3 := pref2 ++ (List.range 4).map (vkFilletRboxYCylSurf b)
  floop_inv
    (inv := fun (c, ()) ml =>
      c.toNat ≤ 8 ∧
      (VkFilletSurfArrayAt surfsPtr (pref3 ++ (List.range c.toNat).map (vkFilletRboxSphereSurf b)) ⋆
       VkFilletSurfSlots (surfsPtr + BitVec.ofNat 64 (128 * (18 + c.toNat))) (8 - c.toNat) ⋆
       R) ml)
    (μ := fun (c, ()) => 8 - c.toNat)
  · fjump; refine ⟨Nat.zero_le _, ?_⟩
    rw [h0Bv]
    simpa only [pref3, List.range_zero, List.map_nil, List.append_nil, Nat.add_zero,
      Nat.sub_zero] using hml3
  rename_i ih4 hcLe hml4
  sym =>
  fsteps_nogrp
  · ftactic =>
      have hcLt : c.toNat < 8 := by rw [h8Bv] at hc; exact hc
      let xs := pref3 ++ (List.range c.toNat).map (vkFilletRboxSphereSurf b)
      have hxsLen : xs.length = 18 + c.toNat := by
        simp [xs, pref3, pref2, pref1, vkFilletRboxPlaneSurfs]; omega
      have hC := rbox_corner_coord_in_i64 hbV c.toNat
      rw [← hxsLen] at hml4
      obtain ⟨st, hm'⟩ := vkFillet_surfSlots_append_one (by omega : 0 < 8 - c.toNat)
        (vkFilletRboxSphereSurf b c.toNat) hK4 h1R hC.1 hC.2.2.1 hC.2.2.2.2
        h0R h0R h1R h1R h0R h0R hrR h0R h0R h0R hK2 hml4
      simp only [vkFilletStoreSeqOk, BitVec.add_zero] at st
      simp only [vkFilletStoreSeq, BitVec.add_zero] at hm'
      have hPtr : surfsPtr + ((18 : BitVec 64) + c) * (128 : BitVec 64) =
          surfsPtr + BitVec.ofNat 64 (128 * xs.length) := by
        change surfsPtr + ((18 : BitVec 64) + c) * 128#64 = _
        rw [vkFillet_bv64_mul_stride 128, hxsLen]; congr 2
        rw [BitVec.toNat_add, show (18 : BitVec 64).toNat = 18 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hOx : BitVec.ofInt 64 b.x0 + (c &&& (1 : BitVec 64)) *
          (BitVec.ofInt 64 b.x1 - BitVec.ofInt 64 b.x0) =
          BitVec.ofInt 64 (vkFilletRboxSphereSurf b c.toNat).ox := by
        rw [bv64_bit0_eq, vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_mul,
          vkFillet_bv64_ofInt_add]; rfl
      have hOy : BitVec.ofInt 64 b.y0 + ((c >>> (1 : Nat)) &&& (1 : BitVec 64)) *
          (BitVec.ofInt 64 b.y1 - BitVec.ofInt 64 b.y0) =
          BitVec.ofInt 64 (vkFilletRboxSphereSurf b c.toNat).oy := by
        rw [bv64_bit1_eq, vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_mul,
          vkFillet_bv64_ofInt_add]; rfl
      have hOz : BitVec.ofInt 64 b.z0 + ((c >>> (2 : Nat)) &&& (1 : BitVec 64)) *
          (BitVec.ofInt 64 b.z1 - BitVec.ofInt 64 b.z0) =
          BitVec.ofInt 64 (vkFilletRboxSphereSurf b c.toNat).oz := by
        rw [bv64_bit2_eq, vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_mul,
          vkFillet_bv64_ofInt_add]; rfl
      clear hml4
      fstore16_surf st hPtr hOx hOy hOz
      sym =>
      fsteps_nogrp
      · ftactic =>
          have h1 := vkFillet_bv64_add1_toNat (x := c) (by omega)
          rw [h1]; exact Nat.sub_succ_lt_self 8 c.toNat hcLt
      ftactic =>
      have hStep := vkFillet_bv64_add1_toNat (x := c) (by omega)
      refine ⟨by omega, ?_⟩
      rw [hStep, List.range_succ, List.map_append, List.map_singleton, ← List.append_assoc]
      have hL : xs.length + 1 = 18 + (c.toNat + 1) := by omega
      have hR' : 8 - c.toNat - 1 = 8 - (c.toNat + 1) := by omega
      rw [hL, hR'] at hm'; exact hm'
  ftactic =>
  have hcEnd : c.toNat = 8 := by rw [h8Bv] at hc; omega
  rw [hcEnd] at hml4
  simp only [Nat.sub_self, VkFilletSurfSlots] at hml4
  sym => fsteps_nogrp; ftactic =>
  unfold vkFilletRboxSurfs; simp only [pref3, pref2, pref1] at hml4; fperm hml4

/-! ## 6. Function 14: `vkFillet_emit_rbox_topo_wp` -/

local macro "fstep_rbox_he " hW:ident hm:ident : tactic =>
  `(tactic| (
    have hTmp := $hm; clear $hm
    apply vkFillet_call_write_he_take $hW hTmp rfl rfl (by decide) rfl
    clear hTmp; intro _ $hm))

public theorem vkFillet_emit_rbox_planes_topo_wp (Γ : Env)
    (hWriteHe : Γ.Has "brep_vkfillet_write_he" vkFilletWriteHeSpec) :
    ∀ xs m Q X, vkFilletEmitRboxPlanesTopoSpec xs m Q X →
      Func.wp Γ brep_vkfillet_emit_rbox_planes_topo.body xs m Q X := by
  dsimp only [brep_vkfillet_emit_rbox_planes_topo]
  rintro ⟨facesPtr, hesPtr, ⟨⟩⟩ m Q X ⟨R, hm0, hQ⟩
  have h0Bv : (0 : BitVec 64).toNat = 0 := rfl
  have h6Bv : (6 : BitVec 64).toNat = 6 := rfl
  have h8Bv : (8 : BitVec 64).toNat = 8 := rfl
  have h18Bv : (18 : BitVec 64).toNat = 18 := rfl
  have hK2 : (2 : Nat) < 2 ^ 64 := by decide
  have hK3 : (3 : Nat) < 2 ^ 64 := by decide
  have hK4 : (4 : Nat) < 2 ^ 64 := by decide
  unfold Func.wp brep_vkfillet_emit_rbox_planes_topo_body
  sym => fsteps_nogrp; ftactic =>
  -- Face Loop 1: 18 quad faces (0..17)
  floop_inv
    (inv := fun (f, ()) ml =>
      f.toNat ≤ 18 ∧
      (VkFilletFaceArrayAt facesPtr
          ((List.range f.toNat).map fun k => ⟨k, 4 * k, 4, if k < 6 then 0 else 1⟩) ⋆
       VkFilletFaceSlots (facesPtr + BitVec.ofNat 64 (32 * f.toNat)) (26 - f.toNat) ⋆
       VkFilletHeSlots hesPtr 24 ⋆ R) ml)
    (μ := fun (f, ()) => 18 - f.toNat)
  · fjump; refine ⟨Nat.zero_le _, ?_⟩
    rw [h0Bv]
    simp only [List.range_zero, List.map_nil, VkFilletFaceArrayAt, Nat.mul_zero,
      BitVec.add_zero, Nat.sub_zero]; fperm hm0
  rename_i ml ihF1 hfLe hmlF1
  sym =>
  fsteps_nogrp
  · ftactic =>
      have hfLt : f.toNat < 18 := by rw [h18Bv] at hc; exact hc
      let xs := (List.range f.toNat).map fun k =>
        (⟨k, 4 * k, 4, if k < 6 then 0 else 1⟩ : VkFilletFaceModel)
      have hxsLen : xs.length = f.toNat := by simp [xs]
      let fc : VkFilletFaceModel := ⟨f.toNat, 4 * f.toNat, 4, if f.toNat < 6 then 0 else 1⟩
      have hmlF1' : (VkFilletFaceArrayAt facesPtr xs ⋆
          VkFilletFaceSlots (facesPtr + BitVec.ofNat 64 (32 * xs.length)) (26 - f.toNat) ⋆
          (VkFilletHeSlots hesPtr 24 ⋆ R)) ml := by rw [hxsLen]; fperm hmlF1
      obtain ⟨st, hm'⟩ := vkFillet_faceSlots_append_one (by omega : 0 < 26 - f.toNat) fc
        (by dsimp [fc]; omega) (by dsimp [fc]; omega) hK4 (by dsimp [fc]; split <;> decide) hmlF1'
      simp only [vkFilletStoreSeqOk, BitVec.add_zero] at st
      simp only [vkFilletStoreSeq, BitVec.add_zero] at hm'
      rcases st with ⟨s0, s1, s2, s3, _⟩
      have hPtr : facesPtr + f * (32 : BitVec 64) =
          facesPtr + BitVec.ofNat 64 (32 * xs.length) := by
        change facesPtr + f * 32#64 = _
        rw [vkFillet_bv64_mul_stride 32, hxsLen]
      have hFhe : f <<< (2 : Nat) = BitVec.ofNat 64 (4 * f.toNat) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, vkFillet_bv64_ofNat_toNat (by omega)]; omega
      have hOf : f = BitVec.ofNat 64 f.toNat :=
        (BitVec.eq_of_toNat_eq (vkFillet_bv64_ofNat_toNat f.isLt)).symm
      clear hmlF1 hmlF1'
      sym =>
      fsteps_nogrp; ftactic => (dsimp only; rw [hPtr]; apply vkFillet_wp_store64_eq hOf s0)
      fsteps_nogrp; ftactic => (dsimp only; rw [hPtr]; apply vkFillet_wp_store64_eq hFhe s1)
      fsteps_nogrp; ftactic => (dsimp only; rw [hPtr]; apply vkFillet_wp_store64_arg s2)
      fsteps_nogrp; ftactic =>
      apply wp_join_group (ts := [i64])
        (P := fun (tg, ()) m1 => m1 = storeMem (storeMem (storeMem ml i64
            (facesPtr + BitVec.ofNat 64 (32 * xs.length)) (BitVec.ofNat 64 f.toNat)) i64
            (facesPtr + BitVec.ofNat 64 (32 * xs.length) + 8#64) (BitVec.ofNat 64 (4 * f.toNat)))
            i64 (facesPtr + BitVec.ofNat 64 (32 * xs.length) + 16#64) 4#64 ∧
          tg = BitVec.ofNat 64 (if f.toNat < 6 then 0 else 1))
      · rintro _Jt ⟨tg, ⟨⟩⟩ m1 ⟨rfl, rfl⟩
        sym =>
        fsteps_nogrp; ftactic => (dsimp only; rw [hPtr]; apply vkFillet_wp_store64 s3)
        fsteps_nogrp
        · ftactic =>
            have h1 := vkFillet_bv64_add1_toNat (x := f) (by omega)
            rw [h1]; exact Nat.sub_succ_lt_self 18 f.toNat hfLt
        ftactic =>
        have hStep := vkFillet_bv64_add1_toNat (x := f) (by omega)
        refine ⟨by omega, ?_⟩
        rw [hStep, List.range_succ, List.map_append, List.map_singleton]
        have hL : xs.length + 1 = f.toNat + 1 := by omega
        have hR' : 26 - f.toNat - 1 = 26 - (f.toNat + 1) := by omega
        rw [hL, hR'] at hm'; fperm hm'
      · intro Jt hJt
        sym =>
        fsteps_nogrp
        · ftactic =>
            have hlt6 : f.toNat < 6 := by rw [h6Bv] at hc; exact hc
            exact ⟨rfl, by rw [ite_eq_left_of_eq_true _ _ (eq_true hlt6)]; rfl⟩
        ftactic =>
        have hge6 : ¬ f.toNat < 6 := by rw [h6Bv] at hc; exact hc
        exact ⟨rfl, by rw [ite_eq_right_of_eq_false _ _ (eq_false hge6)]; rfl⟩
  ftactic =>
  have hfEnd : f.toNat = 18 := by rw [h18Bv] at hc; omega
  rw [hfEnd] at hmlF1; clear ihF1 hfLe hfEnd hc
  sym => fsteps_nogrp; ftactic =>
  -- Face Loop 2: 8 corner sphere faces (18..25)
  let fpref := (List.range 18).map fun k =>
    (⟨k, 4 * k, 4, if k < 6 then 0 else 1⟩ : VkFilletFaceModel)
  floop_inv
    (inv := fun (cs, ()) ml =>
      cs.toNat ≤ 8 ∧
      (VkFilletFaceArrayAt facesPtr (fpref ++
          (List.range cs.toNat).map fun k => ⟨18 + k, 72 + 3 * k, 3, 2⟩) ⋆
       VkFilletFaceSlots (facesPtr + BitVec.ofNat 64 (32 * (18 + cs.toNat))) (8 - cs.toNat) ⋆
       VkFilletHeSlots hesPtr 24 ⋆ R) ml)
    (μ := fun (cs, ()) => 8 - cs.toNat)
  · fjump; refine ⟨Nat.zero_le _, ?_⟩
    rw [h0Bv]
    simpa only [fpref, List.range_zero, List.map_nil, List.append_nil, Nat.add_zero,
      Nat.sub_zero] using hmlF1
  rename_i ml ihF2 hcsLe hmlF2
  sym =>
  fsteps_nogrp
  · ftactic =>
      have hcsLt : cs.toNat < 8 := by rw [h8Bv] at hc; exact hc
      let xs := fpref ++ (List.range cs.toNat).map fun k =>
        (⟨18 + k, 72 + 3 * k, 3, 2⟩ : VkFilletFaceModel)
      have hxsLen : xs.length = 18 + cs.toNat := by simp [xs, fpref]
      let fc : VkFilletFaceModel := ⟨18 + cs.toNat, 72 + 3 * cs.toNat, 3, 2⟩
      have hmlF2' : (VkFilletFaceArrayAt facesPtr xs ⋆
          VkFilletFaceSlots (facesPtr + BitVec.ofNat 64 (32 * xs.length)) (8 - cs.toNat) ⋆
          (VkFilletHeSlots hesPtr 24 ⋆ R)) ml := by rw [hxsLen]; fperm hmlF2
      obtain ⟨st, hm'⟩ := vkFillet_faceSlots_append_one (by omega : 0 < 8 - cs.toNat) fc
        (by dsimp [fc]; omega) (by dsimp [fc]; omega) hK3 hK2 hmlF2'
      simp only [vkFilletStoreSeqOk, BitVec.add_zero] at st
      simp only [vkFilletStoreSeq, BitVec.add_zero] at hm'
      rcases st with ⟨s0, s1, s2, s3, _⟩
      have hFi : (18 : BitVec 64) + cs = BitVec.ofNat 64 (18 + cs.toNat) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, show (18 : BitVec 64).toNat = 18 from rfl,
          vkFillet_bv64_ofNat_toNat (by omega), Nat.mod_eq_of_lt (by omega)]
      have hPtr : facesPtr + ((18 : BitVec 64) + cs) * (32 : BitVec 64) =
          facesPtr + BitVec.ofNat 64 (32 * xs.length) := by
        change facesPtr + ((18 : BitVec 64) + cs) * 32#64 = _
        rw [hFi, vkFillet_bv64_mul_stride 32, vkFillet_bv64_ofNat_toNat (by omega), hxsLen]
      have hFhe : (72 : BitVec 64) + cs + cs + cs = BitVec.ofNat 64 (72 + 3 * cs.toNat) := by
        apply BitVec.eq_of_toNat_eq
        rw [vkFillet_bv64_ofNat_toNat (by omega)]
        simp only [BitVec.toNat_add, show (72 : BitVec 64).toNat = 72 from rfl]; omega
      clear hmlF2 hmlF2'
      sym =>
      fsteps_nogrp; ftactic => (dsimp only; rw [hPtr]; apply vkFillet_wp_store64_eq hFi s0)
      fsteps_nogrp; ftactic => (dsimp only; rw [hPtr]; apply vkFillet_wp_store64_eq hFhe s1)
      fsteps_nogrp; ftactic => (dsimp only; rw [hPtr]; apply vkFillet_wp_store64_arg s2)
      fsteps_nogrp; ftactic => (dsimp only; rw [hPtr]; apply vkFillet_wp_store64_arg s3)
      fsteps_nogrp
      · ftactic =>
          have h1 := vkFillet_bv64_add1_toNat (x := cs) (by omega)
          rw [h1]; exact Nat.sub_succ_lt_self 8 cs.toNat hcsLt
      ftactic =>
      have hStep := vkFillet_bv64_add1_toNat (x := cs) (by omega)
      refine ⟨by omega, ?_⟩
      rw [hStep, List.range_succ, List.map_append, List.map_singleton, ← List.append_assoc]
      have hL : xs.length + 1 = 18 + (cs.toNat + 1) := by omega
      have hR' : 8 - cs.toNat - 1 = 8 - (cs.toNat + 1) := by omega
      rw [hL, hR'] at hm'; fperm hm'
  ftactic =>
  have hcsEnd : cs.toNat = 8 := by rw [h8Bv] at hc; omega
  rw [hcsEnd] at hmlF2
  simp only [Nat.sub_self, VkFilletFaceSlots] at hmlF2
  clear ihF2 hcsLe hcsEnd hc
  have hHe0 : (VkFilletHeArrayAt (hesPtr + BitVec.ofNat 64 (64 * 0))
      (vkFilletRboxPlaneHes.take 0) ⋆
      VkFilletHeSlots (hesPtr + BitVec.ofNat 64 (64 * (0 + 0))) 24 ⋆
      (VkFilletFaceArrayAt facesPtr vkFilletRboxFaces ⋆ R)) ml := by
    simp only [List.take_zero, VkFilletHeArrayAt, Nat.add_zero, Nat.mul_zero, BitVec.add_zero]
    have hfEq : fpref ++ (List.range 8).map (fun k => ⟨18 + k, 72 + 3 * k, 3, 2⟩) =
        vkFilletRboxFaces := rfl
    rw [← hfEq]; fperm hmlF2
  clear hmlF2
  -- 24 planar HEs (0..23) in O(1) per step via `vkFillet_call_write_he_take`
  fstep_rbox_he hWriteHe hHe0; fstep_rbox_he hWriteHe hHe0; fstep_rbox_he hWriteHe hHe0
  fstep_rbox_he hWriteHe hHe0; fstep_rbox_he hWriteHe hHe0; fstep_rbox_he hWriteHe hHe0
  fstep_rbox_he hWriteHe hHe0; fstep_rbox_he hWriteHe hHe0; fstep_rbox_he hWriteHe hHe0
  fstep_rbox_he hWriteHe hHe0; fstep_rbox_he hWriteHe hHe0; fstep_rbox_he hWriteHe hHe0
  fstep_rbox_he hWriteHe hHe0; fstep_rbox_he hWriteHe hHe0; fstep_rbox_he hWriteHe hHe0
  fstep_rbox_he hWriteHe hHe0; fstep_rbox_he hWriteHe hHe0; fstep_rbox_he hWriteHe hHe0
  fstep_rbox_he hWriteHe hHe0; fstep_rbox_he hWriteHe hHe0; fstep_rbox_he hWriteHe hHe0
  fstep_rbox_he hWriteHe hHe0; fstep_rbox_he hWriteHe hHe0; fstep_rbox_he hWriteHe hHe0
  have hTake24 : vkFilletRboxPlaneHes.take 24 = vkFilletRboxPlaneHes := rfl
  simp only [Nat.mul_zero, BitVec.add_zero, hTake24, VkFilletHeSlots] at hHe0
  sym => fsteps_nogrp; ftactic =>
  fperm hHe0

private theorem rboxBlendHes_len : (vkFilletRboxHes.drop 24).length = 72 := by decide +kernel

local macro "fstep_rbox_blend_he " hW:ident hm:ident : tactic =>
  `(tactic| (
    have hTmp := $hm; clear $hm
    apply vkFillet_call_write_he_take $hW hTmp rfl rfl (by rw [rboxBlendHes_len]; decide)
      (by decide +kernel)
    clear hTmp; intro _ $hm))

local macro "fstep_rbox_blend_he6 " hW:ident hm:ident : tactic =>
  `(tactic| (
    fstep_rbox_blend_he $hW $hm; fstep_rbox_blend_he $hW $hm; fstep_rbox_blend_he $hW $hm
    fstep_rbox_blend_he $hW $hm; fstep_rbox_blend_he $hW $hm; fstep_rbox_blend_he $hW $hm))

public theorem vkFillet_emit_rbox_blends_topo_wp (Γ : Env)
    (hWriteHe : Γ.Has "brep_vkfillet_write_he" vkFilletWriteHeSpec) :
    ∀ xs m Q X, vkFilletEmitRboxBlendsTopoSpec xs m Q X →
      Func.wp Γ brep_vkfillet_emit_rbox_blends_topo.body xs m Q X := by
  dsimp only [brep_vkfillet_emit_rbox_blends_topo]
  rintro ⟨hesPtr, ⟨⟩⟩ m Q X ⟨R, hm0, hQ⟩
  have hHe : (VkFilletHeArrayAt (hesPtr + BitVec.ofNat 64 (64 * 24))
      ((vkFilletRboxHes.drop 24).take 0) ⋆
      VkFilletHeSlots (hesPtr + BitVec.ofNat 64 (64 * (24 + 0))) 72 ⋆ R) m := by
    simp only [List.take_zero, VkFilletHeArrayAt, Nat.add_zero]; fperm hm0
  clear hm0
  unfold Func.wp brep_vkfillet_emit_rbox_blends_topo_body
  fstep_rbox_blend_he6 hWriteHe hHe; fstep_rbox_blend_he6 hWriteHe hHe
  fstep_rbox_blend_he6 hWriteHe hHe; fstep_rbox_blend_he6 hWriteHe hHe
  fstep_rbox_blend_he6 hWriteHe hHe; fstep_rbox_blend_he6 hWriteHe hHe
  fstep_rbox_blend_he6 hWriteHe hHe; fstep_rbox_blend_he6 hWriteHe hHe
  fstep_rbox_blend_he6 hWriteHe hHe; fstep_rbox_blend_he6 hWriteHe hHe
  fstep_rbox_blend_he6 hWriteHe hHe; fstep_rbox_blend_he6 hWriteHe hHe
  have hTake72 : (vkFilletRboxHes.drop 24).take 72 = vkFilletRboxHes.drop 24 := by decide +kernel
  simp only [VkFilletHeSlots, hTake72] at hHe
  sym => fsteps_nogrp; ftactic =>
  fperm hHe

/-! ## 7. Function 15: `vkFillet_produce_rounded_box_wp` -/

public theorem vkFillet_produce_rounded_box_wp (Γ : Env)
    (hBox : Γ.Has "brep_vkfillet_check_box" vkFilletCheckBoxSpec)
    (hV : Γ.Has "brep_vkfillet_emit_rbox_verts" vkFilletEmitRboxVertsSpec)
    (hS : Γ.Has "brep_vkfillet_emit_rbox_surfs" vkFilletEmitRboxSurfsSpec)
    (hTp : Γ.Has "brep_vkfillet_emit_rbox_planes_topo" vkFilletEmitRboxPlanesTopoSpec)
    (hTb : Γ.Has "brep_vkfillet_emit_rbox_blends_topo" vkFilletEmitRboxBlendsTopoSpec) :
    ∀ xs m Q X, vkFilletProduceRoundedBoxSpec xs m Q X →
      Func.wp Γ brep_vkfillet_produce_rounded_box.body xs m Q X := by
  dsimp only [brep_vkfillet_produce_rounded_box]
  rintro ⟨boxPtr, bufsPtr, cntPtr, ⟨⟩⟩ m Q X
    ⟨b, vPtr, sPtr, fPtr, hPtr, vCap, sCap, fCap, hCap, R,
      hv57, hs55, hf57, hh56, hm0, hRro, hQ⟩
  have hBoxRo := vkFillet_boxRoAt_frame
    (fperm% hm0 : ((VkFilletVertSlots vPtr vCap ⋆ VkFilletSurfSlots sPtr sCap ⋆
      VkFilletFaceSlots fPtr fCap ⋆ VkFilletHeSlots hPtr hCap ⋆ VkFilletCountsSlot cntPtr) ⋆ R) m)
    (fun mR h => (hRro mR h).1)
  have hBufsRo := vkFillet_shellBufsRoAt_frame
    (fperm% hm0 : ((VkFilletVertSlots vPtr vCap ⋆ VkFilletSurfSlots sPtr sCap ⋆
      VkFilletFaceSlots fPtr fCap ⋆ VkFilletHeSlots hPtr hCap ⋆ VkFilletCountsSlot cntPtr) ⋆ R) m)
    (fun mR h => (hRro mR h).2)
  let P := b.Valid ∧ b.mode = vkFilletModeRoundedBox ∧
    24 ≤ vCap ∧ 26 ≤ sCap ∧ 26 ≤ fCap ∧ 96 ≤ hCap
  have hFail6 : ¬ P → Q (6#64, ()) m := fun hN =>
    hQ 6#64 m (Or.inr (Or.inr rfl)) (vkFillet_fail6_iff hN)
      (fun h => absurd h (by decide)) (fun _ => rfl)
  have hFail5 : ¬ P → Q (5#64, ()) m := fun hN =>
    hQ 5#64 m (Or.inr (Or.inl rfl)) (vkFillet_fail5_iff hN)
      (fun h => absurd h (by decide)) (fun _ => rfl)
  have hOk : ∀ m', P →
      (VkFilletVertArrayAt vPtr (vkFilletRboxVerts b) ⋆
       VkFilletVertSlots (vPtr + BitVec.ofNat 64 (32 * 24)) (vCap - 24) ⋆
       VkFilletSurfArrayAt sPtr (vkFilletRboxSurfs b) ⋆
       VkFilletSurfSlots (sPtr + BitVec.ofNat 64 (128 * 26)) (sCap - 26) ⋆
       VkFilletFaceArrayAt fPtr vkFilletRboxFaces ⋆
       VkFilletFaceSlots (fPtr + BitVec.ofNat 64 (32 * 26)) (fCap - 26) ⋆
       VkFilletHeArrayAt hPtr vkFilletRboxHes ⋆
       VkFilletHeSlots (hPtr + BitVec.ofNat 64 (64 * 96)) (hCap - 96) ⋆
       VkFilletCountsAt cntPtr vkFilletRboxCounts ⋆ R) m' → Q (1#64, ()) m' := fun m' hP hm' =>
    hQ 1#64 m' (Or.inl rfl) ⟨fun _ => hP, fun _ => rfl⟩ (fun _ => hm') (fun h => absurd rfl h)
  clear hQ
  dsimp only [Func.wp, brep_vkfillet_produce_rounded_box_body]
  sym =>
  fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; apply hBox; dsimp only [vals, Arg.val, vkFilletCheckBoxSpec]
  refine ⟨b, hBoxRo, fun rc _ hIff => ?_⟩
  sym =>
  fsteps_nogrp
  · ftactic => exact hFail6 fun h => (by assumption : rc ≠ 1#64) (hIff.mpr h.1)
  ftactic =>
  have hbV : b.Valid := hIff.mp hc
  rcases hBoxRo with ⟨_, _, _, _, _, _, _, hmd64, _, _, _, _, _, _, _, lmd⟩
  rcases hBufsRo with ⟨hv64, hs64, hf64, hh64, lvP, lvC, lsP, lsC, lfP, lfC, lhP, lhC⟩
  sym =>
  fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 lmd; clear lmd)
  fsteps_nogrp
  · ftactic =>
      exact hFail6 fun h =>
        (by assumption : BitVec.ofNat 64 b.mode ≠ 0#64) (by rw [h.2.1]; rfl)
  ftactic =>
  have hmd0 : b.mode = vkFilletModeRoundedBox := by
    have h1 := congrArg BitVec.toNat (hc : BitVec.ofNat 64 b.mode = 0#64)
    rwa [vkFillet_bv64_ofNat_toNat hmd64] at h1
  sym =>
  fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 lvC; clear lvC)
  fsteps_nogrp
  · ftactic =>
      exact hFail5 fun h => by
        have hlt : vCap % 2 ^ 64 < 24 := by assumption
        rw [Nat.mod_eq_of_lt hv64] at hlt; have := h.2.2.1; omega
  fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 lsC; clear lsC)
  fsteps_nogrp
  · ftactic =>
      exact hFail5 fun h => by
        have hlt : sCap % 2 ^ 64 < 26 := by assumption
        rw [Nat.mod_eq_of_lt hs64] at hlt; have := h.2.2.2.1; omega
  fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 lfC; clear lfC)
  fsteps_nogrp
  · ftactic =>
      exact hFail5 fun h => by
        have hlt : fCap % 2 ^ 64 < 26 := by assumption
        rw [Nat.mod_eq_of_lt hf64] at hlt; have := h.2.2.2.2.1; omega
  fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 lhC; clear lhC)
  fsteps_nogrp
  · ftactic =>
      exact hFail5 fun h => by
        have hlt : hCap % 2 ^ 64 < 96 := by assumption
        rw [Nat.mod_eq_of_lt hh64] at hlt; have := h.2.2.2.2.2; omega
  ftactic =>
  rename_i _ _ cv cs cf
  have h24 : (24 : BitVec 64).toNat = 24 := rfl
  have h26 : (26 : BitVec 64).toNat = 26 := rfl
  have h96 : (96 : BitVec 64).toNat = 96 := rfl
  have hvOk : 24 ≤ vCap := by rw [Nat.mod_eq_of_lt hv64, h24] at cv; omega
  have hsOk : 26 ≤ sCap := by rw [Nat.mod_eq_of_lt hs64, h26] at cs; omega
  have hfOk : 26 ≤ fCap := by rw [Nat.mod_eq_of_lt hf64, h26] at cf; omega
  have hhOk : 96 ≤ hCap := by rw [Nat.mod_eq_of_lt hh64, h96] at hc; omega
  have hP : P := ⟨hbV, hmd0, hvOk, hsOk, hfOk, hhOk⟩
  have hSplitV : VkFilletVertSlots vPtr vCap =
      (VkFilletVertSlots vPtr 24 ⋆
        VkFilletVertSlots (vPtr + BitVec.ofNat 64 (32 * 24)) (vCap - 24)) := by
    conv => lhs; rw [show vCap = 24 + (vCap - 24) by omega]
    exact vkFillet_vertSlots_split 24 (vCap - 24)
  have hSplitS : VkFilletSurfSlots sPtr sCap =
      (VkFilletSurfSlots sPtr 26 ⋆
        VkFilletSurfSlots (sPtr + BitVec.ofNat 64 (128 * 26)) (sCap - 26)) := by
    conv => lhs; rw [show sCap = 26 + (sCap - 26) by omega]
    exact vkFillet_surfSlots_split 26 (sCap - 26)
  have hSplitF : VkFilletFaceSlots fPtr fCap =
      (VkFilletFaceSlots fPtr 26 ⋆
        VkFilletFaceSlots (fPtr + BitVec.ofNat 64 (32 * 26)) (fCap - 26)) := by
    conv => lhs; rw [show fCap = 26 + (fCap - 26) by omega]
    exact vkFillet_faceSlots_split 26 (fCap - 26)
  have hSplitH : VkFilletHeSlots hPtr hCap =
      (VkFilletHeSlots hPtr 24 ⋆
        VkFilletHeSlots (hPtr + BitVec.ofNat 64 (64 * 24)) 72 ⋆
        VkFilletHeSlots (hPtr + BitVec.ofNat 64 (64 * 96)) (hCap - 96)) := by
    have h1 : VkFilletHeSlots hPtr hCap =
        (VkFilletHeSlots hPtr 96 ⋆
          VkFilletHeSlots (hPtr + BitVec.ofNat 64 (64 * 96)) (hCap - 96)) := by
      conv => lhs; rw [show hCap = 96 + (hCap - 96) by omega]
      exact vkFillet_heSlots_split 96 (hCap - 96)
    have h2 : VkFilletHeSlots hPtr 96 =
        (VkFilletHeSlots hPtr 24 ⋆ VkFilletHeSlots (hPtr + BitVec.ofNat 64 (64 * 24)) 72) :=
      vkFillet_heSlots_split 24 72
    rw [h1, h2]
  rw [hSplitV, hSplitS, hSplitF, hSplitH] at hm0
  let Rrem := VkFilletVertSlots (vPtr + BitVec.ofNat 64 (32 * 24)) (vCap - 24) ⋆
    VkFilletSurfSlots (sPtr + BitVec.ofNat 64 (128 * 26)) (sCap - 26) ⋆
    VkFilletFaceSlots (fPtr + BitVec.ofNat 64 (32 * 26)) (fCap - 26) ⋆
    VkFilletHeSlots (hPtr + BitVec.ofNat 64 (64 * 96)) (hCap - 96) ⋆
    VkFilletCountsSlot cntPtr
  sym =>
  fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 lvP; clear lvP)
  fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; apply hV; dsimp only [vals, Arg.val, vkFilletEmitRboxVertsSpec]
  let Rv := (VkFilletSurfSlots sPtr 26 ⋆ VkFilletFaceSlots fPtr 26 ⋆
    VkFilletHeSlots hPtr 24 ⋆ VkFilletHeSlots (hPtr + BitVec.ofNat 64 (64 * 24)) 72 ⋆ Rrem) ⋆ R
  refine ⟨b, Rv, hbV, (fperm% hm0 : (VkFilletVertSlots vPtr 24 ⋆ Rv) m),
    fun mR h => vkFillet_boxRoAt_frame h (fun mR' h' => (hRro mR' h').1), fun m1 hm1 => ?_⟩
  have hBufs1 := vkFillet_shellBufsRoAt_frame
    (fperm% hm1 : ((VkFilletVertArrayAt vPtr (vkFilletRboxVerts b) ⋆
      VkFilletSurfSlots sPtr 26 ⋆ VkFilletFaceSlots fPtr 26 ⋆
      VkFilletHeSlots hPtr 24 ⋆ VkFilletHeSlots (hPtr + BitVec.ofNat 64 (64 * 24)) 72 ⋆ Rrem) ⋆
      R) m1)
    (fun mR h => (hRro mR h).2)
  rcases hBufs1 with ⟨_, _, _, _, _, _, lsP1, _, lfP1, _, lhP1, _⟩
  sym =>
  fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 lsP1; clear lsP1)
  fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; apply hS; dsimp only [vals, Arg.val, vkFilletEmitRboxSurfsSpec]
  let Rs := (VkFilletVertArrayAt vPtr (vkFilletRboxVerts b) ⋆ VkFilletFaceSlots fPtr 26 ⋆
    VkFilletHeSlots hPtr 24 ⋆ VkFilletHeSlots (hPtr + BitVec.ofNat 64 (64 * 24)) 72 ⋆ Rrem) ⋆ R
  refine ⟨b, Rs, hbV, (fperm% hm1 : (VkFilletSurfSlots sPtr 26 ⋆ Rs) m1),
    fun mR h => vkFillet_boxRoAt_frame h (fun mR' h' => (hRro mR' h').1), fun m2 hm2 => ?_⟩
  have hBufs2 := vkFillet_shellBufsRoAt_frame
    (fperm% hm2 : ((VkFilletVertArrayAt vPtr (vkFilletRboxVerts b) ⋆
      VkFilletSurfArrayAt sPtr (vkFilletRboxSurfs b) ⋆ VkFilletFaceSlots fPtr 26 ⋆
      VkFilletHeSlots hPtr 24 ⋆ VkFilletHeSlots (hPtr + BitVec.ofNat 64 (64 * 24)) 72 ⋆ Rrem) ⋆
      R) m2)
    (fun mR h => (hRro mR h).2)
  rcases hBufs2 with ⟨_, _, _, _, _, _, _, _, lfP2, _, lhP2, _⟩
  sym =>
  fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 lfP2; clear lfP2)
  fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 lhP2; clear lhP2)
  fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; apply hTp; dsimp only [vals, Arg.val, vkFilletEmitRboxPlanesTopoSpec]
  let Rtp := (VkFilletVertArrayAt vPtr (vkFilletRboxVerts b) ⋆
    VkFilletSurfArrayAt sPtr (vkFilletRboxSurfs b) ⋆
    VkFilletHeSlots (hPtr + BitVec.ofNat 64 (64 * 24)) 72 ⋆ Rrem) ⋆ R
  refine ⟨Rtp, (fperm% hm2 : (VkFilletFaceSlots fPtr 26 ⋆ VkFilletHeSlots hPtr 24 ⋆ Rtp) m2),
    fun m3 hm3 => ?_⟩
  have hBufs3 := vkFillet_shellBufsRoAt_frame
    (fperm% hm3 : ((VkFilletVertArrayAt vPtr (vkFilletRboxVerts b) ⋆
      VkFilletSurfArrayAt sPtr (vkFilletRboxSurfs b) ⋆
      VkFilletFaceArrayAt fPtr vkFilletRboxFaces ⋆
      VkFilletHeArrayAt hPtr vkFilletRboxPlaneHes ⋆
      VkFilletHeSlots (hPtr + BitVec.ofNat 64 (64 * 24)) 72 ⋆ Rrem) ⋆ R) m3)
    (fun mR h => (hRro mR h).2)
  rcases hBufs3 with ⟨_, _, _, _, _, _, _, _, _, _, lhP3, _⟩
  sym =>
  fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 lhP3; clear lhP3)
  fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; apply hTb; dsimp only [vals, Arg.val, vkFilletEmitRboxBlendsTopoSpec]
  let Rtb := VkFilletVertArrayAt vPtr (vkFilletRboxVerts b) ⋆
    VkFilletSurfArrayAt sPtr (vkFilletRboxSurfs b) ⋆
    VkFilletFaceArrayAt fPtr vkFilletRboxFaces ⋆
    VkFilletHeArrayAt hPtr vkFilletRboxPlaneHes ⋆ Rrem ⋆ R
  refine ⟨Rtb, (fperm% hm3 : (VkFilletHeSlots (hPtr + BitVec.ofNat 64 (64 * 24)) 72 ⋆ Rtb) m3),
    fun m4 hm4 => ?_⟩
  have hHeJoin : VkFilletHeArrayAt hPtr vkFilletRboxHes =
      (VkFilletHeArrayAt hPtr vkFilletRboxPlaneHes ⋆
        VkFilletHeArrayAt (hPtr + BitVec.ofNat 64 (64 * 24)) (vkFilletRboxHes.drop 24)) := by
    have hEq : vkFilletRboxHes = vkFilletRboxPlaneHes ++ vkFilletRboxHes.drop 24 := rfl
    rw [hEq, vkFillet_heArray_append]; rfl
  obtain ⟨stCnt, hm5⟩ := vkFillet_countsSlot_store vkFilletRboxCounts
    (by decide) (by decide) (by decide) (by decide) (by decide) ⟨by decide, by decide⟩
    (by decide) (by decide) (fperm% hm4 : (VkFilletCountsSlot cntPtr ⋆ _) m4)
  simp only [vkFilletStoreSeqOk, BitVec.add_zero] at stCnt
  simp only [vkFilletStoreSeq, BitVec.add_zero] at hm5
  rcases stCnt with ⟨c0, c1, c2, c3, c4, c5, c6, c7, _⟩
  clear hm4
  sym =>
  fsteps_nogrp; ftactic => apply vkFillet_wp_store64_arg c0
  fsteps_nogrp; ftactic => apply vkFillet_wp_store64_arg c1
  fsteps_nogrp; ftactic => apply vkFillet_wp_store64_arg c2
  fsteps_nogrp; ftactic => apply vkFillet_wp_store64_arg c3
  fsteps_nogrp; ftactic => apply vkFillet_wp_store64_arg c4
  fsteps_nogrp; ftactic => apply vkFillet_wp_store64_arg c5
  fsteps_nogrp; ftactic => apply vkFillet_wp_store64_arg c6
  fsteps_nogrp; ftactic => apply vkFillet_wp_store64_arg c7
  fsteps_nogrp; ftactic =>
  have hPost : ∀ m5,
      (VkFilletCountsAt cntPtr vkFilletRboxCounts ⋆
        VkFilletHeArrayAt (hPtr + BitVec.ofNat 64 (64 * 24)) (vkFilletRboxHes.drop 24) ⋆
        VkFilletVertArrayAt vPtr (vkFilletRboxVerts b) ⋆
        VkFilletSurfArrayAt sPtr (vkFilletRboxSurfs b) ⋆
        VkFilletFaceArrayAt fPtr vkFilletRboxFaces ⋆
        VkFilletHeArrayAt hPtr vkFilletRboxPlaneHes ⋆
        VkFilletVertSlots (vPtr + BitVec.ofNat 64 (32 * 24)) (vCap - 24) ⋆
        VkFilletSurfSlots (sPtr + BitVec.ofNat 64 (128 * 26)) (sCap - 26) ⋆
        VkFilletFaceSlots (fPtr + BitVec.ofNat 64 (32 * 26)) (fCap - 26) ⋆
        VkFilletHeSlots (hPtr + BitVec.ofNat 64 (64 * 96)) (hCap - 96) ⋆ R) m5 →
      (VkFilletVertArrayAt vPtr (vkFilletRboxVerts b) ⋆
        VkFilletVertSlots (vPtr + BitVec.ofNat 64 (32 * 24)) (vCap - 24) ⋆
        VkFilletSurfArrayAt sPtr (vkFilletRboxSurfs b) ⋆
        VkFilletSurfSlots (sPtr + BitVec.ofNat 64 (128 * 26)) (sCap - 26) ⋆
        VkFilletFaceArrayAt fPtr vkFilletRboxFaces ⋆
        VkFilletFaceSlots (fPtr + BitVec.ofNat 64 (32 * 26)) (fCap - 26) ⋆
        VkFilletHeArrayAt hPtr vkFilletRboxHes ⋆
        VkFilletHeSlots (hPtr + BitVec.ofNat 64 (64 * 96)) (hCap - 96) ⋆
        VkFilletCountsAt cntPtr vkFilletRboxCounts ⋆ R) m5 := fun m5 h5 => by
    rw [hHeJoin]; fperm h5
  have hFin := hPost _ (by fperm hm5)
  exact hOk _ hP hFin

#assert_std3 vkFillet_bv64_step_left
#assert_std3 vkFillet_bv64_step_right
#assert_std3 vkFillet_bv64_mul_stride
#assert_std3 vkFillet_bv64_shl_stride
#assert_std3 vkFillet_vertArray_append
#assert_std3 vkFillet_vertSlots_split
#assert_std3 vkFillet_surfArray_append
#assert_std3 vkFillet_surfSlots_split
#assert_std3 vkFillet_faceArray_append
#assert_std3 vkFillet_faceSlots_split
#assert_std3 vkFillet_heArray_append
#assert_std3 vkFillet_heSlots_split
#assert_std3 vkFillet_vertSlot_store
#assert_std3 vkFillet_vertSlots_append_one
#assert_std3 vkFillet_surfSlot_store
#assert_std3 vkFillet_surfSlots_append_one
#assert_std3 vkFillet_faceSlot_store
#assert_std3 vkFillet_faceSlots_append_one
#assert_std3 vkFillet_countsSlot_store
#assert_std3 vkFillet_boxRoAt_frame
#assert_std3 vkFillet_shellBufsRoAt_frame
#assert_std3 vkFillet_pack32_lo
#assert_std3 vkFillet_pack32_hi
#assert_std3 vkFillet_call_write_he_append
#assert_std3 vkFillet_call_write_he_append_off
#assert_std3 vkFillet_call_write_he_take
#assert_std3 vkFillet_call_write_plane_append
#assert_std3 vkFillet_wp_let_add64
#assert_std3 vkFillet_wp_let_mul64
#assert_std3 vkFillet_check_shell_watertight_wp
#assert_std3 vkFillet_write_he_wp
#assert_std3 vkFillet_write_plane_wp
#assert_std3 vkFillet_emit_rbox_verts_wp
#assert_std3 vkFillet_emit_rbox_surfs_wp
#assert_std3 vkFillet_emit_rbox_planes_topo_wp
#assert_std3 vkFillet_emit_rbox_blends_topo_wp
#assert_std3 vkFillet_produce_rounded_box_wp

end LeanQbe.T.Examples.BRep.Proofs
