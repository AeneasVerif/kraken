/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.ShellOffset
public import LeanQbe.T.Examples.BRep.Spec.ShellOffset
public import LeanQbe.T.Examples.BRep.Proofs.ShellOffsetMath
public import LeanQbe.T.Examples.BRep.Proofs.ShellOffsetCoreWp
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
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2.10 Analytic Surface Offset WP Proof (`9`) & Reusable Array Helpers
  (`BRep/Proofs/ShellOffsetSurfCsgWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`, all decls `<= 250` lines):
* Reusable array, slot, and surface store helpers for Exports 1–6.
* `shoff_offset_analytic_surf_wp` (**[EXPORT 1]**): complete two-way total-correctness WP proof
  across all 5 analytic surface kinds (`Plane`, `Cylinder`, `Sphere`, `Torus`, Pythagorean `Cone`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.ShellOffset
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Reusable Array, Slot, & Separation-Logic Helpers (`shoff*`) -/

public theorem shoff_bv64_stride_add (base : BitVec 64) (stride k : Nat) :
    base + BitVec.ofNat 64 (stride * k) + BitVec.ofNat 64 stride =
      base + BitVec.ofNat 64 (stride * (k + 1)) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mul_succ]
  omega

public theorem shoff_bv64_stride_succ (base : BitVec 64) (stride k : Nat) :
    base + BitVec.ofNat 64 (stride * (k + 1)) =
      base + BitVec.ofNat 64 stride + BitVec.ofNat 64 (stride * k) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mul_succ]
  omega

public theorem shoff_bv64_mul_stride_eq {stride k : Nat} (hk : k < 2 ^ 50) (hs : stride < 2 ^ 12) :
    BitVec.ofNat 64 k * BitVec.ofNat 64 stride = BitVec.ofNat 64 (stride * k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, shoff_bv64_ofNat_toNat (by omega), shoff_bv64_ofNat_toNat (by omega),
      Nat.mul_comm, BitVec.toNat_ofNat]

public theorem shoff_arrayAt_append {α : Type} (stride : Nat)
    (P : BitVec 64 → α → Mem 64 → Prop) :
    ∀ (base : BitVec 64) (xs : List α) (x : α),
      ShoffArrayAt stride P base (xs ++ [x]) =
        (ShoffArrayAt stride P base xs ⋆ P (base + BitVec.ofNat 64 (stride * xs.length)) x)
  | base, [], x => by
      simp only [List.nil_append, ShoffArrayAt, List.length_nil, Nat.mul_zero]
      have h0 : base + BitVec.ofNat 64 0 = base := by simp
      rw [h0]; funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | base, y :: ys, x => by
      simp only [List.cons_append, ShoffArrayAt, List.length_cons]
      rw [shoff_arrayAt_append stride P (base + BitVec.ofNat 64 stride) ys x]
      rw [← shoff_bv64_stride_succ base stride ys.length]
      funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem shoff_surfSlots_split (base : BitVec 64) :
    ∀ (n1 n2 : Nat),
      ShoffSurfSlots base (n1 + n2) =
        (ShoffSurfSlots base n1 ⋆ ShoffSurfSlots (base + BitVec.ofNat 64 (128 * n1)) n2)
  | 0, n2 => by
      simp only [Nat.zero_add, ShoffSurfSlots, Nat.mul_zero]
      have h0 : base + BitVec.ofNat 64 0 = base := by simp
      rw [h0]; funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | n1 + 1, n2 => by
      rw [Nat.add_right_comm]
      simp only [ShoffSurfSlots]
      rw [shoff_surfSlots_split (base + 128#64) n1 n2, ← shoff_bv64_stride_succ base 128 n1]
      funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem shoff_arraySlots_split (w : Nat) (base : BitVec 64) :
    ∀ (n1 n2 : Nat),
      ShoffArraySlots w base (n1 + n2) =
        (ShoffArraySlots w base n1 ⋆ ShoffArraySlots w (base + BitVec.ofNat 64 (8 * w * n1)) n2)
  | 0, n2 => by
      simp only [Nat.zero_add, ShoffArraySlots, Nat.mul_zero]
      have h0 : base + BitVec.ofNat 64 0 = base := by simp
      rw [h0]; funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | n1 + 1, n2 => by
      rw [Nat.add_right_comm]
      simp only [ShoffArraySlots]
      rw [shoff_arraySlots_split w (base + BitVec.ofNat 64 (8 * w)) n1 n2,
          ← shoff_bv64_stride_succ base (8 * w) n1]
      funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem shoff_arrayAt_to_surfSlots :
    ∀ {base : BitVec 64} {xs : List VkabSurfModel} {m : Mem 64},
      ShoffArrayAt 128 ShoffSurfAt base xs m → ShoffSurfSlots base xs.length m
  | _, [], _, h => h
  | _, _ :: _, _, h =>
      shoff_sep_weaken_r (shoff_sep_weaken_l h fun _ h0 => shoff_surfAt_to_slot h0)
        fun _ h1 => shoff_arrayAt_to_surfSlots h1

public theorem shoff_word64Slots_4_eq (p : BitVec 64) :
    ShoffWord64Slots p 4 =
      ((fun m => ∃ w : BitVec 64, cell64 p w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 8#64) w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 16#64) w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 24#64) w m)) := by
  simp only [ShoffWord64Slots, BitVec.add_assoc]
  have h16 : (8#64 : BitVec 64) + 8#64 = 16#64 := rfl
  have h24 : (8#64 : BitVec 64) + 16#64 = 24#64 := rfl
  simp only [h16, h24]
  funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem shoff_word64Slots_8_eq (p : BitVec 64) :
    ShoffWord64Slots p 8 =
      ((fun m => ∃ w : BitVec 64, cell64 p w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 8#64) w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 16#64) w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 24#64) w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 32#64) w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 40#64) w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 48#64) w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 56#64) w m)) := by
  simp only [ShoffWord64Slots, BitVec.add_assoc]
  have h16 : (8#64 : BitVec 64) + 8#64 = 16#64 := rfl
  have h24 : (8#64 : BitVec 64) + 16#64 = 24#64 := rfl
  have h32 : (8#64 : BitVec 64) + 24#64 = 32#64 := rfl
  have h40 : (8#64 : BitVec 64) + 32#64 = 40#64 := rfl
  have h48 : (8#64 : BitVec 64) + 40#64 = 48#64 := rfl
  have h56 : (8#64 : BitVec 64) + 48#64 = 56#64 := rfl
  simp only [h16, h24, h32, h40, h48, h56]
  funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem shoff_csgNodeAt_to_slots {p : BitVec 64} {nd : VkabCsgNodeModel} {m : Mem 64}
    (h : ShoffCsgNodeAt p nd m) : ShoffWord64Slots p 8 m := by
  rw [shoff_word64Slots_8_eq]
  rcases h with ⟨_, _, _, _, _, _, hC⟩
  have h1 := shoff_w64 (fperm% hC : (cell64 p _ ⋆ _) m)
  have h2 := shoff_w64 (fperm% h1 : (cell64 (p + 8#64) _ ⋆ _) m)
  have h3 := shoff_w64 (fperm% h2 : (cell64 (p + 16#64) _ ⋆ _) m)
  have h4 := shoff_w64 (fperm% h3 : (cell64 (p + 24#64) _ ⋆ _) m)
  have h5 := shoff_w64 (fperm% h4 : (cell64 (p + 32#64) _ ⋆ _) m)
  have h6 := shoff_w64 (fperm% h5 : (cell64 (p + 40#64) _ ⋆ _) m)
  have h7 := shoff_w64 (fperm% h6 : (cell64 (p + 48#64) _ ⋆ _) m)
  have h8 := shoff_w64 (fperm% h7 : (cell64 (p + 56#64) _ ⋆ _) m)
  fperm h8

public theorem shoff_arrayAt_to_csgNodeSlots :
    ∀ {base : BitVec 64} {xs : List VkabCsgNodeModel} {m : Mem 64},
      ShoffArrayAt 64 ShoffCsgNodeAt base xs m → ShoffArraySlots 8 base xs.length m
  | _, [], _, h => h
  | _, _ :: _, _, h =>
      shoff_sep_weaken_r (shoff_sep_weaken_l h fun _ h0 => shoff_csgNodeAt_to_slots h0)
        fun _ h1 => shoff_arrayAt_to_csgNodeSlots h1

public theorem shoff_surfAt_to_roAt {p : BitVec 64} {s : VkabSurfModel} {R : Mem 64 → Prop}
    {m : Mem 64} (h : (ShoffSurfAt p s ⋆ R) m) : ShoffSurfRoAt p s m := by
  obtain ⟨m1, m2, hu, hdj, ⟨hRng, hC⟩, _⟩ := sep_iff.mp h
  have hFull : ((cell (t := i32) p (BitVec.ofNat 32 s.surfId) ⋆
     cell (t := i32) (p + 4#64) (BitVec.ofNat 32 s.kind) ⋆
     cell64 (p + 8#64) (BitVec.ofNat 64 s.frameScale) ⋆
     cell64 (p + 16#64) (BitVec.ofInt 64 s.cx) ⋆ cell64 (p + 24#64) (BitVec.ofInt 64 s.cy) ⋆
     cell64 (p + 32#64) (BitVec.ofInt 64 s.cz) ⋆ cell64 (p + 40#64) (BitVec.ofInt 64 s.ux) ⋆
     cell64 (p + 48#64) (BitVec.ofInt 64 s.uy) ⋆ cell64 (p + 56#64) (BitVec.ofInt 64 s.uz) ⋆
     cell64 (p + 64#64) (BitVec.ofInt 64 s.vx) ⋆ cell64 (p + 72#64) (BitVec.ofInt 64 s.vy) ⋆
     cell64 (p + 80#64) (BitVec.ofInt 64 s.vz) ⋆ cell64 (p + 88#64) (BitVec.ofInt 64 s.wx) ⋆
     cell64 (p + 96#64) (BitVec.ofInt 64 s.wy) ⋆ cell64 (p + 104#64) (BitVec.ofInt 64 s.wz) ⋆
     cell64 (p + 112#64) (BitVec.ofInt 64 s.r1) ⋆
     cell64 (p + 120#64) (BitVec.ofInt 64 s.r2)) ⋆ Eq m2) m :=
    sep_iff.mpr ⟨m1, m2, hu, hdj, hC, rfl⟩
  have ld32 : ∀ {a : BitVec 64} {v : BitVec 32} {P : Mem 64 → Prop},
      (cell (t := i32) a v ⋆ P) m → loadVal m i32 a = some v := fun h0 =>
    loadVal_cell (t := i32) (by decide) h0
  have ld64 : ∀ {a v : BitVec 64} {P : Mem 64 → Prop},
      (cell64 a v ⋆ P) m → loadVal m i64 a = some v := fun h0 => loadVal_cell64 h0
  exact ⟨hRng,
    ld32 (fperm% hFull), ld32 (fperm% hFull), ld64 (fperm% hFull), ld64 (fperm% hFull),
    ld64 (fperm% hFull), ld64 (fperm% hFull), ld64 (fperm% hFull), ld64 (fperm% hFull),
    ld64 (fperm% hFull), ld64 (fperm% hFull), ld64 (fperm% hFull), ld64 (fperm% hFull),
    ld64 (fperm% hFull), ld64 (fperm% hFull), ld64 (fperm% hFull), ld64 (fperm% hFull),
    ld64 (fperm% hFull)⟩

public theorem shoff_arrayAt_surf_roAt :
    ∀ {base : BitVec 64} {xs : List VkabSurfModel} {R : Mem 64 → Prop} {m : Mem 64},
      (ShoffArrayAt 128 ShoffSurfAt base xs ⋆ R) m →
      ∀ (i : Nat), i < xs.length →
        ShoffSurfRoAt (base + BitVec.ofNat 64 (128 * i)) (xs.getD i default) m
  | _, [], _, _, _, _, hi => by simp at hi
  | base, x :: xs, R, m, hm, 0, _ => by
      simp only [Nat.mul_zero, List.getD, List.getElem?_cons_zero, Option.getD_some]
      have h0 : base + BitVec.ofNat 64 0 = base := by simp
      rw [h0]
      simp only [ShoffArrayAt] at hm
      exact shoff_surfAt_to_roAt (fperm% hm)
  | base, x :: xs, R, m, hm, i + 1, hi => by
      simp only [List.length_cons] at hi
      simp only [ShoffArrayAt] at hm
      have hRec := shoff_arrayAt_surf_roAt (base := base + 128#64) (xs := xs)
        (R := ShoffSurfAt base x ⋆ R) (fperm% hm) i (by omega)
      rw [← shoff_bv64_stride_succ base 128 i] at hRec
      simpa [List.getD] using hRec

public theorem shoff_wp_store32_slot {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {a : BitVec 64} {v : BitVec 32} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (h : ((fun mx => ∃ w : BitVec 32, cell (t := i32) a w mx) ⋆ R) m)
    (hk : ∀ m', (cell (t := i32) a v ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.store (t := i32) (Arg.var v) (Arg.var a) k) m := by
  obtain ⟨w0, hw0⟩ := shoff_sep_ex_l h
  exact shoff_wp_store32_cell hw0 hk

public theorem shoff_wp_store64_slot {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {a v : BitVec 64} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (h : ((fun mx => ∃ w : BitVec 64, cell64 a w mx) ⋆ R) m)
    (hk : ∀ m', (cell64 a v ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.store (t := i64) (Arg.var v) (Arg.var a) k) m := by
  obtain ⟨w0, hw0⟩ := shoff_sep_ex_l h
  exact shoff_wp_store64_cell hw0 hk

public theorem shoff_sep_peel {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ C)) m) : (B ⋆ (A ⋆ C)) m := by fperm h

public theorem shoff_wp_store32_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {a : BitVec 64} {v : BitVec 32} {A B : Mem 64 → Prop} {k : Expr Val Cont rs}
    (h : (A ⋆ ((fun mx => ∃ w : BitVec 32, cell (t := i32) a w mx) ⋆ B)) m)
    (hk : ∀ m', ((A ⋆ cell (t := i32) a v) ⋆ B) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.store (t := i32) (Arg.var v) (Arg.var a) k) m := by
  apply shoff_wp_store32_slot (shoff_sep_peel h)
  intro m' hm'; exact hk m' (by fperm hm')

public theorem shoff_wp_store64_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {a v : BitVec 64} {A B : Mem 64 → Prop} {k : Expr Val Cont rs}
    (h : (A ⋆ ((fun mx => ∃ w : BitVec 64, cell64 a w mx) ⋆ B)) m)
    (hk : ∀ m', ((A ⋆ cell64 a v) ⋆ B) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.store (t := i64) (Arg.var v) (Arg.var a) k) m := by
  apply shoff_wp_store64_slot (shoff_sep_peel h)
  intro m' hm'; exact hk m' (by fperm hm')

public theorem shoff_surf_inRange_of_valid {s : VkabSurfModel} (hV : VkabSurfValid s) :
    ShoffSurfInRange s := by
  unfold VkabSurfValid at hV; dsimp only at hV
  rcases hV with ⟨hid, hk, _, hsc, hcx, hcy, hcz, hux, huy, huz, hvx, hvy, hvz,
    hwx, hwy, hwz, hr1, hr2, _⟩
  unfold ShoffSurfInRange vkabInI64 vkabInCoord vkabInFrame vkabCoordBound
    vkabFrameScaleMax vkabFrameScaleMaxI vkabSurfTorus at *
  refine ⟨hid, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

public theorem shoff_load32_frame {a : BitVec 64} {v : BitVec 32} {P R : Mem 64 → Prop}
    {m : Mem 64} (hm : (P ⋆ R) m) (hL : ∀ mR, R mR → loadVal mR i32 a = some v) :
    loadVal m i32 a = some v := by
  obtain ⟨m1, m2, hu, hdj, hP, hm2⟩ := sep_iff.mp hm
  exact loadVal_frame (by have h1 : (P ⋆ Eq m2) m := sep_iff.mpr ⟨m1, m2, hu, hdj, hP, rfl⟩
                          fperm h1) (hL m2 hm2)

public theorem shoff_load64_frame {a v : BitVec 64} {P R : Mem 64 → Prop}
    {m : Mem 64} (hm : (P ⋆ R) m) (hL : ∀ mR, R mR → loadVal mR i64 a = some v) :
    loadVal m i64 a = some v := by
  obtain ⟨m1, m2, hu, hdj, hP, hm2⟩ := sep_iff.mp hm
  exact loadVal_frame (by have h1 : (P ⋆ Eq m2) m := sep_iff.mpr ⟨m1, m2, hu, hdj, hP, rfl⟩
                          fperm h1) (hL m2 hm2)

public theorem shoff_bv64_add_shift_eq (a b : Int) (B : Nat) :
    ((BitVec.ofInt 64 a).toNat + (BitVec.ofInt 64 b).toNat + B) % 2 ^ 64 =
      ((BitVec.ofInt 64 (a + b)).toNat + B) % 2 ^ 64 := by
  rw [← shoff_bv64_ofInt_add, BitVec.toNat_add, Nat.mod_add_mod]

/-! ## 2. Export 1 WP Proof: `brep_shoff_offset_analytic_surf` -/

private theorem shoff_offset_surf_write_join
    {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {inPtr outPtr : BitVec 64} {s outS : VkabSurfModel} {R : Mem 64 → Prop}
    (hMem : (ShoffSurfSlot outPtr ⋆ R) m)
    (hRo : ∀ mR, R mR → ShoffSurfRoAt inPtr s mR)
    (hOutRng : ShoffSurfInRange outS)
    (hFEq : outS.surfId = s.surfId ∧ outS.kind = s.kind ∧
      outS.frameScale = s.frameScale ∧ outS.ux = s.ux ∧ outS.uy = s.uy ∧
      outS.uz = s.uz ∧ outS.vx = s.vx ∧ outS.vy = s.vy ∧ outS.vz = s.vz ∧
      outS.wx = s.wx ∧ outS.wy = s.wy ∧ outS.wz = s.wz)
    (hRet : ∀ m', (ShoffSurfAt outPtr outS ⋆ R) m' → Q (1#64, ()) m') :
    wp Γ Q X
      (Expr.load i32 (Arg.var inPtr) fun ld =>
      Expr.store (t := i32) (Arg.var ld) (Arg.var outPtr) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var inPtr, Arg.imm 4#64, ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.load i32 (Arg.var p) fun ld =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var outPtr, Arg.imm 4#64, ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.store (t := i32) (Arg.var ld) (Arg.var p) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var outPtr, Arg.imm 8#64, ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 s.frameScale)) (Arg.var p) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var outPtr, Arg.imm 16#64, ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 outS.cx)) (Arg.var p) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var outPtr, Arg.imm 24#64, ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 outS.cy)) (Arg.var p) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var outPtr, Arg.imm 32#64, ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 outS.cz)) (Arg.var p) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var inPtr, Arg.imm 40#64, ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.load i64 (Arg.var p) fun ld =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var outPtr, Arg.imm 40#64, ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.store (t := i64) (Arg.var ld) (Arg.var p) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var inPtr, Arg.imm 48#64, ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.load i64 (Arg.var p) fun ld =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var outPtr, Arg.imm 48#64, ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.store (t := i64) (Arg.var ld) (Arg.var p) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var inPtr, Arg.imm 56#64, ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.load i64 (Arg.var p) fun ld =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var outPtr, Arg.imm 56#64, ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.store (t := i64) (Arg.var ld) (Arg.var p) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var inPtr, Arg.imm 64#64, ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.load i64 (Arg.var p) fun ld =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var outPtr, Arg.imm 64#64, ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.store (t := i64) (Arg.var ld) (Arg.var p) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var inPtr, Arg.imm 72#64, ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.load i64 (Arg.var p) fun ld =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var outPtr, Arg.imm 72#64, ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.store (t := i64) (Arg.var ld) (Arg.var p) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var inPtr, Arg.imm 80#64, ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.load i64 (Arg.var p) fun ld =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var outPtr, Arg.imm 80#64, ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.store (t := i64) (Arg.var ld) (Arg.var p) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var inPtr, Arg.imm 88#64, ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.load i64 (Arg.var p) fun ld =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var outPtr, Arg.imm 88#64, ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.store (t := i64) (Arg.var ld) (Arg.var p) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var inPtr, Arg.imm 96#64, ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.load i64 (Arg.var p) fun ld =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var outPtr, Arg.imm 96#64, ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.store (t := i64) (Arg.var ld) (Arg.var p) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var inPtr, Arg.imm 104#64, ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.load i64 (Arg.var p) fun ld =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var outPtr, Arg.imm 104#64, ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.store (t := i64) (Arg.var ld) (Arg.var p) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var outPtr, Arg.imm 112#64, ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 outS.r1)) (Arg.var p) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var outPtr, Arg.imm 120#64, ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 outS.r2)) (Arg.var p) <|
      Expr.ret (Arg.imm 1#64, ())) m := by
  rcases hFEq with ⟨hIdE, hKE, hScE, hUxE, hUyE, hUzE, hVxE, hVyE, hVzE, hWxE, hWyE, hWzE⟩
  rw [shoff_surfSlot_eq] at hMem
  have hm0 : ((fun mx => ∃ w : BitVec 32, cell (t := i32) outPtr w mx) ⋆
      ((fun mx => ∃ w : BitVec 32, cell (t := i32) (outPtr + 4#64) w mx) ⋆
       ((fun mx => ∃ w : BitVec 64, cell64 (outPtr + 8#64) w mx) ⋆
        ((fun mx => ∃ w : BitVec 64, cell64 (outPtr + 16#64) w mx) ⋆
         ((fun mx => ∃ w : BitVec 64, cell64 (outPtr + 24#64) w mx) ⋆
          ((fun mx => ∃ w : BitVec 64, cell64 (outPtr + 32#64) w mx) ⋆
           ((fun mx => ∃ w : BitVec 64, cell64 (outPtr + 40#64) w mx) ⋆
            ((fun mx => ∃ w : BitVec 64, cell64 (outPtr + 48#64) w mx) ⋆
             ((fun mx => ∃ w : BitVec 64, cell64 (outPtr + 56#64) w mx) ⋆
              ((fun mx => ∃ w : BitVec 64, cell64 (outPtr + 64#64) w mx) ⋆
               ((fun mx => ∃ w : BitVec 64, cell64 (outPtr + 72#64) w mx) ⋆
                ((fun mx => ∃ w : BitVec 64, cell64 (outPtr + 80#64) w mx) ⋆
                 ((fun mx => ∃ w : BitVec 64, cell64 (outPtr + 88#64) w mx) ⋆
                  ((fun mx => ∃ w : BitVec 64, cell64 (outPtr + 96#64) w mx) ⋆
                   ((fun mx => ∃ w : BitVec 64, cell64 (outPtr + 104#64) w mx) ⋆
                    ((fun mx => ∃ w : BitVec 64, cell64 (outPtr + 112#64) w mx) ⋆
                     ((fun mx => ∃ w : BitVec 64, cell64 (outPtr + 120#64) w mx) ⋆
                      R))))))))))))))))) m := by fperm hMem
  have hRoM := shoff_frame_surf hMem hRo
  have hAdd64 : ∀ {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]} {mx : Mem 64},
      wp Γ Q X (k (a + b, ())) mx →
      wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var a, Arg.imm b, ()) } k) mx := fun h => h
  apply shoff_wp_load32 hRoM.2.1
  apply shoff_wp_store32_slot hm0; intro m1 hm1
  apply hAdd64
  apply shoff_wp_load32 (shoff_load32_frame
    (by fperm hm1 : (_ ⋆ R) m1) fun _ hR => (hRo _ hR).2.2.1)
  apply hAdd64
  apply shoff_wp_store32_step hm1; intro m2 hm2
  apply hAdd64
  apply shoff_wp_store64_step hm2; intro m3 hm3
  apply hAdd64
  apply shoff_wp_store64_step hm3; intro m4 hm4
  apply hAdd64
  apply shoff_wp_store64_step hm4; intro m5 hm5
  apply hAdd64
  apply shoff_wp_store64_step hm5; intro m6 hm6
  apply hAdd64
  apply shoff_wp_load64 (shoff_load64_frame (by fperm hm6 : (_ ⋆ R) m6) fun _ hR =>
    (hRo _ hR).2.2.2.2.2.2.2.1)
  apply hAdd64
  apply shoff_wp_store64_step hm6; intro m7 hm7
  apply hAdd64
  apply shoff_wp_load64 (shoff_load64_frame (by fperm hm7 : (_ ⋆ R) m7) fun _ hR =>
    (hRo _ hR).2.2.2.2.2.2.2.2.1)
  apply hAdd64
  apply shoff_wp_store64_step hm7; intro m8 hm8
  apply hAdd64
  apply shoff_wp_load64 (shoff_load64_frame (by fperm hm8 : (_ ⋆ R) m8) fun _ hR =>
    (hRo _ hR).2.2.2.2.2.2.2.2.2.1)
  apply hAdd64
  apply shoff_wp_store64_step hm8; intro m9 hm9
  apply hAdd64
  apply shoff_wp_load64 (shoff_load64_frame (by fperm hm9 : (_ ⋆ R) m9) fun _ hR =>
    (hRo _ hR).2.2.2.2.2.2.2.2.2.2.1)
  apply hAdd64
  apply shoff_wp_store64_step hm9; intro m10 hm10
  apply hAdd64
  apply shoff_wp_load64 (shoff_load64_frame (by fperm hm10 : (_ ⋆ R) m10) fun _ hR =>
    (hRo _ hR).2.2.2.2.2.2.2.2.2.2.2.1)
  apply hAdd64
  apply shoff_wp_store64_step hm10; intro m11 hm11
  apply hAdd64
  apply shoff_wp_load64 (shoff_load64_frame (by fperm hm11 : (_ ⋆ R) m11) fun _ hR =>
    (hRo _ hR).2.2.2.2.2.2.2.2.2.2.2.2.1)
  apply hAdd64
  apply shoff_wp_store64_step hm11; intro m12 hm12
  apply hAdd64
  apply shoff_wp_load64 (shoff_load64_frame (by fperm hm12 : (_ ⋆ R) m12) fun _ hR =>
    (hRo _ hR).2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  apply hAdd64
  apply shoff_wp_store64_step hm12; intro m13 hm13
  apply hAdd64
  apply shoff_wp_load64 (shoff_load64_frame (by fperm hm13 : (_ ⋆ R) m13) fun _ hR =>
    (hRo _ hR).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  apply hAdd64
  apply shoff_wp_store64_step hm13; intro m14 hm14
  apply hAdd64
  apply shoff_wp_load64 (shoff_load64_frame (by fperm hm14 : (_ ⋆ R) m14) fun _ hR =>
    (hRo _ hR).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  apply hAdd64
  apply shoff_wp_store64_step hm14; intro m15 hm15
  apply hAdd64
  apply shoff_wp_store64_step hm15; intro m16 hm16
  apply hAdd64
  apply shoff_wp_store64_step hm16; intro m17 hm17
  rw [← hIdE, ← hKE, ← hScE, ← hUxE, ← hUyE, ← hUzE,
      ← hVxE, ← hVyE, ← hVzE, ← hWxE, ← hWyE, ← hWzE] at hm17
  have hFin : (ShoffSurfAt outPtr outS ⋆ R) m17 :=
    shoff_sep_weaken_l (by fperm hm17) fun _ hC => ⟨hOutRng, hC⟩
  exact hRet m17 hFin

private theorem shoff_offset_surf_plane_branch
    {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {inPtr tNum tDen : BitVec 64} {s : VkabSurfModel}
    {J : Cont [i64, i64, i64, i64, i64]}
    (hSdiv : Γ.Has "brep_shoff_sdiv_pos" shoffSDivPosSpec)
    (hVal : VkabSurfValid s) (htNB : vkabInCoord tNum.toInt)
    (htD1 : 1 ≤ tDen.toNat) (htD2 : tDen.toNat ≤ 1024)
    (hP : s.kind = vkabSurfPlane)
    (lwx : loadVal m i64 (inPtr + 88#64) = some (BitVec.ofInt 64 s.wx))
    (lwy : loadVal m i64 (inPtr + 96#64) = some (BitVec.ofInt 64 s.wy))
    (lwz : loadVal m i64 (inPtr + 104#64) = some (BitVec.ofInt 64 s.wz))
    (hF3 : ShoffHoldPost (¬ ShoffOffsetSurfOk s tNum.toInt tDen.toNat → Q (3#64, ()) m))
    (hJ : ∀ xs ml,
      let outS := shoffOffsetSurf s tNum.toInt tDen.toNat
      (ml = m ∧ ShoffOffsetSurfOk s tNum.toInt tDen.toNat ∧
        xs.1 = BitVec.ofInt 64 outS.cx ∧ xs.2.1 = BitVec.ofInt 64 outS.cy ∧
        xs.2.2.1 = BitVec.ofInt 64 outS.cz ∧ xs.2.2.2.1 = BitVec.ofInt 64 outS.r1 ∧
        xs.2.2.2.2.1 = BitVec.ofInt 64 outS.r2) → J xs ml) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var tDen, Arg.var (BitVec.ofNat 64 s.frameScale), ()) }
        fun ⟨p, ⟨⟩⟩ =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var inPtr, Arg.imm 88#64, ()) } fun ⟨p_1, ⟨⟩⟩ =>
      Expr.load i64 (Arg.var p_1) fun ld =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var tNum, Arg.var ld, ()) } fun ⟨p_1, ⟨⟩⟩ =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var inPtr, Arg.imm 96#64, ()) } fun ⟨p_2, ⟨⟩⟩ =>
      Expr.load i64 (Arg.var p_2) fun ld =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var tNum, Arg.var ld, ()) } fun ⟨p_2, ⟨⟩⟩ =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var inPtr, Arg.imm 104#64, ()) } fun ⟨p_3, ⟨⟩⟩ =>
      Expr.load i64 (Arg.var p_3) fun ld =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var tNum, Arg.var ld, ()) } fun ⟨p_3, ⟨⟩⟩ =>
      Expr.call (as := [i64, i64]) (bs := [i64]) "brep_shoff_sdiv_pos"
        (Arg.var p_1, Arg.var p, ()) fun ⟨p_4, ⟨⟩⟩ =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p_4, Arg.var p, ()) } fun ⟨p_5, ⟨⟩⟩ =>
      Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 .bool rfl,
                  args := (Arg.var p_5, Arg.var p_1, ()) } fun ⟨p_1, ⟨⟩⟩ =>
      Expr.jnz (Arg.var p_1) (Expr.ret (Arg.imm 3#64, ())) <|
      Expr.call (as := [i64, i64]) (bs := [i64]) "brep_shoff_sdiv_pos"
        (Arg.var p_2, Arg.var p, ()) fun ⟨p_1, ⟨⟩⟩ =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p_1, Arg.var p, ()) } fun ⟨p_5, ⟨⟩⟩ =>
      Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 .bool rfl,
                  args := (Arg.var p_5, Arg.var p_2, ()) } fun ⟨p_2, ⟨⟩⟩ =>
      Expr.jnz (Arg.var p_2) (Expr.ret (Arg.imm 3#64, ())) <|
      Expr.call (as := [i64, i64]) (bs := [i64]) "brep_shoff_sdiv_pos"
        (Arg.var p_3, Arg.var p, ()) fun ⟨p_2, ⟨⟩⟩ =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p_2, Arg.var p, ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 .bool rfl,
                  args := (Arg.var p, Arg.var p_3, ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.jnz (Arg.var p) (Expr.ret (Arg.imm 3#64, ())) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var (BitVec.ofInt 64 s.cx), Arg.var p_4, ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var (BitVec.ofInt 64 s.cy), Arg.var p_1, ()) } fun ⟨p_1, ⟨⟩⟩ =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var (BitVec.ofInt 64 s.cz), Arg.var p_2, ()) } fun ⟨p_2, ⟨⟩⟩ =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p, Arg.imm 16384#64, ()) } fun ⟨p_3, ⟨⟩⟩ =>
      Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 .bool rfl,
                  args := (Arg.var p_3, Arg.imm 32768#64, ()) } fun ⟨p_3, ⟨⟩⟩ =>
      Expr.jnz (Arg.var p_3) (Expr.ret (Arg.imm 3#64, ())) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p_1, Arg.imm 16384#64, ()) } fun ⟨p_3, ⟨⟩⟩ =>
      Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 .bool rfl,
                  args := (Arg.var p_3, Arg.imm 32768#64, ()) } fun ⟨p_3, ⟨⟩⟩ =>
      Expr.jnz (Arg.var p_3) (Expr.ret (Arg.imm 3#64, ())) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p_2, Arg.imm 16384#64, ()) } fun ⟨p_3, ⟨⟩⟩ =>
      Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 .bool rfl,
                  args := (Arg.var p_3, Arg.imm 32768#64, ()) } fun ⟨p_3, ⟨⟩⟩ =>
      Expr.jnz (Arg.var p_3) (Expr.ret (Arg.imm 3#64, ())) <|
      Expr.jump J (Arg.var p, Arg.var p_1, Arg.var p_2,
        Arg.var (BitVec.ofInt 64 s.r1), Arg.var (BitVec.ofInt 64 s.r2), ())) m := by
  have hVal' := hVal
  unfold VkabSurfValid at hVal'; dsimp only at hVal'
  rcases hVal' with ⟨_, _, hsc1, hsc2, hcxV, hcyV, hczV, _, _, _, _, _, _,
    hwxV, hwyV, hwzV, _, _, _, _, _, _, _, _, _, _, _, _⟩
  have htNEq : BitVec.ofInt 64 tNum.toInt = tNum := BitVec.ofInt_toInt
  sym =>
    fsteps_nogrp; ftactic => apply shoff_wp_load64 lwx
    fsteps_nogrp; ftactic => apply shoff_wp_load64 lwy
    fsteps_nogrp; ftactic => apply shoff_wp_load64 lwz
    fsteps_nogrp
    ftactic =>
      have hDen : (tDen * BitVec.ofNat 64 s.frameScale).toNat = tDen.toNat * s.frameScale := by
        rw [BitVec.toNat_mul, shoff_bv64_ofNat_toNat (by omega),
            Nat.mod_eq_of_lt (by have := Nat.mul_le_mul htD2 hsc2; omega)]
      have hPB : (16384 * 1024 : Int) ≤ 2 ^ 62 := by decide
      have hPwx := shoff_in_range_prod (A := 16384) (B := 1024)
        (by unfold vkabInCoord vkabCoordBound at htNB; exact htNB)
        (by unfold vkabInFrame vkabFrameScaleMaxI at hwxV; exact hwxV)
      have hPwy := shoff_in_range_prod (A := 16384) (B := 1024)
        (by unfold vkabInCoord vkabCoordBound at htNB; exact htNB)
        (by unfold vkabInFrame vkabFrameScaleMaxI at hwyV; exact hwyV)
      have hPwz := shoff_in_range_prod (A := 16384) (B := 1024)
        (by unfold vkabInCoord vkabCoordBound at htNB; exact htNB)
        (by unfold vkabInFrame vkabFrameScaleMaxI at hwzV; exact hwzV)
      have hTxBv : tNum * BitVec.ofInt 64 s.wx = BitVec.ofInt 64 (tNum.toInt * s.wx) := by
        rw [← shoff_bv64_ofInt_mul, htNEq]
      have hTyBv : tNum * BitVec.ofInt 64 s.wy = BitVec.ofInt 64 (tNum.toInt * s.wy) := by
        rw [← shoff_bv64_ofInt_mul, htNEq]
      have hTzBv : tNum * BitVec.ofInt 64 s.wz = BitVec.ofInt 64 (tNum.toInt * s.wz) := by
        rw [← shoff_bv64_ofInt_mul, htNEq]
      have hNx : (tNum * BitVec.ofInt 64 s.wx).toInt = tNum.toInt * s.wx := by
        rw [hTxBv, shoff_bv64_ofInt_toInt (shoff_in64_of_bound hPwx hPB)]
      have hNy : (tNum * BitVec.ofInt 64 s.wy).toInt = tNum.toInt * s.wy := by
        rw [hTyBv, shoff_bv64_ofInt_toInt (shoff_in64_of_bound hPwy hPB)]
      have hNz : (tNum * BitVec.ofInt 64 s.wz).toInt = tNum.toInt * s.wz := by
        rw [hTzBv, shoff_bv64_ofInt_toInt (shoff_in64_of_bound hPwz hPB)]
      have hDenBv : tDen * BitVec.ofNat 64 s.frameScale =
          BitVec.ofInt 64 ((tDen.toNat * s.frameScale : Nat) : Int) := by
        rw [shoff_bv64_ofInt_ofNat]; apply BitVec.eq_of_toNat_eq
        rw [hDen, shoff_bv64_ofNat_toNat (by have := Nat.mul_le_mul htD2 hsc2; omega)]
      have hDenPos : 1 ≤ tDen.toNat * s.frameScale := Nat.mul_pos htD1 hsc1
      have hMulIn : ∀ w : Int, -vkabFrameScaleMaxI ≤ w ∧ w ≤ vkabFrameScaleMaxI →
          vkabInI64 (shoffSDivPos (tNum.toInt * w) (tDen.toNat * s.frameScale) *
            ((tDen.toNat * s.frameScale : Nat) : Int)) := fun w hw => by
        have hp := shoff_in_range_prod (A := 16384) (B := 1024)
          (by unfold vkabInCoord vkabCoordBound at htNB; exact htNB)
          (by unfold vkabFrameScaleMaxI at hw; exact hw)
        have h1 := shoff_sdiv_pos_bound (v := tNum.toInt * w)
          (d := tDen.toNat * s.frameScale) hDenPos
        have h2 : -(16384 * 1024 : Int) ≤
            shoffSDivPos (tNum.toInt * w) (tDen.toNat * s.frameScale) ∧
            shoffSDivPos (tNum.toInt * w) (tDen.toNat * s.frameScale) ≤ 16384 * 1024 := by omega
        exact shoff_in64_of_bound (shoff_in_range_prod h2 (B := 1024 * 1024)
          (by have := Nat.mul_le_mul htD2 hsc2; omega)) (by decide)
      apply wp_call_of_spec; apply hSdiv
      dsimp only [vals, Arg.val, shoffSDivPosSpec]
      refine ⟨by rw [hNx]; omega, by rw [hNx]; omega, by rw [hDen]; exact hDenPos, ?_⟩
      rw [hNx, hDen]
      sym =>
        fsteps_nogrp
        · ftactic =>
            rw [hDenBv, hTxBv, shoff_bv64_ofInt_mul] at hc
            have hNe := mt (shoff_bv64_ofInt_eq_iff (hMulIn _ hwxV)
              (shoff_in64_of_bound hPwx hPB)).mpr hc
            exact hF3.val fun h => by
              have hK := h.2.2.2.2; rw [ite_eq_left hP] at hK; exact hNe hK.1
        · ftactic =>
            rw [hDenBv, hTxBv, shoff_bv64_ofInt_mul] at hc
            have hDxEq := (shoff_bv64_ofInt_eq_iff (hMulIn _ hwxV)
              (shoff_in64_of_bound hPwx hPB)).mp hc
            clear hc
            apply wp_call_of_spec; apply hSdiv
            dsimp only [vals, Arg.val, shoffSDivPosSpec]
            refine ⟨by rw [hNy]; omega, by rw [hNy]; omega, by rw [hDen]; exact hDenPos, ?_⟩
            rw [hNy, hDen]
            sym =>
              fsteps_nogrp
              · ftactic =>
                  rw [hDenBv, hTyBv, shoff_bv64_ofInt_mul] at hc
                  have hNe := mt (shoff_bv64_ofInt_eq_iff (hMulIn _ hwyV)
                    (shoff_in64_of_bound hPwy hPB)).mpr hc
                  exact hF3.val fun h => by
                    have hK := h.2.2.2.2; rw [ite_eq_left hP] at hK; exact hNe hK.2.1
              · ftactic =>
                  rw [hDenBv, hTyBv, shoff_bv64_ofInt_mul] at hc
                  have hDyEq := (shoff_bv64_ofInt_eq_iff (hMulIn _ hwyV)
                    (shoff_in64_of_bound hPwy hPB)).mp hc
                  clear hc
                  apply wp_call_of_spec; apply hSdiv
                  dsimp only [vals, Arg.val, shoffSDivPosSpec]
                  refine ⟨by rw [hNz]; omega, by rw [hNz]; omega,
                    by rw [hDen]; exact hDenPos, ?_⟩
                  rw [hNz, hDen]
                  have hcxA : vkabInI64 (s.cx +
                      shoffSDivPos (tNum.toInt * s.wx) (tDen.toNat * s.frameScale)) := by
                    have := shoff_sdiv_pos_bound (v := tNum.toInt * s.wx)
                      (d := tDen.toNat * s.frameScale) hDenPos
                    unfold vkabInCoord vkabCoordBound at hcxV; unfold vkabInI64; omega
                  have hcyA : vkabInI64 (s.cy +
                      shoffSDivPos (tNum.toInt * s.wy) (tDen.toNat * s.frameScale)) := by
                    have := shoff_sdiv_pos_bound (v := tNum.toInt * s.wy)
                      (d := tDen.toNat * s.frameScale) hDenPos
                    unfold vkabInCoord vkabCoordBound at hcyV; unfold vkabInI64; omega
                  have hczA : vkabInI64 (s.cz +
                      shoffSDivPos (tNum.toInt * s.wz) (tDen.toNat * s.frameScale)) := by
                    have := shoff_sdiv_pos_bound (v := tNum.toInt * s.wz)
                      (d := tDen.toNat * s.frameScale) hDenPos
                    unfold vkabInCoord vkabCoordBound at hczV; unfold vkabInI64; omega
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        rw [hDenBv, hTzBv, shoff_bv64_ofInt_mul] at hc
                        have hNe := mt (shoff_bv64_ofInt_eq_iff (hMulIn _ hwzV)
                          (shoff_in64_of_bound hPwz hPB)).mpr hc
                        exact hF3.val fun h => by
                          have hK := h.2.2.2.2; rw [ite_eq_left hP] at hK; exact hNe hK.2.2.1
                    · ftactic =>
                        rw [shoff_bv64_add_shift_eq] at hc
                        exact hF3.val fun h => by
                          have hK := h.2.2.2.2; rw [ite_eq_left hP] at hK
                          exact shoff_bv64_shift_fail hcxA (B := 16384) (by decide) hc hK.2.2.2.1
                    · ftactic =>
                        rw [shoff_bv64_add_shift_eq] at hc
                        exact hF3.val fun h => by
                          have hK := h.2.2.2.2; rw [ite_eq_left hP] at hK
                          exact shoff_bv64_shift_fail hcyA (B := 16384) (by decide) hc hK.2.2.2.2.1
                    · ftactic =>
                        rw [shoff_bv64_add_shift_eq] at hc
                        exact hF3.val fun h => by
                          have hK := h.2.2.2.2; rw [ite_eq_left hP] at hK
                          exact shoff_bv64_shift_fail hczA (B := 16384) (by decide) hc hK.2.2.2.2.2
                    · ftactic =>
                        rename_i hDzC bcx bcy
                        rw [hDenBv, hTzBv, shoff_bv64_ofInt_mul] at hDzC
                        have hDzEq := (shoff_bv64_ofInt_eq_iff (hMulIn _ hwzV)
                          (shoff_in64_of_bound hPwz hPB)).mp hDzC
                        rw [shoff_bv64_add_shift_eq] at bcx bcy hc
                        have hcxOk := shoff_bv64_shift_ok hcxA (B := 16384) (by decide) bcx
                        have hcyOk := shoff_bv64_shift_ok hcyA (B := 16384) (by decide) bcy
                        have hczOk := shoff_bv64_shift_ok hczA (B := 16384) (by decide) hc
                        have hOk : ShoffOffsetSurfOk s tNum.toInt tDen.toNat := by
                          refine ⟨hVal, htNB, htD1, htD2, ?_⟩
                          rw [ite_eq_left hP]; exact ⟨hDxEq, hDyEq, hDzEq, hcxOk, hcyOk, hczOk⟩
                        refine ⟨rfl, hOk, ?_, ?_, ?_, ?_, ?_⟩
                        · unfold shoffOffsetSurf; rw [ite_eq_left hP]
                          exact shoff_bv64_ofInt_add _ _
                        · unfold shoffOffsetSurf; rw [ite_eq_left hP]
                          exact shoff_bv64_ofInt_add _ _
                        · unfold shoffOffsetSurf; rw [ite_eq_left hP]
                          exact shoff_bv64_ofInt_add _ _
                        · unfold shoffOffsetSurf; rw [ite_eq_left hP]
                        · unfold shoffOffsetSurf; rw [ite_eq_left hP]

private theorem shoff_offset_surf_cone_branch
    {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {inPtr tNum tDen : BitVec 64} {s : VkabSurfModel}
    {J3 : Cont [i64, i64, i64, i64]}
    (hSdiv : Γ.Has "brep_shoff_sdiv_pos" shoffSDivPosSpec)
    (hIsqrt : Γ.Has "brep_shoff_isqrt_u64" shoffIsqrtU64Spec)
    (hVal : VkabSurfValid s) (htNB : vkabInCoord tNum.toInt)
    (htD1 : 1 ≤ tDen.toNat) (htD2 : tDen.toNat ≤ 1024)
    (hNP : s.kind ≠ vkabSurfPlane)
    (hNCS : ¬(s.kind = vkabSurfCylinder ∨ s.kind = vkabSurfSphere))
    (hNT : s.kind ≠ vkabSurfTorus)
    (lwx : loadVal m i64 (inPtr + 88#64) = some (BitVec.ofInt 64 s.wx))
    (lwy : loadVal m i64 (inPtr + 96#64) = some (BitVec.ofInt 64 s.wy))
    (lwz : loadVal m i64 (inPtr + 104#64) = some (BitVec.ofInt 64 s.wz))
    (hF3 : ShoffHoldPost (¬ ShoffOffsetSurfOk s tNum.toInt tDen.toNat → Q (3#64, ()) m))
    (hJ : ∀ xs ml,
      let outS := shoffOffsetSurf s tNum.toInt tDen.toNat
      (ml = m ∧ ShoffOffsetSurfOk s tNum.toInt tDen.toNat ∧
        xs.1 = BitVec.ofInt 64 outS.cx ∧ xs.2.1 = BitVec.ofInt 64 outS.cy ∧
        xs.2.2.1 = BitVec.ofInt 64 outS.cz ∧ xs.2.2.2.1 = BitVec.ofInt 64 outS.r2) → J3 xs ml) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var (BitVec.ofInt 64 s.r1), Arg.var (BitVec.ofInt 64 s.r1), ()) }
        fun ⟨p, ⟨⟩⟩ =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var (BitVec.ofInt 64 s.r2), Arg.var (BitVec.ofInt 64 s.r2), ()) }
        fun ⟨p_1, ⟨⟩⟩ =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p, Arg.var p_1, ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.call (as := [i64]) (bs := [i64]) "brep_shoff_isqrt_u64" (Arg.var p, ())
        fun ⟨p_2, ⟨⟩⟩ =>
      Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 .bool rfl,
                  args := (Arg.var p_2, Arg.imm 0#64, ()) } fun ⟨p_3, ⟨⟩⟩ =>
      Expr.jnz (Arg.var p_3) (Expr.ret (Arg.imm 3#64, ())) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p_2, Arg.var p_2, ()) } fun ⟨p_4, ⟨⟩⟩ =>
      Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 .bool rfl,
                  args := (Arg.var p_4, Arg.var p, ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.jnz (Arg.var p) (Expr.ret (Arg.imm 3#64, ())) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var tDen, Arg.var (BitVec.ofInt 64 s.r1), ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p, Arg.var (BitVec.ofNat 64 s.frameScale), ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var tNum, Arg.var p_2, ()) } fun ⟨p_5, ⟨⟩⟩ =>
      Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                  args := (Arg.imm 0#64, Arg.var p_5, ()) } fun ⟨p_6, ⟨⟩⟩ =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var inPtr, Arg.imm 88#64, ()) } fun ⟨p_7, ⟨⟩⟩ =>
      Expr.load i64 (Arg.var p_7) fun ld =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p_6, Arg.var ld, ()) } fun ⟨p_7, ⟨⟩⟩ =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var inPtr, Arg.imm 96#64, ()) } fun ⟨p_8, ⟨⟩⟩ =>
      Expr.load i64 (Arg.var p_8) fun ld =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p_6, Arg.var ld, ()) } fun ⟨p_8, ⟨⟩⟩ =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var inPtr, Arg.imm 104#64, ()) } fun ⟨p_9, ⟨⟩⟩ =>
      Expr.load i64 (Arg.var p_9) fun ld =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p_6, Arg.var ld, ()) } fun ⟨p_6, ⟨⟩⟩ =>
      Expr.call (as := [i64, i64]) (bs := [i64]) "brep_shoff_sdiv_pos"
        (Arg.var p_7, Arg.var p, ()) fun ⟨p_9, ⟨⟩⟩ =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p_9, Arg.var p, ()) } fun ⟨p_10, ⟨⟩⟩ =>
      Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 .bool rfl,
                  args := (Arg.var p_10, Arg.var p_7, ()) } fun ⟨p_7, ⟨⟩⟩ =>
      Expr.jnz (Arg.var p_7) (Expr.ret (Arg.imm 3#64, ())) <|
      Expr.call (as := [i64, i64]) (bs := [i64]) "brep_shoff_sdiv_pos"
        (Arg.var p_8, Arg.var p, ()) fun ⟨p_7, ⟨⟩⟩ =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p_7, Arg.var p, ()) } fun ⟨p_10, ⟨⟩⟩ =>
      Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 .bool rfl,
                  args := (Arg.var p_10, Arg.var p_8, ()) } fun ⟨p_8, ⟨⟩⟩ =>
      Expr.jnz (Arg.var p_8) (Expr.ret (Arg.imm 3#64, ())) <|
      Expr.call (as := [i64, i64]) (bs := [i64]) "brep_shoff_sdiv_pos"
        (Arg.var p_6, Arg.var p, ()) fun ⟨p_8, ⟨⟩⟩ =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p_8, Arg.var p, ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 .bool rfl,
                  args := (Arg.var p, Arg.var p_6, ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.jnz (Arg.var p) (Expr.ret (Arg.imm 3#64, ())) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var (BitVec.ofInt 64 s.cx), Arg.var p_9, ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var (BitVec.ofInt 64 s.cy), Arg.var p_7, ()) } fun ⟨p_6, ⟨⟩⟩ =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var (BitVec.ofInt 64 s.cz), Arg.var p_8, ()) } fun ⟨p_7, ⟨⟩⟩ =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p, Arg.imm 16384#64, ()) } fun ⟨p_8, ⟨⟩⟩ =>
      Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 .bool rfl,
                  args := (Arg.var p_8, Arg.imm 32768#64, ()) } fun ⟨p_8, ⟨⟩⟩ =>
      Expr.jnz (Arg.var p_8) (Expr.ret (Arg.imm 3#64, ())) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p_6, Arg.imm 16384#64, ()) } fun ⟨p_8, ⟨⟩⟩ =>
      Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 .bool rfl,
                  args := (Arg.var p_8, Arg.imm 32768#64, ()) } fun ⟨p_8, ⟨⟩⟩ =>
      Expr.jnz (Arg.var p_8) (Expr.ret (Arg.imm 3#64, ())) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p_7, Arg.imm 16384#64, ()) } fun ⟨p_8, ⟨⟩⟩ =>
      Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 .bool rfl,
                  args := (Arg.var p_8, Arg.imm 32768#64, ()) } fun ⟨p_8, ⟨⟩⟩ =>
      Expr.jnz (Arg.var p_8) (Expr.ret (Arg.imm 3#64, ())) <|
      Expr.jump J3 (Arg.var p, Arg.var p_6, Arg.var p_7,
        Arg.var (BitVec.ofInt 64 s.r2), ())) m := by
  have hVal' := hVal
  unfold VkabSurfValid at hVal'; dsimp only at hVal'
  rcases hVal' with ⟨_, hkV, hsc1, hsc2, hcxV, hcyV, hczV, _, _, _, _, _, _,
    hwxV, hwyV, hwzV, hr1V, hr2V, _, _, _, _, _, _, _, _, hcoV, _⟩
  have hCone : s.kind = vkabSurfCone := by
    unfold vkabSurfPlane vkabSurfCylinder vkabSurfCone vkabSurfSphere vkabSurfTorus at *; omega
  have hr1Pos : 0 < s.r1 := (hcoV hCone).1
  have hr2Pos : 0 < s.r2 := (hcoV hCone).2
  have hr1Nat : BitVec.ofInt 64 s.r1 = BitVec.ofNat 64 s.r1.natAbs := by
    rw [← shoff_bv64_ofInt_ofNat]; congr 1; omega
  have hr2Nat : BitVec.ofInt 64 s.r2 = BitVec.ofNat 64 s.r2.natAbs := by
    rw [← shoff_bv64_ofInt_ofNat]; congr 1; omega
  have hr1Le : s.r1.natAbs ≤ 16384 := by unfold vkabInCoord vkabCoordBound at hr1V; omega
  have hr2Le : s.r2.natAbs ≤ 16384 := by unfold vkabInCoord vkabCoordBound at hr2V; omega
  let h2 := s.r1.natAbs * s.r1.natAbs + s.r2.natAbs * s.r2.natAbs
  let h := shoffIsqrt h2
  have h2Lt : h2 < 2 ^ 32 := by
    have := Nat.mul_le_mul hr1Le hr1Le; have := Nat.mul_le_mul hr2Le hr2Le; dsimp only [h2]; omega
  have h2Bv : (BitVec.ofInt 64 s.r1 * BitVec.ofInt 64 s.r1 +
      BitVec.ofInt 64 s.r2 * BitVec.ofInt 64 s.r2).toNat = h2 := by
    rw [hr1Nat, hr2Nat, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul,
        shoff_bv64_ofNat_toNat (by omega), shoff_bv64_ofNat_toNat (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hhLe : h ≤ 65536 := by
    have h1 := (shoff_isqrt_spec h2Lt).1
    change h * h ≤ h2 at h1
    by_cases hgt : 65536 < h
    · have := Nat.mul_lt_mul_of_lt_of_lt hgt hgt; omega
    · omega
  have hhSqEq : (BitVec.ofNat 64 h * BitVec.ofNat 64 h =
      BitVec.ofInt 64 s.r1 * BitVec.ofInt 64 s.r1 +
      BitVec.ofInt 64 s.r2 * BitVec.ofInt 64 s.r2) ↔ h * h = h2 := by
    constructor
    · intro heq; have := congrArg BitVec.toNat heq
      rw [h2Bv, BitVec.toNat_mul, shoff_bv64_ofNat_toNat (by omega),
          Nat.mod_eq_of_lt (by have := Nat.mul_le_mul hhLe hhLe; omega)] at this; exact this
    · intro heq; apply BitVec.eq_of_toNat_eq
      rw [h2Bv, BitVec.toNat_mul, shoff_bv64_ofNat_toNat (by omega),
          Nat.mod_eq_of_lt (by have := Nat.mul_le_mul hhLe hhLe; omega)]; exact heq
  have htNEq : BitVec.ofInt 64 tNum.toInt = tNum := BitVec.ofInt_toInt
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hIsqrt
      dsimp only [vals, Arg.val, shoffIsqrtU64Spec]
      refine ⟨by rw [h2Bv]; exact h2Lt, ?_⟩
      rw [h2Bv]
      sym =>
    fsteps_nogrp
    · ftactic =>
        have h0 : h = 0 := by
          have := congrArg BitVec.toNat hc
          rw [shoff_bv64_ofNat_toNat (by omega)] at this; exact this
        exact hF3.val fun hv => by
          have hK := hv.2.2.2.2; rw [ite_eq_right hNP, ite_eq_right hNCS, ite_eq_right hNT] at hK
          have := hK.2.1; dsimp only [h, h2] at h0; omega
    · ftactic =>
        have hNe := mt hhSqEq.mpr hc
        exact hF3.val fun hv => by
          have hK := hv.2.2.2.2; rw [ite_eq_right hNP, ite_eq_right hNCS, ite_eq_right hNT] at hK
          exact hNe hK.1
    · ftactic =>
        rename_i hhNe0
        have hhPos : 0 < h := by
          have h0 : h ≠ 0 := fun h0 => hhNe0 (by
            apply BitVec.eq_of_toNat_eq; rw [shoff_bv64_ofNat_toNat (by omega)]; exact h0)
          omega
        have hPyth := hhSqEq.mp hc
        clear hhNe0 hc
        sym =>
          fsteps_nogrp; ftactic => apply shoff_wp_load64 lwx
          fsteps_nogrp; ftactic => apply shoff_wp_load64 lwy
          fsteps_nogrp; ftactic => apply shoff_wp_load64 lwz
          fsteps_nogrp
          ftactic =>
            let den := tDen.toNat * s.r1.natAbs * s.frameScale
            let num := -(tNum.toInt * (h : Int))
            have hDenLe : den ≤ 1024 * 16384 * 1024 :=
              Nat.mul_le_mul (Nat.mul_le_mul htD2 hr1Le) hsc2
            have hDenPos : 1 ≤ den := Nat.mul_pos (Nat.mul_pos htD1 (by omega)) hsc1
            have hDenToNat : (tDen * BitVec.ofInt 64 s.r1 *
                BitVec.ofNat 64 s.frameScale).toNat = den := by
              have hm1 : tDen.toNat * s.r1.natAbs < 2 ^ 64 := by
                have := Nat.mul_le_mul htD2 hr1Le; omega
              rw [hr1Nat, BitVec.toNat_mul, BitVec.toNat_mul,
                  shoff_bv64_ofNat_toNat (by omega), shoff_bv64_ofNat_toNat (by omega),
                  Nat.mod_eq_of_lt hm1, Nat.mod_eq_of_lt (by omega)]
            have hDenBv : tDen * BitVec.ofInt 64 s.r1 * BitVec.ofNat 64 s.frameScale =
                BitVec.ofInt 64 (den : Int) := by
              rw [shoff_bv64_ofInt_ofNat]; apply BitVec.eq_of_toNat_eq
              rw [hDenToNat, shoff_bv64_ofNat_toNat (by omega)]
            have hNumB : -(16384 * 65536 : Int) ≤ num ∧ num ≤ 16384 * 65536 := by
              have hp := shoff_in_range_prod (a := tNum.toInt) (b := (h : Int))
                (A := 16384) (B := 65536)
                (by unfold vkabInCoord vkabCoordBound at htNB; exact htNB) (by omega)
              dsimp only [num]; omega
            have hNumBv : (0#64 : BitVec 64) - tNum * BitVec.ofNat 64 (shoffIsqrt h2) =
                BitVec.ofInt 64 num := by
              rw [show (0#64 : BitVec 64) = BitVec.ofInt 64 0 from rfl, ← htNEq,
                  ← shoff_bv64_ofInt_ofNat, shoff_bv64_ofInt_mul, shoff_bv64_ofInt_sub,
                  Int.zero_sub]
            have hCB : (16384 * 65536 * 1024 : Int) ≤ 2 ^ 62 := by decide
            have hPwx : -(16384 * 65536 * 1024 : Int) ≤ num * s.wx ∧
                num * s.wx ≤ 16384 * 65536 * 1024 := by
              have h0 := shoff_in_range_prod hNumB hwxV
              unfold vkabFrameScaleMaxI at h0; exact h0
            have hPwy : -(16384 * 65536 * 1024 : Int) ≤ num * s.wy ∧
                num * s.wy ≤ 16384 * 65536 * 1024 := by
              have h0 := shoff_in_range_prod hNumB hwyV
              unfold vkabFrameScaleMaxI at h0; exact h0
            have hPwz : -(16384 * 65536 * 1024 : Int) ≤ num * s.wz ∧
                num * s.wz ≤ 16384 * 65536 * 1024 := by
              have h0 := shoff_in_range_prod hNumB hwzV
              unfold vkabFrameScaleMaxI at h0; exact h0
            have hNx : ((0#64 - tNum * BitVec.ofNat 64 (shoffIsqrt h2)) *
                BitVec.ofInt 64 s.wx).toInt = num * s.wx := by
              rw [hNumBv, shoff_bv64_ofInt_mul,
                  shoff_bv64_ofInt_toInt (shoff_in64_of_bound hPwx hCB)]
            have hNy : ((0#64 - tNum * BitVec.ofNat 64 (shoffIsqrt h2)) *
                BitVec.ofInt 64 s.wy).toInt = num * s.wy := by
              rw [hNumBv, shoff_bv64_ofInt_mul,
                  shoff_bv64_ofInt_toInt (shoff_in64_of_bound hPwy hCB)]
            have hNz : ((0#64 - tNum * BitVec.ofNat 64 (shoffIsqrt h2)) *
                BitVec.ofInt 64 s.wz).toInt = num * s.wz := by
              rw [hNumBv, shoff_bv64_ofInt_mul,
                  shoff_bv64_ofInt_toInt (shoff_in64_of_bound hPwz hCB)]
            have hMulIn : ∀ (w : Int), -vkabFrameScaleMaxI ≤ w ∧ w ≤ vkabFrameScaleMaxI →
                vkabInI64 (shoffSDivPos (num * w) den * (den : Int)) := fun w hw => by
              have hp := shoff_in_range_prod hNumB hw
              have hAbs : (shoffSDivPos (num * w) den * (den : Int)).natAbs ≤ (num * w).natAbs := by
                unfold shoffSDivPos
                rw [Int.natAbs_mul, Int.natAbs_natCast]
                split
                · rw [Int.natAbs_neg, Int.natAbs_natCast]; exact Nat.div_mul_le_self _ _
                · rw [Int.natAbs_natCast]; exact Nat.div_mul_le_self _ _
              unfold vkabInI64; unfold vkabFrameScaleMaxI at hp; omega
            apply wp_call_of_spec; apply hSdiv
            dsimp only [vals, Arg.val, shoffSDivPosSpec]
            refine ⟨by rw [hNx]; omega,
              by rw [hNx]; omega,
              by rw [hDenToNat]; exact hDenPos, ?_⟩
            rw [hNx, hDenToNat]
            sym =>
              fsteps_nogrp
              · ftactic =>
                  rw [hDenBv, hNumBv, shoff_bv64_ofInt_mul, shoff_bv64_ofInt_mul] at hc
                  have hNe := mt (shoff_bv64_ofInt_eq_iff (hMulIn _ hwxV)
                    (shoff_in64_of_bound hPwx hCB)).mpr hc
                  exact hF3.val fun hv => by
                    have hK := hv.2.2.2.2
                    rw [ite_eq_right hNP, ite_eq_right hNCS, ite_eq_right hNT] at hK
                    exact hNe hK.2.2.1
              · ftactic =>
                  rw [hDenBv, hNumBv, shoff_bv64_ofInt_mul, shoff_bv64_ofInt_mul] at hc
                  have hDxEq := (shoff_bv64_ofInt_eq_iff (hMulIn _ hwxV)
                    (shoff_in64_of_bound hPwx hCB)).mp hc
                  clear hc
                  apply wp_call_of_spec; apply hSdiv
                  dsimp only [vals, Arg.val, shoffSDivPosSpec]
                  refine ⟨by rw [hNy]; omega,
                    by rw [hNy]; omega,
                    by rw [hDenToNat]; exact hDenPos, ?_⟩
                  rw [hNy, hDenToNat]
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        rw [hDenBv, hNumBv, shoff_bv64_ofInt_mul, shoff_bv64_ofInt_mul] at hc
                        have hNe := mt (shoff_bv64_ofInt_eq_iff (hMulIn _ hwyV)
                          (shoff_in64_of_bound hPwy hCB)).mpr hc
                        exact hF3.val fun hv => by
                          have hK := hv.2.2.2.2
                          rw [ite_eq_right hNP, ite_eq_right hNCS, ite_eq_right hNT] at hK
                          exact hNe hK.2.2.2.1
                    · ftactic =>
                        rw [hDenBv, hNumBv, shoff_bv64_ofInt_mul, shoff_bv64_ofInt_mul] at hc
                        have hDyEq := (shoff_bv64_ofInt_eq_iff (hMulIn _ hwyV)
                          (shoff_in64_of_bound hPwy hCB)).mp hc
                        clear hc
                        apply wp_call_of_spec; apply hSdiv
                        dsimp only [vals, Arg.val, shoffSDivPosSpec]
                        refine ⟨by rw [hNz]; omega,
                          by rw [hNz]; omega,
                          by rw [hDenToNat]; exact hDenPos, ?_⟩
                        rw [hNz, hDenToNat]
                        have hcxA : vkabInI64 (s.cx + shoffSDivPos (num * s.wx) den) := by
                          have := shoff_sdiv_pos_bound (v := num * s.wx) (d := den) hDenPos
                          unfold vkabInCoord vkabCoordBound at hcxV; unfold vkabInI64; omega
                        have hcyA : vkabInI64 (s.cy + shoffSDivPos (num * s.wy) den) := by
                          have := shoff_sdiv_pos_bound (v := num * s.wy) (d := den) hDenPos
                          unfold vkabInCoord vkabCoordBound at hcyV; unfold vkabInI64; omega
                        have hczA : vkabInI64 (s.cz + shoffSDivPos (num * s.wz) den) := by
                          have := shoff_sdiv_pos_bound (v := num * s.wz) (d := den) hDenPos
                          unfold vkabInCoord vkabCoordBound at hczV; unfold vkabInI64; omega
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              rw [hDenBv, hNumBv, shoff_bv64_ofInt_mul, shoff_bv64_ofInt_mul] at hc
                              have hNe := mt (shoff_bv64_ofInt_eq_iff (hMulIn _ hwzV)
                                (shoff_in64_of_bound hPwz hCB)).mpr hc
                              exact hF3.val fun hv => by
                                have hK := hv.2.2.2.2
                                rw [ite_eq_right hNP, ite_eq_right hNCS, ite_eq_right hNT] at hK
                                exact hNe hK.2.2.2.2.1
                          · ftactic =>
                              rw [shoff_bv64_add_shift_eq] at hc
                              exact hF3.val fun hv => by
                                have hK := hv.2.2.2.2
                                rw [ite_eq_right hNP, ite_eq_right hNCS, ite_eq_right hNT] at hK
                                exact shoff_bv64_shift_fail hcxA (B := 16384) (by decide) hc
                                  hK.2.2.2.2.2.1
                          · ftactic =>
                              rw [shoff_bv64_add_shift_eq] at hc
                              exact hF3.val fun hv => by
                                have hK := hv.2.2.2.2
                                rw [ite_eq_right hNP, ite_eq_right hNCS, ite_eq_right hNT] at hK
                                exact shoff_bv64_shift_fail hcyA (B := 16384) (by decide) hc
                                  hK.2.2.2.2.2.2.1
                          · ftactic =>
                              rw [shoff_bv64_add_shift_eq] at hc
                              exact hF3.val fun hv => by
                                have hK := hv.2.2.2.2
                                rw [ite_eq_right hNP, ite_eq_right hNCS, ite_eq_right hNT] at hK
                                exact shoff_bv64_shift_fail hczA (B := 16384) (by decide) hc
                                  hK.2.2.2.2.2.2.2
                          · ftactic =>
                              rename_i hDzC bcx bcy
                              rw [hDenBv, hNumBv, shoff_bv64_ofInt_mul,
                                  shoff_bv64_ofInt_mul] at hDzC
                              have hDzEq := (shoff_bv64_ofInt_eq_iff (hMulIn _ hwzV)
                                (shoff_in64_of_bound hPwz hCB)).mp hDzC
                              rw [shoff_bv64_add_shift_eq] at bcx bcy hc
                              have hcxOk := shoff_bv64_shift_ok hcxA (B := 16384) (by decide) bcx
                              have hcyOk := shoff_bv64_shift_ok hcyA (B := 16384) (by decide) bcy
                              have hczOk := shoff_bv64_shift_ok hczA (B := 16384) (by decide) hc
                              have hOk : ShoffOffsetSurfOk s tNum.toInt tDen.toNat := by
                                refine ⟨hVal, htNB, htD1, htD2, ?_⟩
                                rw [ite_eq_right hNP, ite_eq_right hNCS, ite_eq_right hNT]
                                exact ⟨hPyth, hhPos, hDxEq, hDyEq, hDzEq, hcxOk, hcyOk, hczOk⟩
                              refine ⟨rfl, hOk, ?_, ?_, ?_, ?_⟩
                              · unfold shoffOffsetSurf
                                rw [ite_eq_right hNP, ite_eq_right hNCS, ite_eq_right hNT]
                                exact shoff_bv64_ofInt_add _ _
                              · unfold shoffOffsetSurf
                                rw [ite_eq_right hNP, ite_eq_right hNCS, ite_eq_right hNT]
                                exact shoff_bv64_ofInt_add _ _
                              · unfold shoffOffsetSurf
                                rw [ite_eq_right hNP, ite_eq_right hNCS, ite_eq_right hNT]
                                exact shoff_bv64_ofInt_add _ _
                              · unfold shoffOffsetSurf
                                rw [ite_eq_right hNP, ite_eq_right hNCS, ite_eq_right hNT]

/-- 9. **[EXPORT 1]** `brep_shoff_offset_analytic_surf`: total-correctness WP proof across all
5 analytic surface kinds (`Plane`, `Cylinder`, `Sphere`, `Torus`, Pythagorean `Cone`). -/
public theorem shoff_offset_analytic_surf_wp (Γ : Env)
    (hChk : Γ.Has "brep_shoff_check_surf" shoffCheckSurfSpec)
    (hSdiv : Γ.Has "brep_shoff_sdiv_pos" shoffSDivPosSpec)
    (hIsqrt : Γ.Has "brep_shoff_isqrt_u64" shoffIsqrtU64Spec) :
    ∀ xs m Q X, shoffOffsetSurfSpec xs m Q X →
      Func.wp Γ brep_shoff_offset_analytic_surf.body xs m Q X := by
  dsimp only [brep_shoff_offset_analytic_surf, shoffOffsetSurfSpec]
  rintro ⟨inPtr, tNum, tDen, outPtr, ⟨⟩⟩ m Q X
    (⟨hNull, hQ0⟩ | ⟨s, R, hInNe, hOutNe, hMem, hRo, hQ⟩)
  · dsimp only [Func.wp, brep_shoff_offset_analytic_surf_body]
    sym => fsteps_nogrp
  · dsimp only at hInNe hOutNe hMem hRo hQ
    have hHold : ShoffHoldPost (∀ rc m',
        (rc = 1#64 ↔ ShoffOffsetSurfOk s tNum.toInt tDen.toNat) →
        (rc = 1#64 → (ShoffSurfAt outPtr (shoffOffsetSurf s tNum.toInt tDen.toNat) ⋆ R) m') →
        (rc ≠ 1#64 → rc = 3#64 ∧ (ShoffSurfSlot outPtr ⋆ R) m') →
        Q (rc, ()) m') := ⟨hQ⟩
    clear hQ
    have hF3 : ShoffHoldPost (¬ ShoffOffsetSurfOk s tNum.toInt tDen.toNat → Q (3#64, ()) m) :=
      ⟨fun hN => hHold.val 3#64 m (shoff_fail3_iff hN) (fun h => absurd h (by decide))
        (fun _ => ⟨rfl, hMem⟩)⟩
    have hSRo := shoff_frame_surf hMem hRo
    have hSRo' := hSRo
    rcases hSRo' with ⟨hRng, lid, lk, lsc, lcx, lcy, lcz, lux, luy, luz, lvx, lvy, lvz,
      lwx, lwy, lwz, lr1, lr2⟩
    have htNIn : vkabInI64 tNum.toInt := ⟨tNum.le_toInt, tNum.toInt_lt⟩
    dsimp only [Func.wp, brep_shoff_offset_analytic_surf_body]
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hChk
        dsimp only [vals, Arg.val, shoffCheckSurfSpec]
        right; refine ⟨s, hInNe, hSRo, fun rc hRcIff _ => ?_⟩
        sym =>
          fsteps_nogrp
          · ftactic => exact hF3.val fun h => (mt hRcIff.mpr hc) h.1
          · ftactic =>
              have hEq : BitVec.ofInt 64 tNum.toInt = tNum := BitVec.ofInt_toInt
              rw [← hEq] at hc
              exact hF3.val fun h =>
                shoff_bv64_shift_fail htNIn (B := 16384) (by decide) hc h.2.1
          · ftactic =>
              have h0 : tDen.toNat = 0 := congrArg BitVec.toNat hc
              exact hF3.val fun h => by have := h.2.2.1; omega
          · ftactic =>
              have h1024 : BitVec.toNat (1024 : BitVec 64) = 1024 := rfl
              rw [h1024] at hc
              exact hF3.val fun h => by
                have := h.2.2.2.1; unfold vkabFrameScaleMax at this; omega
          · ftactic =>
              rename_i hRc1 htNok htDNe0
              have hVal : VkabSurfValid s := hRcIff.mp hRc1
              have hVal' := hVal
              unfold VkabSurfValid at hVal'; dsimp only at hVal'
              rcases hVal' with ⟨hidV, hkV, hsc1, hsc2, hcxV, hcyV, hczV,
                _, _, _, _, _, _, hwxV, hwyV, hwzV, hr1V, hr2V, _, _, _, _, _, _, _, _, _, _⟩
              have htNB : vkabInCoord tNum.toInt := by
                have hEq : BitVec.ofInt 64 tNum.toInt = tNum := BitVec.ofInt_toInt
                rw [← hEq] at htNok
                exact shoff_bv64_shift_ok htNIn (B := 16384) (by decide) htNok
              have htD1 : 1 ≤ tDen.toNat := by
                have h0 : tDen.toNat ≠ 0 := fun h0 => htDNe0 (BitVec.eq_of_toNat_eq h0)
                omega
              have htD2 : tDen.toNat ≤ 1024 := by
                have h1024 : BitVec.toNat (1024 : BitVec 64) = 1024 := rfl
                rw [h1024] at hc; omega
              clear hRc1 hRcIff htNok htDNe0 hc
              sym =>
                fsteps_nogrp; ftactic => apply shoff_wp_load32 lk
                fsteps_nogrp; ftactic => apply shoff_wp_load64 lsc
                fsteps_nogrp; ftactic => apply shoff_wp_load64 lcx
                fsteps_nogrp; ftactic => apply shoff_wp_load64 lcy
                fsteps_nogrp; ftactic => apply shoff_wp_load64 lcz
                fsteps_nogrp; ftactic => apply shoff_wp_load64 lr1
                fsteps_nogrp; ftactic => apply shoff_wp_load64 lr2
                fsteps_nogrp
                ftactic =>
                  let outS := shoffOffsetSurf s tNum.toInt tDen.toNat
                  let Pjoin : Tup Val [i64, i64, i64, i64, i64] → Mem 64 → Prop :=
                    fun (ocx, ocy, ocz, or1, or2, ()) ml =>
                      ml = m ∧ ShoffOffsetSurfOk s tNum.toInt tDen.toNat ∧
                      ocx = BitVec.ofInt 64 outS.cx ∧ ocy = BitVec.ofInt 64 outS.cy ∧
                      ocz = BitVec.ofInt 64 outS.cz ∧ or1 = BitVec.ofInt 64 outS.r1 ∧
                      or2 = BitVec.ofInt 64 outS.r2
                  apply wp_join_group (ts := [i64, i64, i64, i64, i64]) (P := Pjoin)
                  · rintro _J ⟨ocx, ocy, ocz, or1, or2, ⟨⟩⟩ ml ⟨hml, hOk, rfl, rfl, rfl, rfl, rfl⟩
                    subst hml
                    have hOutRng := shoff_surf_inRange_of_valid (shoff_offset_surf_valid hOk)
                    have hFEq : outS.surfId = s.surfId ∧ outS.kind = s.kind ∧
                        outS.frameScale = s.frameScale ∧ outS.ux = s.ux ∧ outS.uy = s.uy ∧
                        outS.uz = s.uz ∧ outS.vx = s.vx ∧ outS.vy = s.vy ∧ outS.vz = s.vz ∧
                        outS.wx = s.wx ∧ outS.wy = s.wy ∧ outS.wz = s.wz := by
                      dsimp only [outS]; unfold shoffOffsetSurf
                      by_cases h1 : s.kind = vkabSurfPlane
                      · rw [ite_eq_left h1]
                        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                      · rw [ite_eq_right h1]
                        by_cases h2 : s.kind = vkabSurfCylinder ∨ s.kind = vkabSurfSphere
                        · rw [ite_eq_left h2]
                          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                        · rw [ite_eq_right h2]
                          by_cases h3 : s.kind = vkabSurfTorus
                          · rw [ite_eq_left h3]
                            exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                          · rw [ite_eq_right h3]
                            exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                    exact shoff_offset_surf_write_join hMem hRo hOutRng hFEq fun m' hm' =>
                      hHold.val 1#64 m' ⟨fun _ => hOk, fun _ => rfl⟩
                        (fun _ => hm') (fun h => absurd rfl h)
                  · intro _J _hJ
                    have hKindEq : ∀ k : Nat, k < 2 ^ 64 →
                        (BitVec.setWidth 64 (BitVec.ofNat 32 s.kind) = BitVec.ofNat 64 k ↔
                          s.kind = k) := fun k hk => by
                      have hZ := shoff_bv32_zext64_toNat s.kind hRng.2.1
                      constructor
                      · intro h; have := congrArg BitVec.toNat h
                        rwa [hZ, shoff_bv64_ofNat_toNat hk] at this
                      · intro h; apply BitVec.eq_of_toNat_eq
                        rw [hZ, shoff_bv64_ofNat_toNat hk]; exact h
                    have htNEq : BitVec.ofInt 64 tNum.toInt = tNum := BitVec.ofInt_toInt
                    have htDEq : BitVec.ofNat 64 tDen.toNat = tDen :=
                      BitVec.eq_of_toNat_eq (by simp)
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hP : s.kind = vkabSurfPlane := (hKindEq 0 (by decide)).mp hc
                          exact shoff_offset_surf_plane_branch hSdiv hVal htNB htD1 htD2 hP
                            lwx lwy lwz hF3 _hJ
                      · ftactic =>
                          have hNP : s.kind ≠ vkabSurfPlane := mt (hKindEq 0 (by decide)).mpr hc
                          clear hc
                          apply wp_join_group (ts := [i64, i64, i64, i64, i64]) (P := Pjoin)
                          · rintro _J2 xs ml hP; exact _hJ xs ml hP
                          · intro _J2 _hJ2
                            apply wp_join_group (ts := [])
                              (P := fun () ml => ml = m ∧
                                (s.kind = vkabSurfCylinder ∨ s.kind = vkabSurfSphere))
                            · rintro _Jcs ⟨⟩ _ ⟨rfl, hCS⟩
                              apply wp_call_of_spec; apply hSdiv
                              dsimp only [vals, Arg.val, shoffSDivPosSpec]
                              refine ⟨by unfold vkabInCoord vkabCoordBound at htNB; omega,
                                by unfold vkabInCoord vkabCoordBound at htNB; omega, htD1, ?_⟩
                              let dt := shoffSDivPos tNum.toInt tDen.toNat
                              have hdtB : (dt.natAbs : Int) ≤ 16384 := by
                                have := shoff_sdiv_pos_bound
                                  (v := tNum.toInt) (d := tDen.toNat) htD1
                                unfold vkabInCoord vkabCoordBound at htNB; omega
                              have hdtMulIn : vkabInI64 (dt * (tDen.toNat : Int)) :=
                                shoff_in64_of_bound (shoff_in_range_prod (A := 16384) (B := 1024)
                                  (by omega) (by omega)) (by decide)
                              have hr1A : vkabInI64 (s.r1 + dt) := by
                                unfold vkabInCoord vkabCoordBound at hr1V; unfold vkabInI64; omega
                              have hDtEqIff : BitVec.ofInt 64 dt * tDen = tNum ↔
                                  dt * (tDen.toNat : Int) = tNum.toInt := by
                                have hL : BitVec.ofInt 64 dt * tDen =
                                    BitVec.ofInt 64 (dt * (tDen.toNat : Int)) := by
                                  rw [← shoff_bv64_ofInt_mul, shoff_bv64_ofInt_ofNat, htDEq]
                                rw [hL]
                                have hEq := shoff_bv64_ofInt_eq_iff hdtMulIn htNIn
                                rw [htNEq] at hEq; exact hEq
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have hNe := mt hDtEqIff.mpr hc
                                    exact hF3.val fun h => by
                                      have hK := h.2.2.2.2
                                      rw [ite_eq_right hNP, ite_eq_left hCS] at hK; exact hNe hK.1
                                · ftactic =>
                                    rw [shoff_bv64_ofInt_add, BitVec.sle_eq_decide,
                                        shoff_bv64_ofInt_toInt hr1A] at hc
                                    have hLe : s.r1 + dt ≤ 0 := by simpa using hc
                                    exact hF3.val fun h => by
                                      have hK := h.2.2.2.2
                                      rw [ite_eq_right hNP, ite_eq_left hCS] at hK
                                      have := hK.2.1; omega
                                · ftactic =>
                                    rw [shoff_bv64_ofInt_add, BitVec.slt_eq_decide,
                                        shoff_bv64_ofInt_toInt hr1A] at hc
                                    have hGt : 16384 < s.r1 + dt := by simpa using hc
                                    exact hF3.val fun h => by
                                      have hK := h.2.2.2.2
                                      rw [ite_eq_right hNP, ite_eq_left hCS] at hK
                                      have := hK.2.2; unfold vkabCoordBound at this; omega
                                · ftactic =>
                                    rename_i hDtC hPosC
                                    have hDtEq := hDtEqIff.mp hDtC
                                    rw [shoff_bv64_ofInt_add, BitVec.sle_eq_decide,
                                        shoff_bv64_ofInt_toInt hr1A] at hPosC
                                    have hPos : 0 < s.r1 + dt := by simp at hPosC; omega
                                    rw [shoff_bv64_ofInt_add, BitVec.slt_eq_decide,
                                        shoff_bv64_ofInt_toInt hr1A] at hc
                                    have hLe : s.r1 + dt ≤ vkabCoordBound := by
                                      simp at hc; unfold vkabCoordBound; omega
                                    have hOk : ShoffOffsetSurfOk s tNum.toInt tDen.toNat := by
                                      refine ⟨hVal, htNB, htD1, htD2, ?_⟩
                                      rw [ite_eq_right hNP, ite_eq_left hCS]
                                      exact ⟨hDtEq, hPos, hLe⟩
                                    refine ⟨rfl, hOk, ?_, ?_, ?_, ?_, ?_⟩
                                    · dsimp only [outS]; unfold shoffOffsetSurf
                                      rw [ite_eq_right hNP, ite_eq_left hCS]
                                    · dsimp only [outS]; unfold shoffOffsetSurf
                                      rw [ite_eq_right hNP, ite_eq_left hCS]
                                    · dsimp only [outS]; unfold shoffOffsetSurf
                                      rw [ite_eq_right hNP, ite_eq_left hCS]
                                    · dsimp only [outS]; unfold shoffOffsetSurf
                                      rw [ite_eq_right hNP, ite_eq_left hCS]
                                      exact shoff_bv64_ofInt_add _ _
                                    · dsimp only [outS]; unfold shoffOffsetSurf
                                      rw [ite_eq_right hNP, ite_eq_left hCS]
                            · intro _Jcs _hJcs
                              sym =>
                                fsteps_nogrp
                                · ftactic => exact ⟨rfl, Or.inl ((hKindEq 1 (by decide)).mp hc)⟩
                                · ftactic => exact ⟨rfl, Or.inr ((hKindEq 3 (by decide)).mp hc)⟩
                                · ftactic =>
                                    rename_i hNotC
                                    have hNCS : ¬(s.kind = vkabSurfCylinder ∨
                                        s.kind = vkabSurfSphere) := by
                                      rintro (h | h)
                                      · exact (mt (hKindEq 1 (by decide)).mpr hNotC) h
                                      · exact (mt (hKindEq 3 (by decide)).mpr hc) h
                                    clear hNotC hc
                                    let Pjoin4 : Tup Val [i64, i64, i64, i64] → Mem 64 → Prop :=
                                      fun (ocx, ocy, ocz, or2, ()) ml =>
                                        ml = m ∧ ShoffOffsetSurfOk s tNum.toInt tDen.toNat ∧
                                        ocx = BitVec.ofInt 64 outS.cx ∧
                                        ocy = BitVec.ofInt 64 outS.cy ∧
                                        ocz = BitVec.ofInt 64 outS.cz ∧
                                        or2 = BitVec.ofInt 64 outS.r2
                                    apply wp_join_group (ts := [i64, i64, i64, i64]) (P := Pjoin4)
                                    · rintro _J3 ⟨ocx, ocy, ocz, or2, ⟨⟩⟩ ml
                                        ⟨hml, hOk, hcxE, hcyE, hczE, hr2E⟩
                                      subst hml
                                      have hr1Eq : outS.r1 = s.r1 := by
                                        dsimp only [outS]; unfold shoffOffsetSurf
                                        rw [ite_eq_right hNP, ite_eq_right hNCS]
                                        by_cases hT : s.kind = vkabSurfTorus
                                        · rw [ite_eq_left hT]
                                        · rw [ite_eq_right hT]
                                      exact _hJ2 (ocx, ocy, ocz, BitVec.ofInt 64 s.r1, or2, ()) ml
                                        ⟨rfl, hOk, hcxE, hcyE, hczE, by rw [hr1Eq], hr2E⟩
                                    · intro _J3 _hJ3
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            have hTor : s.kind = vkabSurfTorus :=
                                              (hKindEq 4 (by decide)).mp hc
                                            apply wp_call_of_spec; apply hSdiv
                                            dsimp only [vals, Arg.val, shoffSDivPosSpec]
                                            refine ⟨by
                                              unfold vkabInCoord vkabCoordBound at htNB; omega,
                                              by unfold vkabInCoord vkabCoordBound at htNB; omega,
                                              htD1, ?_⟩
                                            let dt := shoffSDivPos tNum.toInt tDen.toNat
                                            have hdtB : (dt.natAbs : Int) ≤ 16384 := by
                                              have := shoff_sdiv_pos_bound (v := tNum.toInt)
                                                (d := tDen.toNat) htD1
                                              unfold vkabInCoord vkabCoordBound at htNB; omega
                                            have hdtMulIn : vkabInI64 (dt * (tDen.toNat : Int)) :=
                                              shoff_in64_of_bound (shoff_in_range_prod
                                                (A := 16384) (B := 1024) (by omega) (by omega))
                                                (by decide)
                                            have hr2A : vkabInI64 (s.r2 + dt) := by
                                              unfold vkabInCoord vkabCoordBound at hr2V
                                              unfold vkabInI64; omega
                                            have hDtEqIff : BitVec.ofInt 64 dt * tDen = tNum ↔
                                                dt * (tDen.toNat : Int) = tNum.toInt := by
                                              have hL : BitVec.ofInt 64 dt * tDen =
                                                  BitVec.ofInt 64 (dt * (tDen.toNat : Int)) := by
                                                rw [← shoff_bv64_ofInt_mul,
                                                    shoff_bv64_ofInt_ofNat, htDEq]
                                              rw [hL]
                                              have hEq := shoff_bv64_ofInt_eq_iff hdtMulIn htNIn
                                              rw [htNEq] at hEq; exact hEq
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic =>
                                                  have hNe := mt hDtEqIff.mpr hc
                                                  exact hF3.val fun h => by
                                                    have hK := h.2.2.2.2
                                                    rw [ite_eq_right hNP, ite_eq_right hNCS,
                                                        ite_eq_left hTor] at hK
                                                    exact hNe hK.1
                                              · ftactic =>
                                                  rw [shoff_bv64_ofInt_add, BitVec.sle_eq_decide,
                                                      shoff_bv64_ofInt_toInt hr2A] at hc
                                                  have hLe : s.r2 + dt ≤ 0 := by simpa using hc
                                                  exact hF3.val fun h => by
                                                    have hK := h.2.2.2.2
                                                    rw [ite_eq_right hNP, ite_eq_right hNCS,
                                                        ite_eq_left hTor] at hK
                                                    have := hK.2.1; omega
                                              · ftactic =>
                                                  rw [shoff_bv64_ofInt_add, BitVec.sle_eq_decide,
                                                      shoff_bv64_ofInt_toInt
                                                        hRng.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                                                      shoff_bv64_ofInt_toInt hr2A] at hc
                                                  have hGe : s.r1 ≤ s.r2 + dt := by simpa using hc
                                                  exact hF3.val fun h => by
                                                    have hK := h.2.2.2.2
                                                    rw [ite_eq_right hNP, ite_eq_right hNCS,
                                                        ite_eq_left hTor] at hK
                                                    have := hK.2.2; omega
                                              · ftactic =>
                                                  rename_i hDtC hPosC
                                                  have hDtEq := hDtEqIff.mp hDtC
                                                  rw [shoff_bv64_ofInt_add, BitVec.sle_eq_decide,
                                                      shoff_bv64_ofInt_toInt hr2A] at hPosC
                                                  have hPos : 0 < s.r2 + dt := by
                                                    simp at hPosC; omega
                                                  rw [shoff_bv64_ofInt_add, BitVec.sle_eq_decide,
                                                      shoff_bv64_ofInt_toInt
                                                        hRng.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                                                      shoff_bv64_ofInt_toInt hr2A] at hc
                                                  have hLt : s.r2 + dt < s.r1 := by
                                                    simp at hc; omega
                                                  have hOk :
                                                      ShoffOffsetSurfOk s tNum.toInt
                                                        tDen.toNat := by
                                                    refine ⟨hVal, htNB, htD1, htD2, ?_⟩
                                                    rw [ite_eq_right hNP, ite_eq_right hNCS,
                                                        ite_eq_left hTor]
                                                    exact ⟨hDtEq, hPos, hLt⟩
                                                  refine ⟨rfl, hOk, ?_, ?_, ?_, ?_⟩
                                                  · dsimp only [outS]; unfold shoffOffsetSurf
                                                    rw [ite_eq_right hNP, ite_eq_right hNCS,
                                                        ite_eq_left hTor]
                                                  · dsimp only [outS]; unfold shoffOffsetSurf
                                                    rw [ite_eq_right hNP, ite_eq_right hNCS,
                                                        ite_eq_left hTor]
                                                  · dsimp only [outS]; unfold shoffOffsetSurf
                                                    rw [ite_eq_right hNP, ite_eq_right hNCS,
                                                        ite_eq_left hTor]
                                                  · dsimp only [outS]; unfold shoffOffsetSurf
                                                    rw [ite_eq_right hNP, ite_eq_right hNCS,
                                                        ite_eq_left hTor]
                                                    exact shoff_bv64_ofInt_add _ _
                                        · ftactic =>
                                            have hNT : s.kind ≠ vkabSurfTorus :=
                                              mt (hKindEq 4 (by decide)).mpr hc
                                            exact shoff_offset_surf_cone_branch hSdiv hIsqrt hVal
                                              htNB htD1 htD2 hNP hNCS hNT lwx lwy lwz hF3 _hJ3

#assert_std3 shoff_bv64_stride_add
#assert_std3 shoff_bv64_stride_succ
#assert_std3 shoff_bv64_mul_stride_eq
#assert_std3 shoff_arrayAt_append
#assert_std3 shoff_surfSlots_split
#assert_std3 shoff_arraySlots_split
#assert_std3 shoff_arrayAt_to_surfSlots
#assert_std3 shoff_word64Slots_4_eq
#assert_std3 shoff_word64Slots_8_eq
#assert_std3 shoff_csgNodeAt_to_slots
#assert_std3 shoff_arrayAt_to_csgNodeSlots
#assert_std3 shoff_surfAt_to_roAt
#assert_std3 shoff_arrayAt_surf_roAt
#assert_std3 shoff_wp_store32_slot
#assert_std3 shoff_wp_store64_slot
#assert_std3 shoff_sep_peel
#assert_std3 shoff_wp_store32_step
#assert_std3 shoff_wp_store64_step
#assert_std3 shoff_surf_inRange_of_valid
#assert_std3 shoff_load32_frame
#assert_std3 shoff_load64_frame
#assert_std3 shoff_bv64_add_shift_eq
#assert_std3 shoff_offset_analytic_surf_wp

end LeanQbe.T.Examples.BRep.Proofs
