/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.ShellOffset
public import LeanQbe.T.Examples.BRep.Spec.ShellOffset
public import LeanQbe.T.Examples.BRep.Proofs.ShellOffsetMath
public import LeanQbe.T.Examples.BRep.Proofs.ShellOffsetCoreWp
public import LeanQbe.T.Examples.BRep.Proofs.ShellOffsetSurfCsgWp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2.10 Thin-Wall Box Shelling WP Proof (`16`) for `NativeBRepShellOffset`
  (`BRep/Proofs/ShellOffsetBoxShellWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`, all decls `<= 350` lines):
16. `shoff_shell_box_wall_cavities_wp` (**[EXPORT 4]**)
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

/-! ## 1. Bitmask & 16-Word Store Helpers -/

private theorem shoff_boxShellIn_frame {P R : Mem 64 → Prop} {p : BitVec 64}
    {inp : ShoffBoxShellInModel} {m : Mem 64} (hm : (P ⋆ R) m)
    (hRo : ∀ mR, R mR → ShoffBoxShellInRoAt p inp mR) : ShoffBoxShellInRoAt p inp m := by
  obtain ⟨m1, m2, hu, hdj, hP, hR2⟩ := sep_iff.mp hm
  have hEq : (Eq m2 ⋆ P) m := by
    have h1 : (P ⋆ Eq m2) m := sep_iff.mpr ⟨m1, m2, hu, hdj, hP, rfl⟩; fperm h1
  rcases hRo m2 hR2 with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10,
    l1, l2, l3, l4, l5, l6, l7, l8, l9, l10⟩
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10,
    loadVal_frame hEq l1, loadVal_frame hEq l2, loadVal_frame hEq l3,
    loadVal_frame hEq l4, loadVal_frame hEq l5, loadVal_frame hEq l6,
    loadVal_frame hEq l7, loadVal_frame hEq l8, loadVal_frame hEq l9,
    loadVal_frame hEq l10⟩

private theorem shoff_bv64_bit_toNat (n s : Nat) (hn : n < 64) (hs : s < 6) :
    ((BitVec.ofNat 64 n >>> BitVec.ofNat 64 s) &&& 1#64).toNat = (n / 2 ^ s) % 2 := by
  have h1 : (BitVec.ofNat 64 n >>> BitVec.ofNat 64 s).toNat = n / 2 ^ s := by
    have hSh : BitVec.ofNat 64 n >>> BitVec.ofNat 64 s =
        BitVec.ofNat 64 n >>> (BitVec.ofNat 64 s).toNat := rfl
    rw [hSh, BitVec.toNat_ushiftRight, shoff_bv64_ofNat_toNat (by omega),
        shoff_bv64_ofNat_toNat (by omega), Nat.shiftRight_eq_div_pow]
  rw [BitVec.toNat_and, h1, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]

private theorem shoff_bv64_and1_toNat (n : Nat) (hn : n < 64) :
    (BitVec.ofNat 64 n &&& 1#64).toNat = n % 2 := by
  rw [BitVec.toNat_and, shoff_bv64_ofNat_toNat (by omega),
      show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]

private theorem shoff_bv64_pop6 (n : Nat) (hn : n < 64) :
    ((BitVec.ofNat 64 n &&& (1 : BitVec 64)).toNat +
     (BitVec.ofNat 64 n >>> (1 : BitVec 64) &&& (1 : BitVec 64)).toNat +
     (BitVec.ofNat 64 n >>> (2 : BitVec 64) &&& (1 : BitVec 64)).toNat +
     (BitVec.ofNat 64 n >>> (3 : BitVec 64) &&& (1 : BitVec 64)).toNat +
     (BitVec.ofNat 64 n >>> (4 : BitVec 64) &&& (1 : BitVec 64)).toNat +
     (BitVec.ofNat 64 n >>> (5 : BitVec 64) &&& (1 : BitVec 64)).toNat) % 2 ^ 64 =
      shoffPop6 n := by
  have b0 : (BitVec.ofNat 64 n &&& (1 : BitVec 64)).toNat = n % 2 := shoff_bv64_and1_toNat n hn
  have b1 : (BitVec.ofNat 64 n >>> (1 : BitVec 64) &&& (1 : BitVec 64)).toNat = (n / 2) % 2 :=
    shoff_bv64_bit_toNat n 1 hn (by decide)
  have b2 : (BitVec.ofNat 64 n >>> (2 : BitVec 64) &&& (1 : BitVec 64)).toNat = (n / 4) % 2 :=
    shoff_bv64_bit_toNat n 2 hn (by decide)
  have b3 : (BitVec.ofNat 64 n >>> (3 : BitVec 64) &&& (1 : BitVec 64)).toNat = (n / 8) % 2 :=
    shoff_bv64_bit_toNat n 3 hn (by decide)
  have b4 : (BitVec.ofNat 64 n >>> (4 : BitVec 64) &&& (1 : BitVec 64)).toNat = (n / 16) % 2 :=
    shoff_bv64_bit_toNat n 4 hn (by decide)
  have b5 : (BitVec.ofNat 64 n >>> (5 : BitVec 64) &&& (1 : BitVec 64)).toNat = (n / 32) % 2 :=
    shoff_bv64_bit_toNat n 5 hn (by decide)
  have l0 : n % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have l1 : (n / 2) % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have l2 : (n / 4) % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have l3 : (n / 8) % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have l4 : (n / 16) % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have l5 : (n / 32) % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  rw [b0, b1, b2, b3, b4, b5]
  dsimp only [shoffPop6]
  generalize n % 2 = x0 at l0 ⊢
  generalize (n / 2) % 2 = x1 at l1 ⊢
  generalize (n / 4) % 2 = x2 at l2 ⊢
  generalize (n / 8) % 2 = x3 at l3 ⊢
  generalize (n / 16) % 2 = x4 at l4 ⊢
  generalize (n / 32) % 2 = x5 at l5 ⊢
  exact Nat.mod_eq_of_lt (by omega)

private theorem shoff_word64Slots_16_eq (p : BitVec 64) :
    ShoffWord64Slots p 16 =
      ((fun m => ∃ w : BitVec 64, cell64 p w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 8#64) w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 16#64) w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 24#64) w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 32#64) w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 40#64) w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 48#64) w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 56#64) w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 64#64) w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 72#64) w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 80#64) w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 88#64) w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 96#64) w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 104#64) w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 112#64) w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 120#64) w m)) := by
  simp only [ShoffWord64Slots, BitVec.add_assoc]
  have e16 : (8#64 : BitVec 64) + 8#64 = 16#64 := rfl
  have e24 : (8#64 : BitVec 64) + 16#64 = 24#64 := rfl
  have e32 : (8#64 : BitVec 64) + 24#64 = 32#64 := rfl
  have e40 : (8#64 : BitVec 64) + 32#64 = 40#64 := rfl
  have e48 : (8#64 : BitVec 64) + 40#64 = 48#64 := rfl
  have e56 : (8#64 : BitVec 64) + 48#64 = 56#64 := rfl
  have e64 : (8#64 : BitVec 64) + 56#64 = 64#64 := rfl
  have e72 : (8#64 : BitVec 64) + 64#64 = 72#64 := rfl
  have e80 : (8#64 : BitVec 64) + 72#64 = 80#64 := rfl
  have e88 : (8#64 : BitVec 64) + 80#64 = 88#64 := rfl
  have e96 : (8#64 : BitVec 64) + 88#64 = 96#64 := rfl
  have e104 : (8#64 : BitVec 64) + 96#64 = 104#64 := rfl
  have e112 : (8#64 : BitVec 64) + 104#64 = 112#64 := rfl
  have e120 : (8#64 : BitVec 64) + 112#64 = 120#64 := rfl
  simp only [e16, e24, e32, e40, e48, e56, e64, e72, e80, e88, e96, e104, e112, e120]
  funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem shoff_shell_box_write_out
    {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {outPtr : BitVec 64} {inp : ShoffBoxShellInModel} {R : Mem 64 → Prop}
    (hMem : (ShoffWord64Slots outPtr 16 ⋆ R) m)
    (hOk : ShoffBoxShellOk inp)
    (hRet : ∀ m', (ShoffBoxShellOutAt outPtr (shoffShellBox inp) ⋆ R) m' → Q (1#64, ()) m') :
    let o := shoffShellBox inp
    wp Γ Q X
      (Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 o.inXmin)) (Arg.var outPtr) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var outPtr, Arg.imm 8#64, ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 o.inXmax)) (Arg.var p) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var outPtr, Arg.imm 16#64, ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 o.inYmin)) (Arg.var p) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var outPtr, Arg.imm 24#64, ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 o.inYmax)) (Arg.var p) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var outPtr, Arg.imm 32#64, ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 o.inZmin)) (Arg.var p) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var outPtr, Arg.imm 40#64, ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 o.inZmax)) (Arg.var p) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var outPtr, Arg.imm 48#64, ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 o.lipXmin)) (Arg.var p) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var outPtr, Arg.imm 56#64, ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 o.lipXmax)) (Arg.var p) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var outPtr, Arg.imm 64#64, ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 o.lipYmin)) (Arg.var p) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var outPtr, Arg.imm 72#64, ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 o.lipYmax)) (Arg.var p) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var outPtr, Arg.imm 80#64, ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 o.lipZmin)) (Arg.var p) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var outPtr, Arg.imm 88#64, ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.store (t := i64) (Arg.var (BitVec.ofInt 64 o.lipZmax)) (Arg.var p) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var outPtr, Arg.imm 96#64, ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 o.volOuter)) (Arg.var p) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var outPtr, Arg.imm 104#64, ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 o.volInner)) (Arg.var p) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                  args := (Arg.var (BitVec.ofNat 64 o.volOuter),
                           Arg.var (BitVec.ofNat 64 o.volInner), ()) } fun ⟨vs, ⟨⟩⟩ =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var outPtr, Arg.imm 112#64, ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.store (t := i64) (Arg.var vs) (Arg.var p) <|
      Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                  args := (Arg.var (BitVec.ofInt 64 inp.wallT),
                           Arg.var (BitVec.ofInt 64 inp.lipW), ()) } fun ⟨cl, ⟨⟩⟩ =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var outPtr, Arg.imm 120#64, ()) } fun ⟨p, ⟨⟩⟩ =>
      Expr.store (t := i64) (Arg.var cl) (Arg.var p) <|
      Expr.ret (Arg.imm 1#64, ())) m := by
  dsimp only
  let o := shoffShellBox inp
  have hVol := shoff_shell_box_volume_exact hOk
  have hRng : vkabInI64 o.inXmin ∧ vkabInI64 o.inXmax ∧ vkabInI64 o.inYmin ∧ vkabInI64 o.inYmax ∧
      vkabInI64 o.inZmin ∧ vkabInI64 o.inZmax ∧ vkabInI64 o.lipXmin ∧ vkabInI64 o.lipXmax ∧
      vkabInI64 o.lipYmin ∧ vkabInI64 o.lipYmax ∧ vkabInI64 o.lipZmin ∧ vkabInI64 o.lipZmax ∧
      o.volOuter < 2 ^ 64 ∧ o.volInner < 2 ^ 64 ∧ o.volShell < 2 ^ 64 ∧ o.minWallClr < 2 ^ 64 := by
    rcases hOk with ⟨hx0, hx1, hy0, hy1, hz0, hz1, _, _, _, hwt1, hwt2, _, _, _, _, _,
      hlh0, hlw0, hlwZ, hLip⟩
    dsimp only [vkabInCoord, vkabCoordBound] at hx0 hx1 hy0 hy1 hz0 hz1 hwt2
    have hVoLt : o.volOuter < 2 ^ 64 := by
      have h1 : (inp.xmax - inp.xmin).toNat ≤ 32768 := by omega
      have h2 : (inp.ymax - inp.ymin).toNat ≤ 32768 := by omega
      have h3 : (inp.zmax - inp.zmin).toNat ≤ 32768 := by omega
      have := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
      dsimp only [o, shoffShellBox]; omega
    have hViLt : o.volInner < 2 ^ 64 := by
      have h1 := hVol.1; have h2 := hVol.2.1; dsimp only [o] at hVoLt ⊢; omega
    have hVsLt : o.volShell < 2 ^ 64 := by
      have h1 := hVol.1; have h2 := hVol.2.1; dsimp only [o] at hVoLt ⊢; omega
    have hlhLe : inp.lipH ≤ 32768 := by
      by_cases hp : 0 < inp.lipH
      · have := (hLip hp).2.1; omega
      · omega
    have hlwLe : inp.lipW ≤ 16384 := by
      by_cases hp : 0 < inp.lipH
      · have := (hLip hp).2.2.2; omega
      · have := hlwZ (by omega); omega
    clear hVol hLip hlwZ
    have hClrLt : o.minWallClr < 2 ^ 64 := by dsimp only [o, shoffShellBox]; omega
    have hInB : ∀ x : Int, -16384 ≤ x ∧ x ≤ 16384 →
        vkabInI64 (if inp.openMask % 2 = 1 then x else x + inp.wallT) ∧
        vkabInI64 (if (inp.openMask / 2) % 2 = 1 then x else x - inp.wallT) ∧
        vkabInI64 (if (inp.openMask / 4) % 2 = 1 then x else x + inp.wallT) ∧
        vkabInI64 (if (inp.openMask / 8) % 2 = 1 then x else x - inp.wallT) ∧
        vkabInI64 (if (inp.openMask / 16) % 2 = 1 then x else x + inp.wallT) ∧
        vkabInI64 (if (inp.openMask / 32) % 2 = 1 then x else x - inp.wallT) := fun x hx => by
      unfold vkabInI64
      exact ⟨by split <;> omega, by split <;> omega, by split <;> omega,
             by split <;> omega, by split <;> omega, by split <;> omega⟩
    have hInRange : -32768 ≤ o.inXmin ∧ o.inXmin ≤ 32768 ∧ -32768 ≤ o.inXmax ∧ o.inXmax ≤ 32768 ∧
        -32768 ≤ o.inYmin ∧ o.inYmin ≤ 32768 ∧ -32768 ≤ o.inYmax ∧ o.inYmax ≤ 32768 ∧
        -32768 ≤ o.inZmin ∧ o.inZmin ≤ 32768 ∧ -32768 ≤ o.inZmax ∧ o.inZmax ≤ 32768 := by
      dsimp only [o, shoffShellBox]
      refine ⟨by split <;> omega, by split <;> omega, by split <;> omega, by split <;> omega,
        by split <;> omega, by split <;> omega, by split <;> omega, by split <;> omega,
        by split <;> omega, by split <;> omega, by split <;> omega, by split <;> omega⟩
    have hLipB : ∀ v : Int, -32768 ≤ v ∧ v ≤ 32768 →
        vkabInI64 (if 0 < inp.lipH then v - inp.lipW else v) ∧
        vkabInI64 (if 0 < inp.lipH then v + inp.lipW else v) := fun v hv => by
      unfold vkabInI64; exact ⟨by split <;> omega, by split <;> omega⟩
    have hLz0 : vkabInI64 o.lipZmin := by
      change vkabInI64 (if 0 < inp.lipH then inp.zmax - inp.lipH else o.inZmax)
      unfold vkabInI64; split <;> omega
    have hLz1 : vkabInI64 o.lipZmax := by
      change vkabInI64 (if 0 < inp.lipH then inp.zmax else o.inZmax)
      unfold vkabInI64; split <;> omega
    exact ⟨(hInB _ hx0).1, (hInB _ hx1).2.1, (hInB _ hy0).2.2.1, (hInB _ hy1).2.2.2.1,
      (hInB _ hz0).2.2.2.2.1, (hInB _ hz1).2.2.2.2.2,
      (hLipB o.inXmin ⟨hInRange.1, hInRange.2.1⟩).1,
      (hLipB o.inXmax ⟨hInRange.2.2.1, hInRange.2.2.2.1⟩).2,
      (hLipB o.inYmin ⟨hInRange.2.2.2.2.1, hInRange.2.2.2.2.2.1⟩).1,
      (hLipB o.inYmax ⟨hInRange.2.2.2.2.2.2.1, hInRange.2.2.2.2.2.2.2.1⟩).2,
      hLz0, hLz1, hVoLt, hViLt, hVsLt, hClrLt⟩
  rw [shoff_word64Slots_16_eq] at hMem
  have hm0 : ((fun mx => ∃ w, cell64 outPtr w mx) ⋆
      ((fun mx => ∃ w, cell64 (outPtr + 8#64) w mx) ⋆
       ((fun mx => ∃ w, cell64 (outPtr + 16#64) w mx) ⋆
        ((fun mx => ∃ w, cell64 (outPtr + 24#64) w mx) ⋆
         ((fun mx => ∃ w, cell64 (outPtr + 32#64) w mx) ⋆
          ((fun mx => ∃ w, cell64 (outPtr + 40#64) w mx) ⋆
           ((fun mx => ∃ w, cell64 (outPtr + 48#64) w mx) ⋆
            ((fun mx => ∃ w, cell64 (outPtr + 56#64) w mx) ⋆
             ((fun mx => ∃ w, cell64 (outPtr + 64#64) w mx) ⋆
              ((fun mx => ∃ w, cell64 (outPtr + 72#64) w mx) ⋆
               ((fun mx => ∃ w, cell64 (outPtr + 80#64) w mx) ⋆
                ((fun mx => ∃ w, cell64 (outPtr + 88#64) w mx) ⋆
                 ((fun mx => ∃ w, cell64 (outPtr + 96#64) w mx) ⋆
                  ((fun mx => ∃ w, cell64 (outPtr + 104#64) w mx) ⋆
                   ((fun mx => ∃ w, cell64 (outPtr + 112#64) w mx) ⋆
                    ((fun mx => ∃ w, cell64 (outPtr + 120#64) w mx) ⋆ R)))))))))))))))) m := by
    fperm hMem
  have hAdd : ∀ {a b : BitVec 64} {k' : Tup Val [i64] → Expr Val Cont [i64]} {mx : Mem 64},
      wp Γ Q X (k' (a + b, ())) mx →
      wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var a, Arg.imm b, ()) } k') mx := fun h => h
  have hSub : ∀ {a b : BitVec 64} {k' : Tup Val [i64] → Expr Val Cont [i64]} {mx : Mem 64},
      wp Γ Q X (k' (a - b, ())) mx →
      wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                            args := (Arg.var a, Arg.var b, ()) } k') mx := fun h => h
  have hVsEq : BitVec.ofNat 64 o.volOuter - BitVec.ofNat 64 o.volInner =
      BitVec.ofNat 64 o.volShell := by
    apply BitVec.eq_of_toNat_eq
    have hVs : o.volOuter - o.volInner = o.volShell := rfl
    have hLe : o.volInner ≤ o.volOuter := by dsimp only [o]; omega
    rw [BitVec.toNat_sub, shoff_bv64_ofNat_toNat hRng.2.2.2.2.2.2.2.2.2.2.2.2.1,
        shoff_bv64_ofNat_toNat hRng.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        shoff_bv64_ofNat_toNat hRng.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ← hVs]; omega
  have hClrEq : BitVec.ofInt 64 inp.wallT - BitVec.ofInt 64 inp.lipW =
      BitVec.ofNat 64 o.minWallClr := by
    rcases hOk with ⟨_, _, _, _, _, _, _, _, _, hwt1, hwt2, _, _, _, _, _, _, _, hLwZ, hLipOk⟩
    unfold vkabCoordBound at hwt2
    have hLe : inp.lipW ≤ inp.wallT := by
      by_cases hp : 0 < inp.lipH
      · have := (hLipOk hp).2.2.2; omega
      · have := hLwZ (by omega); omega
    rw [shoff_bv64_ofInt_sub, ← shoff_bv64_ofInt_ofNat]; congr 1
    dsimp only [o, shoffShellBox]; omega
  apply shoff_wp_store64_slot hm0; intro m1 hm1; apply hAdd
  apply shoff_wp_store64_step hm1; intro m2 hm2; apply hAdd
  apply shoff_wp_store64_step hm2; intro m3 hm3; apply hAdd
  apply shoff_wp_store64_step hm3; intro m4 hm4; apply hAdd
  apply shoff_wp_store64_step hm4; intro m5 hm5; apply hAdd
  apply shoff_wp_store64_step hm5; intro m6 hm6; apply hAdd
  apply shoff_wp_store64_step hm6; intro m7 hm7; apply hAdd
  apply shoff_wp_store64_step hm7; intro m8 hm8; apply hAdd
  apply shoff_wp_store64_step hm8; intro m9 hm9; apply hAdd
  apply shoff_wp_store64_step hm9; intro m10 hm10; apply hAdd
  apply shoff_wp_store64_step hm10; intro m11 hm11; apply hAdd
  apply shoff_wp_store64_step hm11; intro m12 hm12; apply hAdd
  apply shoff_wp_store64_step hm12; intro m13 hm13; apply hAdd
  apply shoff_wp_store64_step hm13; intro m14 hm14; apply hSub; rw [hVsEq]; apply hAdd
  apply shoff_wp_store64_step hm14; intro m15 hm15; apply hSub; rw [hClrEq]; apply hAdd
  apply shoff_wp_store64_step hm15; intro m16 hm16
  have hFin : (ShoffBoxShellOutAt outPtr o ⋆ R) m16 :=
    shoff_sep_weaken_l (by fperm hm16) fun _ hC =>
      ⟨hRng.1, hRng.2.1, hRng.2.2.1, hRng.2.2.2.1, hRng.2.2.2.2.1, hRng.2.2.2.2.2.1,
       hRng.2.2.2.2.2.2.1, hRng.2.2.2.2.2.2.2.1, hRng.2.2.2.2.2.2.2.2.1,
       hRng.2.2.2.2.2.2.2.2.2.1, hRng.2.2.2.2.2.2.2.2.2.2.1, hRng.2.2.2.2.2.2.2.2.2.2.2.1,
       hRng.2.2.2.2.2.2.2.2.2.2.2.2.1, hRng.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       hRng.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hRng.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hC⟩
  exact hRet m16 hFin

private theorem shoff_box_bit0_iff (om : Nat) (hom : om < 64) :
    (BitVec.ofNat 64 om &&& (1 : BitVec 64) ≠ (0 : BitVec 64)) ↔ om % 2 = 1 := by
  have hlt : om % 2 < 2 := Nat.mod_lt _ (by decide)
  have h1 : (BitVec.ofNat 64 om &&& (1 : BitVec 64)).toNat = om % 2 :=
    shoff_bv64_and1_toNat om hom
  constructor
  · intro hne
    have hne0 : (BitVec.ofNat 64 om &&& (1 : BitVec 64)).toNat ≠ 0 :=
      fun h0 => hne (BitVec.eq_of_toNat_eq h0)
    omega
  · intro hm heq
    have h2 := congrArg BitVec.toNat heq
    have h0 : (0 : BitVec 64).toNat = 0 := rfl
    rw [h1, h0] at h2; omega

private theorem shoff_box_bit_iff (om s : Nat) (hom : om < 64) (hs : s < 6) :
    (((BitVec.ofNat 64 om >>> BitVec.ofNat 64 s) &&& (1 : BitVec 64)) ≠ (0 : BitVec 64)) ↔
      (om / 2 ^ s) % 2 = 1 := by
  have hlt : (om / 2 ^ s) % 2 < 2 := Nat.mod_lt _ (by decide)
  have h1 : ((BitVec.ofNat 64 om >>> BitVec.ofNat 64 s) &&& (1 : BitVec 64)).toNat =
      (om / 2 ^ s) % 2 := shoff_bv64_bit_toNat om s hom hs
  constructor
  · intro hne
    have hne0 : ((BitVec.ofNat 64 om >>> BitVec.ofNat 64 s) &&& (1 : BitVec 64)).toNat ≠ 0 :=
      fun h0 => hne (BitVec.eq_of_toNat_eq h0)
    omega
  · intro hm heq
    have h2 := congrArg BitVec.toNat heq
    have h0 : (0 : BitVec 64).toNat = 0 := rfl
    rw [h1, h0] at h2; omega

private theorem shoff_box_grp_i64 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {v : BitVec 64} {b : Tup Val [i64] → Expr Val Cont [i64]}
    {k : Tup Cont [[i64]] → Expr Val Cont [i64]}
    (hk : ∀ (J : Cont [i64]), (∀ x ml, (ml = m ∧ x = (v, ())) → J x ml) →
      wp Γ Q X (k (J, ())) m)
    (hb : wp Γ Q X (b (v, ())) m) :
    wp Γ Q X (Expr.group (sig := [[i64]]) (fun _ => Blocks.cons b Blocks.nil) k) m := by
  apply wp_join_group (ts := [i64]) (P := fun x ml => ml = m ∧ x = (v, ()))
  · rintro _J _ _ ⟨rfl, rfl⟩; exact hb
  · intro _J _hJ; exact hk _J _hJ

private theorem shoff_box_toNat_sub (a b : Int) (h1 : 0 ≤ a - b) (h2 : a - b < 2 ^ 63) :
    BitVec.ofInt 64 a - BitVec.ofInt 64 b = BitVec.ofNat 64 (a - b).toNat := by
  rw [shoff_bv64_ofInt_sub, ← shoff_bv64_ofInt_ofNat]; congr 1; omega

private theorem shoff_box_vol_bvs (inp : ShoffBoxShellInModel) (hOk : ShoffBoxShellOk inp) :
    let o := shoffShellBox inp
    let vm := (o.inXmax - o.inXmin).toNat * (o.inYmax - o.inYmin).toNat *
      (o.inZmax - o.inZmin).toNat
    let vl := if 0 < inp.lipH then
        ((o.lipXmax - o.lipXmin).toNat * (o.lipYmax - o.lipYmin).toNat -
         (o.inXmax - o.inXmin).toNat * (o.inYmax - o.inYmin).toNat) * inp.lipH.toNat
      else 0
    (BitVec.ofInt 64 inp.xmax - BitVec.ofInt 64 inp.xmin) *
      (BitVec.ofInt 64 inp.ymax - BitVec.ofInt 64 inp.ymin) *
      (BitVec.ofInt 64 inp.zmax - BitVec.ofInt 64 inp.zmin) = BitVec.ofNat 64 o.volOuter ∧
    (BitVec.ofInt 64 o.inXmax - BitVec.ofInt 64 o.inXmin) *
      (BitVec.ofInt 64 o.inYmax - BitVec.ofInt 64 o.inYmin) *
      (BitVec.ofInt 64 o.inZmax - BitVec.ofInt 64 o.inZmin) = BitVec.ofNat 64 vm ∧
    (0 < inp.lipH →
      ((BitVec.ofInt 64 o.lipXmax - BitVec.ofInt 64 o.lipXmin) *
        (BitVec.ofInt 64 o.lipYmax - BitVec.ofInt 64 o.lipYmin) -
       (BitVec.ofInt 64 o.inXmax - BitVec.ofInt 64 o.inXmin) *
        (BitVec.ofInt 64 o.inYmax - BitVec.ofInt 64 o.inYmin)) *
        BitVec.ofInt 64 inp.lipH = BitVec.ofNat 64 vl) ∧
    BitVec.ofNat 64 vm + BitVec.ofNat 64 vl = BitVec.ofNat 64 o.volInner ∧
    BitVec.ofNat 64 o.volOuter - BitVec.ofNat 64 o.volInner = BitVec.ofNat 64 o.volShell ∧
    BitVec.ofInt 64 inp.wallT - BitVec.ofInt 64 inp.lipW = BitVec.ofNat 64 o.minWallClr := by
  intro o vm vl
  rcases hOk with ⟨hx0B, hx1B, hy0B, hy1B, hz0B, hz1B, hxLt, hyLt, hzLt, hwt1, hwt2,
    h2x, h2y, h2z, hom64, hPop2, hlhNn, hlwNn, hLwZ, hLipOk⟩
  unfold vkabInCoord vkabCoordBound at hx0B hx1B hy0B hy1B hz0B hz1B
  unfold vkabCoordBound at hwt2
  have hOk' : ShoffBoxShellOk inp :=
    ⟨hx0B, hx1B, hy0B, hy1B, hz0B, hz1B, hxLt, hyLt, hzLt, hwt1, hwt2,
     h2x, h2y, h2z, hom64, hPop2, hlhNn, hlwNn, hLwZ, hLipOk⟩
  have hVol := shoff_shell_box_volume_exact hOk'
  have hIdPos : 0 < o.inXmax - o.inXmin ∧ o.inXmax - o.inXmin ≤ 32768 ∧
      0 < o.inYmax - o.inYmin ∧ o.inYmax - o.inYmin ≤ 32768 ∧
      0 < o.inZmax - o.inZmin ∧ o.inZmax - o.inZmin ≤ 32768 := by
    dsimp only [o, shoffShellBox]
    refine ⟨by split <;> (split <;> omega), by split <;> (split <;> omega),
      by split <;> (split <;> omega), by split <;> (split <;> omega),
      by split <;> (split <;> omega), by split <;> (split <;> omega)⟩
  have hVoLt : o.volOuter < 2 ^ 64 := by
    have h1 : (inp.xmax - inp.xmin).toNat ≤ 32768 := by omega
    have h2 : (inp.ymax - inp.ymin).toNat ≤ 32768 := by omega
    have h3 : (inp.zmax - inp.zmin).toNat ≤ 32768 := by omega
    have := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    dsimp only [o, shoffShellBox]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [shoff_box_toNat_sub _ _ (by omega) (by omega),
        shoff_box_toNat_sub _ _ (by omega) (by omega),
        shoff_box_toNat_sub _ _ (by omega) (by omega)]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
    have h1 : (inp.xmax - inp.xmin).toNat ≤ 32768 := by omega
    have h2 : (inp.ymax - inp.ymin).toNat ≤ 32768 := by omega
    have h3 : (inp.zmax - inp.zmin).toNat ≤ 32768 := by omega
    have h1' : (inp.xmax - inp.xmin).toNat < 2 ^ 64 := by omega
    have h2' : (inp.ymax - inp.ymin).toNat < 2 ^ 64 := by omega
    have h3' : (inp.zmax - inp.zmin).toNat < 2 ^ 64 := by omega
    have hm1 : (inp.xmax - inp.xmin).toNat * (inp.ymax - inp.ymin).toNat < 2 ^ 64 := by
      have := Nat.mul_le_mul h1 h2; omega
    have hm2 : (inp.xmax - inp.xmin).toNat * (inp.ymax - inp.ymin).toNat *
        (inp.zmax - inp.zmin).toNat < 2 ^ 64 := by
      have := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3; omega
    rw [Nat.mod_eq_of_lt h1', Nat.mod_eq_of_lt h2', Nat.mod_eq_of_lt h3',
        Nat.mod_eq_of_lt hm1, Nat.mod_eq_of_lt hm2, Nat.mod_eq_of_lt hVoLt]; rfl
  · rw [shoff_box_toNat_sub _ _ (by omega) (by omega),
        shoff_box_toNat_sub _ _ (by omega) (by omega),
        shoff_box_toNat_sub _ _ (by omega) (by omega)]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
    have h1 : (o.inXmax - o.inXmin).toNat ≤ 32768 := by omega
    have h2 : (o.inYmax - o.inYmin).toNat ≤ 32768 := by omega
    have h3 : (o.inZmax - o.inZmin).toNat ≤ 32768 := by omega
    have h1' : (o.inXmax - o.inXmin).toNat < 2 ^ 64 := by omega
    have h2' : (o.inYmax - o.inYmin).toNat < 2 ^ 64 := by omega
    have h3' : (o.inZmax - o.inZmin).toNat < 2 ^ 64 := by omega
    have hm1 : (o.inXmax - o.inXmin).toNat * (o.inYmax - o.inYmin).toNat < 2 ^ 64 := by
      have := Nat.mul_le_mul h1 h2; omega
    have hm2 : vm < 2 ^ 64 := by
      have := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3; dsimp only [vm]; omega
    rw [Nat.mod_eq_of_lt h1', Nat.mod_eq_of_lt h2', Nat.mod_eq_of_lt h3',
        Nat.mod_eq_of_lt hm1, Nat.mod_eq_of_lt hm2]
  · intro hPos
    have ⟨_, hlhLt, _, hlwLt⟩ := hLipOk hPos
    have hLdx : 0 < o.lipXmax - o.lipXmin ∧ o.lipXmax - o.lipXmin ≤ 32768 := by
      dsimp only [o, shoffShellBox]; rw [ite_eq_left hPos, ite_eq_left hPos]
      split <;> (split <;> omega)
    have hLdy : 0 < o.lipYmax - o.lipYmin ∧ o.lipYmax - o.lipYmin ≤ 32768 := by
      dsimp only [o, shoffShellBox]; rw [ite_eq_left hPos, ite_eq_left hPos]
      split <;> (split <;> omega)
    have hGe : (o.inXmax - o.inXmin).toNat * (o.inYmax - o.inYmin).toNat ≤
        (o.lipXmax - o.lipXmin).toNat * (o.lipYmax - o.lipYmin).toNat := by
      have hxG : (o.inXmax - o.inXmin).toNat ≤ (o.lipXmax - o.lipXmin).toNat := by
        dsimp only [o, shoffShellBox]; rw [ite_eq_left hPos, ite_eq_left hPos]
        split <;> (split <;> omega)
      have hyG : (o.inYmax - o.inYmin).toNat ≤ (o.lipYmax - o.lipYmin).toNat := by
        dsimp only [o, shoffShellBox]; rw [ite_eq_left hPos, ite_eq_left hPos]
        split <;> (split <;> omega)
      exact Nat.mul_le_mul hxG hyG
    dsimp only [vl]; rw [ite_eq_left hPos]
    rw [shoff_box_toNat_sub _ _ (by omega) (by omega),
        shoff_box_toNat_sub _ _ (by omega) (by omega),
        shoff_box_toNat_sub _ _ (by omega) (by omega),
        shoff_box_toNat_sub _ _ (by omega) (by omega),
        show BitVec.ofInt 64 inp.lipH = BitVec.ofNat 64 inp.lipH.toNat by
          rw [← shoff_bv64_ofInt_ofNat]; congr 1; omega]
    apply BitVec.eq_of_toNat_eq
    have hl1 : (o.lipXmax - o.lipXmin).toNat < 2 ^ 64 := by omega
    have hl2 : (o.lipYmax - o.lipYmin).toNat < 2 ^ 64 := by omega
    have hi1 : (o.inXmax - o.inXmin).toNat < 2 ^ 64 := by omega
    have hi2 : (o.inYmax - o.inYmin).toNat < 2 ^ 64 := by omega
    have hlh : inp.lipH.toNat < 2 ^ 64 := by omega
    have hm1 : (o.lipXmax - o.lipXmin).toNat * (o.lipYmax - o.lipYmin).toNat < 2 ^ 64 := by
      have := Nat.mul_le_mul (by omega : (o.lipXmax - o.lipXmin).toNat ≤ 32768)
        (by omega : (o.lipYmax - o.lipYmin).toNat ≤ 32768); omega
    have hm2 : (o.inXmax - o.inXmin).toNat * (o.inYmax - o.inYmin).toNat < 2 ^ 64 := by
      have := Nat.mul_le_mul (by omega : (o.inXmax - o.inXmin).toNat ≤ 32768)
        (by omega : (o.inYmax - o.inYmin).toNat ≤ 32768); omega
    have hm3 : ((o.lipXmax - o.lipXmin).toNat * (o.lipYmax - o.lipYmin).toNat -
        (o.inXmax - o.inXmin).toNat * (o.inYmax - o.inYmin).toNat) * inp.lipH.toNat < 2 ^ 64 := by
      have hA : (o.lipXmax - o.lipXmin).toNat * (o.lipYmax - o.lipYmin).toNat ≤ 32768 * 32768 :=
        Nat.mul_le_mul (by omega) (by omega)
      have hB : inp.lipH.toNat ≤ 32768 := by omega
      have hSubLe : (o.lipXmax - o.lipXmin).toNat * (o.lipYmax - o.lipYmin).toNat -
          (o.inXmax - o.inXmin).toNat * (o.inYmax - o.inYmin).toNat ≤ 32768 * 32768 :=
        Nat.le_trans (Nat.sub_le _ _) hA
      have := Nat.mul_le_mul hSubLe hB
      omega
    simp only [BitVec.toNat_mul, BitVec.toNat_sub, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hl1, Nat.mod_eq_of_lt hl2, Nat.mod_eq_of_lt hi1,
        Nat.mod_eq_of_lt hi2, Nat.mod_eq_of_lt hlh, Nat.mod_eq_of_lt hm1,
        Nat.mod_eq_of_lt hm2, Nat.mod_eq_of_lt hm3]
    have hSubMod : (2 ^ 64 - (o.inXmax - o.inXmin).toNat * (o.inYmax - o.inYmin).toNat +
        (o.lipXmax - o.lipXmin).toNat * (o.lipYmax - o.lipYmin).toNat) % 2 ^ 64 =
        (o.lipXmax - o.lipXmin).toNat * (o.lipYmax - o.lipYmin).toNat -
        (o.inXmax - o.inXmin).toNat * (o.inYmax - o.inYmin).toNat := by omega
    rw [hSubMod, Nat.mod_eq_of_lt hm3]
  · apply BitVec.eq_of_toNat_eq
    have hSum : vm + vl = o.volInner := rfl
    have hViLt : o.volInner < 2 ^ 64 := by
      have h1 : o.volInner ≤ o.volOuter := by dsimp only [o]; omega
      omega
    rw [BitVec.toNat_add, shoff_bv64_ofNat_toNat (by omega),
        shoff_bv64_ofNat_toNat (by omega), hSum,
        shoff_bv64_ofNat_toNat hViLt, Nat.mod_eq_of_lt hViLt]
  · apply BitVec.eq_of_toNat_eq
    have hVs : o.volOuter - o.volInner = o.volShell := rfl
    have hLe : o.volInner ≤ o.volOuter := by dsimp only [o]; omega
    rw [BitVec.toNat_sub, shoff_bv64_ofNat_toNat hVoLt,
        shoff_bv64_ofNat_toNat (by omega),
        shoff_bv64_ofNat_toNat (by omega), ← hVs]; omega
  · have hLe : inp.lipW ≤ inp.wallT := by
      by_cases hp : 0 < inp.lipH
      · have := (hLipOk hp).2.2.2; omega
      · have := hLwZ (by omega); omega
    exact shoff_box_toNat_sub _ _ (by omega) (by omega)

/-! ## 2. Export 4 WP Proof: `brep_shoff_shell_box_wall_cavities` (`16`) -/

/-- 16. **[EXPORT 4]** `brep_shoff_shell_box_wall_cavities`: complete two-way total-correctness
constant-thickness thin-wall box shelling WP proof (with optional stepped interlocking lip). -/
public theorem shoff_shell_box_wall_cavities_wp (Γ : Env) :
    ∀ xs m Q X, shoffShellBoxSpec xs m Q X →
      Func.wp Γ brep_shoff_shell_box_wall_cavities.body xs m Q X := by
  dsimp only [brep_shoff_shell_box_wall_cavities, shoffShellBoxSpec]
  rintro ⟨inPtr, outPtr, ⟨⟩⟩ m Q X (⟨hNull, hQ0⟩ | ⟨inp, R, hInNe, hOutNe, hMem, hRo, hQ⟩)
  · dsimp only [Func.wp, brep_shoff_shell_box_wall_cavities_body]
    sym => fsteps_nogrp
  · dsimp only at hInNe hOutNe hMem hRo hQ
    have hHold : ShoffHoldPost (∀ rc m',
        (rc = 1#64 ↔ ShoffBoxShellOk inp) →
        (rc = 1#64 → (ShoffBoxShellOutAt outPtr (shoffShellBox inp) ⋆ R) m') →
        (rc ≠ 1#64 → rc = 3#64 ∧ (ShoffWord64Slots outPtr 16 ⋆ R) m') →
        Q (rc, ()) m') := ⟨hQ⟩
    clear hQ
    have hF3 : ShoffHoldPost (¬ ShoffBoxShellOk inp → Q (3#64, ()) m) :=
      ⟨fun hN => hHold.val 3#64 m (shoff_fail3_iff hN) (fun h => absurd h (by decide))
        (fun _ => ⟨rfl, hMem⟩)⟩
    have hInRo := shoff_boxShellIn_frame hMem hRo
    rcases hInRo with ⟨hx0I, hx1I, hy0I, hy1I, hz0I, hz1I, hwtI, homLt, hlhI, hlwI,
      lx0, lx1, ly0, ly1, lz0, lz1, lwt, lom, llh, llw⟩
    dsimp only [Func.wp, brep_shoff_shell_box_wall_cavities_body]
    sym =>
      fsteps_nogrp; ftactic => apply shoff_wp_load64 lx0
      fsteps_nogrp; ftactic => apply shoff_wp_load64 lx1
      fsteps_nogrp; ftactic => apply shoff_wp_load64 ly0
      fsteps_nogrp; ftactic => apply shoff_wp_load64 ly1
      fsteps_nogrp; ftactic => apply shoff_wp_load64 lz0
      fsteps_nogrp; ftactic => apply shoff_wp_load64 lz1
      fsteps_nogrp; ftactic => apply shoff_wp_load64 lwt
      fsteps_nogrp; ftactic => apply shoff_wp_load64 lom
      fsteps_nogrp; ftactic => apply shoff_wp_load64 llh
      fsteps_nogrp; ftactic => apply shoff_wp_load64 llw
      fsteps_nogrp
      · ftactic =>
          exact hF3.val fun h => shoff_bv64_shift_fail hx0I (B := 16384) (by decide) hc h.1
      · ftactic =>
          exact hF3.val fun h => shoff_bv64_shift_fail hx1I (B := 16384) (by decide) hc h.2.1
      · ftactic =>
          exact hF3.val fun h => shoff_bv64_shift_fail hy0I (B := 16384) (by decide) hc h.2.2.1
      · ftactic =>
          exact hF3.val fun h => shoff_bv64_shift_fail hy1I (B := 16384) (by decide) hc h.2.2.2.1
      · ftactic =>
          exact hF3.val fun h => shoff_bv64_shift_fail hz0I (B := 16384) (by decide) hc h.2.2.2.2.1
      · ftactic =>
          exact hF3.val fun h =>
            shoff_bv64_shift_fail hz1I (B := 16384) (by decide) hc h.2.2.2.2.2.1
      · ftactic =>
          rw [BitVec.sle_eq_decide, shoff_bv64_ofInt_toInt hx0I, shoff_bv64_ofInt_toInt hx1I] at hc
          exact hF3.val fun h => by have : inp.xmax ≤ inp.xmin := by simpa using hc
                                    have := h.2.2.2.2.2.2.1; omega
      · ftactic =>
          rw [BitVec.sle_eq_decide, shoff_bv64_ofInt_toInt hy0I, shoff_bv64_ofInt_toInt hy1I] at hc
          exact hF3.val fun h => by have : inp.ymax ≤ inp.ymin := by simpa using hc
                                    have := h.2.2.2.2.2.2.2.1; omega
      · ftactic =>
          rw [BitVec.sle_eq_decide, shoff_bv64_ofInt_toInt hz0I, shoff_bv64_ofInt_toInt hz1I] at hc
          exact hF3.val fun h => by have : inp.zmax ≤ inp.zmin := by simpa using hc
                                    have := h.2.2.2.2.2.2.2.2.1; omega
      · ftactic =>
          rw [BitVec.sle_eq_decide, shoff_bv64_ofInt_toInt hwtI] at hc
          exact hF3.val fun h => by have : inp.wallT ≤ 0 := by simpa using hc
                                    have := h.2.2.2.2.2.2.2.2.2.1; omega
      · ftactic =>
          rw [BitVec.slt_eq_decide, shoff_bv64_ofInt_toInt hwtI] at hc
          exact hF3.val fun h => by
            have : 16384 < inp.wallT := by simpa using hc
            have := h.2.2.2.2.2.2.2.2.2.2.1; unfold vkabCoordBound at this; omega
      · ftactic =>
          rename_i bx0 bx1 by0 by1 bz0 bz1 hxl hyl hzl hwtP hwt2C
          have hx0B := shoff_bv64_shift_ok hx0I (B := 16384) (by decide) bx0
          have hx1B := shoff_bv64_shift_ok hx1I (B := 16384) (by decide) bx1
          rw [BitVec.sle_eq_decide, shoff_bv64_ofInt_toInt hwtI] at hwtP
          rw [BitVec.slt_eq_decide, shoff_bv64_ofInt_toInt hwtI] at hwt2C
          have hwt1 : 0 < inp.wallT := by simp at hwtP; omega
          have hwt2 : inp.wallT ≤ 16384 := by simp at hwt2C; omega
          have hdxI : vkabInI64 (inp.xmax - inp.xmin) := by unfold vkabInI64; omega
          have hwt2I : vkabInI64 (inp.wallT + inp.wallT) := by unfold vkabInI64; omega
          rw [shoff_bv64_ofInt_add, shoff_bv64_ofInt_sub, BitVec.sle_eq_decide,
              shoff_bv64_ofInt_toInt hdxI, shoff_bv64_ofInt_toInt hwt2I] at hc
          exact hF3.val fun h => by
            have : inp.xmax - inp.xmin ≤ inp.wallT + inp.wallT := by simpa using hc
            have := h.2.2.2.2.2.2.2.2.2.2.2.1; omega
      · ftactic =>
          rename_i bx0 bx1 by0 by1 bz0 bz1 hxl hyl hzl hwtP hwt2C _
          have hy0B := shoff_bv64_shift_ok hy0I (B := 16384) (by decide) by0
          have hy1B := shoff_bv64_shift_ok hy1I (B := 16384) (by decide) by1
          rw [BitVec.sle_eq_decide, shoff_bv64_ofInt_toInt hwtI] at hwtP
          rw [BitVec.slt_eq_decide, shoff_bv64_ofInt_toInt hwtI] at hwt2C
          have hwt1 : 0 < inp.wallT := by simp at hwtP; omega
          have hwt2 : inp.wallT ≤ 16384 := by simp at hwt2C; omega
          have hdyI : vkabInI64 (inp.ymax - inp.ymin) := by unfold vkabInI64; omega
          have hwt2I : vkabInI64 (inp.wallT + inp.wallT) := by unfold vkabInI64; omega
          rw [shoff_bv64_ofInt_add, shoff_bv64_ofInt_sub, BitVec.sle_eq_decide,
              shoff_bv64_ofInt_toInt hdyI, shoff_bv64_ofInt_toInt hwt2I] at hc
          exact hF3.val fun h => by
            have : inp.ymax - inp.ymin ≤ inp.wallT + inp.wallT := by simpa using hc
            have := h.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
      · ftactic =>
          rename_i bx0 bx1 by0 by1 bz0 bz1 hxl hyl hzl hwtP hwt2C _ _
          have hz0B := shoff_bv64_shift_ok hz0I (B := 16384) (by decide) bz0
          have hz1B := shoff_bv64_shift_ok hz1I (B := 16384) (by decide) bz1
          rw [BitVec.sle_eq_decide, shoff_bv64_ofInt_toInt hwtI] at hwtP
          rw [BitVec.slt_eq_decide, shoff_bv64_ofInt_toInt hwtI] at hwt2C
          have hwt1 : 0 < inp.wallT := by simp at hwtP; omega
          have hwt2 : inp.wallT ≤ 16384 := by simp at hwt2C; omega
          have hdzI : vkabInI64 (inp.zmax - inp.zmin) := by unfold vkabInI64; omega
          have hwt2I : vkabInI64 (inp.wallT + inp.wallT) := by unfold vkabInI64; omega
          rw [shoff_bv64_ofInt_add, shoff_bv64_ofInt_sub, BitVec.sle_eq_decide,
              shoff_bv64_ofInt_toInt hdzI, shoff_bv64_ofInt_toInt hwt2I] at hc
          exact hF3.val fun h => by
            have : inp.zmax - inp.zmin ≤ inp.wallT + inp.wallT := by simpa using hc
            have := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
      · ftactic =>
          rw [Nat.mod_eq_of_lt homLt,
              show BitVec.toNat (64 : BitVec 64) = 64 from rfl] at hc
          exact hF3.val fun h => by have := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
      · ftactic =>
          rename_i _ _ _ _ _ _ _ _ _ _ _ _ _ _ homC
          rw [Nat.mod_eq_of_lt homLt, show BitVec.toNat (64 : BitVec 64) = 64 from rfl] at homC
          have hom64 : inp.openMask < 64 := by omega
          have hPop := shoff_bv64_pop6 inp.openMask hom64
          have hc' : 2 < shoffPop6 inp.openMask := by rw [← hPop]; exact hc
          exact hF3.val fun h => by have := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
      · ftactic =>
          rw [BitVec.slt_eq_decide, shoff_bv64_ofInt_toInt hlhI] at hc
          exact hF3.val fun h => by have : inp.lipH < 0 := by simpa using hc
                                    have := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
      · ftactic =>
          rw [BitVec.slt_eq_decide, shoff_bv64_ofInt_toInt hlwI] at hc
          exact hF3.val fun h => by have : inp.lipW < 0 := by simpa using hc
                                    have := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
      · ftactic =>
          rename_i bx0 bx1 by0 by1 bz0 bz1 hxl hyl hzl hwtP hwt2C hwX hwY hwZ homC hPopC hlh0C
          have hx0B := shoff_bv64_shift_ok hx0I (B := 16384) (by decide) bx0
          have hx1B := shoff_bv64_shift_ok hx1I (B := 16384) (by decide) bx1
          have hy0B := shoff_bv64_shift_ok hy0I (B := 16384) (by decide) by0
          have hy1B := shoff_bv64_shift_ok hy1I (B := 16384) (by decide) by1
          have hz0B := shoff_bv64_shift_ok hz0I (B := 16384) (by decide) bz0
          have hz1B := shoff_bv64_shift_ok hz1I (B := 16384) (by decide) bz1
          rw [BitVec.sle_eq_decide, shoff_bv64_ofInt_toInt hx0I,
              shoff_bv64_ofInt_toInt hx1I] at hxl
          rw [BitVec.sle_eq_decide, shoff_bv64_ofInt_toInt hy0I,
              shoff_bv64_ofInt_toInt hy1I] at hyl
          rw [BitVec.sle_eq_decide, shoff_bv64_ofInt_toInt hz0I,
              shoff_bv64_ofInt_toInt hz1I] at hzl
          rw [BitVec.sle_eq_decide, shoff_bv64_ofInt_toInt hwtI] at hwtP
          rw [BitVec.slt_eq_decide, shoff_bv64_ofInt_toInt hwtI] at hwt2C
          have hxLt : inp.xmin < inp.xmax := by simp at hxl; omega
          have hyLt : inp.ymin < inp.ymax := by simp at hyl; omega
          have hzLt : inp.zmin < inp.zmax := by simp at hzl; omega
          have hwt1 : 0 < inp.wallT := by simp at hwtP; omega
          have hwt2 : inp.wallT ≤ 16384 := by simp at hwt2C; omega
          have hdxI : vkabInI64 (inp.xmax - inp.xmin) := by unfold vkabInI64; omega
          have hdyI : vkabInI64 (inp.ymax - inp.ymin) := by unfold vkabInI64; omega
          have hdzI : vkabInI64 (inp.zmax - inp.zmin) := by unfold vkabInI64; omega
          have hwt2I : vkabInI64 (inp.wallT + inp.wallT) := by unfold vkabInI64; omega
          rw [shoff_bv64_ofInt_add, shoff_bv64_ofInt_sub, BitVec.sle_eq_decide,
              shoff_bv64_ofInt_toInt hdxI, shoff_bv64_ofInt_toInt hwt2I] at hwX
          rw [shoff_bv64_ofInt_add, shoff_bv64_ofInt_sub, BitVec.sle_eq_decide,
              shoff_bv64_ofInt_toInt hdyI, shoff_bv64_ofInt_toInt hwt2I] at hwY
          rw [shoff_bv64_ofInt_add, shoff_bv64_ofInt_sub, BitVec.sle_eq_decide,
              shoff_bv64_ofInt_toInt hdzI, shoff_bv64_ofInt_toInt hwt2I] at hwZ
          have h2x : 2 * inp.wallT < inp.xmax - inp.xmin := by simp at hwX; omega
          have h2y : 2 * inp.wallT < inp.ymax - inp.ymin := by simp at hwY; omega
          have h2z : 2 * inp.wallT < inp.zmax - inp.zmin := by simp at hwZ; omega
          rw [Nat.mod_eq_of_lt homLt, show BitVec.toNat (64 : BitVec 64) = 64 from rfl] at homC
          have hom64 : inp.openMask < 64 := by omega
          have hPop := shoff_bv64_pop6 inp.openMask hom64
          have hPop2 : shoffPop6 inp.openMask ≤ 2 := by
            have hNot : ¬ (2 < shoffPop6 inp.openMask) := by rw [← hPop]; exact hPopC
            omega
          rw [BitVec.slt_eq_decide, shoff_bv64_ofInt_toInt hlhI] at hlh0C
          rw [BitVec.slt_eq_decide, shoff_bv64_ofInt_toInt hlwI] at hc
          have hlhNn : 0 ≤ inp.lipH := by simp at hlh0C; omega
          have hlwNn : 0 ≤ inp.lipW := by simp at hc; omega
          clear bx0 bx1 by0 by1 bz0 bz1 hxl hyl hzl hwtP hwt2C hwX hwY hwZ homC hPopC hlh0C hc
          -- Handle `if (lh == 0 && lw != 0)` and `if (lh > 0)` via join group
          let BaseOk : Prop :=
            (inp.lipH = 0 → inp.lipW = 0) ∧
            (0 < inp.lipH → inp.openMask = 32 ∧
              inp.lipH < (inp.zmax - inp.zmin) - inp.wallT ∧
              0 < inp.lipW ∧ inp.lipW < inp.wallT)
          have hMkOk : BaseOk → ShoffBoxShellOk inp := fun hB =>
            ⟨hx0B, hx1B, hy0B, hy1B, hz0B, hz1B, hxLt, hyLt, hzLt, hwt1,
             by unfold vkabCoordBound; exact hwt2, h2x, h2y, h2z, hom64, hPop2,
             hlhNn, hlwNn, hB.1, hB.2⟩
          apply wp_join_group (ts := []) (P := fun () ml => m = ml ∧ (inp.lipH = 0 → inp.lipW = 0))
          · rintro _Jlw ⟨⟩ ml ⟨rfl, hLwZ⟩
            apply wp_join_group (ts := []) (P := fun () ml => m = ml ∧ BaseOk)
            · rintro _Jlip ⟨⟩ ml ⟨rfl, hBase⟩
              have hOk := hMkOk hBase
              have hBit0 := shoff_box_bit0_iff inp.openMask hom64
              have hBit := fun s hs => shoff_box_bit_iff inp.openMask s hom64 hs
              have hLipPosIff : BitVec.slt (0 : BitVec 64) (BitVec.ofInt 64 inp.lipH) = true ↔
                  0 < inp.lipH := by
                rw [BitVec.slt_eq_decide, shoff_bv64_ofInt_toInt hlhI]; simp
              have hLipNegIff : BitVec.slt (0 : BitVec 64) (BitVec.ofInt 64 inp.lipH) = false ↔
                  ¬ (0 < inp.lipH) := by
                rw [BitVec.slt_eq_decide, shoff_bv64_ofInt_toInt hlhI]; simp
              clear hx0B hx1B hy0B hy1B hz0B hz1B hxLt hyLt hzLt hwt1 hwt2 hdxI hdyI hdzI hwt2I
                h2x h2y h2z hPop hPop2 hlhNn hlwNn hMkOk hBase hLwZ hF3
                lx0 lx1 ly0 ly1 lz0 lz1 lwt lom llh llw
                hx0I hx1I hy0I hy1I hz0I hz1I hwtI homLt hlhI hlwI hRo hInNe hOutNe
              let o := shoffShellBox inp
              -- Split into 4 shallow `sym` blocks (lean context -> fast grind!)
              sym =>
                fsteps_nogrp; ftactic =>
                  apply shoff_box_grp_i64 (v := BitVec.ofInt 64 o.inXmin) (by
                    intro _J _hJ; sym =>
                      fsteps_nogrp
                      · ftactic =>
                          refine ⟨rfl, ?_⟩; dsimp only [o, shoffShellBox]
                          rw [ite_eq_left (hBit0.mp hc)]
                      · ftactic =>
                          refine ⟨rfl, ?_⟩; dsimp only [o, shoffShellBox]
                          rw [ite_eq_right (fun h => hBit0.mpr h hc), shoff_bv64_ofInt_add])
                fsteps_nogrp; ftactic =>
                  apply shoff_box_grp_i64 (v := BitVec.ofInt 64 o.inXmax) (by
                    intro _J _hJ; sym =>
                      fsteps_nogrp
                      · ftactic =>
                          refine ⟨rfl, ?_⟩; dsimp only [o, shoffShellBox]
                          rw [ite_eq_left ((hBit 1 (by decide)).mp hc)]
                      · ftactic =>
                          refine ⟨rfl, ?_⟩; dsimp only [o, shoffShellBox]
                          rw [ite_eq_right (fun h => (hBit 1 (by decide)).mpr h hc),
                              shoff_bv64_ofInt_sub])
                fsteps_nogrp; ftactic =>
                  apply shoff_box_grp_i64 (v := BitVec.ofInt 64 o.inYmin) (by
                    intro _J _hJ; sym =>
                      fsteps_nogrp
                      · ftactic =>
                          refine ⟨rfl, ?_⟩; dsimp only [o, shoffShellBox]
                          rw [ite_eq_left ((hBit 2 (by decide)).mp hc)]
                      · ftactic =>
                          refine ⟨rfl, ?_⟩; dsimp only [o, shoffShellBox]
                          rw [ite_eq_right (fun h => (hBit 2 (by decide)).mpr h hc),
                              shoff_bv64_ofInt_add])
                fsteps_nogrp; ftactic =>
                apply shoff_box_grp_i64 (v := BitVec.ofInt 64 o.inYmax) (by
                  intro _J _hJ; sym =>
                    fsteps_nogrp
                    · ftactic =>
                        refine ⟨rfl, ?_⟩; dsimp only [o, shoffShellBox]
                        rw [ite_eq_left ((hBit 3 (by decide)).mp hc)]
                    · ftactic =>
                        refine ⟨rfl, ?_⟩; dsimp only [o, shoffShellBox]
                        rw [ite_eq_right (fun h => (hBit 3 (by decide)).mpr h hc),
                            shoff_bv64_ofInt_sub])
                sym =>
                  fsteps_nogrp; ftactic =>
                    apply shoff_box_grp_i64 (v := BitVec.ofInt 64 o.inZmin) (by
                      intro _J _hJ; sym =>
                        fsteps_nogrp
                        · ftactic =>
                            refine ⟨rfl, ?_⟩; dsimp only [o, shoffShellBox]
                            rw [ite_eq_left ((hBit 4 (by decide)).mp hc)]
                        · ftactic =>
                            refine ⟨rfl, ?_⟩; dsimp only [o, shoffShellBox]
                            rw [ite_eq_right (fun h => (hBit 4 (by decide)).mpr h hc),
                                shoff_bv64_ofInt_add])
                  fsteps_nogrp; ftactic =>
                    apply shoff_box_grp_i64 (v := BitVec.ofInt 64 o.inZmax) (by
                      intro _J _hJ; sym =>
                        fsteps_nogrp
                        · ftactic =>
                            refine ⟨rfl, ?_⟩; dsimp only [o, shoffShellBox]
                            rw [ite_eq_left ((hBit 5 (by decide)).mp hc)]
                        · ftactic =>
                            refine ⟨rfl, ?_⟩; dsimp only [o, shoffShellBox]
                            rw [ite_eq_right (fun h => (hBit 5 (by decide)).mpr h hc),
                                shoff_bv64_ofInt_sub])
                  fsteps_nogrp; ftactic =>
                    apply shoff_box_grp_i64 (v := BitVec.ofInt 64 o.lipXmin) (by
                      intro _J _hJ
                      have hEq : o.lipXmin =
                          if 0 < inp.lipH then o.inXmin - inp.lipW else o.inXmin := rfl
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            refine ⟨rfl, ?_⟩
                            rw [hEq, ite_eq_left (hLipPosIff.mp hc), shoff_bv64_ofInt_sub]
                        · ftactic =>
                            refine ⟨rfl, ?_⟩; rw [hEq, ite_eq_right (hLipNegIff.mp hc)])
                  fsteps_nogrp; ftactic =>
                  apply shoff_box_grp_i64 (v := BitVec.ofInt 64 o.lipXmax) (by
                    intro _J _hJ
                    have hEq : o.lipXmax =
                        if 0 < inp.lipH then o.inXmax + inp.lipW else o.inXmax := rfl
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          refine ⟨rfl, ?_⟩
                          rw [hEq, ite_eq_left (hLipPosIff.mp hc), shoff_bv64_ofInt_add]
                      · ftactic =>
                          refine ⟨rfl, ?_⟩; rw [hEq, ite_eq_right (hLipNegIff.mp hc)])
                  sym =>
                    fsteps_nogrp; ftactic =>
                      apply shoff_box_grp_i64 (v := BitVec.ofInt 64 o.lipYmin) (by
                        intro _J _hJ
                        have hEq : o.lipYmin =
                            if 0 < inp.lipH then o.inYmin - inp.lipW else o.inYmin := rfl
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              refine ⟨rfl, ?_⟩
                              rw [hEq, ite_eq_left (hLipPosIff.mp hc), shoff_bv64_ofInt_sub]
                          · ftactic =>
                              refine ⟨rfl, ?_⟩; rw [hEq, ite_eq_right (hLipNegIff.mp hc)])
                    fsteps_nogrp; ftactic =>
                      apply shoff_box_grp_i64 (v := BitVec.ofInt 64 o.lipYmax) (by
                        intro _J _hJ
                        have hEq : o.lipYmax =
                            if 0 < inp.lipH then o.inYmax + inp.lipW else o.inYmax := rfl
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              refine ⟨rfl, ?_⟩
                              rw [hEq, ite_eq_left (hLipPosIff.mp hc), shoff_bv64_ofInt_add]
                          · ftactic =>
                              refine ⟨rfl, ?_⟩; rw [hEq, ite_eq_right (hLipNegIff.mp hc)])
                    fsteps_nogrp; ftactic =>
                      apply shoff_box_grp_i64 (v := BitVec.ofInt 64 o.lipZmin) (by
                        intro _J _hJ
                        have hEq : o.lipZmin =
                            if 0 < inp.lipH then inp.zmax - inp.lipH else o.inZmax := rfl
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              refine ⟨rfl, ?_⟩
                              rw [hEq, ite_eq_left (hLipPosIff.mp hc), shoff_bv64_ofInt_sub]
                          · ftactic =>
                              refine ⟨rfl, ?_⟩; rw [hEq, ite_eq_right (hLipNegIff.mp hc)])
                    fsteps_nogrp; ftactic =>
                    apply shoff_box_grp_i64 (v := BitVec.ofInt 64 o.lipZmax) (by
                      intro _J _hJ
                      have hEq : o.lipZmax = if 0 < inp.lipH then inp.zmax else o.inZmax := rfl
                      sym =>
                        fsteps_nogrp
                        · ftactic => refine ⟨rfl, ?_⟩; rw [hEq, ite_eq_left (hLipPosIff.mp hc)]
                        · ftactic => refine ⟨rfl, ?_⟩; rw [hEq, ite_eq_right (hLipNegIff.mp hc)])
                    let vm := (o.inXmax - o.inXmin).toNat * (o.inYmax - o.inYmin).toNat *
                      (o.inZmax - o.inZmin).toNat
                    let vl := if 0 < inp.lipH then
                        ((o.lipXmax - o.lipXmin).toNat * (o.lipYmax - o.lipYmin).toNat -
                         (o.inXmax - o.inXmin).toNat * (o.inYmax - o.inYmin).toNat) *
                        inp.lipH.toNat
                      else 0
                    have ⟨hVoEq, hVmEq, hVlPos, hViEq, hVsEq, hClrEq⟩ := shoff_box_vol_bvs inp hOk
                    sym =>
                      fsteps_nogrp; ftactic =>
                        apply shoff_box_grp_i64 (v := BitVec.ofNat 64 vl) (by
                          intro _Jvl _hJvl; sym =>
                            fsteps_nogrp
                            · ftactic => exact ⟨rfl, by rw [hVlPos (hLipPosIff.mp hc)]⟩
                            · ftactic =>
                                refine ⟨rfl, ?_⟩; dsimp only [vl]
                                rw [ite_eq_right (hLipNegIff.mp hc)]; rfl)
                      fsteps_nogrp; ftactic =>
                        dsimp only; dsimp only [o] at *
                        rw [hVoEq, hVmEq, hViEq]
                        exact shoff_shell_box_write_out hMem hOk fun m' hm' =>
                          hHold.val 1#64 m' ⟨fun _ => hOk, fun _ => rfl⟩
                            (fun _ => hm') (fun h => absurd rfl h)
            · intro _Jlip _hJlip
              have hLipPosIff : BitVec.slt (0 : BitVec 64) (BitVec.ofInt 64 inp.lipH) = true ↔
                  0 < inp.lipH := by
                rw [BitVec.slt_eq_decide, shoff_bv64_ofInt_toInt hlhI]; simp
              have hLipNegIff : BitVec.slt (0 : BitVec 64) (BitVec.ofInt 64 inp.lipH) = false ↔
                  ¬ (0 < inp.lipH) := by
                rw [BitVec.slt_eq_decide, shoff_bv64_ofInt_toInt hlhI]; simp
              have hdzwtI : vkabInI64 (inp.zmax - inp.zmin - inp.wallT) := by
                unfold vkabInI64; omega
              sym =>
                fsteps_nogrp
                · ftactic =>
                    rename_i hlhPC
                    have hlhPos := hLipPosIff.mp hlhPC
                    have hNe : inp.openMask ≠ 32 := fun h32 => hc (by
                      apply BitVec.eq_of_toNat_eq
                      rw [shoff_bv64_ofNat_toNat homLt,
                          show BitVec.toNat (32 : BitVec 64) = 32 from rfl]; exact h32)
                    exact hF3.val fun h => hNe (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hlhPos).1
                · ftactic =>
                    rename_i hlhPC _
                    have hlhPos := hLipPosIff.mp hlhPC
                    rw [shoff_bv64_ofInt_sub, shoff_bv64_ofInt_sub, BitVec.sle_eq_decide,
                        shoff_bv64_ofInt_toInt hdzwtI, shoff_bv64_ofInt_toInt hlhI] at hc
                    exact hF3.val fun h => by
                      have : inp.zmax - inp.zmin - inp.wallT ≤ inp.lipH := by simpa using hc
                      have := (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hlhPos).2.1; omega
                · ftactic =>
                    rename_i hlhPC _ _
                    have hlhPos := hLipPosIff.mp hlhPC
                    rw [BitVec.sle_eq_decide, shoff_bv64_ofInt_toInt hlwI] at hc
                    exact hF3.val fun h => by
                      have : inp.lipW ≤ 0 := by simpa using hc
                      have := (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hlhPos).2.2.1; omega
                · ftactic =>
                    rename_i hlhPC _ _ _
                    have hlhPos := hLipPosIff.mp hlhPC
                    rw [BitVec.sle_eq_decide, shoff_bv64_ofInt_toInt hwtI,
                        shoff_bv64_ofInt_toInt hlwI] at hc
                    exact hF3.val fun h => by
                      have : inp.wallT ≤ inp.lipW := by simpa using hc
                      have := (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hlhPos).2.2.2; omega
                · ftactic =>
                    rename_i hlhPC homC hlhLtC hlwPC
                    have hom32 : inp.openMask = 32 := by
                      have := congrArg BitVec.toNat homC
                      rw [shoff_bv64_ofNat_toNat homLt,
                          show BitVec.toNat (32 : BitVec 64) = 32 from rfl] at this
                      exact this
                    rw [shoff_bv64_ofInt_sub, shoff_bv64_ofInt_sub, BitVec.sle_eq_decide,
                        shoff_bv64_ofInt_toInt hdzwtI, shoff_bv64_ofInt_toInt hlhI] at hlhLtC
                    rw [BitVec.sle_eq_decide, shoff_bv64_ofInt_toInt hlwI] at hlwPC
                    rw [BitVec.sle_eq_decide, shoff_bv64_ofInt_toInt hwtI,
                        shoff_bv64_ofInt_toInt hlwI] at hc
                    exact ⟨rfl, hLwZ, fun _ => ⟨hom32, by simp at hlhLtC; omega,
                      by simp at hlwPC; omega, by simp at hc; omega⟩⟩
                · ftactic =>
                    have hNp : ¬ (0 < inp.lipH) := hLipNegIff.mp hc
                    exact ⟨rfl, hLwZ, fun hp => absurd hp hNp⟩
          · intro _Jlw _hJlw
            sym =>
              fsteps_nogrp
              · ftactic =>
                  rename_i hLh0
                  have h0 : inp.lipH = 0 := by
                    have := congrArg BitVec.toInt hLh0
                    rwa [shoff_bv64_ofInt_toInt hlhI] at this
                  have hNe : inp.lipW ≠ 0 := fun hw0 => hc (by rw [hw0]; rfl)
                  exact hF3.val fun h =>
                    hNe (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h0)
              · ftactic =>
                  have hw0 : inp.lipW = 0 := by
                    have := congrArg BitVec.toInt hc
                    rwa [shoff_bv64_ofInt_toInt hlwI] at this
                  exact ⟨rfl, fun _ => hw0⟩
              · ftactic =>
                  have hNe : inp.lipH ≠ 0 := fun h0 => hc (by rw [h0]; rfl)
                  exact ⟨rfl, fun h0 => absurd h0 hNe⟩

#assert_std3 shoff_shell_box_wall_cavities_wp

end LeanQbe.T.Examples.BRep.Proofs
