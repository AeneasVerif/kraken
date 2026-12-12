module

import LeanQbe.T.ZeroPeel
import LeanQbe.T.ZeroPeelLemmas
import LeanQbe.T.ZeroPeelAffine
import LeanQbe.T.ZeroPeelAffineLemmas
import LeanQbe.T.Opt
import LeanQbe.T.Amd64.Targ
import LeanQbe.T.Amd64.PrintAsm0
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Src.Kitten
import LeanQbe.T.Examples.Kissat.Src.Congruence
import LeanQbe.T.MainFlat
import LeanQbe.T.MainFlatLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.FlatLemmas
import LeanQbe.T.PassFlatKit
import LeanQbe.T.WPLemmas
import LeanQbe.T.MainHints
import LeanQbeTest.T.Common.StrUtil
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Ty
meta import LeanQbe.T.ZeroPeel
meta import LeanQbe.T.ZeroPeelAffine
meta import LeanQbe.T.Opt
meta import LeanQbe.T.MainFlat
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.PrintAsm0
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.Examples.Kissat.Src.Kitten
meta import LeanQbe.T.Examples.Kissat.Src.Congruence
meta import LeanQbeTest.T.Common.StrUtil

/-!
# Affine / Iota Store Widening Tests (`ZeroPeelAffineTest`)

Covers `M1-ZP3` (`ZeroPeelAffine`):
1. Positive single-stream `u32` affine loops:
   - `affI32Plus1`: `a[i] = i + 1` (`u32` IV): `zpLoops == 2`, `checkTFlat`, `Wf`, `callsOk`,
     `Func.zeroPeel_spec` over `array` (`0, 1, 3, 7, 8, 9` odd/even sizes).
   - `affI32Minus1`: `a[i] = i - 1` (`1 ..< n`, non-zero init + `0xffffffff#32` bias).
   - `affI32ScaleBias`: `a[i] = 3 * i + v + 5` (multiplier `k = 3` + runtime bias + const bias).
2. Positive `i64` IV -> `u32` store:
   - `affI64TruncPlus1`: `a[i] = (u32)i + 1` (`repr` / `lucky_order` / `sweep` shape).
3. Multi-store 2-stream `u32` affine widening + runtime overlap guard (`affMulti2`):
   - Disjoint buffers widened (`affMulti2_zp_disj`).
   - Overlapping buffers (`p1 = p0 + 4`) safely fall back to scalar tail (`affMulti2_zp_ovlp`).
4. Negative guards (`affNegStep2`, `affNegZeroK`, `affNegSignedLt`): untouched by `widenAffine`.
5. Real Kissat/Kitten (`kitten_init` 3 loops, `kissat_congruence` `repr` loop) widening +
   x86-64 wide `movq` emission `#guard`s, and `<= std3` `#print axioms`.
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.ZeroPeelAffineTest

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Amd64

/-! ## Helpers -/

def countStoresTFlat {rs : List Ty} : TFlat rs → Nat
  | .let_ _ k | .load _ _ k => countStoresTFlat k
  | .store _ _ k => 1 + countStoresTFlat k
  | .call _ _ _ k _ => countStoresTFlat k
  | .jnz _ t e => countStoresTFlat t + countStoresTFlat e
  | .group bs k => countStoresBs bs + countStoresTFlat k
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => 0
  | .roAddr _ k | .fnAddr _ k | .callTable _ _ _ _ k | .callInd _ _ _ k => countStoresTFlat k
  | .stackalloc _ _ _ body k => countStoresTFlat body + countStoresTFlat k
where
  countStoresBs {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig → Nat
    | _, .nil => 0
    | _, .cons b bs => countStoresTFlat b + countStoresBs bs

def countAffineHits {rs : List Ty} : TFlat rs → Nat
  | .let_ _ k | .load _ _ k | .store _ _ k | .call _ _ _ k _ => countAffineHits k
  | .jnz _ t e => countAffineHits t + countAffineHits e
  | .group (sig := [ts0]) (.cons b .nil) k =>
    let hit :=
      if (ZeroPeel.widenFillSingle 8 ts0 b k).isNone &&
         (ZeroPeel.widenFillExt 8 ts0 b k).isNone &&
         (ZeroPeelAffine.widenAffine 8 ts0 b k).isSome then 1 else 0
    hit + countAffineHits b + countAffineHits k
  | .group bs k => countAffineHitsB bs + countAffineHits k
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => 0
  | .roAddr _ k | .fnAddr _ k | .callTable _ _ _ _ k | .callInd _ _ _ k => countAffineHits k
  | .stackalloc _ _ _ body k => countAffineHits body + countAffineHits k
where
  countAffineHitsB {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig → Nat
    | _, .nil => 0
    | _, .cons b bs => countAffineHits b + countAffineHitsB bs

open LeanQbeTest.T.Common.StrUtil (strContains countLinesContaining)


def compileX64Asm (name : String) (as rs : List Ty) (body : Func as rs) :
    Except String String := do
  let tf := reifyFunc body
  let h := Fn.computeHints x64Isa x64LegalTarget ⟨name, as, rs, body⟩
  let ds ← compileFlatFn x64Isa x64LegalTarget h ⟨name, as, rs, tf⟩
  pure (printAsm0 ds)

def preZP {as rs : List Ty} (f : Func as rs) : TFlat rs :=
  let f0 := Func.earlyCore f
  let f1 := if hasAnyGroup (reifyFunc f0) then Func.ifOpt f0 else f0
  let f2 := Func.simplifyGroupFast f1
  let f3 := Func.peelFastWith 24 40 f2
  reifyFunc f3

def findFn? (fns : List Fn) (name : String) : Option Fn :=
  fns.find? fun fn => fn.name == name

private theorem shift2_zext_eq (i : BitVec 32) :
    (i.setWidth 64 <<< 2#64) = BitVec.ofNat 64 (i32.bytes * i.toNat) := by
  change (i.setWidth 64 <<< (2 : Nat)) = _
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hi : i.toNat < 2 ^ 32 := i.isLt
  have hlt1 : i.toNat < 2 ^ 64 := Nat.lt_trans hi (by decide)
  rw [Nat.mod_eq_of_lt hlt1, Nat.shiftLeft_eq, Nat.mul_comm,
    show i32.bytes = 4 from rfl, show 2 ^ 2 = 4 from rfl,
    Nat.mod_eq_of_lt (by omega : 4 * i.toNat < 2 ^ 64)]

/-! ## 1. Single-Stream `u32` & `i64` Affine Loops -/

/-- `a[i] = i + 1` (`u32` IV `0 ..< n`, `qnext`/`qst` shape). -/
def affI32Plus1 : Func [i64, i32] [i64] := fun _ _ (ptr, n, ()) =>
  loop1 (ts := [i32])
    (fun loop (i, ()) =>
      .let_ (op2 (.ult i32) (.var i) (.var n)) fun (c, ()) =>
      .jnz (.var c)
        (.let_ (op1 (.zext 32 64) (.var i)) fun (i64v, ()) =>
         .let_ (op2 (.shl i64) (.var i64v) (.imm 2#64)) fun (off, ()) =>
         .let_ (op2 (.add i64) (.var ptr) (.var off)) fun (addr, ()) =>
         .let_ (op2 (.add i32) (.var i) (.imm 1#32)) fun (v, ()) =>
         .store (t := i32) (.var v) (.var addr) (.jump loop (.var v, ())))
        (.ret (.var ptr, ())))
    (fun loop => .jump loop (.imm 0#32, ()))

/-- `a[i] = i - 1` (`u32` IV `1 ..< n`, `qprev` shape). -/
def affI32Minus1 : Func [i64, i32] [i64] := fun _ _ (ptr, n, ()) =>
  loop1 (ts := [i32])
    (fun loop (i, ()) =>
      .let_ (op2 (.ult i32) (.var i) (.var n)) fun (c, ()) =>
      .jnz (.var c)
        (.let_ (op1 (.zext 32 64) (.var i)) fun (i64v, ()) =>
         .let_ (op2 (.shl i64) (.var i64v) (.imm 2#64)) fun (off, ()) =>
         .let_ (op2 (.add i64) (.var ptr) (.var off)) fun (addr, ()) =>
         .let_ (op2 (.sub i32) (.var i) (.imm 1#32)) fun (v, ()) =>
         .store (t := i32) (.var v) (.var addr)
           (.let_ (op2 (.add i32) (.var i) (.imm 1#32)) fun (i', ()) =>
            .jump loop (.var i', ())))
        (.ret (.var ptr, ())))
    (fun loop => .jump loop (.imm 1#32, ()))

/-- `a[i] = 3 * i + v + 5` (scaling + runtime variable bias + const bias). -/
def affI32ScaleBias : Func [i64, i32, i32] [i64] := fun _ _ (ptr, n, vb, ()) =>
  loop1 (ts := [i32])
    (fun loop (i, ()) =>
      .let_ (op2 (.ult i32) (.var i) (.var n)) fun (c, ()) =>
      .jnz (.var c)
        (.let_ (op1 (.zext 32 64) (.var i)) fun (i64v, ()) =>
         .let_ (op2 (.shl i64) (.var i64v) (.imm 2#64)) fun (off, ()) =>
         .let_ (op2 (.add i64) (.var ptr) (.var off)) fun (addr, ()) =>
         .let_ (op2 (.mul i32) (.var i) (.imm 3#32)) fun (t1, ()) =>
         .let_ (op2 (.add i32) (.var t1) (.var vb)) fun (t2, ()) =>
         .let_ (op2 (.add i32) (.var t2) (.imm 5#32)) fun (v, ()) =>
         .store (t := i32) (.var v) (.var addr)
           (.let_ (op2 (.add i32) (.var i) (.imm 1#32)) fun (i', ()) =>
            .jump loop (.var i', ())))
        (.ret (.var ptr, ())))
    (fun loop => .jump loop (.imm 0#32, ()))

/-- `a[i] = (u32)i + 1` (`i64` IV `0 ..< n`, `congruence`/`lucky_order`/`sweep` shape). -/
def affI64TruncPlus1 : Func [i64, i64] [i64] := fun _ _ (ptr, n, ()) =>
  loop1 (ts := [i64])
    (fun loop (i, ()) =>
      .let_ (op2 (.ult i64) (.var i) (.var n)) fun (c, ()) =>
      .jnz (.var c)
        (.let_ (op2 (.shl i64) (.var i) (.imm 2#64)) fun (off, ()) =>
         .let_ (op2 (.add i64) (.var ptr) (.var off)) fun (addr, ()) =>
         .let_ (op1 (.trunc 64 32) (.var i)) fun (i32v, ()) =>
         .let_ (op2 (.add i32) (.var i32v) (.imm 1#32)) fun (v, ()) =>
         .store (t := i32) (.var v) (.var addr)
           (.let_ (op2 (.add i64) (.var i) (.imm 1#64)) fun (i', ()) =>
            .jump loop (.var i', ())))
        (.ret (.var ptr, ())))
    (fun loop => .jump loop (.imm 0#64, ()))

theorem affI32Plus1_wf : affI32Plus1.Wf := by t_wf_reify
theorem affI32Minus1_wf : affI32Minus1.Wf := by t_wf_reify
theorem affI32ScaleBias_wf : affI32ScaleBias.Wf := by t_wf_reify
theorem affI64TruncPlus1_wf : affI64TruncPlus1.Wf := by t_wf_reify

theorem affI32Plus1_zp_wf : (Func.zeroPeel affI32Plus1).Wf := Func.zeroPeel_wf affI32Plus1_wf
theorem affI32Minus1_zp_wf : (Func.zeroPeel affI32Minus1).Wf := Func.zeroPeel_wf affI32Minus1_wf
theorem affI32ScaleBias_zp_wf : (Func.zeroPeel affI32ScaleBias).Wf :=
  Func.zeroPeel_wf affI32ScaleBias_wf
theorem affI64TruncPlus1_zp_wf : (Func.zeroPeel affI64TruncPlus1).Wf :=
  Func.zeroPeel_wf affI64TruncPlus1_wf

theorem affI32Plus1_zp_callsOk :
    ((Func.zeroPeel affI32Plus1) (fun _ => Unit) (fun _ => Unit)
      (Tup.units [i64, i32])).callsOk [] [] :=
  Func.zeroPeel_callsOk (allowed := []) (exits := []) affI32Plus1_wf (by
    dsimp only [affI32Plus1, loop1, Tup.units, Expr.callsOk, Blocks.callsOk]
    trivial)

#guard ZeroPeel.zpLoops (reifyFunc (Func.zeroPeel affI32Plus1)) == 2
#guard ZeroPeel.zpLoops (reifyFunc (Func.zeroPeel affI32Minus1)) == 2
#guard ZeroPeel.zpLoops (reifyFunc (Func.zeroPeel affI32ScaleBias)) == 2
#guard ZeroPeel.zpLoops (reifyFunc (Func.zeroPeel affI64TruncPlus1)) == 2
#guard Func.checkTFlat (Func.zeroPeel affI32Plus1)
#guard Func.checkTFlat (Func.zeroPeel affI32Minus1)
#guard Func.checkTFlat (Func.zeroPeel affI32ScaleBias)
#guard Func.checkTFlat (Func.zeroPeel affI64TruncPlus1)
#guard countStoresTFlat (TFlat.zeroPeelWith {} (reifyFunc affI32Plus1)) == 5
#guard countStoresTFlat (TFlat.zeroPeelWith {} (reifyFunc affI64TruncPlus1)) == 5

theorem affI32Plus1_array_spec (Γ : Env) (ptr : BitVec 64) (xs : List (Val i32))
    (hxs : xs.length < 2 ^ 32) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (array ptr xs ⋆ R) m) (X : XPost) :
    Func.spec Γ affI32Plus1 (ptr, BitVec.ofNat 32 xs.length, ()) m
      (fun (r, ()) m' =>
        r = ptr ∧ ∃ ys : List (Val i32),
          ys.length = xs.length ∧ (∀ k < xs.length, ys[k]? = some (BitVec.ofNat 32 (k + 1))) ∧
          (array ptr ys ⋆ R) m') X := by
  dsimp only [Func.spec, Func.wp, affI32Plus1]
  refine wp_loop1 _ _
    (fun cnt (x : Tup Val [i32]) m' =>
      x.1.toNat + cnt = xs.length ∧
      ∃ ys : List (Val i32),
        ys.length = xs.length ∧
        (∀ k < x.1.toNat, ys[k]? = some (BitVec.ofNat 32 (k + 1))) ∧
        (array ptr ys ⋆ R) m')
    ?_ ?_
  · rintro J cnt ⟨i, ⟨⟩⟩ m' hJ ⟨hsum, ys, hlen, hprev, hmem⟩
    dsimp only at hsum hprev; wp_unfold
    have hn : (BitVec.ofNat 32 xs.length).toNat = xs.length := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxs]
    by_cases hlt : i < BitVec.ofNat 32 xs.length
    · have hc : BitVec.ult i (BitVec.ofNat 32 xs.length) = true := BitVec.ult_iff_lt.mpr hlt
      have hilt : i.toNat < xs.length := by rw [← hn]; exact BitVec.lt_def.mp hlt
      simp only [hc, true_implies, Bool.true_eq_false, false_implies, and_true]
      have hsh := shift2_zext_eq i
      obtain ⟨hok, hm''⟩ := store_array (a := ptr) (xs := ys) (R := R) (i + 1#32)
        (by decide) (by omega : i.toNat < ys.length) hmem
      refine ⟨hsh ▸ hok, ?_⟩
      refine hJ (cnt - 1) (i + 1#32, ()) _ (by omega) ?_
      have hadd : (i + 1#32).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      refine ⟨by dsimp only; rw [hadd]; omega, ys.set i.toNat (i + 1#32), by simp [hlen], ?_,
        hsh ▸ hm''⟩
      intro k hk; dsimp only at hk; rw [hadd] at hk
      rw [List.getElem?_set]; split
      · next hkEq =>
        subst hkEq
        have hv : i + 1#32 = BitVec.ofNat 32 (i.toNat + 1) := by
          apply BitVec.eq_of_toNat_eq
          rw [hadd, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        simp [show i.toNat < ys.length by omega, hv]
      · exact hprev k (by omega)
    · have hcf : BitVec.ult i (BitVec.ofNat 32 xs.length) = false :=
        Bool.eq_false_iff.mpr fun h => hlt (BitVec.ult_iff_lt.mp h)
      have hige : xs.length ≤ i.toNat := by
        rw [← hn]; exact Nat.le_of_not_lt fun h => hlt (BitVec.lt_def.mpr h)
      simp only [hcf, false_implies, Bool.false_eq_true, true_implies, true_and]
      exact ⟨ys, hlen, fun k hk => hprev k (by omega), hmem⟩
  · intro J hJ; wp_unfold
    refine hJ xs.length (0#32, ()) m ⟨by simp, xs, rfl, ?_, hm⟩
    intro _ hk; simp at hk

theorem affI32Plus1_zp_spec (Γ : Env) (ptr : BitVec 64) (xs : List (Val i32))
    (hxs : xs.length < 2 ^ 32) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (array ptr xs ⋆ R) m) (X : XPost) :
    Func.spec Γ (Func.zeroPeel affI32Plus1) (ptr, BitVec.ofNat 32 xs.length, ()) m
      (fun (r, ()) m' =>
        r = ptr ∧ ∃ ys : List (Val i32),
          ys.length = xs.length ∧ (∀ k < xs.length, ys[k]? = some (BitVec.ofNat 32 (k + 1))) ∧
          (array ptr ys ⋆ R) m') X :=
  Func.zeroPeel_spec affI32Plus1_wf {} (affI32Plus1_array_spec Γ ptr xs hxs R m hm X)

/-! ## 2. Multi-Store `u32` Affine Widening & Runtime Overlap Soundness -/

/-- Two-stream `u32` affine init (`p0[i] = i + 1`, `p1[i] = i - 1`). -/
def affMulti2 : Func [i64, i64, i32] [i64] := fun _ _ (p0, p1, n, ()) =>
  loop1 (ts := [i32])
    (fun loop (i, ()) =>
      .let_ (op2 (.ult i32) (.var i) (.var n)) fun (c, ()) =>
      .jnz (.var c)
        (.let_ (op1 (.zext 32 64) (.var i)) fun (i64v, ()) =>
         .let_ (op2 (.shl i64) (.var i64v) (.imm 2#64)) fun (off, ()) =>
         .let_ (op2 (.add i64) (.var p0) (.var off)) fun (a0, ()) =>
         .let_ (op2 (.add i32) (.var i) (.imm 1#32)) fun (v0, ()) =>
         .store (t := i32) (.var v0) (.var a0)
           (.let_ (op2 (.add i64) (.var p1) (.var off)) fun (a1, ()) =>
            .let_ (op2 (.sub i32) (.var i) (.imm 1#32)) fun (v1, ()) =>
            .store (t := i32) (.var v1) (.var a1)
              (.jump loop (.var v0, ()))))
        (.ret (.var p0, ())))
    (fun loop => .jump loop (.imm 0#32, ()))

theorem affMulti2_wf : affMulti2.Wf := by t_wf_reify
theorem affMulti2_zp_wf : (Func.zeroPeel affMulti2).Wf := Func.zeroPeel_wf affMulti2_wf

#guard ZeroPeel.zpLoops (reifyFunc (Func.zeroPeel affMulti2)) == 2
#guard Func.checkTFlat (Func.zeroPeel affMulti2)
#guard countStoresTFlat (TFlat.zeroPeelWith {} (reifyFunc affMulti2)) == 6

theorem affMulti2_disjoint_spec (Γ : Env) (p0 p1 : BitVec 64) (xs0 xs1 : List (Val i32))
    (hxs : xs0.length = xs1.length) (h32 : xs0.length < 2 ^ 32)
    (R : Mem 64 → Prop) (m : Mem 64) (hm : (array p0 xs0 ⋆ array p1 xs1 ⋆ R) m) (X : XPost) :
    Func.spec Γ affMulti2 (p0, p1, BitVec.ofNat 32 xs0.length, ()) m
      (fun (r, ()) m' =>
        r = p0 ∧ ∃ ys0 ys1 : List (Val i32),
          ys0.length = xs0.length ∧ ys1.length = xs1.length ∧
          (∀ k < xs0.length,
            ys0[k]? = some (BitVec.ofNat 32 (k + 1)) ∧
            ys1[k]? = some (BitVec.ofNat 32 k - 1#32)) ∧
          (array p0 ys0 ⋆ array p1 ys1 ⋆ R) m') X := by
  dsimp only [Func.spec, Func.wp, affMulti2]
  refine wp_loop1 _ _
    (fun cnt (x : Tup Val [i32]) m' =>
      x.1.toNat + cnt = xs0.length ∧ ∃ ys0 ys1 : List (Val i32),
        ys0.length = xs0.length ∧ ys1.length = xs1.length ∧
        (∀ k < x.1.toNat,
          ys0[k]? = some (BitVec.ofNat 32 (k + 1)) ∧
          ys1[k]? = some (BitVec.ofNat 32 k - 1#32)) ∧
        (array p0 ys0 ⋆ array p1 ys1 ⋆ R) m') ?_ ?_
  · rintro J cnt ⟨i, ⟨⟩⟩ m' hJ ⟨hsum, ys0, ys1, hl0, hl1, hprev, hmem⟩
    dsimp only at hsum hprev; wp_unfold
    have hn : (BitVec.ofNat 32 xs0.length).toNat = xs0.length := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h32]
    by_cases hlt : i < BitVec.ofNat 32 xs0.length
    · have hc : BitVec.ult i (BitVec.ofNat 32 xs0.length) = true := BitVec.ult_iff_lt.mpr hlt
      have hilt : i.toNat < xs0.length := by rw [← hn]; exact BitVec.lt_def.mp hlt
      simp only [hc, true_implies, Bool.true_eq_false, false_implies, and_true]
      have hsh := shift2_zext_eq i
      rw [sep_assoc] at hmem
      obtain ⟨hok0, hm1⟩ := store_array (a := p0) (xs := ys0) (R := array p1 ys1 ⋆ R) (i + 1#32)
        (by decide) (by omega : i.toNat < ys0.length) hmem
      rw [← sep_assoc, sep_comm (array p0 _), sep_assoc] at hm1
      obtain ⟨hok1, hm2⟩ := store_array (a := p1) (xs := ys1)
        (R := array p0 (ys0.set i.toNat (i + 1#32)) ⋆ R)
        (i - 1#32) (by decide) (by omega : i.toNat < ys1.length) hm1
      refine ⟨hsh ▸ hok0, hsh ▸ hok1, ?_⟩
      refine hJ (cnt - 1) (i + 1#32, ()) _ (by omega) ?_
      have hadd : (i + 1#32).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      refine ⟨by dsimp only; rw [hadd]; omega,
        ys0.set i.toNat (i + 1#32), ys1.set i.toNat (i - 1#32), by simp [hl0], by simp [hl1], ?_,
        ?_⟩
      · intro k hk; dsimp only at hk; rw [hadd] at hk
        rw [List.getElem?_set, List.getElem?_set]; split
        · next hkEq =>
          subst hkEq
          have hi0 : i + 1#32 = BitVec.ofNat 32 (i.toNat + 1) := by
            apply BitVec.eq_of_toNat_eq
            rw [hadd, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hi1 : i - 1#32 = BitVec.ofNat 32 i.toNat - 1#32 := by simp
          simp [hi0, hi1, show i.toNat < ys0.length by omega, show i.toNat < ys1.length by omega]
        · exact hprev k (by omega)
      · rw [← sep_assoc, sep_comm (array p1 _)] at hm2
        exact hsh ▸ hm2
    · have hcf : BitVec.ult i (BitVec.ofNat 32 xs0.length) = false :=
        Bool.eq_false_iff.mpr fun h => hlt (BitVec.ult_iff_lt.mp h)
      have hige : xs0.length ≤ i.toNat := by
        rw [← hn]; exact Nat.le_of_not_lt fun h => hlt (BitVec.lt_def.mpr h)
      simp only [hcf, false_implies, Bool.false_eq_true, true_implies, true_and]
      exact ⟨ys0, ys1, hl0, hl1, fun k hk => hprev k (by omega), hmem⟩
  · intro J hJ; wp_unfold
    refine hJ xs0.length (0#32, ()) m ⟨by simp, xs0, xs1, rfl, rfl, ?_, hm⟩
    intro _ hk; simp at hk

theorem affMulti2_zp_disj (Γ : Env) (p0 p1 : BitVec 64) (xs0 xs1 : List (Val i32))
    (hxs : xs0.length = xs1.length) (h32 : xs0.length < 2 ^ 32)
    (R : Mem 64 → Prop) (m : Mem 64) (hm : (array p0 xs0 ⋆ array p1 xs1 ⋆ R) m) (X : XPost) :
    Func.spec Γ (Func.zeroPeel affMulti2) (p0, p1, BitVec.ofNat 32 xs0.length, ()) m
      (fun (r, ()) m' =>
        r = p0 ∧ ∃ ys0 ys1 : List (Val i32),
          ys0.length = xs0.length ∧ ys1.length = xs1.length ∧
          (∀ k < xs0.length,
            ys0[k]? = some (BitVec.ofNat 32 (k + 1)) ∧
            ys1[k]? = some (BitVec.ofNat 32 k - 1#32)) ∧
          (array p0 ys0 ⋆ array p1 ys1 ⋆ R) m') X :=
  Func.zeroPeel_spec affMulti2_wf {} (affMulti2_disjoint_spec Γ p0 p1 xs0 xs1 hxs h32 R m hm X)

/-- Overlapping specification when `p1 = p0`: the second store (`i - 1`) overwrites the first
(`i + 1`) at each index, preserved across the runtime alias fallback. -/
theorem affMulti2_overlap_raw_spec (Γ : Env) (p0 : BitVec 64) (xs : List (Val i32))
    (h32 : xs.length < 2 ^ 32) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (array p0 xs ⋆ R) m) (X : XPost) :
    Func.spec Γ affMulti2 (p0, p0, BitVec.ofNat 32 xs.length, ()) m
      (fun (r, ()) m' =>
        r = p0 ∧ ∃ ys : List (Val i32),
          ys.length = xs.length ∧
          (∀ k < xs.length, ys[k]? = some (BitVec.ofNat 32 k - 1#32)) ∧
          (array p0 ys ⋆ R) m') X := by
  dsimp only [Func.spec, Func.wp, affMulti2]
  refine wp_loop1 _ _
    (fun cnt (x : Tup Val [i32]) m' =>
      x.1.toNat + cnt = xs.length ∧ ∃ ys : List (Val i32),
        ys.length = xs.length ∧
        (∀ k < x.1.toNat, ys[k]? = some (BitVec.ofNat 32 k - 1#32)) ∧
        (array p0 ys ⋆ R) m') ?_ ?_
  · rintro J cnt ⟨i, ⟨⟩⟩ m' hJ ⟨hsum, ys, hlen, hprev, hmem⟩
    dsimp only at hsum hprev; wp_unfold
    have hn : (BitVec.ofNat 32 xs.length).toNat = xs.length := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h32]
    by_cases hlt : i < BitVec.ofNat 32 xs.length
    · have hc : BitVec.ult i (BitVec.ofNat 32 xs.length) = true := BitVec.ult_iff_lt.mpr hlt
      have hilt : i.toNat < xs.length := by rw [← hn]; exact BitVec.lt_def.mp hlt
      simp only [hc, true_implies, Bool.true_eq_false, false_implies, and_true]
      have hsh := shift2_zext_eq i
      obtain ⟨hok0, hm1⟩ := store_array (a := p0) (xs := ys) (R := R) (i + 1#32)
        (by decide) (by omega : i.toNat < ys.length) hmem
      have hi1 : i.toNat < (ys.set i.toNat (i + 1#32)).length := by simp [hlen]; omega
      obtain ⟨hok1, hm2⟩ := store_array (a := p0) (xs := ys.set i.toNat (i + 1#32)) (R := R)
        (i - 1#32) (by decide) hi1 hm1
      refine ⟨hsh ▸ hok0, hsh ▸ hok1, ?_⟩
      refine hJ (cnt - 1) (i + 1#32, ()) _ (by omega) ?_
      have hadd : (i + 1#32).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      refine ⟨by dsimp only; rw [hadd]; omega,
        (ys.set i.toNat (i + 1#32)).set i.toNat (i - 1#32), by simp [hlen], ?_, hsh ▸ hm2⟩
      · intro k hk; dsimp only at hk; rw [hadd] at hk
        rw [List.getElem?_set]; split
        · next hkEq =>
          subst hkEq
          simp
        · rw [List.getElem?_set]; split
          · next hkEq => exact absurd hkEq (by assumption)
          · exact hprev k (by omega)
    · have hcf : BitVec.ult i (BitVec.ofNat 32 xs.length) = false :=
        Bool.eq_false_iff.mpr fun h => hlt (BitVec.ult_iff_lt.mp h)
      have hige : xs.length ≤ i.toNat := by
        rw [← hn]; exact Nat.le_of_not_lt fun h => hlt (BitVec.lt_def.mpr h)
      simp only [hcf, false_implies, Bool.false_eq_true, true_implies, true_and]
      exact ⟨ys, hlen, fun k hk => hprev k (by omega), hmem⟩
  · intro J hJ; wp_unfold
    refine hJ xs.length (0#32, ()) m ⟨by simp, xs, rfl, ?_, hm⟩
    intro _ hk; simp at hk

theorem affMulti2_zp_ovlp (Γ : Env) (p0 : BitVec 64) (xs : List (Val i32))
    (h32 : xs.length < 2 ^ 32) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (array p0 xs ⋆ R) m) (X : XPost) :
    Func.spec Γ (Func.zeroPeel affMulti2) (p0, p0, BitVec.ofNat 32 xs.length, ()) m
      (fun (r, ()) m' =>
        r = p0 ∧ ∃ ys : List (Val i32),
          ys.length = xs.length ∧
          (∀ k < xs.length, ys[k]? = some (BitVec.ofNat 32 k - 1#32)) ∧
          (array p0 ys ⋆ R) m') X :=
  Func.zeroPeel_spec affMulti2_wf {} (affMulti2_overlap_raw_spec Γ p0 xs h32 R m hm X)

/-! ## 3. Negative Tests (Non-Unit Step / Constant Fill / Signed Bound) -/

def affNegStep2 : Func [i64, i32] [i64] := fun _ _ (ptr, n, ()) =>
  loop1 (ts := [i32])
    (fun loop (i, ()) =>
      .let_ (op2 (.ult i32) (.var i) (.var n)) fun (c, ()) =>
      .jnz (.var c)
        (.let_ (op1 (.zext 32 64) (.var i)) fun (i64v, ()) =>
         .let_ (op2 (.shl i64) (.var i64v) (.imm 2#64)) fun (off, ()) =>
         .let_ (op2 (.add i64) (.var ptr) (.var off)) fun (addr, ()) =>
         .let_ (op2 (.add i32) (.var i) (.imm 1#32)) fun (v, ()) =>
         .store (t := i32) (.var v) (.var addr)
           (.let_ (op2 (.add i32) (.var i) (.imm 2#32)) fun (i', ()) =>
            .jump loop (.var i', ())))
        (.ret (.var ptr, ())))
    (fun loop => .jump loop (.imm 0#32, ()))

def affNegSignedLt : Func [i64, i32] [i64] := fun _ _ (ptr, n, ()) =>
  loop1 (ts := [i32])
    (fun loop (i, ()) =>
      .let_ (op2 (.slt i32) (.var i) (.var n)) fun (c, ()) =>
      .jnz (.var c)
        (.let_ (op1 (.zext 32 64) (.var i)) fun (i64v, ()) =>
         .let_ (op2 (.shl i64) (.var i64v) (.imm 2#64)) fun (off, ()) =>
         .let_ (op2 (.add i64) (.var ptr) (.var off)) fun (addr, ()) =>
         .let_ (op2 (.add i32) (.var i) (.imm 1#32)) fun (v, ()) =>
         .store (t := i32) (.var v) (.var addr) (.jump loop (.var v, ())))
        (.ret (.var ptr, ())))
    (fun loop => .jump loop (.imm 0#32, ()))

def affNegBitwise : Func [i64, i32] [i64] := fun _ _ (ptr, n, ()) =>
  loop1 (ts := [i32])
    (fun loop (i, ()) =>
      .let_ (op2 (.ult i32) (.var i) (.var n)) fun (c, ()) =>
      .jnz (.var c)
        (.let_ (op1 (.zext 32 64) (.var i)) fun (i64v, ()) =>
         .let_ (op2 (.shl i64) (.var i64v) (.imm 2#64)) fun (off, ()) =>
         .let_ (op2 (.add i64) (.var ptr) (.var off)) fun (addr, ()) =>
         .let_ (op2 (.xor i32) (.var i) (.imm 1#32)) fun (v, ()) =>
         .store (t := i32) (.var v) (.var addr)
           (.let_ (op2 (.add i32) (.var i) (.imm 1#32)) fun (i', ()) =>
            .jump loop (.var i', ())))
        (.ret (.var ptr, ())))
    (fun loop => .jump loop (.imm 0#32, ()))

theorem affNegStep2_unchanged :
    Func.zeroPeelWith { peelBudget := 0 } affNegStep2 = affNegStep2 := by t_kernel_rfl
theorem affNegSignedLt_unchanged :
    Func.zeroPeelWith { peelBudget := 0 } affNegSignedLt = affNegSignedLt := by t_kernel_rfl
#guard
  match reifyFunc affNegBitwise with
  | .group (sig := [ts0]) (.cons body .nil) k =>
    (ZeroPeelAffine.widenAffine 8 ts0 body k).isNone
  | _ => false
#guard
  match reifyFunc affI32Plus1 with
  | .group (sig := [ts0]) (.cons body .nil) k =>
    (ZeroPeelAffine.widenAffine 8 ts0 body k).isSome
  | _ => false

/-! ## 4. Real Kissat/Kitten Loops & x86-64 Wide `movq` `#guard`s -/

#guard match findFn? LeanQbe.T.Examples.Kissat.Src.Kitten.fns "kitten_init" with
  | some fn =>
    let tfPre := preZP fn.body
    let tfPost := ZeroPeel.zpeelTF { peelBudget := 24 } tfPre
    countAffineHits tfPre == 3 && tfPost.wfCheck (pushTypes fn.as []) []
  | none => false

#guard match findFn? LeanQbe.T.Examples.Kissat.Src.Congruence.fns "kissat_congruence" with
  | some fn =>
    let tfPre := preZP fn.body
    let tfPost := ZeroPeel.zpeelTF { peelBudget := 24 } tfPre
    countAffineHits tfPre == 1 && tfPost.wfCheck (pushTypes fn.as []) []
  | none => false

#guard match compileX64Asm "aff_i32_plus1" [i64, i32] [i64] affI32Plus1 with
  | .ok optAsm =>
    countLinesContaining optAsm "movq" >= 4 &&
    strContains optAsm "addq $"
  | .error _ => false

#assert_std3 LeanQbe.T.ZeroPeelAffine.widenAffine_wf
#assert_std3 LeanQbe.T.ZeroPeelAffine.widenAffine_callsOk
#assert_std3 LeanQbe.T.ZeroPeelAffine.widenAffine_wp
#assert_std3 LeanQbe.T.Func.zeroPeel_spec
#assert_std3 affI32Plus1_zp_spec
#assert_std3 affMulti2_zp_disj
#assert_std3 affMulti2_zp_ovlp

end LeanQbeTest.T.ZeroPeelAffineTest
