/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.FmpzPoly
public import LeanQbe.T.Examples.Flint.Spec.FmpzPolyFull
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyMath
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyAlgMath
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyCore
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyRing
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyMulInf
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyDiv
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyGcdHelpers
public import LeanQbe.T.Examples.Flint.Proofs.BigNumOom
public import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc WP Proof for FLINT `fmpz_poly_gcd_modular` (`Flint/Proofs/FmpzPolyGcd.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for function `26` (`fmpz_poly_gcd_modular`), re-exporting `FmpzPolyGcdHelpers`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.FmpzPoly
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

/-! ## 1. Local Miller-Pattern Helpers (`alloc8` & `reduce_uv`) -/

private theorem wp_join_vars5 {Γ : Env} {rs : List Ty} {t1 t2 t3 t4 t5 : Ty} {Q : Post rs}
    {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [[t1, t2, t3, t4, t5]] → Blocks Val Cont rs [[t1, t2, t3, t4, t5]]}
    {entry : Tup Cont [[t1, t2, t3, t4, t5]] → Expr Val Cont rs}
    (Inv : Val t1 → Val t2 → Val t3 → Val t4 → Val t5 → Mem 64 → Prop)
    (hbody : ∀ (J : Cont [t1, t2, t3, t4, t5]) (x1 : Val t1) (x2 : Val t2) (x3 : Val t3)
      (x4 : Val t4) (x5 : Val t5) (ml : Mem 64), Inv x1 x2 x3 x4 x5 ml →
      wp Γ Q X ((bodies (J, ())).get Member.here (x1, x2, x3, x4, x5, ())) ml)
    (hentry : ∀ (J : Cont [t1, t2, t3, t4, t5]),
      (∀ x1 x2 x3 x4 x5 ml, Inv x1 x2 x3 x4 x5 ml → J (x1, x2, x3, x4, x5, ()) ml) →
      wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (Expr.group (sig := [[t1, t2, t3, t4, t5]]) bodies entry) m :=
  wp_join_group (fun xs ml => Inv xs.1 xs.2.1 xs.2.2.1 xs.2.2.2.1 xs.2.2.2.2.1 ml)
    (fun J xs ml h => hbody J xs.1 xs.2.1 xs.2.2.1 xs.2.2.2.1 xs.2.2.2.2.1 ml h)
    (fun J hJ => hentry J (fun x1 x2 x3 x4 x5 ml h => hJ (x1, x2, x3, x4, x5, ()) ml h))

private abbrev gcdModAlloc8Expr (arena savedTop lu lv : BitVec 64)
    (onDone : Tup Val [i64] → Tup Val [i64] → Tup Val [i64] → Tup Val [i64] →
      Tup Val [i64] → Tup Val [i64] → Tup Val [i64] → Tup Val [i64] → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  .let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var lu, Arg.imm 8, ()) } fun s1 =>
  .call (as := [i64, i64]) (bs := [i64]) "fmpz_poly_arena_alloc"
    (Arg.var arena, Arg.var s1.1, ()) fun p1 =>
  .let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var lv, Arg.imm 8, ()) } fun s2 =>
  .call (as := [i64, i64]) (bs := [i64]) "fmpz_poly_arena_alloc"
    (Arg.var arena, Arg.var s2.1, ()) fun p2 =>
  .let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var lv, Arg.imm 8, ()) } fun s3 =>
  .call (as := [i64, i64]) (bs := [i64]) "fmpz_poly_arena_alloc"
    (Arg.var arena, Arg.var s3.1, ()) fun p3 =>
  .call (as := [i64, i64]) (bs := [i64]) "fmpz_poly_arena_alloc"
    (Arg.var arena, Arg.imm 8, ()) fun p4 =>
  .call (as := [i64, i64]) (bs := [i64]) "fmpz_poly_arena_alloc"
    (Arg.var arena, Arg.imm 24, ()) fun p5 =>
  .call (as := [i64, i64]) (bs := [i64]) "fmpz_poly_arena_alloc"
    (Arg.var arena, Arg.imm 24, ()) fun p6 =>
  .let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var lv, Arg.imm 8, ()) } fun s7 =>
  .call (as := [i64, i64]) (bs := [i64]) "fmpz_poly_arena_alloc"
    (Arg.var arena, Arg.var s7.1, ()) fun p7 =>
  .let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var lu, Arg.imm 8, ()) } fun s8 =>
  .call (as := [i64, i64]) (bs := [i64]) "fmpz_poly_arena_alloc"
    (Arg.var arena, Arg.var s8.1, ()) fun p8 =>
  .group (sig := [[]]) (fun _ => .cons (fun _ =>
    .let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var arena, Arg.imm 8, ()) }
      fun pa =>
    .store (Arg.var (t := i64) savedTop) (Arg.var pa.1) (.ret (Arg.imm 0, ()))) .nil) fun jNull =>
  .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
          args := (Arg.var p1.1, Arg.imm 0, ()) } fun c1 =>
  .jnz (Arg.var c1.1) (.jump jNull.1 ())
  (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
           args := (Arg.var p2.1, Arg.imm 0, ()) } fun c2 =>
   .jnz (Arg.var c2.1) (.jump jNull.1 ())
   (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
            args := (Arg.var p3.1, Arg.imm 0, ()) } fun c3 =>
    .jnz (Arg.var c3.1) (.jump jNull.1 ())
    (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
             args := (Arg.var p4.1, Arg.imm 0, ()) } fun c4 =>
     .jnz (Arg.var c4.1) (.jump jNull.1 ())
     (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
              args := (Arg.var p5.1, Arg.imm 0, ()) } fun c5 =>
      .jnz (Arg.var c5.1) (.jump jNull.1 ())
      (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
               args := (Arg.var p6.1, Arg.imm 0, ()) } fun c6 =>
       .jnz (Arg.var c6.1) (.jump jNull.1 ())
       (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                args := (Arg.var p7.1, Arg.imm 0, ()) } fun c7 =>
        .jnz (Arg.var c7.1) (.jump jNull.1 ())
        (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                 args := (Arg.var p8.1, Arg.imm 0, ()) } fun c8 =>
         .jnz (Arg.var c8.1) (.jump jNull.1 ())
         (.store (Arg.var (t := i64) p7.1) (Arg.var p5.1)
          (.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var p5.1, Arg.imm 16, ()) } fun q1 =>
           .store (Arg.var (t := i64) lv) (Arg.var q1.1)
           (.let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var p5.1, Arg.imm 8, ()) } fun q2 =>
            .store (Arg.imm (t := i64) 0) (Arg.var q2.1)
            (.store (Arg.var (t := i64) p8.1) (Arg.var p6.1)
             (.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var p6.1, Arg.imm 16, ()) } fun q3 =>
              .store (Arg.var (t := i64) lu) (Arg.var q3.1)
              (.let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var p6.1, Arg.imm 8, ()) } fun q4 =>
               .store (Arg.imm (t := i64) 0) (Arg.var q4.1)
               (onDone p1 p2 p3 p4 p5 p6 p7 p8))))))))))))))

private theorem alloc_mul8_eq {n : Nat} (hpos : 1 ≤ n) (hlt : n < 2 ^ 58) :
    (((if (BitVec.ofNat 64 n * 8#64).toNat = 0 then 8
      else (BitVec.ofNat 64 n * 8#64).toNat) + 7) / 8) * 8 = 8 * n := by
  have hn : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hb : (BitVec.ofNat 64 n * 8#64).toNat = 8 * n := by
    rw [BitVec.toNat_mul, hn, show (8#64 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  rw [hb]; split <;> omega

private theorem region_split_eq {a b : BitVec 64} {n1 n2 : Nat} {m : Mem 64}
    (hb : b = a + BitVec.ofNat 64 n1) (hfit : n1 + n2 ≤ 2 ^ 64) (h : region a (n1 + n2) m) :
    (region a n1 ⋆ region b n2) m := by
  rw [hb]; rwa [region_split hfit] at h

private theorem arena_alloc_step_merge {arenaPtr : BitVec 64} {ar0 arCur : ArenaState}
    {dCur : BitVec 64 → Prop} {R : Mem 64 → Prop} {bytes ptr : BitVec 64} {m : Mem 64}
    (hInv : ArenaFrameInv ar0 arCur dCur)
    (hRes :
      let req := if bytes.toNat = 0 then 8 else bytes.toNat
      let al := ((req + 7) / 8) * 8
      (ptr = 0#64 ∧ (FlintArenaAt arenaPtr arCur ⋆ (MemDom dCur ⋆ R)) m) ∨
      (ptr = arCur.bufPtr + BitVec.ofNat 64 arCur.top ∧ ptr ≠ 0#64 ∧ al ≤ arCur.cap - arCur.top ∧
       (arCur.bump al).Wf ∧ arCur.Extends (arCur.bump al) ∧
       (FlintArenaAt arenaPtr (arCur.bump al) ⋆ region ptr al ⋆ (MemDom dCur ⋆ R)) m)) :
    let req := if bytes.toNat = 0 then 8 else bytes.toNat
    let al := ((req + 7) / 8) * 8
    let dStep : BitVec 64 → Prop := if ptr = 0#64 then fun _ => False else inRange ptr al
    let arNext := if ptr = 0#64 then arCur else arCur.bump al
    ArenaFrameInv ar0 arNext (fun k => dCur k ∨ dStep k) ∧
    (FlintArenaAt arenaPtr arNext ⋆ (MemDom (fun k => dCur k ∨ dStep k) ⋆ R)) m ∧
    (ptr ≠ 0#64 → (FlintArenaAt arenaPtr arNext ⋆ MemDom dCur ⋆ region ptr al ⋆ R) m) := by
  have hRes' :
      let req := if bytes.toNat = 0 then 8 else bytes.toNat
      let al := ((req + 7) / 8) * 8
      (ptr = 0#64 ∧ (FlintArenaAt arenaPtr arCur ⋆ MemDom dCur ⋆ R) m) ∨
      (ptr = arCur.bufPtr + BitVec.ofNat 64 arCur.top ∧ ptr ≠ 0#64 ∧ al ≤ arCur.cap - arCur.top ∧
       (arCur.bump al).Wf ∧ arCur.Extends (arCur.bump al) ∧
       (FlintArenaAt arenaPtr (arCur.bump al) ⋆ region ptr al ⋆ MemDom dCur ⋆ R) m) := by
    rcases hRes with ⟨rfl, h⟩ | ⟨e1, e2, e3, e4, e5, h⟩
    · exact Or.inl ⟨rfl, by framecalc using h⟩
    · exact Or.inr ⟨e1, e2, e3, e4, e5, by framecalc using h⟩
  obtain ⟨hI, hm⟩ := arena_alloc_track hInv hRes'
  refine ⟨hI, ?_, ?_⟩
  · have hmM := memDom_merge (by framecalc using hm : (MemDom dCur ⋆ MemDom _ ⋆ _) m)
    framecalc using hmM
  · intro hne
    rcases hRes' with ⟨rfl, _⟩ | ⟨_, _, _, _, _, h⟩
    · exact absurd rfl hne
    · simp only [hne, ↓reduceIte]; framecalc using h

private theorem gcd_mod_alloc8_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    {arena : BitVec 64} {ar : ArenaState} {lu lv : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    {onDone : Tup Val [i64] → Tup Val [i64] → Tup Val [i64] → Tup Val [i64] →
      Tup Val [i64] → Tup Val [i64] → Tup Val [i64] → Tup Val [i64] → Expr Val Cont [i64]}
    (harWf : ar.Wf) (hlv : 1 ≤ lv) (huv : lv ≤ lu) (hlu : lu < 2 ^ 58)
    (hm : (FlintArenaAt arena ar ⋆ R) m)
    (hFail : ∀ m' : Mem 64, (FlintArenaAt arena ar ⋆ R) m' → Q (0#64, ()) m')
    (hOk : ∀ (up vp crt remSlot cand qchk cbuf qbuf : BitVec 64) (ar8 : ArenaState)
      (upWs vpWs crtWs : List (BitVec 64)) (remV : BitVec 64) (m8 : Mem 64),
      remSlot ≠ 0#64 → upWs.length = lu → vpWs.length = lv → crtWs.length = lv →
      let dCand : BitVec 64 → Prop := fun k => inRange cand 24 k ∨ inRange cbuf (8 * lv) k
      let dQchk : BitVec 64 → Prop := fun k => inRange qchk 24 k ∨ inRange qbuf (8 * lu) k
      ArenaFrameInv ar ar8 (fun k => inRange up (8 * lu) k ∨ inRange vp (8 * lv) k ∨
        inRange crt (8 * lv) k ∨ inRange remSlot 8 k ∨ dCand k ∨ dQchk k) →
      (FlintArenaAt arena ar8 ⋆ array64 up upWs ⋆ array64 vp vpWs ⋆ array64 crt crtWs ⋆
       cell64 remSlot remV ⋆ WithDom (FmpzPolySlotCap cand lv) dCand ⋆
       WithDom (FmpzPolySlotCap qchk lu) dQchk ⋆ MemDom ar.retired ⋆ R) m8 →
      wp Γ Q X (onDone (up, ()) (vp, ()) (crt, ()) (remSlot, ()) (cand, ()) (qchk, ())
        (cbuf, ()) (qbuf, ())) m8) :
    wp Γ Q X (gcdModAlloc8Expr arena (BitVec.ofNat 64 ar.top) (BitVec.ofNat 64 lu)
      (BitVec.ofNat 64 lv) onDone) m := by
  have hmFrm := arena_enter_frame (arenaPtr := arena) (ar := ar) hm
  have hm0 : (FlintArenaAt arena ar.clearRetired ⋆ MemDom (fun _ => False) ⋆
      (MemDom ar.retired ⋆ R)) m := by rw [memDom_empty]; framecalc using hmFrm
  have hI0 := arenaFrameInv_init harWf
  unfold gcdModAlloc8Expr
  refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨ar.clearRetired, MemDom (fun _ => False) ⋆ (MemDom ar.retired ⋆ R), hI0.1,
    by framecalc using hm0, ?_⟩
  dsimp only; intro up m1 hR1
  obtain ⟨hI1, hm1, _⟩ := arena_alloc_step_merge (arenaPtr := arena) (ar0 := ar) hI0 hR1
  refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨_, _, hI1.1, hm1, ?_⟩
  dsimp only; intro vp m2 hR2
  obtain ⟨hI2, hm2, _⟩ := arena_alloc_step_merge (arenaPtr := arena) (ar0 := ar) hI1 hR2
  refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨_, _, hI2.1, hm2, ?_⟩
  dsimp only; intro crt m3 hR3
  obtain ⟨hI3, hm3, _⟩ := arena_alloc_step_merge (arenaPtr := arena) (ar0 := ar) hI2 hR3
  refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨_, _, hI3.1, hm3, ?_⟩
  dsimp only; intro remSlot m4 hR4
  obtain ⟨hI4, hm4, _⟩ := arena_alloc_step_merge (arenaPtr := arena) (ar0 := ar) hI3 hR4
  refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨_, _, hI4.1, hm4, ?_⟩
  dsimp only; intro cand m5 hR5
  obtain ⟨hI5, hm5, _⟩ := arena_alloc_step_merge (arenaPtr := arena) (ar0 := ar) hI4 hR5
  refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨_, _, hI5.1, hm5, ?_⟩
  dsimp only; intro qchk m6 hR6
  obtain ⟨hI6, hm6, _⟩ := arena_alloc_step_merge (arenaPtr := arena) (ar0 := ar) hI5 hR6
  refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨_, _, hI6.1, hm6, ?_⟩
  dsimp only; intro cbuf m7 hR7
  obtain ⟨hI7, hm7, _⟩ := arena_alloc_step_merge (arenaPtr := arena) (ar0 := ar) hI6 hR7
  refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨_, _, hI7.1, hm7, ?_⟩
  dsimp only; intro qbuf m8 hR8
  obtain ⟨hI8, hm8, _⟩ := arena_alloc_step_merge (arenaPtr := arena) (ar0 := ar) hI7 hR8
  refine wp_join0_same True ?_ ?_
  · intro _ _; dsimp only [Blocks.get_here]
    obtain ⟨hst, hmRel⟩ := arena_release_of_inv (arenaPtr := arena) (m := m8) hI8
      (by framecalc using hm8 : (FlintArenaAt arena _ ⋆ MemDom _ ⋆ MemDom ar.retired ⋆ R) m8)
    wp_unfold; exact ⟨hst, hFail _ hmRel⟩
  · intro jNull hjNull
    fbranch h1 h1n; · exact hjNull trivial
    fbranch h2 h2n; · exact hjNull trivial
    fbranch h3 h3n; · exact hjNull trivial
    fbranch h4 h4n; · exact hjNull trivial
    fbranch h5 h5n; · exact hjNull trivial
    fbranch h6 h6n; · exact hjNull trivial
    fbranch h7 h7n; · exact hjNull trivial
    fbranch h8 h8n; · exact hjNull trivial
    have hne1 : up ≠ 0#64 := h1n; have hne2 : vp ≠ 0#64 := h2n
    have hne3 : crt ≠ 0#64 := h3n; have hne4 : remSlot ≠ 0#64 := h4n
    have hne5 : cand ≠ 0#64 := h5n; have hne6 : qchk ≠ 0#64 := h6n
    have hne7 : cbuf ≠ 0#64 := h7n; have hne8 : qbuf ≠ 0#64 := h8n
    have halU := alloc_mul8_eq (by omega) hlu
    have halV := alloc_mul8_eq hlv (by omega)
    have h8eq : (((if (8#64 : BitVec 64).toNat = 0 then 8 else (8#64 : BitVec 64).toNat) + 7) / 8) *
      8 = 8 := by decide
    have h24eq : (((if (24#64 : BitVec 64).toNat = 0 then 8 else (24#64 : BitVec 64).toNat) + 7) /
      8) * 8 = 24 := by decide
    -- Extract the 8 pointer equalities from `hR1..hR8` and split the contiguous bump slab
    have hP1 := hR1.resolve_left (fun h => hne1 h.1)
    have hP2 := hR2.resolve_left (fun h => hne2 h.1)
    have hP3 := hR3.resolve_left (fun h => hne3 h.1)
    have hP4 := hR4.resolve_left (fun h => hne4 h.1)
    have hP5 := hR5.resolve_left (fun h => hne5 h.1)
    have hP6 := hR6.resolve_left (fun h => hne6 h.1)
    have hP7 := hR7.resolve_left (fun h => hne7 h.1)
    have hP8 := hR8.resolve_left (fun h => hne8 h.1)
    dsimp only [Arg.val, lift2] at hP1 hP2 hP3 hP4 hP5 hP6 hP7 hP8 hI8 hm8
    simp only [show (8 : BitVec 64) = 8#64 from rfl, show (24 : BitVec 64) = 24#64 from rfl,
      halU, halV, h8eq, h24eq, hne1, hne2, hne3, hne4, hne5, hne6, hne7, hne8,
      ↓reduceIte] at hP1 hP2 hP3 hP4 hP5 hP6 hP7 hP8 hI8 hm8
    -- Convert total bump `MemDom` into a contiguous `region`, then split into the 8 exact regions
    let ar8 := ar.clearRetired.bump (8 * lu) |>.bump (8 * lv) |>.bump (8 * lv) |>.bump 8
      |>.bump 24 |>.bump 24 |>.bump (8 * lv) |>.bump (8 * lu)
    have htopEq : ar8.top - ar.top =
        8 * lu + (8 * lv + (8 * lv + (8 + (24 + (24 + (8 * lv + 8 * lu)))))) := by
      simp [ar8, ArenaState.bump, ArenaState.clearRetired]; omega
    have htotFit : 8 * lu + (8 * lv + (8 * lv + (8 + (24 + (24 + (8 * lv + 8 * lu)))))) ≤ 2 ^ 64 :=
      by omega
    have hregAll : (region (ar.bufPtr + BitVec.ofNat 64 ar.top)
        (8 * lu + (8 * lv + (8 * lv + (8 + (24 + (24 + (8 * lv + 8 * lu))))))) ⋆
        FlintArenaAt arena ar8 ⋆ MemDom ar.retired ⋆ R) m8 := by
      have hdom := sep_mono (P' := MemDom (inRange (ar.bufPtr + BitVec.ofNat 64 ar.top)
          (8 * lu + (8 * lv + (8 * lv + (8 + (24 + (24 + (8 * lv + 8 * lu)))))))))
        (fun _ h k => by have h1 := (h k).trans (hI8.2.2.2.2.2 k); rw [htopEq] at h1; exact h1)
        (by framecalc using hm8 : (MemDom _ ⋆ _) m8)
      rw [← region_eq_memDom htotFit] at hdom; framecalc using hdom
    have hupEq : up = ar.bufPtr + BitVec.ofNat 64 ar.top := hP1.1
    have hvpEq : vp = up + BitVec.ofNat 64 (8 * lu) := by
      rw [hP2.1, hupEq]; simp [ArenaState.bump, ArenaState.clearRetired, BitVec.add_assoc,
        BitVec.ofNat_add]
    have hcrtEq : crt = vp + BitVec.ofNat 64 (8 * lv) := by
      rw [hP3.1, hvpEq, hupEq]; simp [ArenaState.bump, ArenaState.clearRetired, BitVec.add_assoc,
        BitVec.ofNat_add]
    have hremEq : remSlot = crt + BitVec.ofNat 64 (8 * lv) := by
      rw [hP4.1, hcrtEq, hvpEq, hupEq]; simp [ArenaState.bump, ArenaState.clearRetired,
        BitVec.add_assoc, BitVec.ofNat_add]
    have hcandEq : cand = remSlot + BitVec.ofNat 64 8 := by
      rw [hP5.1, hremEq, hcrtEq, hvpEq, hupEq]; simp [ArenaState.bump, ArenaState.clearRetired,
        BitVec.add_assoc, BitVec.ofNat_add]
    have hqchkEq : qchk = cand + BitVec.ofNat 64 24 := by
      rw [hP6.1, hcandEq, hremEq, hcrtEq, hvpEq, hupEq]; simp [ArenaState.bump,
        ArenaState.clearRetired, BitVec.add_assoc, BitVec.ofNat_add]
    have hcbufEq : cbuf = qchk + BitVec.ofNat 64 24 := by
      rw [hP7.1, hqchkEq, hcandEq, hremEq, hcrtEq, hvpEq, hupEq]; simp [ArenaState.bump,
        ArenaState.clearRetired, BitVec.add_assoc, BitVec.ofNat_add]
    have hqbufEq : qbuf = cbuf + BitVec.ofNat 64 (8 * lv) := by
      rw [hP8.1, hcbufEq, hqchkEq, hcandEq, hremEq, hcrtEq, hvpEq, hupEq]; simp [ArenaState.bump,
        ArenaState.clearRetired, BitVec.add_assoc, BitVec.ofNat_add]
    rw [← hupEq] at hregAll
    have hs1 := sep_mono (P' := region up (8 * lu) ⋆
        region vp (8 * lv + (8 * lv + (8 + (24 + (24 + (8 * lv + 8 * lu)))))))
      (fun _ => region_split_eq hvpEq (by omega))
      (by framecalc using hregAll : (region up _ ⋆ _) m8)
    have hs2 := sep_mono (P' := region vp (8 * lv) ⋆
        region crt (8 * lv + (8 + (24 + (24 + (8 * lv + 8 * lu))))))
      (fun _ => region_split_eq hcrtEq (by omega))
      (by framecalc using hs1 : (region vp _ ⋆ _) m8)
    have hs3 := sep_mono (P' := region crt (8 * lv) ⋆
        region remSlot (8 + (24 + (24 + (8 * lv + 8 * lu)))))
      (fun _ => region_split_eq hremEq (by omega))
      (by framecalc using hs2 : (region crt _ ⋆ _) m8)
    have hs4 := sep_mono (P' := region remSlot 8 ⋆
        region cand (24 + (24 + (8 * lv + 8 * lu))))
      (fun _ => region_split_eq hcandEq (by omega))
      (by framecalc using hs3 : (region remSlot _ ⋆ _) m8)
    have hs5 := sep_mono (P' := region cand 24 ⋆ region qchk (24 + (8 * lv + 8 * lu)))
      (fun _ => region_split_eq hqchkEq (by omega))
      (by framecalc using hs4 : (region cand _ ⋆ _) m8)
    have hs6 := sep_mono (P' := region qchk 24 ⋆ region cbuf (8 * lv + 8 * lu))
      (fun _ => region_split_eq hcbufEq (by omega))
      (by framecalc using hs5 : (region qchk _ ⋆ _) m8)
    have hs7 := sep_mono (P' := region cbuf (8 * lv) ⋆ region qbuf (8 * lu))
      (fun _ => region_split_eq hqbufEq (by omega))
      (by framecalc using hs6 : (region cbuf _ ⋆ _) m8)
    obtain ⟨upWs, vpWs, crtWs, cWs, qWs, remV, c0, c1, c2, q0, q1, q2, hlu1, hlv1, hlv2, hlv3,
      hlu2, hflat8⟩ := gcd_mod_unpack8_m hlu (by omega) (by framecalc using hs7 :
        (region up (8 * lu) ⋆ region vp (8 * lv) ⋆ region crt (8 * lv) ⋆ region remSlot 8 ⋆
         region cand 24 ⋆ region qchk 24 ⋆ region cbuf (8 * lv) ⋆ region qbuf (8 * lu) ⋆ _) m8)
    -- Store `cand` and `qchk` headers
    obtain ⟨hsC1, hmC1⟩ := store_cell64 cbuf (by framecalc using hflat8 : (cell64 cand c0 ⋆ _) m8)
    obtain ⟨hsC2, hmC2⟩ := store_cell64 (BitVec.ofNat 64 lv)
      (by framecalc using hmC1 : (cell64 (cand + 16#64) c2 ⋆ _) (storeMem m8 i64 cand cbuf))
    obtain ⟨hsC3, hmC3⟩ := store_cell64 0#64 (by framecalc using hmC2 :
      (cell64 (cand + 8#64) c1 ⋆ _)
        (storeMem (storeMem m8 i64 cand cbuf) i64 (cand + 16#64) (BitVec.ofNat 64 lv)))
    obtain ⟨hsQ1, hmQ1⟩ := store_cell64 qbuf (by framecalc using hmC3 : (cell64 qchk q0 ⋆ _)
      (storeMem (storeMem (storeMem m8 i64 cand cbuf) i64 (cand + 16#64) (BitVec.ofNat 64 lv))
        i64 (cand + 8#64) 0#64))
    obtain ⟨hsQ2, hmQ2⟩ := store_cell64 (BitVec.ofNat 64 lu) (by framecalc using hmQ1 :
      (cell64 (qchk + 16#64) q2 ⋆ _)
        (storeMem (storeMem (storeMem (storeMem m8 i64 cand cbuf) i64 (cand + 16#64)
          (BitVec.ofNat 64 lv)) i64 (cand + 8#64) 0#64) i64 qchk qbuf))
    obtain ⟨hsQ3, hmQ3⟩ := store_cell64 0#64 (by framecalc using hmQ2 :
      (cell64 (qchk + 8#64) q1 ⋆ _)
        (storeMem (storeMem (storeMem (storeMem (storeMem m8 i64 cand cbuf) i64 (cand + 16#64)
          (BitVec.ofNat 64 lv)) i64 (cand + 8#64) 0#64) i64 qchk qbuf) i64 (qchk + 16#64)
          (BitVec.ofNat 64 lu)))
    have hpCand := gcd_mod_pack_slot_withDom (m := storeMem (storeMem (storeMem (storeMem
      (storeMem (storeMem m8 i64 cand cbuf) i64 (cand + 16#64) (BitVec.ofNat 64 lv))
      i64 (cand + 8#64) 0#64) i64 qchk qbuf) i64 (qchk + 16#64) (BitVec.ofNat 64 lu))
      i64 (qchk + 8#64) 0#64) hlv3 (by omega) (by framecalc using hmQ3 :
      (cell64 cand cbuf ⋆ cell64 (cand + 8#64) 0#64 ⋆
       cell64 (cand + 16#64) (BitVec.ofNat 64 lv) ⋆ array64 cbuf cWs ⋆ _) _)
    have hpQchk := gcd_mod_pack_slot_withDom (m := storeMem (storeMem (storeMem (storeMem
      (storeMem (storeMem m8 i64 cand cbuf) i64 (cand + 16#64) (BitVec.ofNat 64 lv))
      i64 (cand + 8#64) 0#64) i64 qchk qbuf) i64 (qchk + 16#64) (BitVec.ofNat 64 lu))
      i64 (qchk + 8#64) 0#64) hlu2 hlu (by framecalc using hpCand :
      (cell64 qchk qbuf ⋆ cell64 (qchk + 8#64) 0#64 ⋆
       cell64 (qchk + 16#64) (BitVec.ofNat 64 lu) ⋆ array64 qbuf qWs ⋆ _) _)
    have hInv8 : ArenaFrameInv ar ar8 (fun k => inRange up (8 * lu) k ∨ inRange vp (8 * lv) k ∨
        inRange crt (8 * lv) k ∨ inRange remSlot 8 k ∨
        (inRange cand 24 k ∨ inRange cbuf (8 * lv) k) ∨
        (inRange qchk 24 k ∨ inRange qbuf (8 * lu) k)) := by
      refine ⟨hI8.1, hI8.2.1, hI8.2.2.1, hI8.2.2.2.1, hI8.2.2.2.2.1, fun k => ?_⟩
      have h := hI8.2.2.2.2.2 k; grind
    refine ⟨hsC1, hsC2, hsC3, hsQ1, hsQ2, hsQ3, ?_⟩; dsimp only [Arg.val, lift2]
    exact hOk up vp crt remSlot cand qchk cbuf qbuf ar8 upWs vpWs crtWs remV _ hne4 hlu1 hlv1 hlv2
      hInv8 (by framecalc using hpQchk)

private abbrev gcdModReduceUVExpr (pool remSlot u v up vp lu lv p pBi : BitVec 64)
    (onDone : Tup Val [i64, i64] → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .group (sig := [[i64, i64]]) (fun _ => .cons (fun pr1 =>
    .group (sig := [[i64, i64]]) (fun _ => .cons onDone .nil) fun jAfter2 =>
    .group (sig := [[i64]]) (fun jLoop2 => .cons (fun pi =>
      .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
              args := (Arg.var pi.1, Arg.var lv, ()) } fun plt =>
      .jnz (Arg.var plt.1)
        (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                 args := (Arg.var pr1.1, Arg.imm 0, ()) } fun pok =>
         .jnz (Arg.var pok.1)
           (.load i64 (Arg.var v) fun ldV =>
            .let_ { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var pi.1, Arg.imm 8, ()) } fun q1 =>
            .let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var ldV, Arg.var q1.1, ()) } fun q2 =>
            .load i64 (Arg.var q2.1) fun ldVi =>
            .call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "fmpz_poly_bi_mod_p"
              (Arg.var pool, Arg.var remSlot, Arg.var ldVi, Arg.var p, Arg.var pBi, ()) fun pr =>
            .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                    args := (Arg.var pr.1, Arg.var p, ()) } fun poom =>
            .jnz (Arg.var poom.1)
              (.jump jAfter2.1 (Arg.imm 0, Arg.var pi.1, ()))
              (.let_ { sig := [i64, i64], code := OpCode.mul i64,
                       args := (Arg.var pi.1, Arg.imm 8, ()) } fun q3 =>
               .let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var vp, Arg.var q3.1, ()) } fun q4 =>
               .store (Arg.var (t := i64) pr.1) (Arg.var q4.1)
                 (.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var pi.1, Arg.imm 1, ()) } fun pN =>
                  .jump jLoop2.1 (Arg.var pN.1, ()))))
           (.jump jAfter2.1 (Arg.var pr1.1, Arg.var pi.1, ())))
        (.jump jAfter2.1 (Arg.var pr1.1, Arg.var pi.1, ()))) .nil) fun jLoop2 =>
      .jump jLoop2.1 (Arg.imm 0, ())) .nil) fun jAfter1 =>
  .group (sig := [[i64]]) (fun jLoop1 => .cons (fun pi =>
    .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
            args := (Arg.var pi.1, Arg.var lu, ()) } fun plt =>
    .jnz (Arg.var plt.1)
      (.load i64 (Arg.var u) fun ldU =>
       .let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var pi.1, Arg.imm 8, ()) }
        fun q1 =>
       .let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var ldU, Arg.var q1.1, ()) } fun q2 =>
       .load i64 (Arg.var q2.1) fun ldUi =>
       .call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "fmpz_poly_bi_mod_p"
         (Arg.var pool, Arg.var remSlot, Arg.var ldUi, Arg.var p, Arg.var pBi, ()) fun pr =>
       .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
               args := (Arg.var pr.1, Arg.var p, ()) } fun poom =>
       .jnz (Arg.var poom.1)
         (.jump jAfter1.1 (Arg.imm 0, Arg.var pi.1, ()))
         (.let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var pi.1, Arg.imm 8, ()) } fun q3 =>
          .let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var up, Arg.var q3.1, ()) } fun q4 =>
          .store (Arg.var (t := i64) pr.1) (Arg.var q4.1)
            (.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var pi.1, Arg.imm 1, ()) } fun pN =>
             .jump jLoop1.1 (Arg.var pN.1, ()))))
      (.jump jAfter1.1 (Arg.imm 1, Arg.var pi.1, ()))) .nil) fun jLoop1 =>
    .jump jLoop1.1 (Arg.imm 0, ())

private theorem gcd_mod_reduce_uv_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hModP : Γ.Has "fmpz_poly_bi_mod_p" fmpzPolyBiModPSpec)
    {pool remSlot u v up vp p pBi remV0 : BitVec 64} {st0 : PoolState} {U V : FmpzPoly}
    {allocU allocV : Nat} {dU dV : BitVec 64 → Prop} {upWs vpWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m0 : Mem 64} {onDone : Tup Val [i64, i64] → Expr Val Cont [i64]}
    (hwf0 : st0.Wf) (hremNe : remSlot ≠ 0#64) (hp1 : 1 < p.toNat) (hp31 : p.toNat < 2 ^ 31)
    (hpBi : BigInt.Denotes st0 pBi (p.toNat : Int))
    (hupLen : upWs.length = U.length) (hvpLen : vpWs.length = V.length)
    (hUlt : U.length < 2 ^ 58) (hVlt : V.length < 2 ^ 58)
    (hm0 : (BiPool.At pool st0 ⋆ cell64 remSlot remV0 ⋆ array64 up upWs ⋆ array64 vp vpWs ⋆
      WithDom (FmpzPolyAtCap st0 u U allocU) dU ⋆ WithDom (FmpzPolyAtCap st0 v V allocV) dV ⋆
      R) m0)
    (hCont : ∀ (redOk iOut remVF : BitVec 64) (stF : PoolState) (upWs' vpWs' : List (BitVec 64))
      (mF : Mem 64), stF.Wf → st0.Extends stF → upWs'.length = U.length → vpWs'.length = V.length →
      (redOk ≠ 0#64 →
        (∀ w ∈ upWs', w.toNat < p.toNat) ∧ (∀ w ∈ vpWs', w.toNat < p.toNat) ∧
        (upWs'.map fun w => (w.toNat : Int)) = (U.map fun c => c.emod (p.toNat : Int)) ∧
        (vpWs'.map fun w => (w.toNat : Int)) = (V.map fun c => c.emod (p.toNat : Int))) →
      (BiPool.At pool stF ⋆ cell64 remSlot remVF ⋆ array64 up upWs' ⋆ array64 vp vpWs' ⋆
       WithDom (FmpzPolyAtCap stF u U allocU) dU ⋆ WithDom (FmpzPolyAtCap stF v V allocV) dV ⋆
       R) mF → wp Γ Q X (onDone (redOk, iOut, ())) mF) :
    wp Γ Q X (gcdModReduceUVExpr pool remSlot u v up vp (BitVec.ofNat 64 U.length)
      (BitVec.ofNat 64 V.length) p pBi onDone) m0 := by
  have hUNat : (BitVec.ofNat 64 U.length).toNat = U.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hVNat : (BitVec.ofNat 64 V.length).toNat = V.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold gcdModReduceUVExpr
  refine wp_join_vars2 (t1 := i64) (t2 := i64) (fun redOk1 _ m1 =>
    ∃ (st1 : PoolState) (remV1 : BitVec 64) (upWs1 : List (BitVec 64)),
      st1.Wf ∧ st0.Extends st1 ∧ upWs1.length = U.length ∧
      (redOk1 ≠ 0#64 → (∀ w ∈ upWs1, w.toNat < p.toNat) ∧
        (upWs1.map fun w => (w.toNat : Int)) = (U.map fun c => c.emod (p.toNat : Int))) ∧
      (BiPool.At pool st1 ⋆ cell64 remSlot remV1 ⋆ array64 up upWs1 ⋆ array64 vp vpWs ⋆
       WithDom (FmpzPolyAtCap st1 u U allocU) dU ⋆ WithDom (FmpzPolyAtCap st1 v V allocV) dV ⋆
       R) m1) ?_ ?_
  · rintro _ redOk1 _ m1 ⟨st1, remV1, upWs1, hwf1, hExt01, hupL1, hUok, hm1⟩
    dsimp only [Blocks.get_here]
    refine wp_join_vars2 (t1 := i64) (t2 := i64) (fun redOk2 _ m2 =>
      ∃ (st2 : PoolState) (remV2 : BitVec 64) (vpWs2 : List (BitVec 64)),
        st2.Wf ∧ st0.Extends st2 ∧ vpWs2.length = V.length ∧
        (redOk2 ≠ 0#64 → redOk1 ≠ 0#64 ∧ (∀ w ∈ vpWs2, w.toNat < p.toNat) ∧
          (vpWs2.map fun w => (w.toNat : Int)) = (V.map fun c => c.emod (p.toNat : Int))) ∧
        (BiPool.At pool st2 ⋆ cell64 remSlot remV2 ⋆ array64 up upWs1 ⋆ array64 vp vpWs2 ⋆
         WithDom (FmpzPolyAtCap st2 u U allocU) dU ⋆ WithDom (FmpzPolyAtCap st2 v V allocV) dV ⋆
         R) m2) ?_ ?_
    · rintro _ redOk2 iOut m2 ⟨st2, remV2, vpWs2, hwf2, hExt02, hvpL2, hVok, hm2⟩
      dsimp only [Blocks.get_here]
      refine hCont redOk2 iOut remV2 st2 upWs1 vpWs2 m2 hwf2 hExt02 hupL1 hvpL2 ?_ hm2
      intro hne; obtain ⟨h1ne, hvLt, hvMap⟩ := hVok hne; obtain ⟨huLt, huMap⟩ := hUok h1ne
      exact ⟨huLt, hvLt, huMap, hvMap⟩
    · intro jA2 hjA2
      refine wp_loop_vars1 (fun i => V.length - i.toNat)
        (fun i ml => ∃ (stl : PoolState) (remVL : BitVec 64) (vpL : List (BitVec 64))
          (hile : i.toNat ≤ V.length) (hlenL : vpL.length = V.length),
          stl.Wf ∧ st0.Extends stl ∧
          (∀ k (hk : k < i.toNat), (vpL[k]'(by omega)).toNat < p.toNat ∧
            ((vpL[k]'(by omega)).toNat : Int) = (V[k]'(by omega)).emod (p.toNat : Int)) ∧
          (BiPool.At pool stl ⋆ cell64 remSlot remVL ⋆ array64 up upWs1 ⋆ array64 vp vpL ⋆
           WithDom (FmpzPolyAtCap stl u U allocU) dU ⋆ WithDom (FmpzPolyAtCap stl v V allocV) dV ⋆
           R) ml) ?_ ?_
      · rintro _ i ml hBack ⟨stl, remVL, vpL, hile, hlenL, hwfL, hExtL, hinvL, hml⟩
        dsimp only [Blocks.get_here]
        fbranch hilt hige
        · rw [hVNat] at hilt
          fbranch hok1 hbad1
          · obtain ⟨cV, hsV, _, _, hlenV, _, _, hdenV, hldCV, _, _, hallV⟩ :=
              fmpzPolyAtCap_reads (withDom_elim (by framecalc using hml :
                (WithDom (FmpzPolyAtCap stl v V allocV) dV ⋆ _) ml))
            have hldVi : loadVal ml i64 (cV + i * 8#64) = some (hsV[i.toNat]'(by omega)) := by
              rw [Ext.bv64_ptr_add_mul8]; exact hallV i.toNat (by omega)
            have hdVi := BigIntListDenotes.getElem hdenV i.toNat (by omega) hilt
            refine ⟨cV, hldCV, hsV[i.toNat]'(by omega), hldVi, ?_⟩
            refine wp_call_spec hModP ?_; dsimp only [vals, Arg.val]
            refine ⟨stl, V[i.toNat]'hilt, remVL, _, hwfL, hremNe, hp1, hp31, hdVi,
              BigInt.Denotes.mono hExtL hpBi, by framecalc using hml, ?_⟩
            dsimp only; intro r remN stN mN hwfN hExtLN hRes hmN
            have hExt0N := PoolState.Extends.trans hExtL hExtLN
            have hmN1 := withDom_mono_pred (fun _ => FmpzPolyAtCap.mono hExtLN)
              (by framecalc using hmN : (WithDom (FmpzPolyAtCap stl u U allocU) dU ⋆ _) mN)
            have hmN2 := withDom_mono_pred (fun _ => FmpzPolyAtCap.mono hExtLN)
              (by framecalc using hmN1 : (WithDom (FmpzPolyAtCap stl v V allocV) dV ⋆ _) mN)
            fbranch hoom hok
            · exact hjA2 0#64 i mN ⟨stN, remN, vpL, hwfN, hExt0N, hlenL, fun h => absurd rfl h,
                by framecalc using hmN2⟩
            · have ⟨hrLt, hrEq⟩ := hRes.resolve_left hok
              obtain ⟨hst, hmS⟩ := array64_store_idx (i := i) (v := r) (by omega)
                (by framecalc using hmN2 : (array64 vp vpL ⋆ _) mN)
              have hi1 := bv64_add1_nat hilt (by omega)
              refine ⟨hst, ?_⟩; dsimp only [Arg.val, lift2]
              refine hBack (i + 1#64) _ (by omega) ⟨stN, remN, vpL.set i.toNat r, by omega,
                by simp [hlenL], hwfN, hExt0N, ?_, by framecalc using hmS⟩
              intro k hk; rw [hi1] at hk
              by_cases hke : k = i.toNat
              · subst hke; simpa using ⟨hrLt, hrEq⟩
              · simp only [List.getElem_set_ne (Ne.symm hke)]; exact hinvL k (by omega)
          · exact hjA2 redOk1 i ml
              ⟨stl, remVL, vpL, hwfL, hExtL, hlenL, fun h => absurd hbad1 h, hml⟩
        · rw [hVNat] at hige; have hiEq : i.toNat = V.length := by omega
          refine hjA2 redOk1 i ml
            ⟨stl, remVL, vpL, hwfL, hExtL, hlenL, fun hne => ⟨hne, ?_, ?_⟩, hml⟩
          · intro w hw; obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw
            exact (hinvL k (by omega)).1
          · apply List.ext_getElem (by simp [hlenL]); intro k hk1 _
            simp only [List.getElem_map]; exact (hinvL k (by simp [hlenL] at hk1; omega)).2
      · intro j2 hj2; wp_unfold
        exact hj2 0#64 m1 ⟨st1, remV1, vpWs, Nat.zero_le _, hvpLen, hwf1, hExt01,
          fun _ h => absurd h (Nat.not_lt_zero _), hm1⟩
  · intro jA1 hjA1
    refine wp_loop_vars1 (fun i => U.length - i.toNat)
      (fun i ml => ∃ (stl : PoolState) (remVL : BitVec 64) (upL : List (BitVec 64))
        (hile : i.toNat ≤ U.length) (hlenL : upL.length = U.length),
        stl.Wf ∧ st0.Extends stl ∧
        (∀ k (hk : k < i.toNat), (upL[k]'(by omega)).toNat < p.toNat ∧
          ((upL[k]'(by omega)).toNat : Int) = (U[k]'(by omega)).emod (p.toNat : Int)) ∧
        (BiPool.At pool stl ⋆ cell64 remSlot remVL ⋆ array64 up upL ⋆ array64 vp vpWs ⋆
         WithDom (FmpzPolyAtCap stl u U allocU) dU ⋆ WithDom (FmpzPolyAtCap stl v V allocV) dV ⋆
         R) ml) ?_ ?_
    · rintro _ i ml hBack ⟨stl, remVL, upL, hile, hlenL, hwfL, hExtL, hinvL, hml⟩
      dsimp only [Blocks.get_here]
      fbranch hilt hige
      · rw [hUNat] at hilt
        obtain ⟨cU, hsU, _, _, hlenU, _, _, hdenU, hldCU, _, _, hallU⟩ :=
          fmpzPolyAtCap_reads (withDom_elim (by framecalc using hml :
            (WithDom (FmpzPolyAtCap stl u U allocU) dU ⋆ _) ml))
        have hldUi : loadVal ml i64 (cU + i * 8#64) = some (hsU[i.toNat]'(by omega)) := by
          rw [Ext.bv64_ptr_add_mul8]; exact hallU i.toNat (by omega)
        have hdUi := BigIntListDenotes.getElem hdenU i.toNat (by omega) hilt
        refine ⟨cU, hldCU, hsU[i.toNat]'(by omega), hldUi, ?_⟩
        refine wp_call_spec hModP ?_; dsimp only [vals, Arg.val]
        refine ⟨stl, U[i.toNat]'hilt, remVL, _, hwfL, hremNe, hp1, hp31, hdUi,
          BigInt.Denotes.mono hExtL hpBi, by framecalc using hml, ?_⟩
        dsimp only; intro r remN stN mN hwfN hExtLN hRes hmN
        have hExt0N := PoolState.Extends.trans hExtL hExtLN
        have hmN1 := withDom_mono_pred (fun _ => FmpzPolyAtCap.mono hExtLN)
          (by framecalc using hmN : (WithDom (FmpzPolyAtCap stl u U allocU) dU ⋆ _) mN)
        have hmN2 := withDom_mono_pred (fun _ => FmpzPolyAtCap.mono hExtLN)
          (by framecalc using hmN1 : (WithDom (FmpzPolyAtCap stl v V allocV) dV ⋆ _) mN)
        fbranch hoom hok
        · exact hjA1 0#64 i mN ⟨stN, remN, upL, hwfN, hExt0N, hlenL, fun h => absurd rfl h,
            by framecalc using hmN2⟩
        · have ⟨hrLt, hrEq⟩ := hRes.resolve_left hok
          obtain ⟨hst, hmS⟩ := array64_store_idx (i := i) (v := r) (by omega)
            (by framecalc using hmN2 : (array64 up upL ⋆ _) mN)
          have hi1 := bv64_add1_nat hilt (by omega)
          refine ⟨hst, ?_⟩; dsimp only [Arg.val, lift2]
          refine hBack (i + 1#64) _ (by omega) ⟨stN, remN, upL.set i.toNat r, by omega,
            by simp [hlenL], hwfN, hExt0N, ?_, by framecalc using hmS⟩
          intro k hk; rw [hi1] at hk
          by_cases hke : k = i.toNat
          · subst hke; simpa using ⟨hrLt, hrEq⟩
          · simp only [List.getElem_set_ne (Ne.symm hke)]; exact hinvL k (by omega)
      · rw [hUNat] at hige; have hiEq : i.toNat = U.length := by omega
        refine hjA1 1#64 i ml ⟨stl, remVL, upL, hwfL, hExtL, hlenL, fun _ => ⟨?_, ?_⟩, hml⟩
        · intro w hw; obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw
          exact (hinvL k (by omega)).1
        · apply List.ext_getElem (by simp [hlenL]); intro k hk1 _
          simp only [List.getElem_map]; exact (hinvL k (by simp [hlenL] at hk1; omega)).2
    · intro j1 hj1; wp_unfold
      exact hj1 0#64 m0 ⟨st0, remV0, upWs, Nat.zero_le _, hupLen, hwf0, PoolState.Extends.refl st0,
        fun _ h => absurd h (Nat.not_lt_zero _), hm0⟩

private abbrev gcdModAfterScaleExpr
    (ctx pool out u v up crt remSlot cand qchk modM crtLen glen p pBi primes1 iSc : BitVec 64)
    (jExit : Cont [i64, i64, i64, i64, i64]) (jPnext : Cont [i64, i64, i64, i64, i64]) :
    Expr Val Cont [i64] :=
  .group (sig := [[i64, i64, i64, i64]]) (fun _ => .cons (fun q =>
    .jump jPnext (Arg.var q.1, Arg.var q.2.1, Arg.var p, Arg.var primes1,
      Arg.var q.2.2.1, ())) .nil) fun j10 =>
  .group (sig := [[]]) (fun _ => .cons (fun _ =>
    gcdModCrtInitExpr pool up crt glen p pBi primes1 jExit j10.1) .nil) fun j11 =>
  .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
          args := (Arg.var modM, Arg.imm 3, ()) } fun cm1 =>
  .jnz (Arg.var cm1.1) (.jump j11.1 ())
  (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
           args := (Arg.var glen, Arg.var crtLen, ()) } fun clt =>
   .jnz (Arg.var clt.1) (.jump j11.1 ())
   (.group (sig := [[i64, i64, i64]]) (fun _ => .cons (fun q =>
     .jump j10.1 (Arg.var q.1, Arg.var crtLen, Arg.var q.2.1, Arg.var q.2.2.1, ())) .nil)
     fun j12 =>
    .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
            args := (Arg.var glen, Arg.var crtLen, ()) } fun ceq =>
    .jnz (Arg.var ceq.1)
      (gcdModCheckSameExpr pool remSlot up crt crtLen p pBi fun pr =>
        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                args := (Arg.var pr.2.2.1, Arg.imm 0, ()) } fun cok =>
        .jnz (Arg.var cok.1)
          (.jump jExit (Arg.var modM, Arg.var crtLen, Arg.var p, Arg.var primes1, Arg.imm 0, ()))
          (.group (sig := [[i64, i64, i64]]) (fun _ => .cons (fun q =>
            .jump j12.1 (Arg.var q.1, Arg.var q.2.1, Arg.var q.2.2.1, ())) .nil) fun j14 =>
           .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                   args := (Arg.var pr.2.1, Arg.imm 0, ()) } fun cs =>
           .jnz (Arg.var cs.1)
             (gcdModVerifyCandExpr ctx pool out u v crt cand qchk modM crtLen p pBi primes1
               jExit j14.1)
             (gcdModCrtUpdateExpr pool remSlot up crt modM crtLen p pBi primes1 jExit j14.1)))
      (.jump j12.1 (Arg.var modM, Arg.imm 0, Arg.var iSc, ()))))

set_option maxHeartbeats 600000 in
private theorem gcd_mod_after_scale_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hFromOom : Γ.Has "bi_from_i64" biFromI64OomSpec)
    (hModP : Γ.Has "fmpz_poly_bi_mod_p" fmpzPolyBiModPSpec)
    (hNpow : Γ.Has "fmpz_poly_nmod_pow" fmpzPolyNmodPowSpec)
    (hNorm : Γ.Has "fmpz_poly_normalise" fmpzPolyNormaliseCapSpec)
    (hPrim : Γ.Has "fmpz_poly_primitive_part" fmpzPolyPrimitivePartCapSpec)
    (hDivex : Γ.Has "fmpz_poly_divexact" fmpzPolyDivexactCapSpec)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hAddOom : Γ.Has "bi_add" biAddOomSpec)
    {ctx pool arena out u v up vp crt remSlot cand qchk modM crtLen glen p pBi primes1 iSc
      rem6 : BitVec 64}
    {st6 : PoolState} {ar8 : ArenaState} {U V : FmpzPoly} {modZ : Int}
    {cap allocU allocV : Nat} {dOut dU dV dCand dQchk : BitVec 64 → Prop}
    {up8 vp7 crtL : List (BitVec 64)} {R : Mem 64 → Prop} {m8 : Mem 64}
    {jExit : Cont [i64, i64, i64, i64, i64]} {jPnext : Cont [i64, i64, i64, i64, i64]}
    (hwf6 : st6.Wf) (har8 : ar8.Wf) (hremNe : remSlot ≠ 0#64)
    (hp1 : 1 < p.toNat) (hp31 : p.toNat < 2 ^ 31)
    (hPrimU : zPolyIsPrimitive U) (hPrimV : zPolyIsPrimitive V)
    (hUVge : V.length ≤ U.length) (hcapGeV : V.length ≤ cap) (hUlt : U.length < 2 ^ 58)
    (hupL8 : up8.length = U.length) (hvpL7 : vp7.length = V.length) (hcrtL : crtL.length = V.length)
    (hgPos : 1 ≤ glen.toNat) (hgLeV : glen.toNat ≤ V.length) (hclLe : crtLen.toNat ≤ V.length + 1)
    (hdModM : BigInt.Denotes st6 modM modZ) (hdPBi : BigInt.Denotes st6 pBi (p.toNat : Int))
    (hcrtDen : crtLen.toNat ≤ V.length → ∃ crtZs : List Int, crtZs.length = crtLen.toNat ∧
      BigIntListDenotes st6 (crtL.take crtLen.toNat) crtZs)
    (hbound : ∀ D : FmpzPoly, zPolyIsNormal D → zPolyDivides D U → zPolyDivides D V →
      D.length ≤ glen.toNat)
    (hm8 : (FlintPolyCtxPtrs ctx pool arena st6 ar8 ⋆ array64 up up8 ⋆ array64 vp vp7 ⋆
      array64 crt crtL ⋆ cell64 remSlot rem6 ⋆ WithDom (FmpzPolySlotCap cand V.length) dCand ⋆
      WithDom (FmpzPolySlotCap qchk U.length) dQchk ⋆ WithDom (FmpzPolySlotCap out cap) dOut ⋆
      WithDom (FmpzPolyAtCap st6 u U allocU) dU ⋆ WithDom (FmpzPolyAtCap st6 v V allocV) dV ⋆ R) m8)
    (hExitDone : ∀ (stF : PoolState) (G : FmpzPoly) (remF : BitVec 64) (mF : Mem 64),
      stF.Wf → st6.Extends stF → zPolyIsGcd G U V → G.length ≤ V.length →
      (FlintPolyCtxPtrs ctx pool arena stF ar8 ⋆ array64 up up8 ⋆ array64 vp vp7 ⋆
       array64 crt crtL ⋆ cell64 remSlot remF ⋆ WithDom (FmpzPolySlotCap cand V.length) dCand ⋆
       WithDom (FmpzPolySlotCap qchk U.length) dQchk ⋆ WithDom (FmpzPolyAtCap stF out G cap) dOut ⋆
       WithDom (FmpzPolyAtCap stF u U allocU) dU ⋆
       WithDom (FmpzPolyAtCap stF v V allocV) dV ⋆ R) mF →
      jExit (modM, crtLen, p, primes1, 1#64, ()) mF)
    (hExitOom : ∀ (modM' crtLen' remF : BitVec 64) (stF : PoolState) (crtF : List (BitVec 64))
      (mF : Mem 64), stF.Wf → st6.Extends stF → crtF.length = V.length →
      (FlintPolyCtxPtrs ctx pool arena stF ar8 ⋆ array64 up up8 ⋆ array64 vp vp7 ⋆
       array64 crt crtF ⋆ cell64 remSlot remF ⋆ WithDom (FmpzPolySlotCap cand V.length) dCand ⋆
       WithDom (FmpzPolySlotCap qchk U.length) dQchk ⋆ WithDom (FmpzPolySlotCap out cap) dOut ⋆
       WithDom (FmpzPolyAtCap stF u U allocU) dU ⋆
       WithDom (FmpzPolyAtCap stF v V allocV) dV ⋆ R) mF →
      jExit (modM', crtLen', p, primes1, 0#64, ()) mF)
    (hPnext : ∀ (modM' crtLen' remF : BitVec 64) (modZ' : Int) (stF : PoolState)
      (crtF : List (BitVec 64)) (mF : Mem 64), stF.Wf → st6.Extends stF → crtF.length = V.length →
      BigInt.Denotes stF modM' modZ' → crtLen'.toNat ≤ V.length + 1 →
      (crtLen'.toNat ≤ V.length → ∃ crtZs : List Int, crtZs.length = crtLen'.toNat ∧
        BigIntListDenotes stF (crtF.take crtLen'.toNat) crtZs) →
      (FlintPolyCtxPtrs ctx pool arena stF ar8 ⋆ array64 up up8 ⋆ array64 vp vp7 ⋆
       array64 crt crtF ⋆ cell64 remSlot remF ⋆ WithDom (FmpzPolySlotCap cand V.length) dCand ⋆
       WithDom (FmpzPolySlotCap qchk U.length) dQchk ⋆ WithDom (FmpzPolySlotCap out cap) dOut ⋆
       WithDom (FmpzPolyAtCap stF u U allocU) dU ⋆
       WithDom (FmpzPolyAtCap stF v V allocV) dV ⋆ R) mF →
      jPnext (modM', crtLen', p, primes1, 0#64, ()) mF) :
    wp Γ Q X (gcdModAfterScaleExpr ctx pool out u v up crt remSlot cand qchk modM crtLen glen
      p pBi primes1 iSc jExit jPnext) m8 := by
  unfold gcdModAfterScaleExpr
  refine wp_join_vars4 (t1 := i64) (t2 := i64) (t3 := i64) (t4 := i64)
    (fun modM' crtLen' d' _ mN => d' = 0#64 ∧
      ∃ (stN : PoolState) (modZ' : Int) (crtN : List (BitVec 64)) (remN : BitVec 64),
        stN.Wf ∧ st6.Extends stN ∧ crtN.length = V.length ∧
        BigInt.Denotes stN modM' modZ' ∧ crtLen'.toNat ≤ V.length + 1 ∧
        (crtLen'.toNat ≤ V.length → ∃ crtZs : List Int, crtZs.length = crtLen'.toNat ∧
          BigIntListDenotes stN (crtN.take crtLen'.toNat) crtZs) ∧
        (FlintPolyCtxPtrs ctx pool arena stN ar8 ⋆ array64 up up8 ⋆ array64 vp vp7 ⋆
         array64 crt crtN ⋆ cell64 remSlot remN ⋆ WithDom (FmpzPolySlotCap cand V.length) dCand ⋆
         WithDom (FmpzPolySlotCap qchk U.length) dQchk ⋆ WithDom (FmpzPolySlotCap out cap) dOut ⋆
         WithDom (FmpzPolyAtCap stN u U allocU) dU ⋆ WithDom (FmpzPolyAtCap stN v V allocV) dV ⋆
         R) mN) ?_ ?_
  · rintro _ modM' crtLen' d' _ mN ⟨rfl, stN, modZ', crtN, remN, hwfN, hExt6N, hcrtLN, hdMN, hclLN,
      hcrtDN, hmN⟩; dsimp only [Blocks.get_here]; wp_unfold
    exact hPnext modM' crtLen' remN modZ' stN crtN mN hwfN hExt6N hcrtLN hdMN hclLN hcrtDN hmN
  · intro j10 hj10
    let P6 : PoolState → Mem 64 → Prop := fun s =>
      cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ FlintArenaAt arena ar8 ⋆ array64 vp vp7 ⋆
      cell64 remSlot rem6 ⋆ WithDom (FmpzPolySlotCap cand V.length) dCand ⋆
      WithDom (FmpzPolySlotCap qchk U.length) dQchk ⋆ WithDom (FmpzPolySlotCap out cap) dOut ⋆
      WithDom (FmpzPolyAtCap s u U allocU) dU ⋆ WithDom (FmpzPolyAtCap s v V allocV) dV ⋆ R
    have hP6Mono : ∀ {s1 s2 m'}, s1.Extends s2 → P6 s1 m' → P6 s2 m' := by
      intro s1 s2 m' hE h; dsimp only [P6] at h ⊢
      have h1 := withDom_mono_pred (fun _ => FmpzPolyAtCap.mono hE)
        (by framecalc using h : (WithDom (FmpzPolyAtCap s1 u U allocU) dU ⋆ _) m')
      have h2 := withDom_mono_pred (fun _ => FmpzPolyAtCap.mono hE)
        (by framecalc using h1 : (WithDom (FmpzPolyAtCap s1 v V allocV) dV ⋆ _) m')
      framecalc using h2
    refine wp_join0_same True ?_ ?_
    · intro _ _; dsimp only [Blocks.get_here]
      refine gcd_mod_crt_init_wp (P := P6) (upWs := up8) (crtWs := crtL) hFromOom hwf6 (by omega)
        (by omega) hP6Mono (by unfold FlintPolyCtxPtrs at hm8; dsimp only [P6]; framecalc using hm8)
        (fun stF crtF mF hwfF hExt6F hcrtLF hmF =>
          hExitOom pBi glen rem6 stF crtF mF hwfF hExt6F (by omega)
            (by unfold FlintPolyCtxPtrs; dsimp only [P6] at hmF; framecalc using hmF))
        (fun iF stF crtF crtZs mF hwfF hExt6F hcrtLF hzLen hdenF hmF =>
          hj10 pBi glen 0#64 iF mF ⟨rfl, stF, (p.toNat : Int), crtF, rem6, hwfF, hExt6F, by omega,
            BigInt.Denotes.mono hExt6F hdPBi, by omega, fun _ => ⟨crtZs, hzLen, hdenF⟩,
            by unfold FlintPolyCtxPtrs; dsimp only [P6] at hmF; framecalc using hmF⟩)
    · intro j11 hj11
      fbranch hmOne hmNeOne; · exact hj11 trivial
      fbranch hgLtC hgGeC; · exact hj11 trivial
      refine wp_join_vars3 (t1 := i64) (t2 := i64) (t3 := i64)
        (fun modM' d' _ mN => d' = 0#64 ∧
          ∃ (stN : PoolState) (modZ' : Int) (crtN : List (BitVec 64)) (remN : BitVec 64),
            stN.Wf ∧ st6.Extends stN ∧ crtN.length = V.length ∧
            BigInt.Denotes stN modM' modZ' ∧
            (crtLen.toNat ≤ V.length → ∃ crtZs : List Int, crtZs.length = crtLen.toNat ∧
              BigIntListDenotes stN (crtN.take crtLen.toNat) crtZs) ∧
            (FlintPolyCtxPtrs ctx pool arena stN ar8 ⋆ array64 up up8 ⋆ array64 vp vp7 ⋆
             array64 crt crtN ⋆ cell64 remSlot remN ⋆
             WithDom (FmpzPolySlotCap cand V.length) dCand ⋆
             WithDom (FmpzPolySlotCap qchk U.length) dQchk ⋆
             WithDom (FmpzPolySlotCap out cap) dOut ⋆
             WithDom (FmpzPolyAtCap stN u U allocU) dU ⋆ WithDom (FmpzPolyAtCap stN v V allocV) dV ⋆
             R) mN) ?_ ?_
      · rintro _ modM' d' i' mN ⟨rfl, stN, modZ', crtN, remN, hwfN, hExt6N, hcrtLN, hdMN, hcrtDN,
          hmN⟩; dsimp only [Blocks.get_here]; wp_unfold
        exact hj10 modM' crtLen 0#64 i' mN ⟨rfl, stN, modZ', crtN, remN, hwfN, hExt6N, hcrtLN, hdMN,
          hclLe, hcrtDN, hmN⟩
      · intro j12 hj12
        fbranch hgEqC hgNeC
        · have hclEqG : crtLen.toNat = glen.toNat := (congrArg BitVec.toNat hgEqC).symm
          obtain ⟨crtZs, hczLen, hczDen6⟩ := hcrtDen (by omega)
          let P6r : PoolState → Mem 64 → Prop := fun s =>
            cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ FlintArenaAt arena ar8 ⋆ array64 vp vp7 ⋆
            WithDom (FmpzPolySlotCap cand V.length) dCand ⋆
            WithDom (FmpzPolySlotCap qchk U.length) dQchk ⋆ WithDom (FmpzPolySlotCap out cap) dOut ⋆
            WithDom (FmpzPolyAtCap s u U allocU) dU ⋆ WithDom (FmpzPolyAtCap s v V allocV) dV ⋆ R
          have hP6rMono : ∀ {s1 s2 m'}, s1.Extends s2 → P6r s1 m' → P6r s2 m' := by
            intro s1 s2 m' hE h; dsimp only [P6r] at h ⊢
            have h1 := withDom_mono_pred (fun _ => FmpzPolyAtCap.mono hE)
              (by framecalc using h : (WithDom (FmpzPolyAtCap s1 u U allocU) dU ⋆ _) m')
            have h2 := withDom_mono_pred (fun _ => FmpzPolyAtCap.mono hE)
              (by framecalc using h1 : (WithDom (FmpzPolyAtCap s1 v V allocV) dV ⋆ _) m')
            framecalc using h2
          refine gcd_mod_check_same_wp (P := P6r) (upWs := up8) (crtWs := crtL) hModP hwf6 hremNe
            hp1 hp31 hdPBi (by omega) (by omega) hczLen hczDen6 hP6rMono
            (by unfold FlintPolyCtxPtrs at hm8; dsimp only [P6r]; framecalc using hm8) ?_
          intro _ sameF okF rem7 st7 m7' hwf7 hExt67 hm7'
          fbranch hok0 hokNz
          · exact hExitOom modM crtLen rem7 st7 crtL m7' hwf7 hExt67 hcrtL
              (by unfold FlintPolyCtxPtrs; dsimp only [P6r] at hm7'; framecalc using hm7')
          · refine wp_join_vars3 (t1 := i64) (t2 := i64) (t3 := i64)
              (fun modM' d' _ mN => d' = 0#64 ∧
                ∃ (stN : PoolState) (modZ' : Int) (crtN : List (BitVec 64)) (remN : BitVec 64),
                  stN.Wf ∧ st6.Extends stN ∧ crtN.length = V.length ∧
                  BigInt.Denotes stN modM' modZ' ∧
                  (crtLen.toNat ≤ V.length → ∃ crtZs' : List Int, crtZs'.length = crtLen.toNat ∧
                    BigIntListDenotes stN (crtN.take crtLen.toNat) crtZs') ∧
                  (FlintPolyCtxPtrs ctx pool arena stN ar8 ⋆ array64 up up8 ⋆ array64 vp vp7 ⋆
                   array64 crt crtN ⋆ cell64 remSlot remN ⋆
                   WithDom (FmpzPolySlotCap cand V.length) dCand ⋆
                   WithDom (FmpzPolySlotCap qchk U.length) dQchk ⋆
                   WithDom (FmpzPolySlotCap out cap) dOut ⋆
                   WithDom (FmpzPolyAtCap stN u U allocU) dU ⋆
                   WithDom (FmpzPolyAtCap stN v V allocV) dV ⋆ R) mN) ?_ ?_
            · rintro _ modM' d' i' mN ⟨rfl, stN, modZ', crtN, remN, hwfN, hExt6N, hcrtLN, hdMN,
                hcrtDN, hmN⟩; dsimp only [Blocks.get_here]; wp_unfold
              exact hj12 modM' 0#64 i' mN ⟨rfl, stN, modZ', crtN, remN, hwfN, hExt6N, hcrtLN, hdMN,
                hcrtDN, hmN⟩
            · intro j14 hj14
              fbranch hsameNz hsame0
              · refine gcd_mod_verify_cand_wp hNorm hPrim hDivex hMulOom hwf7 har8 hPrimU hPrimV
                  hUVge hcapGeV (by omega) (by omega) (by omega) (by omega) hczLen
                  (BigIntListDenotes.mono hExt67 hczDen6) (BigInt.Denotes.mono hExt67 hdModM)
                  (BigInt.Denotes.mono hExt67 hdPBi) (by rw [hclEqG]; exact hbound)
                  (by unfold FlintPolyCtxPtrs; dsimp only [P6r] at hm7'; framecalc using hm7')
                  (fun stF G mF hwfF hExt7F hGcd hGlen hmF =>
                    hExitDone stF G rem7 mF hwfF (PoolState.Extends.trans hExt67 hExt7F) hGcd hGlen
                      (by framecalc using hmF))
                  (fun modM' stF mF hwfF hExt7F hmF =>
                    hExitOom modM' crtLen rem7 stF crtL mF hwfF
                      (PoolState.Extends.trans hExt67 hExt7F) hcrtL (by framecalc using hmF))
                  (fun modM' iF modZ' stF mF hwfF hExt7F hdM' hmF =>
                    hj14 modM' 0#64 iF mF ⟨rfl, stF, modZ', crtL, rem7, hwfF,
                      PoolState.Extends.trans hExt67 hExt7F, hcrtL, hdM',
                      fun _ => ⟨crtZs, hczLen, BigIntListDenotes.mono
                        (PoolState.Extends.trans hExt67 hExt7F) hczDen6⟩,
                      by framecalc using hmF⟩)
              · refine gcd_mod_crt_update_wp (P := P6r) (upWs := up8) (crtWs := crtL) hModP hNpow
                  hFromOom hMulOom hAddOom hwf7 hremNe hp1 hp31 (BigInt.Denotes.mono hExt67 hdModM)
                  (BigInt.Denotes.mono hExt67 hdPBi) (by omega) (by omega) hczLen
                  (BigIntListDenotes.mono hExt67 hczDen6) hP6rMono hm7'
                  (fun modM' remF stF crtF mF hwfF hExt7F hcrtLF hmF =>
                    hExitOom modM' crtLen remF stF crtF mF hwfF
                      (PoolState.Extends.trans hExt67 hExt7F) (by omega)
                      (by unfold FlintPolyCtxPtrs; dsimp only [P6r] at hmF; framecalc using hmF))
                  (fun modM' iF remF modZ' stF crtF crtZsF mF hwfF hExt7F hdM' hcrtLF hzLF hdenF
                      hmF =>
                    hj14 modM' 0#64 iF mF ⟨rfl, stF, modZ', crtF, remF, hwfF,
                      PoolState.Extends.trans hExt67 hExt7F, by omega, hdM',
                      fun _ => ⟨crtZsF, hzLF, hdenF⟩,
                      by unfold FlintPolyCtxPtrs; dsimp only [P6r] at hmF; framecalc using hmF⟩)
        · exact hj12 modM 0#64 iSc m8 ⟨rfl, st6, modZ, crtL, rem6, hwf6, PoolState.Extends.refl st6,
            hcrtL, hdModM, hcrtDen, hm8⟩

private theorem gcd_mod_read_last {st : PoolState} {p : BitVec 64} {P : FmpzPoly} {alloc : Nat}
    {dP : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64} (hPpos : 1 ≤ P.length)
    (hm : (WithDom (FmpzPolyAtCap st p P alloc) dP ⋆ R) m) :
    ∃ cP vP, loadVal m i64 p = some cP ∧
      loadVal m i64 (cP + (BitVec.ofNat 64 P.length - 1#64) * 8#64) = some vP ∧
      BigInt.Denotes st vP (P.getD (P.length - 1) 0) := by
  rcases fmpzPolyAtCap_reads (withDom_elim hm) with
    ⟨cP, hsP, _, _, hlenP, hPle, hltP, hdenP, hldCP, _, _, hallP⟩
  have hPN : (BitVec.ofNat 64 P.length).toNat = P.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hsub : (BitVec.ofNat 64 P.length - 1#64).toNat = P.length - 1 := by
    rw [bv64_sub1_nat (by omega), hPN]
  refine ⟨cP, hsP[P.length - 1]'(by omega), hldCP, ?_, ?_⟩
  · rw [Ext.bv64_ptr_add_mul8, hsub]; exact hallP (P.length - 1) (by omega)
  · rw [list_getD_lt (by omega)]; exact BigIntListDenotes.getElem hdenP _ (by omega) (by omega)

private theorem gcd_mod_store_one_m {st : PoolState} {out : BitVec 64} {cap : Nat}
    {dOut : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64} (hcap : 1 ≤ cap)
    (hm : (WithDom (FmpzPolySlotCap out cap) dOut ⋆ R) m) :
    ∃ cO, loadVal m i64 out = some cO ∧ storeOk m i64 (cO + 0#64 * 8#64) ∧
      storeOk (storeMem m i64 (cO + 0#64 * 8#64) 3#64) i64 (out + 8#64) ∧
      (WithDom (FmpzPolyAtCap st out [1] cap) dOut ⋆ R)
        (storeMem (storeMem m i64 (cO + 0#64 * 8#64) 3#64) i64 (out + 8#64) 1#64) := by
  obtain ⟨cO, nO, wsO, _, hwsOLen, hltO, hdO, hflO⟩ := fmpzPolySlotCap_withDom_unpack hm
  have hldO : loadVal m i64 out = some cO := loadVal_cell64 (by framecalc using hflO)
  obtain ⟨hst0, hmO1⟩ := array64_store_idx (i := 0#64) (v := 3#64)
    (by rw [show (0#64 : BitVec 64).toNat = 0 from rfl]; omega)
    (by framecalc using hflO : (array64 cO wsO ⋆ _) m)
  obtain ⟨hstL, hmO2⟩ := store_cell64 1#64 (by framecalc using hmO1 :
    (cell64 (out + 8#64) (BitVec.ofNat 64 nO) ⋆ _) (storeMem m i64 (cO + 0#64 * 8#64) 3#64))
  have hsplit1 : wsO.set 0 3#64 = [3#64] ++ (wsO.set 0 3#64).drop 1 := by
    cases wsO with | nil => simp at hwsOLen; omega | cons _ _ => simp
  have hpOut1 := fmpzPolyAtCap_withDom_pack (st := st) (p := out) (cPtr := cO) (P := [1])
    (hs := [3#64]) (tail := (wsO.set 0 3#64).drop 1) (alloc := cap) (D := dOut)
    (m := storeMem (storeMem m i64 (cO + 0#64 * 8#64) 3#64) i64 (out + 8#64) 1#64)
    rfl rfl (by simp [hwsOLen]; omega) hltO ⟨BigInt.Denotes.one st, trivial⟩ hdO
    (by rw [← hsplit1]; framecalc using hmO2)
  exact ⟨cO, hldO, hst0, hstL, hpOut1⟩

private theorem gcd_mod_ctx_mono {ctx pool arena u v : BitVec 64} {st1 st2 : PoolState}
    {ar : ArenaState} {U V : FmpzPoly} {allocU allocV : Nat} {dU dV : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} (hExt : st1.Extends st2)
    (hm : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st2 ⋆
      FlintArenaAt arena ar ⋆ WithDom (FmpzPolyAtCap st1 u U allocU) dU ⋆
      WithDom (FmpzPolyAtCap st1 v V allocV) dV ⋆ R) m) :
    (FlintPolyCtxPtrs ctx pool arena st2 ar ⋆ WithDom (FmpzPolyAtCap st2 u U allocU) dU ⋆
      WithDom (FmpzPolyAtCap st2 v V allocV) dV ⋆ R) m := by
  have h1 := withDom_mono_pred (P' := FmpzPolyAtCap st2 u U allocU)
    (fun _ => FmpzPolyAtCap.mono hExt)
    (by framecalc using hm : (WithDom (FmpzPolyAtCap st1 u U allocU) dU ⋆ _) m)
  have h2 := withDom_mono_pred (P' := FmpzPolyAtCap st2 v V allocV)
    (fun _ => FmpzPolyAtCap.mono hExt)
    (by framecalc using h1 : (WithDom (FmpzPolyAtCap st1 v V allocV) dV ⋆ _) m)
  unfold FlintPolyCtxPtrs; framecalc using h2

private theorem bv64_sub2_nat {x : BitVec 64} (h : 2 ≤ x.toNat) :
    (x - 2#64).toNat = x.toNat - 2 := by
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 2 ≤ x.toNat; omega)]; rfl

private theorem gcd_mod_unit_z {p' ulcP : BitVec 64} {uLast : Int}
    (hp1 : 1 < p'.toNat) (hp31 : p'.toNat < 2 ^ 31) (hulcLt : ulcP.toNat < p'.toNat)
    (hulcEq : (ulcP.toNat : Int) = uLast.emod (p'.toNat : Int))
    (hok : (ulcP * BitVec.ofNat 64 ((ulcP.toNat ^ (p' - 2#64).toNat) % p'.toNat)) % p' = 1#64) :
    uLast.emod (p'.toNat : Int) * (((ulcP.toNat ^ (p' - 2#64).toNat) % p'.toNat : Nat) : Int) %
      (p'.toNat : Int) = 1 := by
  let invU := (ulcP.toNat ^ (p' - 2#64).toNat) % p'.toNat
  have hu := congrArg BitVec.toNat hok
  have hinvLt : invU < 2 ^ 31 := Nat.lt_trans (Nat.mod_lt _ (by omega)) hp31
  have hinvNat : (BitVec.ofNat 64 invU).toNat = invU := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hmulNat : (ulcP * BitVec.ofNat 64 invU).toNat = ulcP.toNat * invU := by
    have h1 : ulcP.toNat < 2 ^ 31 := by omega
    rw [BitVec.toNat_mul, hinvNat,
      Nat.mod_eq_of_lt (by have := Nat.mul_lt_mul_of_lt_of_lt h1 hinvLt; omega)]
  rw [BitVec.toNat_umod, hmulNat, show (1#64 : BitVec 64).toNat = 1 from rfl] at hu
  rw [← hulcEq]; exact_mod_cast hu

private theorem gcd_mod_glen_le_v {p' vlcP : BitVec 64} {V : FmpzPoly} {vp6 : List (BitVec 64)}
    {glen : Nat} (hVpos : 1 ≤ V.length) (hvpL : vp6.length = V.length)
    (hvpMap : (vp6.map fun w => (w.toNat : Int)) = (V.map fun c => c.emod (p'.toNat : Int)))
    (hvlcEq : (vlcP.toNat : Int) = (V.getD (V.length - 1) 0).emod (p'.toNat : Int))
    (hvpNz : ¬ vlcP = 0)
    (hglenV : 0 < vp6.length → vp6[vp6.length - 1]! ≠ 0#64 → glen ≤ vp6.length) :
    glen ≤ V.length := by
  have hvLastNe : vp6[vp6.length - 1]! ≠ 0#64 := by
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    intro h0
    have h1 := congrArg (fun l => l.getD (V.length - 1) 0) hvpMap
    rw [list_getD_lt (by simp [hvpL]; omega), List.getElem_map,
      list_getD_lt (by simp; omega), List.getElem_map] at h1
    have h0' : vp6[V.length - 1]'(by omega) = 0#64 := by simpa [hvpL] using h0
    rw [h0', show (0#64 : BitVec 64).toNat = 0 from rfl, ← list_getD_lt (by omega), ← hvlcEq] at h1
    exact hvpNz (BitVec.eq_of_toNat_eq (by
      rw [show (0 : BitVec 64).toNat = 0 from rfl]; omega))
  exact hvpL ▸ hglenV (by omega) hvLastNe

public section

/-! ## 2. `fmpz_poly_gcd_modular` (`26`) -/

set_option maxRecDepth 2000 in
set_option maxHeartbeats 1200000 in
/-- `fmpz_poly_gcd_modular(ctx, out, u, v) -> {0, 1}`: check-the-witness Brown modular GCD
(reclaims all scratch via `arena->top = saved_top`, preserving `out, u, v` capacities & domains). -/
theorem fmpz_poly_gcd_modular_wp (Γ : Env)
    (hGcdOom : Γ.Has "bi_gcd" biGcdOomSpec)
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hPrime : Γ.Has "fmpz_poly_is_prime31" fmpzPolyIsPrime31Spec)
    (hFromOom : Γ.Has "bi_from_i64" biFromI64OomSpec)
    (hModP : Γ.Has "fmpz_poly_bi_mod_p" fmpzPolyBiModPSpec)
    (hNpow : Γ.Has "fmpz_poly_nmod_pow" fmpzPolyNmodPowSpec)
    (hNgcd : Γ.Has "fmpz_poly_nmod_gcd" fmpzPolyNmodGcdSpec)
    (hNorm : Γ.Has "fmpz_poly_normalise" fmpzPolyNormaliseCapSpec)
    (hPrim : Γ.Has "fmpz_poly_primitive_part" fmpzPolyPrimitivePartCapSpec)
    (hDivex : Γ.Has "fmpz_poly_divexact" fmpzPolyDivexactCapSpec)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hAddOom : Γ.Has "bi_add" biAddOomSpec) :
    ∀ xs m Q X, fmpzPolyGcdModularSpec xs m Q X →
      Func.wp Γ fmpz_poly_gcd_modular.body xs m Q X := by
  rintro ⟨ctx, out, u, v, ⟨⟩⟩ m Q X ⟨pool, arena, st, ar, U, V, cap, allocU, allocV, dOut, dU, dV,
    R, hwf, harWf, hUne, hVne, hUc1, hVc1, hUleadPos, hVleadPos, hm, hQ⟩
  have hctx : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
      FlintArenaAt arena ar ⋆ WithDom (FmpzPolySlotCap out cap) dOut ⋆
      WithDom (FmpzPolyAtCap st u U allocU) dU ⋆
      WithDom (FmpzPolyAtCap st v V allocV) dV ⋆ R) m := by
    unfold FlintPolyCtxPtrs at hm; framecalc using hm
  rcases fmpzPolyAtCap_reads (withDom_elim (by framecalc using hctx :
      (WithDom (FmpzPolyAtCap st u U allocU) dU ⋆ _) m)) with
    ⟨cU, hsU, _, hnormU, hlenU, hUle, hltU, hdenU, hldCU, hldLU, _, hallU⟩
  rcases fmpzPolyAtCap_reads (withDom_elim (by framecalc using hctx :
      (WithDom (FmpzPolyAtCap st v V allocV) dV ⋆ _) m)) with
    ⟨cV, hsV, _, hnormV, hlenV, hVle, hltV, hdenV, hldCV, hldLV, _, hallV⟩
  have hUNat : (BitVec.ofNat 64 U.length).toNat = U.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hVNat : (BitVec.ofNat 64 V.length).toNat = V.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hPrimU : zPolyIsPrimitive U := ⟨hnormU, hUne, hUc1, hUleadPos⟩
  have hPrimV : zPolyIsPrimitive V := ⟨hnormV, hVne, hVc1, hVleadPos⟩
  obtain ⟨cOut, nOut, wsOut, _, hwsOutLen, hltOut, hdOut, hflatOut⟩ :=
    fmpzPolySlotCap_withDom_unpack (by framecalc using hctx :
      (WithDom (FmpzPolySlotCap out cap) dOut ⋆ _) m)
  have hcapNat : (BitVec.ofNat 64 cap).toNat = cap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hldAr : loadVal m i64 (ctx + 8#64) = some arena := loadVal_cell64 (by framecalc using hctx)
  have hldPool : loadVal m i64 ctx = some pool := loadVal_cell64 (by framecalc using hctx)
  have hldCap : loadVal m i64 (out + 16#64) = some (BitVec.ofNat 64 cap) :=
    loadVal_cell64 (by framecalc using hflatOut)
  have hRet0 : Q (0#64, ()) m :=
    (hQ 0#64 st m (Or.inl rfl) hwf (PoolState.Extends.refl st)).2 rfl hm
  dsimp only [Func.wp, fmpz_poly_gcd_modular, fmpz_poly_gcd_modular_body]
  wp_unfold; refine ⟨arena, hldAr, pool, hldPool, BitVec.ofNat 64 U.length, hldLU,
    BitVec.ofNat 64 V.length, hldLV, ?_⟩
  fbranch hvLt3 hvGe3; · exact hRet0
  fbranch huvLt huvGe; · exact hRet0
  refine ⟨BitVec.ofNat 64 cap, hldCap, ?_⟩
  fbranch hcapLt hcapGe; · exact hRet0
  have hVge3 : 3 ≤ V.length := by rw [hVNat] at hvGe3; exact hvGe3
  have hUVge : V.length ≤ U.length := by rw [hUNat, hVNat] at huvGe; exact huvGe
  have hcapGeV : V.length ≤ cap := by rw [hcapNat, hVNat] at hcapGe; exact hcapGe
  obtain ⟨cU0, vU0, hldCU0, hldUlc, hdUlc⟩ := gcd_mod_read_last (by omega)
    (by framecalc using hctx : (WithDom (FmpzPolyAtCap st u U allocU) dU ⋆ _) m)
  obtain ⟨cV0, vV0, hldCV0, hldVlc, hdVlc⟩ := gcd_mod_read_last (by omega)
    (by framecalc using hctx : (WithDom (FmpzPolyAtCap st v V allocV) dV ⋆ _) m)
  refine ⟨cU0, hldCU0, vU0, hldUlc, cV0, hldCV0, vV0, hldVlc, ?_⟩
  refine wp_call_spec hGcdOom ?_; dsimp only [vals, Arg.val]
  refine ⟨st, U.getD (U.length - 1) 0, V.getD (V.length - 1) 0, _, hwf, hdUlc, hdVlc,
    by framecalc using hctx, ?_⟩
  dsimp only; intro glc st1 m1 hwf1 hExt01 hglcRes hm1
  have hm1C := gcd_mod_ctx_mono hExt01 (by framecalc using hm1 :
    (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st1 ⋆ FlintArenaAt arena ar ⋆
     WithDom (FmpzPolyAtCap st u U allocU) dU ⋆ WithDom (FmpzPolyAtCap st v V allocV) dV ⋆ _) m1)
  fbranch hglc0 hglcNz
  · exact (hQ 0#64 st1 m1 (Or.inl rfl) hwf1 hExt01).2 rfl (by framecalc using hm1C)
  · have hdGlc : BigInt.Denotes st1 glc
        (Nat.gcd (U.getD (U.length - 1) 0).natAbs (V.getD (V.length - 1) 0).natAbs : Int) :=
      hglcRes.resolve_left hglcNz
    let glcZ : Int :=
      (Nat.gcd (U.getD (U.length - 1) 0).natAbs (V.getD (V.length - 1) 0).natAbs : Int)
    have hldTop : loadVal m1 i64 (arena + 8#64) = some (BitVec.ofNat 64 ar.top) :=
      loadVal_cell64 (by unfold FlintPolyCtxPtrs FlintArenaAt at hm1C; framecalc using hm1C)
    refine ⟨BitVec.ofNat 64 ar.top, hldTop, ?_⟩
    refine gcd_mod_alloc8_wp hAlloc harWf (by omega) hUVge (by omega)
      (by unfold FlintPolyCtxPtrs at hm1C; framecalc using hm1C : (FlintArenaAt arena ar ⋆ _) m1)
      (fun m' hm' => (hQ 0#64 st1 m' (Or.inl rfl) hwf1 hExt01).2 rfl
        (by unfold FlintPolyCtxPtrs; framecalc using hm')) ?_
    dsimp only; intro up vp crt remSlot cand qchk cbuf qbuf ar8 upWs0 vpWs0 crtWs0 remV0 m8
      hremNe hupL0 hvpL0 hcrtL0 hInv8 hm8
    let dCand : BitVec 64 → Prop := fun k => inRange cand 24 k ∨ inRange cbuf (8 * V.length) k
    let dQchk : BitVec 64 → Prop := fun k => inRange qchk 24 k ∨ inRange qbuf (8 * U.length) k
    have hctx8 : (FlintPolyCtxPtrs ctx pool arena st1 ar8 ⋆ array64 up upWs0 ⋆ array64 vp vpWs0 ⋆
        array64 crt crtWs0 ⋆ cell64 remSlot remV0 ⋆ WithDom (FmpzPolySlotCap cand V.length) dCand ⋆
        WithDom (FmpzPolySlotCap qchk U.length) dQchk ⋆ MemDom ar.retired ⋆
        WithDom (FmpzPolySlotCap out cap) dOut ⋆ WithDom (FmpzPolyAtCap st1 u U allocU) dU ⋆
        WithDom (FmpzPolyAtCap st1 v V allocV) dV ⋆ R) m8 := by
      unfold FlintPolyCtxPtrs; framecalc using hm8
    -- Shared loop exit block `Js`: `arena->top = saved_top; return done;`
    wp_unfold
    refine wp_join_vars5 (t1 := i64) (t2 := i64) (t3 := i64) (t4 := i64) (t5 := i64)
      (fun _ _ _ _ done mE =>
        ∃ (stE : PoolState) (upE vpE crtE : List (BitVec 64)) (remE : BitVec 64),
        stE.Wf ∧ st.Extends stE ∧ upE.length = U.length ∧ vpE.length = V.length ∧
        crtE.length = V.length ∧ (done = 0#64 ∨ done = 1#64) ∧
        (done = 0#64 → (FlintPolyCtxPtrs ctx pool arena stE ar8 ⋆ array64 up upE ⋆
          array64 vp vpE ⋆ array64 crt crtE ⋆ cell64 remSlot remE ⋆
          WithDom (FmpzPolySlotCap cand V.length) dCand ⋆
          WithDom (FmpzPolySlotCap qchk U.length) dQchk ⋆ MemDom ar.retired ⋆
          WithDom (FmpzPolySlotCap out cap) dOut ⋆ WithDom (FmpzPolyAtCap stE u U allocU) dU ⋆
          WithDom (FmpzPolyAtCap stE v V allocV) dV ⋆ R) mE) ∧
        (done = 1#64 → ∃ G : FmpzPoly, zPolyIsGcd G U V ∧ G.length ≤ V.length ∧
          (FlintPolyCtxPtrs ctx pool arena stE ar8 ⋆ array64 up upE ⋆
           array64 vp vpE ⋆ array64 crt crtE ⋆ cell64 remSlot remE ⋆
           WithDom (FmpzPolySlotCap cand V.length) dCand ⋆
           WithDom (FmpzPolySlotCap qchk U.length) dQchk ⋆ MemDom ar.retired ⋆
           WithDom (FmpzPolyAtCap stE out G cap) dOut ⋆ WithDom (FmpzPolyAtCap stE u U allocU) dU ⋆
           WithDom (FmpzPolyAtCap stE v V allocV) dV ⋆ R) mE)) ?_ ?_
    · rintro _ _ _ _ _ done mE ⟨stE, upE, vpE, crtE, remE, hwfE, hExtE, hupLE, hvpLE, hcrtLE,
        hdone, hE0, hE1⟩; dsimp only [Blocks.get_here]; wp_unfold
      rcases hdone with rfl | rfl
      · have hmE0 := hE0 rfl
        obtain ⟨hst, hmRel⟩ := gcd_mod_release_scratch_m (m := mE) (by omega) (by omega) hupLE
          hvpLE hcrtLE hInv8 (by framecalc using hmE0 : (FlintPolyCtxPtrs ctx pool arena stE ar8 ⋆
            array64 up upE ⋆ array64 vp vpE ⋆ array64 crt crtE ⋆ cell64 remSlot remE ⋆
            WithDom (FmpzPolySlotCap cand V.length) dCand ⋆
            WithDom (FmpzPolySlotCap qchk U.length) dQchk ⋆ MemDom ar.retired ⋆ _) mE)
        exact ⟨hst, (hQ 0#64 stE _ (Or.inl rfl) hwfE hExtE).2 rfl (by framecalc using hmRel)⟩
      · obtain ⟨G, hGcd, hGlen, hmE1⟩ := hE1 rfl
        obtain ⟨hst, hmRel⟩ := gcd_mod_release_scratch_m (m := mE) (by omega) (by omega) hupLE
          hvpLE hcrtLE hInv8 (by framecalc using hmE1 : (FlintPolyCtxPtrs ctx pool arena stE ar8 ⋆
            array64 up upE ⋆ array64 vp vpE ⋆ array64 crt crtE ⋆ cell64 remSlot remE ⋆
            WithDom (FmpzPolySlotCap cand V.length) dCand ⋆
            WithDom (FmpzPolySlotCap qchk U.length) dQchk ⋆ MemDom ar.retired ⋆ _) mE)
        exact ⟨hst, (hQ 1#64 stE _ (Or.inr rfl) hwfE hExtE).1 rfl G hGcd hGlen
          (by framecalc using hmRel)⟩
    · intro jExit hjExit
      -- Outer prime loop `while (primes_used < 192 && p > 1000000 && done == 0)`
      refine wp_loop_vars4 (t1 := i64) (t2 := i64) (t3 := i64) (t4 := i64)
        (fun _ _ p _ => p.toNat)
        (fun modM crtLen p primesUsed mL =>
          ∃ (stL : PoolState) (modZ : Int) (upL vpL crtL : List (BitVec 64)) (remL : BitVec 64),
            stL.Wf ∧ st1.Extends stL ∧ p.toNat < 2 ^ 31 ∧ p.toNat % 2 = 1 ∧
            upL.length = U.length ∧ vpL.length = V.length ∧ crtL.length = V.length ∧
            BigInt.Denotes stL modM modZ ∧ crtLen.toNat ≤ V.length + 1 ∧
            (crtLen.toNat ≤ V.length → ∃ crtZs : List Int, crtZs.length = crtLen.toNat ∧
              BigIntListDenotes stL (crtL.take crtLen.toNat) crtZs) ∧
            (FlintPolyCtxPtrs ctx pool arena stL ar8 ⋆ array64 up upL ⋆ array64 vp vpL ⋆
             array64 crt crtL ⋆ cell64 remSlot remL ⋆
             WithDom (FmpzPolySlotCap cand V.length) dCand ⋆
             WithDom (FmpzPolySlotCap qchk U.length) dQchk ⋆ MemDom ar.retired ⋆
             WithDom (FmpzPolySlotCap out cap) dOut ⋆ WithDom (FmpzPolyAtCap stL u U allocU) dU ⋆
             WithDom (FmpzPolyAtCap stL v V allocV) dV ⋆ R) mL) ?_ ?_
      · rintro _ modM crtLen p primesUsed mL hBack ⟨stL, modZ, upL, vpL, crtL, remL, hwfL, hExt1L,
          hp31, hpOdd, hupLL, hvpLL, hcrtLL, hdModM, hclLe, hcrtDen, hmL⟩
        dsimp only [Blocks.get_here]
        have hExtL := PoolState.Extends.trans hExt01 hExt1L
        have hExitL := hjExit modM crtLen p primesUsed 0#64 mL ⟨stL, upL, vpL, crtL, remL, hwfL,
          hExtL, hupLL, hvpLL, hcrtLL, Or.inl rfl, fun _ => hmL, fun h => absurd h (by decide)⟩
        fbranch hpuLt hpuGe; rotate_left 1; · exact hExitL
        fbranch hpGt hpLe; rotate_left 1; · exact hExitL
        fbranch hdone0 hbad0; rotate_left 1; · exact absurd rfl hbad0
        -- Prime scan loop `while (p > 1000000 && fmpz_poly_is_prime31(p) == 0) p -= 2`
        refine wp_loop_vars1 (fun p' => p'.toNat)
          (fun p' mP => mL = mP ∧ p'.toNat ≤ p.toNat ∧ p'.toNat % 2 = 1) ?_ ?_
        · rintro _ p' mP hBackP ⟨rfl, hp'Le, hp'Odd⟩; dsimp only [Blocks.get_here]
          refine wp_join0_same (p'.toNat ≤ 1000000 ∨ 1000000 < p'.toNat) ?_ ?_
          · intro _ _; dsimp only [Blocks.get_here]
            fbranch hp'Le1M hp'Gt1M
            · exact hjExit modM crtLen p' primesUsed 0#64 mL ⟨stL, upL, vpL, crtL, remL, hwfL,
                hExtL, hupLL, hvpLL, hcrtLL, Or.inl rfl, fun _ => hmL,
                fun h => absurd h (by decide)⟩
            · have hp'1 : 1 < p'.toNat := by
                rw [show (1000000 : BitVec 64).toNat = 1000000 from rfl] at hp'Gt1M; omega
              have hp'Nz : p' ≠ 0#64 := fun h => by subst h; simp at hp'1
              have hmLU : (BiPool.At pool stL ⋆ (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
                  FlintArenaAt arena ar8 ⋆ array64 up upL ⋆ array64 vp vpL ⋆ array64 crt crtL ⋆
                  cell64 remSlot remL ⋆ WithDom (FmpzPolySlotCap cand V.length) dCand ⋆
                  WithDom (FmpzPolySlotCap qchk U.length) dQchk ⋆ MemDom ar.retired ⋆
                  WithDom (FmpzPolySlotCap out cap) dOut ⋆
                  WithDom (FmpzPolyAtCap stL u U allocU) dU ⋆
                  WithDom (FmpzPolyAtCap stL v V allocV) dV ⋆ R)) mL := by
                unfold FlintPolyCtxPtrs at hmL; framecalc using hmL
              refine wp_call_spec hFromOom ?_; dsimp only [vals, Arg.val]
              refine ⟨stL, _, hwfL, hmLU, ?_⟩
              dsimp only; intro pBi st2 m2 hwf2 hExtL2 hpBiRes hm2
              have hExt12 := PoolState.Extends.trans hExt1L hExtL2
              have hExt02 := PoolState.Extends.trans hExt01 hExt12
              have hm2C := gcd_mod_ctx_mono hExtL2 (by framecalc using hm2 :
                (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st2 ⋆
                 FlintArenaAt arena ar8 ⋆ WithDom (FmpzPolyAtCap stL u U allocU) dU ⋆
                 WithDom (FmpzPolyAtCap stL v V allocV) dV ⋆ _) m2)
              fbranch hpBi0 hpBiNz
              · exact hjExit modM crtLen p' primesUsed 0#64 m2 ⟨st2, upL, vpL, crtL, remL, hwf2,
                  hExt02, hupLL, hvpLL, hcrtLL, Or.inl rfl, fun _ => by framecalc using hm2C,
                  fun h => absurd h (by decide)⟩
              · have hdPBi : BigInt.Denotes st2 pBi (p'.toNat : Int) := by
                  have h := hpBiRes.resolve_left hpBiNz
                  have hEq : p'.toInt = (p'.toNat : Int) := by
                    rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
                  rwa [hEq] at h
                -- `glc_p = fmpz_poly_bi_mod_p(pool, rem_slot, glc, p', p_bi)`
                refine wp_call_spec hModP ?_; dsimp only [vals, Arg.val]
                refine ⟨st2, glcZ, remL, _, hwf2, hremNe, hp'1, by omega,
                  BigInt.Denotes.mono hExt12 hdGlc, hdPBi,
                  by unfold FlintPolyCtxPtrs at hm2C; framecalc using hm2C, ?_⟩
                dsimp only; intro glcP rem3 st3 m3 hwf3 hExt23 hglcPRes hm3
                have hExt13 := PoolState.Extends.trans hExt12 hExt23
                have hExt03 := PoolState.Extends.trans hExt01 hExt13
                have hm3C := gcd_mod_ctx_mono hExt23 (by framecalc using hm3 :
                  (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st3 ⋆
                   FlintArenaAt arena ar8 ⋆ WithDom (FmpzPolyAtCap st2 u U allocU) dU ⋆
                   WithDom (FmpzPolyAtCap st2 v V allocV) dV ⋆ _) m3)
                -- Ternary `ulc_p`
                refine wp_join_vars1 (t1 := i64) (fun ulcP m4 =>
                  ∃ (st4 : PoolState) (rem4 : BitVec 64), st4.Wf ∧ st3.Extends st4 ∧
                    (ulcP = p' ∨ (ulcP.toNat < p'.toNat ∧
                      (ulcP.toNat : Int) = (U.getD (U.length - 1) 0).emod (p'.toNat : Int))) ∧
                    (FlintPolyCtxPtrs ctx pool arena st4 ar8 ⋆ array64 up upL ⋆ array64 vp vpL ⋆
                     array64 crt crtL ⋆ cell64 remSlot rem4 ⋆
                     WithDom (FmpzPolySlotCap cand V.length) dCand ⋆
                     WithDom (FmpzPolySlotCap qchk U.length) dQchk ⋆ MemDom ar.retired ⋆
                     WithDom (FmpzPolySlotCap out cap) dOut ⋆
                     WithDom (FmpzPolyAtCap st4 u U allocU) dU ⋆
                     WithDom (FmpzPolyAtCap st4 v V allocV) dV ⋆ R) m4) ?_ ?_
                · rintro _ ulcP m4 ⟨st4, rem4, hwf4, hExt34, hulcRes, hm4⟩
                  dsimp only [Blocks.get_here]
                  have hExt14 := PoolState.Extends.trans hExt13 hExt34
                  -- Ternary `vlc_p`
                  refine wp_join_vars1 (t1 := i64) (fun vlcP m5 =>
                    ∃ (st5 : PoolState) (rem5 : BitVec 64), st5.Wf ∧ st4.Extends st5 ∧
                      (vlcP = p' ∨ (vlcP.toNat < p'.toNat ∧
                        (vlcP.toNat : Int) = (V.getD (V.length - 1) 0).emod (p'.toNat : Int))) ∧
                      (FlintPolyCtxPtrs ctx pool arena st5 ar8 ⋆ array64 up upL ⋆ array64 vp vpL ⋆
                       array64 crt crtL ⋆ cell64 remSlot rem5 ⋆
                       WithDom (FmpzPolySlotCap cand V.length) dCand ⋆
                       WithDom (FmpzPolySlotCap qchk U.length) dQchk ⋆ MemDom ar.retired ⋆
                       WithDom (FmpzPolySlotCap out cap) dOut ⋆
                       WithDom (FmpzPolyAtCap st5 u U allocU) dU ⋆
                       WithDom (FmpzPolyAtCap st5 v V allocV) dV ⋆ R) m5) ?_ ?_
                  · rintro _ vlcP m5 ⟨st5, rem5, hwf5, hExt45, hvlcRes, hm5⟩
                    dsimp only [Blocks.get_here]
                    have hExt15 := PoolState.Extends.trans hExt14 hExt45
                    have hExt05 := PoolState.Extends.trans hExt01 hExt15
                    have hExtL5 := PoolState.Extends.trans (PoolState.Extends.trans hExtL2 hExt23)
                      (PoolState.Extends.trans hExt34 hExt45)
                    have hBreak5 : jExit (modM, crtLen, p', primesUsed, 0#64, ()) m5 :=
                      hjExit modM crtLen p' primesUsed 0#64 m5 ⟨st5, upL, vpL, crtL, rem5, hwf5,
                        hExt05, hupLL, hvpLL, hcrtLL, Or.inl rfl, fun _ => hm5,
                        fun h => absurd h (by decide)⟩
                    fbranch hgpP hgpNeP; · exact hBreak5
                    fbranch hupP hupNeP; · exact hBreak5
                    fbranch hvpP hvpNeP; · exact hBreak5
                    -- Shared `p -= 2; continue;` block `Js_6`
                    refine wp_join_vars5 (t1 := i64) (t2 := i64) (t3 := i64) (t4 := i64) (t5 := i64)
                      (fun modM' crtLen' p'' pu' _ mN =>
                        ∃ (stN : PoolState) (modZ' : Int) (upN vpN crtN : List (BitVec 64))
                          (remN : BitVec 64),
                          stN.Wf ∧ st1.Extends stN ∧ p' = p'' ∧ upN.length = U.length ∧
                          vpN.length = V.length ∧ crtN.length = V.length ∧
                          BigInt.Denotes stN modM' modZ' ∧ crtLen'.toNat ≤ V.length + 1 ∧
                          (crtLen'.toNat ≤ V.length → ∃ crtZs : List Int,
                            crtZs.length = crtLen'.toNat ∧
                            BigIntListDenotes stN (crtN.take crtLen'.toNat) crtZs) ∧
                          (FlintPolyCtxPtrs ctx pool arena stN ar8 ⋆ array64 up upN ⋆
                           array64 vp vpN ⋆ array64 crt crtN ⋆ cell64 remSlot remN ⋆
                           WithDom (FmpzPolySlotCap cand V.length) dCand ⋆
                           WithDom (FmpzPolySlotCap qchk U.length) dQchk ⋆ MemDom ar.retired ⋆
                           WithDom (FmpzPolySlotCap out cap) dOut ⋆
                           WithDom (FmpzPolyAtCap stN u U allocU) dU ⋆
                           WithDom (FmpzPolyAtCap stN v V allocV) dV ⋆ R) mN) ?_ ?_
                    · rintro _ modM' crtLen' p'' pu' _ mN ⟨stN, modZ', upN, vpN, crtN, remN, hwfN,
                        hExt1N, rfl, hupLN, hvpLN, hcrtLN, hdMN, hclLN, hcrtDN, hmN⟩
                      dsimp only [Blocks.get_here]; wp_unfold
                      have hp2 := bv64_sub2_nat (x := p') (by omega)
                      exact hBack modM' crtLen' (p' - 2#64) pu' mN (by omega) ⟨stN, modZ', upN, vpN,
                        crtN, remN, hwfN, hExt1N, by omega, by omega, hupLN, hvpLN, hcrtLN, hdMN,
                        hclLN, hcrtDN, hmN⟩
                    · intro jPnext hjPnext
                      have hSkipHere := hjPnext modM crtLen p' primesUsed 0#64 m5 ⟨st5, modZ, upL,
                        vpL, crtL, rem5, hwf5, hExt15, rfl, hupLL, hvpLL, hcrtLL,
                        BigInt.Denotes.mono hExtL5 hdModM, hclLe,
                        fun h => let ⟨zs, hz1, hz2⟩ := hcrtDen h
                          ⟨zs, hz1, BigIntListDenotes.mono hExtL5 hz2⟩, hm5⟩
                      fbranch hgpNz hgp0; rotate_left 1; · exact hSkipHere
                      fbranch hupNz hup0; rotate_left 1; · exact hSkipHere
                      fbranch hvpNz hvp0; rotate_left 1; · exact hSkipHere
                      refine wp_call_spec hNpow ?_; dsimp only [vals, Arg.val]
                      refine ⟨hp'1, by omega, ?_⟩; wp_unfold
                      refine wp_urem_of hp'Nz ?_
                      fbranch hunitOk hunitBad; rotate_left 1; · exact hSkipHere
                      have ⟨hulcLt, hulcEq⟩ := hulcRes.resolve_left hupNeP
                      dsimp only [Arg.val] at hunitOk
                      rw [show (2 : BitVec 64) = 2#64 from rfl,
                        show (1 : BitVec 64) = 1#64 from rfl] at hunitOk
                      have hunitZ := gcd_mod_unit_z hp'1 (by omega) hulcLt hulcEq hunitOk
                      wp_unfold
                      refine gcd_mod_reduce_uv_wp (m0 := m5) hModP hwf5 hremNe hp'1 (by omega)
                        (BigInt.Denotes.mono (PoolState.Extends.trans hExt23
                          (PoolState.Extends.trans hExt34 hExt45)) hdPBi)
                        hupLL hvpLL (by omega) (by omega)
                        (by unfold FlintPolyCtxPtrs at hm5; framecalc using hm5 :
                          (BiPool.At pool st5 ⋆ cell64 remSlot rem5 ⋆ array64 up upL ⋆
                           array64 vp vpL ⋆ WithDom (FmpzPolyAtCap st5 u U allocU) dU ⋆
                           WithDom (FmpzPolyAtCap st5 v V allocV) dV ⋆ _) m5) ?_
                      intro redOk _iOut rem6 st6 up6 vp6 m6 hwf6 hExt56 hupL6 hvpL6 hRedOk hm6
                      have hExt16 := PoolState.Extends.trans hExt15 hExt56
                      have hExt06 := PoolState.Extends.trans hExt01 hExt16
                      have hExtL6 := PoolState.Extends.trans hExtL5 hExt56
                      have hm6C : (FlintPolyCtxPtrs ctx pool arena st6 ar8 ⋆ array64 up up6 ⋆
                          array64 vp vp6 ⋆ array64 crt crtL ⋆ cell64 remSlot rem6 ⋆
                          WithDom (FmpzPolySlotCap cand V.length) dCand ⋆
                          WithDom (FmpzPolySlotCap qchk U.length) dQchk ⋆ MemDom ar.retired ⋆
                          WithDom (FmpzPolySlotCap out cap) dOut ⋆
                          WithDom (FmpzPolyAtCap st6 u U allocU) dU ⋆
                          WithDom (FmpzPolyAtCap st6 v V allocV) dV ⋆ R) m6 := by
                        unfold FlintPolyCtxPtrs; framecalc using hm6
                      fbranch hred0 hredOk
                      · exact hjExit modM crtLen p' (primesUsed + 1#64) 0#64 m6 ⟨st6, up6, vp6,
                          crtL, rem6, hwf6, hExt06, hupL6, hvpL6, hcrtLL, Or.inl rfl,
                          fun _ => hm6C, fun h => absurd h (by decide)⟩
                      · obtain ⟨hupLtP, hvpLtP, hupMap, hvpMap⟩ := hRedOk hredOk
                        refine wp_call_spec hNgcd ?_; dsimp only [vals, Arg.val]
                        refine ⟨up6, vp6, _, hp'1, by omega, by omega, by omega, by omega,
                          by omega, hupLtP, hvpLtP, by framecalc using hm6C, ?_⟩
                        dsimp only; intro glen up7 vp7 m7 hupL7 hvpL7 hglenU hglenV hbez hmg7
                        have hm7C : (FlintPolyCtxPtrs ctx pool arena st6 ar8 ⋆ array64 up up7 ⋆
                            array64 vp vp7 ⋆ array64 crt crtL ⋆ cell64 remSlot rem6 ⋆
                            WithDom (FmpzPolySlotCap cand V.length) dCand ⋆
                            WithDom (FmpzPolySlotCap qchk U.length) dQchk ⋆ MemDom ar.retired ⋆
                            WithDom (FmpzPolySlotCap out cap) dOut ⋆
                            WithDom (FmpzPolyAtCap st6 u U allocU) dU ⋆
                            WithDom (FmpzPolyAtCap st6 v V allocV) dV ⋆ R) m7 := by
                          framecalc using hmg7
                        fbranch hg0 hgNz
                        · have hp2 := bv64_sub2_nat (x := p') (by omega)
                          exact hBack modM crtLen (p' - 2#64) (primesUsed + 1#64) m7 (by omega)
                            ⟨st6, modZ, up7, vp7, crtL, rem6, hwf6, hExt16, by omega, by omega,
                             by omega, by omega, hcrtLL, BigInt.Denotes.mono hExtL6 hdModM, hclLe,
                             fun h => let ⟨zs, hz1, hz2⟩ := hcrtDen h
                               ⟨zs, hz1, BigIntListDenotes.mono hExtL6 hz2⟩, hm7C⟩
                        · have hgPos : 0 < glen.toNat :=
                            Nat.pos_of_ne_zero fun h0 => hgNz (BitVec.eq_of_toNat_eq h0)
                          obtain ⟨_, hmonic, hbezST⟩ := hbez hgPos
                          rw [hupMap, hvpMap] at hbezST
                          have hbound := gcd_modular_deg_bound_from_nmod hp'1 hnormU hUne hunitZ
                            hgPos (by omega) hmonic hbezST
                          fbranch hg1 hgGe2
                          · have hg1N : glen.toNat = 1 := congrArg BitVec.toNat hg1
                            have hGcd1 : zPolyIsGcd [1] U V :=
                              (zPolyIsGcd_of_modular_witness hPrimU hPrimV (hg1N ▸ hbound)).1 rfl
                            obtain ⟨cO, hldO, hst0, hstL, hpOut1⟩ := gcd_mod_store_one_m (st := st6)
                              (by omega) (by framecalc using hm7C :
                                (WithDom (FmpzPolySlotCap out cap) dOut ⋆ _) m7)
                            refine ⟨cO, hldO, hst0, hstL, ?_⟩; dsimp only [Arg.val, lift2]
                            exact hjExit modM crtLen p' (primesUsed + 1#64) 1#64 _
                              ⟨st6, up7, vp7, crtL, rem6, hwf6, hExt06, by omega, by omega, hcrtLL,
                               Or.inr rfl, fun h => absurd h (by decide),
                               fun _ => ⟨[1], hGcd1, by simp; omega, by framecalc using hpOut1⟩⟩
                          · have ⟨_, hvlcEq⟩ := hvlcRes.resolve_left hvpNeP
                            have hgLeV := gcd_mod_glen_le_v (by omega) hvpL6 hvpMap hvlcEq hvpNz
                              hglenV
                            refine gcd_mod_scale_up_wp (upWs := up7) hp'Nz (by omega)
                              (by framecalc using hm7C) ?_
                            intro iSc up8 m8' hupL8 hm8'
                            refine gcd_mod_after_scale_wp (up8 := up8) (vp7 := vp7)
                              (R := MemDom ar.retired ⋆ R) hFromOom hModP hNpow hNorm hPrim hDivex
                              hMulOom hAddOom hwf6 hInv8.1 hremNe hp'1 (by omega) hPrimU hPrimV
                              hUVge hcapGeV (by omega) (by omega) (by omega) hcrtLL hgPos hgLeV
                              hclLe (BigInt.Denotes.mono hExtL6 hdModM)
                              (BigInt.Denotes.mono (PoolState.Extends.trans hExt23
                                (PoolState.Extends.trans hExt34
                                  (PoolState.Extends.trans hExt45 hExt56))) hdPBi)
                              (fun h => let ⟨zs, hz1, hz2⟩ := hcrtDen h
                                ⟨zs, hz1, BigIntListDenotes.mono hExtL6 hz2⟩) hbound
                              (by framecalc using hm8')
                              (fun stF G remF mF hwfF hExt6F hGcd hGlen hmF =>
                                hjExit modM crtLen p' (primesUsed + 1#64) 1#64 mF
                                  ⟨stF, up8, vp7, crtL, remF, hwfF,
                                   PoolState.Extends.trans hExt06 hExt6F, by omega, by omega,
                                   hcrtLL, Or.inr rfl, fun h => absurd h (by decide),
                                   fun _ => ⟨G, hGcd, hGlen, by framecalc using hmF⟩⟩)
                              (fun modM' crtLen' remF stF crtF mF hwfF hExt6F hcrtLF hmF =>
                                hjExit modM' crtLen' p' (primesUsed + 1#64) 0#64 mF
                                  ⟨stF, up8, vp7, crtF, remF, hwfF,
                                   PoolState.Extends.trans hExt06 hExt6F, by omega, by omega,
                                   hcrtLF, Or.inl rfl, fun _ => by framecalc using hmF,
                                   fun h => absurd h (by decide)⟩)
                              (fun modM' crtLen' remF modZ' stF crtF mF hwfF hExt6F hcrtLF hdM'
                                  hclF hcrtDF hmF =>
                                hjPnext modM' crtLen' p' (primesUsed + 1#64) 0#64 mF
                                  ⟨stF, modZ', up8, vp7, crtF, remF, hwfF,
                                   PoolState.Extends.trans hExt16 hExt6F, rfl, by omega, by omega,
                                   hcrtLF, hdM', hclF, hcrtDF, by framecalc using hmF⟩)
                  · intro j5 hj5; fbranch hupEqP hupNeP'
                    · exact hj5 p' m4 ⟨st4, rem4, hwf4, PoolState.Extends.refl st4, Or.inl rfl, hm4⟩
                    · obtain ⟨cV4, vV4, hldCV4, hldVlc4, hdVlc4⟩ := gcd_mod_read_last (by omega)
                        (by framecalc using hm4 :
                          (WithDom (FmpzPolyAtCap st4 v V allocV) dV ⋆ _) m4)
                      refine ⟨cV4, hldCV4, vV4, hldVlc4, ?_⟩
                      refine wp_call_spec hModP ?_; dsimp only [vals, Arg.val]
                      refine ⟨st4, V.getD (V.length - 1) 0, rem4, _, hwf4, hremNe, hp'1, by omega,
                        hdVlc4, BigInt.Denotes.mono (PoolState.Extends.trans hExt23 hExt34) hdPBi,
                        by unfold FlintPolyCtxPtrs at hm4; framecalc using hm4, ?_⟩
                      dsimp only; intro vlcP rem5 st5 m5 hwf5 hExt45 hvlcRes hm5
                      exact hj5 vlcP m5 ⟨st5, rem5, hwf5, hExt45, hvlcRes,
                        by have h := gcd_mod_ctx_mono hExt45 (by framecalc using hm5 :
                             (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st5 ⋆
                              FlintArenaAt arena ar8 ⋆ WithDom (FmpzPolyAtCap st4 u U allocU) dU ⋆
                              WithDom (FmpzPolyAtCap st4 v V allocV) dV ⋆ _) m5)
                           framecalc using h⟩
                · intro j4 hj4; fbranch hgpEqP hgpNeP'
                  · exact hj4 p' m3 ⟨st3, rem3, hwf3, PoolState.Extends.refl st3, Or.inl rfl,
                      by framecalc using hm3C⟩
                  · obtain ⟨cU3, vU3, hldCU3, hldUlc3, hdUlc3⟩ := gcd_mod_read_last (by omega)
                      (by framecalc using hm3C : (WithDom (FmpzPolyAtCap st3 u U allocU) dU ⋆ _) m3)
                    refine ⟨cU3, hldCU3, vU3, hldUlc3, ?_⟩
                    refine wp_call_spec hModP ?_; dsimp only [vals, Arg.val]
                    refine ⟨st3, U.getD (U.length - 1) 0, rem3, _, hwf3, hremNe, hp'1, by omega,
                      hdUlc3, BigInt.Denotes.mono hExt23 hdPBi,
                      by unfold FlintPolyCtxPtrs at hm3C; framecalc using hm3C, ?_⟩
                    dsimp only; intro ulcP rem4 st4 m4 hwf4 hExt34 hulcRes hm4
                    exact hj4 ulcP m4 ⟨st4, rem4, hwf4, hExt34, hulcRes,
                      by have h := gcd_mod_ctx_mono hExt34 (by framecalc using hm4 :
                           (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st4 ⋆
                            FlintArenaAt arena ar8 ⋆ WithDom (FmpzPolyAtCap st3 u U allocU) dU ⋆
                            WithDom (FmpzPolyAtCap st3 v V allocV) dV ⋆ _) m4)
                         framecalc using h⟩
          · intro jPdone hjPdone
            fbranch hp'Gt hp'Le
            · rw [show (1000000 : BitVec 64).toNat = 1000000 from rfl] at hp'Gt
              refine wp_call_spec hPrime ?_; dsimp only [vals, Arg.val]
              refine ⟨by omega, fun rc hrc => ?_⟩
              fbranch hrc0 hrcNz
              · have hp'2 := bv64_sub2_nat (x := p') (by omega)
                exact hBackP (p' - 2#64) mL (by omega) ⟨rfl, by omega, by omega⟩
              · exact hjPdone (Or.inr hp'Gt)
            · exact hjPdone (Or.inl (by
                rw [show (1000000 : BitVec 64).toNat = 1000000 from rfl] at hp'Le; exact hp'Le))
        · intro jP0 hjP0; wp_unfold; exact hjP0 p mL ⟨rfl, Nat.le_refl _, hpOdd⟩
      · intro jLoop hjLoop; wp_unfold
        have hlv1 : (BitVec.ofNat 64 V.length + 1#64).toNat = V.length + 1 := by
          rw [bv64_add1_nat (by rw [hVNat]; exact Nat.lt_succ_self _) (by omega), hVNat]
        exact hjLoop 3#64 (BitVec.ofNat 64 V.length + 1#64) 2147483647#64 0#64 m8
          ⟨st1, 1, upWs0, vpWs0, crtWs0, remV0, hwf1, PoolState.Extends.refl st1, by decide,
           by decide, hupL0, hvpL0, hcrtL0, BigInt.Denotes.one st1,
           by rw [hlv1]; exact Nat.le_refl _, fun h => by rw [hlv1] at h; omega, hctx8⟩

end

end LeanQbe.T.Examples.Flint.Proofs
