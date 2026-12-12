/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Std.BigNum.Spec
public import LeanQbe.T.Std.BigNum.Proofs.BigIntMath
public import LeanQbe.T.Std.BigNum.Proofs.BigIntBase
public import LeanQbe.T.Std.BigNum.Proofs.BigRatMath
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import Kraken.Separation

/-!
# WP Soundness Proofs for `QDelta` Infinitesimal Simplex Operations (`Proofs/QDeltaOps.lean`)

`Γ`-parametric FrameCalc WP soundness (`framecalc.check true`, `<= std3`) for all `5` `QDelta`
functions in `Src/BigRat.lean`:
`qd_add`, `qd_sub`, `qd_cmp`, `qd_mul_rat`, `qd_floor`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Std.BigNum.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Src.BigRat
open scoped LeanQbe.T.FC

private theorem sep_swap12 (A B : Mem 64 → Prop) {C : Mem 64 → Prop} :
    (A ⋆ (B ⋆ C)) = (B ⋆ (A ⋆ C)) := by
  rw [← sep_assoc, sep_comm A B, sep_assoc]

private theorem br_at_unpack_qd {st : PoolState} {p : BitVec 64} {q : BigRat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (BigRat.At st p q ⋆ R) m) :
    ∃ hn hd,
      BigInt.Denotes st hn q.num ∧
      BigInt.Denotes st hd (q.den : Int) ∧
      (cell64 p hn ⋆ cell64 (p + 8#64) hd ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hunion, hdisj, ⟨hn, hd, hm1, hdn, hdd⟩, hm2⟩
  exact ⟨hn, hd, hdn, hdd, sep_iff.mpr ⟨m1, m2, hunion, hdisj, hm1, hm2⟩⟩

private theorem br_at_mono_sep_qd {st st' : PoolState} {p : BitVec 64} {q : BigRat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hExt : st.Extends st') (hm : (BigRat.At st p q ⋆ R) m) :
    (BigRat.At st' p q ⋆ R) m :=
  sep_mono (P' := BigRat.At st' p q) (fun _ h => BigRat.At.mono hExt h) hm

private theorem br_at_mono2_qd {st st' : PoolState} {p1 p2 : BitVec 64} {q1 q2 : BigRat}
    {P : Mem 64 → Prop} {m : Mem 64} (hExt : st.Extends st')
    (hm : (BigRat.At st p1 q1 ⋆ (BigRat.At st p2 q2 ⋆ P)) m) :
    (BigRat.At st' p1 q1 ⋆ (BigRat.At st' p2 q2 ⋆ P)) m :=
  sep_mono (fun _ h => BigRat.At.mono hExt h) (sep_mono_r (fun _ => br_at_mono_sep_qd hExt) hm)

private theorem br_at_mono3_qd {st st' : PoolState} {p1 p2 p3 : BitVec 64} {q1 q2 q3 : BigRat}
    {P : Mem 64 → Prop} {m : Mem 64} (hExt : st.Extends st')
    (hm : (BigRat.At st p1 q1 ⋆ (BigRat.At st p2 q2 ⋆ (BigRat.At st p3 q3 ⋆ P))) m) :
    (BigRat.At st' p1 q1 ⋆ (BigRat.At st' p2 q2 ⋆ (BigRat.At st' p3 q3 ⋆ P))) m :=
  sep_mono (fun _ h => BigRat.At.mono hExt h) (sep_mono_r (fun _ => br_at_mono2_qd hExt) hm)

private theorem qd_at_mono_sep {st st' : PoolState} {p : BitVec 64} {qd : QDelta}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hExt : st.Extends st') (hm : (QDelta.At st p qd ⋆ R) m) :
    (QDelta.At st' p qd ⋆ R) m :=
  sep_mono (P' := QDelta.At st' p qd) (fun _ h => QDelta.At.mono hExt h) hm

private theorem qd_addsub_f1 {Pool S0 S1 Ar Ai Br Bi R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Pool ⋆ (S0 ⋆ S1) ⋆ (Ar ⋆ Ai) ⋆ (Br ⋆ Bi) ⋆ R) m) :
    (Pool ⋆ S0 ⋆ Ar ⋆ Br ⋆ (S1 ⋆ Ai ⋆ Bi ⋆ R)) m := by
  simpa only [sep_assoc, sep_swap12 S1 Ar, sep_swap12 S1 Br, sep_swap12 Ai Br] using hm

private theorem qd_addsub_f2 {Pool Or_ Ar Br S1 Ai Bi R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Pool ⋆ Or_ ⋆ Ar ⋆ Br ⋆ (S1 ⋆ Ai ⋆ Bi ⋆ R)) m) :
    (Ai ⋆ (Bi ⋆ (Pool ⋆ S1 ⋆ (Or_ ⋆ Ar ⋆ Br ⋆ R)))) m := by
  have h1 : (Pool ⋆ (Or_ ⋆ (Ar ⋆ (Br ⋆ (S1 ⋆ (Ai ⋆ (Bi ⋆ R))))))) m := by
    simpa only [sep_assoc] using hm
  rw [sep_swap12 Br S1, sep_swap12 Ar S1, sep_swap12 Or_ S1] at h1
  rw [sep_swap12 Br Ai, sep_swap12 Ar Ai, sep_swap12 Or_ Ai, sep_swap12 S1 Ai,
    sep_swap12 Pool Ai] at h1
  rw [sep_swap12 Br Bi, sep_swap12 Ar Bi, sep_swap12 Or_ Bi, sep_swap12 S1 Bi,
    sep_swap12 Pool Bi] at h1
  simpa only [sep_assoc] using h1

private theorem qd_addsub_f3 {Ai Bi Pool S1 Tail : Mem 64 → Prop} {m : Mem 64}
    (hm : (Ai ⋆ (Bi ⋆ (Pool ⋆ S1 ⋆ Tail))) m) :
    (Pool ⋆ S1 ⋆ Ai ⋆ Bi ⋆ Tail) m := by
  have h1 : (Ai ⋆ (Bi ⋆ (Pool ⋆ (S1 ⋆ Tail)))) m := by simpa only [sep_assoc] using hm
  rw [sep_swap12 Bi Pool, sep_swap12 Ai Pool, sep_swap12 Bi S1, sep_swap12 Ai S1] at h1
  simpa only [sep_assoc] using h1

private theorem qd_addsub_f4 {Pool Oi Ai Bi Or_ Ar Br R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Pool ⋆ Oi ⋆ Ai ⋆ Bi ⋆ (Or_ ⋆ Ar ⋆ Br ⋆ R)) m) :
    (Or_ ⋆ (Ar ⋆ (Br ⋆ (Pool ⋆ Oi ⋆ Ai ⋆ Bi ⋆ R)))) m := by
  have h1 : (Pool ⋆ (Oi ⋆ (Ai ⋆ (Bi ⋆ (Or_ ⋆ (Ar ⋆ (Br ⋆ R))))))) m := by
    simpa only [sep_assoc] using hm
  rw [sep_swap12 Bi Or_, sep_swap12 Ai Or_, sep_swap12 Oi Or_, sep_swap12 Pool Or_] at h1
  rw [sep_swap12 Bi Ar, sep_swap12 Ai Ar, sep_swap12 Oi Ar, sep_swap12 Pool Ar] at h1
  rw [sep_swap12 Bi Br, sep_swap12 Ai Br, sep_swap12 Oi Br, sep_swap12 Pool Br] at h1
  simpa only [sep_assoc] using h1

private theorem qd_addsub_f5 {Or_ Ar Br Pool Oi Ai Bi R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Or_ ⋆ (Ar ⋆ (Br ⋆ (Pool ⋆ Oi ⋆ Ai ⋆ Bi ⋆ R)))) m) :
    (Pool ⋆ (Or_ ⋆ Oi) ⋆ (Ar ⋆ Ai) ⋆ (Br ⋆ Bi) ⋆ R) m := by
  have h1 : (Or_ ⋆ (Ar ⋆ (Br ⋆ (Pool ⋆ (Oi ⋆ (Ai ⋆ (Bi ⋆ R))))))) m := by
    simpa only [sep_assoc] using hm
  rw [sep_swap12 Br Pool, sep_swap12 Ar Pool, sep_swap12 Or_ Pool] at h1
  rw [sep_swap12 Br Oi, sep_swap12 Ar Oi, sep_swap12 Br Ai] at h1
  simpa only [sep_assoc] using h1

private theorem qd_cmp_f1 {Pool Ar Ai Br Bi R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Pool ⋆ (Ar ⋆ Ai) ⋆ (Br ⋆ Bi) ⋆ R) m) :
    (Pool ⋆ Ar ⋆ Br ⋆ (Ai ⋆ Bi ⋆ R)) m := by
  simpa only [sep_assoc, sep_swap12 Ai Br] using hm

private theorem qd_cmp_f2 {Pool Ar Br Ai Bi R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Pool ⋆ Ar ⋆ Br ⋆ (Ai ⋆ Bi ⋆ R)) m) :
    (Ai ⋆ (Bi ⋆ (Pool ⋆ Ar ⋆ Br ⋆ R))) m := by
  have h1 : (Pool ⋆ (Ar ⋆ (Br ⋆ (Ai ⋆ (Bi ⋆ R))))) m := by simpa only [sep_assoc] using hm
  rw [sep_swap12 Br Ai, sep_swap12 Ar Ai, sep_swap12 Pool Ai] at h1
  rw [sep_swap12 Br Bi, sep_swap12 Ar Bi, sep_swap12 Pool Bi] at h1
  simpa only [sep_assoc] using h1

private theorem qd_cmp_f3 {Ai Bi Pool Ar Br R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Ai ⋆ (Bi ⋆ (Pool ⋆ Ar ⋆ Br ⋆ R))) m) :
    (Pool ⋆ (Ar ⋆ Ai) ⋆ (Br ⋆ Bi) ⋆ R) m ∧ (Pool ⋆ Ai ⋆ Bi ⋆ (Ar ⋆ Br ⋆ R)) m := by
  have h1 : (Ai ⋆ (Bi ⋆ (Pool ⋆ (Ar ⋆ (Br ⋆ R))))) m := by simpa only [sep_assoc] using hm
  have h2 := h1
  rw [sep_swap12 Bi Pool, sep_swap12 Ai Pool] at h2
  have h2' : (Pool ⋆ Ai ⋆ Bi ⋆ (Ar ⋆ Br ⋆ R)) m := by simpa only [sep_assoc] using h2
  rw [sep_swap12 Bi Ar, sep_swap12 Ai Ar, sep_swap12 Bi Br] at h2
  exact ⟨by simpa only [sep_assoc] using h2, h2'⟩

private theorem qd_cmp_f4 {Pool Ai Ar Bi Br R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Pool ⋆ (Ai ⋆ Ar) ⋆ (Bi ⋆ Br) ⋆ R) m) :
    (Pool ⋆ (Ar ⋆ Ai) ⋆ (Br ⋆ Bi) ⋆ R) m := by
  have h1 : (Pool ⋆ (Ai ⋆ (Ar ⋆ (Bi ⋆ (Br ⋆ R))))) m := by simpa only [sep_assoc] using hm
  rw [sep_swap12 Ai Ar, sep_swap12 Bi Br] at h1
  simpa only [sep_assoc] using h1

private theorem qd_mul_f1 {Pool S0 S1 Ar Ai K R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Pool ⋆ (S0 ⋆ S1) ⋆ (Ar ⋆ Ai) ⋆ K ⋆ R) m) :
    (Pool ⋆ S0 ⋆ Ar ⋆ K ⋆ (S1 ⋆ Ai ⋆ R)) m := by
  have h1 : (Pool ⋆ (S0 ⋆ (S1 ⋆ (Ar ⋆ (Ai ⋆ (K ⋆ R)))))) m := by simpa only [sep_assoc] using hm
  rw [sep_swap12 S1 Ar, sep_swap12 Ai K, sep_swap12 S1 K] at h1
  simpa only [sep_assoc] using h1

private theorem qd_mul_f2 {Pool Or_ Ar K S1 Ai R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Pool ⋆ Or_ ⋆ Ar ⋆ K ⋆ (S1 ⋆ Ai ⋆ R)) m) :
    (Ai ⋆ (Pool ⋆ S1 ⋆ K ⋆ (Or_ ⋆ Ar ⋆ R))) m := by
  have h1 : (Pool ⋆ (Or_ ⋆ (Ar ⋆ (K ⋆ (S1 ⋆ (Ai ⋆ R)))))) m := by simpa only [sep_assoc] using hm
  rw [sep_swap12 K S1, sep_swap12 Ar S1, sep_swap12 Or_ S1] at h1
  rw [sep_swap12 K Ai, sep_swap12 Ar Ai, sep_swap12 Or_ Ai, sep_swap12 S1 Ai,
    sep_swap12 Pool Ai] at h1
  rw [sep_swap12 Ar K, sep_swap12 Or_ K] at h1
  simpa only [sep_assoc] using h1

private theorem qd_mul_f3 {Ai Pool S1 K Tail : Mem 64 → Prop} {m : Mem 64}
    (hm : (Ai ⋆ (Pool ⋆ S1 ⋆ K ⋆ Tail)) m) :
    (Pool ⋆ S1 ⋆ Ai ⋆ K ⋆ Tail) m := by
  have h1 : (Ai ⋆ (Pool ⋆ (S1 ⋆ (K ⋆ Tail)))) m := by simpa only [sep_assoc] using hm
  rw [sep_swap12 Ai Pool, sep_swap12 Ai S1] at h1
  simpa only [sep_assoc] using h1

private theorem qd_mul_f4 {Pool Oi Ai K Or_ Ar R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Pool ⋆ Oi ⋆ Ai ⋆ K ⋆ (Or_ ⋆ Ar ⋆ R)) m) :
    (Or_ ⋆ (Ar ⋆ (Pool ⋆ Oi ⋆ Ai ⋆ K ⋆ R))) m := by
  have h1 : (Pool ⋆ (Oi ⋆ (Ai ⋆ (K ⋆ (Or_ ⋆ (Ar ⋆ R)))))) m := by simpa only [sep_assoc] using hm
  rw [sep_swap12 K Or_, sep_swap12 Ai Or_, sep_swap12 Oi Or_, sep_swap12 Pool Or_] at h1
  rw [sep_swap12 K Ar, sep_swap12 Ai Ar, sep_swap12 Oi Ar, sep_swap12 Pool Ar] at h1
  simpa only [sep_assoc] using h1

private theorem qd_mul_f5 {Or_ Ar Pool Oi Ai K R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Or_ ⋆ (Ar ⋆ (Pool ⋆ Oi ⋆ Ai ⋆ K ⋆ R))) m) :
    (Pool ⋆ (Or_ ⋆ Oi) ⋆ (Ar ⋆ Ai) ⋆ K ⋆ R) m := by
  have h1 : (Or_ ⋆ (Ar ⋆ (Pool ⋆ (Oi ⋆ (Ai ⋆ (K ⋆ R)))))) m := by simpa only [sep_assoc] using hm
  rw [sep_swap12 Ar Pool, sep_swap12 Or_ Pool, sep_swap12 Ar Oi] at h1
  simpa only [sep_assoc] using h1

private theorem qd_floor_loads {In Id An Ad Pool R : Mem 64 → Prop} {m : Mem 64}
    (hm : (In ⋆ Id ⋆ (An ⋆ Ad ⋆ Pool ⋆ R)) m) :
    (Ad ⋆ (An ⋆ In ⋆ Id ⋆ Pool ⋆ R)) m ∧
    (An ⋆ (Ad ⋆ In ⋆ Id ⋆ Pool ⋆ R)) m ∧
    (In ⋆ (An ⋆ Ad ⋆ Id ⋆ Pool ⋆ R)) m := by
  have h0 : (In ⋆ (Id ⋆ (An ⋆ (Ad ⋆ (Pool ⋆ R))))) m := by simpa only [sep_assoc] using hm
  have h1 := h0; rw [sep_swap12 An Ad, sep_swap12 Id Ad, sep_swap12 In Ad, sep_swap12 Id An,
    sep_swap12 In An] at h1
  have h2 := h0; rw [sep_swap12 Id An, sep_swap12 In An, sep_swap12 Id Ad, sep_swap12 In Ad] at h2
  have h3 := h0; rw [sep_swap12 Id An, sep_swap12 Id Ad] at h3
  exact ⟨by simpa only [sep_assoc] using h1,
    by simpa only [sep_assoc] using h2,
    by simpa only [sep_assoc] using h3⟩

private theorem qd_two_call_bounds {k c s sr si cap0 len0 : Nat}
    (hsLim : s ≤ brSizeLimit) (hsr : sr ≤ s) (hsi : si ≤ s)
    (hfree : (2 * k) * s + 2 * c ≤ cap0 - len0) :
    sr ≤ brSizeLimit ∧ k * sr + c ≤ cap0 - len0 ∧
    (∀ {len1}, len1 ≤ len0 + k * sr + c →
      len1 ≤ len0 + (2 * k) * s + 2 * c ∧
      si ≤ brSizeLimit ∧ k * si + c ≤ cap0 - len1 ∧
      ∀ {len2}, len2 ≤ len1 + k * si + c → len2 ≤ len0 + (2 * k) * s + 2 * c) := by
  have hk1 : k * sr ≤ k * s := Nat.mul_le_mul_left k hsr
  have hk2 : k * si ≤ k * s := Nat.mul_le_mul_left k hsi
  have h2k : (2 * k) * s = k * s + k * s := by rw [Nat.two_mul, Nat.add_mul]
  rw [h2k] at hfree ⊢
  exact ⟨Nat.le_trans hsr hsLim, by omega, fun hlen1 =>
    ⟨by omega, Nat.le_trans hsi hsLim, by omega, fun hlen2 => by omega⟩⟩

private theorem qd_scr_bound {m b sr s scr : Nat} (hsr : sr ≤ s) (h : m * s + b ≤ scr) :
    m * sr + b ≤ scr :=
  Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left m hsr) b) h

private theorem qd_max_rat_inf (qa qb : QDelta) :
    max qa.rat.size qb.rat.size ≤ max qa.size qb.size ∧
    max qa.inf.size qb.inf.size ≤ max qa.size qb.size :=
  ⟨Nat.max_le.mpr ⟨Nat.le_trans (BigRat.size_le_qd_rat qa) (Nat.le_max_left _ _),
    Nat.le_trans (BigRat.size_le_qd_rat qb) (Nat.le_max_right _ _)⟩,
   Nat.max_le.mpr ⟨Nat.le_trans (BigRat.size_le_qd_inf qa) (Nat.le_max_left _ _),
    Nat.le_trans (BigRat.size_le_qd_inf qb) (Nat.le_max_right _ _)⟩⟩

private noncomputable def qdAddSubBody (brFn : String) : Func [i64, i64, i64, i64] [i64] :=
  fun _ _ p =>
    .call brFn (as := [i64, i64, i64, i64]) (bs := [i64])
      (Arg.var p.1, Arg.var p.2.1, Arg.var p.2.2.1, Arg.var p.2.2.2.1, ()) fun p1 =>
    .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by simp), (Arg.var p1.1, Arg.imm 0, ())⟩ fun p2 =>
    .jnz (Arg.var p2.1) (.ret (Arg.imm 0, ()))
      (.let_ ⟨OpCode.add i64, (Arg.var p.2.1, Arg.imm 16, ())⟩ fun p3 =>
       .let_ ⟨OpCode.add i64, (Arg.var p.2.2.1, Arg.imm 16, ())⟩ fun p4 =>
       .let_ ⟨OpCode.add i64, (Arg.var p.2.2.2.1, Arg.imm 16, ())⟩ fun p5 =>
       .call brFn (as := [i64, i64, i64, i64]) (bs := [i64])
         (Arg.var p.1, Arg.var p3.1, Arg.var p4.1, Arg.var p5.1, ()) fun p6 =>
       .ret (Arg.var p6.1, ()))

private theorem qd_addsub_wp (Γ : Env) (brFn : String)
    (opRat : BigRat → BigRat → BigRat) (opQd : QDelta → QDelta → QDelta)
    (hop : ∀ qa qb : QDelta, opQd qa qb = ⟨opRat qa.rat qb.rat, opRat qa.inf qb.inf⟩)
    (brSp : Spec [i64, i64, i64, i64] [i64])
    (hBr : Γ.Has brFn brSp)
    (hBrIntro : ∀ {pool out a b : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
      (st : PoolState) (qa qb : BigRat) (R : Mem 64 → Prop),
      let s := max qa.size qb.size
      st.Wf → s ≤ brSizeLimit → 20 * s + 18 ≤ st.freeLimbs → 12 * s + 7 ≤ st.scratch.length →
      (BiPool.At pool st ⋆ BigRat.Slot out ⋆ BigRat.At st a qa ⋆ BigRat.At st b qb ⋆ R) m →
      (∀ st' m', st'.Wf → st.Extends st' → st'.len ≤ st.len + 20 * s + 18 →
        (BiPool.At pool st' ⋆ BigRat.At st' out (opRat qa qb) ⋆
         BigRat.At st' a qa ⋆ BigRat.At st' b qb ⋆ R) m' → Q (1#64, ()) m') →
      brSp (pool, out, a, b, ()) m Q X)
    {pool out a b : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {st : PoolState} {qa qb : QDelta} {R : Mem 64 → Prop}
    (hwf : st.Wf) (hsLim : max qa.size qb.size ≤ brSizeLimit)
    (hfree : 40 * max qa.size qb.size + 36 ≤ st.freeLimbs)
    (hscr : 12 * max qa.size qb.size + 7 ≤ st.scratch.length)
    (hm : (BiPool.At pool st ⋆ QDelta.Slot out ⋆ QDelta.At st a qa ⋆ QDelta.At st b qb ⋆ R) m)
    (hQ : ∀ st' m', st'.Wf → st.Extends st' →
      st'.len ≤ st.len + 40 * max qa.size qb.size + 36 →
      (BiPool.At pool st' ⋆ QDelta.At st' out (opQd qa qb) ⋆
       QDelta.At st' a qa ⋆ QDelta.At st' b qb ⋆ R) m' → Q (1#64, ()) m') :
    Func.wp Γ (qdAddSubBody brFn) (pool, out, a, b, ()) m Q X := by
  have ⟨hsr, hsi⟩ := qd_max_rat_inf qa qb
  have ⟨hb1, hb2, hbRest⟩ := qd_two_call_bounds (k := 20) (c := 18) hsLim hsr hsi hfree
  unfold QDelta.Slot QDelta.At at hm
  unfold Func.wp qdAddSubBody
  refine wp_call_spec hBr ?_; dsimp only [vals, Arg.val]
  refine hBrIntro st qa.rat qb.rat
    (BigRat.Slot (out + 16#64) ⋆ BigRat.At st (a + 16#64) qa.inf ⋆
     BigRat.At st (b + 16#64) qb.inf ⋆ R)
    hwf hb1 hb2 (qd_scr_bound hsr hscr) (qd_addsub_f1 hm) ?_
  intro st1 m1 hwf1 hExt1 hlen1 hm1
  have ⟨_, hi1, hi2, hFin⟩ := hbRest hlen1
  wp_unfold; refine ⟨fun h0 => absurd h0 (by decide), fun _ => ?_⟩
  have hmb1 := br_at_mono2_qd hExt1 (qd_addsub_f2 hm1)
  refine wp_call_spec hBr ?_; dsimp only [vals, Arg.val]
  refine hBrIntro st1 qa.inf qb.inf
    (BigRat.At st1 out (opRat qa.rat qb.rat) ⋆ BigRat.At st1 a qa.rat ⋆
     BigRat.At st1 b qb.rat ⋆ R)
    hwf1 hi1 (by unfold PoolState.freeLimbs; rw [hExt1.2.2.1]; exact hi2)
    (by rw [hExt1.2.2.2.1]; exact qd_scr_bound hsi hscr) (qd_addsub_f3 hmb1) ?_
  intro st2 m2 hwf2 hExt12 hlen2 hm2
  have hExt02 := PoolState.Extends.trans hExt1 hExt12
  have hmb2 := br_at_mono3_qd hExt12 (qd_addsub_f4 hm2)
  refine hQ st2 m2 hwf2 hExt02 (hFin hlen2) ?_
  rw [hop]; unfold QDelta.At; dsimp only; exact qd_addsub_f5 hmb2

public section

/-! ## 1. `qd_add_wp` & `qd_sub_wp` -/

theorem qd_add_wp (Γ : Env) (hBrAdd : Γ.Has "br_add" brAddSpec) :
    ∀ xs m Q X, qdAddSpec xs m Q X → Func.wp Γ qd_add.body xs m Q X := by
  rintro ⟨pool, out, a, b, ⟨⟩⟩ m Q X ⟨st, qa, qb, R, hwf, hsLim, hfree, hscr, hm, hQ⟩
  exact qd_addsub_wp Γ "br_add" BigRat.add QDelta.add (fun _ _ => rfl) brAddSpec hBrAdd
    (fun st' qa' qb' R' h1 h2 h3 h4 h5 h6 => ⟨st', qa', qb', R', h1, h2, h3, h4, h5, h6⟩)
    hwf hsLim hfree hscr hm hQ

theorem qd_sub_wp (Γ : Env) (hBrSub : Γ.Has "br_sub" brSubSpec) :
    ∀ xs m Q X, qdSubSpec xs m Q X → Func.wp Γ qd_sub.body xs m Q X := by
  rintro ⟨pool, out, a, b, ⟨⟩⟩ m Q X ⟨st, qa, qb, R, hwf, hsLim, hfree, hscr, hm, hQ⟩
  exact qd_addsub_wp Γ "br_sub" BigRat.sub QDelta.sub (fun _ _ => rfl) brSubSpec hBrSub
    (fun st' qa' qb' R' h1 h2 h3 h4 h5 h6 => ⟨st', qa', qb', R', h1, h2, h3, h4, h5, h6⟩)
    hwf hsLim hfree hscr hm hQ

/-! ## 3. `qd_cmp_wp` -/

theorem qd_cmp_wp (Γ : Env) (hBrCmp : Γ.Has "br_cmp" brCmpSpec) :
    ∀ xs m Q X, qdCmpSpec xs m Q X → Func.wp Γ qd_cmp.body xs m Q X := by
  rintro ⟨pool, a, b, ⟨⟩⟩ m Q X ⟨st, qa, qb, R, hwf, hsLim, hfree, hscr, hm, hQ⟩
  have ⟨hsr, hsi⟩ := qd_max_rat_inf qa qb
  have ⟨hb1, hb2, hbRest⟩ := qd_two_call_bounds (k := 4) (c := 2) hsLim hsr hsi hfree
  unfold QDelta.At at hm
  dsimp only [Func.wp, qd_cmp, qd_cmp_body]
  refine wp_call_spec hBrCmp ?_
  dsimp only [vals, Arg.val]
  refine ⟨st, qa.rat, qb.rat,
    BigRat.At st (a + 16#64) qa.inf ⋆ BigRat.At st (b + 16#64) qb.inf ⋆ R,
    hwf, hb1, hb2, qd_scr_bound (b := 0) hsr hscr, qd_cmp_f1 hm, ?_⟩
  dsimp only
  intro st1 m1 hwf1 hExt1 hlen1 hm1
  have ⟨hlen1', hi1, hi2, hFin⟩ := hbRest hlen1
  have ⟨hmb1_done, hmb1_call⟩ := qd_cmp_f3 (br_at_mono2_qd hExt1 (qd_cmp_f2 hm1))
  wp_unfold
  refine ⟨fun hne => ?_, fun heq => ?_⟩
  · have hqEq : qa.cmp64 qb = qa.rat.cmp64 qb.rat := by
      unfold QDelta.cmp64; exact ite_eq_left hne
    rw [← hqEq]
    refine hQ st1 m1 hwf1 hExt1 hlen1' ?_
    unfold QDelta.At; exact hmb1_done
  · refine wp_call_spec hBrCmp ?_
    dsimp only [vals, Arg.val]
    refine ⟨st1, qa.inf, qb.inf, BigRat.At st1 a qa.rat ⋆ BigRat.At st1 b qb.rat ⋆ R,
      hwf1, hi1, by unfold PoolState.freeLimbs; rw [hExt1.2.2.1]; exact hi2,
      by rw [hExt1.2.2.2.1]; exact qd_scr_bound (b := 0) hsi hscr, hmb1_call, ?_⟩
    dsimp only
    intro st2 m2 hwf2 hExt12 hlen2 hm2
    have hExt02 := PoolState.Extends.trans hExt1 hExt12
    have hqEq : qa.cmp64 qb = qa.inf.cmp64 qb.inf := by
      unfold QDelta.cmp64; exact ite_eq_right (fun h => h heq)
    rw [← hqEq]
    have ⟨hd, _⟩ := qd_cmp_f3 (br_at_mono2_qd hExt12 (qd_cmp_f2 hm2))
    refine hQ st2 m2 hwf2 hExt02 (hFin hlen2) ?_
    unfold QDelta.At; exact qd_cmp_f4 hd

/-! ## 4. `qd_mul_rat_wp` -/

theorem qd_mul_rat_wp (Γ : Env) (hBrMul : Γ.Has "br_mul" brMulSpec) :
    ∀ xs m Q X, qdMulRatSpec xs m Q X → Func.wp Γ qd_mul_rat.body xs m Q X := by
  rintro ⟨pool, out, a, k, ⟨⟩⟩ m Q X ⟨st, qa, qk, R, hwf, hsLim, hfree, hscr, hm, hQ⟩
  have hsr : max qa.rat.size qk.size ≤ max qa.size qk.size :=
    Nat.max_le.mpr ⟨Nat.le_trans (BigRat.size_le_qd_rat qa) (Nat.le_max_left _ _),
      Nat.le_max_right _ _⟩
  have hsi : max qa.inf.size qk.size ≤ max qa.size qk.size :=
    Nat.max_le.mpr ⟨Nat.le_trans (BigRat.size_le_qd_inf qa) (Nat.le_max_left _ _),
      Nat.le_max_right _ _⟩
  have ⟨hb1, hb2, hbRest⟩ := qd_two_call_bounds (k := 16) (c := 12) hsLim hsr hsi hfree
  unfold QDelta.Slot QDelta.At at hm
  dsimp only [Func.wp, qd_mul_rat, qd_mul_rat_body]
  refine wp_call_spec hBrMul ?_
  dsimp only [vals, Arg.val]
  refine ⟨st, qa.rat, qk, BigRat.Slot (out + 16#64) ⋆ BigRat.At st (a + 16#64) qa.inf ⋆ R,
    hwf, hb1, hb2, qd_scr_bound hsr hscr, qd_mul_f1 hm, ?_⟩
  dsimp only
  intro st1 m1 hwf1 hExt1 hlen1 hm1
  have ⟨_, hi1, hi2, hFin⟩ := hbRest hlen1
  wp_unfold
  refine ⟨fun h0 => absurd h0 (by decide), fun _ => ?_⟩
  have hma1 := br_at_mono_sep_qd hExt1 (qd_mul_f2 hm1)
  refine wp_call_spec hBrMul ?_
  dsimp only [vals, Arg.val]
  refine ⟨st1, qa.inf, qk,
    BigRat.At st1 out (qa.rat.mul qk) ⋆ BigRat.At st1 a qa.rat ⋆ R,
    hwf1, hi1, by unfold PoolState.freeLimbs; rw [hExt1.2.2.1]; exact hi2,
    by rw [hExt1.2.2.2.1]; exact qd_scr_bound hsi hscr, qd_mul_f3 hma1, ?_⟩
  dsimp only
  intro st2 m2 hwf2 hExt12 hlen2 hm2
  have hExt02 := PoolState.Extends.trans hExt1 hExt12
  have hma2 := br_at_mono2_qd hExt12 (qd_mul_f4 hm2)
  refine hQ st2 m2 hwf2 hExt02 (hFin hlen2) ?_
  unfold QDelta.At QDelta.mulRat; dsimp only; exact qd_mul_f5 hma2

/-! ## 5. `qd_floor_wp` -/

theorem qd_floor_wp (Γ : Env)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hSub : Γ.Has "bi_sub" biSubSpec)
    (hBrFloor : Γ.Has "br_floor" brFloorSpec) :
    ∀ xs m Q X, qdFloorSpec xs m Q X → Func.wp Γ qd_floor.body xs m Q X := by
  rintro ⟨pool, a, ⟨⟩⟩ m Q X ⟨st, qa, R, hwf, hsLim, hfree, hscr, hm, hQ⟩
  have hsPos : 1 ≤ qa.size := qa.size_pos
  have hsr : qa.rat.size ≤ qa.size := BigRat.size_le_qd_rat qa
  have hmUnf : (BiPool.At pool st ⋆ BigRat.At st a qa.rat ⋆
      (BigRat.At st (a + 16#64) qa.inf ⋆ R)) m := by
    unfold QDelta.At at hm; simpa only [sep_assoc] using hm
  have hmUnf1 : (BigRat.At st a qa.rat ⋆
      (BiPool.At pool st ⋆ BigRat.At st (a + 16#64) qa.inf ⋆ R)) m := by
    have h0 : (BiPool.At pool st ⋆ (BigRat.At st a qa.rat ⋆
        (BigRat.At st (a + 16#64) qa.inf ⋆ R))) m := by simpa only [sep_assoc] using hmUnf
    rw [sep_swap12 (BiPool.At pool st) (BigRat.At st a qa.rat)] at h0
    simpa only [sep_assoc] using h0
  obtain ⟨an, ad, hdan, hdad, hma⟩ := br_at_unpack_qd hmUnf1
  have hma1 : (BigRat.At st (a + 16#64) qa.inf ⋆
      (cell64 a an ⋆ cell64 (a + 8#64) ad ⋆ BiPool.At pool st ⋆ R)) m := by
    have h0 : (cell64 a an ⋆ (cell64 (a + 8#64) ad ⋆ (BiPool.At pool st ⋆
        (BigRat.At st (a + 16#64) qa.inf ⋆ R)))) m := by simpa only [sep_assoc] using hma
    rw [sep_swap12 (BiPool.At pool st) (BigRat.At st (a + 16#64) qa.inf),
      sep_swap12 (cell64 (a + 8#64) ad) (BigRat.At st (a + 16#64) qa.inf),
      sep_swap12 (cell64 a an) (BigRat.At st (a + 16#64) qa.inf)] at h0
    simpa only [sep_assoc] using h0
  obtain ⟨in_, id_, hdin, _, hmai⟩ := br_at_unpack_qd hma1
  have ⟨hmAd, hmAn, hmIn⟩ := qd_floor_loads hmai
  dsimp only [Func.wp, qd_floor, qd_floor_body]
  wp_unfold
  have hLdAd : loadVal m i64 (a + 8#64) = some ad := loadVal_cell64 hmAd
  have hLdAn : loadVal m i64 a = some an := loadVal_cell64 hmAn
  have hLdIn : loadVal m i64 (a + 16#64) = some in_ := loadVal_cell64 hmIn
  refine ⟨ad, hLdAd, fun had1 => ?_, fun hadNe1 => ?_⟩
  · have hqa1 : qa.rat.den = 1 := by
      have := (BigInt.Denotes.eq_three_iff hdad).mp had1; omega
    refine ⟨in_, hLdIn, ?_⟩
    refine wp_call_spec hIsNeg ?_
    dsimp only [vals, Arg.val]
    refine ⟨st, qa.inf.num, QDelta.At st a qa ⋆ R, hwf, hdin, by rwa [sep_assoc] at hm, ?_⟩
    wp_unfold
    by_cases hneg : qa.inf.num < 0
    · simp only [hneg, ↓reduceIte]
      refine ⟨fun _ => ?_, fun h1 => absurd h1 (by decide)⟩
      refine ⟨an, hLdAn, ?_⟩
      have hanL : biLimbs qa.rat.num ≤ qa.size := Nat.le_trans (biLimbs_num_le_size qa.rat) hsr
      refine wp_call_spec hSub ?_
      dsimp only [vals, Arg.val]
      refine ⟨st, qa.rat.num, 1, QDelta.At st a qa ⋆ R, hwf, hdan, BigInt.Denotes.one st,
        by unfold brSizeLimit at hsLim; unfold biOpLimbLimit; omega,
        by rw [biLimbs_one]; unfold biOpLimbLimit; omega,
        by unfold PoolState.freeLimbs at hfree ⊢; rw [biLimbs_one]; omega,
        by rw [biLimbs_one]; omega, by rwa [sep_assoc] at hm, ?_⟩
      dsimp only
      intro res st1 m1 hwf1 hExt1 hlen1 hresNe hdres hm1
      have hfl : qa.floor = qa.rat.num - 1 := by
        unfold QDelta.floor; simp only [hqa1, hneg, ↓reduceIte]
      rw [← hfl] at hdres
      have hm1' : (QDelta.At st a qa ⋆ (BiPool.At pool st1 ⋆ R)) m1 := by
        rwa [sep_swap12 (BiPool.At pool st1) (QDelta.At st a qa)] at hm1
      have hma1' := qd_at_mono_sep hExt1 hm1'
      rw [sep_swap12 (QDelta.At st1 a qa) (BiPool.At pool st1), ← sep_assoc] at hma1'
      exact hQ res st1 m1 hwf1 hExt1 (by rw [biLimbs_one] at hlen1; omega) hresNe hdres hma1'
    · simp only [hneg, ↓reduceIte]
      refine ⟨fun h1 => absurd rfl h1, fun _ => ?_⟩
      refine ⟨an, hLdAn, ?_⟩
      have hfl : qa.floor = qa.rat.num := by
        unfold QDelta.floor; simp only [hqa1, hneg, ↓reduceIte]
      rw [← hfl] at hdan
      exact hQ an st m hwf (PoolState.Extends.refl st) (by omega)
        (BigInt.Denotes.ne_zero hdan) hdan hm
  · have hqaNe1 : qa.rat.den ≠ 1 := fun h =>
      hadNe1 ((BigInt.Denotes.eq_three_iff hdad).mpr (by omega))
    refine wp_call_spec hBrFloor ?_
    dsimp only [vals, Arg.val]
    refine ⟨st, qa.rat, BigRat.At st (a + 16#64) qa.inf ⋆ R, hwf,
      Nat.le_trans hsr hsLim,
      Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hsr) 2) hfree,
      qd_scr_bound hsr hscr, hmUnf, ?_⟩
    dsimp only
    intro res st1 m1 hwf1 hExt1 hlen1 hresNe hdres hm1
    have hfl : qa.floor = qa.rat.floor := by
      unfold QDelta.floor; simp only [hqaNe1, ↓reduceIte]
    rw [← hfl] at hdres
    have hm1' : (BigRat.At st (a + 16#64) qa.inf ⋆
        (BiPool.At pool st1 ⋆ BigRat.At st1 a qa.rat ⋆ R)) m1 := by
      have h0 : (BiPool.At pool st1 ⋆ (BigRat.At st1 a qa.rat ⋆
          (BigRat.At st (a + 16#64) qa.inf ⋆ R))) m1 := by simpa only [sep_assoc] using hm1
      rw [sep_swap12 (BigRat.At st1 a qa.rat) (BigRat.At st (a + 16#64) qa.inf),
        sep_swap12 (BiPool.At pool st1) (BigRat.At st (a + 16#64) qa.inf)] at h0
      simpa only [sep_assoc] using h0
    have hmi1 := br_at_mono_sep_qd hExt1 hm1'
    refine hQ res st1 m1 hwf1 hExt1
      (Nat.le_trans hlen1 (by have := Nat.mul_le_mul_left 2 hsr; omega)) hresNe hdres ?_
    unfold QDelta.At
    have h0 : (BigRat.At st1 (a + 16#64) qa.inf ⋆
        (BiPool.At pool st1 ⋆ (BigRat.At st1 a qa.rat ⋆ R))) m1 := by
      simpa only [sep_assoc] using hmi1
    rw [sep_swap12 (BigRat.At st1 (a + 16#64) qa.inf) (BiPool.At pool st1),
      sep_swap12 (BigRat.At st1 (a + 16#64) qa.inf) (BigRat.At st1 a qa.rat)] at h0
    simpa only [sep_assoc] using h0

end

end LeanQbe.T.Std.BigNum.Proofs
