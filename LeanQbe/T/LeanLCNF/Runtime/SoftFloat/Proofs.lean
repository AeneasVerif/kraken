/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.SoftFloat.Program
public import LeanQbe.T.LeanLCNF.Runtime.SoftFloat.Spec
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.Rules

/-!
# FrameCalc WP Soundness Proofs for SoftFloat (`Runtime/SoftFloat/Proofs.lean`)

`Γ`-parametric FrameCalc WP soundness (`framecalc.check true`, `<= std3`) for all `27`
functions of `softFloatMod` in `Runtime/SoftFloat/Program.lean`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.SoftFloat

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC

/-! ## 1. Pure Call, Join & Outermost-`ite` Stepping Helpers -/

private theorem wp_call_pure1 {Γ : Env} {nm : Sym} {f : BitVec 64 → BitVec 64}
    (h : Γ.Has nm (sfPureSpec1 f)) {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (f a.val, ())) m) :
    wp Γ Q X (.call nm (as := [i64]) (bs := [i64]) (a, ()) k) m := by
  simp only [wp, vals]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X, h (a.val, ()) m _ X hk,
    fun _ _ hp => hp, fun _ _ _ _ hx => hx⟩

private theorem wp_call_pure2 {Γ : Env} {nm : Sym} {f : BitVec 64 → BitVec 64 → BitVec 64}
    (h : Γ.Has nm (sfPureSpec2 f)) {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (f a.val b.val, ())) m) :
    wp Γ Q X (.call nm (as := [i64, i64]) (bs := [i64]) (a, b, ()) k) m := by
  simp only [wp, vals]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X, h (a.val, b.val, ()) m _ X hk,
    fun _ _ hp => hp, fun _ _ _ _ hx => hx⟩

private theorem wp_call_pure3 {Γ : Env} {nm : Sym}
    {f : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64}
    (h : Γ.Has nm (sfPureSpec3 f)) {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b c : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (f a.val b.val c.val, ())) m) :
    wp Γ Q X (.call nm (as := [i64, i64, i64]) (bs := [i64]) (a, b, c, ()) k) m := by
  simp only [wp, vals]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X, h (a.val, b.val, c.val, ()) m _ X hk,
    fun _ _ hp => hp, fun _ _ _ _ hx => hx⟩

private theorem wp_call_pure4 {Γ : Env} {nm : Sym}
    {f : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64}
    (h : Γ.Has nm (sfPureSpec4 f)) {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b c d : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (f a.val b.val c.val d.val, ())) m) :
    wp Γ Q X (.call nm (as := [i64, i64, i64, i64]) (bs := [i64]) (a, b, c, d, ()) k) m := by
  simp only [wp, vals]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X, h (a.val, b.val, c.val, d.val, ()) m _ X hk,
    fun _ _ hp => hp, fun _ _ _ _ hx => hx⟩

private theorem wp_call_pure4_4 {Γ : Env} {nm : Sym}
    {f : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64}
    (h : Γ.Has nm (sfPureSpec4_4 f)) {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b c d : Arg Val i64} {k : Tup Val [i64, i64, i64, i64] → Expr Val Cont rs}
    (hk : let p := f a.val b.val c.val d.val
          wp Γ Q X (k (p.1, p.2.1, p.2.2.1, p.2.2.2, ())) m) :
    wp Γ Q X (.call nm (as := [i64, i64, i64, i64]) (bs := [i64, i64, i64, i64])
      (a, b, c, d, ()) k) m := by
  simp only [wp, vals]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X, h (a.val, b.val, c.val, d.val, ()) m _ X hk,
    fun _ _ hp => hp, fun _ _ _ _ hx => hx⟩

private theorem wp_call_pure6_4 {Γ : Env} {nm : Sym}
    {f : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64}
    (h : Γ.Has nm (sfPureSpec6_4 f)) {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a2 a1 a0 b2 b1 b0 : Arg Val i64}
    {k : Tup Val [i64, i64, i64, i64] → Expr Val Cont rs}
    (hk : let p := f a2.val a1.val a0.val b2.val b1.val b0.val
          wp Γ Q X (k (p.1, p.2.1, p.2.2.1, p.2.2.2, ())) m) :
    wp Γ Q X (.call nm (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64, i64, i64, i64])
      (a2, a1, a0, b2, b1, b0, ()) k) m := by
  simp only [wp, vals]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    h (a2.val, a1.val, a0.val, b2.val, b1.val, b0.val, ()) m _ X hk,
    fun _ _ hp => hp, fun _ _ _ _ hx => hx⟩

private theorem wp_join_pure_val {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    (P : Tup Val ts → Prop)
    (hbody : ∀ (J : Cont ts) (vs : Tup Val ts), P vs →
      wp Γ Q X (Blocks.get (bodies (J, ())) .here vs) m)
    (hentry : ∀ (J : Cont ts), (∀ vs, P vs → J vs m) →
      wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [ts]) bodies entry) m :=
  wp_join_group (fun vs m' => m' = m ∧ P vs)
    (fun J vs _ ⟨hm, hP⟩ => hm ▸ hbody J vs hP)
    (fun J hJ => hentry J fun vs hP => hJ vs m ⟨rfl, hP⟩)

private theorem wp_join_eq1 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bodies : Tup Cont [[i64]] → Blocks Val Cont rs [[i64]]}
    {entry : Tup Cont [[i64]] → Expr Val Cont rs}
    (v : BitVec 64)
    (hbody : ∀ (J : Cont [i64]),
      wp Γ Q X (Blocks.get (bodies (J, ())) .here (v, ())) m)
    (hentry : ∀ (J : Cont [i64]), J (v, ()) m → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[i64]]) bodies entry) m :=
  wp_join_pure_val (fun vs => vs = (v, ()))
    (fun J _ h => h ▸ hbody J)
    (fun J hJ => hentry J (hJ _ rfl))

private theorem wp_join_eq2 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bodies : Tup Cont [[i64, i64]] → Blocks Val Cont rs [[i64, i64]]}
    {entry : Tup Cont [[i64, i64]] → Expr Val Cont rs}
    (v1 v2 : BitVec 64)
    (hbody : ∀ (J : Cont [i64, i64]),
      wp Γ Q X (Blocks.get (bodies (J, ())) .here (v1, v2, ())) m)
    (hentry : ∀ (J : Cont [i64, i64]), J (v1, v2, ()) m → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[i64, i64]]) bodies entry) m :=
  wp_join_pure_val (fun vs => vs = (v1, v2, ()))
    (fun J _ h => h ▸ hbody J)
    (fun J hJ => hentry J (hJ _ rfl))

private theorem wp_join_eq2_cond {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bodies : Tup Cont [[i64, i64]] → Blocks Val Cont rs [[i64, i64]]}
    {entry : Tup Cont [[i64, i64]] → Expr Val Cont rs}
    (P : Prop) (v1 v2 : BitVec 64)
    (hbody : ∀ (J : Cont [i64, i64]), P →
      wp Γ Q X (Blocks.get (bodies (J, ())) .here (v1, v2, ())) m)
    (hentry : ∀ (J : Cont [i64, i64]), (P → J (v1, v2, ()) m) → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[i64, i64]]) bodies entry) m :=
  wp_join_pure_val (fun vs => P ∧ vs = (v1, v2, ()))
    (fun J _ ⟨hP, h⟩ => h ▸ hbody J hP)
    (fun J hJ => hentry J fun hP => hJ _ ⟨hP, rfl⟩)

private theorem q_ite_t {Q : Post [i64]} {m : Mem 64} {c : Prop} [Decidable c] {t e : BitVec 64}
    (hQ : Q (if c then t else e, ()) m) (h : c) : Q (t, ()) m := by
  simp only [h, ↓reduceIte] at hQ; exact hQ

private theorem q_ite_f {Q : Post [i64]} {m : Mem 64} {c : Prop} [Decidable c] {t e : BitVec 64}
    (hQ : Q (if c then t else e, ()) m) (h : ¬ c) : Q (e, ()) m := by
  simp only [h, ↓reduceIte] at hQ; exact hQ

private theorem j_ite_t {J : Cont [i64]} {m : Mem 64} {c : Prop} [Decidable c] {t e : BitVec 64}
    (hJ : J (if c then t else e, ()) m) (h : c) : J (t, ()) m := by
  simp only [h, ↓reduceIte] at hJ; exact hJ

private theorem j_ite_f {J : Cont [i64]} {m : Mem 64} {c : Prop} [Decidable c] {t e : BitVec 64}
    (hJ : J (if c then t else e, ()) m) (h : ¬ c) : J (e, ()) m := by
  simp only [h, ↓reduceIte] at hJ; exact hJ

private theorem j_ite2_t {J : Cont [i64, i64]} {m : Mem 64} {c : Prop} [Decidable c]
    {t1 e1 t2 e2 : BitVec 64}
    (hJ : J (if c then t1 else e1, if c then t2 else e2, ()) m) (h : c) : J (t1, t2, ()) m := by
  simp only [h, ↓reduceIte] at hJ; exact hJ

private theorem j_ite2_f {J : Cont [i64, i64]} {m : Mem 64} {c : Prop} [Decidable c]
    {t1 e1 t2 e2 : BitVec 64}
    (hJ : J (if c then t1 else e1, if c then t2 else e2, ()) m) (h : ¬ c) : J (e1, e2, ()) m := by
  simp only [h, ↓reduceIte] at hJ; exact hJ

private theorem bv_ult_t {a b : BitVec 64} (h : a.ult b = true) : a < b := by
  simpa [BitVec.ult, BitVec.lt_def] using h

private theorem bv_ult_f {a b : BitVec 64} (h : a.ult b = false) : ¬ (a < b) := by
  simpa [BitVec.ult, BitVec.lt_def] using h

private theorem bv_ule_t {a b : BitVec 64} (h : a.ule b = true) : a ≤ b := by
  simpa [BitVec.ule, BitVec.le_def] using h

private theorem bv_ule_f {a b : BitVec 64} (h : a.ule b = false) : ¬ (a ≤ b) := by
  simpa [BitVec.ule, BitVec.le_def] using h

private theorem bv_eq_t {a b : BitVec 64} (h : a = b) : (a == b) = true := beq_iff_eq.mpr h
private theorem bv_eq_f {a b : BitVec 64} (h : a ≠ b) : (a == b) = false := beq_false_of_ne h
private theorem bv_ne_t {a b : BitVec 64} (h : a ≠ b) : (a != b) = true := bne_iff_ne.mpr h
private theorem bv_ne_f {a b : BitVec 64} (h : a = b) : (a != b) = false := by simp [h]

private theorem b_f_ne {b : Bool} (h : b = false) : ¬ (b = true) := by simp [h]
private theorem b_or_tl {b1 b2 : Bool} (h : b1 = true) : (b1 || b2) = true := by simp [h]
private theorem b_or_tr {b1 b2 : Bool} (h : b2 = true) : (b1 || b2) = true := by simp [h]
private theorem b_or_f {b1 b2 : Bool} (h1 : b1 = false) (h2 : b2 = false) :
    ¬ ((b1 || b2) = true) := by simp [h1, h2]
private theorem b_and_t {b1 b2 : Bool} (h1 : b1 = true) (h2 : b2 = true) :
    (b1 && b2) = true := by simp [h1, h2]
private theorem b_and_fl {b1 b2 : Bool} (h1 : b1 = false) : ¬ ((b1 && b2) = true) := by simp [h1]
private theorem b_and_fr {b1 b2 : Bool} (h2 : b2 = false) : ¬ ((b1 && b2) = true) := by simp [h2]

private theorem dec_ult_t {a b : BitVec 64} (h : a.ult b = true) : decide (a < b) = true :=
  decide_eq_true (bv_ult_t h)

private theorem dec_ult_f {a b : BitVec 64} (h : a.ult b = false) : decide (a < b) = false :=
  decide_eq_false (bv_ult_f h)

private theorem sext0 : (0#32).signExtend 64 = 0#64 := rfl
private theorem sext1 : (1#32).signExtend 64 = 1#64 := rfl
private theorem sext2047 : (2047#32).signExtend 64 = 2047#64 := rfl

/-! ## 2. Core Helpers (`sf_shr_sticky`, `sf_round_pack`, `sf_sub`) -/

public theorem sf_shr_sticky_wp (Γ : Env) :
    ∀ xs m Q X, sfShrStickySpec xs m Q X → Func.wp Γ sf_shr_sticky.body xs m Q X := by
  rintro ⟨x, sh, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, sf_shr_sticky, sf_shr_sticky_body, sfShrStickySpec, sfPureSpec2] at hQ ⊢
  unfold sfShrSticky at hQ
  wp_unfold
  refine ⟨fun h0 => q_ite_t hQ (bv_eq_t h0), fun hne0 => ?_⟩
  have hQ := q_ite_f hQ (b_f_ne (bv_eq_f hne0))
  refine ⟨fun hge => ?_, fun hlt => ?_⟩
  · have hQ := q_ite_t hQ (bv_ule_t hge)
    refine wp_join_eq1 (if x != 0#64 then 1#64 else 0#64)
      (fun _ => by dsimp only [Blocks.get_here]; wp_unfold; simpa only [bne_iff_ne] using hQ)
      (fun J hJ => by
        wp_unfold
        refine ⟨fun hx => j_ite_t hJ (bv_ne_t hx), fun hx => j_ite_f hJ (b_f_ne (bv_ne_f hx))⟩)
  · have hQ := q_ite_f hQ (bv_ule_f hlt)
    let lost := x &&& ((1#64 <<< (sh.toNat % 64)) - 1#64)
    refine wp_join_eq1 (if lost != 0#64 then 1#64 else 0#64)
      (fun _ => by dsimp only [Blocks.get_here]; wp_unfold; simpa only [bne_iff_ne] using hQ)
      (fun J hJ => by
        wp_unfold
        refine ⟨fun hl => j_ite_t hJ (bv_ne_t hl), fun hl => j_ite_f hJ (b_f_ne (bv_ne_f hl))⟩)

private theorem sfRoundPack_step1_underflow {sign exp sig56 : BitVec 64}
    (hsigNe : sig56 ≠ 0#64) (hle : exp.sle 0#64 = true) (h56 : 56#64 < 1#64 - exp) :
    sfRoundPack sign exp sig56 = (sign &&& 1#64) <<< 63 := by
  unfold sfRoundPack
  simp only [bv_eq_f hsigNe, hle, h56, Bool.false_eq_true, ↓reduceIte]

private theorem sfRoundPack_step1_ok {sign exp sig56 : BitVec 64}
    (hsigNe : sig56 ≠ 0#64) (huf : (exp.sle 0#64 && decide (56#64 < 1#64 - exp)) = false) :
    let sbit := (sign &&& 1#64) <<< 63
    let exp1 := if exp.sle 0#64 then 1#64 else exp
    let sig1 := if exp.sle 0#64 then sfShrSticky sig56 (1#64 - exp) else sig56
    let grs := sig1 &&& 7#64
    let mant0 := sig1 >>> 3
    let mant1 :=
      if 4#64 < grs || (grs == 4#64 && (mant0 &&& 1#64) != 0#64) then mant0 + 1#64 else mant0
    let exp2 := if (1#64 <<< 53) ≤ mant1 then exp1 + 1#64 else exp1
    let mant2 := if (1#64 <<< 53) ≤ mant1 then mant1 >>> 1 else mant1
    sfRoundPack sign exp sig56 =
      if (2047#64).sle exp2 then sbit ||| sfPosInf
      else if exp2 == 1#64 && mant2 < (1#64 <<< 52) then sbit ||| mant2
      else sbit ||| (exp2 <<< 52) ||| (mant2 &&& sfFracMask) := by
  unfold sfRoundPack
  simp only [bv_eq_f hsigNe, Bool.false_eq_true, ↓reduceIte]
  by_cases hle : exp.sle 0#64 = true
  · have h56 : ¬ (56#64 < 1#64 - exp) := by
      simp only [hle, Bool.true_and, decide_eq_false_iff_not] at huf; exact huf
    simp only [hle, h56, ↓reduceIte, Bool.false_eq_true]
    split <;> (split <;> rfl)
  · have hleF : exp.sle 0#64 = false := Bool.eq_false_iff.mpr hle
    simp only [hleF, Bool.false_eq_true, ↓reduceIte]
    split <;> (split <;> rfl)

public theorem sf_round_pack_wp (Γ : Env) (hShr : Γ.Has "sf_shr_sticky" sfShrStickySpec) :
    ∀ xs m Q X, sfRoundPackSpec xs m Q X → Func.wp Γ sf_round_pack.body xs m Q X := by
  rintro ⟨sign, exp, sig56, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, sf_round_pack, sf_round_pack_body, sfRoundPackSpec, sfPureSpec3] at hQ ⊢
  wp_unfold
  refine ⟨fun hsig0 => ?_, fun hsigNe => ?_⟩
  · unfold sfRoundPack at hQ; exact q_ite_t hQ (bv_eq_t hsig0)
  · let underflow : Bool := exp.sle 0#64 && decide (56#64 < 1#64 - exp)
    let exp1 : BitVec 64 := if exp.sle 0#64 then 1#64 else exp
    let sig1 : BitVec 64 := if exp.sle 0#64 then sfShrSticky sig56 (1#64 - exp) else sig56
    refine wp_join_eq2_cond (underflow = false) exp1 sig1 (fun _ huf => ?_) (fun J hJ => ?_)
    · dsimp only [Blocks.get_here]
      have hQ1 := hQ
      rw [sfRoundPack_step1_ok hsigNe huf] at hQ1
      clear hQ huf
      wp_unfold
      let grs := sig1 &&& 7#64
      let mant0 := sig1 >>> 3
      let mant1 :=
        if 4#64 < grs || (grs == 4#64 && (mant0 &&& 1#64) != 0#64) then mant0 + 1#64 else mant0
      refine wp_join_eq1 mant1 (fun _ => ?_) (fun J1 hJ1 => ?_)
      · dsimp only [Blocks.get_here]
        let exp2 := if (1#64 <<< 53) ≤ mant1 then exp1 + 1#64 else exp1
        let mant2 := if (1#64 <<< 53) ≤ mant1 then mant1 >>> 1 else mant1
        refine wp_join_eq2 exp2 mant2 (fun _ => ?_) (fun J2 hJ2 => ?_)
        · dsimp only [Blocks.get_here]
          wp_unfold
          refine ⟨fun hovf => q_ite_t hQ1 hovf, fun hnoovf => ?_⟩
          have hQ2 := q_ite_f hQ1 (b_f_ne hnoovf)
          refine wp_join_pure_val
            (fun _ => ¬ ((exp2 == 1#64 && decide (mant2 < 1#64 <<< 52)) = true))
            (fun _ _ hnotSub => by
              dsimp only [Blocks.get_here]; wp_unfold; exact q_ite_f hQ2 hnotSub)
            (fun J3 hJ3 => ?_)
          wp_unfold
          refine ⟨fun he1 => ?_, fun hne1 => hJ3 () (b_and_fl (bv_eq_f hne1))⟩
          refine ⟨fun hlt52 => q_ite_t hQ2 (b_and_t (bv_eq_t he1) (dec_ult_t hlt52)),
            fun hge52 => hJ3 () (b_and_fr (dec_ult_f hge52))⟩
        · wp_unfold
          have hJ2' : J2 (if (1#64 <<< 53) ≤ mant1 then exp1 + 1#64 else exp1,
              if (1#64 <<< 53) ≤ mant1 then mant1 >>> 1 else mant1, ()) m := hJ2
          refine ⟨fun hge => j_ite2_t hJ2' (bv_ule_t hge),
            fun hlt => j_ite2_f hJ2' (bv_ule_f hlt)⟩
      · have hJ1' : J1 (if 4#64 < grs || (grs == 4#64 && (mant0 &&& 1#64) != 0#64) then mant0 + 1#64
            else mant0, ()) m := hJ1
        refine wp_join_pure_val
          (fun _ => (decide (4#64 < grs) || (grs == 4#64 && (mant0 &&& 1#64) != 0#64)) = true)
          (fun _ _ hru => by dsimp only [Blocks.get_here]; wp_unfold; exact j_ite_t hJ1' hru)
          (fun J1a hJ1a => ?_)
        wp_unfold
        refine ⟨fun hgt4 => hJ1a () (b_or_tl (dec_ult_t hgt4)), fun hle4 => ?_⟩
        refine ⟨fun heq4 => ?_, fun hne4 =>
          j_ite_f hJ1' (b_or_f (dec_ult_f hle4) (Bool.eq_false_iff.mpr (b_and_fl (bv_eq_f hne4))))⟩
        refine ⟨fun hodd => hJ1a () (b_or_tr (b_and_t (bv_eq_t heq4) (bv_ne_t hodd))),
          fun heven =>
            j_ite_f hJ1' (b_or_f (dec_ult_f hle4)
              (Bool.eq_false_iff.mpr (b_and_fr (bv_ne_f heven))))⟩
    · wp_unfold
      refine ⟨fun hle => ?_, fun hgt => ?_⟩
      · refine ⟨fun h56 => ?_, fun h56 => ?_⟩
        · rw [sfRoundPack_step1_underflow hsigNe hle (bv_ult_t h56)] at hQ; exact hQ
        · refine wp_call_pure2 hShr ?_
          wp_unfold
          have huf : underflow = false := Bool.and_eq_false_iff.mpr (Or.inr (dec_ult_f h56))
          have hJ' : J (if exp.sle 0#64 then 1#64 else exp,
              if exp.sle 0#64 then sfShrSticky sig56 (1#64 - exp) else sig56, ()) m := hJ huf
          exact j_ite2_t hJ' hle
      · have huf : underflow = false := Bool.and_eq_false_iff.mpr (Or.inl hgt)
        have hJ' : J (if exp.sle 0#64 then 1#64 else exp,
            if exp.sle 0#64 then sfShrSticky sig56 (1#64 - exp) else sig56, ()) m := hJ huf
        exact j_ite2_f hJ' (b_f_ne hgt)

public theorem sf_sub_wp (Γ : Env) (hAdd : Γ.Has "sf_add" sfAddSpec) :
    ∀ xs m Q X, sfSubSpec xs m Q X → Func.wp Γ sf_sub.body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, sf_sub, sf_sub_body, sfSubSpec, sfPureSpec2] at hQ ⊢
  wp_unfold
  refine wp_call_pure2 hAdd ?_
  wp_unfold
  exact hQ

/-! ## 3. Comparisons, Min/Max & Rounding -/

public theorem sf_beq_wp (Γ : Env) :
    ∀ xs m Q X, sfBeqSpec xs m Q X → Func.wp Γ sf_beq.body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, sf_beq, sf_beq_body, sfBeqSpec, sfPureSpec2] at hQ ⊢
  unfold sfBeq at hQ
  dsimp only [sfAbsMask, sfPosInf] at hQ
  wp_unfold
  refine ⟨fun hna => q_ite_t hQ (b_or_tl (dec_ult_t hna)), fun hfa => ?_⟩
  refine ⟨fun hnb => q_ite_t hQ (b_or_tr (dec_ult_t hnb)), fun hfb => ?_⟩
  have hQ := q_ite_f hQ (b_or_f (dec_ult_f hfa) (dec_ult_f hfb))
  refine ⟨fun heq => q_ite_t hQ (bv_eq_t heq), fun hne => ?_⟩
  have hQ := q_ite_f hQ (b_f_ne (bv_eq_f hne))
  refine ⟨fun hzA => ?_, fun hnzA => q_ite_f hQ (b_and_fl (bv_eq_f hnzA))⟩
  refine ⟨fun hzB => q_ite_t hQ (b_and_t (bv_eq_t hzA) (bv_eq_t hzB)),
    fun hnzB => q_ite_f hQ (b_and_fr (bv_eq_f hnzB))⟩

public theorem sf_lt_wp (Γ : Env) :
    ∀ xs m Q X, sfLtSpec xs m Q X → Func.wp Γ sf_lt.body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, sf_lt, sf_lt_body, sfLtSpec, sfPureSpec2] at hQ ⊢
  unfold sfLt at hQ
  dsimp only [sfAbsMask, sfPosInf] at hQ
  wp_unfold
  refine ⟨fun hna => q_ite_t hQ (b_or_tl (dec_ult_t hna)), fun hfa => ?_⟩
  refine ⟨fun hnb => q_ite_t hQ (b_or_tr (dec_ult_t hnb)), fun hfb => ?_⟩
  have hQ := q_ite_f hQ (b_or_f (dec_ult_f hfa) (dec_ult_f hfb))
  refine wp_join_pure_val
    (fun _ => ¬ (((a &&& 0x7FFFFFFFFFFFFFFF#64) == 0#64 &&
                  (b &&& 0x7FFFFFFFFFFFFFFF#64) == 0#64) = true))
    (fun _ _ hnz => ?_) (fun J hJ => ?_)
  · dsimp only [Blocks.get_here]
    have hQ := q_ite_f hQ hnz
    wp_unfold
    refine ⟨fun hsd => q_ite_t hQ (bv_ne_t hsd), fun hss => ?_⟩
    have hQ := q_ite_f hQ (b_f_ne (bv_ne_f hss))
    refine ⟨fun hs0 => ?_, fun hs1 => ?_⟩
    · have hQ := q_ite_t hQ (bv_eq_t hs0)
      refine wp_join_eq1 (if a < b then 1#64 else 0#64)
        (fun _ => by dsimp only [Blocks.get_here]; wp_unfold; exact hQ)
        (fun J1 hJ1 => by
          wp_unfold
          refine ⟨fun hlt => j_ite_t hJ1 (bv_ult_t hlt), fun hge => j_ite_f hJ1 (bv_ult_f hge)⟩)
    · have hQ := q_ite_f hQ (b_f_ne (bv_eq_f hs1))
      refine wp_join_eq1 (if b < a then 1#64 else 0#64)
        (fun _ => by dsimp only [Blocks.get_here]; wp_unfold; exact hQ)
        (fun J1 hJ1 => by
          wp_unfold
          refine ⟨fun hgt => j_ite_t hJ1 (bv_ult_t hgt), fun hle => j_ite_f hJ1 (bv_ult_f hle)⟩)
  · wp_unfold
    refine ⟨fun hzA => ?_, fun hnzA => hJ () (b_and_fl (bv_eq_f hnzA))⟩
    refine ⟨fun hzB => q_ite_t hQ (b_and_t (bv_eq_t hzA) (bv_eq_t hzB)),
      fun hnzB => hJ () (b_and_fr (bv_eq_f hnzB))⟩

public theorem sf_le_wp (Γ : Env) (hLt : Γ.Has "sf_lt" sfLtSpec) :
    ∀ xs m Q X, sfLeSpec xs m Q X → Func.wp Γ sf_le.body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, sf_le, sf_le_body, sfLeSpec, sfPureSpec2] at hQ ⊢
  unfold sfLe at hQ
  dsimp only [sfAbsMask, sfPosInf] at hQ
  wp_unfold
  refine ⟨fun hna => q_ite_t hQ (b_or_tl (dec_ult_t hna)), fun hfa => ?_⟩
  refine ⟨fun hnb => q_ite_t hQ (b_or_tr (dec_ult_t hnb)), fun hfb => ?_⟩
  have hQ := q_ite_f hQ (b_or_f (dec_ult_f hfa) (dec_ult_f hfb))
  refine ⟨fun heq => q_ite_t hQ (b_or_tl (bv_eq_t heq)), fun hne => ?_⟩
  refine wp_join_pure_val
    (fun _ => ¬ (((a == b) || ((a &&& 0x7FFFFFFFFFFFFFFF#64) == 0#64 &&
                               (b &&& 0x7FFFFFFFFFFFFFFF#64) == 0#64)) = true))
    (fun _ _ hnotEq => by
      dsimp only [Blocks.get_here]
      have hQ := q_ite_f hQ hnotEq
      refine wp_call_pure2 hLt ?_; wp_unfold; exact hQ)
    (fun J hJ => ?_)
  wp_unfold
  refine ⟨fun hzA => ?_, fun hnzA =>
    hJ () (b_or_f (bv_eq_f hne) (Bool.eq_false_iff.mpr (b_and_fl (bv_eq_f hnzA))))⟩
  refine ⟨fun hzB => q_ite_t hQ (b_or_tr (b_and_t (bv_eq_t hzA) (bv_eq_t hzB))),
    fun hnzB => hJ () (b_or_f (bv_eq_f hne) (Bool.eq_false_iff.mpr (b_and_fr (bv_eq_f hnzB))))⟩

public theorem sf_fmin_wp (Γ : Env) (hLt : Γ.Has "sf_lt" sfLtSpec) :
    ∀ xs m Q X, sfFminSpec xs m Q X → Func.wp Γ sf_fmin.body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, sf_fmin, sf_fmin_body, sfFminSpec, sfPureSpec2] at hQ ⊢
  unfold sfFmin at hQ
  dsimp only [sfAbsMask, sfPosInf, sfQNaN] at hQ
  wp_unfold
  refine ⟨fun hna => ?_, fun hfa => ?_⟩
  · have hQ := q_ite_t hQ (bv_ult_t hna)
    refine wp_join_eq1 (if 0x7FF0000000000000#64 < (b &&& 0x7FFFFFFFFFFFFFFF#64) then
        0x7FF8000000000000#64 else b)
      (fun _ => by dsimp only [Blocks.get_here]; wp_unfold; exact hQ)
      (fun J hJ => by
        wp_unfold
        refine ⟨fun hnb => j_ite_t hJ (bv_ult_t hnb), fun hfb => j_ite_f hJ (bv_ult_f hfb)⟩)
  · have hQ := q_ite_f hQ (bv_ult_f hfa)
    refine ⟨fun hnb => q_ite_t hQ (bv_ult_t hnb), fun hfb => ?_⟩
    have hQ := q_ite_f hQ (bv_ult_f hfb)
    refine wp_join_pure_val
      (fun _ => ¬ (((a &&& 0x7FFFFFFFFFFFFFFF#64) == 0#64 &&
                    (b &&& 0x7FFFFFFFFFFFFFFF#64) == 0#64) = true))
      (fun _ _ hnz => by
        dsimp only [Blocks.get_here]
        have hQ := q_ite_f hQ hnz
        refine wp_join_eq1 (if sfLt a b != 0#64 then a else b)
          (fun _ => by dsimp only [Blocks.get_here]; wp_unfold; simpa only [bne_iff_ne] using hQ)
          (fun J1 hJ1 => by
            refine wp_call_pure2 hLt ?_
            wp_unfold
            refine ⟨fun hlt => j_ite_t hJ1 (bv_ne_t hlt),
              fun hge => j_ite_f hJ1 (b_f_ne (bv_ne_f hge))⟩))
      (fun J hJ => ?_)
    wp_unfold
    refine ⟨fun hzA => ?_, fun hnzA => hJ () (b_and_fl (bv_eq_f hnzA))⟩
    refine ⟨fun hzB => q_ite_t hQ (b_and_t (bv_eq_t hzA) (bv_eq_t hzB)),
      fun hnzB => hJ () (b_and_fr (bv_eq_f hnzB))⟩

public theorem sf_fmax_wp (Γ : Env) (hLt : Γ.Has "sf_lt" sfLtSpec) :
    ∀ xs m Q X, sfFmaxSpec xs m Q X → Func.wp Γ sf_fmax.body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, sf_fmax, sf_fmax_body, sfFmaxSpec, sfPureSpec2] at hQ ⊢
  unfold sfFmax at hQ
  dsimp only [sfAbsMask, sfPosInf, sfQNaN] at hQ
  wp_unfold
  refine ⟨fun hna => ?_, fun hfa => ?_⟩
  · have hQ := q_ite_t hQ (bv_ult_t hna)
    refine wp_join_eq1 (if 0x7FF0000000000000#64 < (b &&& 0x7FFFFFFFFFFFFFFF#64) then
        0x7FF8000000000000#64 else b)
      (fun _ => by dsimp only [Blocks.get_here]; wp_unfold; exact hQ)
      (fun J hJ => by
        wp_unfold
        refine ⟨fun hnb => j_ite_t hJ (bv_ult_t hnb), fun hfb => j_ite_f hJ (bv_ult_f hfb)⟩)
  · have hQ := q_ite_f hQ (bv_ult_f hfa)
    refine ⟨fun hnb => q_ite_t hQ (bv_ult_t hnb), fun hfb => ?_⟩
    have hQ := q_ite_f hQ (bv_ult_f hfb)
    refine wp_join_pure_val
      (fun _ => ¬ (((a &&& 0x7FFFFFFFFFFFFFFF#64) == 0#64 &&
                    (b &&& 0x7FFFFFFFFFFFFFFF#64) == 0#64) = true))
      (fun _ _ hnz => by
        dsimp only [Blocks.get_here]
        have hQ := q_ite_f hQ hnz
        refine wp_join_eq1 (if sfLt a b != 0#64 then b else a)
          (fun _ => by dsimp only [Blocks.get_here]; wp_unfold; simpa only [bne_iff_ne] using hQ)
          (fun J1 hJ1 => by
            refine wp_call_pure2 hLt ?_
            wp_unfold
            refine ⟨fun hlt => j_ite_t hJ1 (bv_ne_t hlt),
              fun hge => j_ite_f hJ1 (b_f_ne (bv_ne_f hge))⟩))
      (fun J hJ => ?_)
    wp_unfold
    refine ⟨fun hzA => ?_, fun hnzA => hJ () (b_and_fl (bv_eq_f hnzA))⟩
    refine ⟨fun hzB => q_ite_t hQ (b_and_t (bv_eq_t hzA) (bv_eq_t hzB)),
      fun hnzB => hJ () (b_and_fr (bv_eq_f hnzB))⟩

public theorem sf_floor_wp (Γ : Env) :
    ∀ xs m Q X, sfFloorSpec xs m Q X → Func.wp Γ sf_floor.body xs m Q X := by
  rintro ⟨a, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, sf_floor, sf_floor_body, sfFloorSpec, sfPureSpec1] at hQ ⊢
  unfold sfFloor at hQ
  dsimp only [sfAbsMask, sfPosInf, sfQNaN] at hQ
  wp_unfold
  refine ⟨fun hna => q_ite_t hQ (bv_ult_t hna), fun hfa => ?_⟩
  have hQ := q_ite_f hQ (bv_ult_f hfa)
  refine ⟨fun hz => q_ite_t hQ (b_or_tl (bv_eq_t hz)), fun hnz => ?_⟩
  refine ⟨fun hinf => q_ite_t hQ (b_or_tr (bv_eq_t hinf)), fun hfin => ?_⟩
  have hQ := q_ite_f hQ (b_or_f (bv_eq_f hnz) (bv_eq_f hfin))
  refine ⟨fun hege => q_ite_t hQ (bv_ule_t hege), fun helt => ?_⟩
  have hQ := q_ite_f hQ (bv_ule_f helt)
  refine ⟨fun hlt1 => ?_, fun hge1 => ?_⟩
  · have hQ := q_ite_t hQ (bv_ult_t hlt1)
    refine wp_join_eq1 (if (a >>> 63) == 0#64 then 0#64 else 0xBFF0000000000000#64)
      (fun _ => by dsimp only [Blocks.get_here]; wp_unfold; simpa only [beq_iff_eq] using hQ)
      (fun J hJ => by
        wp_unfold
        refine ⟨fun hs0 => j_ite_t hJ (bv_eq_t hs0), fun hs1 => j_ite_f hJ (b_f_ne (bv_eq_f hs1))⟩)
  · have hQ := q_ite_f hQ (bv_ult_f hge1)
    refine ⟨fun hfr0 => q_ite_t hQ (bv_eq_t hfr0), fun hfrNe => ?_⟩
    have hQ := q_ite_f hQ (b_f_ne (bv_eq_f hfrNe))
    refine ⟨fun hs0 => q_ite_t hQ (bv_eq_t hs0), fun hs1 => q_ite_f hQ (b_f_ne (bv_eq_f hs1))⟩

public theorem sf_ceil_wp (Γ : Env) (hFl : Γ.Has "sf_floor" sfFloorSpec) :
    ∀ xs m Q X, sfCeilSpec xs m Q X → Func.wp Γ sf_ceil.body xs m Q X := by
  rintro ⟨a, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, sf_ceil, sf_ceil_body, sfCeilSpec, sfPureSpec1] at hQ ⊢
  unfold sfCeil at hQ
  dsimp only [sfAbsMask, sfPosInf, sfQNaN, sfSignMask] at hQ
  wp_unfold
  refine ⟨fun hna => q_ite_t hQ (bv_ult_t hna), fun hfa => ?_⟩
  have hQ := q_ite_f hQ (bv_ult_f hfa)
  refine wp_call_pure1 hFl ?_; wp_unfold; exact hQ

public theorem sf_round_wp (Γ : Env) :
    ∀ xs m Q X, sfRoundSpec xs m Q X → Func.wp Γ sf_round.body xs m Q X := by
  rintro ⟨a, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, sf_round, sf_round_body, sfRoundSpec, sfPureSpec1] at hQ ⊢
  unfold sfRound at hQ
  dsimp only [sfAbsMask, sfPosInf, sfQNaN, sfSignMask] at hQ
  wp_unfold
  refine ⟨fun hna => q_ite_t hQ (bv_ult_t hna), fun hfa => ?_⟩
  have hQ := q_ite_f hQ (bv_ult_f hfa)
  refine ⟨fun hz => q_ite_t hQ (b_or_tl (bv_eq_t hz)), fun hnz => ?_⟩
  refine ⟨fun hinf => q_ite_t hQ (b_or_tr (bv_eq_t hinf)), fun hfin => ?_⟩
  have hQ := q_ite_f hQ (b_or_f (bv_eq_f hnz) (bv_eq_f hfin))
  refine ⟨fun hege => q_ite_t hQ (bv_ule_t hege), fun helt => ?_⟩
  have hQ := q_ite_f hQ (bv_ule_f helt)
  refine ⟨fun hlt => q_ite_t hQ (bv_ult_t hlt), fun hge => ?_⟩
  have hQ := q_ite_f hQ (bv_ult_f hge)
  refine ⟨fun heq => q_ite_t hQ (bv_eq_t heq), fun hne => q_ite_f hQ (b_f_ne (bv_eq_f hne))⟩

/-! ## 4. Integer Conversions & 128-Bit Multiply Helpers -/

public theorem sf_to_u64_wp (Γ : Env) :
    ∀ xs m Q X, sfToU64Spec xs m Q X → Func.wp Γ sf_to_u64.body xs m Q X := by
  rintro ⟨a, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, sf_to_u64, sf_to_u64_body, sfToU64Spec, sfPureSpec1] at hQ ⊢
  unfold sfToU64 at hQ
  dsimp only [sfAbsMask, sfPosInf, sfFracMask] at hQ
  wp_unfold
  refine ⟨fun hna => q_ite_t hQ (bv_ult_t hna), fun hfa => ?_⟩
  have hQ := q_ite_f hQ (bv_ult_f hfa)
  refine ⟨fun hneg => q_ite_t hQ (bv_ne_t hneg), fun hpos => ?_⟩
  have hQ := q_ite_f hQ (b_f_ne (bv_ne_f hpos))
  refine ⟨fun hlt => q_ite_t hQ (bv_ult_t hlt), fun hge => ?_⟩
  have hQ := q_ite_f hQ (bv_ult_f hge)
  refine ⟨fun hovf => q_ite_t hQ (bv_ule_t hovf), fun hno => ?_⟩
  have hQ := q_ite_f hQ (bv_ule_f hno)
  refine ⟨fun hub => q_ite_t hQ (bv_ule_t hub), fun hub => q_ite_f hQ (bv_ule_f hub)⟩

public theorem sf_to_i64_wp (Γ : Env) :
    ∀ xs m Q X, sfToI64Spec xs m Q X → Func.wp Γ sf_to_i64.body xs m Q X := by
  rintro ⟨a, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, sf_to_i64, sf_to_i64_body, sfToI64Spec, sfPureSpec1] at hQ ⊢
  unfold sfToI64 at hQ
  dsimp only [sfAbsMask, sfPosInf, sfFracMask] at hQ
  wp_unfold
  refine ⟨fun hna => q_ite_t hQ (bv_ult_t hna), fun hfa => ?_⟩
  have hQ := q_ite_f hQ (bv_ult_f hfa)
  refine ⟨fun hlt => q_ite_t hQ (bv_ult_t hlt), fun hge => ?_⟩
  have hQ := q_ite_f hQ (bv_ult_f hge)
  refine ⟨fun hovf => ?_, fun hno => ?_⟩
  · have hQ := q_ite_t hQ (bv_ule_t hovf)
    refine wp_join_eq1 (if (a >>> 63) == 0#64 then 0x7FFFFFFFFFFFFFFF#64 else 0x8000000000000000#64)
      (fun _ => by dsimp only [Blocks.get_here]; wp_unfold; simpa only [beq_iff_eq] using hQ)
      (fun J hJ => by
        wp_unfold
        refine ⟨fun hs0 => j_ite_t hJ (bv_eq_t hs0), fun hs1 => j_ite_f hJ (b_f_ne (bv_eq_f hs1))⟩)
  · have hQ := q_ite_f hQ (bv_ule_f hno)
    let mant := (1#64 <<< 52) ||| (a &&& 0x000FFFFFFFFFFFFF#64)
    let ub := ((a >>> 52) &&& 0x7FF#64) - 1023#64
    let mag := if 52#64 ≤ ub then mant <<< ((ub - 52#64).toNat % 64)
      else mant >>> ((52#64 - ub).toNat % 64)
    refine wp_join_eq1 mag (fun _ => ?_) (fun J hJ => ?_)
    · dsimp only [Blocks.get_here]
      refine wp_join_eq1 (if (a >>> 63) == 0#64 then mag else 0#64 - mag)
        (fun _ => by dsimp only [Blocks.get_here]; wp_unfold; simpa only [beq_iff_eq] using hQ)
        (fun J1 hJ1 => by
          wp_unfold
          refine ⟨fun hs0 => j_ite_t hJ1 (bv_eq_t hs0),
            fun hs1 => j_ite_f hJ1 (b_f_ne (bv_eq_f hs1))⟩)
    · wp_unfold
      have hJ' : J (if 52#64 ≤ ub then mant <<< ((ub - 52#64).toNat % 64)
           else mant >>> ((52#64 - ub).toNat % 64), ()) m := hJ
      refine ⟨fun hub => j_ite_t hJ' (bv_ule_t hub), fun hub => j_ite_f hJ' (bv_ule_f hub)⟩

public theorem sf_of_u64_wp (Γ : Env)
    (hShr : Γ.Has "sf_shr_sticky" sfShrStickySpec)
    (hRp : Γ.Has "sf_round_pack" sfRoundPackSpec) :
    ∀ xs m Q X, sfOfU64Spec xs m Q X → Func.wp Γ sf_of_u64.body xs m Q X := by
  rintro ⟨a, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, sf_of_u64, sf_of_u64_body, sfOfU64Spec, sfPureSpec1] at hQ ⊢
  unfold sfOfU64 at hQ
  wp_unfold
  refine ⟨fun h0 => q_ite_t hQ (bv_eq_t h0), fun hne => ?_⟩
  have hQ := q_ite_f hQ (b_f_ne (bv_eq_f hne))
  let msb := 63#64 - a.clz
  let sig56 := if msb ≤ 55#64 then a <<< ((55#64 - msb).toNat % 64) else sfShrSticky a (msb - 55#64)
  refine wp_join_eq1 sig56 (fun _ => ?_) (fun J hJ => ?_)
  · dsimp only [Blocks.get_here]
    refine wp_call_pure3 hRp ?_; wp_unfold; exact hQ
  · wp_unfold
    have hJ' : J (if msb ≤ 55#64 then a <<< ((55#64 - msb).toNat % 64)
        else sfShrSticky a (msb - 55#64), ()) m := hJ
    refine ⟨fun hle => j_ite_t hJ' (bv_ule_t hle), fun hgt => ?_⟩
    refine wp_call_pure2 hShr ?_; wp_unfold
    exact j_ite_f hJ' (bv_ule_f hgt)

public theorem sf_mul192x64_wp (Γ : Env) :
    ∀ xs m Q X, sfMul192x64Spec xs m Q X → Func.wp Γ sf_mul192x64.body xs m Q X := by
  rintro ⟨a2, a1, a0, b, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, sf_mul192x64, sf_mul192x64_body, sfMul192x64Spec, sfPureSpec4_4,
    sfMul192x64, sfAddc64] at hQ ⊢
  wp_unfold_all
  exact hQ

public theorem sf_mul192_norm_wp (Γ : Env)
    (hMul64 : Γ.Has "sf_mul192x64" sfMul192x64Spec) :
    ∀ xs m Q X, sfMul192NormSpec xs m Q X → Func.wp Γ sf_mul192_norm.body xs m Q X := by
  rintro ⟨a2, a1, a0, b2, b1, b0, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, sf_mul192_norm, sf_mul192_norm_body, sfMul192NormSpec,
    sfPureSpec6_4] at hQ ⊢
  unfold sfMul192Norm at hQ
  refine wp_call_pure4_4 hMul64 ?_
  refine wp_call_pure4_4 hMul64 ?_
  dsimp only [Arg.val]
  generalize sfMul192x64 a2 a1 a0 b0 = h at hQ ⊢
  generalize sfMul192x64 a2 a1 a0 b1 = v at hQ ⊢
  wp_unfold_all
  refine wp_call_pure4_4 hMul64 ?_
  dsimp only [Arg.val]
  generalize sfMul192x64 a2 a1 a0 b2 = w at hQ ⊢
  wp_unfold_all
  dsimp only [sfAddc64] at hQ
  refine ⟨fun hge => ?_, fun hlt => ?_⟩
  · split at hQ
    · exact hQ
    · rename_i hnot; exact absurd (bv_ule_t hge) hnot
  · split at hQ
    · rename_i hle; exact absurd hle (bv_ule_f hlt)
    · exact hQ

/-! ## 5. Arithmetic (`sf_add`, `sf_mul`, `sf_div`) & Dispatchers (`lcnf_float_*`) -/

private theorem wp_join_eq4 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64}
    {bodies : Tup Cont [[i64, i64, i64, i64]] → Blocks Val Cont rs [[i64, i64, i64, i64]]}
    {entry : Tup Cont [[i64, i64, i64, i64]] → Expr Val Cont rs}
    (v1 v2 v3 v4 : BitVec 64)
    (hbody : ∀ (J : Cont [i64, i64, i64, i64]),
      wp Γ Q X (Blocks.get (bodies (J, ())) .here (v1, v2, v3, v4, ())) m)
    (hentry : ∀ (J : Cont [i64, i64, i64, i64]),
      J (v1, v2, v3, v4, ()) m → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[i64, i64, i64, i64]]) bodies entry) m :=
  wp_join_pure_val (fun vs => vs = (v1, v2, v3, v4, ()))
    (fun J _ h => h ▸ hbody J)
    (fun J hJ => hentry J (hJ _ rfl))

private theorem j_ite4_t {J : Cont [i64, i64, i64, i64]} {m : Mem 64} {c : Prop} [Decidable c]
    {t1 e1 t2 e2 t3 e3 t4 e4 : BitVec 64}
    (hJ : J (if c then t1 else e1, if c then t2 else e2,
             if c then t3 else e3, if c then t4 else e4, ()) m) (h : c) :
    J (t1, t2, t3, t4, ()) m := by
  simp only [h, ↓reduceIte] at hJ; exact hJ

private theorem j_ite4_f {J : Cont [i64, i64, i64, i64]} {m : Mem 64} {c : Prop} [Decidable c]
    {t1 e1 t2 e2 t3 e3 t4 e4 : BitVec 64}
    (hJ : J (if c then t1 else e1, if c then t2 else e2,
             if c then t3 else e3, if c then t4 else e4, ()) m) (h : ¬ c) :
    J (e1, e2, e3, e4, ()) m := by
  simp only [h, ↓reduceIte] at hJ; exact hJ

private theorem bv64_mul8_eq_shl3 (v : BitVec 64) :
    BitVec.ofNat 64 (8 * v.toNat) = v <<< 3 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    show (2 ^ 3 : Nat) = 8 from rfl, Nat.mul_comm]

private theorem sfAdd_body_eq {a b : BitVec 64}
    (hfa : ¬ (sfPosInf < (a &&& sfAbsMask))) (hfb : ¬ (sfPosInf < (b &&& sfAbsMask)))
    (hia : (a &&& sfAbsMask) ≠ sfPosInf) (hib : (b &&& sfAbsMask) ≠ sfPosInf)
    (hza : (a &&& sfAbsMask) ≠ 0#64) (hzb : (b &&& sfAbsMask) ≠ 0#64) :
    let absA := a &&& sfAbsMask
    let absB := b &&& sfAbsMask
    let sa0 := a >>> 63
    let sb0 := b >>> 63
    let a1 := if absA < absB then b else a
    let b1 := if absA < absB then a else b
    let sa := if absA < absB then sb0 else sa0
    let sb := if absA < absB then sa0 else sb0
    let ea := (a1 >>> 52) &&& 0x7FF#64
    let eb := (b1 >>> 52) &&& 0x7FF#64
    let fa := a1 &&& sfFracMask
    let fb := b1 &&& sfFracMask
    let ma := if ea == 0#64 then fa <<< 3 else ((1#64 <<< 52) ||| fa) <<< 3
    let mb0 := if eb == 0#64 then fb <<< 3 else ((1#64 <<< 52) ||| fb) <<< 3
    let effEa := if ea == 0#64 then 1#64 else ea
    let effEb := if eb == 0#64 then 1#64 else eb
    let mb := sfShrSticky mb0 (effEa - effEb)
    sfAdd a b =
      if sa == sb then
        let sum0 := ma + mb
        let exp1 := if (1#64 <<< 56) ≤ sum0 then effEa + 1#64 else effEa
        let sum1 := if (1#64 <<< 56) ≤ sum0 then (sum0 >>> 1) ||| (sum0 &&& 1#64) else sum0
        sfRoundPack sa exp1 sum1
      else
        let d := ma - mb
        if d == 0#64 then 0#64
        else
          let lz := d.clz
          if lz ≤ 8#64 then sfRoundPack sa effEa d
          else
            let sh := lz - 8#64
            if sh < effEa then sfRoundPack sa (effEa - sh) (d <<< (sh.toNat % 64))
            else sfRoundPack sa 1#64 (d <<< ((effEa - 1#64).toNat % 64)) := by
  unfold sfAdd
  simp only [hfa, hfb, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    bv_eq_f hia, bv_eq_f hib, bv_eq_f hza, bv_eq_f hzb, Bool.false_and]
  by_cases hlt : (a &&& sfAbsMask) < (b &&& sfAbsMask)
  · simp only [hlt, ↓reduceIte]
    by_cases hss : ((b >>> 63) == (a >>> 63)) = true
    · simp only [hss, ↓reduceIte]
      by_cases hcarry : (1#64 <<< 56) ≤
          ((if ((b >>> 52) &&& 0x7FF#64) == 0#64 then (b &&& sfFracMask) <<< 3
            else ((1#64 <<< 52) ||| (b &&& sfFracMask)) <<< 3) +
           sfShrSticky (if ((a >>> 52) &&& 0x7FF#64) == 0#64 then (a &&& sfFracMask) <<< 3
            else ((1#64 <<< 52) ||| (a &&& sfFracMask)) <<< 3)
            ((if ((b >>> 52) &&& 0x7FF#64) == 0#64 then 1#64 else (b >>> 52) &&& 0x7FF#64) -
             (if ((a >>> 52) &&& 0x7FF#64) == 0#64 then 1#64 else (a >>> 52) &&& 0x7FF#64)))
      · simp only [hcarry, ↓reduceIte]
      · simp only [hcarry, ↓reduceIte]
    · simp only [Bool.eq_false_iff.mpr hss, Bool.false_eq_true, ↓reduceIte]
  · simp only [hlt, ↓reduceIte]
    by_cases hss : ((a >>> 63) == (b >>> 63)) = true
    · simp only [hss, ↓reduceIte]
      by_cases hcarry : (1#64 <<< 56) ≤
          ((if ((a >>> 52) &&& 0x7FF#64) == 0#64 then (a &&& sfFracMask) <<< 3
            else ((1#64 <<< 52) ||| (a &&& sfFracMask)) <<< 3) +
           sfShrSticky (if ((b >>> 52) &&& 0x7FF#64) == 0#64 then (b &&& sfFracMask) <<< 3
            else ((1#64 <<< 52) ||| (b &&& sfFracMask)) <<< 3)
            ((if ((a >>> 52) &&& 0x7FF#64) == 0#64 then 1#64 else (a >>> 52) &&& 0x7FF#64) -
             (if ((b >>> 52) &&& 0x7FF#64) == 0#64 then 1#64 else (b >>> 52) &&& 0x7FF#64)))
      · simp only [hcarry, ↓reduceIte]
      · simp only [hcarry, ↓reduceIte]
    · simp only [Bool.eq_false_iff.mpr hss, Bool.false_eq_true, ↓reduceIte]

public theorem sf_add_wp (Γ : Env)
    (hShr : Γ.Has "sf_shr_sticky" sfShrStickySpec)
    (hRp : Γ.Has "sf_round_pack" sfRoundPackSpec) :
    ∀ xs m Q X, sfAddSpec xs m Q X → Func.wp Γ sf_add.body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, sf_add, sf_add_body, sfAddSpec, sfPureSpec2] at hQ ⊢
  wp_unfold
  refine ⟨fun hna => by unfold sfAdd at hQ; exact q_ite_t hQ (b_or_tl (dec_ult_t hna)),
    fun hfa => ?_⟩
  refine ⟨fun hnb => by unfold sfAdd at hQ; exact q_ite_t hQ (b_or_tr (dec_ult_t hnb)),
    fun hfb => ?_⟩
  have hQ0 := hQ
  unfold sfAdd at hQ0
  have hQ0 := q_ite_f hQ0 (b_or_f (dec_ult_f hfa) (dec_ult_f hfb))
  refine ⟨fun hia => ?_, fun hnia => ?_⟩
  · have hQ0 := q_ite_t hQ0 (bv_eq_t hia)
    refine ⟨fun hib => ?_, fun hnib => q_ite_f hQ0 (b_and_fl (bv_eq_f hnib))⟩
    refine ⟨fun hsd => q_ite_t hQ0 (b_and_t (bv_eq_t hib) (bv_ne_t hsd)),
      fun hss => q_ite_f hQ0 (b_and_fr (bv_ne_f hss))⟩
  · have hQ0 := q_ite_f hQ0 (b_f_ne (bv_eq_f hnia))
    refine ⟨fun hib => q_ite_t hQ0 (bv_eq_t hib), fun hnib => ?_⟩
    have hQ0 := q_ite_f hQ0 (b_f_ne (bv_eq_f hnib))
    refine wp_join_pure_val
      (fun _ => ¬ (((a &&& sfAbsMask) == 0#64 && (b &&& sfAbsMask) == 0#64) = true))
      (fun _ _ hnotBothZ => ?_) (fun J0 hJ0 => ?_)
    · dsimp only [Blocks.get_here]
      have hQ0 := q_ite_f hQ0 hnotBothZ
      wp_unfold
      refine ⟨fun hza => q_ite_t hQ0 (bv_eq_t hza), fun hnza => ?_⟩
      have hQ0 := q_ite_f hQ0 (b_f_ne (bv_eq_f hnza))
      refine ⟨fun hzb => q_ite_t hQ0 (bv_eq_t hzb), fun hnzb => ?_⟩
      clear hQ0 hnotBothZ
      have hQ1 := hQ
      rw [sfAdd_body_eq (bv_ult_f hfa) (bv_ult_f hfb) hnia hnib hnza hnzb] at hQ1
      clear hQ
      let absA := a &&& sfAbsMask
      let absB := b &&& sfAbsMask
      let sa0 := a >>> 63
      let sb0 := b >>> 63
      let a1 := if absA < absB then b else a
      let b1 := if absA < absB then a else b
      let sa := if absA < absB then sb0 else sa0
      let sb := if absA < absB then sa0 else sb0
      refine wp_join_eq4 a1 b1 sa sb (fun _ => ?_) (fun J1 hJ1 => ?_)
      · dsimp only [Blocks.get_here]
        wp_unfold
        let ea := (a1 >>> 52) &&& 0x7FF#64
        let eb := (b1 >>> 52) &&& 0x7FF#64
        let fa := a1 &&& sfFracMask
        let fb := b1 &&& sfFracMask
        let ma := if ea == 0#64 then fa <<< 3 else ((1#64 <<< 52) ||| fa) <<< 3
        let mb0 := if eb == 0#64 then fb <<< 3 else ((1#64 <<< 52) ||| fb) <<< 3
        let effEa := if ea == 0#64 then 1#64 else ea
        let effEb := if eb == 0#64 then 1#64 else eb
        refine wp_join_eq1 ma (fun _ => ?_) (fun Jma hJma => ?_)
        · dsimp only [Blocks.get_here]
          refine wp_join_eq1 mb0 (fun _ => ?_) (fun Jmb hJmb => ?_)
          · dsimp only [Blocks.get_here]
            refine wp_join_eq1 effEa (fun _ => ?_) (fun Jea hJea => ?_)
            · dsimp only [Blocks.get_here]
              refine wp_join_eq1 effEb (fun _ => ?_) (fun Jeb hJeb => ?_)
              · dsimp only [Blocks.get_here]
                wp_unfold
                refine wp_call_pure2 hShr ?_
                wp_unfold
                let mb := sfShrSticky mb0 (effEa - effEb)
                refine ⟨fun hss => ?_, fun hsd => ?_⟩
                · have hQ2 := q_ite_t hQ1 (bv_eq_t hss)
                  let sum0 := ma + mb
                  let exp1 := if (1#64 <<< 56) ≤ sum0 then effEa + 1#64 else effEa
                  let sum1 :=
                    if (1#64 <<< 56) ≤ sum0 then (sum0 >>> 1) ||| (sum0 &&& 1#64) else sum0
                  refine wp_join_eq2 sum1 exp1 (fun _ => ?_) (fun Js hJs => ?_)
                  · dsimp only [Blocks.get_here]
                    refine wp_call_pure3 hRp ?_; wp_unfold; exact hQ2
                  · wp_unfold
                    have hJs' : Js
                        (if (1#64 <<< 56) ≤ sum0 then (sum0 >>> 1) ||| (sum0 &&& 1#64) else sum0,
                         if (1#64 <<< 56) ≤ sum0 then effEa + 1#64 else effEa, ()) m := hJs
                    refine ⟨fun hge => j_ite2_t hJs' (bv_ule_t hge),
                      fun hlt => j_ite2_f hJs' (bv_ule_f hlt)⟩
                · have hQ2 := q_ite_f hQ1 (b_f_ne (bv_eq_f hsd))
                  refine ⟨fun hd0 => q_ite_t hQ2 (bv_eq_t hd0), fun hdNe => ?_⟩
                  have hQ2 := q_ite_f hQ2 (b_f_ne (bv_eq_f hdNe))
                  refine ⟨fun hlz => ?_, fun hlz => ?_⟩
                  · have hQ2 := q_ite_t hQ2 (bv_ule_t hlz)
                    refine wp_call_pure3 hRp ?_; wp_unfold; exact hQ2
                  · have hQ2 := q_ite_f hQ2 (bv_ule_f hlz)
                    refine ⟨fun hgt => ?_, fun hle => ?_⟩
                    · have hQ2 := q_ite_t hQ2 (bv_ult_t hgt)
                      refine wp_call_pure3 hRp ?_; wp_unfold; exact hQ2
                    · have hQ2 := q_ite_f hQ2 (bv_ult_f hle)
                      refine wp_call_pure3 hRp ?_; wp_unfold; exact hQ2
              · wp_unfold
                have hJeb' : Jeb (if eb == 0#64 then 1#64 else eb, ()) m := hJeb
                refine ⟨fun h0 => j_ite_t hJeb' (bv_eq_t h0),
                  fun hne => j_ite_f hJeb' (b_f_ne (bv_eq_f hne))⟩
            · wp_unfold
              have hJea' : Jea (if ea == 0#64 then 1#64 else ea, ()) m := hJea
              refine ⟨fun h0 => j_ite_t hJea' (bv_eq_t h0),
                fun hne => j_ite_f hJea' (b_f_ne (bv_eq_f hne))⟩
          · wp_unfold
            have hJmb' :
                Jmb (if eb == 0#64 then fb <<< 3 else ((1#64 <<< 52) ||| fb) <<< 3, ()) m :=
              hJmb
            refine ⟨fun h0 => by rw [bv64_mul8_eq_shl3]; exact j_ite_t hJmb' (bv_eq_t h0),
              fun hne => by rw [bv64_mul8_eq_shl3]; exact j_ite_f hJmb' (b_f_ne (bv_eq_f hne))⟩
        · wp_unfold
          have hJma' : Jma (if ea == 0#64 then fa <<< 3 else ((1#64 <<< 52) ||| fa) <<< 3, ()) m :=
            hJma
          refine ⟨fun h0 => by rw [bv64_mul8_eq_shl3]; exact j_ite_t hJma' (bv_eq_t h0),
            fun hne => by rw [bv64_mul8_eq_shl3]; exact j_ite_f hJma' (b_f_ne (bv_eq_f hne))⟩
      · wp_unfold
        have hJ1' : J1 (if absA < absB then b else a, if absA < absB then a else b,
            if absA < absB then sb0 else sa0, if absA < absB then sa0 else sb0, ()) m := hJ1
        refine ⟨fun hlt => j_ite4_t hJ1' (bv_ult_t hlt),
          fun hge => j_ite4_f hJ1' (bv_ult_f hge)⟩
    · wp_unfold
      refine ⟨fun hza => ?_, fun hnza => hJ0 () (b_and_fl (bv_eq_f hnza))⟩
      refine ⟨fun hzb => q_ite_t hQ0 (b_and_t (bv_eq_t hza) (bv_eq_t hzb)),
        fun hnzb => hJ0 () (b_and_fr (bv_eq_f hnzb))⟩

private theorem sfMul_body_eq {a b : BitVec 64}
    (hfa : ¬ (sfPosInf < (a &&& sfAbsMask))) (hfb : ¬ (sfPosInf < (b &&& sfAbsMask)))
    (hia : (a &&& sfAbsMask) ≠ sfPosInf) (hib : (b &&& sfAbsMask) ≠ sfPosInf)
    (hza : (a &&& sfAbsMask) ≠ 0#64) (hzb : (b &&& sfAbsMask) ≠ 0#64) :
    let s := (a ^^^ b) >>> 63
    let eaRaw := (a >>> 52) &&& 0x7FF#64
    let ebRaw := (b >>> 52) &&& 0x7FF#64
    let fa := a &&& sfFracMask
    let fb := b &&& sfFracMask
    let ea := if eaRaw == 0#64 then BitVec.ofInt 64 (-1022) - (fa.clz - 11#64) else eaRaw - 1023#64
    let ma := if eaRaw == 0#64 then fa <<< (fa.clz.toNat % 64) else ((1#64 <<< 52) ||| fa) <<< 11
    let eb := if ebRaw == 0#64 then BitVec.ofInt 64 (-1022) - (fb.clz - 11#64) else ebRaw - 1023#64
    let mb := if ebRaw == 0#64 then fb <<< (fb.clz.toNat % 64) else ((1#64 <<< 52) ||| fb) <<< 11
    let lo := ma * mb
    let hi := sfUmulHi64 ma mb
    let exp0 := ea + eb + 1023#64
    let exp1 := if (1#64 <<< 63) ≤ hi then exp0 + 1#64 else exp0
    let sig56 :=
      if (1#64 <<< 63) ≤ hi then
        (hi >>> 8) ||| (if (hi &&& 0xFF#64) != 0#64 || lo != 0#64 then 1#64 else 0#64)
      else
        (hi >>> 7) ||| (if (hi &&& 0x7F#64) != 0#64 || lo != 0#64 then 1#64 else 0#64)
    sfMul a b = sfRoundPack s exp1 sig56 := by
  unfold sfMul
  simp only [hfa, hfb, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    bv_eq_f hia, bv_eq_f hib, bv_eq_f hza, bv_eq_f hzb]
  split <;> (split <;> (split <;> rfl))

public theorem sf_mul_wp (Γ : Env) (hRp : Γ.Has "sf_round_pack" sfRoundPackSpec) :
    ∀ xs m Q X, sfMulSpec xs m Q X → Func.wp Γ sf_mul.body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, sf_mul, sf_mul_body, sfMulSpec, sfPureSpec2] at hQ ⊢
  wp_unfold
  refine ⟨fun hna => by unfold sfMul at hQ; exact q_ite_t hQ (b_or_tl (dec_ult_t hna)),
    fun hfa => ?_⟩
  refine ⟨fun hnb => by unfold sfMul at hQ; exact q_ite_t hQ (b_or_tr (dec_ult_t hnb)),
    fun hfb => ?_⟩
  have hQ0 := hQ
  unfold sfMul at hQ0
  have hQ0 := q_ite_f hQ0 (b_or_f (dec_ult_f hfa) (dec_ult_f hfb))
  refine ⟨fun hia => ?_, fun hnia => ?_⟩
  · have hQ0 := q_ite_t hQ0 (bv_eq_t hia)
    refine ⟨fun hzb => q_ite_t hQ0 (bv_eq_t hzb), fun hnzb => q_ite_f hQ0 (b_f_ne (bv_eq_f hnzb))⟩
  · have hQ0 := q_ite_f hQ0 (b_f_ne (bv_eq_f hnia))
    refine ⟨fun hib => ?_, fun hnib => ?_⟩
    · have hQ0 := q_ite_t hQ0 (bv_eq_t hib)
      refine ⟨fun hza => q_ite_t hQ0 (bv_eq_t hza),
        fun hnza => q_ite_f hQ0 (b_f_ne (bv_eq_f hnza))⟩
    · have hQ0 := q_ite_f hQ0 (b_f_ne (bv_eq_f hnib))
      refine wp_join_pure_val
        (fun _ => ((a &&& sfAbsMask) == 0#64 || (b &&& sfAbsMask) == 0#64) = true)
        (fun _ _ hz => by dsimp only [Blocks.get_here]; wp_unfold; exact q_ite_t hQ0 hz)
        (fun Jz hJz => ?_)
      wp_unfold
      refine ⟨fun hza => hJz () (b_or_tl (bv_eq_t hza)), fun hnza => ?_⟩
      refine ⟨fun hzb => hJz () (b_or_tr (bv_eq_t hzb)), fun hnzb => ?_⟩
      clear hQ0 hJz Jz
      have hQ1 := hQ
      rw [sfMul_body_eq (bv_ult_f hfa) (bv_ult_f hfb) hnia hnib hnza hnzb] at hQ1
      clear hQ
      let eaRaw := (a >>> 52) &&& 0x7FF#64
      let ebRaw := (b >>> 52) &&& 0x7FF#64
      let fa := a &&& sfFracMask
      let fb := b &&& sfFracMask
      let ea :=
        if eaRaw == 0#64 then BitVec.ofInt 64 (-1022) - (fa.clz - 11#64) else eaRaw - 1023#64
      let ma := if eaRaw == 0#64 then fa <<< (fa.clz.toNat % 64) else ((1#64 <<< 52) ||| fa) <<< 11
      let eb :=
        if ebRaw == 0#64 then BitVec.ofInt 64 (-1022) - (fb.clz - 11#64) else ebRaw - 1023#64
      let mb := if ebRaw == 0#64 then fb <<< (fb.clz.toNat % 64) else ((1#64 <<< 52) ||| fb) <<< 11
      refine wp_join_eq2 ea ma (fun _ => ?_) (fun Ja hJa => ?_)
      · dsimp only [Blocks.get_here]
        wp_unfold
        refine wp_join_eq2 eb mb (fun _ => ?_) (fun Jb hJb => ?_)
        · dsimp only [Blocks.get_here]
          wp_unfold_all
          let lo := ma * mb
          let hi := sfUmulHi64 ma mb
          let exp0 := ea + eb + 1023#64
          let exp1 := if (1#64 <<< 63) ≤ hi then exp0 + 1#64 else exp0
          let sig56 :=
            if (1#64 <<< 63) ≤ hi then
              (hi >>> 8) ||| (if (hi &&& 0xFF#64) != 0#64 || lo != 0#64 then 1#64 else 0#64)
            else
              (hi >>> 7) ||| (if (hi &&& 0x7F#64) != 0#64 || lo != 0#64 then 1#64 else 0#64)
          refine wp_join_eq2 exp1 sig56 (fun _ => ?_) (fun Jr hJr => ?_)
          · dsimp only [Blocks.get_here]
            refine wp_call_pure3 hRp ?_; wp_unfold; exact hQ1
          · wp_unfold
            have hJr' : Jr
                (if (1#64 <<< 63) ≤ hi then exp0 + 1#64 else exp0,
                 if (1#64 <<< 63) ≤ hi then
                   (hi >>> 8) ||| (if (hi &&& 0xFF#64) != 0#64 || lo != 0#64 then 1#64 else 0#64)
                 else
                   (hi >>> 7) ||| (if (hi &&& 0x7F#64) != 0#64 || lo != 0#64 then 1#64 else 0#64),
                 ()) m := hJr
            refine ⟨fun hhi => ?_, fun hlo => ?_⟩
            · have hJr1 := j_ite2_t hJr' (bv_ule_t hhi)
              refine wp_join_eq1 (if (hi &&& 0xFF#64) != 0#64 || lo != 0#64 then 1#64 else 0#64)
                (fun _ => by dsimp only [Blocks.get_here]; wp_unfold; exact hJr1)
                (fun Js hJs => by
                  wp_unfold
                  refine ⟨fun h1 => j_ite_t hJs (b_or_tl (bv_ne_t h1)), fun h1 => ?_⟩
                  refine ⟨fun h2 => j_ite_t hJs (b_or_tr (bv_ne_t h2)),
                    fun h2 => j_ite_f hJs (b_or_f (bv_ne_f h1) (bv_ne_f h2))⟩)
            · have hJr1 := j_ite2_f hJr' (bv_ule_f hlo)
              refine wp_join_eq1 (if (hi &&& 0x7F#64) != 0#64 || lo != 0#64 then 1#64 else 0#64)
                (fun _ => by dsimp only [Blocks.get_here]; wp_unfold; exact hJr1)
                (fun Js hJs => by
                  wp_unfold
                  refine ⟨fun h1 => j_ite_t hJs (b_or_tl (bv_ne_t h1)), fun h1 => ?_⟩
                  refine ⟨fun h2 => j_ite_t hJs (b_or_tr (bv_ne_t h2)),
                    fun h2 => j_ite_f hJs (b_or_f (bv_ne_f h1) (bv_ne_f h2))⟩)
        · wp_unfold
          have hJb' : Jb
              (if ebRaw == 0#64 then BitVec.ofInt 64 (-1022) - (fb.clz - 11#64)
                 else ebRaw - 1023#64,
               if ebRaw == 0#64 then fb <<< (fb.clz.toNat % 64) else ((1#64 <<< 52) ||| fb) <<< 11,
               ()) m := hJb
          refine ⟨fun h0 => j_ite2_t hJb' (bv_eq_t h0),
            fun hne => j_ite2_f hJb' (b_f_ne (bv_eq_f hne))⟩
      · wp_unfold
        have hJa' : Ja
            (if eaRaw == 0#64 then BitVec.ofInt 64 (-1022) - (fa.clz - 11#64) else eaRaw - 1023#64,
             if eaRaw == 0#64 then fa <<< (fa.clz.toNat % 64) else ((1#64 <<< 52) ||| fa) <<< 11,
             ()) m := hJa
        refine ⟨fun h0 => j_ite2_t hJa' (bv_eq_t h0),
          fun hne => j_ite2_f hJa' (b_f_ne (bv_eq_f hne))⟩

public theorem sf_div_wp (Γ : Env) (hDivEx : Γ.Has "sf_div_u64_exact" sfDivU64ExactSpec) :
    ∀ xs m Q X, sfDivSpec xs m Q X → Func.wp Γ sf_div.body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, sf_div, sf_div_body, sfDivSpec, sfPureSpec2] at hQ ⊢
  unfold sfDiv at hQ
  dsimp only [sfAbsMask, sfPosInf, sfQNaN, sfFracMask] at hQ
  wp_unfold
  refine ⟨fun hna => q_ite_t hQ (b_or_tl (dec_ult_t hna)), fun hfa => ?_⟩
  refine ⟨fun hnb => q_ite_t hQ (b_or_tr (dec_ult_t hnb)), fun hfb => ?_⟩
  have hQ := q_ite_f hQ (b_or_f (dec_ult_f hfa) (dec_ult_f hfb))
  refine ⟨fun hia => ?_, fun hnia => ?_⟩
  · have hQ := q_ite_t hQ (bv_eq_t hia)
    refine ⟨fun hib => q_ite_t hQ (bv_eq_t hib), fun hnib => q_ite_f hQ (b_f_ne (bv_eq_f hnib))⟩
  · have hQ := q_ite_f hQ (b_f_ne (bv_eq_f hnia))
    refine ⟨fun hib => q_ite_t hQ (bv_eq_t hib), fun hnib => ?_⟩
    have hQ := q_ite_f hQ (b_f_ne (bv_eq_f hnib))
    refine ⟨fun hzb => ?_, fun hnzb => ?_⟩
    · have hQ := q_ite_t hQ (bv_eq_t hzb)
      refine ⟨fun hza => q_ite_t hQ (bv_eq_t hza),
        fun hnza => q_ite_f hQ (b_f_ne (bv_eq_f hnza))⟩
    · have hQ := q_ite_f hQ (b_f_ne (bv_eq_f hnzb))
      refine ⟨fun hza => q_ite_t hQ (bv_eq_t hza), fun hnza => ?_⟩
      have hQ := q_ite_f hQ (b_f_ne (bv_eq_f hnza))
      let eaRaw := (a >>> 52) &&& 0x7FF#64
      let ebRaw := (b >>> 52) &&& 0x7FF#64
      let fa := a &&& 0x000FFFFFFFFFFFFF#64
      let fb := b &&& 0x000FFFFFFFFFFFFF#64
      let num := if eaRaw == 0#64 then fa else (1#64 <<< 52) ||| fa
      let ea := if eaRaw == 0#64 then BitVec.ofInt 64 (-1074) else eaRaw - 1075#64
      let den := if ebRaw == 0#64 then fb else (1#64 <<< 52) ||| fb
      let eb := if ebRaw == 0#64 then BitVec.ofInt 64 (-1074) else ebRaw - 1075#64
      refine wp_join_eq1 num (fun _ => ?_) (fun Jn hJn => ?_)
      · dsimp only [Blocks.get_here]
        refine wp_join_eq1 ea (fun _ => ?_) (fun Jea hJea => ?_)
        · dsimp only [Blocks.get_here]
          refine wp_join_eq1 den (fun _ => ?_) (fun Jd hJd => ?_)
          · dsimp only [Blocks.get_here]
            refine wp_join_eq1 eb (fun _ => ?_) (fun Jeb hJeb => ?_)
            · dsimp only [Blocks.get_here]
              wp_unfold
              refine wp_call_pure4 hDivEx ?_; wp_unfold; exact hQ
            · wp_unfold
              have hJeb' : Jeb (if ebRaw == 0#64 then BitVec.ofInt 64 (-1074) else ebRaw - 1075#64,
                  ()) m := hJeb
              refine ⟨fun h0 => j_ite_t hJeb' (bv_eq_t h0),
                fun hne => j_ite_f hJeb' (b_f_ne (bv_eq_f hne))⟩
          · wp_unfold
            have hJd' : Jd (if ebRaw == 0#64 then fb else (1#64 <<< 52) ||| fb, ()) m := hJd
            refine ⟨fun h0 => j_ite_t hJd' (bv_eq_t h0),
              fun hne => j_ite_f hJd' (b_f_ne (bv_eq_f hne))⟩
        · wp_unfold
          have hJea' : Jea (if eaRaw == 0#64 then BitVec.ofInt 64 (-1074) else eaRaw - 1075#64,
              ()) m := hJea
          refine ⟨fun h0 => j_ite_t hJea' (bv_eq_t h0),
            fun hne => j_ite_f hJea' (b_f_ne (bv_eq_f hne))⟩
      · wp_unfold
        have hJn' : Jn (if eaRaw == 0#64 then fa else (1#64 <<< 52) ||| fa, ()) m := hJn
        refine ⟨fun h0 => j_ite_t hJn' (bv_eq_t h0),
          fun hne => j_ite_f hJn' (b_f_ne (bv_eq_f hne))⟩

public theorem sf_of_sci_u64_wp (Γ : Env)
    (hSm : Γ.Has "sf_of_sci_small" sfOfSciSmallSpec)
    (hLg : Γ.Has "sf_of_sci_large" sfOfSciLargeSpec) :
    ∀ xs m Q X, sfOfSciU64Spec xs m Q X → Func.wp Γ sf_of_sci_u64.body xs m Q X := by
  rintro ⟨mv, neg, ev, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, sf_of_sci_u64, sf_of_sci_u64_body, sfOfSciU64Spec, sfPureSpec3] at hQ ⊢
  unfold sfOfSciU64 at hQ
  dsimp only [sfPosInf] at hQ
  wp_unfold
  refine ⟨fun hm0 => q_ite_t hQ (bv_eq_t hm0), fun hmNe => ?_⟩
  have hQ := q_ite_f hQ (b_f_ne (bv_eq_f hmNe))
  refine wp_join_pure_val
    (fun _ => ¬ ((neg == 0#64 && decide (310#64 < ev)) = true))
    (fun _ _ hnoInf => ?_) (fun J1 hJ1 => ?_)
  · dsimp only [Blocks.get_here]
    have hQ := q_ite_f hQ hnoInf
    refine wp_join_pure_val
      (fun _ => ¬ ((neg != 0#64 && decide (345#64 < ev)) = true))
      (fun _ _ hnoZ => ?_) (fun J2 hJ2 => ?_)
    · dsimp only [Blocks.get_here]
      have hQ := q_ite_f hQ hnoZ
      wp_unfold
      refine ⟨fun hle => ?_, fun hgt => ?_⟩
      · have hQ := q_ite_t hQ (bv_ule_t hle)
        refine wp_call_pure3 hSm ?_; wp_unfold; exact hQ
      · have hQ := q_ite_f hQ (bv_ule_f hgt)
        refine wp_call_pure3 hLg ?_; wp_unfold; exact hQ
    · wp_unfold
      refine ⟨fun hneg => ?_, fun hpos => hJ2 () (b_and_fl (bv_ne_f hpos))⟩
      refine ⟨fun hgt => q_ite_t hQ (b_and_t (bv_ne_t hneg) (dec_ult_t hgt)),
        fun hle => hJ2 () (b_and_fr (dec_ult_f hle))⟩
  · wp_unfold
    refine ⟨fun hpos => ?_, fun hneg => hJ1 () (b_and_fl (bv_eq_f hneg))⟩
    refine ⟨fun hgt => q_ite_t hQ (b_and_t (bv_eq_t hpos) (dec_ult_t hgt)),
      fun hle => hJ1 () (b_and_fr (dec_ult_f hle))⟩

public theorem lcnf_float_bin_wp (Γ : Env)
    (hAdd : Γ.Has "sf_add" sfAddSpec) (hSub : Γ.Has "sf_sub" sfSubSpec)
    (hMul : Γ.Has "sf_mul" sfMulSpec) (hDiv : Γ.Has "sf_div" sfDivSpec)
    (hBeq : Γ.Has "sf_beq" sfBeqSpec) (hLt : Γ.Has "sf_lt" sfLtSpec)
    (hLe : Γ.Has "sf_le" sfLeSpec) (hMin : Γ.Has "sf_fmin" sfFminSpec)
    (hMax : Γ.Has "sf_fmax" sfFmaxSpec) :
    ∀ xs m Q X, lcnfFloatBinSpec xs m Q X → Func.wp Γ lcnf_float_bin.body xs m Q X := by
  rintro ⟨rt, op, a, b, ⟨⟩⟩ m Q X hPre
  dsimp only [Func.wp, lcnf_float_bin, lcnf_float_bin_body] at hPre ⊢
  wp_unfold
  refine ⟨fun h0 => by subst h0; refine wp_call_pure2 hAdd ?_; wp_unfold; exact hPre, fun h0 => ?_⟩
  refine ⟨fun h1 => by subst h1; refine wp_call_pure2 hSub ?_; wp_unfold; exact hPre, fun h1 => ?_⟩
  refine ⟨fun h2 => by subst h2; refine wp_call_pure2 hMul ?_; wp_unfold; exact hPre, fun h2 => ?_⟩
  refine ⟨fun h3 => by subst h3; refine wp_call_pure2 hDiv ?_; wp_unfold; exact hPre, fun h3 => ?_⟩
  refine ⟨fun h4 => by subst h4; refine wp_call_pure2 hBeq ?_; wp_unfold; exact hPre, fun h4 => ?_⟩
  refine ⟨fun h5 => by subst h5; refine wp_call_pure2 hLt ?_; wp_unfold; exact hPre, fun h5 => ?_⟩
  refine ⟨fun h6 => by subst h6; refine wp_call_pure2 hLe ?_; wp_unfold; exact hPre, fun h6 => ?_⟩
  refine ⟨fun h9 => by subst h9; refine wp_call_pure2 hMin ?_; wp_unfold; exact hPre, fun h9 => ?_⟩
  refine ⟨fun h10 => by subst h10; refine wp_call_pure2 hMax ?_; wp_unfold; exact hPre,
    fun h10 => ?_⟩
  have hns : sfBinOpSupported op = false := by
    simp only [sfBinOpSupported, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h9⟩, h10⟩
  simp only [lcnfFloatBinSpec, sfPanicCode, hns, Bool.false_eq_true, ↓reduceIte] at hPre
  exact hPre

public theorem lcnf_float_un_wp (Γ : Env)
    (hSqrt : Γ.Has "sf_sqrt" sfSqrtSpec) (hFl : Γ.Has "sf_floor" sfFloorSpec)
    (hCe : Γ.Has "sf_ceil" sfCeilSpec) (hRd : Γ.Has "sf_round" sfRoundSpec)
    (hToU : Γ.Has "sf_to_u64" sfToU64Spec) (hOfU : Γ.Has "sf_of_u64" sfOfU64Spec)
    (hToI : Γ.Has "sf_to_i64" sfToI64Spec) :
    ∀ xs m Q X, lcnfFloatUnSpec xs m Q X → Func.wp Γ lcnf_float_un.body xs m Q X := by
  rintro ⟨rt, op, a, ⟨⟩⟩ m Q X hPre
  dsimp only [Func.wp, lcnf_float_un, lcnf_float_un_body] at hPre ⊢
  wp_unfold
  refine ⟨fun h0 => by subst h0; exact hPre, fun h0 => ?_⟩
  refine ⟨fun h1 => by subst h1; exact hPre, fun h1 => ?_⟩
  refine ⟨fun h2 => by subst h2; refine wp_call_pure1 hSqrt ?_; wp_unfold; exact hPre, fun h2 => ?_⟩
  refine ⟨fun h8 => by subst h8; refine wp_call_pure1 hFl ?_; wp_unfold; exact hPre, fun h8 => ?_⟩
  refine ⟨fun h9 => by subst h9; refine wp_call_pure1 hCe ?_; wp_unfold; exact hPre, fun h9 => ?_⟩
  refine ⟨fun h10 => by subst h10; refine wp_call_pure1 hRd ?_; wp_unfold; exact hPre,
    fun h10 => ?_⟩
  refine ⟨fun h11 => ?_, fun h11 => ?_⟩
  · subst h11
    have hQ : Q (if 0x7FF0000000000000#64 < (a &&& 0x7FFFFFFFFFFFFFFF#64) then 1#64 else 0#64, ())
        m := by
      dsimp only [lcnfFloatUnSpec, sfUnOpSupported, sfFloatUn, sfIsNaN, sfAbsMask, sfPosInf] at hPre
      by_cases h : (0x7FF0000000000000#64 : BitVec 64) < (a &&& 0x7FFFFFFFFFFFFFFF#64) <;>
        simpa [h] using hPre
    refine wp_join_eq1
      (if 0x7FF0000000000000#64 < (a &&& 0x7FFFFFFFFFFFFFFF#64) then 1#64 else 0#64)
      (fun _ => by dsimp only [Blocks.get_here]; wp_unfold; exact hQ)
      (fun J hJ => by
        wp_unfold
        refine ⟨fun ht => j_ite_t hJ (bv_ult_t ht), fun hf => j_ite_f hJ (bv_ult_f hf)⟩)
  · refine ⟨fun h12 => ?_, fun h12 => ?_⟩
    · subst h12
      have hQ : Q (if (a &&& 0x7FFFFFFFFFFFFFFF#64) == 0x7FF0000000000000#64 then 1#64 else 0#64,
          ()) m := hPre
      refine wp_join_eq1
        (if (a &&& 0x7FFFFFFFFFFFFFFF#64) == 0x7FF0000000000000#64 then 1#64 else 0#64)
        (fun _ => by dsimp only [Blocks.get_here]; wp_unfold; simpa only [beq_iff_eq] using hQ)
        (fun J hJ => by
          wp_unfold
          refine ⟨fun ht => j_ite_t hJ (bv_eq_t ht), fun hf => j_ite_f hJ (b_f_ne (bv_eq_f hf))⟩)
    · refine ⟨fun h13 => ?_, fun h13 => ?_⟩
      · subst h13
        have hQ : Q (if ((a >>> 52) &&& 0x7FF#64) < 0x7FF#64 then 1#64 else 0#64, ()) m := by
          dsimp only [lcnfFloatUnSpec, sfUnOpSupported, sfFloatUn, sfIsFinite] at hPre
          by_cases h : ((a >>> 52) &&& 0x7FF#64) < 0x7FF#64 <;> simpa [h] using hPre
        refine wp_join_eq1 (if ((a >>> 52) &&& 0x7FF#64) < 0x7FF#64 then 1#64 else 0#64)
          (fun _ => by dsimp only [Blocks.get_here]; wp_unfold; exact hQ)
          (fun J hJ => by
            wp_unfold
            refine ⟨fun ht => j_ite_t hJ (bv_ult_t ht), fun hf => j_ite_f hJ (bv_ult_f hf)⟩)
      · refine ⟨fun h14 => by
            subst h14; refine wp_call_pure1 hToU ?_; wp_unfold; exact hPre,
          fun h14 => ?_⟩
        refine ⟨fun h15 => by
            subst h15; refine wp_call_pure1 hOfU ?_; wp_unfold; exact hPre,
          fun h15 => ?_⟩
        refine ⟨fun h16 => ?_, fun h16 => ?_⟩
        · subst h16
          have hQ : Q (if 0xFFFFFFFF#64 < sfToU64 a then 0xFFFFFFFF#64 else sfToU64 a, ()) m :=
            hPre
          refine wp_call_pure1 hToU ?_
          refine wp_join_eq1 (if 0xFFFFFFFF#64 < sfToU64 a then 0xFFFFFFFF#64 else sfToU64 a)
            (fun _ => by dsimp only [Blocks.get_here]; wp_unfold; exact hQ)
            (fun J hJ => by
              wp_unfold
              refine ⟨fun ht => j_ite_t hJ (bv_ult_t ht), fun hf => j_ite_f hJ (bv_ult_f hf)⟩)
        · refine ⟨fun h17 => ?_, fun h17 => ?_⟩
          · subst h17
            have hQ : Q (if 0xFFFF#64 < sfToU64 a then 0xFFFF#64 else sfToU64 a, ()) m := hPre
            refine wp_call_pure1 hToU ?_
            refine wp_join_eq1 (if 0xFFFF#64 < sfToU64 a then 0xFFFF#64 else sfToU64 a)
              (fun _ => by dsimp only [Blocks.get_here]; wp_unfold; exact hQ)
              (fun J hJ => by
                wp_unfold
                refine ⟨fun ht => j_ite_t hJ (bv_ult_t ht), fun hf => j_ite_f hJ (bv_ult_f hf)⟩)
          · refine ⟨fun h18 => ?_, fun h18 => ?_⟩
            · subst h18
              have hQ : Q (if 0xFF#64 < sfToU64 a then 0xFF#64 else sfToU64 a, ()) m := hPre
              refine wp_call_pure1 hToU ?_
              refine wp_join_eq1 (if 0xFF#64 < sfToU64 a then 0xFF#64 else sfToU64 a)
                (fun _ => by dsimp only [Blocks.get_here]; wp_unfold; exact hQ)
                (fun J hJ => by
                  wp_unfold
                  refine ⟨fun ht => j_ite_t hJ (bv_ult_t ht), fun hf => j_ite_f hJ (bv_ult_f hf)⟩)
            · refine ⟨fun h19 => by
                  subst h19; refine wp_call_pure1 hToI ?_; wp_unfold; exact hPre,
                fun h19 => ?_⟩
              have hns : sfUnOpSupported op = false := by
                simp only [sfUnOpSupported, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
                exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩,
                  h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩
              simp only [lcnfFloatUnSpec, sfPanicCode, hns, Bool.false_eq_true, ↓reduceIte] at hPre
              exact hPre

public theorem lcnf_float_of_sci_wp (Γ : Env) (hSci : Γ.Has "sf_of_sci_u64" sfOfSciU64Spec) :
    ∀ xs m Q X, lcnfFloatOfSciSpec xs m Q X → Func.wp Γ lcnf_float_of_sci.body xs m Q X := by
  rintro ⟨rt, mv, neg, ev, ⟨⟩⟩ m Q X hPre
  dsimp only [Func.wp, lcnf_float_of_sci, lcnf_float_of_sci_body] at hPre ⊢
  wp_unfold
  refine ⟨fun hm0 => ?_, fun hm1 => ?_⟩
  · have hb : (mv &&& 1#64 == 0#64) = true := bv_eq_t hm0
    simp only [lcnfFloatOfSciSpec, sfPanicCode, hb, ↓reduceIte] at hPre
    exact hPre
  · have hQ : Q (sfOfSciU64 (mv >>> 1) neg (if (ev &&& 1#64) != 0#64 then ev >>> 1 else 1000000#64),
        ()) m := by
      have hb : (mv &&& 1#64 == 0#64) = false := bv_eq_f hm1
      simp only [lcnfFloatOfSciSpec, sfFloatOfSci, hb, Bool.false_eq_true, ↓reduceIte] at hPre
      exact hPre
    let ev' := if (ev &&& 1#64) != 0#64 then ev >>> 1 else 1000000#64
    refine wp_join_eq1 ev' (fun _ => ?_) (fun J hJ => ?_)
    · dsimp only [Blocks.get_here]
      refine wp_call_pure3 hSci ?_; wp_unfold; exact hQ
    · wp_unfold
      have hJ' : J (if (ev &&& 1#64) != 0#64 then ev >>> 1 else 1000000#64, ()) m := hJ
      refine ⟨fun he => j_ite_t hJ' (bv_ne_t he), fun he => j_ite_f hJ' (b_f_ne (bv_ne_f he))⟩

/-! ## 6. Loop Proofs (`sf_div_u64_exact`, `sf_sqrt`, `sf_of_sci_small`, `sf_of_sci_large`) -/

private theorem bv64_ofNat_add1 {k : Nat} (hk : k + 1 < 2 ^ 64) :
    BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
    Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64),
    Nat.mod_eq_of_lt hk]

private theorem sfDivU64Exact_eq (sign num den extraExp : BitVec 64) :
    let lzn := num.clz
    let lzd := den.clz
    let n := num <<< (lzn.toNat % 64)
    let d := den <<< (lzd.toNat % 64)
    let exp0 := 1023#64 + extraExp + lzd - lzn
    let exp1 := if d ≤ n then exp0 else exp0 - 1#64
    let rem0 := if d ≤ n then n - d else (n <<< 1) - d
    let p := sfDivLoop d 54 rem0 1#64
    sfDivU64Exact sign num den extraExp =
      sfRoundPack sign exp1 ((p.2 <<< 1) ||| (if p.1 != 0#64 then 1#64 else 0#64)) := by
  dsimp only
  unfold sfDivU64Exact
  by_cases hle : (den <<< (den.clz.toNat % 64)) ≤ (num <<< (num.clz.toNat % 64))
  · simp only [hle, ↓reduceIte]
  · simp only [hle, ↓reduceIte]

public theorem sf_div_u64_exact_wp (Γ : Env) (hRp : Γ.Has "sf_round_pack" sfRoundPackSpec) :
    ∀ xs m Q X, sfDivU64ExactSpec xs m Q X → Func.wp Γ sf_div_u64_exact.body xs m Q X := by
  rintro ⟨sign, num, den, extraExp, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, sf_div_u64_exact, sf_div_u64_exact_body, sfDivU64ExactSpec,
    sfPureSpec4] at hQ ⊢
  rw [sfDivU64Exact_eq] at hQ
  wp_unfold
  let lzn := num.clz
  let lzd := den.clz
  let n := num <<< (lzn.toNat % 64)
  let d := den <<< (lzd.toNat % 64)
  let exp0 := 1023#64 + extraExp + lzd - lzn
  let exp1 := if d ≤ n then exp0 else exp0 - 1#64
  let rem0 := if d ≤ n then n - d else (n <<< 1) - d
  refine wp_join_eq2 exp1 rem0 (fun _ => ?_) (fun J0 hJ0 => ?_)
  · dsimp only [Blocks.get_here]
    refine wp_while_state_pure
      (α := Nat × BitVec 64 × BitVec 64)
      (proj := fun ⟨k, rem, q⟩ => (rem, q, BitVec.ofNat 64 k, ()))
      (μ := fun ⟨k, _, _⟩ => 54 - k)
      (Inv := fun ⟨k, rem, q⟩ => k ≤ 54 ∧ sfDivLoop d (54 - k) rem q = sfDivLoop d 54 rem0 1#64)
      (fun J hJ => by wp_unfold; exact hJ ⟨0, rem0, 1#64⟩ ⟨by decide, rfl⟩)
      (fun J ⟨k, rem, q⟩ ⟨hk, hinv⟩ ih => ?_)
    dsimp only [Blocks.get_here]
    wp_unfold
    refine ⟨fun hlt => ?_, fun hge => ?_⟩
    · have hkLt : k < 54 := by
        have := bv_ult_t hlt
        rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          show (54 : BitVec 64).toNat = 54 from rfl] at this
        exact this
      let p1 := sfDivStep d rem q
      refine wp_join_eq2 p1.1 p1.2 (fun _ => ?_) (fun J1 hJ1 => ?_)
      · dsimp only [Blocks.get_here]
        wp_unfold
        have hstep : sfDivLoop d (54 - (k + 1)) p1.1 p1.2 = sfDivLoop d 54 rem0 1#64 := by
          have hsub : 54 - k = (54 - (k + 1)) + 1 := by omega
          rw [hsub, sfDivLoop] at hinv
          exact hinv
        have hadd1 := bv64_ofNat_add1 (k := k) (by omega)
        rw [show BitVec.ofNat 64 k + 1 = BitVec.ofNat 64 (k + 1) from hadd1]
        exact ih ⟨k + 1, p1.1, p1.2⟩ (by dsimp only; omega) ⟨by omega, hstep⟩
      · refine wp_join_pure_val
          (fun _ => ((rem >>> 63) != 0#64 || decide (d ≤ rem <<< 1)) = true)
          (fun _ _ hc => by
            dsimp only [Blocks.get_here]; wp_unfold
            have hJ1' : J1 (if (rem >>> 63) != 0#64 || d ≤ rem <<< 1 then (rem <<< 1) - d
                  else rem <<< 1,
                if (rem >>> 63) != 0#64 || d ≤ rem <<< 1 then (q <<< 1) ||| 1#64
                  else q <<< 1, ()) m := by
              simpa only [p1, sfDivStep, apply_ite Prod.fst, apply_ite Prod.snd] using hJ1
            exact j_ite2_t hJ1' hc)
          (fun Jc hJc => ?_)
        wp_unfold
        refine ⟨fun hovf => hJc () (b_or_tl (bv_ne_t hovf)), fun hno => ?_⟩
        refine ⟨fun hle => hJc () (b_or_tr (decide_eq_true (bv_ule_t hle))), fun hlt2 => ?_⟩
        have hJ1' : J1 (if (rem >>> 63) != 0#64 || d ≤ rem <<< 1 then (rem <<< 1) - d
              else rem <<< 1,
            if (rem >>> 63) != 0#64 || d ≤ rem <<< 1 then (q <<< 1) ||| 1#64
              else q <<< 1, ()) m := by
          simpa only [p1, sfDivStep, apply_ite Prod.fst, apply_ite Prod.snd] using hJ1
        exact j_ite2_f hJ1' (b_or_f (bv_ne_f hno) (decide_eq_false (bv_ule_f hlt2)))
    · have hk54 : k = 54 := by
        have := bv_ult_f hge
        rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          show (54 : BitVec 64).toNat = 54 from rfl] at this
        omega
      subst hk54
      rw [show 54 - 54 = 0 from rfl, sfDivLoop] at hinv
      rw [← hinv] at hQ
      refine wp_join_eq1 (if rem != 0#64 then 1#64 else 0#64)
        (fun _ => by
          dsimp only [Blocks.get_here]; wp_unfold
          refine wp_call_pure3 hRp ?_; wp_unfold
          simpa only [bne_iff_ne] using hQ)
        (fun J1 hJ1 => by
          wp_unfold
          refine ⟨fun hr => j_ite_t hJ1 (bv_ne_t hr), fun hr => j_ite_f hJ1 (b_f_ne (bv_ne_f hr))⟩)
  · wp_unfold
    have hJ0' : J0 (if d ≤ n then exp0 else exp0 - 1#64,
        if d ≤ n then n - d else (n <<< 1) - d, ()) m := hJ0
    refine ⟨fun hge => j_ite2_t hJ0' (bv_ule_t hge), fun hlt => j_ite2_f hJ0' (bv_ule_f hlt)⟩

private theorem sfSqrt_body_eq {a : BitVec 64}
    (hfa : ¬ (sfPosInf < (a &&& sfAbsMask))) (hza : (a &&& sfAbsMask) ≠ 0#64)
    (hpos : (a >>> 63) = 0#64) (hia : (a &&& sfAbsMask) ≠ sfPosInf) :
    let eaRaw := (a >>> 52) &&& 0x7FF#64
    let fa := a &&& sfFracMask
    let ea := if eaRaw == 0#64 then BitVec.ofInt 64 (-1022) - (fa.clz - 11#64) else eaRaw - 1023#64
    let ma0 := if eaRaw == 0#64 then fa <<< ((fa.clz - 11#64).toNat % 64) else (1#64 <<< 52) ||| fa
    let eAdj0 := ea + 1074#64
    let eAdj1 := if (eAdj0 &&& 1#64) != 0#64 then eAdj0 - 1#64 else eAdj0
    let ma1 := if (eAdj0 &&& 1#64) != 0#64 then ma0 <<< 1 else ma0
    let exp := (eAdj1 >>> 1) + 486#64
    let p := sfSqrtLoop ma1 0 55 0#64 0#64
    sfSqrt a = sfRoundPack 0#64 exp ((p.1 <<< 1) ||| (if p.2 != 0#64 then 1#64 else 0#64)) := by
  unfold sfSqrt
  simp only [hfa, ↓reduceIte, bv_eq_f hza, bv_ne_f hpos, bv_eq_f hia, Bool.false_eq_true]
  by_cases he0 : (((a >>> 52) &&& 0x7FF#64) == 0#64) = true
  · simp only [he0, ↓reduceIte]
    split <;> rfl
  · simp only [Bool.eq_false_iff.mpr he0, Bool.false_eq_true, ↓reduceIte]
    split <;> rfl

public theorem sf_sqrt_wp (Γ : Env) (hRp : Γ.Has "sf_round_pack" sfRoundPackSpec) :
    ∀ xs m Q X, sfSqrtSpec xs m Q X → Func.wp Γ sf_sqrt.body xs m Q X := by
  rintro ⟨a, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, sf_sqrt, sf_sqrt_body, sfSqrtSpec, sfPureSpec1] at hQ ⊢
  wp_unfold
  refine ⟨fun hna => by unfold sfSqrt at hQ; exact q_ite_t hQ (bv_ult_t hna), fun hfa => ?_⟩
  have hQ0 := hQ
  unfold sfSqrt at hQ0
  have hQ0 := q_ite_f hQ0 (bv_ult_f hfa)
  refine ⟨fun hza => q_ite_t hQ0 (bv_eq_t hza), fun hnza => ?_⟩
  have hQ0 := q_ite_f hQ0 (b_f_ne (bv_eq_f hnza))
  refine ⟨fun hneg => q_ite_t hQ0 (bv_ne_t hneg), fun hpos => ?_⟩
  have hQ0 := q_ite_f hQ0 (b_f_ne (bv_ne_f hpos))
  refine ⟨fun hia => q_ite_t hQ0 (bv_eq_t hia), fun hnia => ?_⟩
  clear hQ0
  have hQ1 := hQ
  rw [sfSqrt_body_eq (bv_ult_f hfa) hnza hpos hnia] at hQ1
  clear hQ
  let eaRaw := (a >>> 52) &&& 0x7FF#64
  let fa := a &&& sfFracMask
  let ea := if eaRaw == 0#64 then BitVec.ofInt 64 (-1022) - (fa.clz - 11#64) else eaRaw - 1023#64
  let ma0 := if eaRaw == 0#64 then fa <<< ((fa.clz - 11#64).toNat % 64) else (1#64 <<< 52) ||| fa
  refine wp_join_eq2 ea ma0 (fun _ => ?_) (fun J0 hJ0 => ?_)
  · dsimp only [Blocks.get_here]
    wp_unfold
    let eAdj0 := ea + 1074#64
    let eAdj1 := if (eAdj0 &&& 1#64) != 0#64 then eAdj0 - 1#64 else eAdj0
    let ma1 := if (eAdj0 &&& 1#64) != 0#64 then ma0 <<< 1 else ma0
    refine wp_join_eq2 ma1 eAdj1 (fun _ => ?_) (fun J1 hJ1 => ?_)
    · dsimp only [Blocks.get_here]
      wp_unfold
      generalize hsqrtRes : sfSqrtLoop ma1 0 55 0#64 0#64 = sqrtRes at hQ1
      refine wp_while_state_pure
        (α := Nat × BitVec 64 × BitVec 64)
        (proj := fun ⟨k, q, rem⟩ => (q, rem, BitVec.ofNat 64 k, ()))
        (μ := fun ⟨k, _, _⟩ => 55 - k)
        (Inv := fun ⟨k, q, rem⟩ =>
          k ≤ 55 ∧ sfSqrtLoop ma1 k (55 - k) q rem = sqrtRes)
        (fun J hJ => by wp_unfold; exact hJ ⟨0, 0#64, 0#64⟩ ⟨by decide, hsqrtRes⟩)
        (fun J ⟨k, q, rem⟩ ⟨hk, hinv⟩ ih => ?_)
      dsimp only [Blocks.get_here]
      wp_unfold
      refine ⟨fun hlt => ?_, fun hge => ?_⟩
      · have hkLt : k < 55 := by
          have := bv_ult_t hlt
          rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            show (55 : BitVec 64).toNat = 55 from rfl] at this
          exact this
        let b2 := if k < 27 then (ma1 >>> ((52#64 - 2#64 * BitVec.ofNat 64 k).toNat % 64)) &&& 3#64
          else 0#64
        refine wp_join_eq1 b2 (fun _ => ?_) (fun Jb hJb => ?_)
        · dsimp only [Blocks.get_here]
          wp_unfold
          let p1 := sfSqrtStep ma1 k q rem
          refine wp_join_eq2 p1.1 p1.2 (fun _ => ?_) (fun J2 hJ2 => ?_)
          · dsimp only [Blocks.get_here]
            wp_unfold
            have hstep : sfSqrtLoop ma1 (k + 1) (55 - (k + 1)) p1.1 p1.2 = sqrtRes := by
              have hsub : 55 - k = (55 - (k + 1)) + 1 := by omega
              rw [hsub, sfSqrtLoop] at hinv
              exact hinv
            have hadd1 := bv64_ofNat_add1 (k := k) (by omega)
            rw [show BitVec.ofNat 64 k + 1 = BitVec.ofNat 64 (k + 1) from hadd1]
            exact ih ⟨k + 1, p1.1, p1.2⟩ (by dsimp only; omega) ⟨by omega, hstep⟩
          · wp_unfold
            have hJ2' : J2 (if ((q <<< 2) ||| 1#64) ≤ ((rem <<< 2) ||| b2) then (q <<< 1) ||| 1#64
                  else q <<< 1,
                if ((q <<< 2) ||| 1#64) ≤ ((rem <<< 2) ||| b2) then
                  ((rem <<< 2) ||| b2) - ((q <<< 2) ||| 1#64)
                else (rem <<< 2) ||| b2, ()) m := by
              simpa only [p1, sfSqrtStep, b2, apply_ite Prod.fst, apply_ite Prod.snd] using hJ2
            refine ⟨fun hge2 => j_ite2_t hJ2' (bv_ule_t hge2),
              fun hlt2 => j_ite2_f hJ2' (bv_ule_f hlt2)⟩
        · wp_unfold
          have hJb' : Jb (if k < 27 then
              (ma1 >>> ((52#64 - 2#64 * BitVec.ofNat 64 k).toNat % 64)) &&& 3#64 else 0#64, ()) m :=
            hJb
          refine ⟨fun hk27 => ?_, fun hk27 => ?_⟩
          · have h27 : k < 27 := by
              have := bv_ult_t hk27
              rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                show (27 : BitVec 64).toNat = 27 from rfl] at this
              exact this
            exact j_ite_t hJb' h27
          · have h27 : ¬ (k < 27) := by
              have := bv_ult_f hk27
              rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                show (27 : BitVec 64).toNat = 27 from rfl] at this
              exact this
            exact j_ite_f hJb' h27
      · have hk55 : k = 55 := by
          have := bv_ult_f hge
          rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            show (55 : BitVec 64).toNat = 55 from rfl] at this
          omega
        subst hk55
        have hinv' : (q, rem) = sqrtRes := by simpa only [Nat.sub_self, sfSqrtLoop] using hinv
        rw [← hinv'] at hQ1
        refine wp_join_eq1 (if rem != 0#64 then 1#64 else 0#64)
          (fun _ => by
            dsimp only [Blocks.get_here]; wp_unfold
            refine wp_call_pure3 hRp ?_; wp_unfold
            rw [show (486 : BitVec 32).signExtend 64 = 486#64 from rfl]
            refine Eq.mp (congrArg (fun v => Q (v, ()) m) ?_) hQ1
            exact congrArg (sfRoundPack 0#64 (eAdj1 >>> 1 + 486#64))
              (by simp only [bne_iff_ne]))
          (fun J2 hJ2 => by
            wp_unfold
            refine ⟨fun hr => j_ite_t hJ2 (bv_ne_t hr),
              fun hr => j_ite_f hJ2 (b_f_ne (bv_ne_f hr))⟩)
    · wp_unfold
      have hJ1' : J1 (if (eAdj0 &&& 1#64) != 0#64 then ma0 <<< 1 else ma0,
          if (eAdj0 &&& 1#64) != 0#64 then eAdj0 - 1#64 else eAdj0, ()) m := hJ1
      refine ⟨fun hodd => j_ite2_t hJ1' (bv_ne_t hodd),
        fun heven => j_ite2_f hJ1' (b_f_ne (bv_ne_f heven))⟩
  · wp_unfold
    have hJ0' : J0
        (if eaRaw == 0#64 then BitVec.ofInt 64 (-1022) - (fa.clz - 11#64) else eaRaw - 1023#64,
         if eaRaw == 0#64 then fa <<< ((fa.clz - 11#64).toNat % 64) else (1#64 <<< 52) ||| fa,
         ()) m := hJ0
    refine ⟨fun h0 => j_ite2_t hJ0' (bv_eq_t h0),
      fun hne => j_ite2_f hJ0' (b_f_ne (bv_eq_f hne))⟩

private theorem wp_join_eq3_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bodies : Tup Cont [[i64, i64, i64]] → Blocks Val Cont rs [[i64, i64, i64]]}
    {entry : Tup Cont [[i64, i64, i64]] → Expr Val Cont rs}
    (v1 v2 v3 : BitVec 64)
    (hbody : ∀ (J : Cont [i64, i64, i64]),
      wp Γ Q X (Blocks.get (bodies (J, ())) .here (v1, v2, v3, ())) m)
    (hentry : ∀ (J : Cont [i64, i64, i64]),
      J (v1, v2, v3, ()) m → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[i64, i64, i64]]) bodies entry) m :=
  wp_join_pure_val (fun vs => vs = (v1, v2, v3, ()))
    (fun J _ h => h ▸ hbody J)
    (fun J hJ => hentry J (hJ _ rfl))

private theorem sfOfSciSmall_pos_eq {mv neg ev : BitVec 64} (hpos : neg = 0#64) :
    let p5 := sfPow5Loop ev.toNat 1#64
    let lo0 := mv * p5
    let hi0 := sfUmulHi64 mv p5
    let hi1 := if hi0 != 0#64 then
        if hi0.clz != 0#64 then
          (hi0 <<< (hi0.clz.toNat % 64)) ||| (lo0 >>> ((64#64 - hi0.clz).toNat % 64))
        else hi0
      else lo0 <<< (lo0.clz.toNat % 64)
    let lo1 := if hi0 != 0#64 then
        if hi0.clz != 0#64 then lo0 <<< (hi0.clz.toNat % 64) else lo0
      else 0#64
    let exp1 := if hi0 != 0#64 then 1023#64 + ev + 127#64 - hi0.clz
      else 1023#64 + ev + 63#64 - lo0.clz
    sfOfSciSmall mv neg ev =
      sfRoundPack 0#64 exp1
        ((hi1 >>> 8) ||| (if (hi1 &&& 0xFF#64) != 0#64 || lo1 != 0#64 then 1#64 else 0#64)) := by
  unfold sfOfSciSmall
  simp only [bv_ne_f hpos, Bool.false_eq_true, ↓reduceIte]
  by_cases hhi : (sfUmulHi64 mv (sfPow5Loop ev.toNat 1#64) != 0#64) = true
  · simp only [hhi, ↓reduceIte]
    split <;> rfl
  · simp only [Bool.eq_false_iff.mpr hhi, Bool.false_eq_true, ↓reduceIte]

public theorem sf_of_sci_small_wp (Γ : Env)
    (hDivEx : Γ.Has "sf_div_u64_exact" sfDivU64ExactSpec)
    (hRp : Γ.Has "sf_round_pack" sfRoundPackSpec) :
    ∀ xs m Q X, sfOfSciSmallSpec xs m Q X → Func.wp Γ sf_of_sci_small.body xs m Q X := by
  rintro ⟨mv, neg, ev, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, sf_of_sci_small, sf_of_sci_small_body, sfOfSciSmallSpec,
    sfPureSpec3] at hQ ⊢
  refine wp_while_state_pure
    (α := Nat × BitVec 64)
    (proj := fun ⟨k, p5⟩ => (p5, BitVec.ofNat 64 k, ()))
    (μ := fun ⟨k, _⟩ => ev.toNat - k)
    (Inv := fun ⟨k, p5⟩ => k ≤ ev.toNat ∧ sfPow5Loop (ev.toNat - k) p5 = sfPow5Loop ev.toNat 1#64)
    (fun J hJ => by wp_unfold; exact hJ ⟨0, 1#64⟩ ⟨Nat.zero_le _, rfl⟩)
    (fun J ⟨k, p5⟩ ⟨hk, hinv⟩ ih => ?_)
  dsimp only [Blocks.get_here]
  wp_unfold
  refine ⟨fun hlt => ?_, fun hge => ?_⟩
  · have hkLt : k < ev.toNat := by
      have := bv_ult_t hlt
      rw [BitVec.lt_def, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hk ev.isLt)] at this
      exact this
    have hstep : sfPow5Loop (ev.toNat - (k + 1)) (p5 * 5#64) = sfPow5Loop ev.toNat 1#64 := by
      have hsub : ev.toNat - k = (ev.toNat - (k + 1)) + 1 := by omega
      rw [hsub, sfPow5Loop] at hinv
      exact hinv
    have hadd1 := bv64_ofNat_add1 (k := k) (Nat.lt_of_le_of_lt (by omega) ev.isLt)
    rw [show BitVec.ofNat 64 k + 1 = BitVec.ofNat 64 (k + 1) from hadd1]
    exact ih ⟨k + 1, p5 * 5#64⟩ (by dsimp only; omega) ⟨by omega, hstep⟩
  · have hkEq : k = ev.toNat := by
      have := bv_ult_f hge
      rw [BitVec.lt_def, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hk ev.isLt)] at this
      omega
    subst hkEq
    rw [Nat.sub_self, sfPow5Loop] at hinv
    refine ⟨fun hneg => ?_, fun hpos => ?_⟩
    · unfold sfOfSciSmall at hQ
      have hQ := q_ite_t hQ (bv_ne_t hneg)
      rw [← hinv] at hQ
      refine wp_call_pure4 hDivEx ?_; wp_unfold; exact hQ
    · rw [sfOfSciSmall_pos_eq hpos, ← hinv] at hQ
      wp_unfold_all
      let lo0 := mv * p5
      let hi0 := sfUmulHi64 mv p5
      let hi1 := if hi0 != 0#64 then
          if hi0.clz != 0#64 then
            (hi0 <<< (hi0.clz.toNat % 64)) ||| (lo0 >>> ((64#64 - hi0.clz).toNat % 64))
          else hi0
        else lo0 <<< (lo0.clz.toNat % 64)
      let lo1 := if hi0 != 0#64 then
          if hi0.clz != 0#64 then lo0 <<< (hi0.clz.toNat % 64) else lo0
        else 0#64
      let exp1 := if hi0 != 0#64 then 1023#64 + ev + 127#64 - hi0.clz
        else 1023#64 + ev + 63#64 - lo0.clz
      refine wp_join_eq3_i64 lo1 hi1 exp1 (fun _ => ?_) (fun J1 hJ1 => ?_)
      · dsimp only [Blocks.get_here]
        wp_unfold
        refine wp_join_eq1 (if (hi1 &&& 0xFF#64) != 0#64 || lo1 != 0#64 then 1#64 else 0#64)
          (fun _ => by
            dsimp only [Blocks.get_here]; wp_unfold
            refine wp_call_pure3 hRp ?_; wp_unfold; exact hQ)
          (fun Js hJs => by
            wp_unfold
            refine ⟨fun h1 => j_ite_t hJs (b_or_tl (bv_ne_t h1)), fun h1 => ?_⟩
            refine ⟨fun h2 => j_ite_t hJs (b_or_tr (bv_ne_t h2)),
              fun h2 => j_ite_f hJs (b_or_f (bv_ne_f h1) (bv_ne_f h2))⟩)
      · wp_unfold
        refine ⟨fun hhi => ?_, fun hhi0 => ?_⟩
        · have hb : (hi0 != 0#64) = true := bv_ne_t hhi
          have hJ1' : J1
              (if hi0.clz != 0#64 then lo0 <<< (hi0.clz.toNat % 64) else lo0,
               if hi0.clz != 0#64 then
                 (hi0 <<< (hi0.clz.toNat % 64)) ||| (lo0 >>> ((64#64 - hi0.clz).toNat % 64))
               else hi0,
               1023#64 + ev + 127#64 - hi0.clz, ()) m := by
            simpa only [lo1, hi1, exp1, hb, ↓reduceIte] using hJ1
          let loA := if hi0.clz != 0#64 then lo0 <<< (hi0.clz.toNat % 64) else lo0
          let hiA := if hi0.clz != 0#64 then
            (hi0 <<< (hi0.clz.toNat % 64)) ||| (lo0 >>> ((64#64 - hi0.clz).toNat % 64)) else hi0
          refine wp_join_eq2 loA hiA (fun _ => ?_) (fun J2 hJ2 => ?_)
          · dsimp only [Blocks.get_here]; wp_unfold; exact hJ1'
          · wp_unfold
            have hJ2' : J2
                (if hi0.clz != 0#64 then lo0 <<< (hi0.clz.toNat % 64) else lo0,
                 if hi0.clz != 0#64 then
                  (hi0 <<< (hi0.clz.toNat % 64)) ||| (lo0 >>> ((64#64 - hi0.clz).toNat % 64))
                 else hi0, ()) m := hJ2
            refine ⟨fun hlz => j_ite2_t hJ2' (bv_ne_t hlz),
              fun hlz0 => j_ite2_f hJ2' (b_f_ne (bv_ne_f hlz0))⟩
        · have hb : (hi0 != 0#64) = false := bv_ne_f hhi0
          simp only [lo1, hi1, exp1, hb, Bool.false_eq_true, ↓reduceIte] at hJ1
          exact hJ1

private theorem sfOfSciLargeLoop_unfold {k : Nat}
    {remE a2 a1 a0 ea b2 b1 b0 eb : BitVec 64} (hne : remE ≠ 0#64) :
    sfOfSciLargeLoop (k + 1) remE a2 a1 a0 ea b2 b1 b0 eb =
      sfOfSciLargeLoop k (remE >>> 1)
        (if (remE &&& 1#64) != 0#64 then sfFp192MulNorm a2 a1 a0 ea b2 b1 b0 eb
          else (a2, a1, a0, ea)).1
        (if (remE &&& 1#64) != 0#64 then sfFp192MulNorm a2 a1 a0 ea b2 b1 b0 eb
          else (a2, a1, a0, ea)).2.1
        (if (remE &&& 1#64) != 0#64 then sfFp192MulNorm a2 a1 a0 ea b2 b1 b0 eb
          else (a2, a1, a0, ea)).2.2.1
        (if (remE &&& 1#64) != 0#64 then sfFp192MulNorm a2 a1 a0 ea b2 b1 b0 eb
          else (a2, a1, a0, ea)).2.2.2
        (if (remE >>> 1) != 0#64 then sfFp192MulNorm b2 b1 b0 eb b2 b1 b0 eb
          else (b2, b1, b0, eb)).1
        (if (remE >>> 1) != 0#64 then sfFp192MulNorm b2 b1 b0 eb b2 b1 b0 eb
          else (b2, b1, b0, eb)).2.1
        (if (remE >>> 1) != 0#64 then sfFp192MulNorm b2 b1 b0 eb b2 b1 b0 eb
          else (b2, b1, b0, eb)).2.2.1
        (if (remE >>> 1) != 0#64 then sfFp192MulNorm b2 b1 b0 eb b2 b1 b0 eb
          else (b2, b1, b0, eb)).2.2.2 := by
  simp only [sfOfSciLargeLoop, bv_eq_f hne, Bool.false_eq_true, ↓reduceIte]

private theorem sfOfSciLargeLoop_zero (k : Nat)
    (a2 a1 a0 ea b2 b1 b0 eb : BitVec 64) :
    sfOfSciLargeLoop k 0#64 a2 a1 a0 ea b2 b1 b0 eb = (a2, a1, a0, ea) := by
  cases k <;> simp [sfOfSciLargeLoop]

private theorem sext_eb_eq (neg : BitVec 64) :
    (if neg == 0#64 then (2#32 : BitVec 32) else BitVec.ofInt 32 (-3)).signExtend 64 =
      if neg == 0#64 then 2#64 else BitVec.ofInt 64 (-3) := by
  split <;> rfl

public theorem sf_of_sci_large_wp (Γ : Env)
    (hMulNorm : Γ.Has "sf_mul192_norm" sfMul192NormSpec)
    (hRp : Γ.Has "sf_round_pack" sfRoundPackSpec) :
    ∀ xs m Q X, sfOfSciLargeSpec xs m Q X → Func.wp Γ sf_of_sci_large.body xs m Q X := by
  rintro ⟨mv, neg, ev, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, sf_of_sci_large, sf_of_sci_large_body, sfOfSciLargeSpec,
    sfPureSpec3] at hQ ⊢
  unfold sfOfSciLarge at hQ
  wp_unfold
  let lz := mv.clz
  let a2_0 := mv <<< (lz.toNat % 64)
  let ea0 := 63#64 - lz
  let b2_0 := if neg == 0#64 then 0xA000000000000000#64 else 0xCCCCCCCCCCCCCCCC#64
  let b1_0 := if neg == 0#64 then 0#64 else 0xCCCCCCCCCCCCCCCC#64
  let b0_0 := if neg == 0#64 then 0#64 else 0xCCCCCCCCCCCCCCCD#64
  let eb32 : BitVec 32 := if neg == 0#64 then 2#32 else BitVec.ofInt 32 (-3)
  let eb0 := if neg == 0#64 then 2#64 else BitVec.ofInt 64 (-3)
  refine wp_join_eq1 b2_0 (fun _ => ?_) (fun Jb2 hJb2 => ?_)
  · dsimp only [Blocks.get_here]
    refine wp_join_eq1 b1_0 (fun _ => ?_) (fun Jb1 hJb1 => ?_)
    · dsimp only [Blocks.get_here]
      refine wp_join_eq1 b0_0 (fun _ => ?_) (fun Jb0 hJb0 => ?_)
      · dsimp only [Blocks.get_here]
        refine wp_join_pure_val (ts := [i32]) (fun vs => vs = (eb32, ()))
          (fun _ _ hEq => ?_) (fun Jeb hJeb => ?_)
        · subst hEq
          dsimp only [Blocks.get_here]
          wp_unfold
          rw [show eb32.signExtend 64 = eb0 from sext_eb_eq neg]
          let target := sfOfSciLargeLoop 64 ev a2_0 0#64 0#64 ea0 b2_0 b1_0 b0_0 eb0
          refine wp_while_state_pure
            (α := Nat × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 ×
                  BitVec 64 × BitVec 64 × BitVec 64)
            (proj := fun ⟨_, a2, a1, a0, ea, b2, b1, b0, eb, remE⟩ =>
              (a2, a1, a0, ea, b2, b1, b0, eb, remE, ()))
            (μ := fun ⟨k, _, _, _, _, _, _, _, _, _⟩ => k)
            (Inv := fun ⟨k, a2, a1, a0, ea, b2, b1, b0, eb, remE⟩ =>
              remE.toNat < 2 ^ k ∧
              sfOfSciLargeLoop k remE a2 a1 a0 ea b2 b1 b0 eb = target)
            (fun J hJ => by
              wp_unfold
              exact hJ ⟨64, a2_0, 0#64, 0#64, ea0, b2_0, b1_0, b0_0, eb0, ev⟩ ⟨ev.isLt, rfl⟩)
            (fun J ⟨k, a2, a1, a0, ea, b2, b1, b0, eb, remE⟩ ⟨hbound, hinv⟩ ih => ?_)
          dsimp only [Blocks.get_here]
          wp_unfold
          refine ⟨fun hgt0 => ?_, fun hle0 => ?_⟩
          · have hne0 : remE ≠ 0#64 := by
              have := bv_ult_t hgt0
              intro h0; subst h0; exact (by decide : ¬ (0#64 < 0#64)) this
            have hpos : 0 < remE.toNat :=
              Nat.pos_of_ne_zero fun hz => hne0 (BitVec.eq_of_toNat_eq hz)
            cases k with
            | zero =>
              simp only [Nat.pow_zero] at hbound
              omega
            | succ k' =>
              have hstep := sfOfSciLargeLoop_unfold (k := k') (a2 := a2) (a1 := a1) (a0 := a0)
                (ea := ea) (b2 := b2) (b1 := b1) (b0 := b0) (eb := eb) hne0
              rw [hstep] at hinv
              let acc1 :=
                if (remE &&& 1#64) != 0#64 then sfFp192MulNorm a2 a1 a0 ea b2 b1 b0 eb
                else (a2, a1, a0, ea)
              let rem1 := remE >>> 1
              let bas1 :=
                if rem1 != 0#64 then sfFp192MulNorm b2 b1 b0 eb b2 b1 b0 eb
                else (b2, b1, b0, eb)
              refine wp_join_eq4 acc1.1 acc1.2.1 acc1.2.2.1 acc1.2.2.2
                (fun _ => ?_) (fun Ja hJa => ?_)
              · dsimp only [Blocks.get_here]
                wp_unfold
                refine wp_join_eq4 bas1.1 bas1.2.1 bas1.2.2.1 bas1.2.2.2
                  (fun _ => ?_) (fun Jb hJb => ?_)
                · dsimp only [Blocks.get_here]
                  wp_unfold
                  have hbound1 : rem1.toNat < 2 ^ k' := by
                    simp only [rem1, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
                      Nat.pow_one]
                    rw [Nat.pow_succ] at hbound
                    omega
                  exact ih ⟨k', acc1.1, acc1.2.1, acc1.2.2.1, acc1.2.2.2,
                    bas1.1, bas1.2.1, bas1.2.2.1, bas1.2.2.2, rem1⟩
                    (by dsimp only; omega) ⟨hbound1, hinv⟩
                · wp_unfold
                  refine ⟨fun hrem => ?_, fun hrem0 => ?_⟩
                  · have hremNe : rem1 ≠ 0#64 := fun h0 =>
                      (by decide : ¬ (0#64 < 0#64)) (by simpa [rem1, h0] using bv_ult_t hrem)
                    have hb : (rem1 != 0#64) = true := bv_ne_t hremNe
                    have hJb1 : Jb ((sfFp192MulNorm b2 b1 b0 eb b2 b1 b0 eb).1,
                        (sfFp192MulNorm b2 b1 b0 eb b2 b1 b0 eb).2.1,
                        (sfFp192MulNorm b2 b1 b0 eb b2 b1 b0 eb).2.2.1,
                        (sfFp192MulNorm b2 b1 b0 eb b2 b1 b0 eb).2.2.2, ()) m := by
                      simpa only [bas1, hb, ↓reduceIte] using hJb
                    refine wp_call_pure6_4 hMulNorm ?_
                    dsimp only [Arg.val, sfFp192MulNorm] at hJb1 ⊢
                    generalize sfMul192Norm b2 b1 b0 b2 b1 b0 = p at hJb1 ⊢
                    wp_unfold
                    exact hJb1
                  · have hremEq : rem1 = 0#64 := by
                      have hlt0 : ¬ (0 < rem1.toNat) := by
                        have := bv_ult_f hrem0
                        rw [BitVec.lt_def, show (0 : BitVec 64).toNat = 0 from rfl] at this
                        exact this
                      exact BitVec.eq_of_toNat_eq
                        (by rw [show (0#64 : BitVec 64).toNat = 0 from rfl]; omega)
                    have hb : (rem1 != 0#64) = false := bv_ne_f hremEq
                    simpa only [bas1, hb, Bool.false_eq_true, ↓reduceIte] using hJb
              · wp_unfold
                refine ⟨fun hodd => ?_, fun heven => ?_⟩
                · have hb : ((remE &&& 1#64) != 0#64) = true := bv_ne_t hodd
                  have hJa1 : Ja ((sfFp192MulNorm a2 a1 a0 ea b2 b1 b0 eb).1,
                      (sfFp192MulNorm a2 a1 a0 ea b2 b1 b0 eb).2.1,
                      (sfFp192MulNorm a2 a1 a0 ea b2 b1 b0 eb).2.2.1,
                      (sfFp192MulNorm a2 a1 a0 ea b2 b1 b0 eb).2.2.2, ()) m := by
                    simpa only [acc1, hb, ↓reduceIte] using hJa
                  refine wp_call_pure6_4 hMulNorm ?_
                  dsimp only [Arg.val, sfFp192MulNorm] at hJa1 ⊢
                  generalize sfMul192Norm a2 a1 a0 b2 b1 b0 = p at hJa1 ⊢
                  wp_unfold
                  exact hJa1
                · have hb : ((remE &&& 1#64) != 0#64) = false := bv_ne_f heven
                  simpa only [acc1, hb, Bool.false_eq_true, ↓reduceIte] using hJa
          · have h0 : remE = 0#64 := by
              have := bv_ult_f hle0
              rw [BitVec.lt_def, show (0 : BitVec 64).toNat = 0 from rfl] at this
              exact BitVec.eq_of_toNat_eq
                (by rw [show (0#64 : BitVec 64).toNat = 0 from rfl]; omega)
            subst h0
            rw [sfOfSciLargeLoop_zero] at hinv
            have hQ1 := hQ
            dsimp only at hQ1
            rw [show sfOfSciLargeLoop 64 ev a2_0 0#64 0#64 ea0 b2_0 b1_0 b0_0 eb0 =
                (a2, a1, a0, ea) from hinv.symm] at hQ1
            let adj := if neg == 0#64 then ev else 0#64 - ev
            refine wp_join_eq1 adj (fun _ => ?_) (fun Jadj hJadj => ?_)
            · dsimp only [Blocks.get_here]
              wp_unfold
              let st :=
                if (a2 &&& 0xFF#64) != 0#64 || a1 != 0#64 || a0 != 0#64 then 1#64 else 0#64
              refine wp_join_eq1 st
                (fun _ => by
                  dsimp only [Blocks.get_here]; wp_unfold
                  refine wp_call_pure3 hRp ?_; wp_unfold; exact hQ1)
                (fun Js hJs => ?_)
              wp_unfold
              refine ⟨fun h1 => j_ite_t hJs (b_or_tl (b_or_tl (bv_ne_t h1))), fun h1 => ?_⟩
              refine ⟨fun h2 => j_ite_t hJs (b_or_tl (b_or_tr (bv_ne_t h2))), fun h2 => ?_⟩
              refine ⟨fun h3 => j_ite_t hJs (b_or_tr (bv_ne_t h3)),
                fun h3 => j_ite_f hJs
                  (b_or_f (Bool.eq_false_iff.mpr (b_or_f (bv_ne_f h1) (bv_ne_f h2)))
                    (bv_ne_f h3))⟩
            · wp_unfold
              have hJadj' : Jadj (if neg == 0#64 then ev else 0#64 - ev, ()) m := hJadj
              refine ⟨fun hneg0 => j_ite_t hJadj' (bv_eq_t hneg0),
                fun hneg1 => j_ite_f hJadj' (b_f_ne (bv_eq_f hneg1))⟩
        · wp_unfold
          refine ⟨fun h0 => by
              have h : Jeb (if neg == 0#64 then 2#32 else BitVec.ofInt 32 (-3), ()) m :=
                hJeb (eb32, ()) rfl
              have hb : (neg == 0#64) = true := bv_eq_t h0
              simp only [hb, ↓reduceIte] at h; exact h,
            fun hne => by
              have h : Jeb (if neg == 0#64 then 2#32 else BitVec.ofInt 32 (-3), ()) m :=
                hJeb (eb32, ()) rfl
              have hb : (neg == 0#64) = false := bv_eq_f hne
              simp only [hb, Bool.false_eq_true, ↓reduceIte] at h; exact h⟩
      · wp_unfold
        have hJb0' : Jb0 (if neg == 0#64 then 0#64 else 0xCCCCCCCCCCCCCCCD#64, ()) m := hJb0
        refine ⟨fun h0 => j_ite_t hJb0' (bv_eq_t h0),
          fun hne => j_ite_f hJb0' (b_f_ne (bv_eq_f hne))⟩
    · wp_unfold
      have hJb1' : Jb1 (if neg == 0#64 then 0#64 else 0xCCCCCCCCCCCCCCCC#64, ()) m := hJb1
      refine ⟨fun h0 => j_ite_t hJb1' (bv_eq_t h0),
        fun hne => j_ite_f hJb1' (b_f_ne (bv_eq_f hne))⟩
  · wp_unfold
    have hJb2' : Jb2 (if neg == 0#64 then 0xA000000000000000#64 else 0xCCCCCCCCCCCCCCCC#64, ())
        m := hJb2
    refine ⟨fun h0 => j_ite_t hJb2' (bv_eq_t h0),
      fun hne => j_ite_f hJb2' (b_f_ne (bv_eq_f hne))⟩

end LeanQbe.T.LeanLCNF.Runtime.SoftFloat
