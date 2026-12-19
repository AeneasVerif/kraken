/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Cutsat.Spec
import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsCommon
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude

/-!
# Mode 0 WP Proof: `lia_ceildiv_fast` (`GrindCheckers.Cutsat.ProofsFastDiv`)

Complete FrameCalc WP soundness proof (`<= std3`, zero `sorry`, `set_option framecalc.check true`)
for Mode 0 (`i64`/`i128`) ceiling-division rule (`OP_CEIL_DIV`: `LE`, exact `EQ`, `DVD`),
unified onto `RuleSemantics` (`GrindScalarCoeff.i64`, `signedInt_*`, `ceildiv_rule_holds`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.GrindCheckers.Cutsat

open Int.Internal.Linear (Context)
open LeanQbe.T

/-! ## 0. Pure Arithmetic & Indexing Helpers -/

private theorem add3_lt_pow60 {base v nVars : Nat}
    (hb : base < 2 ^ 58) (hnv : nVars ≤ 65536) (hv : v < nVars) :
    base + 3 + v < 2 ^ 60 :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_le hv hnv) _)
    (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_of_lt hb) 3) 65536)
      (by decide))

private theorem idx_add3_lt {base v nVars stride len : Nat}
    (hstr : stride = nVars + 3) (hbnd : base + stride ≤ len) (hv : v < nVars) :
    base + 3 + v < len :=
  Nat.lt_of_lt_of_le (Nat.add_assoc base 3 v ▸ Nat.add_lt_add_left
    (Nat.add_comm 3 v ▸ Nat.add_lt_add_right hv 3) base) (hstr ▸ hbnd)

private theorem base_lt {b nVars stride len : Nat}
    (hstr : stride = nVars + 3) (hbnd : b + stride ≤ len) : b < len :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (hstr ▸ Nat.zero_lt_succ _)) hbnd

private theorem base_add_lt {b k nVars stride len : Nat}
    (hstr : stride = nVars + 3) (hbnd : b + stride ≤ len) (hk : k < 3) : b + k < len :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_le hk (Nat.le_add_left 3 nVars)) b)
    (hstr ▸ hbnd)

private theorem add3_u_ne_base {b u : Nat} : b + 3 + u ≠ b :=
  Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) (Nat.le_add_right _ _))

private theorem add3_u_ne_add {b k u : Nat} (hk : k < 3) : b + 3 + u ≠ b + k :=
  Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk b) (Nat.le_add_right (b + 3) u))

private theorem lt8 {xs : List (BitVec 64)} (h : xs.length = 8) {k : Nat} (hk : k < 8) :
    k < xs.length := h.symm ▸ hk

private theorem map_range_getD {α : Type} (n : Nat) (f : Nat → α) (d : α) {v : Nat} (hv : v < n) :
    ((List.range n).map f).getD v d = f v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hv]; rfl

private theorem maxFacts_stride_lt35 {nVars maxFacts stride : Nat}
    (hnv : nVars ≤ 65536) (hmf : maxFacts ≤ 65536) (hstr : stride = nVars + 3) :
    maxFacts * stride < 2 ^ 35 :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul hmf (hstr ▸ Nat.add_le_add_right hnv 3)) (by decide)

private theorem slot_lt_pow58 {k maxFacts stride : Nat}
    (hk : k ≤ maxFacts) (hmax : maxFacts * stride < 2 ^ 35) :
    k * stride < 2 ^ 58 :=
  Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right stride hk) hmax) (by decide)

private theorem eq2_of_le2 {k : Nat} (hle : k ≤ 2) (h0 : k ≠ 0) (h1 : k ≠ 1) : k = 2 :=
  Nat.le_antisymm hle
    (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (Nat.pos_of_ne_zero h0) (Ne.symm h1)))

private theorem lt_pow60_add {a k : Nat} (ha : a < 2 ^ 58) (hk : k ≤ 2) : a + k < 2 ^ 60 :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_right ha k)
    (Nat.le_trans (Nat.add_le_add_left hk _) (by decide))

private theorem bv_rem0_toNat {x d : BitVec 64} (h : x % d = 0#64) : x.toNat % d.toNat = 0 :=
  (BitVec.toNat_umod (x := x) (y := d)).symm.trans (congrArg BitVec.toNat h)

private theorem addr_add_k_mul8 (p b : BitVec 64) {base : Nat} (k : Nat)
    (hb : b.toNat = base) (hblt : base < 2 ^ 58) (hk : k ≤ 2) :
    p + (b + BitVec.ofNat 64 k) * 8#64 = p + BitVec.ofNat 64 (8 * (base + k)) :=
  addr_mul8 p _ _ ((bv64_add_k_toNat b k
    (Nat.lt_trans (lt_pow60_add (hb ▸ hblt) hk) (by decide))).trans (congrArg (· + k) hb))

private theorem addr_add3_v_mul8 (p b v : BitVec 64) {base nVars : Nat}
    (hb : b.toNat = base) (hblt : base < 2 ^ 58) (hnv : nVars ≤ 65536) (hv : v.toNat < nVars) :
    p + (b + 3#64 + v) * 8#64 = p + BitVec.ofNat 64 (8 * (base + 3 + v.toNat)) := by
  have h64 : b.toNat + (3#64 : BitVec 64).toNat + v.toNat < 2 ^ 64 := by
    rw [hb]; exact Nat.lt_trans (add3_lt_pow60 hblt hnv hv) (by decide)
  have h := Common.addr_add2_mul8 p b 3#64 v h64
  rw [hb] at h; exact h

private theorem wp_step_udiv64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hb : b.val ≠ 0#64) (hk : wp Γ Q X (k (a.val / b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.udiv 64) (a, b, ())) k) m := by
  rw [wp_let_udiv_eq]; exact ⟨hb, hk⟩

private theorem wp_step_urem64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hb : b.val ≠ 0#64) (hk : wp Γ Q X (k (a.val % b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.urem 64) (a, b, ())) k) m := by
  rw [wp_let_urem_eq]; exact ⟨hb, hk⟩

private theorem wp_load_imm_getD {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {base : Val i64} {xs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (i : Nat) (hi : i < xs.length) (hm : (array64 base xs ⋆ R) m)
    {k : Val i64 → Expr Val Cont rs} (hk : wp Γ Q X (k (xs.getD i 0#64)) m) :
    wp Γ Q X
      (Expr.let_ (op2 (.mul i64) (Arg.imm (BitVec.ofNat 64 i)) (Arg.imm 8#64)) fun p1 =>
       Expr.let_ (op2 (.add i64) (Arg.var base) (Arg.var p1.fst)) fun p2 =>
       Expr.load i64 (Arg.var p2.fst) k) m :=
  Common.wp_load_imm i hi hm (getD0_eq_getElem xs i hi ▸ hk)

private theorem wp_load_mul8 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {idx : Nat} {a : Arg Val i64} {k : BitVec 64 → Expr Val Cont rs}
    (ha : base + a.val * 8#64 = base + BitVec.ofNat 64 (8 * idx)) (hi : idx < xs.length)
    (hm : (array64 base xs ⋆ R) m) (hk : wp Γ Q X (k xs[idx]) m) :
    wp Γ Q X
      (Expr.let_ (op2 (.mul i64) a (.imm 8#64)) fun p1 =>
       Expr.let_ (op2 (.add i64) (.var base) (.var p1.fst)) fun p2 =>
       Expr.load i64 (.var p2.fst) k) m :=
  Common.wp_mul_add (wp_load_array64 ha hi hm hk)

private theorem wp_load_add_mul8 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {idx : Nat} {a b : Arg Val i64} {k : BitVec 64 → Expr Val Cont rs}
    (ha : base + (a.val + b.val) * 8#64 = base + BitVec.ofNat 64 (8 * idx)) (hi : idx < xs.length)
    (hm : (array64 base xs ⋆ R) m) (hk : wp Γ Q X (k xs[idx]) m) :
    wp Γ Q X
      (Expr.let_ (op2 (.add i64) a b) fun p0 =>
       Expr.let_ (op2 (.mul i64) (.var p0.fst) (.imm 8#64)) fun p1 =>
       Expr.let_ (op2 (.add i64) (.var base) (.var p1.fst)) fun p2 =>
       Expr.load i64 (.var p2.fst) k) m :=
  Common.wp_add_mul_add (wp_load_array64 ha hi hm hk)

private theorem wp_store_mul8 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {idx : Nat} {a v : Arg Val i64} {k : Expr Val Cont rs}
    (ha : base + a.val * 8#64 = base + BitVec.ofNat 64 (8 * idx)) (hi : idx < xs.length)
    (hm : (array64 base xs ⋆ R) m)
    (hk : ∀ m', (array64 base (xs.set idx v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X
      (Expr.let_ (op2 (.mul i64) a (.imm 8#64)) fun p1 =>
       Expr.let_ (op2 (.add i64) (.var base) (.var p1.fst)) fun p2 =>
       Expr.store v (.var p2.fst) k) m :=
  Common.wp_mul_add (wp_store_array64 ha hi hm hk)

private theorem wp_load_meta5 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {mPtr : Val i64} {ms : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hms : ms.length = 8) (hm : (array64 mPtr ms ⋆ R) m)
    {k : Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Expr Val Cont rs}
    (hk : wp Γ Q X (k (ms.getD 0 0#64) (ms.getD 1 0#64) (ms.getD 2 0#64)
      (ms.getD 5 0#64) (ms.getD 6 0#64)) m) :
    wp Γ Q X
      (Expr.let_ (op2 (.mul i64) (.imm 0#64) (.imm 8#64)) fun a0 =>
       Expr.let_ (op2 (.add i64) (.var mPtr) (.var a0.fst)) fun p0 =>
       Expr.load i64 (.var p0.fst) fun v0 =>
       Expr.let_ (op2 (.mul i64) (.imm 1#64) (.imm 8#64)) fun a1 =>
       Expr.let_ (op2 (.add i64) (.var mPtr) (.var a1.fst)) fun p1 =>
       Expr.load i64 (.var p1.fst) fun v1 =>
       Expr.let_ (op2 (.mul i64) (.imm 2#64) (.imm 8#64)) fun a2 =>
       Expr.let_ (op2 (.add i64) (.var mPtr) (.var a2.fst)) fun p2 =>
       Expr.load i64 (.var p2.fst) fun v2 =>
       Expr.let_ (op2 (.mul i64) (.imm 5#64) (.imm 8#64)) fun a5 =>
       Expr.let_ (op2 (.add i64) (.var mPtr) (.var a5.fst)) fun p5 =>
       Expr.load i64 (.var p5.fst) fun v5 =>
       Expr.let_ (op2 (.mul i64) (.imm 6#64) (.imm 8#64)) fun a6 =>
       Expr.let_ (op2 (.add i64) (.var mPtr) (.var a6.fst)) fun p6 =>
       Expr.load i64 (.var p6.fst) fun v6 => k v0 v1 v2 v5 v6) m :=
  wp_load_imm_getD 0 (lt8 hms (by decide)) hm
    (wp_load_imm_getD 1 (lt8 hms (by decide)) hm
    (wp_load_imm_getD 2 (lt8 hms (by decide)) hm
    (wp_load_imm_getD 5 (lt8 hms (by decide)) hm
    (wp_load_imm_getD 6 (lt8 hms (by decide)) hm hk))))

private theorem wp_store_fact01 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {facts dbase : BitVec 64} {fs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {base : Nat} {v0 v1 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (ha0 : facts + dbase * 8#64 = facts + BitVec.ofNat 64 (8 * base))
    (ha1 : facts + (dbase + 1#64) * 8#64 = facts + BitVec.ofNat 64 (8 * (base + 1)))
    (hi0 : base < fs.length) (hi1 : base + 1 < fs.length) (hm : (array64 facts fs ⋆ R) m)
    (hk : ∀ m', (array64 facts ((fs.set base v0.val).set (base + 1) v1.val) ⋆ R) m' →
      wp Γ Q X (k (facts + (dbase + 2#64) * 8#64, ())) m') :
    wp Γ Q X
      (Expr.let_ (op2 (.mul i64) (.var dbase) (.imm 8#64)) fun a0 =>
       Expr.let_ (op2 (.add i64) (.var facts) (.var a0.fst)) fun p0 =>
       Expr.store v0 (.var p0.fst)
       (Expr.let_ (op2 (.add i64) (.var dbase) (.imm 1#64)) fun b1 =>
        Expr.let_ (op2 (.mul i64) (.var b1.fst) (.imm 8#64)) fun a1 =>
        Expr.let_ (op2 (.add i64) (.var facts) (.var a1.fst)) fun p1 =>
        Expr.store v1 (.var p1.fst)
        (Expr.let_ (op2 (.add i64) (.var dbase) (.imm 2#64)) fun b2 =>
         Expr.let_ (op2 (.mul i64) (.var b2.fst) (.imm 8#64)) fun a2 =>
         Expr.let_ (op2 (.add i64) (.var facts) (.var a2.fst)) k))) m :=
  wp_store_mul8 ha0 hi0 hm fun _ hmA =>
    Common.wp_add_mul_add (wp_store_array64 ha1 (List.length_set.symm ▸ hi1) hmA fun mB hmB =>
      Common.wp_add_mul_add (hk mB hmB))

/-! ## 1. Pure Signed-Division & Shared Neg-Join Combinator -/

private theorem bv64_sdiv_exact_toInt (a d : BitVec 64)
    (haNe : a ≠ 0x8000000000000000#64)
    (hrem : ((if (a >>> 63#64) ≠ 0#64 then 0#64 - a else a).toNat % d.toNat) = 0) :
    let aneg := a >>> 63#64
    let amag := if aneg ≠ 0#64 then 0#64 - a else a
    let q := amag / d
    let res := if aneg ≠ 0#64 then 0#64 - q else q
    a.toInt = Int.ofNat d.toNat * res.toInt := by
  dsimp only
  have ⟨hmagLt, haInt⟩ := bv64_toSignedInt a haNe
  let neg := decide ((a >>> 63#64) ≠ 0#64)
  let amag := if (a >>> 63#64) ≠ 0#64 then 0#64 - a else a
  have hqLt : (amag / d).toNat < 2 ^ 63 := by
    rw [BitVec.toNat_udiv]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hmagLt
  have hresInt : (if (a >>> 63#64) ≠ 0#64 then 0#64 - amag / d else amag / d).toInt =
      signedInt neg (amag.toNat / d.toNat) := by
    by_cases h : (a >>> 63#64) ≠ 0#64
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]; dsimp only [neg, signedInt]
      rw [decide_eq_true h, ite_eq_left_of_eq_true _ _ (eq_true rfl), bv64_neg_mag_toInt _ hqLt,
        BitVec.toNat_udiv]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]; dsimp only [neg, signedInt]
      rw [decide_eq_false h, ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true),
        bv64_toInt_of_lt_pow63 _ hqLt, BitVec.toNat_udiv]
  rw [haInt, hresInt]
  exact signedInt_exact_div neg hrem

private noncomputable abbrev eNegIfNe0 (flag x : BitVec 64)
    (body : Tup Val [i64] → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64]]) (fun _ => Blocks.cons body Blocks.nil) fun J =>
    Expr.let_ (opCmp .ne (.var flag) (.imm 0)) fun pNn =>
    Expr.jnz (.var pNn.fst)
      (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64, args := (.imm 0, .var x, ()) }
        fun pN => Expr.jump J.fst (.var pN.fst, ()))
      (Expr.jump J.fst (.var x, ()))

private theorem wp_neg_if_ne0 {Γ : Env} {Q : Post [i64]} {X : XPost}
    {flag x : BitVec 64} {body : Tup Val [i64] → Expr Val Cont [i64]} {m : Mem 64}
    (hBody : wp Γ Q X (body (if flag ≠ 0#64 then 0#64 - x else x, ())) m) :
    wp Γ Q X (eNegIfNe0 flag x body) m :=
  Common.gc_wp_join_tup _ _ (fun ⟨v, ()⟩ m1 => m1 = m ∧ v = if flag ≠ 0#64 then 0#64 - x else x)
    (fun ⟨_, ⟨⟩⟩ _ ⟨rfl, hv⟩ => hv ▸ hBody)
    (fun _ hJ => wp_ne_imm_jnz
      (fun hne => hJ (0#64 - x, ()) m ⟨rfl, (ite_eq_left (fun h => absurd h hne)).symm⟩)
      (fun heq => hJ (x, ()) m ⟨rfl, (ite_eq_right (fun h => absurd heq h)).symm⟩))

private theorem ceildiv_fast_write3 {fsV fs0 : List (BitVec 64)}
    {nVars nFacts stride srcId : Nat} {d kW dW cW : BitVec 64}
    (hstrEq : stride = nVars + 3) (hdstBnd : nFacts * stride + stride ≤ fsV.length)
    (hPres : ∀ idx, idx < nFacts →
      decodeFastFact fsV nVars stride idx = decodeFastFact fs0 nVars stride idx)
    (hCoeffs : ∀ u, u < nVars →
      (fs0.getD (srcId * stride + 3 + u) 0#64).toInt =
        Int.ofNat d.toNat * (fsV.getD (nFacts * stride + 3 + u) 0#64).toInt) :
    let fs' := ((fsV.set (nFacts * stride) kW).set (nFacts * stride + 1) dW).set
      (nFacts * stride + 2) cW
    fs'.length = fsV.length ∧
    (∀ idx, idx < nFacts →
      decodeFastFact fs' nVars stride idx = decodeFastFact fs0 nVars stride idx) ∧
    (decodeFastFact fs' nVars stride nFacts).kind = kW.toNat ∧
    (decodeFastFact fs' nVars stride nFacts).div = Int.ofNat dW.toNat ∧
    (decodeFastFact fs' nVars stride nFacts).const = cW.toInt ∧
    (∀ u, u < nVars →
      (fs0.getD (srcId * stride + 3 + u) 0#64).toInt =
        Int.ofNat d.toNat * (fs'.getD (nFacts * stride + 3 + u) 0#64).toInt) := by
  have hlt0 := base_lt hstrEq hdstBnd
  have hlt1 := base_add_lt hstrEq hdstBnd (by decide : 1 < 3)
  have hlt2 := base_add_lt hstrEq hdstBnd (by decide : 2 < 3)
  refine ⟨by rw [List.length_set, List.length_set, List.length_set], ?_, ?_, ?_, ?_, ?_⟩
  · intro idx hidx
    rw [decodeFastFact_set_ge _ _ _ nFacts _ _ hstrEq (Nat.le_add_right _ 2) idx hidx,
      decodeFastFact_set_ge _ _ _ nFacts _ _ hstrEq (Nat.le_add_right _ 1) idx hidx,
      decodeFastFact_set_ge _ _ _ nFacts _ _ hstrEq (Nat.le_refl _) idx hidx]
    exact hPres idx hidx
  · dsimp only [decodeFastFact]
    rw [getD0_set_ne _ _ _ _ (Nat.ne_of_lt (Nat.lt_add_of_pos_right (by decide))),
      getD0_set_ne _ _ _ _ (Nat.ne_of_lt (Nat.lt_succ_self _)), getD0_set_self _ _ _ hlt0]
  · dsimp only [decodeFastFact]
    rw [getD0_set_ne _ _ _ _ (Nat.ne_of_lt (Nat.lt_succ_self _)),
      getD0_set_self _ _ _ (List.length_set.symm ▸ hlt1)]
  · dsimp only [decodeFastFact]
    rw [getD0_set_self _ _ _ (List.length_set.symm ▸ List.length_set.symm ▸ hlt2)]
  · intro u hu
    rw [getD0_set_ne _ _ _ _ (add3_u_ne_add (by decide : 2 < 3)),
      getD0_set_ne _ _ _ _ (add3_u_ne_add (by decide : 1 < 3)),
      getD0_set_ne _ _ _ _ add3_u_ne_base]
    exact hCoeffs u hu

private theorem ceildiv_fast_sound_holds {fs0 fs' : List (BitVec 64)}
    {skind sdiv sc d : BitVec 64} {nVars nFacts stride srcId : Nat}
    (hsrcLt : srcId < nFacts) (hdPos : 0 < d.toNat)
    (hsrcKind : (decodeFastFact fs0 nVars stride srcId).kind = skind.toNat)
    (hsrcDiv : (decodeFastFact fs0 nVars stride srcId).div = Int.ofNat sdiv.toNat)
    (hsrcConst : (decodeFastFact fs0 nVars stride srcId).const = sc.toInt)
    (hk' : (decodeFastFact fs' nVars stride nFacts).kind = skind.toNat)
    (hc' : ∀ u, u < nVars →
      (fs0.getD (srcId * stride + 3 + u) 0#64).toInt =
        Int.ofNat d.toNat * (fs'.getD (nFacts * stride + 3 + u) 0#64).toInt)
    (hbody : (skind.toNat = 0 ∧ (decodeFastFact fs' nVars stride nFacts).const =
        ceilDivInt sc.toInt (Int.ofNat d.toNat)) ∨
      (skind.toNat = 1 ∧ sc.toInt =
        Int.ofNat d.toNat * (decodeFastFact fs' nVars stride nFacts).const) ∨
      (skind.toNat = 2 ∧
        sc.toInt = Int.ofNat d.toNat * (decodeFastFact fs' nVars stride nFacts).const ∧
        Int.ofNat sdiv.toNat = Int.ofNat d.toNat *
          (decodeFastFact fs' nVars stride nFacts).div ∧
        0 < (decodeFastFact fs' nVars stride nFacts).div)) :
    ∀ ctx, (∀ idx, idx < nFacts → (decodeFastFact fs0 nVars stride idx).holds ctx) →
      (decodeFastFact fs' nVars stride nFacts).holds ctx := fun ctx hAll => by
  refine (GrindScalarCoeff.i64 nVars 0 0 stride).ceildiv_rule_holds ctx fs0 fs' srcId nFacts
    (Int.ofNat d.toNat) (Int.ofNat_lt.mpr hdPos) (hAll srcId hsrcLt)
    (by dsimp only [GrindScalarCoeff.i64]; rw [hk', hsrcKind])
    (fun v hv => by
      have hv' : v < nVars := hv
      dsimp only [GrindScalarCoeff.i64, decodeFastFact]
      rw [map_range_getD _ _ _ hv', map_range_getD _ _ _ hv']
      exact hc' v hv') ?_
  dsimp only [GrindScalarCoeff.i64]; rw [hsrcKind, hsrcConst, hsrcDiv]; exact hbody

private theorem ceildiv_fast_kind0_toInt {sc d cm : BitVec 64}
    (hdPos : 0 < d.toNat) (hscNe : sc ≠ 0x8000000000000000#64)
    (hcm : cm = if (sc >>> 63#64) ≠ 0#64 then 0#64 - sc else sc) :
    (sc >>> 63#64 = 0#64 → cm % d ≠ 0#64 →
      (cm / d).toNat < (0x7fffffffffffffff#64 : BitVec 64).toNat →
      (cm / d + 1#64).toInt = ceilDivInt sc.toInt (Int.ofNat d.toNat)) ∧
    (sc >>> 63#64 = 0#64 → cm % d = 0#64 →
      (cm / d).toInt = ceilDivInt sc.toInt (Int.ofNat d.toNat)) ∧
    (sc >>> 63#64 ≠ 0#64 →
      (0#64 - cm / d).toInt = ceilDivInt sc.toInt (Int.ofNat d.toNat)) := by
  have ⟨hcmagLt, hscInt⟩ := bv64_toSignedInt sc hscNe
  have hcqVal : (cm / d).toNat = cm.toNat / d.toNat := BitVec.toNat_udiv
  have hcrVal : (cm % d).toNat = cm.toNat % d.toNat := BitVec.toNat_umod
  have hcmLt : cm.toNat < 2 ^ 63 := hcm ▸ hcmagLt
  have hcqLt : (cm / d).toNat < 2 ^ 63 :=
    hcqVal ▸ Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hcmLt
  refine ⟨fun hcn0 hcrNe hLtMax => ?_, fun hcn0 hcrEq => ?_, fun hcnNe => ?_⟩
  · have hsc0 : sc.toInt = signedInt false cm.toNat := by
      rw [hscInt, ← hcm, decide_eq_false fun h => h hcn0]
    have haddLt63 : (cm / d).toNat + 1 < 2 ^ 63 :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_right hLtMax 1) (by decide)
    have haddNat : (cm / d + 1#64).toNat = (cm / d).toNat + 1 :=
      bv64_add1_toNat (cm / d) (Nat.lt_trans haddLt63 (by decide))
    rw [bv64_toInt_of_lt_pow63 _ (haddNat.symm ▸ haddLt63), haddNat, hcqVal, hsc0]
    exact signedInt_ceilDiv_pos_rem hdPos fun h0 =>
      hcrNe (BitVec.eq_of_toNat_eq (hcrVal.trans h0))
  · have hsc0 : sc.toInt = signedInt false cm.toNat := by
      rw [hscInt, ← hcm, decide_eq_false fun h => h hcn0]
    rw [bv64_toInt_of_lt_pow63 _ hcqLt, hcqVal, hsc0]
    exact signedInt_ceilDiv_else false hdPos (Or.inr (bv_rem0_toNat hcrEq))
  · have hsc1 : sc.toInt = signedInt true cm.toNat := by rw [hscInt, hcm, decide_eq_true hcnNe]
    rw [bv64_neg_mag_toInt _ hcqLt, hcqVal, hsc1]
    exact signedInt_ceilDiv_else true hdPos (Or.inl rfl)

private theorem ceildiv_fast_kind2_div {sdiv d : BitVec 64}
    (hsdrEq : sdiv % d = 0#64) (hndNe : sdiv / d ≠ 0#64) :
    Int.ofNat sdiv.toNat = Int.ofNat d.toNat * Int.ofNat (sdiv / d).toNat ∧
    (0 : Int) < Int.ofNat (sdiv / d).toNat := by
  have hndPos : 0 < (sdiv / d).toNat :=
    Nat.pos_of_ne_zero fun h0 => hndNe (BitVec.eq_of_toNat_eq h0)
  refine ⟨?_, Int.ofNat_lt.mpr hndPos⟩
  have h1 := Nat.div_add_mod sdiv.toNat d.toNat
  rw [bv_rem0_toNat hsdrEq, Nat.add_zero] at h1
  rw [BitVec.toNat_udiv]
  exact (congrArg Int.ofNat h1.symm).trans (Int.natCast_mul _ _)

/-! ## 2. `lia_ceildiv_fast_wp` -/

/-- WP soundness of `lia_ceildiv_fast`. -/
public theorem lia_ceildiv_fast_wp (Γ : Env) :
    ∀ xs m Q X, liaCeilDivFastSpec xs m Q X → Func.wp Γ lia_ceildiv_fast_body xs m Q X := by
  rintro ⟨cert, cwords, mPtr, facts, ⟨⟩⟩ m Q X
    ⟨cs, ms, fs, R, hcw, hcsLt, hmsLen, hnvLe, hmfLe, hmfPos, hnfLe, hstrEq, hfsLen, hoffLe, hm, hQ⟩
  let nVars := (ms.getD 0 0#64).toNat; let nFacts := (ms.getD 1 0#64).toNat
  let maxFacts := (ms.getD 2 0#64).toNat; let stride := (ms.getD 5 0#64).toNat
  let off0 := (ms.getD 6 0#64).toNat
  have hFail0 : ∀ (fs' : List (BitVec 64)) (m' : Mem 64),
      fs'.length = fs.length →
      (array64 cert cs ⋆ array64 mPtr ms ⋆ array64 facts fs' ⋆ R) m' → Q (0#64, ()) m' :=
    fun fs' m' hfl hm' =>
      hQ 0#64 ms fs' m' (Or.inl rfl) hmsLen hfl hm' (fun h => absurd h (by decide))
  have hF0 := hFail0 fs m rfl hm
  have hmM := Common.sep3_2 hm; have hmC := Common.sep3_1 hm; have hmF := Common.sep3_3 hm
  dsimp only [Func.wp, lia_ceildiv_fast_body]
  refine wp_load_meta5 hmsLen hmM (Common.wp_jnz_uge (fun _ => hF0) fun hnfLt =>
    Common.wp_step_add_i64 (Common.wp_jnz_ugt (fun _ => hF0) fun hoffNotGt => ?_))
  have hoffLt58 : off0 < 2 ^ 58 := Nat.lt_of_le_of_lt hoffLe hcsLt
  have hoffN : (ms.getD 6 0#64 + 2#64).toNat = off0 + 2 :=
    bv64_add_k_toNat _ 2 (Nat.lt_trans (lt_pow60_add hoffLt58 (by decide)) (by decide))
  have hoff2 : off0 + 2 ≤ cs.length := by
    change (ms.getD 6 0#64 + 2#64).toNat ≤ cwords.toNat at hoffNotGt
    rw [hoffN, hcw] at hoffNotGt; exact hoffNotGt
  have hoff0Lt : off0 < cs.length :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hoff2
  have hoff1Lt : off0 + 1 < cs.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) off0) hoff2
  refine wp_load_mul8 (addr_mul8 cert _ off0 rfl) hoff0Lt hmC
    (wp_load_add_mul8 (addr_add_k_mul8 cert _ 1 rfl hoffLt58 (by decide)) hoff1Lt hmC
    (Common.wp_step_add_i64 (Common.wp_jnz_uge (fun _ => hF0) fun hsrcLt =>
      wp_eq_imm_jnz (fun _ => hF0) fun hdNe0 =>
      Common.wp_step_mul_i64 (Common.wp_step_mul_i64 ?_))))
  dsimp only [Arg.val] at hnfLt hsrcLt hdNe0
  let srcIdBv := cs[off0]'hoff0Lt; let d := cs[off0 + 1]'hoff1Lt
  have hdPos : 0 < d.toNat := Nat.pos_of_ne_zero fun h0 => hdNe0 (BitVec.eq_of_toNat_eq h0)
  have ⟨hsbaseEq, hsbaseBnd, _, _, _⟩ := fast_slot_mul_props srcIdBv (ms.getD 5 0#64) nVars
    srcIdBv.toNat maxFacts stride fs.length hnvLe hmfLe hstrEq (Nat.lt_trans hsrcLt hnfLt)
    hfsLen rfl rfl
  have ⟨hdbaseEq, hdbaseBnd, _, _, _⟩ := fast_slot_mul_props (ms.getD 1 0#64) (ms.getD 5 0#64)
    nVars nFacts maxFacts stride fs.length hnvLe hmfLe hstrEq hnfLt hfsLen rfl rfl
  have hmaxLt := maxFacts_stride_lt35 hnvLe hmfLe hstrEq
  have hsbLt58 := slot_lt_pow58 (Nat.le_of_lt (Nat.lt_trans hsrcLt hnfLt)) hmaxLt
  have hdbLt58 := slot_lt_pow58 (Nat.le_of_lt hnfLt) hmaxLt
  let sbaseBv := srcIdBv * ms.getD 5 0#64
  let dbaseBv := ms.getD 1 0#64 * ms.getD 5 0#64
  have hlt0 := base_lt hstrEq hsbaseBnd
  have hlt1 := base_add_lt hstrEq hsbaseBnd (by decide : 1 < 3)
  have hlt2 := base_add_lt hstrEq hsbaseBnd (by decide : 2 < 3)
  refine wp_load_mul8 (addr_mul8 facts sbaseBv (srcIdBv.toNat * stride) hsbaseEq) hlt0 hmF
    (wp_load_add_mul8 (addr_add_k_mul8 facts sbaseBv 1 hsbaseEq hsbLt58 (by decide)) hlt1 hmF
    (wp_load_add_mul8 (addr_add_k_mul8 facts sbaseBv 2 hsbaseEq hsbLt58 (by decide)) hlt2 hmF
    (wp_ugt_imm_jnz (fun _ => hF0) fun hskLe =>
      wp_eq_imm_jnz (fun _ => hF0) fun hscNe => ?_)))
  let skind := fs[srcIdBv.toNat * stride]'hlt0
  let sdiv := fs[srcIdBv.toNat * stride + 1]'hlt1
  let sc := fs[srcIdBv.toNat * stride + 2]'hlt2
  have hsrcKind : (decodeFastFact fs nVars stride srcIdBv.toNat).kind = skind.toNat := by
    dsimp only [decodeFastFact]; rw [getD0_eq_getElem _ _ hlt0]
  have hsrcDiv : (decodeFastFact fs nVars stride srcIdBv.toNat).div = Int.ofNat sdiv.toNat := by
    dsimp only [decodeFastFact]; rw [getD0_eq_getElem _ _ hlt1]
  have hsrcConst : (decodeFastFact fs nVars stride srcIdBv.toNat).const = sc.toInt := by
    dsimp only [decodeFastFact]; rw [getD0_eq_getElem _ _ hlt2]
  let I_v : BitVec 64 × PUnit → Mem 64 → Prop :=
    fun ⟨v, ()⟩ mV =>
      ∃ fsV : List (BitVec 64),
        fsV.length = fs.length ∧
        (array64 cert cs ⋆ array64 mPtr ms ⋆ array64 facts fsV ⋆ R) mV ∧
        v.toNat ≤ nVars ∧
        (∀ idx, idx < nFacts →
          decodeFastFact fsV nVars stride idx = decodeFastFact fs nVars stride idx) ∧
        (∀ u, u < nVars →
          fsV.getD (srcIdBv.toNat * stride + 3 + u) 0#64 =
            fs.getD (srcIdBv.toNat * stride + 3 + u) 0#64) ∧
        ∀ u, u < v.toNat →
          (fs.getD (srcIdBv.toNat * stride + 3 + u) 0#64).toInt =
            Int.ofNat d.toNat * (fsV.getD (nFacts * stride + 3 + u) 0#64).toInt
  refine wp_while_record_mem id (fun p => nVars - p.1.toNat) I_v
    (fun Jv hJv => hJv (0#64, ()) m
      ⟨fs, rfl, hm, Nat.zero_le _, fun _ _ => rfl, fun _ _ => rfl,
        fun _ hu => absurd hu (Nat.not_lt_zero _)⟩) ?_
  rintro Jv ⟨v, ⟨⟩⟩ mV ⟨fsV, hfsVLen, hmV, hvLe, hVPres, hSrcPres, hVdiv⟩ hVRec
  have hFV := hFail0 fsV mV hfsVLen hmV
  dsimp only [Blocks.get, id_eq]
  refine wp_ult_jnz (a := v) (fun hvLt => ?_) (fun hvNot => ?_)
  · have hsLt := idx_add3_lt hstrEq (hfsVLen.symm ▸ hsbaseBnd) hvLt
    have hdLt := idx_add3_lt hstrEq (hfsVLen.symm ▸ hdbaseBnd) hvLt
    refine Common.wp_add2_mul_add (wp_load_array64
      (addr_add3_v_mul8 facts sbaseBv v hsbaseEq hsbLt58 hnvLe hvLt) hsLt (Common.sep3_3 hmV) ?_)
    let a := fsV[srcIdBv.toNat * stride + 3 + v.toNat]'hsLt
    refine wp_eq_imm_jnz (fun _ => hFV) fun haNe =>
      Common.wp_step_lshr_i64 (wp_neg_if_ne0 ?_)
    let am := if (a >>> 63#64) ≠ 0#64 then 0#64 - a else a
    refine wp_step_urem64 hdNe0 (wp_ne_imm_jnz (fun _ => hFV) fun hrem0 =>
      wp_step_udiv64 hdNe0 (Common.wp_add2_mul_add (wp_neg_if_ne0 ?_)))
    refine wp_store_array64 (addr_add3_v_mul8 facts dbaseBv v hdbaseEq hdbLt58 hnvLe hvLt)
      hdLt (Common.sep3_3 hmV) fun m' hm' => Common.wp_step_add_i64 ?_
    have hv1 : (v + 1#64).toNat = v.toNat + 1 := bv64_add1_toNat v
      (Nat.lt_trans (Nat.add_lt_add_right (Nat.lt_of_lt_of_le hvLt hnvLe) 1) (by decide))
    refine hVRec (v + 1#64, ()) m'
      (by dsimp only; rw [hv1]; exact Nat.sub_lt_sub_left hvLt (Nat.lt_succ_self _))
      ⟨_, List.length_set.trans hfsVLen, Common.sep3_3_back hm', hv1 ▸ hvLt, ?_, ?_, ?_⟩
    · intro idx hidx
      rw [decodeFastFact_set_ge _ _ _ nFacts _ _ hstrEq
        (by rw [Nat.add_assoc]; exact Nat.le_add_right _ _) idx hidx]
      exact hVPres idx hidx
    · intro u hu
      have hle : (srcIdBv.toNat + 1) * stride ≤ nFacts * stride :=
        Nat.mul_le_mul_right stride hsrcLt
      rw [Nat.add_mul, Nat.one_mul] at hle
      rw [getD0_set_ne _ _ _ _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le
        (idx_add3_lt hstrEq hle hu)
        (Nat.le_trans (Nat.le_add_right _ 3) (Nat.le_add_right _ _))))]
      exact hSrcPres u hu
    · intro u hu
      rw [hv1] at hu
      by_cases heq : u = v.toNat
      · rw [heq, ← hSrcPres v.toNat hvLt, getD0_set_self _ _ _ hdLt, getD0_eq_getElem _ _ hsLt]
        exact bv64_sdiv_exact_toInt a d haNe (bv_rem0_toNat hrem0)
      · rw [getD0_set_ne _ _ _ _ fun h => heq (Nat.add_left_cancel h)]
        exact hVdiv u (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hu) heq)
  · have hvEq : v.toNat = nVars := Nat.le_antisymm hvLe hvNot
    have hdstBnd : nFacts * stride + stride ≤ fsV.length := hfsVLen.symm ▸ hdbaseBnd
    have hdlt0 := base_lt hstrEq hdstBnd
    have hdlt1 := base_add_lt hstrEq hdstBnd (by decide : 1 < 3)
    have hdlt2 := base_add_lt hstrEq hdstBnd (by decide : 2 < 3)
    have ha0 := addr_mul8 facts dbaseBv (nFacts * stride) hdbaseEq
    have ha1 := addr_add_k_mul8 facts dbaseBv 1 hdbaseEq hdbLt58 (by decide)
    have ha2 := addr_add_k_mul8 facts dbaseBv 2 hdbaseEq hdbLt58 (by decide)
    have hWrite3 := fun (kW dW cW : BitVec 64) => ceildiv_fast_write3 hstrEq hdstBnd hVPres
      (fun u hu => hVdiv u (hvEq.symm ▸ hu)) (kW := kW) (dW := dW) (cW := cW)
    let P_end : Tup Val [] → Mem 64 → Prop := fun _ mE =>
      ∃ fs' : List (BitVec 64), fs'.length = fs.length ∧
        (array64 cert cs ⋆ array64 mPtr ms ⋆ array64 facts fs' ⋆ R) mE ∧
        (∀ idx, idx < nFacts →
          decodeFastFact fs' nVars stride idx = decodeFastFact fs nVars stride idx) ∧
        ∀ ctx, (∀ idx, idx < nFacts → (decodeFastFact fs nVars stride idx).holds ctx) →
          (decodeFastFact fs' nVars stride nFacts).holds ctx
    refine Common.wp_step_lshr_i64 (wp_neg_if_ne0 ?_)
    let cm := if (sc >>> 63#64) ≠ 0#64 then 0#64 - sc else sc
    have ⟨hk0PosRem, hk0PosZero, hk0Neg⟩ := ceildiv_fast_kind0_toInt hdPos hscNe (cm := cm) rfl
    refine wp_step_udiv64 hdNe0 (wp_step_urem64 hdNe0 (Common.gc_wp_join_tup _ _ P_end ?_ ?_))
    · rintro ⟨⟩ mE ⟨fs', hfs'Len, hmE, hPres', hHolds'⟩
      refine Common.wp_mul_add (Common.wp_step_add_i64 (wp_store_array64
        (Common.addr_mul8_imm mPtr 1) (lt8 hmsLen (by decide)) (Common.sep3_2 hmE) fun m3 hm3 =>
        wp_store_mul8 (Common.addr_mul8_imm mPtr 6)
          (List.length_set.symm ▸ lt8 hmsLen (by decide)) hm3 fun m4 hm4 => ?_))
      let ms' := (ms.set 1 (ms.getD 1 0#64 + 1#64)).set 6 (ms.getD 6 0#64 + 2#64)
      have hms'Len : ms'.length = 8 := by rw [List.length_set, List.length_set, hmsLen]
      refine hQ 1#64 ms' fs' m4 (Or.inr rfl) hms'Len hfs'Len (Common.sep3_2_back hm4) fun _ => ?_
      have ⟨hCfg, h3, h1, h6Ge, h6Le⟩ := fast_meta_set16_post ms ms'
        (ms.getD 6 0#64 + 2#64) nFacts maxFacts cs.length hmsLen rfl
        hnfLt hmfLe (hoffN.symm ▸ Nat.le_add_right off0 2) (hoffN.symm ▸ hoff2)
        (by dsimp only [ms']; rw [getD0_eq_getElem ms 1 (lt8 hmsLen (by decide))])
      exact ⟨⟨hms'Len, hCfg.1, hCfg.2.1, hCfg.2.2.1, hCfg.2.2.2⟩,
        h3, h1, hnfLt, h6Ge, h6Le, hPres', hHolds'⟩
    · intro Jend hJend
      refine wp_eq_imm_jnz (fun hk0Eq => ?_) (fun hkNe0Eq => ?_)
      · have hk0 : skind.toNat = 0 := congrArg BitVec.toNat hk0Eq
        refine Common.gc_wp_join_tup _ _ (fun ⟨oc, ()⟩ m2 => mV = m2 ∧
          oc.toInt = ceilDivInt sc.toInt (Int.ofNat d.toNat)) ?_ ?_
        · rintro ⟨oc, ⟨⟩⟩ m2 ⟨rfl, hoc⟩
          refine wp_store_fact01 ha0 ha1 hdlt0 hdlt1 (Common.sep3_3 hmV) fun mB hmB =>
            wp_store_array64 ha2 (List.length_set.symm ▸ List.length_set.symm ▸ hdlt2) hmB
              fun mC hmC => ?_
          have ⟨hfl, hp', hk', _, hco', hc'⟩ := hWrite3 0#64 0#64 oc
          exact hJend () mC ⟨_, hfl.trans hfsVLen, Common.sep3_3_back hmC, hp',
            ceildiv_fast_sound_holds hsrcLt hdPos hsrcKind hsrcDiv hsrcConst
              (by rw [hk', hk0]; rfl) hc' (Or.inl ⟨hk0, by rw [hco', hoc]⟩)⟩
        · intro Joc hJoc
          refine wp_eq_imm_jnz (fun hcn0 => ?_)
            (fun hcnNe => Common.wp_step_sub_i64 (hJoc (0#64 - cm / d, ()) mV ⟨rfl, hk0Neg hcnNe⟩))
          refine Common.gc_wp_join_tup _ _ (fun ⟨oc, ()⟩ m2 => mV = m2 ∧
            oc.toInt = ceilDivInt sc.toInt (Int.ofNat d.toNat))
            (fun ⟨oc, ⟨⟩⟩ _ ⟨rfl, hoc⟩ => hJoc (oc, ()) mV ⟨rfl, hoc⟩) fun Joc1 hJoc1 =>
            wp_ne_imm_jnz (fun hcrNe => Common.wp_jnz_uge (fun _ => hFV) fun hLtMax =>
              Common.wp_step_add_i64 (hJoc1 (cm / d + 1#64, ()) mV
                ⟨rfl, hk0PosRem hcn0 hcrNe hLtMax⟩))
              (fun hcrEq => hJoc1 (cm / d, ()) mV ⟨rfl, hk0PosZero hcn0 hcrEq⟩)
      · have hkNe0 : skind.toNat ≠ 0 := fun h0 => hkNe0Eq (BitVec.eq_of_toNat_eq h0)
        refine Common.gc_wp_join_tup _ _ P_end (fun _ mE h => hJend () mE h) fun Jend1 hJend1 =>
          wp_eq_imm_jnz (fun hk1Eq => ?_) (fun hkNe1Eq => ?_)
        · have hk1 : skind.toNat = 1 := congrArg BitVec.toNat hk1Eq
          refine wp_ne_imm_jnz (fun _ => hFV) fun hcrEq =>
            wp_store_fact01 ha0 ha1 hdlt0 hdlt1 (Common.sep3_3 hmV) fun mB hmB =>
            wp_neg_if_ne0 (wp_store_array64 ha2
              (List.length_set.symm ▸ List.length_set.symm ▸ hdlt2) hmB fun mC hmC => ?_)
          let ov := if (sc >>> 63#64) ≠ 0#64 then 0#64 - cm / d else cm / d
          have ⟨hfl, hp', hk', _, hco', hc'⟩ := hWrite3 1#64 0#64 ov
          refine hJend1 () mC ⟨_, hfl.trans hfsVLen, Common.sep3_3_back hmC, hp',
            ceildiv_fast_sound_holds hsrcLt hdPos hsrcKind hsrcDiv hsrcConst
              (by rw [hk', hk1]; rfl) hc' (Or.inr (Or.inl ⟨hk1, ?_⟩))⟩
          rw [hco']; exact bv64_sdiv_exact_toInt sc d hscNe (bv_rem0_toNat hcrEq)
        · have hk2 : skind.toNat = 2 :=
            eq2_of_le2 hskLe hkNe0 fun h1 => hkNe1Eq (BitVec.eq_of_toNat_eq h1)
          refine wp_ne_imm_jnz (fun _ => hFV) fun hcrEq =>
            wp_step_urem64 hdNe0 (wp_ne_imm_jnz (fun _ => hFV) fun hsdrEq =>
            wp_step_udiv64 hdNe0 (wp_eq_imm_jnz (fun _ => hFV) fun hndNe =>
            wp_store_fact01 ha0 ha1 hdlt0 hdlt1 (Common.sep3_3 hmV) fun mB hmB =>
            wp_neg_if_ne0 (wp_store_array64 ha2
              (List.length_set.symm ▸ List.length_set.symm ▸ hdlt2) hmB fun mC hmC => ?_)))
          have ⟨hdivEq, hndPos⟩ := ceildiv_fast_kind2_div hsdrEq hndNe
          let ov := if (sc >>> 63#64) ≠ 0#64 then 0#64 - cm / d else cm / d
          have ⟨hfl, hp', hk', hd', hco', hc'⟩ := hWrite3 2#64 (sdiv / d) ov
          refine hJend1 () mC ⟨_, hfl.trans hfsVLen, Common.sep3_3_back hmC, hp',
            ceildiv_fast_sound_holds hsrcLt hdPos hsrcKind hsrcDiv hsrcConst
              (by rw [hk', hk2]; rfl) hc'
              (Or.inr (Or.inr ⟨hk2, ?_, hd' ▸ hdivEq, hd' ▸ hndPos⟩))⟩
          rw [hco']; exact bv64_sdiv_exact_toInt sc d hscNe (bv_rem0_toNat hcrEq)

end LeanQbe.T.Examples.GrindCheckers.Cutsat
