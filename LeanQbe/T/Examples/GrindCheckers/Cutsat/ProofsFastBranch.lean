/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Cutsat.Spec
import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsCommon
import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsFastLoad
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude

/-!
# Mode 0 WP Proofs: `lia_branch_fast` & `lia_unsat_fast` (`GrindCheckers.Cutsat.ProofsFastBranch`)

FrameCalc WP soundness proofs (`<= std3`, zero `sorry`, `set_option framecalc.check true`) for
Mode 0 (`i64`) branch split (`lia_branch_fast_wp`) and refutation/pop (`lia_unsat_fast_wp`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.GrindCheckers.Cutsat

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC

/-! ## 1. Pure Arithmetic, Separation, & Signed `BitVec 64` Helpers -/

private theorem bv64_add_k_mul8_eq (b idx : BitVec 64) (n k : Nat) (hn : idx.toNat = n)
    (hlt : n + k < 2 ^ 64) :
    b + (idx + BitVec.ofNat 64 k) * (8 : BitVec 64) = b + BitVec.ofNat 64 (8 * (n + k)) :=
  addr_mul8 b _ _ (by rw [bv64_add_k_toNat idx k (hn.symm ▸ hlt), hn])
private theorem add_lt_pow64_of_lt40 {x k : Nat} (hx : x < 2 ^ 40) (hk : k < 2 ^ 40) :
    x + k < 2 ^ 64 := Nat.lt_trans (Nat.add_lt_add hx hk) (by decide)
private theorem bv64_add_k_add_toNat (a v : BitVec 64) (n k : Nat) (ha : a.toNat = n)
    (hn : n < 2 ^ 40) (hk : k < 2 ^ 20) (hv : v.toNat < 2 ^ 20) :
    (a + BitVec.ofNat 64 k + v).toNat = n + k + v.toNat := by
  have h1 : (a + BitVec.ofNat 64 k).toNat = n + k :=
    (bv64_add_k_toNat a k (ha.symm ▸ Nat.lt_trans (Nat.add_lt_add hn hk) (by decide))).trans
      (congrArg (· + k) ha)
  rw [bv64_add_toNat _ v (h1.symm ▸ Nat.lt_trans (Nat.add_lt_add (Nat.add_lt_add hn hk) hv)
    (by decide)), h1]
private theorem getD0_set_add_ne (xs : List (BitVec 64)) (a k : Nat) (v : BitVec 64) (hk : 0 < k) :
    (xs.set (a + k) v).getD a 0#64 = xs.getD a 0#64 :=
  getD0_set_ne _ _ _ _ (Nat.ne_of_lt (Nat.lt_add_of_pos_right hk))
private theorem nat_add_ne_add {a j k : Nat} (h : j < k) : a + j ≠ a + k :=
  Nat.ne_of_lt (Nat.add_lt_add_left h a)
private theorem nat_ne_add_ge {b j k v : Nat} (h : j < k) : b + j ≠ b + k + v :=
  Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left h b) (Nat.le_add_right _ v))
private theorem fl_two_lt_stride (L : FastLayout) : 2 < L.stride :=
  L.hstrEq ▸ Nat.lt_of_lt_of_le (by decide : 2 < 3) (Nat.le_add_left 3 L.nVars)
private theorem fl_idx_add3_lt (L : FastLayout) {base v len : Nat} (hb : base + L.stride ≤ len)
    (hv : v < L.nVars) : base + 3 + v < len := by
  rw [Nat.add_assoc]; exact Nat.lt_of_lt_of_le
    (Nat.add_lt_add_left (L.hstrEq.symm ▸ Nat.add_comm 3 L.nVars ▸ Nat.add_lt_add_left hv 3) _) hb
private theorem fl_idx_add4_lt (L : FastLayout) {base v len : Nat}
    (hb : base + (L.stride + 1) ≤ len) (hv : v < L.nVars) : base + 4 + v < len := by
  rw [Nat.add_assoc]
  have h4 : 4 + v < L.stride + 1 := by
    rw [L.hstrEq, Nat.add_assoc, Nat.add_comm L.nVars 4]; exact Nat.add_lt_add_left hv 4
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left h4 _) hb
private theorem map_range_getD {α : Type _} (n u : Nat) (d : α) (f : Nat → α) (hu : u < n) :
    ((List.range n).map f).getD u d = f u := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hu]; rfl
private theorem sep_cmfb_cf {C M F B R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ M ⋆ F ⋆ B ⋆ R) m) : (C ⋆ F ⋆ (M ⋆ B ⋆ R)) m := by fperm h
private theorem sep_cf_cmfb {C M F B R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ F ⋆ (M ⋆ B ⋆ R)) m) : (C ⋆ M ⋆ F ⋆ B ⋆ R) m := by fperm h
private theorem sep_cf_bmf {C M F B R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ F ⋆ (M ⋆ B ⋆ R)) m) : (B ⋆ (C ⋆ M ⋆ F ⋆ R)) m := by fperm h
private theorem sep_cmfbr_b {C M F B R : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ (C ⋆ M ⋆ F ⋆ R)) m) : (C ⋆ M ⋆ F ⋆ B ⋆ R) m := by fperm h
private theorem fastMetaSameCfg_set3 {ms : List (BitVec 64)} (hms : ms.length = 8)
    (i j k : Nat) (vi vj vk : BitVec 64) (hi : ∀ t ∈ [0, 2, 4, 5], t ≠ i)
    (hj : ∀ t ∈ [0, 2, 4, 5], t ≠ j) (hk : ∀ t ∈ [0, 2, 4, 5], t ≠ k) :
    FastMetaSameCfg ms (((ms.set i vi).set j vj).set k vk) :=
  have g (t : Nat) (ht : t ∈ [0, 2, 4, 5]) :
      ((((ms.set i vi).set j vj).set k vk).getD t 0#64) = ms.getD t 0#64 := by
    rw [getD0_set_ne _ _ _ _ (hk t ht), getD0_set_ne _ _ _ _ (hj t ht),
      getD0_set_ne _ _ _ _ (hi t ht)]
  ⟨len_set (len_set (len_set hms)), g 0 (by decide), g 2 (by decide),
    g 4 (by decide), g 5 (by decide)⟩
private theorem getD0_set3_all (xs : List (BitVec 64)) (a : Nat) (v0 v1 v2 : BitVec 64)
    (ha : a + 2 < xs.length) :
    let xs3 := ((xs.set a v0).set (a + 1) v1).set (a + 2) v2
    xs3.length = xs.length ∧ xs3.getD a 0#64 = v0 ∧ xs3.getD (a + 2) 0#64 = v2 :=
  ⟨len_set (len_set (len_set rfl)), by
    rw [getD0_set_add_ne _ _ 2 _ (by decide), getD0_set_add_ne _ _ 1 _ (by decide),
      getD0_set_self _ _ _ (Nat.lt_of_le_of_lt (Nat.le_add_right a 2) ha)],
    getD0_set_self _ _ _ (set_lt (set_lt ha))⟩
private theorem getD0_set4_all (xs : List (BitVec 64)) (a : Nat) (v0 v1 v2 v3 : BitVec 64)
    (ha : a + 3 < xs.length) :
    let xs4 := (((xs.set a v0).set (a + 1) v1).set (a + 2) v2).set (a + 3) v3
    xs4.length = xs.length ∧ xs4.getD a 0#64 = v0 ∧
      xs4.getD (a + 1) 0#64 = v1 ∧ xs4.getD (a + 3) 0#64 = v3 :=
  ⟨len_set (len_set (len_set (len_set rfl))), by
    rw [getD0_set_add_ne _ _ 3 _ (by decide), getD0_set_add_ne _ _ 2 _ (by decide),
      getD0_set_add_ne _ _ 1 _ (by decide),
      getD0_set_self _ _ _ (Nat.lt_of_le_of_lt (Nat.le_add_right a 3) ha)], by
    rw [getD0_set_ne _ _ _ _ (nat_add_ne_add (by decide)),
      getD0_set_ne _ _ _ _ (nat_add_ne_add (by decide)), getD0_set_self _ _ _
        (set_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 1 ≤ 3) a) ha))],
    getD0_set_self _ _ _ (set_lt (set_lt (set_lt ha)))⟩
private theorem bv64_unsat_pos (c : BitVec 64) (hne0 : c ≠ 0#64) (hmsb : c >>> 63#64 = 0#64) :
    0 < c.toInt := by
  have hneMin : c ≠ 0x8000000000000000#64 := fun h => by subst h; revert hmsb; decide
  have hf : ¬ (c >>> 63#64) ≠ 0#64 := fun h => h hmsb
  rw [(bv64_toSignedInt c hneMin).2, decide_eq_false hf, ite_eq_right_of_eq_false _ _ (eq_false hf)]
  exact signedInt_pos (bv64_pos_of_ne0 hne0)
private theorem bv64_unsat_ne0 (c : BitVec 64) (hneMin : c ≠ 0x8000000000000000#64)
    (hne0 : c ≠ 0#64) : c.toInt ≠ 0 := by
  rw [(bv64_toSignedInt c hneMin).2]; refine signedInt_ne_zero _ ?_
  by_cases h : (c >>> 63#64) ≠ 0#64
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h), BitVec.toNat_sub,
      show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.add_zero,
      Nat.mod_eq_of_lt (Nat.sub_lt (by decide : 0 < 2 ^ 64) (bv64_pos_of_ne0 hne0))]
    exact Nat.sub_pos_of_lt c.isLt
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]; exact bv64_pos_of_ne0 hne0
private theorem bv64_unsat_not_dvd (c d : BitVec 64) (hneMin : c ≠ 0x8000000000000000#64)
    (hmod : (if (c >>> 63#64) ≠ 0#64 then 0#64 - c else c) % d ≠ 0#64) :
    ¬ (Int.ofNat d.toNat ∣ c.toInt) := by
  rw [(bv64_toSignedInt c hneMin).2]
  exact signedInt_not_dvd_of_mod_ne _ fun h0 =>
    hmod (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_umod]; exact h0))

/-! ## 2. Compact Fused Multi-Step WP Combinators (Bare-Var Zero-Copy Stepping) -/

private def eLdI (b : Val i64) (i : Nat) (k : Val i64 → Expr Val Cont [i64]) :=
  Expr.let_ (op2 (.mul i64) (.imm (BitVec.ofNat 64 i)) (.imm 8#64)) fun p1 =>
  .let_ (op2 (.add i64) (.var b) (.var p1.1)) fun p2 => .load i64 (.var p2.1) k
private def eLdO (b : Val i64) (x : Arg Val i64) (k : Val i64 → Expr Val Cont [i64]) :=
  Expr.let_ (op2 (.mul i64) x (.imm 8#64)) fun p1 =>
  .let_ (op2 (.add i64) (.var b) (.var p1.1)) fun p2 => .load i64 (.var p2.1) k
private def eLdAdd (b idx : Val i64) (o : Nat) (k : Val i64 → Expr Val Cont [i64]) :=
  Expr.let_ (op2 (.add i64) (.var idx) (.imm (BitVec.ofNat 64 o))) fun p0 => eLdO b (.var p0.1) k
private def eStO (b : Val i64) (x v : Arg Val i64) (k : Expr Val Cont [i64]) :=
  Expr.let_ (op2 (.mul i64) x (.imm 8#64)) fun p1 =>
  .let_ (op2 (.add i64) (.var b) (.var p1.1)) fun p2 => .store v (.var p2.1) k
private def eStAdd (b idx : Val i64) (o : Nat) (v : Arg Val i64) (k : Expr Val Cont [i64]) :=
  Expr.let_ (op2 (.add i64) (.var idx) (.imm (BitVec.ofNat 64 o))) fun p0 => eStO b (.var p0.1) v k
private def eGuard (c : CmpOp) (a b : Arg Val i64) (e : Expr Val Cont [i64]) :=
  Expr.let_ (Op.mk (.cmp c i64 .bool rfl) (a, b, ())) fun p =>
    .jnz (.var p.1) (.ret (.imm 0#64, ())) e
private theorem wp_load_imm_getD {Γ : Env} {Q : Post [i64]} {X : XPost} {base : Val i64}
    {xs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64} (i : Nat) (hi : i < xs.length)
    (hm : (array64 base xs ⋆ R) m) {k : Val i64 → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (xs.getD i 0#64)) m) : wp Γ Q X (eLdI base i k) m :=
  wp_load_imm i hi hm (by rwa [← getD0_eq_getElem xs i hi])
private theorem wp_load_off_getD {Γ : Env} {Q : Post [i64]} {X : XPost} {base : BitVec 64}
    (idx : Nat) {k : Arg Val i64} {xs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {cont : BitVec 64 → Expr Val Cont [i64]}
    (ha : base + k.val * 8#64 = base + BitVec.ofNat 64 (8 * idx)) (hi : idx < xs.length)
    (hm : (array64 base xs ⋆ R) m) (hc : wp Γ Q X (cont (xs.getD idx 0#64)) m) :
    wp Γ Q X (eLdO base k cont) m :=
  wp_load_off idx ha hi hm (by rwa [getElem!_pos xs idx hi, ← getD0_eq_getElem xs idx hi])
private theorem wp_load_add_getD {Γ : Env} {Q : Post [i64]} {X : XPost} {base idx : BitVec 64}
    (n o : Nat) {xs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {cont : BitVec 64 → Expr Val Cont [i64]} (hn : idx.toNat = n) (h64 : n + o < 2 ^ 64)
    (hi : n + o < xs.length) (hm : (array64 base xs ⋆ R) m)
    (hc : wp Γ Q X (cont (xs.getD (n + o) 0#64)) m) : wp Γ Q X (eLdAdd base idx o cont) m :=
  wp_step_add_i64 <| wp_load_off_getD (n + o) (bv64_add_k_mul8_eq base idx n o hn h64) hi hm hc
private theorem wp_store_u64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {b a : BitVec 64} {n : Nat} {v : Arg Val i64} {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    {k : Expr Val Cont rs} (hm : (array64 b xs ⋆ R) m) (haddr : a = b + BitVec.ofNat 64 (8 * n))
    (hn : n < xs.length)
    (hcont : ∀ m' : Mem 64, (array64 b (xs.set n v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store v (.var a) k) m := by
  have hsp := array64_isArray.split_mul_at b a xs n haddr hn
  have hsr := array64_isArray.split_replace_mul_at b a xs v.val n haddr hn; rw [hsp] at hm
  have hcell : (bytes a (Int.toBytes 8 (xs[n]'hn).toInt) ⋆ (array64 b (xs.take n) ⋆
      array64 (b + BitVec.ofNat 64 (8 * n + 8)) (xs.drop (n + 1)) ⋆ R)) m := by
    change (cell64 a (xs[n]'hn) ⋆ _ ⋆ _) m at hm; dsimp only [cell64, bytes] at hm ⊢; fperm hm
  refine FC.C0Stepper.wp_store_i64_sep Γ Q X v (.var a) k m
    (Int.toBytes 8 (xs[n]'hn).toInt) _ hcell (Int.toBytes_length 8 _) fun hst => ?_
  apply hcont; rw [hsr]; change (cell64 a v.val ⋆ _ ⋆ _) _
  dsimp only [cell64, bytes] at hst ⊢; fperm hst
private theorem wp_store_off_k {Γ : Env} {Q : Post [i64]} {X : XPost} {base idx : BitVec 64}
    (n o : Nat) {v : Arg Val i64} {xs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {cont : Expr Val Cont [i64]} (hn : idx.toNat = n) (h64 : n + o < 2 ^ 64)
    (hi : n + o < xs.length) (hm : (array64 base xs ⋆ R) m)
    (hc : ∀ m', (array64 base (xs.set (n + o) v.val) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (eStAdd base idx o v cont) m :=
  wp_step_add_i64 <| wp_store_off (n + o) (bv64_add_k_mul8_eq base idx n o hn h64) hi hm hc
private theorem wp_store_imm_add1 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {base v : Val i64} {xs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64} (i : Nat)
    (hi : i < xs.length) (hm : (array64 base xs ⋆ R) m) {k : Expr Val Cont rs}
    (hk : ∀ m', (array64 base (xs.set i (v + 1#64)) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (op2 (.mul i64) (.imm (BitVec.ofNat 64 i)) (.imm 8#64)) fun p1 =>
      .let_ (op2 (.add i64) (.var base) (.var p1.1)) fun p2 =>
      .let_ (op2 (.add i64) (.var v) (.imm 1#64)) fun p3 => .store (.var p3.1) (.var p2.1) k) m :=
  wp_step_mul_i64 <| wp_step_add_i64 <| wp_step_add_i64 <|
    wp_store_u64 hm (addr_mul8_imm base i) hi hk
private theorem wp_branch_meta_guards {Γ : Env} {Q : Post [i64]} {X : XPost}
    {mPtr cwords : Val i64} {ms : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hms : ms.length = 8) (hm : (array64 mPtr ms ⋆ R) m) (hfail : Q (0#64, ()) m)
    {k : Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Expr Val Cont [i64]}
    (hk : ∀ nv nf mf sp md str off, nv = ms.getD 0 0#64 → nf = ms.getD 1 0#64 →
      mf = ms.getD 2 0#64 → sp = ms.getD 3 0#64 → md = ms.getD 4 0#64 → str = ms.getD 5 0#64 →
      off = ms.getD 6 0#64 → nf.toNat < mf.toNat → sp.toNat < md.toNat →
      (off + 2#64).toNat ≤ cwords.toNat → wp Γ Q X (k nv nf mf sp md str off) m) :
    wp Γ Q X (eLdI mPtr 0 fun nv => eLdI mPtr 1 fun nf => eLdI mPtr 2 fun mf =>
      eLdI mPtr 3 fun sp => eLdI mPtr 4 fun md => eLdI mPtr 5 fun str => eLdI mPtr 6 fun off =>
      eGuard .uge (.var nf) (.var mf) (eGuard .uge (.var sp) (.var md)
        (.let_ (op2 (.add i64) (.var off) (.imm 2#64)) fun o2 =>
          eGuard .ugt (.var o2.1) (.var cwords) (k nv nf mf sp md str off)))) m :=
  let f i (hi : i < 8) {k} := wp_load_imm_getD i (hms ▸ hi) hm (k := k)
  f 0 (by decide) <| f 1 (by decide) <| f 2 (by decide) <| f 3 (by decide) <|
  f 4 (by decide) <| f 5 (by decide) <| f 6 (by decide) <| wp_jnz_uge (fun _ => hfail) fun h1 =>
  wp_jnz_uge (fun _ => hfail) fun h2 => wp_step_add_i64 <| wp_jnz_ugt (fun _ => hfail) fun h3 =>
    hk _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl h1 h2 h3
private theorem wp_branch_cert_store {Γ : Env} {Q : Post [i64]} {X : XPost}
    {cert cwords facts nf str off : Val i64} {cs fs : List (BitVec 64)}
    {Rc Rf : Mem 64 → Prop} {m : Mem 64} {base : Nat} (hmC : (array64 cert cs ⋆ Rc) m)
    (hmF : (array64 facts fs ⋆ Rf) m) (hoff0 : off.toNat < cs.length)
    (hoff1 : off.toNat + 1 < cs.length) (ho64 : off.toNat + 1 < 2 ^ 64)
    (hdst : (nf * str).toNat = base) (hlt2 : base + 2 < fs.length) (hb64 : base + 2 < 2 ^ 64)
    (hfail : Q (0#64, ()) m)
    {k : Val i64 → Val i64 → Tup Val [i64] → Tup Val [i64] → Expr Val Cont [i64]}
    (hk : ∀ cVal kVal off2 dstBv m', cVal = cs.getD off.toNat 0#64 →
      kVal = cs.getD (off.toNat + 1) 0#64 → off2 = off + 2#64 → dstBv = nf * str →
      cVal ≠ 0x8000000000000000#64 → cVal ≠ 0x8000000000000001#64 → kVal.toNat ≤ 0x0fffffff →
      (off2 + 2#64 * kVal).toNat ≤ cwords.toNat →
      (array64 facts (((fs.set base 0#64).set (base + 1) 0#64).set (base + 2) cVal) ⋆ Rf) m' →
      wp Γ Q X (k cVal kVal (off2, ()) (dstBv, ())) m') :
    wp Γ Q X (eLdO cert (.var off) fun cVal => eLdAdd cert off 1 fun kVal =>
      .let_ (op2 (.add i64) (.var off) (.imm 2#64)) fun off2 =>
      eGuard .eq (.var cVal) (.imm 0x8000000000000000#64) (eGuard .eq (.var cVal)
        (.imm 0x8000000000000001#64) (eGuard .ugt (.var kVal) (.imm 0x0fffffff#64)
          (.let_ (op2 (.mul i64) (.imm 2#64) (.var kVal)) fun p6 =>
           .let_ (op2 (.add i64) (.var off2.1) (.var p6.1)) fun p7 =>
           eGuard .ugt (.var p7.1) (.var cwords) (.let_ (op2 (.mul i64) (.var nf) (.var str))
             fun dst => eStO facts (.var dst.1) (.imm (t := i64) 0#64)
               (eStAdd facts dst.1 1 (.imm (t := i64) 0#64)
                 (eStAdd facts dst.1 2 (.var cVal) (k cVal kVal off2 dst)))))))) m :=
  wp_load_off_getD off.toNat (addr_mul8_var cert off) hoff0 hmC <|
  wp_load_add_getD off.toNat 1 rfl ho64 hoff1 hmC <| wp_step_add_i64 <|
  wp_jnz_eq (fun _ => hfail) fun h1 => wp_jnz_eq (fun _ => hfail) fun h2 =>
  wp_jnz_ugt (fun _ => hfail) fun h3 => wp_step_mul_i64 <| wp_step_add_i64 <|
  wp_jnz_ugt (fun _ => hfail) fun h4 => wp_step_mul_i64 <|
  wp_store_off base (addr_mul8 facts _ base hdst)
    (Nat.lt_of_le_of_lt (Nat.le_add_right base 2) hlt2) hmF fun _ hm1 =>
  wp_store_off_k base 1 hdst (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 1 ≤ 2) base)
    hb64) (set_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 1 ≤ 2) base) hlt2))
    hm1 fun _ hm2 => wp_store_off_k base 2 hdst hb64 (set_lt (set_lt hlt2)) hm2
      (fun _ hm3 => hk _ _ _ _ _ rfl rfl rfl rfl h1 h2 h3 h4 hm3)
private theorem wp_bstack_hdr4 {Γ : Env} {Q : Post [i64]} {X : XPost}
    {bstack nf sp str cVal : Val i64} {bs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {bbase : Nat} (hbb : (sp * (str + 1#64)).toNat = bbase) (hlt3 : bbase + 3 < bs.length)
    (h64 : bbase + 3 < 2 ^ 64) (hmB : (array64 bstack bs ⋆ R) m)
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : ∀ bbBv m', bbBv = sp * (str + 1#64) →
      (array64 bstack ((((bs.set bbase nf).set (bbase + 1) 0#64).set (bbase + 2) 0#64).set
        (bbase + 3) (0#64 - cVal + 1#64)) ⋆ R) m' → wp Γ Q X (k (bbBv, ())) m') :
    wp Γ Q X (.let_ (op2 (.add i64) (.var str) (.imm 1#64)) fun bstr =>
      .let_ (op2 (.mul i64) (.var sp) (.var bstr.1)) fun bb =>
      eStO bstack (.var bb.1) (.var nf) (eStAdd bstack bb.1 1 (.imm (t := i64) 0#64)
        (eStAdd bstack bb.1 2 (.imm (t := i64) 0#64)
          (.let_ (op2 (.add i64) (.var bb.1) (.imm 3#64)) fun p9 =>
           .let_ (op2 (.mul i64) (.var p9.1) (.imm 8#64)) fun p10 =>
           .let_ (op2 (.add i64) (.var bstack) (.var p10.1)) fun p11 =>
           .let_ (op2 (.sub i64) (.imm 0#64) (.var cVal)) fun p12 =>
           .let_ (op2 (.add i64) (.var p12.1) (.imm 1#64)) fun p13 =>
           .store (.var p13.1) (.var p11.1) (k bb))))) m :=
  wp_step_add_i64 <| wp_step_mul_i64 <| wp_store_off bbase (addr_mul8 bstack _ bbase hbb)
    (Nat.lt_of_le_of_lt (Nat.le_add_right bbase 3) hlt3) hmB fun _ hm1 =>
  wp_store_off_k bbase 1 hbb (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 1 ≤ 3) bbase)
    h64) (set_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 1 ≤ 3) bbase) hlt3))
    hm1 fun _ hm2 => wp_store_off_k bbase 2 hbb (Nat.lt_of_le_of_lt
      (Nat.add_le_add_left (by decide : 2 ≤ 3) bbase) h64) (set_lt (set_lt (Nat.lt_of_le_of_lt
      (Nat.add_le_add_left (by decide : 2 ≤ 3) bbase) hlt3))) hm2 fun _ hm3 =>
  wp_step_add_i64 <| wp_step_mul_i64 <| wp_step_add_i64 <| wp_step_sub_i64 <| wp_step_add_i64 <|
  wp_store_u64 hm3 (bv64_add_k_mul8_eq bstack _ bbase 3 hbb h64) (set_lt (set_lt (set_lt hlt3)))
    (fun _ hm4 => hk _ _ rfl hm4)
private theorem wp_unsat_meta_cert {Γ : Env} {Q : Post [i64]} {X : XPost}
    {cert cwords mPtr : Val i64} {cs ms : List (BitVec 64)} {Rm Rc : Mem 64 → Prop} {m : Mem 64}
    (hms : ms.length = 8) (hcwords : cwords.toNat = cs.length)
    (hoffLt58 : (ms.getD 6 0#64).toNat < 2 ^ 58) (hmM : (array64 mPtr ms ⋆ Rm) m)
    (hmC : (array64 cert cs ⋆ Rc) m) (hfail : Q (0#64, ()) m)
    {k : Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Tup Val [i64] →
      Expr Val Cont [i64]}
    (hk : ∀ nv nf sp str off idBv off1, nv = ms.getD 0 0#64 → nf = ms.getD 1 0#64 →
      sp = ms.getD 3 0#64 → str = ms.getD 5 0#64 → off = ms.getD 6 0#64 →
      idBv = cs.getD off.toNat 0#64 → off1 = off + 1#64 → off.toNat + 1 ≤ cs.length →
      idBv.toNat < nf.toNat → wp Γ Q X (k nv nf sp str off idBv (off1, ())) m) :
    wp Γ Q X (eLdI mPtr 0 fun nv => eLdI mPtr 1 fun nf => eLdI mPtr 3 fun sp =>
      eLdI mPtr 5 fun str => eLdI mPtr 6 fun off =>
      .let_ (op2 (.add i64) (.var off) (.imm 1#64)) fun p11 =>
      eGuard .ugt (.var p11.1) (.var cwords) (eLdO cert (.var off) fun idBv =>
        .let_ (op2 (.add i64) (.var off) (.imm 1#64)) fun off1 =>
        eGuard .uge (.var idBv) (.var nf) (k nv nf sp str off idBv off1))) m :=
  let f i (hi : i < 8) {k} := wp_load_imm_getD i (hms ▸ hi) hmM (k := k)
  f 0 (by decide) <| f 1 (by decide) <| f 3 (by decide) <| f 5 (by decide) <| f 6 (by decide) <|
  wp_step_add_i64 <| wp_jnz_ugt (fun _ => hfail) fun hoff1_0 =>
  have hoff1 : (ms.getD 6 0#64).toNat + 1 ≤ cs.length :=
    bv64_add1_lt60 (Nat.lt_trans hoffLt58 (by decide)) ▸ hcwords ▸ hoff1_0
  wp_load_off_getD (ms.getD 6 0#64).toNat (addr_mul8_var cert _)
    (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hoff1) hmC <|
  wp_step_add_i64 <| wp_jnz_uge (fun _ => hfail) fun hidLt =>
    hk _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl hoff1 hidLt
private theorem wp_unsat_fact_hdr3 {Γ : Env} {Q : Post [i64]} {X : XPost}
    {facts idBv str : Val i64} {fs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {base : Nat} (hbase : (idBv * str).toNat = base) (hlt2 : base + 2 < fs.length)
    (h64 : base + 2 < 2 ^ 64) (hmF : (array64 facts fs ⋆ R) m) (hfail : Q (0#64, ()) m)
    {k : Tup Val [i64] → Val i64 → Val i64 → Val i64 → Expr Val Cont [i64]}
    (hk : ∀ baseBv kind div cVal, baseBv = idBv * str → kind = fs.getD base 0#64 →
      div = fs.getD (base + 1) 0#64 → cVal = fs.getD (base + 2) 0#64 →
      cVal ≠ 0x8000000000000000#64 → wp Γ Q X (k (baseBv, ()) kind div cVal) m) :
    wp Γ Q X (.let_ (op2 (.mul i64) (.var idBv) (.var str)) fun baseBv =>
      eLdO facts (.var baseBv.1) fun kind => eLdAdd facts baseBv.1 1 fun div =>
      eLdAdd facts baseBv.1 2 fun cVal =>
      eGuard .eq (.var cVal) (.imm 0x8000000000000000#64) (k baseBv kind div cVal)) m :=
  wp_step_mul_i64 <| wp_load_off_getD base (addr_mul8 facts _ base hbase)
    (Nat.lt_of_le_of_lt (Nat.le_add_right base 2) hlt2) hmF <|
  wp_load_add_getD base 1 hbase (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 1 ≤ 2) base)
    h64) (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 1 ≤ 2) base) hlt2) hmF <|
  wp_load_add_getD base 2 hbase h64 hlt2 hmF <|
  wp_jnz_eq (fun _ => hfail) (hk _ _ _ _ rfl rfl rfl rfl)
private theorem wp_unsat_pop_hdr {Γ : Env} {Q : Post [i64]} {X : XPost}
    {bstack sp str : Val i64} {bs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {bbase : Nat} (hbb : ((sp - 1#64) * (str + 1#64)).toNat = bbase) (hbbLt : bbase < bs.length)
    (hmB : (array64 bstack bs ⋆ R) m)
    {k : Tup Val [i64] → Tup Val [i64] → Val i64 → Tup Val [i64] → Expr Val Cont [i64]}
    (hk : ∀ nsp bbBv sn dstBv, nsp = sp - 1#64 → bbBv = nsp * (str + 1#64) →
      sn = bs.getD bbase 0#64 → dstBv = sn * str →
      wp Γ Q X (k (nsp, ()) (bbBv, ()) sn (dstBv, ())) m) :
    wp Γ Q X (.let_ (op2 (.sub i64) (.var sp) (.imm 1#64)) fun nsp =>
      .let_ (op2 (.add i64) (.var str) (.imm 1#64)) fun bstr =>
      .let_ (op2 (.mul i64) (.var nsp.1) (.var bstr.1)) fun bb =>
      eLdO bstack (.var bb.1) fun sn =>
      .let_ (op2 (.mul i64) (.var sn) (.var str)) fun dst => k nsp bb sn dst) m :=
  wp_step_sub_i64 <| wp_step_add_i64 <| wp_step_mul_i64 <|
  wp_load_off_getD bbase (addr_mul8 bstack _ bbase hbb) hbbLt hmB <|
  wp_step_mul_i64 (hk _ _ _ _ rfl rfl rfl rfl)

/-! ## 3. Main WP Soundness Theorems (`lia_branch_fast_wp` & `lia_unsat_fast_wp`) -/

/-- WP soundness of `lia_branch_fast`. -/
public theorem lia_branch_fast_wp (Γ : Env) :
    ∀ xs m Q X, liaBranchFastSpec xs m Q X → Func.wp Γ lia_branch_fast_body xs m Q X := by
  rintro ⟨cert, cwords, mPtr, facts, bstack, ⟨⟩⟩ m Q X
    ⟨cs, ms, fs, bs, R, hcwords, hcsLt, hmsLen, hnvLe, hmfLe, hmdLe, hmfPos, _hmdPos,
      hnfLe, hspLe, hstrEq, hfsLen, hbsLen, hoffLe, hm, hQ⟩
  have hFail0 : ∀ (fs' bs' : List (BitVec 64)) (m' : Mem 64), fs'.length = fs.length →
      bs'.length = bs.length → (array64 cert cs ⋆ array64 mPtr ms ⋆ array64 facts fs' ⋆
        array64 bstack bs' ⋆ R) m' → Q (0#64, ()) m' := fun fs' bs' m' hfl hbl hm' =>
    hQ 0#64 ms fs' bs' m' (Or.inl rfl) hmsLen hfl hbl hm' (fun h => absurd h (by decide))
  have hFailInit : Q (0#64, ()) m := hFail0 fs bs m rfl rfl hm
  dsimp only [Func.wp, lia_branch_fast_body]
  refine wp_branch_meta_guards hmsLen (sep4_2 hm) hFailInit
    fun nv nf mf sp md str off hnv hnf hmf hsp hmd hstr hoff hnfLt hspLt hoff2_0 => ?_
  let L : FastLayout := ⟨nv.toNat, nf.toNat, mf.toNat, sp.toNat, md.toNat, str.toNat,
    hnv.symm ▸ hnvLe, hmf.symm ▸ hmfLe, hmd.symm ▸ hmdLe, hmf.symm ▸ hmfPos,
    hnf.symm ▸ hmf.symm ▸ hnfLe, hsp.symm ▸ hmd.symm ▸ hspLe, hstr.symm ▸ hnv.symm ▸ hstrEq⟩
  have hfsL : fs.length = L.maxFacts * L.stride := by rw [← hmf, ← hstr] at hfsLen; exact hfsLen
  have hbsL : bs.length = L.maxDepth * (L.stride + 1) := by
    rw [← hmd, ← hstr] at hbsLen; exact hbsLen
  have hoffLt58 : off.toNat < 2 ^ 58 := Nat.lt_of_le_of_lt (hoff.symm ▸ hoffLe) hcsLt
  have hoff2Eq : (off + 2#64).toNat = off.toNat + 2 :=
    bv64_add_k_toNat off 2 (Nat.lt_trans (Nat.add_lt_add_right hoffLt58 2) (by decide))
  have hoff2 : off.toNat + 2 ≤ cs.length := hoff2Eq ▸ hcwords ▸ hoff2_0
  have hdstP := L.fact_base_bounds nf str fs.length hnfLt rfl hfsL
  have hdstLt2 : L.nFacts * L.stride + 2 < fs.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (fl_two_lt_stride L) _) hdstP.2.1
  refine wp_branch_cert_store (sep4_1 hm) (sep4_3 hm)
    (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hoff2)
    (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 2) off.toNat) hoff2)
    (Nat.lt_trans (Nat.add_lt_add_right hoffLt58 1) (by decide)) hdstP.1 hdstLt2
    (add_lt_pow64_of_lt40 hdstP.2.2.1 (by decide)) hFailInit
    fun cVal kVal off2 dstBv m3 _ _ hoff2V hdstV hcNeMin hcNeMin1 hkLe hoffEnd0 hm3 => ?_
  have hoffEnd : off.toNat + 2 + 2 * kVal.toNat ≤ cs.length := by
    have h2k : (2#64 * kVal).toNat = 2 * kVal.toNat :=
      bv64_mul_toNat 2#64 kVal (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hkLe) (by decide))
    have hbd : off.toNat + 2 + 2 * kVal.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.add_le_add
      (Nat.add_le_add_right (Nat.le_of_lt hoffLt58) 2) (Nat.mul_le_mul_left 2 hkLe)) (by decide)
    exact (by rw [hoff2V, bv64_add_toNat _ _ (hoff2Eq.symm ▸ h2k.symm ▸ hbd), hoff2Eq, h2k] :
      (off2 + 2#64 * kVal).toNat = off.toNat + 2 + 2 * kVal.toNat) ▸ hcwords ▸ hoffEnd0
  have hdstEq : dstBv.toNat = L.nFacts * L.stride := hdstV.symm ▸ hdstP.1
  let fs3 := ((fs.set (L.nFacts * L.stride) 0#64).set (L.nFacts * L.stride + 1) 0#64).set
    (L.nFacts * L.stride + 2) cVal
  have hfs3P := getD0_set3_all fs (L.nFacts * L.stride) 0#64 0#64 cVal hdstLt2
  refine fast_zero_and_accum_terms_wp (bufPtr := cert) (facts := facts)
    (R := array64 mPtr ms ⋆ array64 bstack bs ⋆ R) (bufWs := cs) (fs0 := fs) (fs3 := fs3)
    (m3 := m3) (idx := L.nFacts) (offStart := off.toNat + 2) (nvBv := nv) (nTerms := kVal)
    (offInit := off2) (baseBv := dstBv) rfl L.hnvLe L.hstrEq hcsLt (hoff2V.symm ▸ hoff2Eq)
    hoffEnd hdstEq hdstP.2.1 hfs3P.1 (fun idx hidx => by
      dsimp only [fs3]
      rw [decodeFastFact_set_ge _ _ _ L.nFacts _ _ L.hstrEq (Nat.le_add_right _ 2) idx hidx,
        decodeFastFact_set_ge _ _ _ L.nFacts _ _ L.hstrEq (Nat.le_add_right _ 1) idx hidx,
        decodeFastFact_set_ge _ _ _ L.nFacts _ _ L.hstrEq (Nat.le_refl _) idx hidx])
    (sep_cmfb_cf (sep4_3_back hm3))
    (fun fs' m' hfl hm' => hFail0 fs' bs m' hfl rfl (sep_cf_cmfb hm')) ?_
  intro offEnd _tEnd fsJ mJ hfsJLen hmJ hoffEndEq hJPre hJk _hJd hJc hJNe _ _
  rw [hfs3P.2.1] at hJk; rw [hfs3P.2.2] at hJc
  have hbbP := L.bstack_base_bounds sp str bs.length hspLt rfl hbsL
  have hbbLt3 : L.sp * (L.stride + 1) + 3 < bs.length := Nat.lt_of_lt_of_le
    (Nat.add_lt_add_left (L.hstrEq ▸ Nat.succ_le_succ (Nat.le_add_left 3 L.nVars)) _) hbbP.2.2.1
  refine wp_bstack_hdr4 hbbP.2.1 hbbLt3 (add_lt_pow64_of_lt40 hbbP.2.2.2 (by decide))
    (sep_cf_bmf hmJ) fun bbBv mb4 hbbV hmb4 => ?_
  have hbbEq : bbBv.toNat = L.sp * (L.stride + 1) := hbbV.symm ▸ hbbP.2.1
  let bs4 := (((bs.set (L.sp * (L.stride + 1)) nf).set (L.sp * (L.stride + 1) + 1) 0#64).set
    (L.sp * (L.stride + 1) + 2) 0#64).set (L.sp * (L.stride + 1) + 3) (0#64 - cVal + 1#64)
  have hbs4P := getD0_set4_all bs (L.sp * (L.stride + 1)) nf 0#64 0#64 (0#64 - cVal + 1#64) hbbLt3
  let I_v2 : BitVec 64 × PUnit → Mem 64 → Prop := fun p m2 =>
    ∃ bs2 : List (BitVec 64), bs2.length = bs.length ∧
      (array64 bstack bs2 ⋆ (array64 cert cs ⋆ array64 mPtr ms ⋆ array64 facts fsJ ⋆ R)) m2 ∧
      p.1.toNat ≤ L.nVars ∧ (∀ idx, idx < L.sp →
        decodeFastFrame bs2 L.nVars L.stride idx = decodeFastFrame bs L.nVars L.stride idx) ∧
      bs2.getD (L.sp * (L.stride + 1)) 0#64 = nf ∧
      bs2.getD (L.sp * (L.stride + 1) + 1) 0#64 = 0#64 ∧
      bs2.getD (L.sp * (L.stride + 1) + 3) 0#64 = 0#64 - cVal + 1#64 ∧
      ∀ u, u < p.1.toNat → bs2.getD (L.sp * (L.stride + 1) + 4 + u) 0#64 =
        0#64 - fsJ.getD (L.nFacts * L.stride + 3 + u) 0#64
  clear hm hm3 hmJ
  refine wp_while_record_mem id (fun p => L.nVars - p.1.toNat) I_v2
    (fun J2 hJ2 => hJ2 (0#64, ()) mb4 ⟨bs4, hbs4P.1, hmb4, Nat.zero_le _, fun idx hidx => by
      dsimp only [bs4]
      rw [decodeFastFrame_set_ge _ _ _ L.sp _ _ L.hstrEq (Nat.le_add_right _ 3) idx hidx,
        decodeFastFrame_set_ge _ _ _ L.sp _ _ L.hstrEq (Nat.le_add_right _ 2) idx hidx,
        decodeFastFrame_set_ge _ _ _ L.sp _ _ L.hstrEq (Nat.le_add_right _ 1) idx hidx,
        decodeFastFrame_set_ge _ _ _ L.sp _ _ L.hstrEq (Nat.le_refl _) idx hidx],
      hbs4P.2.1, hbs4P.2.2.1, hbs4P.2.2.2, fun _ hu => absurd hu (Nat.not_lt_zero _)⟩) ?_
  rintro J2 ⟨v2, ⟨⟩⟩ m2 ⟨bs2, hI⟩ h2Rec; dsimp only [Blocks.get, id_eq]
  have hbs2Len := hI.1; have hm2 := hI.2.1; have hv2Le := hI.2.2.1; have hB2Pre := hI.2.2.2.1
  have hB2n := hI.2.2.2.2.1; have hB2k := hI.2.2.2.2.2.1; have hB2c := hI.2.2.2.2.2.2.1
  have hB2neg := hI.2.2.2.2.2.2.2; refine wp_jnz_ult (fun hv2Lt => ?_) (fun hv2Ge => ?_)
  · have hv2Lt20 : v2.toNat < 2 ^ 20 := Nat.lt_of_lt_of_le hv2Lt (Nat.le_trans L.hnvLe (by decide))
    have hfsIdxLt := hfsJLen.symm ▸ fl_idx_add3_lt L hdstP.2.1 hv2Lt
    have hbsIdxLt := hbs2Len.symm ▸ fl_idx_add4_lt L hbbP.2.2.1 hv2Lt
    have hfsA := bv64_add_k_add_toNat dstBv v2 _ 3 hdstEq hdstP.2.2.1 (by decide) hv2Lt20
    have hbsA := bv64_add_k_add_toNat bbBv v2 _ 4 hbbEq hbbP.2.2.2 (by decide) hv2Lt20
    have hv21 := bv64_add1_lt60 (Nat.lt_trans hv2Lt20 (by decide))
    refine wp_step_add_i64 <| wp_step_add_i64 <| wp_step_mul_i64 <| wp_step_add_i64 <|
      wp_step_add_i64 <| wp_step_add_i64 <|
      wp_load_off_getD _ (addr_mul8 facts _ _ hfsA) hfsIdxLt (sep4_3 (sep_cmfbr_b hm2)) <|
      wp_step_sub_i64 <| wp_store_u64 hm2 (addr_mul8 bstack _ _ hbsA) hbsIdxLt fun m' hm' =>
      wp_step_add_i64 <| h2Rec (v2 + 1#64, ()) m'
        (Nat.sub_lt_sub_left hv2Lt (hv21 ▸ Nat.lt_succ_self _))
        ⟨_, len_set hbs2Len, hm', hv21 ▸ hv2Lt, ?_, ?_, ?_, ?_, ?_⟩
    · intro idx hidx; rw [Nat.add_assoc (L.sp * (L.stride + 1)) 4 v2.toNat,
        decodeFastFrame_set_ge _ _ _ L.sp _ _ L.hstrEq (Nat.le_add_right _ _) idx hidx]
      exact hB2Pre idx hidx
    · rw [getD0_set_ne _ _ _ _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le
        (Nat.lt_add_of_pos_right (by decide : 0 < 4)) (Nat.le_add_right _ _)))]; exact hB2n
    · rw [getD0_set_ne _ _ _ _ (nat_ne_add_ge (by decide))]; exact hB2k
    · rw [getD0_set_ne _ _ _ _ (nat_ne_add_ge (by decide))]; exact hB2c
    · intro u hu; have hu' : u < v2.toNat + 1 := hv21 ▸ hu
      by_cases heq : u = v2.toNat
      · subst heq; exact getD0_set_self _ _ _ hbsIdxLt
      · rw [getD0_set_ne _ _ _ _ (fun h => heq (Nat.add_left_cancel h))]
        exact hB2neg u (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hu') heq)
  · have hv2Eq : v2.toNat = L.nVars := Nat.le_antisymm hv2Le hv2Ge
    refine wp_store_imm_add1 1 (hmsLen ▸ (by decide : 1 < 8)) (sep4_2 (sep_cmfbr_b hm2))
      fun _ hmm1 => wp_store_imm_add1 3 (set_lt (hmsLen ▸ (by decide : 3 < 8))) hmm1 fun _ hmm2 =>
      wp_store_imm 6 (set_lt (set_lt (hmsLen ▸ (by decide : 6 < 8)))) hmm2 fun mm3 hmm3 => ?_
    let mp3 := ((ms.set 1 (nf + 1#64)).set 3 (sp + 1#64)).set 6 offEnd
    have hCfg := fastMetaSameCfg_set3 hmsLen 1 3 6 (nf + 1#64) (sp + 1#64) offEnd
      (by decide) (by decide) (by decide)
    have hmp1 : (mp3.getD 1 0#64).toNat = L.nFacts + 1 := by
      rw [getD0_set_ne _ _ _ _ (by decide), getD0_set_ne _ _ _ _ (by decide),
        getD0_set_self _ _ _ (hmsLen ▸ (by decide : 1 < 8))]
      exact bv64_add1_lt60 (Nat.lt_of_lt_of_le hnfLt (Nat.le_trans L.hmfLe (by decide)))
    have hmp3s : (mp3.getD 3 0#64).toNat = L.sp + 1 := by
      rw [getD0_set_ne _ _ _ _ (by decide),
        getD0_set_self _ _ _ (set_lt (hmsLen ▸ (by decide : 3 < 8)))]
      exact bv64_add1_lt60 (Nat.lt_of_lt_of_le hspLt (Nat.le_trans L.hmdLe (by decide)))
    have hmp6 : (mp3.getD 6 0#64).toNat = offEnd.toNat :=
      congrArg BitVec.toNat (getD0_set_self _ _ _ (set_lt (set_lt (hmsLen ▸ (by decide : 6 < 8)))))
    refine hQ 1#64 mp3 fsJ bs2 mm3 (Or.inr rfl) hCfg.1 hfsJLen hbs2Len (sep4_2_back hmm3) ?_
    intro _; refine ⟨hCfg, hnf ▸ hmp1, hnf ▸ hmf ▸ hnfLt, hsp ▸ hmp3s, hsp ▸ hmd ▸ hspLt,
      by rw [hmp6, hoffEndEq, ← hoff]
         exact Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_add_right _ _),
      by rw [hmp6, hoffEndEq]; exact hoffEnd, by
        rw [← hmf, ← hsp, ← hstr]; exact L.coeff.bstackLtMax_push bs bs2 L.nFacts L.sp hnfLt hB2Pre
          (by dsimp only [FastLayout.coeff, GrindScalarCoeff.i64]; rw [hB2n]), ?_⟩
    intro ctx hInv; rw [GrindScalarCoeff.fastSemInv_iff] at hInv ⊢
    rw [hCfg.2.1, hCfg.2.2.1, hCfg.2.2.2.1, hCfg.2.2.2.2, hmp1, hmp3s,
      ← hnv, ← hmf, ← hmd, ← hstr]; rw [← hnv, ← hnf, ← hmf, ← hsp, ← hmd, ← hstr] at hInv
    refine L.coeff.branch_rule_sem ctx fs fsJ bs bs2 L.nFacts L.sp hnfLt hspLt hJPre hB2Pre
      (fun _ _ => trivial) (fun _ _ => trivial)
      (by dsimp only [FastLayout.coeff, GrindScalarCoeff.i64, decodeFastFact]; rw [hJk]; rfl)
      (by dsimp only [FastLayout.coeff, GrindScalarCoeff.i64, decodeFastFrame]; rw [hB2n])
      (by dsimp only [FastLayout.coeff, GrindScalarCoeff.i64, decodeFastFrame]; rw [hB2k]; rfl)
      (by dsimp only [FastLayout.coeff, GrindScalarCoeff.i64, decodeFastFrame, decodeFastFact]
          rw [hB2c, hJc]; exact bv64_neg_add_one_toInt cVal hcNeMin hcNeMin1)
      (by dsimp only [FastLayout.coeff, GrindScalarCoeff.i64, decodeFastFrame]
          rw [List.length_map, List.length_range]) (fun u hu => by
        dsimp only [FastLayout.coeff, GrindScalarCoeff.i64, decodeFastFrame, decodeFastFact]
        rw [map_range_getD L.nVars u _ _ hu, map_range_getD L.nVars u _ _ hu, hB2neg u (hv2Eq ▸ hu)]
        exact bv64_neg_toInt _ (hJNe u hu)) hInv

/-- WP soundness of `lia_unsat_fast`. -/
public theorem lia_unsat_fast_wp (Γ : Env) :
    ∀ xs m Q X, liaUnsatFastSpec xs m Q X → Func.wp Γ lia_unsat_fast_body xs m Q X := by
  rintro ⟨cert, cwords, mPtr, facts, bstack, ⟨⟩⟩ m Q X
    ⟨cs, ms, fs, bs, R, hcwords, hcsLt, hmsLen, hnvLe, hmfLe, hmdLe, hmfPos, _hmdPos,
      hnfLe, hspLe, hstrEq, hfsLen, hbsLen, hoffLe, hBsBnd, hm, hQ⟩
  have hFailInit : Q (0#64, ()) m := hQ 0#64 ms fs m (Or.inl rfl) hmsLen rfl hm
    (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
  have hmM := sep4_2 hm; have hmF := sep4_3 hm
  have hoffLt58_0 : (ms.getD 6 0#64).toNat < 2 ^ 58 := Nat.lt_of_le_of_lt hoffLe hcsLt
  dsimp only [Func.wp, lia_unsat_fast_body]
  refine wp_unsat_meta_cert hmsLen hcwords hoffLt58_0 hmM (sep4_1 hm) hFailInit
    fun nv nf sp str off idBv off1 hnv hnf hsp hstr hoff _ hoff1V hoff1 hidLt => ?_
  have hoff1Eq := bv64_add1_lt60 (Nat.lt_trans (hoff.symm ▸ hoffLt58_0) (by decide))
  let L : FastLayout := ⟨nv.toNat, nf.toNat, (ms.getD 2 0#64).toNat, sp.toNat,
    (ms.getD 4 0#64).toNat, str.toNat, hnv.symm ▸ hnvLe, hmfLe, hmdLe, hmfPos,
    hnf.symm ▸ hnfLe, hsp.symm ▸ hspLe, hstr.symm ▸ hnv.symm ▸ hstrEq⟩
  have hfsL : fs.length = L.maxFacts * L.stride := by rw [← hstr] at hfsLen; exact hfsLen
  have hbsL : bs.length = L.maxDepth * (L.stride + 1) := by rw [← hstr] at hbsLen; exact hbsLen
  have hbaseP := L.fact_base_bounds idBv str fs.length (Nat.lt_of_lt_of_le hidLt L.hnfLe) rfl hfsL
  have hbaseLt2 := Nat.lt_of_lt_of_le (Nat.add_lt_add_left (fl_two_lt_stride L) _) hbaseP.2.1
  refine wp_unsat_fact_hdr3 hbaseP.1 hbaseLt2 (add_lt_pow64_of_lt40 hbaseP.2.2.1 (by decide)) hmF
    hFailInit fun baseBv kind div cVal hbaseV hkind hdiv hcVal hcNeMin => ?_
  have hbaseEq : baseBv.toNat = idBv.toNat * L.stride := hbaseV.symm ▸ hbaseP.1
  let I_v : BitVec 64 × PUnit → Mem 64 → Prop := fun p mV =>
    mV = m ∧ p.1.toNat ≤ L.nVars ∧
    ∀ u, u < p.1.toNat → fs.getD (idBv.toNat * L.stride + 3 + u) 0#64 = 0#64
  refine wp_while_record_mem id (fun p => L.nVars - p.1.toNat) I_v
    (fun Jv hJv => hJv (0#64, ()) m ⟨rfl, Nat.zero_le _, fun _ hu => absurd hu (Nat.not_lt_zero _)⟩)
    ?_
  rintro Jv ⟨v, ⟨⟩⟩ mV hIv hVRec; dsimp only [Blocks.get, id_eq]
  have hmV := hIv.1; have hvLe := hIv.2.1; have hVZero := hIv.2.2
  refine wp_jnz_ult (fun hvLt => ?_) (fun hvGe => ?_)
  · have hvLt20 : v.toNat < 2 ^ 20 := Nat.lt_of_lt_of_le hvLt (Nat.le_trans L.hnvLe (by decide))
    have hv1 := bv64_add1_lt60 (Nat.lt_trans hvLt20 (by decide))
    have hfvLt := fl_idx_add3_lt L hbaseP.2.1 hvLt
    have hfvA := bv64_add_k_add_toNat baseBv v _ 3 hbaseEq hbaseP.2.2.1 (by decide) hvLt20
    refine wp_step_add_i64 <| wp_step_add_i64 <|
      wp_load_off_getD _ (addr_mul8 facts _ _ hfvA) hfvLt (hmV.symm ▸ hmF) <|
      wp_jnz_ne (fun _ => hmV.symm ▸ hFailInit) fun h0 => wp_step_add_i64 <|
      hVRec (v + 1#64, ()) mV (Nat.sub_lt_sub_left hvLt (hv1 ▸ Nat.lt_succ_self _))
        ⟨hmV, hv1 ▸ hvLt, fun u hu => ?_⟩
    have hu' : u < v.toNat + 1 := hv1 ▸ hu
    by_cases heq : u = v.toNat
    · subst heq; exact h0
    · exact hVZero u (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hu') heq)
  · have hvEq : v.toNat = L.nVars := Nat.le_antisymm hvLe hvGe
    have hZeroD : ∀ u, u < L.coeff.nVars →
        (L.coeff.decodeFact fs idBv.toNat).coeffs.getD u 0 = 0 := fun u hu => by
      dsimp only [FastLayout.coeff, GrindScalarCoeff.i64, decodeFastFact]
      rw [map_range_getD L.nVars u _ _ hu, hVZero u (hvEq ▸ hu)]; rfl
    refine gc_wp_join_tup _ _ (fun _ mJ => mJ = m ∧
      ∀ ctx, ¬ (L.coeff.decodeFact fs idBv.toNat).holds ctx) ?_ ?_
    · rintro ⟨⟩ mJ hJ; have hmJ := hJ.1; have hContra := hJ.2
      refine wp_store_imm 6 (hmsLen ▸ (by decide : 6 < 8)) (hmJ.symm ▸ hmM) fun m1 hm1 => ?_
      let mp1 := ms.set 6 off1; have hmp1Len : mp1.length = 8 := len_set hmsLen
      refine wp_jnz_eq (fun hspEq0 => ?_) (fun hspNe0 => ?_)
      · have hsp0 : L.sp = 0 := congrArg BitVec.toNat hspEq0
        refine hQ 2#64 mp1 fs m1 (Or.inr (Or.inr rfl)) hmp1Len rfl (sep4_2_back hm1)
          (fun h => absurd h (by decide)) fun _ ctx hInv => ?_
        rw [GrindScalarCoeff.fastSemInv_iff] at hInv; rw [← hnv, ← hnf, ← hsp, ← hstr] at hInv
        exact L.coeff.unsat_root_sem ctx fs bs L.nFacts idBv.toNat hidLt L.hnfLe
          (hContra ctx) (hsp0 ▸ hInv)
      · have hspPos : 0 < L.sp := bv64_pos_of_ne0 hspNe0
        have hnspEq : (sp - 1#64).toNat = L.sp - 1 := bv64_sub1_toNat hspPos
        have hbbP := L.bstack_base_bounds (sp - 1#64) str bs.length
          (hnspEq.symm ▸ Nat.lt_of_lt_of_le (Nat.sub_lt hspPos (by decide)) L.hspLe) rfl hbsL
        have hbbEq0 : ((sp - 1#64) * (str + 1#64)).toNat = (L.sp - 1) * (L.stride + 1) :=
          hnspEq ▸ hbbP.2.1
        have hbbBnd : (L.sp - 1) * (L.stride + 1) + (L.stride + 1) ≤ bs.length :=
          hnspEq ▸ hbbP.2.2.1
        have hbbLt : (L.sp - 1) * (L.stride + 1) < 2 ^ 40 := hnspEq ▸ hbbP.2.2.2
        have hm1' := sep4_2_back hm1
        refine wp_unsat_pop_hdr hbbEq0
          (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos L.stride)) hbbBnd)
          (sep4_4 hm1') fun nsp bbBv sn dstBv hnspV hbbV hsnV hdstV => ?_
        have hbbEq : bbBv.toNat = (L.sp - 1) * (L.stride + 1) := by rw [hbbV, hnspV, hbbEq0]
        have hsnLt : sn.toNat < L.maxFacts := by
          rw [hsnV]; rw [← hsp, ← hstr] at hBsBnd
          exact hBsBnd (L.sp - 1) (Nat.sub_lt hspPos (by decide))
        have hdstP := L.fact_base_bounds sn str fs.length hsnLt rfl hfsL
        have hdstEq : dstBv.toNat = sn.toNat * L.stride := hdstV.symm ▸ hdstP.1
        let I_c : BitVec 64 × PUnit → Mem 64 → Prop := fun p mC =>
          ∃ fsC : List (BitVec 64), fsC.length = fs.length ∧
            (array64 facts fsC ⋆
              (array64 cert cs ⋆ array64 mPtr mp1 ⋆ array64 bstack bs ⋆ R)) mC ∧
            p.1.toNat ≤ L.stride ∧ (∀ idx, idx < sn.toNat →
              decodeFastFact fsC L.nVars L.stride idx = decodeFastFact fs L.nVars L.stride idx) ∧
            ∀ k, k < p.1.toNat → fsC.getD (sn.toNat * L.stride + k) 0#64 =
              bs.getD ((L.sp - 1) * (L.stride + 1) + 1 + k) 0#64
        clear hm hmM hmF hm1
        refine wp_while_record_mem id (fun p => L.stride - p.1.toNat) I_c
          (fun Jc hJc => hJc (0#64, ()) m1 ⟨fs, rfl, sep4_3 hm1', Nat.zero_le _, fun _ _ => rfl,
            fun _ hk => absurd hk (Nat.not_lt_zero _)⟩) ?_
        rintro Jc ⟨j, ⟨⟩⟩ mC ⟨fsC, hfsCLen, hmC, hjLe, hCPre, hCCopy⟩ hCRec
        dsimp only [Blocks.get, id_eq]
        refine wp_jnz_ult (fun hjLt => ?_) (fun hjGe => ?_)
        · change j.toNat < L.stride at hjLt
          have hjLt20 : j.toNat < 2 ^ 20 := Nat.lt_trans hjLt
            (L.hstrEq ▸ Nat.lt_of_le_of_lt (Nat.add_le_add_right L.hnvLe 3) (by decide))
          have hsrcLt : (L.sp - 1) * (L.stride + 1) + 1 + j.toNat < bs.length := by
            rw [Nat.add_assoc]; exact Nat.lt_of_lt_of_le
              (Nat.add_lt_add_left (Nat.add_comm 1 j.toNat ▸ Nat.succ_lt_succ hjLt) _) hbbBnd
          have hdstIdxLt := hfsCLen.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hjLt _) hdstP.2.1
          have hbsA := bv64_add_k_add_toNat bbBv j _ 1 hbbEq hbbLt (by decide) hjLt20
          have hfsA : (dstBv + j).toNat = sn.toNat * L.stride + j.toNat := by
            rw [bv64_add_toNat dstBv j (hdstEq.symm ▸ add_lt_pow64_of_lt40 hdstP.2.2.1
              (Nat.lt_trans hjLt20 (by decide))), hdstEq]
          have hj1 := bv64_add1_lt60 (Nat.lt_trans hjLt20 (by decide))
          refine wp_step_add_i64 <| wp_step_mul_i64 <| wp_step_add_i64 <| wp_step_add_i64 <|
            wp_step_add_i64 <| wp_load_off_getD _ (addr_mul8 bstack _ _ hbsA) hsrcLt
              (sep4_4 (sep4_3_back hmC)) <|
            wp_store_u64 hmC (addr_mul8 facts _ _ hfsA) hdstIdxLt fun m' hm' =>
            wp_step_add_i64 <| hCRec (j + 1#64, ()) m'
              (Nat.sub_lt_sub_left hjLt (hj1 ▸ Nat.lt_succ_self _))
              ⟨_, len_set hfsCLen, hm', hj1 ▸ hjLt, ?_, ?_⟩
          · intro idx hidx; rw [decodeFastFact_set_ge _ _ _ sn.toNat _ _ L.hstrEq
              (Nat.le_add_right _ _) idx hidx]; exact hCPre idx hidx
          · intro k hk; have hk' : k < j.toNat + 1 := hj1 ▸ hk; by_cases heq : k = j.toNat
            · subst heq; exact getD0_set_self _ _ _ hdstIdxLt
            · rw [getD0_set_ne _ _ _ _ (fun h => heq (Nat.add_left_cancel h))]
              exact hCCopy k (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk') heq)
        · have hjEq : j.toNat = L.stride := Nat.le_antisymm hjLe hjGe
          refine wp_store_imm_add1 1 (hmp1Len ▸ (by decide : 1 < 8)) (sep4_2 (sep4_3_back hmC))
            fun _ hm2 => wp_store_imm 3 (set_lt (hmp1Len ▸ (by decide : 3 < 8))) hm2
              fun m3 hm3 => ?_
          let mp3 := (mp1.set 1 (sn + 1#64)).set 3 nsp
          have hCfg := fastMetaSameCfg_set3 hmsLen 6 1 3 off1 (sn + 1#64) nsp
            (by decide) (by decide) (by decide)
          have hmp1' : (mp3.getD 1 0#64).toNat = sn.toNat + 1 := by
            rw [getD0_set_ne _ _ _ _ (by decide),
              getD0_set_self _ _ _ (hmp1Len ▸ (by decide : 1 < 8))]
            exact bv64_add1_lt60 (Nat.lt_of_lt_of_le hsnLt (Nat.le_trans hmfLe (by decide)))
          have hmp3' : (mp3.getD 3 0#64).toNat = L.sp - 1 := by
            rw [getD0_set_self _ _ _ (set_lt (hmp1Len ▸ (by decide : 3 < 8))), hnspV]; exact hnspEq
          have hmp6' : (mp3.getD 6 0#64).toNat = off.toNat + 1 := by
            rw [getD0_set_ne _ _ _ _ (by decide), getD0_set_ne _ _ _ _ (by decide),
              getD0_set_self _ _ _ (hmsLen ▸ (by decide : 6 < 8)), hoff1V]; exact hoff1Eq
          refine hQ 1#64 mp3 fsC m3 (Or.inr (Or.inl rfl)) hCfg.1 hfsCLen (sep4_2_back hm3)
            (fun _ => ?_) (fun h => absurd h (by decide))
          refine ⟨hCfg, hmp1'.symm ▸ Nat.succ_le_of_lt hsnLt,
            hsp ▸ hmp3'.symm ▸ Nat.sub_add_cancel hspPos, hoff ▸ hmp6'.symm ▸ Nat.le_succ _,
            hmp6'.symm ▸ hoff1, fun ctx hInv => ?_⟩
          rw [GrindScalarCoeff.fastSemInv_iff, ← hnv, ← hnf, ← hsp, ← hstr] at hInv
          rw [GrindScalarCoeff.fastSemInv_iff, hCfg.2.1, hCfg.2.2.1, hCfg.2.2.2.1,
            hCfg.2.2.2.2, hmp1', hmp3', ← hnv, ← hstr]
          refine L.coeff.unsat_pop_sem ctx fs fsC bs L.nFacts L.sp idBv.toNat sn.toNat hspPos
            L.hspLe hidLt L.hnfLe hsnLt (by rw [hsnV]; rfl) (hContra ctx) hCPre ?_
            (fun _ _ => trivial) hInv
          dsimp only [FastLayout.coeff, GrindScalarCoeff.i64, decodeFastFact, decodeFastFrame]
          have h0 := hCCopy 0 (hjEq.symm ▸ Nat.lt_trans (by decide : 0 < 2) (fl_two_lt_stride L))
          rw [Nat.add_zero] at h0
          rw [h0, hCCopy 1 (hjEq.symm ▸ Nat.lt_trans (by decide : 1 < 2) (fl_two_lt_stride L)),
            hCCopy 2 (hjEq.symm ▸ fl_two_lt_stride L)]; congr 1
          refine List.map_congr_left fun u hu => congrArg BitVec.toInt (by
            have huN : u < L.nVars := List.mem_range.mp hu
            rw [Nat.add_assoc (sn.toNat * L.stride) 3 u,
              show (L.sp - 1) * (L.stride + 1) + 4 + u = (L.sp - 1) * (L.stride + 1) + 1 + (3 + u)
                by rw [Nat.add_assoc, Nat.add_assoc, ← Nat.add_assoc 1 3 u]]
            exact hCCopy (3 + u)
              (hjEq.symm ▸ L.hstrEq.symm ▸ Nat.add_comm 3 L.nVars ▸ Nat.add_lt_add_left huN 3))
    · intro Jend hJend; have hFailV : Q (0#64, ()) mV := hmV.symm ▸ hFailInit
      refine wp_jnz_eq (fun hk0 => ?_) (fun _ => ?_)
      · refine wp_jnz_eq (fun _ => hFailV) fun hcNe0 =>
          wp_step_lshr_i64 <| wp_jnz_ne (fun _ => hFailV) fun hcMsb => ?_
        exact hJend () mV ⟨hmV, L.coeff.unsat_fact_contra fs idBv.toNat hZeroD
          (Or.inl ⟨show (fs.getD _ 0#64).toNat = 0 from hkind ▸ congrArg BitVec.toNat hk0,
            show 0 < (fs.getD _ 0#64).toInt from hcVal ▸ bv64_unsat_pos cVal hcNe0 hcMsb⟩)⟩
      · refine gc_wp_join_tup _ _ (fun _ mJ => mJ = m ∧
          ∀ ctx, ¬ (L.coeff.decodeFact fs idBv.toNat).holds ctx) (fun _ mJ h => hJend () mJ h) ?_
        intro Jend1 hJend1; refine wp_jnz_eq (fun hk1 => ?_) (fun _ => ?_)
        · refine wp_jnz_eq (fun _ => hFailV) fun hcNe0 => ?_
          exact hJend1 () mV ⟨hmV, L.coeff.unsat_fact_contra fs idBv.toNat hZeroD
            (Or.inr (Or.inl ⟨show (fs.getD _ 0#64).toNat = 1 from hkind ▸ congrArg BitVec.toNat hk1,
              show (fs.getD _ 0#64).toInt ≠ 0 from hcVal ▸ bv64_unsat_ne0 cVal hcNeMin hcNe0⟩))⟩
        · refine wp_jnz_eq (fun hk2 => ?_) (fun _ => hFailV)
          refine wp_jnz_eq (fun _ => hFailV) fun hdNe0 => ?_
          refine wp_step_lshr_i64 <| gc_wp_join_tup _ _ (fun p m1 => m1 = m ∧
            p.1 = if (cVal >>> 63#64) ≠ 0#64 then 0#64 - cVal else cVal) ?_ ?_
          · rintro ⟨cm, ⟨⟩⟩ m1 h1; have hm1 := h1.1; have hcm : cm = _ := h1.2
            fguard_ok (hm1.symm ▸ hFailInit) => hremNe; rw [hcm] at hremNe; fsteps_straight
            exact hJend1 () m1 ⟨hm1, L.coeff.unsat_fact_contra fs idBv.toNat hZeroD (Or.inr (Or.inr
              ⟨show (fs.getD _ 0#64).toNat = 2 from hkind ▸ congrArg BitVec.toNat hk2,
               show 0 < Int.ofNat (fs.getD _ 0#64).toNat from
                 hdiv ▸ Int.ofNat_lt.mpr (bv64_pos_of_ne0 hdNe0),
               show ¬ Int.ofNat (fs.getD _ 0#64).toNat ∣ (fs.getD _ 0#64).toInt from
                 hcVal ▸ hdiv ▸ bv64_unsat_not_dvd cVal div hcNeMin hremNe⟩))⟩
          · intro Jcm hJcm; refine wp_jnz_ne
              (fun hne => wp_step_sub_i64 <| hJcm (0#64 - cVal, ()) mV
                ⟨hmV, (ite_eq_left (fun h => absurd h hne)).symm⟩)
              (fun heq => hJcm (cVal, ()) mV ⟨hmV, (ite_eq_right (fun h => absurd heq h)).symm⟩)

end LeanQbe.T.Examples.GrindCheckers.Cutsat
