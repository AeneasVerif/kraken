/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Proofs.Lib.HelperSpecs
public import LeanQbe.T.Examples.Sundance.Proofs.Check.WireHelpers
import LeanQbe.T.Logic.FrameCalc.Std.C0
import Init.Omega

/-!
# Zero-`framecalc` Fast WP Combinators (`Sundance.Proofs.Check.FastWp`)

Direct `wp` application lemmas for frequent Sundance helper calls (`sc_rd32`, `sc_rd64`,
`sc_align8`, `sc_prob_section_off`, `sc_cert_section_off`, `sc_find_step_off`, `sc_unwrap_not`),
branch splits, `cell64` loads, and `BitVec 64` offset arithmetic. Keeping these outside large WP
proofs avoids `framecalc`/`grind`/`bv_omega` blowups on multi-slice heaps.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Sundance.Proofs.Check

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Spec
open LeanQbe.T.Examples.Sundance.Spec.Check
open LeanQbe.T.Examples.Sundance.Proofs.Lib
open scoped LeanQbe.T.FC

public section

/-! ## 1. Direct Call Combinators (Zero `framecalc`) -/

theorem wp_align8_at {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hAlign : Γ.Has "sc_align8" scAlign8Spec)
    {n : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (scAlign8Bv n, ())) m) :
    wp Γ Q X (.call (as := [i64]) (bs := [i64]) "sc_align8" (Arg.var n, ()) k) m := by
  simp only [wp]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X, hAlign (n, ()) m _ X hk,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem wp_rd32_imm {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    {p off : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hm : (bytes p bs ⋆ R) m) (h60 : bs.length < 2 ^ 60) (hIn : off.toNat + 4 ≤ bs.length)
    (hk : wp Γ Q X (k (rd32Bv64 bs off.toNat, ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
      (Arg.var p, Arg.imm off, ()) k) m := by
  simp only [wp]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hRd32 (p, off, ()) m _ X ⟨bs, R, hm, hIn, h60, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem wp_rd32_at {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    {p off : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hm : (bytes p bs ⋆ R) m) (h60 : bs.length < 2 ^ 60) (hIn : off.toNat + 4 ≤ bs.length)
    (hk : wp Γ Q X (k (rd32Bv64 bs off.toNat, ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
      (Arg.var p, Arg.var off, ()) k) m := by
  simp only [wp]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hRd32 (p, off, ()) m _ X ⟨bs, R, hm, hIn, h60, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem wp_rd64_imm {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hRd64 : Γ.Has "sc_rd64" scRd64Spec)
    {p off : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hm : (bytes p bs ⋆ R) m) (h60 : bs.length < 2 ^ 60) (hIn : off.toNat + 8 ≤ bs.length)
    (hk : wp Γ Q X (k (rd64Bv64 bs off.toNat, ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "sc_rd64"
      (Arg.var p, Arg.imm off, ()) k) m := by
  simp only [wp]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hRd64 (p, off, ()) m _ X ⟨bs, R, hm, hIn, h60, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem wp_rd64_at {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hRd64 : Γ.Has "sc_rd64" scRd64Spec)
    {p off : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hm : (bytes p bs ⋆ R) m) (h60 : bs.length < 2 ^ 60) (hIn : off.toNat + 8 ≤ bs.length)
    (hk : wp Γ Q X (k (rd64Bv64 bs off.toNat, ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "sc_rd64"
      (Arg.var p, Arg.var off, ()) k) m := by
  simp only [wp]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hRd64 (p, off, ()) m _ X ⟨bs, R, hm, hIn, h60, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem wp_probSec_imm {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    {p sec : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hm : (bytes p bs ⋆ R) m) (h64 : 64 ≤ bs.length) (h60 : bs.length < 2 ^ 60)
    (hk : wp Γ Q X (k (BitVec.ofNat 64
      (probSecOff (probHdrFromBs bs).layout sec.toNat), ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "sc_prob_section_off"
      (Arg.var p, Arg.imm sec, ()) k) m := by
  simp only [wp]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hProbSec (p, sec, ()) m _ X ⟨bs, R, hm, h64, h60, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem wp_certSec_imm {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hCertSec : Γ.Has "sc_cert_section_off" scCertSectionOffSpec)
    {p sec : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hm : (bytes p bs ⋆ R) m) (h64 : 64 ≤ bs.length) (h60 : bs.length < 2 ^ 60)
    (hk : wp Γ Q X (k (BitVec.ofNat 64
      (certSecOff (certHdrFromBs bs).layout sec.toNat), ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "sc_cert_section_off"
      (Arg.var p, Arg.imm sec, ()) k) m := by
  simp only [wp]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hCertSec (p, sec, ()) m _ X ⟨bs, R, hm, h64, h60, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem wp_findStep_at {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hFind : Γ.Has "sc_find_step_off" scFindStepOffSpec)
    {p stepOff stepWords targetIdx : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hm : (bytes p bs ⋆ R) m)
    (hIn : stepOff.toNat + 4 * stepWords.toNat ≤ bs.length)
    (hsw32 : stepWords.toNat < 2 ^ 32) (h60 : bs.length < 2 ^ 60)
    (hk : ∀ r : BitVec 64,
      (r ≠ 0#64 → ∃ pos : Nat,
        pos = stepWordOff bs stepOff.toNat targetIdx.toNat ∧
        pos + 4 ≤ stepWords.toNat ∧
        r = BitVec.ofNat 64 (stepOff.toNat + 4 * pos)) →
      wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "sc_find_step_off"
      (Arg.var p, Arg.var stepOff, Arg.var stepWords, Arg.var targetIdx, ()) k) m := by
  simp only [wp]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hFind (p, stepOff, stepWords, targetIdx, ()) m _ X
      ⟨bs, R, hm, hIn, hsw32, h60, fun r hr => hk r hr⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem wp_load_cell64_at {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {p off v : BitVec 64} {R : Mem 64 → Prop} {k : BitVec 64 → Expr Val Cont [i64]}
    (hm : (cell64 (p + off) v ⋆ R) m)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (Arg.var p, Arg.imm off, ())) fun ⟨q, ⟨⟩⟩ =>
      .load i64 (Arg.var q) k) m := by
  sym =>
    fsteps_nogrp
    tactic => exact hk

/-! ## 2. Branch Splitters (Zero `grind` Blowup) -/

theorem wp_let_cmp_ne_ret0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {e : Expr Val Cont [i64]}
    (h0 : Q (0#64, ()) m) (he : a = b → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne i64 .bool (by decide)) (Arg.var a, Arg.var b, ()))
      fun ⟨c, ⟨⟩⟩ => .jnz (Arg.var c) (.ret (Arg.imm 0, ())) e) m := by
  sym =>
    fsteps_nogrp
    tactic => exact he (by assumption)

theorem wp_let_cmp_ne_imm_ret0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {e : Expr Val Cont [i64]}
    (h0 : Q (0#64, ()) m) (he : a = b → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne i64 .bool (by decide)) (Arg.var a, Arg.imm b, ()))
      fun ⟨c, ⟨⟩⟩ => .jnz (Arg.var c) (.ret (Arg.imm 0, ())) e) m := by
  sym =>
    fsteps_nogrp
    tactic => exact he (by assumption)

theorem wp_let_cmp_eq_imm_ret0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {e : Expr Val Cont [i64]}
    (h0 : Q (0#64, ()) m) (hne : a ≠ b → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var a, Arg.imm b, ()))
      fun ⟨c, ⟨⟩⟩ => .jnz (Arg.var c) (.ret (Arg.imm 0, ())) e) m := by
  sym =>
    fsteps_nogrp
    tactic => exact hne (by assumption)

theorem wp_let_cmp_uge_ret0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {e : Expr Val Cont [i64]}
    (h0 : Q (0#64, ()) m) (hlt : a.toNat < b.toNat → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge i64 .bool (by decide)) (Arg.var a, Arg.var b, ()))
      fun ⟨c, ⟨⟩⟩ => .jnz (Arg.var c) (.ret (Arg.imm 0, ())) e) m := by
  sym =>
    fsteps_nogrp
    tactic => exact hlt (by bv_omega)

theorem wp_let_cmp_ugt_imm_ret0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {e : Expr Val Cont [i64]}
    (h0 : Q (0#64, ()) m) (hle : a.toNat ≤ b.toNat → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt i64 .bool (by decide)) (Arg.var a, Arg.imm b, ()))
      fun ⟨c, ⟨⟩⟩ => .jnz (Arg.var c) (.ret (Arg.imm 0, ())) e) m := by
  sym =>
    fsteps_nogrp
    tactic => exact hle (by bv_omega)

theorem wp_let_cmp_ult_split {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {eT eF : Expr Val Cont [i64]}
    (hT : a.toNat < b.toNat → wp Γ Q X eT m)
    (hF : b.toNat ≤ a.toNat → wp Γ Q X eF m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult i64 .bool (by decide)) (Arg.var a, Arg.var b, ()))
      fun ⟨c, ⟨⟩⟩ => .jnz (Arg.var c) eT eF) m := by
  sym =>
    fsteps_nogrp
    · tactic => exact hT (by bv_omega)
    · tactic => exact hF (by bv_omega)

theorem wp_let_cmp_eq_imm_split {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {eT eF : Expr Val Cont [i64]}
    (hT : a = b → wp Γ Q X eT m) (hF : a ≠ b → wp Γ Q X eF m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var a, Arg.imm b, ()))
      fun ⟨c, ⟨⟩⟩ => .jnz (Arg.var c) eT eF) m := by
  sym =>
    fsteps_nogrp
    · tactic => exact hT (by assumption)
    · tactic => exact hF (by assumption)

theorem wp_let_cmp_eq_split {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {eT eF : Expr Val Cont [i64]}
    (hT : a = b → wp Γ Q X eT m) (hF : a ≠ b → wp Γ Q X eF m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var a, Arg.var b, ()))
      fun ⟨c, ⟨⟩⟩ => .jnz (Arg.var c) eT eF) m := by
  sym =>
    fsteps_nogrp
    · tactic => exact hT (by assumption)
    · tactic => exact hF (by assumption)

/-! ## 3. Fast `BitVec 64` Offset Arithmetic Helpers -/

theorem bv64_add_ofNat2_fast (p a b : BitVec 64) {na nb : Nat}
    (ha : a.toNat = na) (hb : b.toNat = nb) (hlt : na + nb < 2 ^ 64) :
    p + a + b = p + BitVec.ofNat 64 (na + nb) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ha, hb]
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_add_mod, Nat.add_assoc]

theorem bv64_mul4_toNat_fast {x : BitVec 64} (hx : 4 * x.toNat < 2 ^ 64) :
    (x * 4#64).toNat = 4 * x.toNat := by
  rw [BitVec.toNat_mul]; change x.toNat * 4 % 2 ^ 64 = _; omega

theorem bv64_mul8_toNat_fast {x : BitVec 64} (hx : 8 * x.toNat < 2 ^ 64) :
    (x * 8#64).toNat = 8 * x.toNat := by
  rw [BitVec.toNat_mul]; change x.toNat * 8 % 2 ^ 64 = _; omega

theorem bv64_add_mul4_toNat_fast {b p : BitVec 64}
    (h : b.toNat + 4 * p.toNat < 2 ^ 64) :
    (b + p * 4#64).toNat = b.toNat + 4 * p.toNat := by
  simp only [BitVec.toNat_add, BitVec.toNat_mul]
  change (b.toNat + p.toNat * 4 % 2 ^ 64) % 2 ^ 64 = _
  omega

theorem bv64_add_add_mul4_toNat_fast {b p k : BitVec 64}
    (h : b.toNat + 4 * (p.toNat + k.toNat) < 2 ^ 64) :
    (b + (p + k) * 4#64).toNat = b.toNat + 4 * (p.toNat + k.toNat) := by
  simp only [BitVec.toNat_add, BitVec.toNat_mul]
  change (b.toNat + (p.toNat + k.toNat) % 2 ^ 64 * 4 % 2 ^ 64) % 2 ^ 64 = _
  omega

theorem bv64_add_mul8_toNat_fast {b p : BitVec 64}
    (h : b.toNat + 8 * p.toNat < 2 ^ 64) :
    (b + p * 8#64).toNat = b.toNat + 8 * p.toNat := by
  simp only [BitVec.toNat_add, BitVec.toNat_mul]
  change (b.toNat + p.toNat * 8 % 2 ^ 64) % 2 ^ 64 = _
  omega

theorem bv64_add_add_mul8_toNat_fast {b p k : BitVec 64}
    (h : b.toNat + 8 * (p.toNat + k.toNat) < 2 ^ 64) :
    (b + (p + k) * 8#64).toNat = b.toNat + 8 * (p.toNat + k.toNat) := by
  simp only [BitVec.toNat_add, BitVec.toNat_mul]
  change (b.toNat + (p.toNat + k.toNat) % 2 ^ 64 * 8 % 2 ^ 64) % 2 ^ 64 = _
  omega

theorem bv64_add_mul16_toNat_fast {b i : BitVec 64}
    (h : b.toNat + 16 * i.toNat < 2 ^ 64) :
    (b + i * 16#64).toNat = b.toNat + 16 * i.toNat := by
  simp only [BitVec.toNat_add, BitVec.toNat_mul]
  change (b.toNat + i.toNat * 16 % 2 ^ 64) % 2 ^ 64 = _
  omega

theorem bv64_add_mul16_add_toNat_fast {b i k : BitVec 64}
    (h : b.toNat + 16 * i.toNat + k.toNat < 2 ^ 64) :
    (b + i * 16#64 + k).toNat = b.toNat + 16 * i.toNat + k.toNat := by
  simp only [BitVec.toNat_add, BitVec.toNat_mul]
  change ((b.toNat + i.toNat * 16 % 2 ^ 64) % 2 ^ 64 + k.toNat) % 2 ^ 64 = _
  omega

theorem rd64Bv64_eq_rd64Bs_of_off (bs : List UInt8) (o : BitVec 64) (off : Nat)
    (ho : o.toNat = off) :
    rd64Bv64 bs o.toNat = (rd64Bs bs off).toBitVec := by
  rw [ho]; rfl

theorem bv64_toNat_add_one {x : BitVec 64} (hx : x.toNat + 1 < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add]; change (x.toNat + 1) % 2 ^ 64 = _; omega

end

end LeanQbe.T.Examples.Sundance.Proofs.Check
