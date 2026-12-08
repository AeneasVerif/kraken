/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Check.SubBvpLrat
public import LeanQbe.T.Examples.Sundance.Proofs.Lib.HelperSpecs
public import LeanQbe.T.Examples.Sundance.Proofs.Check.HelpersSubBvp3
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
import Init.Omega

/-!
# Sundance LRAT DIMACS Parser WP Proofs (`HelpersSubLrat1`)

FrameCalc WP proofs (`set_option framecalc.check true`, `<= std3`, `0` sorry, `0` warnings,
`0` `maxHeartbeats` bumps) for the 4 byte-level DIMACS helpers in `SubBvpLrat.lean`:
* `sc_lrat_is_ws_wp`
* `sc_lrat_skip_ws_comments_wp`
* `sc_lrat_parse_nat_wp`
* `sc_lrat_parse_clause_wp`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Sundance.Proofs.Check

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Check.SubBvpLrat
open LeanQbe.T.Examples.Sundance.Proofs.Lib

public section

/-! ## 1. Shared Byte-Load, Pair-Store & `decodeClCode` Helpers -/

theorem bytes_split_byte_at {p : BitVec 64} {bs : List UInt8} {k : Nat}
    (hk : k < bs.length) (hfit : bs.length ≤ 2 ^ 64) :
    bytes p bs =
      (cell (t := i8) (p + BitVec.ofNat 64 k) (bs.getD k 0).toBitVec ⋆
        (bytes p (bs.take k) ⋆ bytes (p + BitVec.ofNat 64 (k + 1)) (bs.drop (k + 1)))) := by
  have h1 := bytes_split_sliceBytes p bs k 1 (by omega) hfit
  have hsl : sliceBytes bs k 1 = [bs.getD k 0] := by
    unfold sliceBytes
    have hdrop : bs.drop k = bs[k]'hk :: bs.drop (k + 1) := List.drop_eq_getElem_cons hk
    rw [hdrop]; simp only [List.take_succ_cons, List.take_zero]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  have hcell : bytes (p + BitVec.ofNat 64 k) [bs.getD k 0] =
      cell (t := i8) (p + BitVec.ofNat 64 k) (bs.getD k 0).toBitVec := by
    have htb : Int.toBytes 1 ((toBits i8 (bs.getD k 0).toBitVec).setWidth (8 * 1)).toInt =
        [bs.getD k 0] := by
      have h0 := Int.toBytes_ofBytes_all [bs.getD k 0]
      simp only [List.length_singleton] at h0
      have hlt : (bs.getD k 0).toNat < 256 := (bs.getD k 0).toNat_lt
      have hb : ((bs.getD k 0).toBitVec.setWidth 8).toInt % 256 = ((bs.getD k 0).toNat : Int) := by
        simp only [BitVec.setWidth_eq, BitVec.toInt_eq_msb_cond]
        cases (bs.getD k 0).toBitVec.msb
        · simp only [Bool.false_eq_true, ↓reduceIte]
          change ((bs.getD k 0).toNat : Int) % 256 = ((bs.getD k 0).toNat : Int)
          omega
        · simp only [↓reduceIte]
          change (((bs.getD k 0).toNat : Int) - 256) % 256 = ((bs.getD k 0).toNat : Int)
          omega
      rw [← Int.toBytes_emod 1]
      change Int.toBytes 1 (((bs.getD k 0).toBitVec.setWidth 8).toInt % 256) = _
      rw [hb]
      have hof : Int.ofBytes [bs.getD k 0] = ((bs.getD k 0).toNat : Int) := by
        have hnil : Int.ofBytes [] = 0 := rfl
        rw [Int.ofBytes_cons, hnil]; omega
      rw [← hof]; exact h0
    exact congrArg (fun l => Eq (l.At (p + BitVec.ofNat 64 k))) htb.symm
  rw [h1, hsl, hcell]

theorem wp_load_u8_zext64 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {basePtr : BitVec 64} {bs : List UInt8} {k : Nat} {R : Mem 64 → Prop}
    {k_expr : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : k < bs.length) (hfit : bs.length < 2 ^ 64)
    (hm : (bytes basePtr bs ⋆ R) m)
    (hk' : wp Γ Q X (k_expr (BitVec.ofNat 64 (bs.getD k 0).toNat, ())) m) :
    wp Γ Q X (.load i8 (Arg.var (basePtr + BitVec.ofNat 64 k)) fun b8 =>
      .let_ (Op.mk (.zext 8 64) (Arg.var b8, ())) k_expr) m := by
  have hc : (cell (t := i8) (basePtr + BitVec.ofNat 64 k) (bs.getD k 0).toBitVec ⋆
      (bytes basePtr (bs.take k) ⋆
       bytes (basePtr + BitVec.ofNat 64 (k + 1)) (bs.drop (k + 1)) ⋆ R)) m := by
    rw [bytes_split_byte_at hk (by omega)] at hm; framecalc using hm
  clear hm
  sym =>
    fsteps_nogrp
    tactic =>
      have hz : BitVec.setWidth 64 (bs.getD k 0).toBitVec =
          BitVec.ofNat 64 (bs.getD k 0).toNat := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        change (bs.getD k 0).toNat % 2 ^ 64 = (bs.getD k 0).toNat % 2 ^ 64
        rfl
      rwa [hz]

private theorem wp_store_out2 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {outPtr v0 v1 o0 o1 : BitVec 64} {R : Mem 64 → Prop}
    {k : Expr Val Cont [i64]}
    (hm : (array (t := i64) outPtr [o0, o1] ⋆ R) m)
    (hk : ∀ m', (array (t := i64) outPtr [v0, v1] ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.sext 32 64) (Arg.imm 0, ())) fun i0 =>
      .let_ (Op.mk (.mul i64) (Arg.var i0.fst, Arg.imm 8, ())) fun o0p =>
      .let_ (Op.mk (.add i64) (Arg.var outPtr, Arg.var o0p.fst, ())) fun p0 =>
      .store (t := i64) (Arg.var v0) (Arg.var p0.fst)
        (.let_ (Op.mk (.sext 32 64) (Arg.imm 1, ())) fun i1 =>
         .let_ (Op.mk (.mul i64) (Arg.var i1.fst, Arg.imm 8, ())) fun o1p =>
         .let_ (Op.mk (.add i64) (Arg.var outPtr, Arg.var o1p.fst, ())) fun p1 =>
         .store (t := i64) (Arg.var v1) (Arg.var p1.fst) k)) m := by
  rw [array_cons, array_cons, array_nil] at hm
  sym =>
    fsteps_nogrp
    tactic =>
      refine hk _ ?_
      rw [array_cons, array_cons, array_nil]
      framecalc

private theorem wp_load_out2 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {outPtr o0 o1 : BitVec 64} {R : Mem 64 → Prop}
    {k : BitVec 64 → BitVec 64 → Expr Val Cont [i64]}
    (hm : (array (t := i64) outPtr [o0, o1] ⋆ R) m)
    (hk : wp Γ Q X (k o0 o1) m) :
    wp Γ Q X (.let_ (Op.mk (.sext 32 64) (Arg.imm 0, ())) fun i0 =>
      .let_ (Op.mk (.mul i64) (Arg.var i0.fst, Arg.imm 8, ())) fun o0p =>
      .let_ (Op.mk (.add i64) (Arg.var outPtr, Arg.var o0p.fst, ())) fun p0 =>
      .load i64 (Arg.var p0.fst) fun v0 =>
      .let_ (Op.mk (.sext 32 64) (Arg.imm 1, ())) fun i1 =>
      .let_ (Op.mk (.mul i64) (Arg.var i1.fst, Arg.imm 8, ())) fun o1p =>
      .let_ (Op.mk (.add i64) (Arg.var outPtr, Arg.var o1p.fst, ())) fun p1 =>
      .load i64 (Arg.var p1.fst) fun v1 => k v0 v1) m := by
  rw [array_cons, array_cons, array_nil] at hm
  sym => fsteps_nogrp; tactic => exact hk

private theorem wp_store_cl_at {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {clBuf nBv val : BitVec 64} {clWs : List (BitVec 64)} {R : Mem 64 → Prop}
    {k : Expr Val Cont [i64]}
    (hn : nBv.toNat < clWs.length) (hlen : clWs.length < 2 ^ 61)
    (hm : (array (t := i64) clBuf clWs ⋆ R) m)
    (hk : ∀ m', (array (t := i64) clBuf (clWs.set nBv.toNat val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (Arg.var nBv, Arg.imm 8, ())) fun o =>
      .let_ (Op.mk (.add i64) (Arg.var clBuf, Arg.var o.fst, ())) fun p =>
      .store (t := i64) (Arg.var val) (Arg.var p.fst) k) m := by
  sym =>
    fsteps_nogrp
    tactic =>
      have hdiv : (nBv * 8#64).toNat / 8 = nBv.toNat := by
        simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
      refine hk _ ?_
      rw [hdiv] at *
      framecalc

private theorem ptr_lt_iff_nat {base : BitVec 64} {k len : Nat}
    (hfit : base.toNat + len < 2 ^ 64) (hk : k ≤ len) :
    (base + BitVec.ofNat 64 k).toNat < (base + BitVec.ofNat 64 len).toNat ↔ k < len := by
  rw [bv64_add_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
      bv64_add_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
      BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem ptr_add1_eq {base : BitVec 64} {k : Nat} :
    base + BitVec.ofNat 64 k + 1#64 = base + BitVec.ofNat 64 (k + 1) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem wp_let_cmp_uge_imm_split {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {e1 e2 : Expr Val Cont [i64]}
    (h1 : b.toNat ≤ a.toNat → wp Γ Q X e1 m)
    (h2 : a.toNat < b.toNat → wp Γ Q X e2 m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge i64 .bool (by decide)) (Arg.var a, Arg.imm b, ()))
      fun ⟨c, ⟨⟩⟩ => .jnz (Arg.var c) e1 e2) m := by
  sym =>
    fsteps_nogrp
    · tactic => exact h1 (by bv_omega)
    · tactic => exact h2 (by bv_omega)

theorem wp_let_cmp_ule_imm_split {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {e1 e2 : Expr Val Cont [i64]}
    (h1 : a.toNat ≤ b.toNat → wp Γ Q X e1 m)
    (h2 : b.toNat < a.toNat → wp Γ Q X e2 m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ule i64 .bool (by decide)) (Arg.var a, Arg.imm b, ()))
      fun ⟨c, ⟨⟩⟩ => .jnz (Arg.var c) e1 e2) m := by
  sym =>
    fsteps_nogrp
    · tactic => exact h1 (by bv_omega)
    · tactic => exact h2 (by bv_omega)

theorem wp_lrat_is_ws_at {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hWs : Γ.Has "sc_lrat_is_ws" scLratIsWsSpec)
    {b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (if b.toNat = 32 ∨ (9 ≤ b.toNat ∧ b.toNat ≤ 13) then 1#64 else 0#64, ())) m) :
    wp Γ Q X (.call (as := [i64]) (bs := [i64]) "sc_lrat_is_ws" (Arg.var b, ()) k) m := by
  simp only [wp]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X, hWs (b, ()) m _ X hk,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem wp_lrat_skip_ws_at {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hSkip : Γ.Has "sc_lrat_skip_ws_comments" scLratSkipWsCommentsSpec)
    {basePtr ptr endPtr : BitVec 64} {bs : List UInt8} {i : Nat} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hm : (bytes basePtr bs ⋆ R) m) (hfit : basePtr.toNat + bs.length < 2 ^ 64)
    (hi : i ≤ bs.length) (hptr : ptr = basePtr + BitVec.ofNat 64 i)
    (hend : endPtr = basePtr + BitVec.ofNat 64 bs.length)
    (hk : ∀ j, i ≤ j → j ≤ bs.length → bs.drop j = skipWsComments (bs.drop i) →
      wp Γ Q X (k (basePtr + BitVec.ofNat 64 j, ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "sc_lrat_skip_ws_comments"
      (Arg.var ptr, Arg.var endPtr, ()) k) m := by
  simp only [wp]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hSkip (ptr, endPtr, ()) m _ X ⟨basePtr, bs, i, R, hm, hfit, hi, hptr, hend, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem wp_lrat_parse_nat_at {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hNat : Γ.Has "sc_lrat_parse_nat" scLratParseNatSpec)
    {basePtr ptr endPtr outPtr o0 o1 : BitVec 64} {bs : List UInt8} {i : Nat}
    {R : Mem 64 → Prop} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hm : (bytes basePtr bs ⋆ array (t := i64) outPtr [o0, o1] ⋆ R) m)
    (hfit : basePtr.toNat + bs.length < 2 ^ 64) (hi : i ≤ bs.length)
    (hptr : ptr = basePtr + BitVec.ofNat 64 i)
    (hend : endPtr = basePtr + BitVec.ofNat 64 bs.length)
    (hk : ∀ rc o0' o1' m', (rc = 0#64 ∨ rc = 1#64) →
      (bytes basePtr bs ⋆ array (t := i64) outPtr [o0', o1'] ⋆ R) m' →
      (rc = 1#64 → ∃ v j, i < j ∧ j ≤ bs.length ∧ v < dimacsBound ∧
        o0' = BitVec.ofNat 64 v ∧ o1' = basePtr + BitVec.ofNat 64 j ∧
        parseNat (bs.drop i) = some (v, bs.drop j)) →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64]) (bs := [i64]) "sc_lrat_parse_nat"
      (Arg.var ptr, Arg.var endPtr, Arg.var outPtr, ()) k) m := by
  simp only [wp]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hNat (ptr, endPtr, outPtr, ()) m _ X
      ⟨basePtr, bs, i, o0, o1, R, hm, hfit, hi, hptr, hend, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem wp_lrat_parse_clause_at {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hCl : Γ.Has "sc_lrat_parse_clause" scLratParseClauseSpec)
    {basePtr ptr endPtr mv clBuf clCap outPtr o0 o1 : BitVec 64}
    {bs : List UInt8} {i : Nat} {clWs : List (BitVec 64)} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hm : (bytes basePtr bs ⋆ array (t := i64) clBuf clWs ⋆
      array (t := i64) outPtr [o0, o1] ⋆ R) m)
    (hfit : basePtr.toNat + bs.length < 2 ^ 64) (hi : i ≤ bs.length)
    (hptr : ptr = basePtr + BitVec.ofNat 64 i)
    (hend : endPtr = basePtr + BitVec.ofNat 64 bs.length)
    (hcap : clCap.toNat = clWs.length) (hcap61 : clWs.length < 2 ^ 61)
    (hmv : mv.toNat < dimacsBound)
    (hk : ∀ rc o0' o1' clWs' m', (rc = 0#64 ∨ rc = 1#64) → clWs'.length = clWs.length →
      (bytes basePtr bs ⋆ array (t := i64) clBuf clWs' ⋆
        array (t := i64) outPtr [o0', o1'] ⋆ R) m' →
      (rc = 1#64 → ∃ (n j : Nat) (cl : CNF.Clause Nat),
        i < j ∧ j ≤ bs.length ∧ n ≤ clWs'.length ∧
        o0' = BitVec.ofNat 64 n ∧ o1' = basePtr + BitVec.ofNat 64 j ∧
        parseClause mv.toNat (bs.drop i) = some (cl, bs.drop j) ∧
        cl.literals = (clWs'.take n).map decodeClCode) →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "sc_lrat_parse_clause"
      (Arg.var ptr, Arg.var endPtr, Arg.var mv, Arg.var clBuf, Arg.var clCap,
       Arg.var outPtr, ()) k) m := by
  simp only [wp]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hCl (ptr, endPtr, mv, clBuf, clCap, outPtr, ()) m _ X
      ⟨basePtr, bs, i, clWs, o0, o1, R, hm, hfit, hi, hptr, hend, hcap, hcap61, hmv, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

/-! ## 2. `sc_lrat_is_ws_wp` -/

theorem sc_lrat_is_ws_wp (Γ : Env) :
    ∀ xs m Q X, scLratIsWsSpec xs m Q X → Func.wp Γ sc_lrat_is_ws_body xs m Q X := by
  rintro ⟨b, ⟨⟩⟩ mem Q X hQ
  unfold scLratIsWsSpec at hQ; dsimp only at hQ
  unfold Func.wp sc_lrat_is_ws_body
  sym =>
    fsteps_nogrp
    · tactic =>
        have h : b.toNat = 32 := by bv_omega
        simpa [h] using hQ
    · tactic =>
        have h : 9 ≤ b.toNat ∧ b.toNat ≤ 13 := ⟨by bv_omega, by bv_omega⟩
        simpa [h] using hQ
    · tactic =>
        have h : ¬ (b.toNat = 32 ∨ (9 ≤ b.toNat ∧ b.toNat ≤ 13)) := by bv_omega
        simpa [h] using hQ
    · tactic =>
        have h : ¬ (b.toNat = 32 ∨ (9 ≤ b.toNat ∧ b.toNat ≤ 13)) := by bv_omega
        simpa [h] using hQ

/-! ## 3. `sc_lrat_skip_ws_comments_wp` -/

theorem sc_lrat_skip_ws_comments_wp (Γ : Env)
    (hWs : Γ.Has "sc_lrat_is_ws" scLratIsWsSpec) :
    ∀ xs m Q X, scLratSkipWsCommentsSpec xs m Q X →
      Func.wp Γ sc_lrat_skip_ws_comments_body xs m Q X := by
  rintro ⟨ptr0, endPtr, ⟨⟩⟩ mem Q X
    ⟨basePtr, bs, i, R, hm, hfit, hiLe, hptr0, hend, hQ⟩
  subst hptr0; subst hend
  unfold Func.wp sc_lrat_skip_ws_comments_body
  dsimp only
  refine wp_loop_inv (ts := [i64, i64])
    (fun (ptrBv, inCBv, ()) ml =>
      ml = mem ∧ ∃ k, i ≤ k ∧ k ≤ bs.length ∧
        ptrBv = basePtr + BitVec.ofNat 64 k ∧
        (inCBv = 0#64 ∨ inCBv = 1#64) ∧
        skipWsCommentsAux (inCBv == 1#64) (bs.drop k) = skipWsComments (bs.drop i))
    (fun (ptrBv, _, ()) _ => (basePtr + BitVec.ofNat 64 bs.length).toNat - ptrBv.toNat)
    (by rintro J hJ; simp only [wp]
        exact hJ (basePtr + BitVec.ofNat 64 i, 0#64, ()) mem
          ⟨rfl, i, Nat.le_refl _, hiLe, rfl, Or.inl rfl, rfl⟩) ?_
  rintro J ⟨ptrBv, inCBv, ⟨⟩⟩ ml ⟨hml, k, hik, hkLe, hptrEq, h01, hsk⟩ ih
  subst ml; subst hptrEq
  try dsimp only [Blocks.get]
  have hmeas : ∀ k', k < k' → k' ≤ bs.length →
      (basePtr + BitVec.ofNat 64 bs.length).toNat - (basePtr + BitVec.ofNat 64 k').toNat <
      (basePtr + BitVec.ofNat 64 bs.length).toNat - (basePtr + BitVec.ofNat 64 k).toNat := by
    intro k' hlt hle
    rw [bv64_add_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
        bv64_add_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
        bv64_add_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
        BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  refine wp_let_cmp_ult_split (fun hlt => ?_) (fun hge => ?_)
  · have hkLt : k < bs.length := (ptr_lt_iff_nat hfit hkLe).mp hlt
    have hdrop : bs.drop k = bs.getD k 0 :: bs.drop (k + 1) := by
      rw [List.drop_eq_getElem_cons hkLt, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hkLt, Option.getD_some]
    refine wp_load_u8_zext64 hkLt (by omega) hm ?_; dsimp only
    let b := bs.getD k 0
    let bBv := BitVec.ofNat 64 b.toNat
    have hbToNat : bBv.toNat = b.toNat := by
      dsimp only [bBv]; rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (lt_trans b.toNat_lt (by decide))
    refine wp_join_grp2_bv
      (P := fun pN icN m' => m' = mem ∧
        pN = basePtr + BitVec.ofNat 64 (k + 1) ∧ (icN = 0#64 ∨ icN = 1#64) ∧
        skipWsCommentsAux (icN == 1#64) (bs.drop (k + 1)) = skipWsComments (bs.drop i))
      (fun pN icN m' ⟨hm', hpN, hic01, hskN⟩ => by
        subst m'; simp only [wp]
        exact ih (pN, icN, ()) mem
          (by dsimp only; rw [hpN]; exact hmeas (k + 1) (by omega) (by omega))
          ⟨rfl, k + 1, by omega, by omega, hpN, hic01, hskN⟩) ?_
    rintro Jstep hJstep
    refine wp_let_cmp_eq_imm_split (fun hic1 => ?_) (fun hicNe1 => ?_)
    · -- `in_c == 1`
      rw [hic1] at hsk
      have hsk' : skipWsCommentsAux true (b :: bs.drop (k + 1)) = skipWsComments (bs.drop i) := by
        rw [hdrop] at hsk; exact hsk
      rw [skipWsCommentsAux_step_inC] at hsk'
      refine wp_let_add_imm_bv ?_; dsimp only
      refine wp_join_grp1_bv
        (P := fun icN m' => m' = mem ∧ (icN = 0#64 ∨ icN = 1#64) ∧
          skipWsCommentsAux (icN == 1#64) (bs.drop (k + 1)) = skipWsComments (bs.drop i))
        (fun icN m' ⟨hm', hic01, hskN⟩ => by
          subst m'; simp only [wp]
          exact hJstep (basePtr + BitVec.ofNat 64 k + 1#64) icN mem
            ⟨rfl, ptr_add1_eq, hic01, hskN⟩) ?_
      rintro Jic hJic
      refine wp_let_cmp_eq_imm_split (fun hb10 => ?_) (fun hbNe10 => ?_)
      · simp only [wp]
        have hb10N : b.toNat = 10 := by rw [← hbToNat]; exact congrArg BitVec.toNat hb10
        exact hJic 0#64 mem ⟨rfl, Or.inl rfl, by simpa [hb10N] using hsk'⟩
      · simp only [wp]
        have hbNe10N : b.toNat ≠ 10 := fun h =>
          hbNe10 (BitVec.eq_of_toNat_eq (by rw [hbToNat]; exact h))
        exact hJic inCBv mem ⟨rfl, h01, by rw [hic1]; simpa [hbNe10N] using hsk'⟩
    · -- `in_c == 0`
      have hic0 : inCBv = 0#64 := h01.resolve_right hicNe1
      rw [hic0] at hsk
      have hsk' : skipWsCommentsAux false (b :: bs.drop (k + 1)) = skipWsComments (bs.drop i) := by
        rw [hdrop] at hsk; exact hsk
      rw [skipWsCommentsAux_step_normal] at hsk'
      refine wp_join_grp2_fwd_bv fun Jstep2 hJstep2 => ?_
      refine wp_lrat_is_ws_at hWs ?_; dsimp only
      refine wp_let_cmp_eq_imm_split (fun hws1 => ?_) (fun hwsNe1 => ?_)
      · refine wp_let_add_imm_bv ?_; dsimp only; simp only [wp]
        change (if bBv.toNat = 32 ∨ (9 ≤ bBv.toNat ∧ bBv.toNat ≤ 13) then 1#64 else 0#64) = 1
          at hws1
        have hbWs : isDimacsWs b = true := (dimacs_isWs_iff b).mp (by
          by_cases hc : bBv.toNat = 32 ∨ (9 ≤ bBv.toNat ∧ bBv.toNat ≤ 13)
          · rwa [hbToNat] at hc
          · simp only [hc, ↓reduceIte] at hws1; exact absurd hws1 (by decide))
        exact hJstep2 (basePtr + BitVec.ofNat 64 k + 1#64) inCBv mem
          (hJstep (basePtr + BitVec.ofNat 64 k + 1#64) inCBv mem
            ⟨rfl, ptr_add1_eq, h01, by rw [hic0]; simpa [hbWs] using hsk'⟩)
      · change (if bBv.toNat = 32 ∨ (9 ≤ bBv.toNat ∧ bBv.toNat ≤ 13) then 1#64 else 0#64) ≠ 1
          at hwsNe1
        have hbNws : isDimacsWs b = false := by
          cases hw : isDimacsWs b with
          | false => rfl
          | true =>
            have hc := (dimacs_isWs_iff b).mpr hw
            rw [← hbToNat] at hc; exfalso; exact hwsNe1 (by simp only [hc, ↓reduceIte]; rfl)
        refine wp_let_cmp_eq_imm_split (fun hb99 => ?_) (fun hbNe99 => ?_)
        · refine wp_let_add_imm_bv ?_; dsimp only; simp only [wp]
          have hb99N : b.toNat = 99 := by rw [← hbToNat]; exact congrArg BitVec.toNat hb99
          exact hJstep2 (basePtr + BitVec.ofNat 64 k + 1#64) 1#64 mem
            (hJstep (basePtr + BitVec.ofNat 64 k + 1#64) 1#64 mem
              ⟨rfl, ptr_add1_eq, Or.inr rfl, by simpa [hbNws, hb99N] using hsk'⟩)
        · simp only [wp]
          have hbNe99N : b.toNat ≠ 99 := fun h =>
            hbNe99 (BitVec.eq_of_toNat_eq (by rw [hbToNat]; exact h))
          simp only [hbNws, Bool.false_eq_true, ↓reduceIte, hbNe99N] at hsk'
          exact hQ k hik hkLe (by rw [hdrop, hsk'])
  · -- Loop exit: `k = bs.length`
    simp only [wp]
    have hkEq : k = bs.length := by
      have hnot : ¬ k < bs.length := fun h =>
        absurd ((ptr_lt_iff_nat hfit hkLe).mpr h) (by bv_omega)
      omega
    subst hkEq
    have hdropNil : bs.drop bs.length = [] := List.drop_length
    rw [hdropNil] at hsk
    have hnil : skipWsCommentsAux (inCBv == 1#64) [] = [] := by
      cases (inCBv == 1#64) <;> rfl
    rw [hnil] at hsk
    exact hQ bs.length hik (Nat.le_refl _) (by rw [hdropNil, ← hsk])

/-! ## 4. `sc_lrat_parse_nat_wp` -/

theorem sc_lrat_parse_nat_wp (Γ : Env)
    (hWs : Γ.Has "sc_lrat_is_ws" scLratIsWsSpec) :
    ∀ xs m Q X, scLratParseNatSpec xs m Q X →
      Func.wp Γ sc_lrat_parse_nat_body xs m Q X := by
  rintro ⟨ptr0, endPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨basePtr, bs, i, o0, o1, R, hm, hfit, hiLe, hptr0, hend, hQ⟩
  subst hptr0; subst hend
  unfold Func.wp sc_lrat_parse_nat_body
  have hret0 : Q (0#64, ()) mem := hQ 0#64 o0 o1 mem (Or.inl rfl) hm (fun h => absurd h (by decide))
  have hbsMem : (bytes basePtr bs ⋆ (array (t := i64) outPtr [o0, o1] ⋆ R)) mem := by
    framecalc using hm
  have houtMem : (array (t := i64) outPtr [o0, o1] ⋆ (bytes basePtr bs ⋆ R)) mem := by
    framecalc using hm
  dsimp only
  refine wp_let_cmp_uge_ret0 hret0 fun hlt0 => ?_
  have hiLt : i < bs.length := (ptr_lt_iff_nat hfit hiLe).mp hlt0
  have hdrop0 : bs.drop i = bs.getD i 0 :: bs.drop (i + 1) := by
    rw [List.drop_eq_getElem_cons hiLt, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hiLt, Option.getD_some]
  refine wp_load_u8_zext64 hiLt (by omega) hbsMem ?_; dsimp only
  let b0 := bs.getD i 0
  let b0Bv := BitVec.ofNat 64 b0.toNat
  have hb0Nat : b0Bv.toNat = b0.toNat := by
    dsimp only [b0Bv]; rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (lt_trans b0.toNat_lt (by decide))
  refine wp_let_cmp_ult_imm_ret0 hret0 fun hb0Ge48 => ?_
  refine wp_let_cmp_ugt_imm_ret0 hret0 fun hb0Le57 => ?_
  change 48 ≤ b0Bv.toNat at hb0Ge48; change b0Bv.toNat ≤ 57 at hb0Le57
  have hb0Dig : isDimacsDigit b0 = true := (dimacs_isDigit_iff b0).mp (by omega)
  refine wp_let_sub_imm_bv ?_; dsimp only
  refine wp_let_add_imm_bv ?_; dsimp only
  let acc0Bv := b0Bv - 48#64
  have hacc0 : acc0Bv.toNat = b0.toNat - 48 := by
    dsimp only [acc0Bv]; rw [bv64_sub_toNat_eq (by change 48 ≤ b0Bv.toNat; omega), hb0Nat]; rfl
  have hparse0 : parseNat (bs.drop i) = parseDigitsAux acc0Bv.toNat (bs.drop (i + 1)) := by
    rw [hdrop0, parseNat_cons_digit hb0Dig, hacc0]
  -- Loop `while (ptr < end)`
  refine wp_loop_inv (ts := [i64, i64, i64])
    (fun (ptrBv, _bPrev, accBv, ()) ml =>
      ml = mem ∧ ∃ k, i < k ∧ k ≤ bs.length ∧
        ptrBv = basePtr + BitVec.ofNat 64 k ∧ accBv.toNat < dimacsBound ∧
        parseNat (bs.drop i) = parseDigitsAux accBv.toNat (bs.drop k))
    (fun (ptrBv, _, _, ()) _ => (basePtr + BitVec.ofNat 64 bs.length).toNat - ptrBv.toNat)
    (by rintro J hJ; simp only [wp]
        exact hJ (basePtr + BitVec.ofNat 64 i + 1#64, b0Bv, acc0Bv, ()) mem
          ⟨rfl, i + 1, by omega, by omega, ptr_add1_eq, by unfold dimacsBound; omega, hparse0⟩) ?_
  rintro J ⟨ptrBv, _bPrev, accBv, ⟨⟩⟩ ml ⟨hml, k, hik, hkLe, hptrEq, haccB, hpEq⟩ ih
  subst ml; subst hptrEq
  try dsimp only [Blocks.get]
  have hmeas : ∀ k', k < k' → k' ≤ bs.length →
      (basePtr + BitVec.ofNat 64 bs.length).toNat - (basePtr + BitVec.ofNat 64 k').toNat <
      (basePtr + BitVec.ofNat 64 bs.length).toNat - (basePtr + BitVec.ofNat 64 k).toNat := by
    intro k' hlt hle
    rw [bv64_add_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
        bv64_add_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
        bv64_add_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
        BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  refine wp_let_cmp_ult_split (fun hlt => ?_) (fun hge => ?_)
  · have hkLt : k < bs.length := (ptr_lt_iff_nat hfit hkLe).mp hlt
    have hdropK : bs.drop k = bs.getD k 0 :: bs.drop (k + 1) := by
      rw [List.drop_eq_getElem_cons hkLt, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hkLt, Option.getD_some]
    refine wp_load_u8_zext64 hkLt (by omega) hbsMem ?_; dsimp only
    let b := bs.getD k 0
    let bBv := BitVec.ofNat 64 b.toNat
    have hbNat : bBv.toNat = b.toNat := by
      dsimp only [bBv]; rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (lt_trans b.toNat_lt (by decide))
    refine wp_join_grp0_bv
      (P := fun m' => m' = mem ∧ ¬ (48 ≤ b.toNat ∧ b.toNat ≤ 57))
      (fun m' ⟨hm', hndig⟩ => by
        subst m'
        refine wp_lrat_is_ws_at hWs ?_; dsimp only
        refine wp_let_cmp_eq_imm_split (fun hws1 => ?_) (fun _ => by
          simp only [wp]; exact hret0)
        change (if bBv.toNat = 32 ∨ (9 ≤ bBv.toNat ∧ bBv.toNat ≤ 13) then 1#64 else 0#64) = 1
          at hws1
        have hbWs : isDimacsWs b = true := (dimacs_isWs_iff b).mp (by
          split at hws1
          · rename_i hc; rwa [hbNat] at hc
          · exact absurd hws1 (by decide))
        refine wp_store_out2 houtMem fun m1 hm1 => ?_; simp only [wp]
        refine hQ 1#64 accBv (basePtr + BitVec.ofNat 64 k) m1 (Or.inr rfl)
          (by framecalc using hm1) fun _ => ⟨accBv.toNat, k, hik, hkLe, haccB,
            by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq], rfl, ?_⟩
        rw [hpEq, hdropK, parseDigitsAux_cons_ws hbWs, ← hdropK]) ?_
    rintro Jnd hJnd
    refine wp_let_cmp_uge_imm_split (fun hge48 => ?_) (fun hlt48 => by
      simp only [wp]; exact hJnd mem ⟨rfl, by change bBv.toNat < 48 at hlt48; omega⟩)
    refine wp_let_cmp_ule_imm_split (fun hle57 => ?_) (fun hgt57 => by
      simp only [wp]; exact hJnd mem ⟨rfl, by change 57 < bBv.toNat at hgt57; omega⟩)
    change 48 ≤ bBv.toNat at hge48; change bBv.toNat ≤ 57 at hle57
    have hbDig : isDimacsDigit b = true := (dimacs_isDigit_iff b).mp (by omega)
    refine wp_let_mul_imm ?_; dsimp only
    refine wp_let_sub_imm_bv ?_; dsimp only
    refine wp_let_add_var ?_; dsimp only
    let accN := accBv * 10#64 + (bBv - 48#64)
    have haccNEq : accN.toNat = accBv.toNat * 10 + (b.toNat - 48) := by
      dsimp only [accN]; unfold dimacsBound at haccB
      have h1 : (accBv * 10#64).toNat = accBv.toNat * 10 := by
        simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
      have h2 : (bBv - 48#64).toNat = b.toNat - 48 := by
        rw [bv64_sub_toNat_eq (by change 48 ≤ bBv.toNat; omega), hbNat]; rfl
      rw [bv64_add_toNat_eq (by rw [h1, h2]; omega), h1, h2]
    refine wp_let_cmp_uge_imm_ret0 hret0 fun haccNLt => ?_
    have haccNB : accN.toNat < dimacsBound := by
      change accN.toNat < 0x10000000 at haccNLt; unfold dimacsBound; omega
    refine wp_let_add_imm_bv ?_; dsimp only; simp only [wp]
    refine ih (basePtr + BitVec.ofNat 64 k + 1#64, bBv, accN, ()) mem
      (by dsimp only; rw [ptr_add1_eq]; exact hmeas (k + 1) (by omega) (by omega))
      ⟨rfl, k + 1, by omega, by omega, ptr_add1_eq, haccNB, ?_⟩
    rw [hpEq, hdropK, parseDigitsAux_cons_digit hbDig (by rw [← haccNEq]; exact haccNB), ← haccNEq]
  · -- Loop exit: `k = bs.length`
    have hkEq : k = bs.length := by
      have hnot : ¬ k < bs.length := fun h =>
        absurd ((ptr_lt_iff_nat hfit hkLe).mpr h) (by bv_omega)
      omega
    subst hkEq
    refine wp_store_out2 houtMem fun m1 hm1 => ?_; simp only [wp]
    refine hQ 1#64 accBv (basePtr + BitVec.ofNat 64 bs.length) m1 (Or.inr rfl)
      (by framecalc using hm1) fun _ => ⟨accBv.toNat, bs.length, hik, Nat.le_refl _, haccB,
        by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq], rfl, ?_⟩
    rw [hpEq, List.drop_length, parseDigitsAux_nil]

/-! ## 5. `sc_lrat_parse_clause_wp` -/

private theorem decodeClCode_encode {v : Nat} {isNeg : BitVec 64}
    (hv : v < 2 ^ 63) (h01 : isNeg = 0#64 ∨ isNeg = 1#64) :
    decodeClCode ((BitVec.ofNat 64 v <<< (1 : Nat)) ||| isNeg) = (v, isNeg == 0#64) := by
  have hsh : (BitVec.ofNat 64 v <<< (1 : Nat)).toNat = 2 * v := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]; rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hor : ((BitVec.ofNat 64 v <<< (1 : Nat)) ||| isNeg).toNat = 2 * v + isNeg.toNat := by
    rw [BitVec.toNat_or, hsh]
    rcases h01 with rfl | rfl
    · simp
    · apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_or]
      cases k with
      | zero => simp [Nat.testBit_zero]
      | succ k' =>
        have h1 : (1 : Nat).testBit (k' + 1) = false := Nat.testBit_lt_two_pow (by
          calc (1 : Nat) < 2 ^ 1 := by decide
            _ ≤ 2 ^ (k' + 1) := Nat.pow_le_pow_right (by decide) (by omega))
        have h2 : (2 * v + 1).testBit (k' + 1) = (2 * v).testBit (k' + 1) := by
          simp only [Nat.testBit_succ]; congr 1; omega
        rw [show (1#64).toNat = 1 by decide, h1, h2, Bool.or_false]
  unfold decodeClCode
  rw [hor]
  rcases h01 with rfl | rfl
  · simp [Nat.shiftRight_eq_div_pow]
  · simp [Nat.shiftRight_eq_div_pow, show (1#64).toNat = 1 by decide]
    omega

private theorem list_take_set_snoc {α : Type} (xs : List α) (n : Nat) (x : α)
    (hn : n < xs.length) :
    (xs.set n x).take (n + 1) = xs.take n ++ [x] := by
  apply List.ext_getElem
  · simp [List.length_take]; omega
  · intro k hk1 hk2
    simp only [List.getElem_take, List.getElem_set]
    by_cases hkn : k = n
    · subst hkn
      simp only [↓reduceIte]
      rw [List.getElem_append_right
        (by rw [List.length_take_of_le (by omega)]; exact Nat.le_refl _)]
      simp [List.length_take_of_le (by omega : k ≤ xs.length)]
    · have hklt : k < n := by simp [List.length_take] at hk1; omega
      simp [Ne.symm hkn, List.getElem_append_left,
        List.length_take_of_le (by omega : n ≤ xs.length), hklt]

private theorem wp_store_cl_enc {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {clBuf nBv v isNeg : BitVec 64} {clWs : List (BitVec 64)} {R : Mem 64 → Prop}
    {k : Expr Val Cont [i64]}
    (hn : nBv.toNat < clWs.length) (hlen : clWs.length < 2 ^ 61)
    (hm : (array (t := i64) clBuf clWs ⋆ R) m)
    (hk : ∀ m', (array (t := i64) clBuf (clWs.set nBv.toNat ((v <<< (1 : Nat)) ||| isNeg)) ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (Arg.var nBv, Arg.imm 8, ())) fun o =>
      .let_ (Op.mk (.add i64) (Arg.var clBuf, Arg.var o.fst, ())) fun p =>
      .let_ (Op.mk (.shl i64) (Arg.var v, Arg.imm 1, ())) fun s =>
      .let_ (Op.mk (.or i64) (Arg.var s.fst, Arg.var isNeg, ())) fun enc =>
      .store (t := i64) (Arg.var enc.fst) (Arg.var p.fst) k) m := by
  sym =>
    fsteps_nogrp
    tactic =>
      have hdiv : (nBv * 8#64).toNat / 8 = nBv.toNat := by
        simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
      refine hk _ ?_; rw [hdiv] at *; framecalc

theorem sc_lrat_parse_clause_wp (Γ : Env)
    (hSkip : Γ.Has "sc_lrat_skip_ws_comments" scLratSkipWsCommentsSpec)
    (hNat : Γ.Has "sc_lrat_parse_nat" scLratParseNatSpec) :
    ∀ xs m Q X, scLratParseClauseSpec xs m Q X →
      Func.wp Γ sc_lrat_parse_clause_body xs m Q X := by
  rintro ⟨ptr0, endPtr, mvBv, clBuf, clCapBv, outPtr, ⟨⟩⟩ mem Q X
    ⟨basePtr, bs, i, clWs0, o0_0, o1_0, R, hm, hfit, hiLe, hptr0, hend, hcap, hcap61, hmv, hQ⟩
  subst hptr0; subst hend
  unfold Func.wp sc_lrat_parse_clause_body
  have hret0 : ∀ o0c o1c clWsC m', clWsC.length = clWs0.length →
      (bytes basePtr bs ⋆ array (t := i64) clBuf clWsC ⋆
        array (t := i64) outPtr [o0c, o1c] ⋆ R) m' → Q (0#64, ()) m' :=
    fun o0c o1c clWsC m' hL hm' => hQ 0#64 o0c o1c clWsC m' (Or.inl rfl) hL hm'
      (fun h => absurd h (by decide))
  dsimp only
  -- Loop `while (ptr < end)`
  refine wp_loop_inv (ts := [i64, i64])
    (fun (ptrBv, nBv, ()) ml =>
      ∃ (k : Nat) (clWsC : List (BitVec 64)) (o0c o1c : BitVec 64),
        i ≤ k ∧ k ≤ bs.length ∧ ptrBv = basePtr + BitVec.ofNat 64 k ∧
        nBv.toNat ≤ clWs0.length ∧ clWsC.length = clWs0.length ∧
        (bytes basePtr bs ⋆ array (t := i64) clBuf clWsC ⋆
          array (t := i64) outPtr [o0c, o1c] ⋆ R) ml ∧
        (∀ res,
          parseClauseAux (bs.length - k + 1) mvBv.toNat
            ((clWsC.take nBv.toNat).map decodeClCode).reverse (bs.drop k) = some res →
          parseClause mvBv.toNat (bs.drop i) = some res))
    (fun (ptrBv, _, ()) _ => (basePtr + BitVec.ofNat 64 bs.length).toNat - ptrBv.toNat)
    (by rintro J hJ; simp only [wp]
        refine hJ (basePtr + BitVec.ofNat 64 i, 0#64, ()) mem
          ⟨i, clWs0, o0_0, o1_0, Nat.le_refl _, hiLe, rfl, Nat.zero_le _, rfl, hm, fun res h => ?_⟩
        unfold parseClause; rw [List.length_drop]; exact h) ?_
  rintro J ⟨ptrBv, nBv, ⟨⟩⟩ ml ⟨k, clWsC, o0c, o1c, hik, hkLe, hptrEq, hnLe, hclL, hmL, hinv⟩ ih
  subst hptrEq
  try dsimp only [Blocks.get]
  have hret0L : Q (0#64, ()) ml := hret0 o0c o1c clWsC ml hclL hmL
  have hmeas : ∀ k', k < k' → k' ≤ bs.length →
      (basePtr + BitVec.ofNat 64 bs.length).toNat - (basePtr + BitVec.ofNat 64 k').toNat <
      (basePtr + BitVec.ofNat 64 bs.length).toNat - (basePtr + BitVec.ofNat 64 k).toNat := by
    intro k' hlt hle
    rw [bv64_add_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
        bv64_add_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
        bv64_add_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
        BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  refine wp_let_cmp_ult_split (fun hlt => ?_) (fun _ => by simp only [wp]; exact hret0L)
  have hbsL : (bytes basePtr bs ⋆ (array (t := i64) clBuf clWsC ⋆
      array (t := i64) outPtr [o0c, o1c] ⋆ R)) ml := by framecalc using hmL
  refine wp_lrat_skip_ws_at hSkip hbsL hfit hkLe rfl rfl fun k1 hk1Ge hk1Le hskip1 => ?_
  refine wp_let_cmp_uge_ret0 hret0L fun hlt1 => ?_
  have hk1Lt : k1 < bs.length := (ptr_lt_iff_nat hfit hk1Le).mp hlt1
  have hdrop1 : bs.drop k1 = bs.getD k1 0 :: bs.drop (k1 + 1) := by
    rw [List.drop_eq_getElem_cons hk1Lt, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hk1Lt, Option.getD_some]
  refine wp_load_u8_zext64 hk1Lt (by omega) hbsL ?_; dsimp only
  let b := bs.getD k1 0
  let bBv := BitVec.ofNat 64 b.toNat
  have hbNat : bBv.toNat = b.toNat := by
    dsimp only [bBv]; rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (lt_trans b.toNat_lt (by decide))
  -- Join point after `if (b == 45)`: `(ptr2, isNeg)`
  refine wp_join_grp2_bv
    (P := fun ptr2 isNeg m' => m' = ml ∧
      ((isNeg = 0#64 ∧ ptr2 = basePtr + BitVec.ofNat 64 k1 ∧ b ≠ 45) ∨
       (isNeg = 1#64 ∧ ptr2 = basePtr + BitVec.ofNat 64 (k1 + 1) ∧ b = 45)))
    (fun ptr2 isNeg m' ⟨hm', hcase⟩ => by
      subst m'
      let k2 := if isNeg = 0#64 then k1 else k1 + 1
      have hptr2 : ptr2 = basePtr + BitVec.ofNat 64 k2 := by
        rcases hcase with ⟨rfl, hp, _⟩ | ⟨rfl, hp, _⟩
        · simpa [k2] using hp
        · simpa [k2, show (1#64 = 0#64) ↔ False by decide] using hp
      have hk2Le : k2 ≤ bs.length := by
        rcases hcase with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> simp [k2] <;> omega
      have hmNat : (bytes basePtr bs ⋆ array (t := i64) outPtr [o0c, o1c] ⋆
          (array (t := i64) clBuf clWsC ⋆ R)) ml := by framecalc using hmL
      refine wp_lrat_parse_nat_at hNat hmNat hfit hk2Le hptr2 rfl
        fun rcN o0n o1n m1 h01N hm1 hnatOk => ?_
      have hm1' : (bytes basePtr bs ⋆ array (t := i64) clBuf clWsC ⋆
          array (t := i64) outPtr [o0n, o1n] ⋆ R) m1 := by framecalc using hm1
      refine wp_let_cmp_eq_imm_ret0 (hret0 o0n o1n clWsC m1 hclL hm1') fun hrcNNe => ?_
      obtain ⟨vNat, k3, hk3Gt, hk3Le, hvB, ho0n, ho1n, hparseN⟩ :=
        hnatOk (h01N.resolve_left hrcNNe)
      have hout1 : (array (t := i64) outPtr [o0n, o1n] ⋆
          (bytes basePtr bs ⋆ array (t := i64) clBuf clWsC ⋆ R)) m1 := by framecalc using hm1'
      refine wp_load_out2 hout1 ?_; dsimp only
      have hvToNat : o0n.toNat = vNat := by
        rw [ho0n, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold dimacsBound at hvB; omega)]
      -- Join point after `if (is_neg == 0 && v == 0)`
      refine wp_join_grp0_bv
        (P := fun m2 => m2 = m1 ∧ ¬ (isNeg = 0#64 ∧ vNat = 0))
        (fun m2 ⟨hm2, hnotZero⟩ => by
          subst m2
          have hret0_1 : Q (0#64, ()) m1 := hret0 o0n o1n clWsC m1 hclL hm1'
          refine wp_let_cmp_ult_imm_ret0 hret0_1 fun hvGe1 => ?_
          refine wp_let_cmp_ugt_ret0 hret0_1 fun hvLeMv => ?_
          refine wp_let_cmp_uge_ret0 hret0_1 fun hnLtCap => ?_
          change 1 ≤ o0n.toNat at hvGe1
          have hnLtCl : nBv.toNat < clWsC.length := by rw [hclL, ← hcap]; exact hnLtCap
          have hclM1 : (array (t := i64) clBuf clWsC ⋆
              (bytes basePtr bs ⋆ array (t := i64) outPtr [o0n, o1n] ⋆ R)) m1 := by
            framecalc using hm1'
          refine wp_store_cl_enc hnLtCl (by omega) hclM1 fun m2 hm2 => ?_
          refine wp_let_add_imm_bv ?_; dsimp only; simp only [wp]
          let code := (o0n <<< (1 : Nat)) ||| isNeg
          let clWsN := clWsC.set nBv.toNat code
          have hclNL : clWsN.length = clWs0.length := by simp [clWsN, hclL]
          have hn1 : (nBv + 1#64).toNat = nBv.toNat + 1 := bv64_toNat_add_one (by omega)
          have hk3GtK : k < k3 := by
            rcases hcase with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> simp [k2] at hk3Gt <;> omega
          refine ih (o1n, nBv + 1#64, ()) m2
            (by dsimp only; rw [ho1n]; exact hmeas k3 hk3GtK hk3Le)
            ⟨k3, clWsN, o0n, o1n, by omega, hk3Le, ho1n, by omega, hclNL,
              by framecalc using hm2, fun res hres => ?_⟩
          have hdec : decodeClCode code = (vNat, isNeg == 0#64) := by
            dsimp only [code]; rw [ho0n]
            exact decodeClCode_encode (by unfold dimacsBound at hvB; omega)
              (by rcases hcase with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;>
                    first | (left; rfl) | (right; rfl))
          have htake : ((clWsN.take (nBv + 1#64).toNat).map decodeClCode).reverse =
              (vNat, isNeg == 0#64) :: ((clWsC.take nBv.toNat).map decodeClCode).reverse := by
            rw [hn1, list_take_set_snoc clWsC nBv.toNat code hnLtCl, List.map_append,
              List.map_singleton, hdec, List.reverse_append, List.reverse_singleton,
              List.singleton_append]
          rw [htake] at hres
          have hres' := parseClauseAux_fuel_irrel (f2 := bs.length - k) (by omega) hres
          refine hinv res ?_
          rcases hcase with ⟨rfl, _, hbNe45⟩ | ⟨rfl, _, hbEq45⟩
          · have hstep := parseClauseAux_step_pos (fuel := bs.length - k) (mv := mvBv.toNat)
              (acc := ((clWsC.take nBv.toNat).map decodeClCode).reverse)
              (hsw := hskip1.symm.trans hdrop1) (hne := hbNe45)
              (hnat := by simpa [k2, hdrop1] using hparseN) (by omega) (by omega)
            rw [hstep]; exact hres'
          · have hstep := parseClauseAux_step_neg (fuel := bs.length - k) (mv := mvBv.toNat)
              (acc := ((clWsC.take nBv.toNat).map decodeClCode).reverse)
              (hsw := by rw [← hskip1, hdrop1]; change b :: _ = _; rw [hbEq45])
              (hnat := by simpa [k2, show (1#64 = 0#64) ↔ False by decide] using hparseN)
              (by omega) (by omega)
            rw [hstep]; simpa using hres') ?_
      rintro Jnz hJnz
      refine wp_let_cmp_eq_imm_split (fun his0 => ?_) (fun hisNe0 => by
        simp only [wp]; exact hJnz m1 ⟨rfl, fun ⟨h, _⟩ => hisNe0 h⟩)
      refine wp_let_cmp_eq_imm_split (fun hv0 => ?_) (fun hvNe0 => by
        simp only [wp]; exact hJnz m1 ⟨rfl, fun ⟨_, h⟩ => hvNe0 (by rw [ho0n, h]; rfl)⟩)
      have hvNat0 : vNat = 0 := by rw [← hvToNat, hv0]; rfl
      refine wp_store_out2 hout1 fun m2 hm2 => ?_; simp only [wp]
      refine hQ 1#64 nBv o1n clWsC m2 (Or.inr rfl) hclL (by framecalc using hm2) fun _ => ?_
      have hbNe45 : b ≠ 45 := by
        rcases hcase with ⟨_, _, hne⟩ | ⟨h1, _, _⟩
        · exact hne
        · rw [his0] at h1; cases h1
      have hk3GtI : i < k3 := by
        rcases hcase with ⟨_, _, _⟩ | ⟨h1, _, _⟩
        · simp [k2, his0] at hk3Gt; omega
        · rw [his0] at h1; cases h1
      have hstep := parseClauseAux_step_zero (fuel := bs.length - k) (mv := mvBv.toNat)
        (acc := ((clWsC.take nBv.toNat).map decodeClCode).reverse)
        (hsw := hskip1.symm.trans hdrop1) (hne := hbNe45)
        (hnat := by simpa [k2, his0, hvNat0, hdrop1] using hparseN)
      rw [List.reverse_reverse] at hstep
      exact ⟨nBv.toNat, k3, CNF.Clause.ofLiterals ((clWsC.take nBv.toNat).map decodeClCode),
        hk3GtI, hk3Le, by omega,
        by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq], ho1n, hinv _ hstep,
        by simp⟩) ?_
  rintro J2 hJ2
  refine wp_let_cmp_eq_imm_split (fun hb45 => ?_) (fun hbNe45 => ?_)
  · refine wp_let_add_imm_bv ?_; dsimp only; simp only [wp]
    have hbEq : b = 45 := UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by
      change b.toNat = 45; rw [← hbNat]; exact congrArg BitVec.toNat hb45))
    exact hJ2 (basePtr + BitVec.ofNat 64 k1 + 1#64) 1#64 ml ⟨rfl, Or.inr ⟨rfl, ptr_add1_eq, hbEq⟩⟩
  · simp only [wp]
    have hbNe : b ≠ 45 := fun h => hbNe45 (BitVec.eq_of_toNat_eq (by rw [hbNat, h]; rfl))
    exact hJ2 (basePtr + BitVec.ofNat 64 k1) 0#64 ml ⟨rfl, Or.inl ⟨rfl, rfl, hbNe⟩⟩

end

end LeanQbe.T.Examples.Sundance.Proofs.Check
