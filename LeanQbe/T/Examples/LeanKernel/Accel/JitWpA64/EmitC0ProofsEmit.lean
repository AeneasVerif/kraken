/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64.EmitC0
public import LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64.EmitC0Spec
public import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.ProofsBase
public import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.ProofsDecode
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# FrameCalc WP Proofs for the Mode-V Word Emitters (`JitWpA64.EmitC0ProofsEmit`)

Architecture-free (`0` ISA semantics imports, `framecalc.check true`, `<= std3`):
proves `jwa_put`, `jwa_bword`, `jwa_emit_stub` (37 instrs), `jwa_emit_prologue` (8 instrs),
`jwa_emit_binop`, `jwa_emit_mem`, `jwa_emit_call` (14 instrs), and `jwa_emit_instr` (zero
fuel prefix, zero-byte SFI/trap erasure) against `EmitC0Spec`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.CoreVM
open scoped LeanQbe.T.FC

public section

/-! ## 1. Pure Output-Buffer Lemmas -/

private theorem wpWordsLE_append (xs ys : List Nat) :
    wpWordsLE (xs ++ ys) = wpWordsLE xs ++ wpWordsLE ys := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [wpWordsLE, ih]

private theorem wpWordsLE_length (xs : List Nat) : (wpWordsLE xs).length = 4 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [wpWordsLE, wpWordLE, ih]; omega

private theorem setNat_append (P r : List Nat) (i v : Nat) :
    setNat (P ++ r) (P.length + i) v = P ++ setNat r i v := by
  induction P with
  | nil => simp
  | cons x rest ih =>
    rw [List.length_cons, show rest.length + 1 + i = (rest.length + i) + 1 by omega]
    simp [setNat, ih]

private theorem storeLE4_append (P r : List Nat) (w : Nat) (hr : 4 ≤ r.length) :
    storeLE (P ++ r) P.length w 4 = P ++ (wpWordLE w ++ r.drop 4) := by
  match r, hr with
  | a :: b :: c :: d :: r', _ =>
    simp only [storeLE]
    rw [show P.length = P.length + 0 from rfl, setNat_append,
      show P.length + 0 + 1 = P.length + 1 from rfl, setNat_append,
      show P.length + 1 + 1 = P.length + 2 from rfl, setNat_append,
      show P.length + 2 + 1 = P.length + 3 from rfl, setNat_append]
    simp [setNat, wpWordLE, Nat.div_div_eq_div_mul]

private theorem wpOutWords_put {outBs outBs' : List UInt8} {Xs : List Nat} {w : Nat}
    (hout : wpOutWords outBs Xs) (hcap : 4 * (Xs.length + 1) ≤ outBs.length)
    (hlen : outBs'.length = outBs.length)
    (hst : bytesToNats outBs' = storeLE (bytesToNats outBs) (4 * Xs.length) w 4) :
    wpOutWords outBs' (Xs ++ [w]) := by
  obtain ⟨_, htake⟩ := hout
  have hsplit : bytesToNats outBs =
      wpWordsLE Xs ++ (bytesToNats outBs).drop (4 * Xs.length) := by
    rw [← htake, List.take_append_drop]
  have hWl : (wpWordsLE Xs).length = 4 * Xs.length := wpWordsLE_length Xs
  have hdl : 4 ≤ ((bytesToNats outBs).drop (4 * Xs.length)).length := by
    simp [bytesToNats_length]; omega
  refine ⟨by simp; omega, ?_⟩
  generalize (bytesToNats outBs).drop (4 * Xs.length) = D at hsplit hdl
  rw [hst, hsplit, ← hWl, storeLE4_append _ _ _ hdl, wpWordsLE_append]
  simp only [List.length_append, List.length_singleton, wpWordsLE, List.append_nil]
  rw [show 4 * (Xs.length + 1) = (wpWordsLE Xs ++ wpWordLE w).length by
      simp [wpWordLE, hWl]; omega,
    ← List.append_assoc, List.take_left]

/-! ## 2. `jwa_put` & `jwa_bword` -/

theorem jwa_put_wp (Γ : Env) (hStore : Γ.Has "lqb0_store_le" lqb0StoreLeSpec) :
    ∀ xs m Q X, jwaPutSpec xs m Q X → Func.wp Γ jwa_put_body xs m Q X := by
  rintro ⟨outPtr, idx, w, ⟨⟩⟩ m Q X ⟨outBs, Xs, R, hout, hlen, hcap, hfit, hm, hQ⟩
  unfold Func.wp jwa_put_body
  c0_hfast_nogrp_nobound
  have hcap' : 4 * (Xs.length + 1) ≤ outBs.length := by simpa [hlen] using hcap
  have hidx : (idx * 4).toNat = 4 * Xs.length := by
    rw [hlen]; have := idx.isLt; bv_omega
  refine ⟨fun _ m' => wp Γ Q X (Expr.ret ()) m', X, ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
  refine hStore _ m _ X ⟨outBs, R, hfit, by decide, ?_, hm, fun outBs' m' hl hst hm' => ?_⟩
  · change (idx * 4).toNat + 4 ≤ outBs.length
    omega
  · change bytesToNats outBs' = storeLE (bytesToNats outBs) (idx * 4).toNat w.toNat 4 at hst
    rw [hidx] at hst
    c0_hfast_nogrp_nobound
    exact hQ outBs' m' hl (wpOutWords_put hout hcap' hl hst) hm'

theorem jwa_bword_wp (Γ : Env) :
    ∀ xs m Q X, jwaBwordSpec xs m Q X → Func.wp Γ jwa_bword_body xs m Q X := by
  rintro ⟨base, fr, to, ⟨⟩⟩ m Q X hQ
  unfold Func.wp jwa_bword_body
  c0_hfast_nogrp_nobound
  have heq : (to - fr) % 67108864 = BitVec.ofNat 64 (wpBDisp fr.toNat to.toNat) := by
    apply BitVec.eq_of_toNat_eq
    have h1 := fr.isLt
    have h2 := to.isLt
    rw [show (67108864 : BitVec 64) = BitVec.ofNat 64 67108864 from rfl]
    simp only [wpBDisp, BitVec.toNat_umod, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.reducePow,
      Nat.reduceMod]
    omega
  rw [heq]; exact hQ

/-! ## 3. Reusable `jwa_put` / `jwa_bword` Call Steps -/

private theorem toNat_lit64 (n : Nat) :
    (no_index (OfNat.ofNat n) : BitVec 64).toNat = n % 2 ^ 64 := rfl

private theorem toNat_ushiftRight_lit (w : BitVec 64) (n : Nat) :
    (w >>> (no_index (OfNat.ofNat n : Nat))).toNat = w.toNat / 2 ^ n := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl

private theorem nat_shiftRight_lit (a n : Nat) :
    a >>> (no_index (OfNat.ofNat n : Nat)) = a / 2 ^ n :=
  Nat.shiftRight_eq_div_pow a n

private theorem nat_shiftRight_fn (a b : Nat) : Nat.shiftRight a b = a / 2 ^ b :=
  Nat.shiftRight_eq_div_pow a b

local macro "bv_nat" : tactic => `(tactic| (
  (try simp only [Arg.val, List.length_append, List.length_singleton, List.length_cons,
    List.length_nil, BitVec.toNat_eq, ne_eq, BitVec.le_def, BitVec.lt_def, BitVec.toNat_add,
    BitVec.toNat_mul, BitVec.toNat_umod, BitVec.toNat_sub,
    toNat_ushiftRight_lit, nat_shiftRight_fn, nat_shiftRight_lit, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, toNat_lit64, wpBDisp, Nat.reducePow,
    Nat.reduceMod, Nat.reduceAdd, Nat.reduceMul] at *) <;>
  omega))

local macro "side_nat " hx:ident : tactic => `(tactic| (
  have := $hx
  (try dsimp only [Arg.val])
  (try simp only [Arg.val, List.length_append, List.length_singleton, List.length_cons,
      List.length_nil, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_umod, BitVec.toNat_sub,
      toNat_ushiftRight_lit, nat_shiftRight_fn, nat_shiftRight_lit, BitVec.toNat_ushiftRight,
      BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, toNat_lit64,
      Nat.reducePow, Nat.reduceMod, Nat.reduceAdd, Nat.reduceMul, true_or, or_true,
      true_implies] at this ⊢); omega))

private def WpOutSt (outPtr : BitVec 64) (L : Nat) (R : Mem 64 → Prop) (Xs : List Nat)
    (m : Mem 64) : Prop :=
  ∃ outBs : List UInt8, outBs.length = L ∧ wpOutWords outBs Xs ∧ (Eq (outBs.At outPtr) ⋆ R) m

private theorem wp_call_put {Γ : Env} (hPut : Γ.Has "jwa_put" jwaPutSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a1 a2 a3 : Arg Val i64} {k : Tup Val [] → Expr Val Cont rs}
    {outPtr : BitVec 64} {L : Nat} {R : Mem 64 → Prop} {Xs : List Nat}
    (hbuf : a1.val = outPtr) (hidx : a2.val.toNat = Xs.length)
    (hcap : 4 * (Xs.length + 1) ≤ L) (hfit : L ≤ 2 ^ 64) (hst : WpOutSt outPtr L R Xs m)
    (hk : ∀ m', WpOutSt outPtr L R (Xs ++ [a3.val.toNat]) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call "jwa_put" (as := [i64, i64, i64]) (bs := []) (a1, a2, a3, ()) k) m := by
  obtain ⟨outBs, hL, hout, hm⟩ := hst
  refine ⟨fun r m' => wp Γ Q X (k r) m', X, ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
  refine hPut (a1.val, a2.val, a3.val, ()) m _ X
    ⟨outBs, Xs, R, hout, hidx.symm, ?_, by omega, by rw [hbuf]; exact hm, ?_⟩
  · change 4 * (a2.val.toNat + 1) ≤ outBs.length
    omega
  · intro outBs' m' hl hout' hm'
    exact hk m' ⟨outBs', by omega, hout', by rw [← hbuf]; exact hm'⟩

private theorem wp_call_bword {Γ : Env} (hBword : Γ.Has "jwa_bword" jwaBwordSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a1 a2 a3 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a1.val + BitVec.ofNat 64 (wpBDisp a2.val.toNat a3.val.toNat), ())) m) :
    wp Γ Q X (.call "jwa_bword" (as := [i64, i64, i64]) (bs := [i64]) (a1, a2, a3, ()) k) m :=
  ⟨fun r m' => wp Γ Q X (k r) m', X, hBword (a1.val, a2.val, a3.val, ()) m _ X hk,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

private theorem outSt_of_emitPre {outPtr : BitVec 64} {cur : Nat} {chunk : List Nat}
    {m : Mem 64} {Q : Tup Val [] → Mem 64 → Prop} (h : wpEmitPre outPtr cur chunk m Q) :
    ∃ (L : Nat) (X0 : List Nat) (R : Mem 64 → Prop),
      X0.length = cur ∧ 4 * (cur + chunk.length) ≤ L ∧ L ≤ 2 ^ 64 ∧
      WpOutSt outPtr L R X0 m ∧
      ∀ m', WpOutSt outPtr L R (X0 ++ chunk) m' → Q () m' := by
  obtain ⟨outBs, X0, R, hout, hlen, hcap, hfit, hm, hQ⟩ := h
  exact ⟨outBs.length, X0, R, hlen, hcap, hfit, ⟨outBs, rfl, hout, hm⟩,
    fun m' ⟨bs', hl, ho, hm'⟩ => hQ bs' m' hl ho hm'⟩

private theorem emitPre_of_outSt {outPtr : BitVec 64} {L : Nat} {R : Mem 64 → Prop}
    {Xs : List Nat} {m : Mem 64} {cur : Nat} {chunk : List Nat}
    {Q : Tup Val [] → Mem 64 → Prop}
    (hst : WpOutSt outPtr L R Xs m) (hlen : Xs.length = cur)
    (hcap : 4 * (cur + chunk.length) ≤ L) (hfit : L ≤ 2 ^ 64)
    (hk : ∀ m', WpOutSt outPtr L R (Xs ++ chunk) m' → Q () m') :
    wpEmitPre outPtr cur chunk m Q := by
  obtain ⟨outBs, hL, hout, hm⟩ := hst
  exact ⟨outBs, Xs, R, hout, hlen, by omega, by omega, hm,
    fun bs' m' hl ho hm' => hk m' ⟨bs', by omega, ho, hm'⟩⟩

private theorem wp_call_emit3 {Γ : Env} {f : Sym} {S : Spec [i64, i64, i64] []}
    (hHas : Γ.Has f S) {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a1 a2 a3 : Arg Val i64} {k : Tup Val [] → Expr Val Cont rs}
    (h : S (a1.val, a2.val, a3.val, ()) m (fun r m' => wp Γ Q X (k r) m') X) :
    wp Γ Q X (.call f (as := [i64, i64, i64]) (bs := []) (a1, a2, a3, ()) k) m :=
  ⟨_, X, hHas _ m _ X h, fun _ _ h => h, fun _ _ _ _ h => h⟩

private theorem wp_call_emit4 {Γ : Env} {f : Sym} {S : Spec [i64, i64, i64, i64] []}
    (hHas : Γ.Has f S) {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a1 a2 a3 a4 : Arg Val i64} {k : Tup Val [] → Expr Val Cont rs}
    (h : S (a1.val, a2.val, a3.val, a4.val, ()) m (fun r m' => wp Γ Q X (k r) m') X) :
    wp Γ Q X (.call f (as := [i64, i64, i64, i64]) (bs := []) (a1, a2, a3, a4, ()) k) m :=
  ⟨_, X, hHas _ m _ X h, fun _ _ h => h, fun _ _ _ _ h => h⟩

set_option hygiene false in
local macro "emit_steps " hPut:ident hfit:ident hst:ident hx:ident : tactic => `(tactic|
  repeat' (first
    | (refine wp_call_put $hPut rfl (by side_nat $hx) (by side_nat $hx) $hfit $hst fun _ $hst => ?_
       try c0_hfast_nogrp_nobound
       try subst_vars
       try (exfalso; revert hc; decide))
    | (refine wp_call_bword (by assumption) ?_
       try c0_hfast_nogrp_nobound
       try subst_vars
       try (exfalso; revert hc; decide))
    | (refine wp_join_group _ (fun _ _ _ h => h) (fun _ hJ => ?_)
       try c0_hfast_nogrp_nobound
       try subst_vars
       try (exfalso; revert hc; decide))
    | (refine hJ _ _ ?_
       clear hJ
       try c0_hfast_nogrp_nobound
       try subst_vars
       try (exfalso; revert hc; decide))))

set_option hygiene false in
local macro "fin_words " hQ:ident hst:ident : tactic => `(tactic| (
  refine $hQ _ (cast (congrArg (fun Y => WpOutSt _ _ _ Y _) ?_) $hst)
  simp only [wpRefInstrWords, wpRefBinopWords, wpRefMemWords,
    wpRefCallWords, wpRefPrologueWords, wpLdrX9, wpLdrX10, wpStrX9, wpAluWord, wpCsetWord,
    decodeInstr0, u32Mod,
    List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
    List.append_cancel_left_eq]
  (try simp only [BitVec.toNat_eq, toNat_lit64, Nat.reducePow, Nat.reduceMod,
    not_true_eq_false] at *)
  (try simp only [← hop])
  (try simp only [*, -hop, -$hQ, Nat.reduceEqDiff, ↓reduceIte, true_or, or_true, false_or,
    or_false, List.append_nil, List.cons.injEq, and_true])
  (try simp only [List.append_nil, List.cons.injEq, and_true])
  all_goals (repeat' apply And.intro)
  all_goals first | rfl | bv_nat))

private theorem wpRefBinopWords_length (ins : Instr0) :
    (wpRefBinopWords ins).length =
      if ins.op = 7 ∨ ins.op = 14 ∨ ins.op = 15 ∨ ins.op = 16 then 5 else 4 := by
  unfold wpRefBinopWords
  by_cases h7 : ins.op = 7
  · simp [h7]
  · by_cases h : ins.op = 14 ∨ ins.op = 15 ∨ ins.op = 16
    · simp [h7, h]
    · have h' : ¬ (ins.op = 7 ∨ ins.op = 14 ∨ ins.op = 15 ∨ ins.op = 16) := by omega
      simp only [h7, h, ite_false]; rfl

private theorem wpRefMemWords_length (ins : Instr0) : (wpRefMemWords ins).length = 4 := by
  unfold wpRefMemWords; split <;> rfl

/-! ## 4. Emitters -/

private def WpOutStRev (outPtr : BitVec 64) (L : Nat) (R : Mem 64 → Prop)
    (X0 rev : List Nat) (n : Nat) (m : Mem 64) : Prop :=
  WpOutSt outPtr L R (X0 ++ rev.reverse) m ∧ (X0 ++ rev.reverse).length = n

private theorem wp_call_put_rev {Γ : Env} (hPut : Γ.Has "jwa_put" jwaPutSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a1 a2 a3 : Arg Val i64} {k : Tup Val [] → Expr Val Cont rs}
    {outPtr : BitVec 64} {L n : Nat} {R : Mem 64 → Prop} {X0 rev : List Nat}
    (hbuf : a1.val = outPtr) (hidx : a2.val.toNat = n)
    (hcap : 4 * (n + 1) ≤ L) (hfit : L ≤ 2 ^ 64)
    (hst : WpOutStRev outPtr L R X0 rev n m)
    (hk : ∀ m', WpOutStRev outPtr L R X0 (a3.val.toNat :: rev) (n + 1) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call "jwa_put" (as := [i64, i64, i64]) (bs := []) (a1, a2, a3, ()) k) m := by
  refine wp_call_put hPut hbuf (by rw [hst.2, hidx]) (by rw [hst.2]; exact hcap) hfit hst.1
    fun m' hm' => hk m' ?_
  have heq : (X0 ++ rev.reverse) ++ [a3.val.toNat] = X0 ++ (a3.val.toNat :: rev).reverse := by
    simp [List.reverse_cons, List.append_assoc]
  exact ⟨heq ▸ hm', by rw [← heq, List.length_append, List.length_singleton, hst.2]⟩

theorem jwa_emit_stub_wp (Γ : Env) (hPut : Γ.Has "jwa_put" jwaPutSpec) :
    ∀ xs m Q X, jwaEmitStubSpec xs m Q X → Func.wp Γ jwa_emit_stub_body xs m Q X := by
  rintro ⟨outPtr, outLen, ⟨⟩⟩ m Q X hpre
  obtain ⟨L, X0, R, hlen, hcap, hfit, hst0, hQ⟩ := outSt_of_emitPre hpre
  have hst : WpOutStRev outPtr L R X0 [] 0 m := ⟨by simpa using hst0, by simpa using hlen⟩
  clear hst0 hlen
  unfold Func.wp jwa_emit_stub_body
  c0_hfast_nogrp_nobound
  simp only [wpRefStubWords, List.length_cons, List.length_nil] at hcap
  repeat
    refine wp_call_put_rev hPut rfl (by decide) (by omega) hfit hst fun m hst => ?_
    c0_hfast_nogrp_nobound
  refine hQ _ (cast (congrArg (fun Y => WpOutSt outPtr L R Y _) ?_) hst.1)
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, wpRefStubWords, List.append_cancel_left_eq, List.cons.injEq, Arg.val,
    and_true]
  repeat' constructor
  all_goals first | rfl | (have := outLen.isLt; bv_nat)

theorem jwa_emit_prologue_wp (Γ : Env) (hPut : Γ.Has "jwa_put" jwaPutSpec) :
    ∀ xs m Q X, jwaEmitPrologueSpec xs m Q X → Func.wp Γ jwa_emit_prologue_body xs m Q X := by
  rintro ⟨outPtr, cur, na, nr, ⟨⟩⟩ m Q X ⟨hna, hnr, hpre⟩
  obtain ⟨L, X0, R, hlen, hcap, hfit, hst, hQ⟩ := outSt_of_emitPre hpre
  simp only [wpRefPrologueWords, List.length_cons, List.length_nil] at hcap
  have := cur.isLt
  unfold Func.wp jwa_emit_prologue_body
  c0_hfast_nogrp_nobound
  emit_steps hPut hfit hst hlen
  all_goals fin_words hQ hst

theorem jwa_emit_binop_wp (Γ : Env) (hPut : Γ.Has "jwa_put" jwaPutSpec) :
    ∀ xs m Q X, jwaEmitBinopSpec xs m Q X → Func.wp Γ jwa_emit_binop_body xs m Q X := by
  rintro ⟨outPtr, cur, w, ⟨⟩⟩ m Q X hpre
  obtain ⟨L, X0, R, hlen, hcap, hfit, hst, hQ⟩ := outSt_of_emitPre hpre
  rw [wpRefBinopWords_length] at hcap
  have hc4 : 4 * (cur.toNat + 4) ≤ L := by split at hcap <;> omega
  have hc5 : w.toNat % 256 = 7 ∨ w.toNat % 256 = 14 ∨ w.toNat % 256 = 15 ∨
      w.toNat % 256 = 16 → 4 * (cur.toNat + 5) ≤ L := by
    intro hop
    have hop' : (decodeInstr0 w.toNat).op = 7 ∨ (decodeInstr0 w.toNat).op = 14 ∨
        (decodeInstr0 w.toNat).op = 15 ∨ (decodeInstr0 w.toNat).op = 16 := hop
    simp only [hop', ite_true] at hcap; omega
  clear hcap
  have := cur.isLt
  have := w.isLt
  unfold Func.wp jwa_emit_binop_body
  c0_hfast_nogrp_nobound
  generalize hop' : w % 256 = op at *
  have hop : op.toNat = w.toNat % 256 := by
    subst hop'; simp only [BitVec.toNat_umod, toNat_lit64, Nat.reducePow, Nat.reduceMod]
  clear hop'
  have hc5' : op.toNat = 7 ∨ op.toNat = 14 ∨ op.toNat = 15 ∨ op.toNat = 16 →
      4 * (cur.toNat + 5) ≤ L := by
    intro h; apply hc5; omega
  emit_steps hPut hfit hst hc5'
  all_goals fin_words hQ hst

theorem jwa_emit_mem_wp (Γ : Env) (hPut : Γ.Has "jwa_put" jwaPutSpec) :
    ∀ xs m Q X, jwaEmitMemSpec xs m Q X → Func.wp Γ jwa_emit_mem_body xs m Q X := by
  rintro ⟨outPtr, cur, w, ⟨⟩⟩ m Q X hpre
  obtain ⟨L, X0, R, hlen, hcap, hfit, hst, hQ⟩ := outSt_of_emitPre hpre
  rw [wpRefMemWords_length] at hcap
  have := cur.isLt
  have := w.isLt
  unfold Func.wp jwa_emit_mem_body
  c0_hfast_nogrp_nobound
  generalize hop' : w % 256 = op at *
  have hop : op.toNat = w.toNat % 256 := by
    subst hop'; simp only [BitVec.toNat_umod, toNat_lit64, Nat.reducePow, Nat.reduceMod]
  clear hop'
  emit_steps hPut hfit hst hlen
  all_goals fin_words hQ hst

theorem jwa_emit_call_wp (Γ : Env) (hPut : Γ.Has "jwa_put" jwaPutSpec)
    (hBword : Γ.Has "jwa_bword" jwaBwordSpec) :
    ∀ xs m Q X, jwaEmitCallSpec xs m Q X → Func.wp Γ jwa_emit_call_body xs m Q X := by
  rintro ⟨outPtr, cur, w, tgt, ⟨⟩⟩ m Q X hpre
  obtain ⟨L, X0, R, hlen, hcap, hfit, hst, hQ⟩ := outSt_of_emitPre hpre
  simp only [wpRefCallWords, List.length_cons, List.length_nil] at hcap
  have := cur.isLt
  have := w.isLt
  have := tgt.isLt
  unfold Func.wp jwa_emit_call_body
  c0_hfast_nogrp_nobound
  emit_steps hPut hfit hst hlen
  all_goals fin_words hQ hst

private theorem wpRefInstrWords_binop {cur tgt : Nat} {ins : Instr0}
    (h : 3 ≤ ins.op ∧ ins.op ≤ 16) : wpRefInstrWords cur tgt ins = wpRefBinopWords ins := by
  unfold wpRefInstrWords
  simp only [show ins.op ≠ 0 by omega, show ins.op ≠ 1 by omega, show ins.op ≠ 2 by omega,
    show ins.op ≤ 16 by omega, ↓reduceIte]

private theorem wpRefInstrWords_mem {cur tgt : Nat} {ins : Instr0}
    (h : 17 ≤ ins.op ∧ ins.op ≤ 22) : wpRefInstrWords cur tgt ins = wpRefMemWords ins := by
  unfold wpRefInstrWords
  simp only [show ins.op ≠ 0 by omega, show ins.op ≠ 1 by omega, show ins.op ≠ 2 by omega,
    show ¬ ins.op ≤ 16 by omega, show ins.op ≤ 22 by omega, ↓reduceIte]

private theorem wpRefInstrWords_call {cur tgt : Nat} {ins : Instr0}
    (h : ins.op = 25) : wpRefInstrWords cur tgt ins = wpRefCallWords cur tgt ins := by
  unfold wpRefInstrWords
  simp only [h]; rfl

private theorem wpRefInstrWords_erased {cur tgt : Nat} {ins : Instr0}
    (h : 27 ≤ ins.op) : wpRefInstrWords cur tgt ins = [] := by
  unfold wpRefInstrWords
  simp only [show ins.op ≠ 0 by omega, show ins.op ≠ 1 by omega, show ins.op ≠ 2 by omega,
    show ¬ ins.op ≤ 16 by omega, show ¬ ins.op ≤ 22 by omega, show ins.op ≠ 23 by omega,
    show ins.op ≠ 24 by omega, show ins.op ≠ 25 by omega, show ins.op ≠ 26 by omega, ↓reduceIte]

local macro "op_facts" : tactic => `(tactic| (
  (try simp only [decodeInstr0, BitVec.le_def, BitVec.lt_def, BitVec.toNat_eq, ne_eq,
    toNat_lit64, Nat.reducePow, Nat.reduceMod, not_true_eq_false] at *) <;> omega))

set_option hygiene false in
local macro "callee3 " hHas:ident lem:ident : tactic => `(tactic| (
  have e := @$lem cur.toNat tgt.toNat (decodeInstr0 w.toNat) (by op_facts)
  rw [e] at hcap hQ
  refine wp_call_emit3 $hHas ?_
  dsimp only [jwaEmitBinopSpec, jwaEmitMemSpec, Arg.val]
  refine emitPre_of_outSt hst hlen hcap hfit fun _ hst => ?_
  c0_hfast_nogrp_nobound
  emit_steps hPut hfit hst hlen
  all_goals exact hQ _ hst))

theorem jwa_emit_instr_wp (Γ : Env) (hPut : Γ.Has "jwa_put" jwaPutSpec)
    (hBword : Γ.Has "jwa_bword" jwaBwordSpec)
    (hBinop : Γ.Has "jwa_emit_binop" jwaEmitBinopSpec)
    (hMem : Γ.Has "jwa_emit_mem" jwaEmitMemSpec)
    (hCall : Γ.Has "jwa_emit_call" jwaEmitCallSpec) :
    ∀ xs m Q X, jwaEmitInstrSpec xs m Q X → Func.wp Γ jwa_emit_instr_body xs m Q X := by
  rintro ⟨outPtr, cur, w, tgt, ⟨⟩⟩ m Q X hpre
  obtain ⟨L, X0, R, hlen, hcap, hfit, hst, hQ⟩ := outSt_of_emitPre hpre
  have hx : ((decodeInstr0 w.toNat).op = 0 → 4 * (cur.toNat + 3) ≤ L) ∧
      ((decodeInstr0 w.toNat).op = 1 → 4 * (cur.toNat + 4) ≤ L) ∧
      ((decodeInstr0 w.toNat).op = 2 → 4 * (cur.toNat + 2) ≤ L) ∧
      ((decodeInstr0 w.toNat).op = 23 → 4 * (cur.toNat + 1) ≤ L) ∧
      ((decodeInstr0 w.toNat).op = 24 → 4 * (cur.toNat + 3) ≤ L) ∧
      ((decodeInstr0 w.toNat).op = 26 → 4 * (cur.toNat + 3) ≤ L) := by
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    all_goals (simp only [wpRefInstrWords, h] at hcap; simp at hcap; omega)
  simp only [decodeInstr0] at hx
  have := cur.isLt
  have := w.isLt
  have := tgt.isLt
  unfold Func.wp jwa_emit_instr_body
  c0_hfast_nogrp_nobound
  generalize hop' : w % 256 = op at *
  have hop : op.toNat = w.toNat % 256 := by
    subst hop'; simp only [BitVec.toNat_umod, toNat_lit64, Nat.reducePow, Nat.reduceMod]
  clear hop'
  have hx' : (op.toNat = 0 → 4 * (cur.toNat + 3) ≤ L) ∧
      (op.toNat = 1 → 4 * (cur.toNat + 4) ≤ L) ∧
      (op.toNat = 2 → 4 * (cur.toNat + 2) ≤ L) ∧
      (op.toNat = 23 → 4 * (cur.toNat + 1) ≤ L) ∧
      (op.toNat = 24 → 4 * (cur.toNat + 3) ≤ L) ∧
      (op.toNat = 26 → 4 * (cur.toNat + 3) ≤ L) := by
    rw [hop]; exact hx
  emit_steps hPut hfit hst hx'
  all_goals first
    | fin_words hQ hst
    | (have e := @wpRefInstrWords_erased cur.toNat tgt.toNat (decodeInstr0 w.toNat) (by op_facts)
       rw [e, List.append_nil] at hQ
       exact hQ _ hst)
    | callee3 hBinop wpRefInstrWords_binop
    | callee3 hMem wpRefInstrWords_mem
    | (have e := @wpRefInstrWords_call cur.toNat tgt.toNat (decodeInstr0 w.toNat) (by op_facts)
       rw [e] at hcap hQ
       refine wp_call_emit4 hCall ?_
       dsimp only [jwaEmitCallSpec, Arg.val]
       refine emitPre_of_outSt hst hlen hcap hfit fun _ hst => ?_
       c0_hfast_nogrp_nobound
       emit_steps hPut hfit hst hlen
       all_goals exact hQ _ hst)

end

end LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64
