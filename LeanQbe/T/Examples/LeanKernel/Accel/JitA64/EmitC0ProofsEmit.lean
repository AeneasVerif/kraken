/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.JitA64.EmitC0
public import LeanQbe.T.Examples.LeanKernel.Accel.JitA64.EmitC0Spec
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
# FrameCalc WP Proofs for the Instruction-Word Emitters (`JitA64.EmitC0ProofsEmit`)

Architecture-free (`0` ISA reasoning, `framecalc.check true`): the emitters `jea_put`,
`jea_bword`, `jea_emit_stub`, `jea_emit_prologue`, `jea_emit_binop`, `jea_emit_mem`,
`jea_emit_call`, `jea_emit_check`, and `jea_emit_instr` are proved against the pure `Nat`
word formulas of `EmitC0Spec` (`refStubWords`, `refInstrWords`, ...).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitA64

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.CoreVM
open scoped LeanQbe.T.FC

public section

/-! ## 1. Pure Output-Buffer Lemmas -/

private theorem wordsLE_append (xs ys : List Nat) :
    wordsLE (xs ++ ys) = wordsLE xs ++ wordsLE ys := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [wordsLE, ih]

private theorem wordsLE_length (xs : List Nat) : (wordsLE xs).length = 4 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [wordsLE, wordLE, ih]; omega

private theorem setNat_append (P r : List Nat) (i v : Nat) :
    setNat (P ++ r) (P.length + i) v = P ++ setNat r i v := by
  induction P with
  | nil => simp
  | cons x rest ih =>
    rw [List.length_cons, show rest.length + 1 + i = (rest.length + i) + 1 by omega]
    simp [setNat, ih]

private theorem storeLE4_append (P r : List Nat) (w : Nat) (hr : 4 ≤ r.length) :
    storeLE (P ++ r) P.length w 4 = P ++ (wordLE w ++ r.drop 4) := by
  match r, hr with
  | a :: b :: c :: d :: r', _ =>
    simp only [storeLE]
    rw [show P.length = P.length + 0 from rfl, setNat_append,
      show P.length + 0 + 1 = P.length + 1 from rfl, setNat_append,
      show P.length + 1 + 1 = P.length + 2 from rfl, setNat_append,
      show P.length + 2 + 1 = P.length + 3 from rfl, setNat_append]
    simp [setNat, wordLE, Nat.div_div_eq_div_mul]

private theorem outWords_put {outBs outBs' : List UInt8} {Xs : List Nat} {w : Nat}
    (hout : OutWords outBs Xs) (hcap : 4 * (Xs.length + 1) ≤ outBs.length)
    (hlen : outBs'.length = outBs.length)
    (hst : bytesToNats outBs' = storeLE (bytesToNats outBs) (4 * Xs.length) w 4) :
    OutWords outBs' (Xs ++ [w]) := by
  obtain ⟨_, htake⟩ := hout
  have hsplit : bytesToNats outBs =
      wordsLE Xs ++ (bytesToNats outBs).drop (4 * Xs.length) := by
    rw [← htake, List.take_append_drop]
  have hWl : (wordsLE Xs).length = 4 * Xs.length := wordsLE_length Xs
  have hdl : 4 ≤ ((bytesToNats outBs).drop (4 * Xs.length)).length := by
    simp [bytesToNats_length]; omega
  refine ⟨by simp; omega, ?_⟩
  generalize (bytesToNats outBs).drop (4 * Xs.length) = D at hsplit hdl
  rw [hst, hsplit, ← hWl, storeLE4_append _ _ _ hdl, wordsLE_append]
  simp only [List.length_append, List.length_singleton, wordsLE, List.append_nil]
  rw [show 4 * (Xs.length + 1) = (wordsLE Xs ++ wordLE w).length by
      simp [wordLE, hWl]; omega,
    ← List.append_assoc, List.take_left]

/-! ## 2. `jea_put` \& `jea_bword` -/

theorem jea_put_wp (Γ : Env) (hStore : Γ.Has "lqb0_store_le" lqb0StoreLeSpec) :
    ∀ xs m Q X, jeaPutSpec xs m Q X → Func.wp Γ jea_put_body xs m Q X := by
  rintro ⟨outPtr, idx, w, ⟨⟩⟩ m Q X ⟨outBs, Xs, R, hout, hlen, hcap, hfit, hm, hQ⟩
  unfold Func.wp jea_put_body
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
    exact hQ outBs' m' hl (outWords_put hout hcap' hl hst) hm'

theorem jea_bword_wp (Γ : Env) :
    ∀ xs m Q X, jeaBwordSpec xs m Q X → Func.wp Γ jea_bword_body xs m Q X := by
  rintro ⟨base, fr, to, ⟨⟩⟩ m Q X hQ
  unfold Func.wp jea_bword_body
  c0_hfast_nogrp_nobound
  have heq : (to - fr) % 67108864 = BitVec.ofNat 64 (bDisp fr.toNat to.toNat) := by
    apply BitVec.eq_of_toNat_eq
    have h1 := fr.isLt
    have h2 := to.isLt
    rw [show (67108864 : BitVec 64) = BitVec.ofNat 64 67108864 from rfl]
    simp only [bDisp, BitVec.toNat_umod, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.reducePow,
      Nat.reduceMod]
    omega
  rw [heq]; exact hQ

/-! ## 3. Reusable `jea_put` / `jea_bword` Call Steps -/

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

/-- Normalizes `BitVec 64` word arithmetic to `Nat` for `omega`. -/
macro "bv_nat" : tactic => `(tactic| (
  (try simp only [Arg.val, List.length_append, List.length_singleton, List.length_cons,
    List.length_nil, BitVec.toNat_eq, ne_eq, BitVec.le_def, BitVec.lt_def, BitVec.toNat_add,
    BitVec.toNat_mul, BitVec.toNat_umod, BitVec.toNat_sub,
    toNat_ushiftRight_lit, nat_shiftRight_fn, nat_shiftRight_lit, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, toNat_lit64, bDisp, Nat.reducePow,
    Nat.reduceMod, Nat.reduceAdd, Nat.reduceMul] at *) <;>
  omega))

/-- Cheap goal-only arithmetic first; fall back to `bv_nat` (which needs branch facts). -/
macro "side_nat " hx:ident : tactic => `(tactic| (
  have := $hx
  (try dsimp only [Arg.val])
  (try simp only [Arg.val, List.length_append, List.length_singleton, List.length_cons,
      List.length_nil, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_umod, BitVec.toNat_sub,
      toNat_ushiftRight_lit, nat_shiftRight_fn, nat_shiftRight_lit, BitVec.toNat_ushiftRight,
      BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, toNat_lit64,
      Nat.reducePow, Nat.reduceMod, Nat.reduceAdd, Nat.reduceMul, true_or, or_true,
      true_implies] at this ⊢); omega))

/-- Emitted-prefix state: the output buffer (of fixed length `L`) holds the words `Xs`. -/
private def OutSt (outPtr : BitVec 64) (L : Nat) (R : Mem 64 → Prop) (Xs : List Nat)
    (m : Mem 64) : Prop :=
  ∃ outBs : List UInt8, outBs.length = L ∧ OutWords outBs Xs ∧ (Eq (outBs.At outPtr) ⋆ R) m

/-- Direct `wp`-level elimination of one `jea_put` call: appends one word to the prefix. -/
private theorem wp_call_put {Γ : Env} (hPut : Γ.Has "jea_put" jeaPutSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a1 a2 a3 : Arg Val i64} {k : Tup Val [] → Expr Val Cont rs}
    {outPtr : BitVec 64} {L : Nat} {R : Mem 64 → Prop} {Xs : List Nat}
    (hbuf : a1.val = outPtr) (hidx : a2.val.toNat = Xs.length)
    (hcap : 4 * (Xs.length + 1) ≤ L) (hfit : L ≤ 2 ^ 64) (hst : OutSt outPtr L R Xs m)
    (hk : ∀ m', OutSt outPtr L R (Xs ++ [a3.val.toNat]) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call "jea_put" (as := [i64, i64, i64]) (bs := []) (a1, a2, a3, ()) k) m := by
  obtain ⟨outBs, hL, hout, hm⟩ := hst
  refine ⟨fun r m' => wp Γ Q X (k r) m', X, ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
  refine hPut (a1.val, a2.val, a3.val, ()) m _ X
    ⟨outBs, Xs, R, hout, hidx.symm, ?_, by omega, by rw [hbuf]; exact hm, ?_⟩
  · change 4 * (a2.val.toNat + 1) ≤ outBs.length
    omega
  · intro outBs' m' hl hout' hm'
    exact hk m' ⟨outBs', by omega, hout', by rw [← hbuf]; exact hm'⟩

/-- Direct `wp`-level elimination of one `jea_bword` call. -/
private theorem wp_call_bword {Γ : Env} (hBword : Γ.Has "jea_bword" jeaBwordSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a1 a2 a3 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a1.val + BitVec.ofNat 64 (bDisp a2.val.toNat a3.val.toNat), ())) m) :
    wp Γ Q X (.call "jea_bword" (as := [i64, i64, i64]) (bs := [i64]) (a1, a2, a3, ()) k) m :=
  ⟨fun r m' => wp Γ Q X (k r) m', X, hBword (a1.val, a2.val, a3.val, ()) m _ X hk,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

private theorem outSt_of_emitPre {outPtr : BitVec 64} {cur : Nat} {chunk : List Nat}
    {m : Mem 64} {Q : Tup Val [] → Mem 64 → Prop} (h : EmitPre outPtr cur chunk m Q) :
    ∃ (L : Nat) (X0 : List Nat) (R : Mem 64 → Prop),
      X0.length = cur ∧ 4 * (cur + chunk.length) ≤ L ∧ L ≤ 2 ^ 64 ∧
      OutSt outPtr L R X0 m ∧
      ∀ m', OutSt outPtr L R (X0 ++ chunk) m' → Q () m' := by
  obtain ⟨outBs, X0, R, hout, hlen, hcap, hfit, hm, hQ⟩ := h
  exact ⟨outBs.length, X0, R, hlen, hcap, hfit, ⟨outBs, rfl, hout, hm⟩,
    fun m' ⟨bs', hl, ho, hm'⟩ => hQ bs' m' hl ho hm'⟩

private theorem emitPre_of_outSt {outPtr : BitVec 64} {L : Nat} {R : Mem 64 → Prop}
    {Xs : List Nat} {m : Mem 64} {cur : Nat} {chunk : List Nat}
    {Q : Tup Val [] → Mem 64 → Prop}
    (hst : OutSt outPtr L R Xs m) (hlen : Xs.length = cur)
    (hcap : 4 * (cur + chunk.length) ≤ L) (hfit : L ≤ 2 ^ 64)
    (hk : ∀ m', OutSt outPtr L R (Xs ++ chunk) m' → Q () m') :
    EmitPre outPtr cur chunk m Q := by
  obtain ⟨outBs, hL, hout, hm⟩ := hst
  exact ⟨outBs, Xs, R, hout, hlen, by omega, by omega, hm,
    fun bs' m' hl ho hm' => hk m' ⟨bs', by omega, ho, hm'⟩⟩

/-- Direct `wp`-level elimination of a 3-argument emitter call. -/
private theorem wp_call_emit3 {Γ : Env} {f : Sym} {S : Spec [i64, i64, i64] []}
    (hHas : Γ.Has f S) {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a1 a2 a3 : Arg Val i64} {k : Tup Val [] → Expr Val Cont rs}
    (h : S (a1.val, a2.val, a3.val, ()) m (fun r m' => wp Γ Q X (k r) m') X) :
    wp Γ Q X (.call f (as := [i64, i64, i64]) (bs := []) (a1, a2, a3, ()) k) m :=
  ⟨_, X, hHas _ m _ X h, fun _ _ h => h, fun _ _ _ _ h => h⟩

/-- Direct `wp`-level elimination of a 4-argument emitter call. -/
private theorem wp_call_emit4 {Γ : Env} {f : Sym} {S : Spec [i64, i64, i64, i64] []}
    (hHas : Γ.Has f S) {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a1 a2 a3 a4 : Arg Val i64} {k : Tup Val [] → Expr Val Cont rs}
    (h : S (a1.val, a2.val, a3.val, a4.val, ()) m (fun r m' => wp Γ Q X (k r) m') X) :
    wp Γ Q X (.call f (as := [i64, i64, i64, i64]) (bs := []) (a1, a2, a3, a4, ()) k) m :=
  ⟨_, X, hHas _ m _ X h, fun _ _ h => h, fun _ _ _ _ h => h⟩

set_option hygiene false in
/-- Consume every `jea_put` / `jea_bword` call of a straight-line (or branching) emitter. -/
macro "emit_steps " hPut:ident hfit:ident hst:ident hx:ident : tactic => `(tactic|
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
/-- Close the final `OutSt` prefix goal against the reference word list. -/
macro "fin_words " hQ:ident hst:ident : tactic => `(tactic| (
  refine $hQ _ (cast (congrArg (fun Y => OutSt _ _ _ Y _) ?_) $hst)
  simp only [refInstrWords, refFuelPrefixWords, refInstrBodyWords, refBinopWords, refMemWords,
    refCallWords, refCheckWords, refPrologueWords, wLdrX9, wLdrX10, wStrX9, aluWord, csetWord,
    decodeInstr0, u32Mod, jitTrapIdx, jitOofIdx, jitFuelPrefixLen,
    List.append_assoc, List.cons_append, List.nil_append, List.append_cancel_left_eq]
  (try simp only [BitVec.toNat_eq, toNat_lit64, Nat.reducePow, Nat.reduceMod,
    not_true_eq_false] at *)
  (try simp only [← hop])
  (try simp only [*, -hop, -$hQ, Nat.reduceEqDiff, ↓reduceIte, true_or, or_true, false_or,
    or_false, List.cons.injEq, and_true])
  (try simp only [List.cons.injEq, and_true])
  all_goals (repeat' apply And.intro)
  all_goals bv_nat))

private theorem refBinopWords_length (ins : Instr0) :
    (refBinopWords ins).length =
      if ins.op = 7 ∨ ins.op = 14 ∨ ins.op = 15 ∨ ins.op = 16 then 5 else 4 := by
  unfold refBinopWords
  by_cases h7 : ins.op = 7
  · simp [h7]
  · by_cases h : ins.op = 14 ∨ ins.op = 15 ∨ ins.op = 16
    · simp [h7, h]
    · have h' : ¬ (ins.op = 7 ∨ ins.op = 14 ∨ ins.op = 15 ∨ ins.op = 16) := by omega
      simp only [h7, h, ite_false]; rfl

/-! ## 4. Emitters -/

private def OutStRev (outPtr : BitVec 64) (L : Nat) (R : Mem 64 → Prop)
    (X0 rev : List Nat) (n : Nat) (m : Mem 64) : Prop :=
  OutSt outPtr L R (X0 ++ rev.reverse) m ∧ (X0 ++ rev.reverse).length = n

private theorem wp_call_put_rev {Γ : Env} (hPut : Γ.Has "jea_put" jeaPutSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a1 a2 a3 : Arg Val i64} {k : Tup Val [] → Expr Val Cont rs}
    {outPtr : BitVec 64} {L n : Nat} {R : Mem 64 → Prop} {X0 rev : List Nat}
    (hbuf : a1.val = outPtr) (hidx : a2.val.toNat = n)
    (hcap : 4 * (n + 1) ≤ L) (hfit : L ≤ 2 ^ 64)
    (hst : OutStRev outPtr L R X0 rev n m)
    (hk : ∀ m', OutStRev outPtr L R X0 (a3.val.toNat :: rev) (n + 1) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call "jea_put" (as := [i64, i64, i64]) (bs := []) (a1, a2, a3, ()) k) m := by
  refine wp_call_put hPut hbuf (by rw [hst.2, hidx]) (by rw [hst.2]; exact hcap) hfit hst.1
    fun m' hm' => hk m' ?_
  have heq : (X0 ++ rev.reverse) ++ [a3.val.toNat] = X0 ++ (a3.val.toNat :: rev).reverse := by
    simp [List.reverse_cons, List.append_assoc]
  exact ⟨heq ▸ hm', by rw [← heq, List.length_append, List.length_singleton, hst.2]⟩

theorem jea_emit_stub_wp (Γ : Env) (hPut : Γ.Has "jea_put" jeaPutSpec) :
    ∀ xs m Q X, jeaEmitStubSpec xs m Q X → Func.wp Γ jea_emit_stub_body xs m Q X := by
  rintro ⟨outPtr, outLen, md, ⟨⟩⟩ m Q X hpre
  obtain ⟨L, X0, R, hlen, hcap, hfit, hst0, hQ⟩ := outSt_of_emitPre hpre
  have hst : OutStRev outPtr L R X0 [] 0 m := ⟨by simpa using hst0, by simpa using hlen⟩
  clear hst0 hlen
  unfold Func.wp jea_emit_stub_body
  c0_hfast_nogrp_nobound
  simp only [refStubWords, List.length_cons, List.length_nil] at hcap
  repeat
    refine wp_call_put_rev hPut rfl (by decide) (by omega) hfit hst fun m hst => ?_
    c0_hfast_nogrp_nobound
  refine hQ _ (cast (congrArg (fun Y => OutSt outPtr L R Y _) ?_) hst.1)
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, refStubWords, List.append_cancel_left_eq, List.cons.injEq, Arg.val,
    and_true]
  repeat' constructor
  all_goals first | rfl | (have := md.isLt; have := outLen.isLt; bv_nat)

theorem jea_emit_prologue_wp (Γ : Env) (hPut : Γ.Has "jea_put" jeaPutSpec) :
    ∀ xs m Q X, jeaEmitPrologueSpec xs m Q X → Func.wp Γ jea_emit_prologue_body xs m Q X := by
  rintro ⟨outPtr, cur, na, nr, ⟨⟩⟩ m Q X ⟨hna, hnr, hpre⟩
  obtain ⟨L, X0, R, hlen, hcap, hfit, hst, hQ⟩ := outSt_of_emitPre hpre
  simp only [refPrologueWords, List.length_cons, List.length_nil] at hcap
  have := cur.isLt
  unfold Func.wp jea_emit_prologue_body
  c0_hfast_nogrp_nobound
  emit_steps hPut hfit hst hlen
  all_goals fin_words hQ hst

theorem jea_emit_binop_wp (Γ : Env) (hPut : Γ.Has "jea_put" jeaPutSpec) :
    ∀ xs m Q X, jeaEmitBinopSpec xs m Q X → Func.wp Γ jea_emit_binop_body xs m Q X := by
  rintro ⟨outPtr, cur, w, ⟨⟩⟩ m Q X hpre
  obtain ⟨L, X0, R, hlen, hcap, hfit, hst, hQ⟩ := outSt_of_emitPre hpre
  rw [refBinopWords_length] at hcap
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
  unfold Func.wp jea_emit_binop_body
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

private theorem refMemWords_length (ins : Instr0) : (refMemWords ins).length = 4 := by
  unfold refMemWords; split <;> rfl

private theorem refCheckWords_length (cur : Nat) (ins : Instr0) :
    (refCheckWords cur ins).length = if ins.op = 27 then 9 else 2 := by
  unfold refCheckWords; split <;> rfl

theorem jea_emit_mem_wp (Γ : Env) (hPut : Γ.Has "jea_put" jeaPutSpec) :
    ∀ xs m Q X, jeaEmitMemSpec xs m Q X → Func.wp Γ jea_emit_mem_body xs m Q X := by
  rintro ⟨outPtr, cur, w, ⟨⟩⟩ m Q X hpre
  obtain ⟨L, X0, R, hlen, hcap, hfit, hst, hQ⟩ := outSt_of_emitPre hpre
  rw [refMemWords_length] at hcap
  have := cur.isLt
  have := w.isLt
  unfold Func.wp jea_emit_mem_body
  c0_hfast_nogrp_nobound
  generalize hop' : w % 256 = op at *
  have hop : op.toNat = w.toNat % 256 := by
    subst hop'; simp only [BitVec.toNat_umod, toNat_lit64, Nat.reducePow, Nat.reduceMod]
  clear hop'
  emit_steps hPut hfit hst hlen
  all_goals fin_words hQ hst

theorem jea_emit_call_wp (Γ : Env) (hPut : Γ.Has "jea_put" jeaPutSpec)
    (hBword : Γ.Has "jea_bword" jeaBwordSpec) :
    ∀ xs m Q X, jeaEmitCallSpec xs m Q X → Func.wp Γ jea_emit_call_body xs m Q X := by
  rintro ⟨outPtr, cur, w, tgt, ⟨⟩⟩ m Q X hpre
  obtain ⟨L, X0, R, hlen, hcap, hfit, hst, hQ⟩ := outSt_of_emitPre hpre
  simp only [refCallWords, List.length_cons, List.length_nil] at hcap
  have := cur.isLt
  have := w.isLt
  have := tgt.isLt
  unfold Func.wp jea_emit_call_body
  c0_hfast_nogrp_nobound
  emit_steps hPut hfit hst hlen
  all_goals fin_words hQ hst

theorem jea_emit_check_wp (Γ : Env) (hPut : Γ.Has "jea_put" jeaPutSpec)
    (hBword : Γ.Has "jea_bword" jeaBwordSpec) :
    ∀ xs m Q X, jeaEmitCheckSpec xs m Q X → Func.wp Γ jea_emit_check_body xs m Q X := by
  rintro ⟨outPtr, cur, w, ⟨⟩⟩ m Q X hpre
  obtain ⟨L, X0, R, hlen, hcap, hfit, hst, hQ⟩ := outSt_of_emitPre hpre
  rw [refCheckWords_length] at hcap
  have hc2 : 4 * (cur.toNat + 2) ≤ L := by split at hcap <;> omega
  have hc9 : w.toNat % 256 = 27 → 4 * (cur.toNat + 9) ≤ L := by
    intro h
    have h' : (decodeInstr0 w.toNat).op = 27 := h
    simp only [h', ite_true] at hcap; omega
  clear hcap
  have := cur.isLt
  have := w.isLt
  unfold Func.wp jea_emit_check_body
  c0_hfast_nogrp_nobound
  generalize hop' : w % 256 = op at *
  have hop : op.toNat = w.toNat % 256 := by
    subst hop'; simp only [BitVec.toNat_umod, toNat_lit64, Nat.reducePow, Nat.reduceMod]
  clear hop'
  have hc9' : op.toNat = 27 → 4 * (cur.toNat + 9) ≤ L := fun h => hc9 (by omega)
  emit_steps hPut hfit hst hc9'
  all_goals fin_words hQ hst

private theorem refInstrBodyWords_binop {bcur tgt : Nat} {ins : Instr0}
    (h : 3 ≤ ins.op ∧ ins.op ≤ 16) : refInstrBodyWords bcur tgt ins = refBinopWords ins := by
  unfold refInstrBodyWords
  simp only [show ins.op ≠ 0 by omega, show ins.op ≠ 1 by omega, show ins.op ≠ 2 by omega,
    show ins.op ≤ 16 by omega, ↓reduceIte]

private theorem refInstrBodyWords_mem {bcur tgt : Nat} {ins : Instr0}
    (h : 17 ≤ ins.op ∧ ins.op ≤ 22) : refInstrBodyWords bcur tgt ins = refMemWords ins := by
  unfold refInstrBodyWords
  simp only [show ins.op ≠ 0 by omega, show ins.op ≠ 1 by omega, show ins.op ≠ 2 by omega,
    show ¬ ins.op ≤ 16 by omega, show ins.op ≤ 22 by omega, ↓reduceIte]

private theorem refInstrBodyWords_call {bcur tgt : Nat} {ins : Instr0}
    (h : ins.op = 25) : refInstrBodyWords bcur tgt ins = refCallWords bcur tgt ins := by
  unfold refInstrBodyWords
  simp only [h]; rfl

private theorem refInstrBodyWords_check {bcur tgt : Nat} {ins : Instr0}
    (h : ins.op = 27 ∨ ins.op = 28) : refInstrBodyWords bcur tgt ins = refCheckWords bcur ins := by
  unfold refInstrBodyWords
  rcases h with h | h <;> simp only [h] <;> rfl

private theorem refInstrBodyWords_length_pos (bcur tgt : Nat) (ins : Instr0) :
    1 ≤ (refInstrBodyWords bcur tgt ins).length := by
  unfold refInstrBodyWords refBinopWords refMemWords refCallWords refCheckWords
  simp only [apply_ite List.length, List.length_cons, List.length_nil]
  repeat' split
  all_goals omega

/-- Discharge `(decodeInstr0 w.toNat).op` facts from the C0 branch conditions. -/
macro "op_facts" : tactic => `(tactic| (
  (try simp only [decodeInstr0, BitVec.le_def, BitVec.lt_def, BitVec.toNat_eq, ne_eq,
    toNat_lit64, Nat.reducePow, Nat.reduceMod, not_true_eq_false] at *) <;> omega))

set_option hygiene false in
/-- Eliminate a call to a sub-emitter whose chunk equals `refInstrBodyWords` in this branch. -/
macro "callee3 " hHas:ident lem:ident : tactic => `(tactic| (
  have e := @$lem (cur + 3).toNat tgt.toNat (decodeInstr0 w.toNat) (by op_facts)
  rw [e] at hcapB hQ1
  refine wp_call_emit3 $hHas ?_
  dsimp only [jeaEmitBinopSpec, jeaEmitMemSpec, jeaEmitCheckSpec, Arg.val]
  refine emitPre_of_outSt hst1 hlen1 hcapB hfit fun _ hst => ?_
  c0_hfast_nogrp_nobound
  emit_steps hPut hfit hst hlen1
  all_goals exact hQ1 _ hst))

theorem jea_emit_instr_wp (Γ : Env) (hPut : Γ.Has "jea_put" jeaPutSpec)
    (hBword : Γ.Has "jea_bword" jeaBwordSpec)
    (hBinop : Γ.Has "jea_emit_binop" jeaEmitBinopSpec)
    (hMem : Γ.Has "jea_emit_mem" jeaEmitMemSpec)
    (hCall : Γ.Has "jea_emit_call" jeaEmitCallSpec)
    (hCheck : Γ.Has "jea_emit_check" jeaEmitCheckSpec) :
    ∀ xs m Q X, jeaEmitInstrSpec xs m Q X → Func.wp Γ jea_emit_instr_body xs m Q X := by
  rintro ⟨outPtr, cur, w, tgt, ⟨⟩⟩ m Q X hpre
  obtain ⟨L, X0, R, hlen, hcap, hfit, hst, hQ⟩ := outSt_of_emitPre hpre
  simp only [refInstrWords, refFuelPrefixWords, jitFuelPrefixLen, List.length_append,
    List.length_cons, List.length_nil] at hcap
  have hposB := refInstrBodyWords_length_pos (cur.toNat + 3) tgt.toNat (decodeInstr0 w.toNat)
  have hcur3 : (cur + 3).toNat = cur.toNat + 3 := by bv_nat
  have hcapB : 4 * ((cur + 3).toNat +
      (refInstrBodyWords (cur + 3).toNat tgt.toNat (decodeInstr0 w.toNat)).length) ≤ L := by
    rw [hcur3]; omega
  have hx : ((decodeInstr0 w.toNat).op = 0 → 4 * ((cur + 3).toNat + 3) ≤ L) ∧
      ((decodeInstr0 w.toNat).op = 1 → 4 * ((cur + 3).toNat + 4) ≤ L) ∧
      ((decodeInstr0 w.toNat).op = 2 → 4 * ((cur + 3).toNat + 2) ≤ L) ∧
      ((decodeInstr0 w.toNat).op = 24 → 4 * ((cur + 3).toNat + 3) ≤ L) ∧
      ((decodeInstr0 w.toNat).op = 26 → 4 * ((cur + 3).toNat + 3) ≤ L) ∧
      4 * ((cur + 3).toNat + 1) ≤ L := by
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, by omega⟩
    all_goals (simp only [refInstrBodyWords, h] at hcapB; simp at hcapB; omega)
  simp only [decodeInstr0] at hx
  have := cur.isLt
  have := w.isLt
  have := tgt.isLt
  unfold Func.wp jea_emit_instr_body
  c0_hfast_nogrp_nobound
  -- Step the 3-instruction fuel check/decrement prefix before branching on `op`
  refine wp_call_put hPut rfl (by side_nat hlen) (by side_nat hlen) hfit hst fun _ hst => ?_
  c0_hfast_nogrp_nobound
  refine wp_call_bword hBword ?_
  c0_hfast_nogrp_nobound
  refine wp_call_put hPut rfl (by side_nat hlen) (by side_nat hlen) hfit hst fun _ hst => ?_
  c0_hfast_nogrp_nobound
  refine wp_call_put hPut rfl (by side_nat hlen) (by side_nat hlen) hfit hst fun m1 hst => ?_
  c0_hfast_nogrp_nobound
  let X1 := X0 ++ refFuelPrefixWords cur.toNat
  have hst1 : OutSt outPtr L R X1 m1 := by
    refine cast (congrArg (fun Y => OutSt outPtr L R Y m1) ?_) hst
    simp only [X1, refFuelPrefixWords, jitOofIdx, List.append_assoc, List.cons_append,
      List.nil_append, List.append_cancel_left_eq, List.cons.injEq, and_true]
    refine ⟨by bv_nat, by bv_nat, by bv_nat⟩
  have hlen1 : X1.length = (cur + 3).toNat := by
    simp only [X1, refFuelPrefixWords, List.length_append, List.length_cons, List.length_nil]
    omega
  have hQ1 : ∀ m', OutSt outPtr L R
      (X1 ++ refInstrBodyWords (cur + 3).toNat tgt.toNat (decodeInstr0 w.toNat)) m' → Q () m' := by
    intro m' hm'
    apply hQ m'
    simpa only [X1, refInstrWords, jitFuelPrefixLen, hcur3, List.append_assoc] using hm'
  clear hst hQ hlen hcap
  generalize hop' : w % 256 = op at *
  have hop : op.toNat = w.toNat % 256 := by
    subst hop'; simp only [BitVec.toNat_umod, toNat_lit64, Nat.reducePow, Nat.reduceMod]
  clear hop'
  have hx' : (op.toNat = 0 → 4 * ((cur + 3).toNat + 3) ≤ L) ∧
      (op.toNat = 1 → 4 * ((cur + 3).toNat + 4) ≤ L) ∧
      (op.toNat = 2 → 4 * ((cur + 3).toNat + 2) ≤ L) ∧
      (op.toNat = 24 → 4 * ((cur + 3).toNat + 3) ≤ L) ∧
      (op.toNat = 26 → 4 * ((cur + 3).toNat + 3) ≤ L) ∧
      4 * ((cur + 3).toNat + 1) ≤ L := by
    rw [hop]; exact hx
  emit_steps hPut hfit hst1 hx'
  all_goals first
    | fin_words hQ1 hst1
    | callee3 hBinop refInstrBodyWords_binop
    | callee3 hMem refInstrBodyWords_mem
    | callee3 hCheck refInstrBodyWords_check
    | (have e := @refInstrBodyWords_call (cur + 3).toNat tgt.toNat (decodeInstr0 w.toNat)
         (by op_facts)
       rw [e] at hcapB hQ1
       refine wp_call_emit4 hCall ?_
       dsimp only [jeaEmitCallSpec, Arg.val]
       refine emitPre_of_outSt hst1 hlen1 hcapB hfit fun _ hst => ?_
       c0_hfast_nogrp_nobound
       emit_steps hPut hfit hst hlen1
       all_goals exact hQ1 _ hst)

end

end LeanQbe.T.Examples.LeanKernel.Accel.JitA64
