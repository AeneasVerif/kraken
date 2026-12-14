/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.ChaChaPoly.CtCoreProofs
import LeanQbe.T.Examples.Crypto.CtKit
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.WfLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.WPGenConjLemmas
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.BytesWord
import LeanQbe.T.Logic.BvBits
import LeanQbe.T.Logic.FrameCalc.C0StepperLemmas
import LeanQbe.T.Logic.FrameCalc.HeadOpRules
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.FrameCalc.Std.ArrayView
import LeanQbe.T.Logic.FrameCalc.Std.Loop
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.BvBitsTactics

/-!
# Top-Level RFC 8439 ChaCha20-Poly1305 `wp`, `ModuleOk`, & `Func.IsCT` Proofs (`Proofs.lean`)

Re-exports `CoreProofs` and completes:
1. `chacha20XorCore_wp` (64-byte `8 × i64` word-accelerated ChaCha20 stream XOR + byte tail).
2. Exported C ABI entry-point `wp` theorems (`poly1305Mac_wp`, `chacha20Xor_wp`, `aeadSeal_wp`,
   `aeadOpen_wp`) and closed `chaChaPolyMod_ok : ModuleOk chaChaPolyEnv chaChaPolyMod`.
3. Static DOIT safety (`chaChaPoly_all_doitSafe`) and dynamic SmoothCT constant-time
   noninterference (`ctEq16_isCT`, `poly1305StepBlock_isCT`, `poly1305Finish_isCT`,
   `chachaQrMem_isCT`, `ctMaskBytes_isCT`, `aeadSeal_isCT`, `aeadOpen_isCT`,
   `ct_noninterference`, and conjoined `Func.wp_and_ct_conj`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.compactSteps true
set_option framecalc.fcall.v2 true

namespace LeanQbe.T.Examples.Crypto.ChaChaPoly

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.ProofUtil LeanQbe.T.SemExt
open LeanQbe.T.Examples.Crypto
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

local notation "b64" => BitVec.ofNat 64
local notation "B64" => BitVec 64
local notation "Bytes" => List UInt8
local notation "MPred" => Mem 64 → Prop
local fc_recipe! sc := "apply wp_call_direct; dsimp only [vals, Arg.val]"
local fc_recipe! o := "clearexcept; omega"
private theorem nat_le64 {k : Nat} (hk : k ≤ 4096) : k ≤ 2 ^ 64 := Nat.le_trans hk (by decide)
private theorem nat_lt64 {k : Nat} (hk : k < 4096) : k < 2 ^ 64 := Nat.lt_of_lt_of_le hk (by decide)
private theorem nat_mul8_le64_of {n : Nat} (h : n = 8) : 8 * n ≤ 2 ^ 64 := by rw [h]; decide
private theorem bv64_add64 (x : B64) (k : Nat) :
    x + b64 (64 * k) + (64 : B64) = x + b64 (64 * (k + 1)) := by
  rw [BitVec.add_assoc, show (64 : B64) = b64 64 from rfl, ← BitVec.ofNat_add, Nat.mul_add,
    Nat.mul_one]
private theorem bv64_sub64 {n k : Nat} (hle : 64 ≤ n - 64 * k) (hn : n - 64 * k < 2 ^ 64) :
    b64 (n - 64 * k) - (64 : B64) = b64 (n - 64 * (k + 1)) := by
  apply BitVec.eq_of_toNat_eq
  rw [show (64 : B64) = b64 64 from rfl, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      rw [BvBits.bv_toNat_ofNat_lt (by decide), BvBits.bv_toNat_ofNat_lt hn]; exact hle)),
    BvBits.bv_toNat_ofNat_lt hn, BvBits.bv_toNat_ofNat_lt (by decide),
    BvBits.bv_toNat_ofNat_lt (by omega)]; omega
private theorem bv32_add1 (x : BitVec 32) (k : Nat) :
    x + BitVec.ofNat 32 k + (1 : BitVec 32) = x + BitVec.ofNat 32 (k + 1) := by
  rw [BitVec.add_assoc, BvBits.bv_ofNat_add_one]
private theorem bv64_add_mul (s j : Nat) : b64 (s * j) + b64 s = b64 (s * (j + 1)) := by
  rw [← BitVec.ofNat_add, Nat.mul_add, Nat.mul_one]
private theorem mod_sub64_eq {a b : Nat} (h1 : b ≤ a) (h2 : a < 2 ^ 64) :
    (2 ^ 64 - b + a) % 2 ^ 64 = a - b := by
  rw [show 2 ^ 64 - b + a = (a - b) + 2 ^ 64 by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]
private abbrev xorLoopBody (t : Ty) (step : B64) (bound : Arg Val i64) (cinp pks cout k : B64)
    (Jback : Cont [i64]) (Jexit : Cont []) : Expr Val Cont [] :=
  .let_ { sig := [i64, i64], code := .add i64, args := (.var cinp, .var k, ()) } fun p3 =>
  .let_ { sig := [i64, i64], code := .add i64, args := (.var pks, .var k, ()) } fun p4 =>
  .let_ { sig := [i64, i64], code := .add i64, args := (.var cout, .var k, ()) } fun p5 =>
  .load t (.var p3.fst) fun bi => .load t (.var p4.fst) fun ki =>
  .let_ { sig := [t, t], code := .xor t, args := (.var bi, .var ki, ()) } fun p6 =>
  .store (.var p6.fst) (.var p5.fst)
  (.let_ { sig := [i64, i64], code := .add i64, args := (.var k, .imm step, ()) } fun p =>
  .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool, args := (.var p.fst, bound, ()) }
    fun p7 => .jnz (.var p7.fst) (.jump Jback (.var p.fst, ())) (.jump Jexit ()))
private theorem eq_app_At {p : B64} (off : B64) {a b : Bytes} (hle : a.length + b.length ≤ 2 ^ 64)
    (hoff : p + b64 a.length = off) : Eq ((a ++ b).At p) = (Eq (a.At p) ⋆ Eq (b.At off)) := by
  rw [eq_append_At p a b hle, hoff]
private theorem eq_app3_At {p : B64} (p1 p2 : B64) {a b c : Bytes}
    (hle : a.length + b.length + c.length ≤ 2 ^ 64) (h1 : p + b64 a.length = p1)
    (h2 : p1 + b64 b.length = p2) : Eq ((a ++ b ++ c).At p) = (Eq (a.At p) ⋆ Eq (b.At p1) ⋆
      Eq (c.At p2)) := by
  rw [eq_app_At p2 (a := a ++ b) (by rw [List.length_append]; frecipe o) (by rw [List.length_append,
    BitVec.ofNat_add, ← BitVec.add_assoc, h1, h2]), eq_app_At p1 (by frecipe o) h1, sep_assoc]
private theorem eq_At_split2 {p : B64} {bs : Bytes} (k : Nat) (hk : k ≤ bs.length)
    (hle : bs.length ≤ 2 ^ 64) : Eq (bs.At p) = (Eq ((bs.take k).At p) ⋆
      Eq ((bs.drop k).At (p + b64 k))) := by
  conv => lhs; rw [← List.take_append_drop k bs]
  rw [eq_append_At p _ _ (by rw [← List.length_append, List.take_append_drop]; exact hle),
    List.length_take_of_le hk]
private theorem eq_At_split3 {p : B64} {bs : Bytes} (a b : Nat) (hab : a + b ≤ bs.length)
    (hle : bs.length ≤ 2 ^ 64) : Eq (bs.At p) = (Eq ((bs.take a).At p) ⋆
      Eq (((bs.drop a).take b).At (p + b64 a))
      ⋆ Eq (((bs.drop a).drop b).At (p + b64 (a + b)))) := by
  rw [eq_At_split2 a (by frecipe o) hle,
    eq_At_split2 (p := p + b64 a) b (by rw [List.length_drop]; frecipe o)
    (by rw [List.length_drop]; frecipe o), BitVec.add_assoc, ← BitVec.ofNat_add, ← sep_assoc]
private theorem eq_At_split4_ws {p d : B64} {ws : Bytes} (n a b c : Nat)
    (hws : ws.length = n + (a + b + c)) (hle : ws.length ≤ 2 ^ 64) (hd : b64 n = d) :
    (ws.take n).length = n ∧ ((ws.drop n).take a).length = a ∧
    (((ws.drop n).drop a).take b).length = b ∧ (((ws.drop n).drop a).drop b).length = c ∧
    Eq (ws.At p) = (Eq ((ws.take n).At p) ⋆ Eq (((ws.drop n).take a).At (p + d)) ⋆
      Eq ((((ws.drop n).drop a).take b).At (p + d + b64 a)) ⋆
      Eq ((((ws.drop n).drop a).drop b).At (p + d + b64 (a + b)))) :=
  ⟨List.length_take_of_le (by frecipe o),
    List.length_take_of_le (by rw [List.length_drop]; frecipe o),
   List.length_take_of_le (by rw [List.length_drop, List.length_drop]; frecipe o),
   by rw [List.length_drop, List.length_drop, List.length_drop]; frecipe o,
   by rw [eq_At_split2 n (by frecipe o) hle, hd, eq_At_split3 (p := p + d) (bs := ws.drop n) a b
        (by rw [List.length_drop]; frecipe o) (by rw [List.length_drop]; frecipe o)]
      simp only [sep_assoc]⟩
private theorem u64ToLE_len (x : B64) : (u64ToLE x).length = 8 := natToLEBytes_length _ _
private theorem eq_At_to_array32_1 {p : B64} {bs : Bytes} (h4 : bs.length = 4) :
    Eq (bs.At p) = array (t := i32) p [u32FromLE bs] := by
  rw [array32_eq_At _ [u32FromLE bs] (by rw [List.length_singleton]; decide),
    List.flatMap_singleton, u32ToLE_u32FromLE (by omega), List.take_of_length_le (by omega)]
private theorem eq_At_to_array64_2 {p : B64} {bs : Bytes} (h16 : bs.length = 16) :
    ∃ a b : B64, Eq (bs.At p) = array64 p [a, b] := by
  obtain ⟨hl, hf⟩ := bytesToWords64_spec 2 bs (by omega)
  rcases hw : bytesToWords64 2 bs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;>
    simp only [hw, List.length_cons, List.length_nil] at hl <;> try omega
  exact ⟨a, b, by rw [array64_eq_At _ [a, b] (by simp only [List.length_cons, List.length_nil]
                                                 decide), ← hf, hw]⟩
private theorem array64_2_eq_At_16 {p a b : B64} : ∃ bs : Bytes, bs.length = 16 ∧
    Eq (bs.At p) = array64 p [a, b] :=
  ⟨[a, b].flatMap u64ToLE, by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.length_append, u64ToLE_len],
   (array64_eq_At p _ (by simp only [List.length_cons, List.length_nil]; decide)).symm⟩
private theorem array64_3_eq_At_24 {p a b c : B64} : ∃ bs : Bytes, bs.length = 24 ∧
    Eq (bs.At p) = array64 p [a, b, c] :=
  ⟨[a, b, c].flatMap u64ToLE, by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.length_append, u64ToLE_len],
   (array64_eq_At p _ (by simp only [List.length_cons, List.length_nil]; decide)).symm⟩
private theorem eq_replicate24_array64_0 (p : B64) :
    Eq ((List.replicate 24 0).At p) = array64 p [0#64, 0#64, 0#64] := by
  rw [array64_eq_At p _ (by decide),
    show ([0#64, 0#64, 0#64] : List (B64)).flatMap u64ToLE = List.replicate 24 0 by decide]
private theorem chacha20XorAux_congr : ∀ f1 f2 (msg keyBs : Bytes) (ctr : BitVec 32)
    (nonceBs : Bytes), msg.length ≤ f1 → msg.length ≤ f2 →
      chacha20XorAux f1 keyBs ctr nonceBs msg = chacha20XorAux f2 keyBs ctr nonceBs msg
  | 0, f2, msg, _, _, _, h1, _ => by
      rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h1)]; cases f2 <;> rfl
  | _ + 1, 0, _, _, _, _, _, h2 => by
      rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h2)]; rfl
  | _ + 1, _ + 1, [], _, _, _, _, _ => rfl
  | f1 + 1, f2 + 1, b :: rest, keyBs, ctr, nonceBs, h1, h2 =>
      congrArg (_ ++ ·) (chacha20XorAux_congr f1 f2 ((b :: rest).drop 64) keyBs (ctr + 1#32) nonceBs
        (by rw [List.length_cons] at h1; rw [List.length_drop, List.length_cons]; omega)
        (by rw [List.length_cons] at h2; rw [List.length_drop, List.length_cons]; omega))
private theorem chacha20_xor_step (msg keyBs : Bytes) (ctr : BitVec 32) (nonceBs : Bytes)
    (hle : 64 ≤ msg.length) : chacha20_xor keyBs ctr nonceBs msg = xorBytes (msg.take 64)
      (chacha20BlockBytes keyBs ctr nonceBs) ++ chacha20_xor keyBs (ctr + 1#32) nonceBs
      (msg.drop 64) := by
  cases msg with | nil => exact absurd hle (by decide) | cons b rest =>
    exact congrArg (_ ++ ·) (chacha20XorAux_congr rest.length ((b :: rest).drop 64).length _ _ _ _
      (by simp only [List.length_drop, List.length_cons]; omega) (Nat.le_refl _))
private theorem chacha20_xor_le64 (msg keyBs : Bytes) (ctr : BitVec 32) (nonceBs : Bytes)
    (hpos : 1 ≤ msg.length) (hle : msg.length ≤ 64) :
    chacha20_xor keyBs ctr nonceBs msg = xorBytes msg (chacha20BlockBytes keyBs ctr nonceBs) := by
  cases msg with | nil => exact absurd hpos (by decide) | cons b rest =>
    unfold chacha20_xor; rw [List.length_cons]; simp only [chacha20XorAux,
      List.take_of_length_le hle, List.drop_eq_nil_of_le hle]
    rw [show chacha20XorAux rest.length keyBs (ctr + 1#32) nonceBs [] = [] by cases rest <;> rfl,
      List.append_nil]
private theorem chacha20XorCore_byteXor_wp {cout pks cinp clen : B64} {remOut ks remIn : Bytes}
    {R : MPred} {Q : Post []} {X : XPost} {m : Mem 64} (houtL : remOut.length = clen.toNat)
    (hksL : ks.length = 64) (hinL : remIn.length = clen.toNat) (hpos : 1 ≤ clen.toNat)
    (hlt : clen.toNat < 64) (hm : (Eq (remOut.At cout) ⋆ Eq (ks.At pks) ⋆ Eq (remIn.At cinp) ⋆ R) m)
    (hQ : ∀ m', (Eq ((xorBytes remIn ks).At cout) ⋆ Eq (ks.At pks) ⋆ Eq (remIn.At cinp) ⋆
      R) m' → Q () m') :
    wp chaChaPolyEnv Q X (.group (fun _ => .cons (fun _ => .ret ()) .nil) fun Js =>
      .group (fun (Js₁ : Tup Cont [[i64]]) => .cons (fun p =>
        xorLoopBody i8 1 (.var clen) cinp pks cout p.fst Js₁.fst Js.fst) .nil)
      fun Js₁ => .jump Js₁.fst (.imm 0, ())) m := by
  have hxorL : (xorBytes remIn ks).length = remIn.length := xorBytes_length_left _ _ (by frecipe o)
  refine wp_loop_break_group
    (fun _ m' => (Eq ((xorBytes remIn ks).At cout) ⋆ Eq (ks.At pks) ⋆ Eq (remIn.At cinp) ⋆ R) m')
    (fun n (idx, ()) m1 => ∃ j < clen.toNat, n = clen.toNat - 1 - j ∧ idx = b64 j ∧
      (Eq ((List.take j (xorBytes remIn ks) ++ List.drop j remOut).At cout) ⋆
        (Eq (ks.At pks) ⋆ Eq (remIn.At cinp) ⋆ R)) m1)
    (fun _ ⟨⟩ m' hm' => by dsimp only [Blocks.get_here]; rw [wp_ret]; exact hQ m' (by fperm hm'))
    (fun B L n ⟨idx, ⟨⟩⟩ m1 hB hL ⟨j, hjLt, hn, hidx, hm1⟩ => ?_)
    (fun B L _ hL => hL (clen.toNat - 1) (0#64, ()) m ⟨0, hpos, rfl, rfl,
      by rw [List.take_zero, List.drop_zero, List.nil_append]; fperm hm⟩); subst hidx
  have hcurL : (List.take j (xorBytes remIn ks) ++ List.drop j remOut).length = clen.toNat := by
    rw [List.length_append, List.length_take_of_le (by frecipe o), List.length_drop]; frecipe o
  dsimp only [Blocks.get_here, xorLoopBody]
  have hldI := loadu8_At (m := m1) (base := cinp) (bs := remIn) (i :=
    j) (by frecipe o) (by frecipe o)
    (R := Eq (ks.At pks) ⋆ Eq ((List.take j (xorBytes remIn ks) ++ List.drop j remOut).At cout) ⋆ R)
    (by fperm hm1)
  have hldK := loadu8_At (m := m1) (base := pks) (bs := ks) (i := j) (by frecipe o) (by frecipe o)
    (R := Eq ((List.take j (xorBytes remIn ks) ++ List.drop j remOut).At cout) ⋆
      Eq (remIn.At cinp) ⋆ R)
    (by fperm hm1)
  have ⟨hok, hm2⟩ := storeu8_At (base := cout) (i := j)
    (bs := List.take j (xorBytes remIn ks) ++ List.drop j remOut)
    (BitVec.ofNat 8 remIn[j].toNat ^^^ BitVec.ofNat 8 ks[j].toNat) (by frecipe o) (by frecipe o) hm1
  rw [show (List.take j (xorBytes remIn ks) ++ List.drop j remOut).set j
      (UInt8.ofNat (BitVec.ofNat 8 remIn[j].toNat ^^^ BitVec.ofNat 8 ks[j].toNat).toNat) = List.take
      (j + 1) (xorBytes remIn ks) ++ List.drop (j + 1) remOut by rw [uint8_bv8_xor,
      ← xorBytes_getElem remIn ks j (by frecipe o) (by frecipe o),
        take_append_drop_set (xorBytes remIn ks)
      remOut j (by frecipe o) (by frecipe o)]] at hm2
  refine ⟨_, hldI, _, hldK, hok, ?_⟩
  sym =>
    fsteps
    · tactic =>
        rw [show BitVec.toNat (1 : B64) = 1 from rfl, Nat.mod_eq_of_lt (by frecipe o)] at hc
        rw [BvBits.bv_ofNat_add_one]
        exact hL (clen.toNat - 1 - (j + 1)) (b64 (j + 1), ()) _ (by frecipe o) ⟨j + 1, hc, rfl, rfl,
          hm2⟩
    · tactic =>
        rw [show BitVec.toNat (1 : B64) = 1 from rfl, Nat.mod_eq_of_lt (by frecipe o)] at hc
        rw [show j + 1 = clen.toNat by frecipe o, List.take_of_length_le (by frecipe o),
          List.drop_of_length_le (by frecipe o), List.append_nil] at hm2; dsimp only [lift2]
        fperm hm2
private theorem chacha20XorCore_wordXor_wp {cout pks cinp : B64} {out64 ks64 in64 : Bytes}
    {R : MPred} {Q : Post []} {X : XPost} {m : Mem 64} {J : Cont []} (houtL : out64.length = 64)
    (hksL : ks64.length = 64) (hinL : in64.length = 64) (hm : (Eq (out64.At cout) ⋆
      Eq (ks64.At pks) ⋆
        Eq (in64.At cinp) ⋆ R) m) (hJ : ∀ m', (Eq ((xorBytes in64 ks64).At cout) ⋆
          Eq (ks64.At pks) ⋆
        Eq (in64.At cinp) ⋆ R) m' → J () m') : wp chaChaPolyEnv Q X (.group (fun (Js₂ : Tup
    Cont [[i64]]) => .cons (fun p => xorLoopBody i64 8 (.imm 64) cinp pks cout p.fst Js₂.fst J)
    .nil) fun Js₂ => .jump Js₂.fst (.imm 0, ())) m := by
  obtain ⟨hlO, hfO⟩ := bytesToWords64_spec 8 out64 (by frecipe o)
  obtain ⟨hlK, hfK⟩ := bytesToWords64_spec 8 ks64 (by frecipe o)
  obtain ⟨hlI, hfI⟩ := bytesToWords64_spec 8 in64 (by frecipe o)
  let outW := bytesToWords64 8 out64; let ksW := bytesToWords64 8 ks64
  let inW := bytesToWords64 8 in64; let xorW := List.zipWith (· ^^^ ·) inW ksW
  have hxorWL : xorW.length = 8 := by
    dsimp only [xorW, inW, ksW]; rw [List.length_zipWith, hlI, hlK]; rfl
  have hmArr : (array64 cout outW ⋆ array64 pks ksW ⋆ array64 cinp inW ⋆ R) m := by
    rw [array64_eq_At cout outW (nat_mul8_le64_of hlO),
      array64_eq_At pks ksW (nat_mul8_le64_of hlK),
      array64_eq_At cinp inW (nat_mul8_le64_of hlI), hfO, hfK, hfI]; exact hm
  refine wp_loop_group (fun n (k, ()) m1 => ∃ j < 8, n = 7 - j ∧ k = b64 (8 * j) ∧ (array64 cout
      (List.take j xorW ++ List.drop j outW) ⋆ (array64 pks ksW ⋆ array64 cinp inW ⋆ R)) m1)
    (fun L n ⟨k, ⟨⟩⟩ m1 hL ⟨j, hjLt, hn, hk, hm1⟩ => ?_)
    (fun L hL => hL 7 (0#64, ()) m ⟨0, by decide, rfl, rfl, by fperm hmArr⟩)
  subst hk; have hcurWL : (List.take j xorW ++ List.drop j outW).length = 8 := by
    rw [List.length_append, List.length_take_of_le (by frecipe o), List.length_drop, hlO]; frecipe o
  dsimp only [Blocks.get_here, xorLoopBody]
  have hldI := loadVal_array64 (m := m1) (i := j) (hlI ▸ hjLt) (by fperm hm1 :
    (array64 cinp inW ⋆ (array64 pks ksW ⋆ array64 cout (List.take j xorW ++ List.drop j outW) ⋆
      R)) m1)
  have hldK := loadVal_array64 (m := m1) (i := j) (hlK ▸ hjLt) (by fperm hm1 :
    (array64 pks ksW ⋆ (array64 cinp inW ⋆ array64 cout (List.take j xorW ++ List.drop j outW) ⋆
      R)) m1)
  have ⟨hok, hm2⟩ := store_array64 (a := cout) (xs := List.take j xorW ++ List.drop j outW) (i := j)
    (inW[j] ^^^ ksW[j]) (hcurWL ▸ hjLt) hm1
  have hzw : xorW[j]'(by frecipe o) = inW[j] ^^^ ksW[j] := by
    dsimp only [xorW]; rw [List.getElem_zipWith]; rfl
  have hsetEq : (List.take j xorW ++ List.drop j outW).set j (inW[j] ^^^ ksW[j]) =
      List.take (j + 1) xorW ++ List.drop (j + 1) outW := by
    rw [← hzw, take_append_drop_set xorW outW j (by frecipe o) (by rw [hxorWL, hlO])]
  rw [hsetEq] at hm2
  refine ⟨_, hldI, _, hldK, hok, ?_⟩
  sym =>
    fsteps
    · tactic =>
        rw [show BitVec.toNat (8 : B64) = 8 from rfl, show BitVec.toNat (64 : B64) = 64 from rfl,
          Nat.mod_eq_of_lt (by frecipe o)] at hc
        rw [show b64 (8 * j) + 8 = b64 (8 * (j + 1)) from bv64_add_mul 8 j]
        exact hL (7 - (j + 1)) _ _ (by frecipe o) ⟨j + 1, by frecipe o, rfl, rfl, hm2⟩
    · tactic =>
        rw [show BitVec.toNat (8 : B64) = 8 from rfl, show BitVec.toNat (64 : B64) = 64 from rfl,
          Nat.mod_eq_of_lt (by frecipe o)] at hc
        rw [show j + 1 = 8 by frecipe o, List.take_of_length_le (by frecipe o),
          List.drop_of_length_le (by rw [hlO]; frecipe o), List.append_nil,
          array64_eq_At cout xorW (nat_mul8_le64_of hxorWL),
          array64_eq_At pks ksW (nat_mul8_le64_of hlK),
          array64_eq_At cinp inW (nat_mul8_le64_of hlI),
          flatMap_u64ToLE_zipWith_xor inW ksW (by rw [hlI, hlK]), hfI, hfK] at hm2
        dsimp only [lift2]; fperm hm2
private theorem chacha20_xor_split_blocks : ∀ k (msg keyBs : Bytes) (ctr : BitVec 32)
    (nonceBs : Bytes), 64 * k ≤ msg.length → chacha20_xor keyBs ctr nonceBs msg =
      chacha20_xor keyBs ctr nonceBs (msg.take (64 * k)) ++
        chacha20_xor keyBs (ctr + BitVec.ofNat 32 k) nonceBs (msg.drop (64 * k))
  | 0, msg, keyBs, ctr, nonceBs, _ => by
      rw [Nat.mul_zero, List.take_zero, List.drop_zero,
        show chacha20_xor keyBs ctr nonceBs [] = [] from rfl, List.nil_append, BitVec.add_zero]
  | k + 1, msg, keyBs, ctr, nonceBs, hle => by
    rw [chacha20_xor_step msg keyBs ctr nonceBs (by omega),
      chacha20_xor_split_blocks k (msg.drop 64) keyBs (ctr + 1#32) nonceBs
        (by rw [List.length_drop]; omega),
      chacha20_xor_step (msg.take (64 * (k + 1))) keyBs ctr nonceBs
        (by rw [List.length_take_of_le hle]; omega),
      List.take_take, Nat.min_eq_left (by omega), List.drop_take,
      show 64 * (k + 1) - 64 = 64 * k by omega, List.drop_drop,
      show 64 + 64 * k = 64 * (k + 1) by omega, BitVec.add_assoc,
      show (1#32 : BitVec 32) = BitVec.ofNat 32 1 from rfl, ← BitVec.ofNat_add, Nat.add_comm 1 k,
      List.append_assoc]
private theorem chacha20XorCore_tail_wp {cout pks cinp clen pkn pnon : B64} {cctr : BitVec 32}
    {remOut ks0 remIn keyBs nonceBs : Bytes} {R : MPred} {Q : Post []} {X : XPost} {m : Mem 64}
    (houtL : remOut.length = clen.toNat) (hksL : ks0.length = 64) (hinL : remIn.length = clen.toNat)
    (hkeyL : keyBs.length = 32) (hnonceL : nonceBs.length = 12) (hlt : clen.toNat < 64) (hm :
    (Eq (remOut.At cout) ⋆ Eq (ks0.At pks) ⋆ Eq (remIn.At cinp) ⋆ Eq (keyBs.At pkn) ⋆
      Eq (nonceBs.At pnon) ⋆ R) m)
    (hQ : ∀ ks1 : Bytes, ∀ m',
      ks1.length = 64 → (Eq ((chacha20_xor keyBs cctr nonceBs remIn).At cout) ⋆
    Eq (ks1.At pks) ⋆ Eq (remIn.At cinp) ⋆ Eq (keyBs.At pkn) ⋆ Eq (nonceBs.At pnon) ⋆
      R) m' → Q () m') : wp
    chaChaPolyEnv Q X (.let_ { sig := [i64, i64], code := .cmp .ne i64 .bool, args := (.var clen,
    .imm 0, ()) } fun p2 => .jnz (.var p2.fst) (.call "chacha20_block" (as := [i64, i64, i32, i64])
    (bs := []) (.var pks, .var pkn, .var cctr, .var pnon, ()) fun _ => .group (fun _ => .cons
    (fun _ => .ret ()) .nil) fun Js => .group (fun (Js₁ : Tup Cont [[i64]]) => .cons (fun p =>
    xorLoopBody i8 1 (.var clen) cinp pks cout p.fst Js₁.fst Js.fst) .nil) fun Js₁ => .jump
    Js₁.fst (.imm 0, ())) (.ret (PUnit.unit : Tup (Arg Val) []))) m := by
  sym =>
    fsteps_nogrp
    · tactic =>
        have hpos : 1 ≤ clen.toNat := Nat.pos_of_ne_zero fun h0 => hc (BitVec.eq_of_toNat_eq h0)
        frecipe sc
        refine ⟨ks0, keyBs, nonceBs, Eq (remOut.At cout) ⋆ Eq (remIn.At cinp) ⋆ R, hksL, hkeyL,
          hnonceL, by fperm hm, fun m1 hm1 => ?_⟩
        let ks1 := chacha20BlockBytes keyBs cctr nonceBs
        exact chacha20XorCore_byteXor_wp houtL (chacha20BlockBytes_length keyBs cctr nonceBs) hinL
          hpos hlt (R := Eq (keyBs.At pkn) ⋆ Eq (nonceBs.At pnon) ⋆
            R) (by fperm hm1) fun m2 hm2 => by
          rw [← chacha20_xor_le64 remIn keyBs cctr nonceBs (by omega) (by omega)] at hm2
          exact hQ ks1 m2 (chacha20BlockBytes_length keyBs cctr nonceBs) (by fperm hm2)
    · tactic =>
        have h0 : clen.toNat = 0 := by rw [hc]; rfl
        have hnilO := List.eq_nil_of_length_eq_zero (by omega : remOut.length = 0)
        have hnilI := List.eq_nil_of_length_eq_zero (by omega : remIn.length = 0)
        subst hnilO hnilI
        exact hQ ks0 m hksL (by
          rw [show chacha20_xor keyBs cctr nonceBs [] = [] from rfl]; exact hm)
private theorem aead_otk_split (keyBs nonceBs tail8 : Bytes) (base : B64)
    (htail8L : tail8.length = 8) :
    let blk0 := chacha20BlockBytes keyBs 0#32 nonceBs; let otk := aeadPoly1305Key keyBs nonceBs
    let scr40 := blk0.drop 32 ++ tail8
    otk.length = 32 ∧ scr40.length = 40 ∧ (Eq (blk0.At base) ⋆ Eq (tail8.At (base + 64))) =
      (Eq (otk.At base) ⋆ Eq (scr40.At (base + 32))) := by
  intro blk0 otk scr40; have hblk0L : blk0.length = 64 := chacha20BlockBytes_length _ _ _
  refine ⟨by dsimp only [otk, aeadPoly1305Key]; rw [List.length_take_of_le (by rw [hblk0L]; omega)],
    by dsimp only [scr40]; rw [List.length_append, List.length_drop, hblk0L, htail8L], ?_⟩
  rw [eq_At_split2 32 (by rw [hblk0L]; omega) (nat_le64 (by rw [hblk0L]; omega)),
    show scr40 = blk0.drop 32 ++ tail8 from rfl, show b64 32 = 32 from rfl,
    eq_app_At (base + 64) (nat_le64 (by rw [List.length_drop, hblk0L, htail8L]; omega))
      (by rw [List.length_drop, hblk0L, BitVec.add_assoc]; rfl)]
  dsimp only [otk, aeadPoly1305Key]; rw [sep_assoc]
private theorem aead_otk_mac_wp {rs : List Ty} {tagPtr wsPtr keyPtr noncePtr aadPtr alen ctPtr clen
    : B64} {tag0 blk0 tail8 aadBs ctBs keyBs nonceBs : Bytes} {R : MPred} {Q : Post rs} {X : XPost}
    {m : Mem 64} {k : PUnit → Expr Val Cont rs} (htag0L : tag0.length = 16) (hblk0L : blk0.length =
    64) (htail8L : tail8.length = 8) (hkeyL : keyBs.length = 32) (hnonceL : nonceBs.length = 12)
    (haadLt : aadBs.length < 2 ^ 64) (hctLt : ctBs.length < 2 ^ 64) (hal : alen = b64 aadBs.length)
    (hcl : clen = b64 ctBs.length) (hm : (Eq (blk0.At wsPtr) ⋆ Eq (tail8.At (wsPtr + 64)) ⋆
      Eq (tag0.At tagPtr) ⋆ Eq (keyBs.At keyPtr) ⋆ Eq (nonceBs.At noncePtr) ⋆ Eq (aadBs.At aadPtr) ⋆
      Eq (ctBs.At ctPtr) ⋆ R)
    m) (hk : ∀ scr40' : Bytes, ∀ m', scr40'.length = 40 → let otk := aeadPoly1305Key keyBs nonceBs
    (Eq ((poly1305_mac otk (aeadMacData aadBs ctBs)).At tagPtr) ⋆ Eq (otk.At wsPtr) ⋆
      Eq (scr40'.At (wsPtr +
      32)) ⋆ Eq (aadBs.At aadPtr) ⋆ Eq (ctBs.At ctPtr) ⋆ Eq (keyBs.At keyPtr) ⋆
        Eq (nonceBs.At noncePtr) ⋆ R) m'
    → wp chaChaPolyEnv Q X (k ()) m') : wp chaChaPolyEnv Q X (.call "chacha20_block" (as := [i64,
    i64, i32, i64]) (bs := []) (.var wsPtr, .var keyPtr, .imm 0, .var noncePtr, ()) fun _ => .call
    "poly1305_aead_mac" (as := [i64, i64, i64, i64, i64, i64]) (bs := []) (.var tagPtr, .var wsPtr,
    .var aadPtr, .var alen, .var ctPtr, .var clen, ()) k) m := by
  frecipe sc; refine ⟨blk0, keyBs, nonceBs, Eq (tail8.At (wsPtr + 64)) ⋆ Eq (tag0.At tagPtr) ⋆
    Eq (aadBs.At aadPtr) ⋆ Eq (ctBs.At ctPtr) ⋆
      R, hblk0L, hkeyL, hnonceL, by fperm hm, fun m1 hm1 => ?_⟩
  obtain ⟨hotkL, hscr40L, hAtS⟩ := aead_otk_split keyBs nonceBs tail8 wsPtr htail8L
  let otk := aeadPoly1305Key keyBs nonceBs
  have h1 : ((Eq ((chacha20BlockBytes keyBs 0#32 nonceBs).At wsPtr) ⋆ Eq (tail8.At (wsPtr + 64))) ⋆
      Eq (tag0.At tagPtr) ⋆ Eq (aadBs.At aadPtr) ⋆ Eq (ctBs.At ctPtr) ⋆ Eq (keyBs.At keyPtr) ⋆
      Eq (nonceBs.At noncePtr) ⋆ R) m1 := by fperm hm1
  rw [hAtS] at h1; frecipe sc
  refine ⟨tag0, otk, (chacha20BlockBytes keyBs 0#32 nonceBs).drop 32 ++ tail8, aadBs, ctBs,
    Eq (keyBs.At keyPtr) ⋆ Eq (nonceBs.At noncePtr) ⋆
      R, htag0L, hotkL, hscr40L, haadLt, hctLt, hal, hcl,
    by fperm h1, fun scr40' m2 hscr40'L hm2 => hk scr40' m2 hscr40'L
      (by dsimp only [otk] at hm2; fperm hm2)⟩
private theorem poly1305_finish_post {pout pkey pmsg : B64} {Q : Post [i64]} {X : XPost} {m}
    {tag0 blk keyBs msgBs : Bytes} {h0 h1 h2 : B64} {R : MPred} (htag0L : tag0.length = 16)
    (hblkL : blk.length = 16) (hkey32 : keyBs.length = 32) (hh2 : h2.toNat ≤ 4) (hm : (array64 (pout
    + 16) [h0, h1, h2] ⋆ Eq (tag0.At pout) ⋆ Eq (blk.At (pout + 40)) ⋆ Eq (keyBs.At pkey) ⋆
      Eq (msgBs.At pmsg)
    ⋆ R) m) (hblks : poly1305AccVal h0 h1 h2 = poly1305Blocks (poly1305Clamp (leBytesToNat
    (keyBs.take 16))) 0 msgBs) (hQ : ∀ (rc : B64) (tagOut wsTail : Bytes) (m' : Mem 64),
    tagOut.length = 16 → wsTail.length = 40 → rc = 0#64 ∨ rc = 1#64 → (rc = 1#64 ↔ keyBs.length =
    32) → (rc = 1#64 → tagOut = poly1305_mac keyBs msgBs ∧ wsTail = List.replicate 40 0) →
    (Eq ((tagOut ++ wsTail).At pout) ⋆ Eq (keyBs.At pkey) ⋆ Eq (msgBs.At pmsg) ⋆
      R) m' → Q (rc, ()) m') : wp
    chaChaPolyEnv Q X (.call "poly1305_finish" (as := [i64, i64, i64]) (bs := []) (.var pout, .var
    (pout + 16), .var pkey, ()) fun _ => .call "memzero_bytes" (as := [i64, i64]) (bs := []) (.var
    (pout + 16), .imm 40, ()) fun _ => .ret (.imm 1, ())) m := by
  frecipe sc
  refine ⟨h0, h1, h2, tag0, keyBs, Eq (blk.At (pout + 40)) ⋆ Eq (msgBs.At pmsg) ⋆ R, hh2, htag0L,
    hkey32, by fperm hm, fun m3 hm3 => ?_⟩
  obtain ⟨st24, hst24L, hst24Eq⟩ := array64_3_eq_At_24 (p := pout + 16) (a := h0) (b := h1)
    (c := h2)
  let tagOut := natToLEBytes 16 ((poly1305AccVal h0 h1 h2 + leBytesToNat
    ((keyBs.drop 16).take 16)) % 2 ^ 128)
  have hstblkL : (st24 ++ blk).length = 40 := by rw [List.length_append, hst24L, hblkL]
  frecipe sc
  refine ⟨st24 ++ blk, Eq (tagOut.At pout) ⋆ Eq (keyBs.At pkey) ⋆ Eq (msgBs.At pmsg) ⋆ R,
    by rw [hstblkL]; omega, by rw [hstblkL]; rfl, by
      rw [eq_app_At (pout + 40) (nat_le64 (by rw [hst24L, hblkL]; omega))
        (by rw [hst24L, BitVec.add_assoc]; rfl), hst24Eq]; dsimp only [tagOut]; fperm hm3,
    fun m4 hm4 => ?_⟩
  rw [hstblkL] at hm4; rw [wp_ret]
  exact hQ 1#64 tagOut (List.replicate 40 0) m4 (natToLEBytes_length _ _) List.length_replicate
    (Or.inr rfl) ⟨fun _ => hkey32, fun _ => rfl⟩
    (fun _ => ⟨by unfold poly1305_mac; dsimp only; rw [← hblks], rfl⟩) (by
      rw [eq_app_At (pout + 16)
        (nat_le64 (by rw [natToLEBytes_length, List.length_replicate]; frecipe o))
        (by rw [natToLEBytes_length]; rfl)]
      fperm hm4)
private theorem poly1305_merge_msg {pmsg pt pout pkey h0 h1 h2 : B64} {msgBs msgPre msgTail tag0 blk
    keyBs : Bytes} {R : MPred} {m : Mem 64} (hm : (array64 (pout + 16) [h0, h1, h2] ⋆
      Eq (msgPre.At pmsg) ⋆ Eq (keyBs.At pkey) ⋆ (Eq (msgTail.At pt) ⋆ Eq (tag0.At pout) ⋆
      Eq (blk.At (pout + 40)) ⋆ R)) m)
    (hmsgSplit : Eq (msgBs.At pmsg) = (Eq (msgPre.At pmsg) ⋆
      Eq (msgTail.At pt))) : (array64 (pout + 16) [h0,
    h1, h2] ⋆ Eq (tag0.At pout) ⋆ Eq (blk.At (pout + 40)) ⋆ Eq (keyBs.At pkey) ⋆
      Eq (msgBs.At pmsg) ⋆ R) m := by
  rw [hmsgSplit]; fperm hm
public theorem chacha20XorCore_wp : ∀ args m Q X, chacha20XorCoreSpec args m Q X →
      Func.wp chaChaPolyEnv chacha20XorCoreBody args m Q X := by
  rintro ⟨pout, pks, pinp, ilen, pkn, ctr, ⟨⟩⟩ m Q X
    ⟨oldOut, oldKs, inBs, keyBs, nonceBs, R, houtL, hksL, hkeyL, hnonceL, hinLt, hilenEq, hm, hQ⟩
  let totBlks := inBs.length / 64; let Rkn := Eq (keyBs.At pkn) ⋆ Eq (nonceBs.At (pkn + 32)); let
    xorSt (db : Nat) (remOut ksCur : Bytes) (cout cinp clen : B64) (cctr : BitVec 32) (m' : Mem 64)
    : Prop := db * 64 ≤ inBs.length ∧ cout = pout + b64 (64 * db) ∧ cinp = pinp + b64 (64 * db) ∧
    clen = b64 (inBs.length - 64 * db) ∧ cctr = ctr + BitVec.ofNat 32 db ∧ remOut.length =
    inBs.length - 64 * db ∧ ksCur.length = 64 ∧
      (Eq ((chacha20_xor keyBs ctr nonceBs (inBs.take (64 *
        db)) ++ remOut).At pout) ⋆ Eq (ksCur.At pks) ⋆ Eq (inBs.At pinp) ⋆ Rkn ⋆ R) m'
  let tailPost : Tup Val [i64, i64, i64, i32] → MPred := fun (co, ci, cl, cc, ()) m' =>
    cl.toNat < 64 ∧ ∃ remOut ksCur, xorSt totBlks remOut ksCur co ci cl cc m'
  dsimp only [Func.spec, Func.wp, chacha20XorCoreBody]
  sym =>
    fsteps_nogrp
    tactic =>
      refine wp_loop_group (fun n xs m1 => n = 0 ∧ tailPost xs m1)
        (fun _ n ⟨cout, cinp, clen, cctr, ⟨⟩⟩ m1 _ ⟨_, hlt, remOut, ksCur, hle, hcout, hcinp,
          hclen, hcctr, hroL, hksCurL, hm1⟩ => ?_) (fun J hJ => ?_)
      · subst hcout hcinp hcctr; have hclN : clen.toNat = inBs.length - 64 * totBlks := by
          rw [hclen, BvBits.bv_toNat_ofNat_lt (by frecipe o)]
        have htotLe := Nat.mul_div_le inBs.length 64
        let outPre := chacha20_xor keyBs ctr nonceBs (inBs.take (64 * totBlks))
        have houtPreL : outPre.length = 64 * totBlks := by
          dsimp only [outPre]; rw [chacha20_xor_length, List.length_take_of_le htotLe]
        have hinSp := eq_At_split2 (p := pinp) (bs := inBs) (64 * totBlks) htotLe
          (Nat.le_of_lt hinLt)
        rw [eq_app_At (pout + b64 (64 * totBlks)) (a := outPre) (b := remOut)
          (by rw [houtPreL, hroL]; frecipe o) (by rw [houtPreL]), hinSp] at hm1
        dsimp only [Rkn, Blocks.get_here] at hm1 ⊢
        refine chacha20XorCore_tail_wp (hroL.trans hclN.symm) hksCurL
          (by rw [List.length_drop, hclN]) hkeyL hnonceL hlt
          (R := Eq (outPre.At pout) ⋆ Eq ((inBs.take (64 * totBlks)).At pinp) ⋆ R)
          (by fperm hm1) fun ks1 m2 hks1L hm2 => hQ ks1 m2 hks1L ?_
        rw [chacha20_xor_split_blocks totBlks inBs keyBs ctr nonceBs htotLe,
          eq_app_At (pout + b64 (64 * totBlks)) (a := outPre)
            (by rw [houtPreL, chacha20_xor_length, List.length_drop]; frecipe o)
            (by rw [houtPreL]), hinSp]; fperm hm2
      · sym =>
          fsteps_nogrp
          · tactic =>
              have hlenGe : 64 ≤ inBs.length := by
                rw [show BitVec.toNat (64 : B64) = 64 from rfl, hilenEq,
                  BvBits.bv_toNat_ofNat_lt hinLt] at hc; exact hc
              refine wp_loop_break_group tailPost (fun n (co1, ci, cl, cc, ()) m1 => ∃ d < totBlks,
                  n = totBlks - 1 - d ∧ ∃ remOut ksCur, xorSt d remOut ksCur co1 ci cl cc m1)
                (fun _ xs m' htp => by dsimp only [Blocks.get_here]; exact hJ 0 xs m' ⟨rfl, htp⟩)
                (fun B L n ⟨cout, cinp, clen, cctr, ⟨⟩⟩ m1 _ hL ⟨d, hdLt, hn, remOut, ksCur, hle,
                  hcout, hcinp, hclen, hcctr, hroL, hksCurL, hm1⟩ => ?_)
                (fun _ L _ hL => by
                  refine hL (totBlks - 1) (pout, pinp, ilen, ctr, ()) m
                    ⟨0, Nat.div_pos hlenGe (by decide), rfl, oldOut, oldKs, Nat.zero_le _,
                      (BitVec.add_zero pout).symm, (BitVec.add_zero pinp).symm,
                      by rw [Nat.mul_zero, Nat.sub_zero, hilenEq], (BitVec.add_zero ctr).symm,
                      by rw [Nat.mul_zero, Nat.sub_zero, houtL], hksL, ?_⟩
                  rw [Nat.mul_zero, List.take_zero,
                    show chacha20_xor keyBs ctr nonceBs [] = [] from rfl, List.nil_append]
                  dsimp only [Rkn]; fperm hm)
              subst hcout hcinp hcctr; dsimp only [Blocks.get_here]
              have hoff64 : 64 * d + 64 ≤ inBs.length := by
                have : d + 1 ≤ inBs.length / 64 := hdLt; frecipe o
              let outDone := chacha20_xor keyBs ctr nonceBs (inBs.take (64 * d))
              let outBlk := remOut.take 64; let remOut' := remOut.drop 64
              let inPre := inBs.take (64 * d); let inBlk := (inBs.drop (64 * d)).take 64
              let inPost := inBs.drop (64 * d + 64); let po1 := pout + b64 (64 * d)
              let po2 := pout + b64 (64 * d + 64); let pi1 := pinp + b64 (64 * d)
              let pi2 := pinp + b64 (64 * d + 64)
              have houtDoneL : outDone.length = 64 * d := by
                dsimp only [outDone]
                rw [chacha20_xor_length, List.length_take_of_le (by frecipe o)]
              have houtBlkL : outBlk.length = 64 := List.length_take_of_le (by frecipe o)
              have hinBlkL : inBlk.length = 64 :=
                List.length_take_of_le (by rw [List.length_drop]; frecipe o)
              have hremOut'L : remOut'.length = inBs.length - (64 * d + 64) := by
                dsimp only [remOut']; rw [List.length_drop, hroL]; frecipe o
              have hinSplit : Eq (inBs.At pinp) =
                  (Eq (inPre.At pinp) ⋆ Eq (inBlk.At pi1) ⋆ Eq (inPost.At pi2)) := by
                rw [eq_At_split3 (64 * d) 64 hoff64 (Nat.le_of_lt hinLt), List.drop_drop]
              rw [show Eq ((outDone ++ remOut).At pout) =
                  (Eq (outDone.At pout) ⋆ Eq (outBlk.At po1) ⋆ Eq (remOut'.At po2)) by
                rw [eq_app_At po1 (by rw [houtDoneL, hroL]; frecipe o) (by rw [houtDoneL]),
                  eq_At_split2 (p := po1) (bs := remOut) 64 (by frecipe o) (by frecipe o),
                    BitVec.add_assoc,
                  ← BitVec.ofNat_add, ← sep_assoc], hinSplit] at hm1
              dsimp only [Rkn] at hm1; frecipe sc
              let Rf := Eq (outDone.At pout) ⋆ Eq (remOut'.At po2) ⋆ Eq (inPre.At pinp) ⋆
                Eq (inPost.At pi2) ⋆ R
              refine ⟨ksCur, keyBs, nonceBs, Eq (outBlk.At po1) ⋆ Eq (inBlk.At pi1) ⋆
                Rf, hksCurL, hkeyL,
                hnonceL, by dsimp only [Rf]; fperm hm1, fun m2 hm2 => ?_⟩
              let ks1 := chacha20BlockBytes keyBs (ctr + BitVec.ofNat 32 d) nonceBs
              have hks1L : ks1.length = 64 := chacha20BlockBytes_length _ _ _
              refine wp_loop_group (fun n (_ : Tup Val []) m3 => n = 0 ∧
                  (Eq ((xorBytes inBlk ks1).At po1) ⋆ Eq (inBlk.At pi1) ⋆ Eq (ks1.At pks) ⋆ Rkn ⋆
                    Rf) m3)
                (fun _ _ _ m3 _ ⟨_, hm3⟩ => ?_)
                (fun J2 hJ2 => chacha20XorCore_wordXor_wp houtBlkL hks1L hinBlkL (R := Rkn ⋆ Rf)
                  (by dsimp only [ks1, po1, pi1, Rkn] at hm2 ⊢; fperm hm2) fun m3 hm3 =>
                  hJ2 0 () m3 ⟨rfl, by dsimp only [ks1, po1, pi1, Rkn] at hm3 ⊢; fperm hm3⟩)
              have hlenSub := bv64_sub64 (n := inBs.length) (k := d) (by frecipe o) (by frecipe o)
              have hstepDone : outDone ++ xorBytes inBlk ks1 =
                  chacha20_xor keyBs ctr nonceBs (inBs.take (64 * (d + 1))) := by
                rw [chacha20_xor_split_blocks d (inBs.take (64 * (d + 1))) keyBs ctr nonceBs
                    (by rw [List.length_take_of_le (by frecipe o)]; frecipe o), List.take_take,
                  Nat.min_eq_left (by frecipe o), List.drop_take,
                  show 64 * (d + 1) - 64 * d = 64 by frecipe o]
                exact congrArg (outDone ++ ·)
                  (chacha20_xor_le64 inBlk keyBs _ nonceBs (by frecipe o) (by frecipe o)).symm
              have hxorL : (xorBytes inBlk ks1).length = 64 := by
                rw [xorBytes_length_left _ _ (by frecipe o), hinBlkL]
              have hm3' : (Eq ((chacha20_xor keyBs ctr nonceBs (inBs.take (64 * (d + 1))) ++
                remOut').At pout) ⋆ Eq (ks1.At pks) ⋆ Eq (inBs.At pinp) ⋆ Rkn ⋆ R) m3 := by
                dsimp only [Rf] at hm3; rw [← hstepDone, eq_app3_At po1 po2 (a := outDone)
                  (b := xorBytes inBlk ks1) (c := remOut')
                  (by rw [houtDoneL, hxorL, hremOut'L]; frecipe o)
                  (by rw [houtDoneL]) (by rw [hxorL, BitVec.add_assoc, ← BitVec.ofNat_add]),
                  hinSplit]; fperm hm3
              dsimp only [Blocks.get_here]; subst hclen
              sym =>
                fsteps
                · tactic =>
                    rw [show BitVec.toNat (64 : B64) = 64 from rfl,
                      mod_sub64_eq (by frecipe o) (by frecipe o),
                      show inBs.length - 64 * d - 64 =
                        inBs.length - 64 * (d + 1) by frecipe o] at hc
                    have hdiv :=
                      Nat.div_le_div_right (c := 64) (by frecipe o : 64 * (d + 2) ≤ inBs.length)
                    rw [Nat.mul_div_cancel_left _ (by decide)] at hdiv
                    rw [bv64_add64 pout, bv64_add64 pinp, hlenSub, bv32_add1]
                    exact hL (totBlks - 1 - (d + 1)) _ _ (by frecipe o)
                      ⟨d + 1, by frecipe o, rfl, remOut', ks1, by frecipe o, rfl, rfl, rfl, rfl,
                        by rw [hremOut'L]; frecipe o, hks1L, hm3'⟩
                · tactic =>
                    rw [show BitVec.toNat (64 : B64) = 64 from rfl,
                      mod_sub64_eq (by frecipe o) (by frecipe o),
                      show inBs.length - 64 * d - 64 =
                        inBs.length - 64 * (d + 1) by frecipe o] at hc
                    have hltRem : inBs.length - 64 * (d + 1) < 64 := by frecipe o
                    have heqTot : d + 1 = totBlks := by
                      rw [show totBlks = (64 * (d + 1) + (inBs.length - 64 * (d + 1))) / 64 from
                        congrArg (· / 64) (by frecipe o), Nat.mul_add_div (by decide),
                        Nat.div_eq_of_lt hltRem]
                    rw [bv64_add64 pout, bv64_add64 pinp, hlenSub, bv32_add1]; rw [heqTot] at hm3' ⊢
                    refine ⟨?_, remOut', ks1, (Nat.mul_comm _ _ ▸ Nat.mul_div_le _ 64),
                      rfl, rfl, rfl, rfl, by rw [hremOut'L]; frecipe o, hks1L, hm3'⟩
                    rw [BvBits.bv_toNat_ofNat_lt (by frecipe o : inBs.length - 64 * totBlks < 2 ^
                      64),
                      ← heqTot]; exact hltRem
          · tactic =>
              have hlenLt : inBs.length < 64 := by
                rw [show BitVec.toNat (64 : B64) = 64 from rfl, hilenEq,
                  BvBits.bv_toNat_ofNat_lt hinLt] at hc; frecipe o
              have htot0 : totBlks = 0 := Nat.div_eq_of_lt hlenLt
              refine hJ 0 (pout, pinp, ilen, ctr, ()) m ⟨rfl,
                by rw [hilenEq, BvBits.bv_toNat_ofNat_lt hinLt]; exact hlenLt, oldOut, oldKs,
                by rw [htot0]; exact Nat.zero_le _,
                by rw [htot0, Nat.mul_zero]; exact (BitVec.add_zero pout).symm,
                  by rw [htot0, Nat.mul_zero]; exact (BitVec.add_zero pinp).symm,
                  by rw [htot0, Nat.mul_zero, Nat.sub_zero, hilenEq],
                  by rw [htot0, BitVec.add_zero],
                  by rw [htot0, Nat.mul_zero, Nat.sub_zero, houtL], hksL, ?_⟩
              rw [htot0, Nat.mul_zero, List.take_zero,
                show chacha20_xor keyBs ctr nonceBs [] = [] from rfl, List.nil_append]
              dsimp only [Rkn]; fperm hm
public theorem poly1305Mac_wp : ∀ args m Q X, poly1305MacEnvSpec args m Q X →
      Func.wp chaChaPolyEnv poly1305MacBody args m Q X := by
  rintro ⟨pout, pkey, klen, pmsg, mlen, ⟨⟩⟩ m Q X
    ⟨ws0, keyBs, msgBs, R, hws0L, hkeyLt, hmsgLt, hklenEq, hmlenEq, hm, hQ⟩
  dsimp only [Func.spec, Func.wp, poly1305MacBody]
  sym =>
    fsteps
    · tactic =>
        have hkey32 : keyBs.length = 32 := by
          have hk := congrArg BitVec.toNat hc
          rwa [hklenEq, show (32 : B64).toNat = 32 from rfl, BvBits.bv_toNat_ofNat_lt hkeyLt] at hk
        let tag0 := ws0.take 16; let st0 := (ws0.drop 16).take 24; let blk0 := (ws0.drop 16).drop 24
        have htag0L : tag0.length = 16 := List.length_take_of_le (by frecipe o)
        have hblk0L : blk0.length = 16 := by
          dsimp only [blk0]; rw [List.length_drop, List.length_drop, hws0L]
        have hwsSplit : Eq (ws0.At pout) = (Eq (tag0.At pout) ⋆ Eq (st0.At (pout + 16)) ⋆
            Eq (blk0.At (pout + 40))) := by
          rw [eq_At_split3 16 24 (by frecipe o) (nat_le64 (by frecipe o)),
            show b64 16 = 16 from rfl, show b64 (16 + 24) = 40 from rfl]
        have hst0L : st0.length = 24 := by
          dsimp only [st0]; rw [List.length_take_of_le (by rw [List.length_drop, hws0L]; frecipe o)]
        frecipe sc; refine ⟨st0, Eq (tag0.At pout) ⋆ Eq (blk0.At (pout + 40)) ⋆ Eq (keyBs.At pkey) ⋆
            Eq (msgBs.At pmsg) ⋆ R, nat_le64 (by frecipe o), by rw [hst0L]; rfl,
          by rw [hwsSplit] at hm; fperm hm, fun m1 hm1 => ?_⟩
        rw [hst0L, eq_replicate24_array64_0] at hm1
        obtain ⟨hnblkShift, hremShift, hshlShift, hremEqBv⟩ := feedPadded_shifts hmsgLt
        let nblk := msgBs.length / 16; let msgPre := msgBs.take (16 * nblk)
        let msgTail := msgBs.drop (16 * nblk); let pt := pmsg + b64 (16 * nblk)
        have hnblkToNat : (mlen >>> (4 : Nat)).toNat = nblk := hmlenEq ▸ hnblkShift
        have hpreL : msgPre.length = 16 * (mlen >>> (4 : Nat)).toNat :=
          hnblkToNat ▸ List.length_take_of_le (Nat.mul_div_le msgBs.length 16)
        have htailL : msgTail.length = msgBs.length % 16 := by
          have := Nat.div_add_mod msgBs.length 16
          dsimp only [msgTail, nblk]; rw [List.length_drop]; frecipe o
        have hmsgSplit : Eq (msgBs.At pmsg) = (Eq (msgPre.At pmsg) ⋆ Eq (msgTail.At pt)) :=
          eq_At_split2 (16 * nblk) (Nat.mul_div_le msgBs.length 16) (Nat.le_of_lt hmsgLt)
        sym =>
          fsteps
          tactic =>
            frecipe sc; refine ⟨0#64, 0#64, 0#64, msgPre, keyBs, Eq (msgTail.At pt) ⋆
                Eq (tag0.At pout) ⋆ Eq (blk0.At (pout + 40)) ⋆ R, Nat.zero_le 4,
              by rw [hkey32]; decide,
              by frecipe o, hpreL, by rw [hpreL, hnblkToNat]; frecipe o,
              by rw [hmsgSplit] at hm1; fperm hm1, fun h0 h1 h2 m2 hh2 hacc hm2 => ?_⟩
            rw [show poly1305AccVal 0#64 0#64 0#64 = 0 by simp only [poly1305AccVal]; rfl] at hacc
            have hremNat : (mlen &&& (15 : B64)).toNat = msgBs.length % 16 := hmlenEq ▸ hremShift
            have hshlEq := hmlenEq ▸ hshlShift; have hremEq := hmlenEq ▸ hremEqBv
            sym =>
              fsteps
              · tactic =>
                  have htailPos : 1 ≤ msgTail.length := by
                    have hnz : (mlen &&& (15 : B64)).toNat ≠ 0 :=
                      fun h0 => hc (BitVec.eq_of_toNat_eq h0)
                    frecipe o
                  have htailLt : msgTail.length < 16 := htailL ▸ Nat.mod_lt _ (by decide)
                  obtain ⟨b0, b1, hblkEq⟩ := eq_At_to_array64_2 hblk0L
                  rw [hblkEq] at hm2; frecipe sc
                  refine ⟨msgTail, b0, b1, array64 (pout + 16) [h0, h1, h2] ⋆ Eq (msgPre.At pmsg) ⋆
                      Eq (tag0.At pout) ⋆ Eq (keyBs.At pkey) ⋆ R, htailPos, htailLt,
                    by rw [hremEq, htailL], by decide, by rw [hshlEq]; fperm hm2,
                    fun lm0 lm1 m3 hlm hm3 => ?_⟩
                  rw [hshlEq] at hm3
                  sym =>
                    fsteps
                    tactic =>
                      frecipe sc
                      refine ⟨h0, h1, h2, keyBs, Eq (msgTail.At pt) ⋆ array64 (pout + 40)
                          [lm0, lm1] ⋆ Eq (msgPre.At pmsg) ⋆ Eq (tag0.At pout) ⋆ R, hh2,
                        by decide, by rw [hkey32]; decide, by rw [hkey32]; decide,
                        by fperm hm3, fun fh0 fh1 fh2 m4 hfh2 hfacc hm4 => ?_⟩
                      obtain ⟨blk1, hblk1L, hblk1Eq⟩ :=
                        array64_2_eq_At_16 (p := pout + 40) (a := lm0) (b := lm1)
                      have hblks : poly1305AccVal fh0 fh1 fh2 = poly1305Blocks
                          (poly1305Clamp (leBytesToNat (keyBs.take 16))) 0 msgBs := by
                        rw [← List.take_append_drop (16 * nblk) msgBs, poly1305Blocks_append _
                            msgPre msgTail 0 (by rw [hpreL, hnblkToNat, Nat.mul_mod_right]), ← hacc,
                          poly1305Blocks_chunk _ _ msgTail
                            (fun h => by rw [h] at htailPos; cases htailPos),
                          List.take_of_length_le (Nat.le_of_lt htailLt),
                          List.drop_eq_nil_of_le (Nat.le_of_lt htailLt), poly1305Blocks_nil,
                          poly1305BlockVal, hfacc, hlm]
                        congr 2; rw [show (0 : B64).toNat = 0 from rfl,
                          show (1 : B64).toNat = 1 from rfl]; frecipe o
                      rw [← hblk1Eq] at hm4; exact poly1305_finish_post htag0L hblk1L hkey32 hfh2
                        (poly1305_merge_msg (by fperm hm4) hmsgSplit) hblks hQ
              · tactic =>
                  have hmtNil : msgTail = [] := List.eq_nil_of_length_eq_zero (by
                    have h0 : (mlen &&& (15 : B64)).toNat = 0 := by rw [hc]; rfl
                    rw [hremNat] at h0; frecipe o)
                  have hmsgFull : msgPre = msgBs := by
                    have h := List.take_append_drop (16 * nblk) msgBs
                    change msgPre ++ msgTail = msgBs at h; rwa [hmtNil, List.append_nil] at h
                  exact poly1305_finish_post htag0L hblk0L hkey32 hh2
                    (poly1305_merge_msg hm2 hmsgSplit) (hmsgFull ▸ hacc) hQ
    · tactic =>
        have hkeyNe : keyBs.length ≠ 32 := fun h32 => hc (by rw [hklenEq, h32]; rfl)
        exact hQ 0#64 (ws0.take 16) (ws0.drop 16) m (List.length_take_of_le (by frecipe o))
          (by rw [List.length_drop, hws0L]) (Or.inl rfl)
          ⟨fun h => (by cases h), fun h => absurd h hkeyNe⟩ (fun h => by cases h)
          (by rwa [List.take_append_drop])
public theorem chacha20Xor_wp : ∀ args m Q X, chacha20XorEnvSpec args m Q X →
      Func.wp chaChaPolyEnv chacha20XorBody args m Q X := by
  rintro ⟨pout, pks, pknc, klen, pinp, ilen, ⟨⟩⟩ m Q X
    ⟨out0, ks0, kncBs, inBs, R, hout0L, hks0L, hkncLt, hinLt, hklenEq, hilenEq, hm, hQ⟩
  dsimp only [Func.spec, Func.wp, chacha20XorBody]
  sym =>
    fstep; fstep
    · ftactic =>
        have hknc48 : kncBs.length = 48 := by
          have hk := congrArg BitVec.toNat hc
          rwa [hklenEq, show (48 : B64).toNat = 48 from rfl, BvBits.bv_toNat_ofNat_lt hkncLt] at hk
        let keyBs := kncBs.take 32; let nonceBs := (kncBs.drop 32).take 12
        let ctrBs := (kncBs.drop 32).drop 12
        have hkeyL : keyBs.length = 32 := List.length_take_of_le (by frecipe o)
        have hnonceL : nonceBs.length = 12 :=
          List.length_take_of_le (by rw [List.length_drop, hknc48]; frecipe o)
        have hkncSplit : Eq (kncBs.At pknc) =
            (Eq (keyBs.At pknc) ⋆ Eq (nonceBs.At (pknc + 32)) ⋆ Eq (ctrBs.At (pknc + 44))) := by
          rw [eq_At_split3 32 12 (by frecipe o) (nat_le64 (by frecipe o)),
            show b64 32 = 32 from rfl, show b64 (32 + 12) = 44 from rfl]
        have hctrL : ctrBs.length = 4 := by
          dsimp only [ctrBs]; rw [List.length_drop, List.length_drop, hknc48]
        have hm0 : (array (t := i32) (pknc + 44) [u32FromLE ctrBs] ⋆ (Eq (out0.At pout) ⋆
            Eq (ks0.At pks) ⋆ Eq (inBs.At pinp) ⋆ Eq (keyBs.At pknc) ⋆ Eq (nonceBs.At (pknc + 32)) ⋆
              R)) m := by
          rw [hkncSplit, eq_At_to_array32_1 hctrL] at hm; fperm hm
      fstep; fstep using hm0
      tactic =>
        frecipe sc; refine ⟨out0, ks0, inBs, keyBs, nonceBs, Eq (ctrBs.At (pknc + 44)) ⋆ R, hout0L,
          hks0L, hkeyL, hnonceL, hinLt, hilenEq, by rw [hkncSplit] at hm; fperm hm,
          fun ks1 m1 hks1L hm1 => ?_⟩
        frecipe sc; refine ⟨ks1, Eq ((chacha20_xor keyBs (u32FromLE ctrBs) nonceBs inBs).At pout) ⋆
            Eq (inBs.At pinp) ⋆ Eq (keyBs.At pknc) ⋆ Eq (nonceBs.At (pknc + 32)) ⋆
              Eq (ctrBs.At (pknc + 44)) ⋆ R,
          nat_lt64 (by frecipe o), by rw [hks1L]; rfl, by fperm hm1, fun m2 hm2 => ?_⟩
        rw [hks1L] at hm2; rw [wp_ret]
        exact hQ 1#64 (chacha20_xor keyBs (u32FromLE ctrBs) nonceBs inBs) (List.replicate 64 0) m2
          (chacha20_xor_length _ _ _ _) List.length_replicate (Or.inr rfl)
          ⟨fun _ => hknc48, fun _ => rfl⟩
          (fun _ => ⟨by dsimp only [keyBs, nonceBs, ctrBs]; rw [List.drop_drop], rfl⟩)
          (by rw [hkncSplit]; fperm hm2)
    · fstep
      tactic =>
        have hne48 : kncBs.length ≠ 48 := fun h48 => hc (by rw [hklenEq, h48]; rfl)
        exact hQ 0#64 out0 ks0 m hout0L hks0L (Or.inl rfl)
          ⟨fun h => (by cases h), fun h => absurd h hne48⟩ (fun h => by cases h) hm
public theorem aeadSeal_wp : ∀ args m Q X, aeadSealEnvSpec args m Q X →
      Func.wp chaChaPolyEnv aeadSealBody args m Q X := by
  rintro ⟨pout, pkn, paad, alen, ppt, plen, ⟨⟩⟩ m Q X hspec
  dsimp only [Func.spec, Func.wp, aeadSealBody]
  sym =>
    fsteps
    · tactic =>
        rcases hspec with ⟨_, hq⟩ | ⟨_, _, _, ptBs, _, _, _, _, hptLe, _, _, hplen, _⟩; · exact hq
        unfold aeadMaxPtLen at hptLe
        rw [show BitVec.toNat (274877906880 : B64) = 274877906880 from rfl, hplen,
          BvBits.bv_toNat_ofNat_lt (show ptBs.length < 2 ^ 64 by frecipe o)] at hc; omega
    · tactic =>
        rcases hspec with ⟨htoo, _⟩ |
            ⟨ws0, knBs, aadBs, ptBs, R, hws0L, hknL, haadLt, hptLe, hwsLe, halEq, hplEq, hm, hQ⟩
        · exact False.elim (hc htoo)
        obtain ⟨hct0L, htag0L, hws64L, htail8L, hwsSplit⟩ :=
          eq_At_split4_ws (p := pout) ptBs.length 16 64 8 hws0L (hws0L ▸ hwsLe) hplEq.symm
        let keyBs := knBs.take 32; let nonceBs := knBs.drop 32
        have hkeyL : keyBs.length = 32 := List.length_take_of_le (by frecipe o)
        have hnonceL : nonceBs.length = 12 := by rw [List.length_drop, hknL]
        have hknSplit : Eq (knBs.At pkn) = (Eq (keyBs.At pkn) ⋆ Eq (nonceBs.At (pkn + 32))) :=
          eq_At_split2 32 (by frecipe o) (nat_le64 (by frecipe o))
        have hptLt64 : ptBs.length < 2 ^ 64 := by unfold aeadMaxPtLen at hptLe; frecipe o
        frecipe sc; refine ⟨_, _, ptBs, keyBs, nonceBs,
            Eq (((ws0.drop ptBs.length).take 16).At (pout + plen)) ⋆
            Eq ((((ws0.drop ptBs.length).drop 16).drop 64).At (pout + plen + 80)) ⋆
              Eq (aadBs.At paad) ⋆ R,
          hct0L, hws64L, hkeyL, hnonceL, hptLt64, hplEq,
          by rw [hwsSplit, hknSplit] at hm; fperm hm, fun ws1 m1 hws1L hm1 => ?_⟩
        let ct := chacha20_xor keyBs 1#32 nonceBs ptBs
        have hctL : ct.length = ptBs.length := chacha20_xor_length _ _ _ _
        refine aead_otk_mac_wp (tagPtr := pout + plen) (wsPtr := pout + plen + 16) (keyPtr := pkn)
          (noncePtr := pkn + 32) (aadPtr := paad) (alen := alen) (ctPtr := pout) (clen := plen)
          (R := Eq (ptBs.At ppt) ⋆
            R) htag0L hws1L htail8L hkeyL hnonceL haadLt (hctL ▸ hptLt64) halEq
          (by rw [hplEq, hctL]) (by
            rw [← show (pout + plen + 80 : B64) = pout + plen + 16 + 64 by
              simp only [BitVec.add_assoc]; rfl]; dsimp only [ct] at hm1 ⊢; fperm hm1)
          fun scr40' m3 hscr40'L hm3 => ?_
        let otk := aeadPoly1305Key keyBs nonceBs; let tag := poly1305_mac otk (aeadMacData aadBs ct)
        have hotkL : otk.length = 32 :=
          List.length_take_of_le (by rw [chacha20BlockBytes_length]; frecipe o)
        have hws72L : (otk ++ scr40').length = 72 := by rw [List.length_append, hotkL, hscr40'L]
        frecipe sc
        refine ⟨otk ++ scr40', Eq (ct.At pout) ⋆ Eq (tag.At (pout + plen)) ⋆ Eq (aadBs.At paad) ⋆
            Eq (keyBs.At pkn) ⋆ Eq (nonceBs.At (pkn + 32)) ⋆ Eq (ptBs.At ppt) ⋆ R, by frecipe o,
          by rw [hws72L]; rfl, ?_, fun m4 hm4 => ?_⟩
        · rw [eq_app_At (pout + plen + 16 + 32) (a := otk) (b := scr40') (nat_le64 (by frecipe o))
            (by rw [hotkL]; rfl)]; dsimp only [otk, tag] at hm3 ⊢; fperm hm3
        · rw [hws72L] at hm4; rw [wp_ret]; refine hQ m4 ?_
          rw [show aeadSealCombined keyBs nonceBs aadBs ptBs = ct ++ tag by rfl,
            eq_app3_At (pout + plen) (pout + plen + 16) (a := ct) (b := tag)
              (c := List.replicate 72 0)
              (by rw [hctL, poly1305_mac_length, List.length_replicate]; exact hwsLe)
              (by rw [hctL, hplEq]) (by rw [poly1305_mac_length]; rfl), hknSplit]; fperm hm4
public theorem aeadOpen_wp : ∀ args m Q X, aeadOpenEnvSpec args m Q X →
      Func.wp chaChaPolyEnv aeadOpenBody args m Q X := by
  rintro ⟨pout, pkn, paad, alen, pct, ctlen, ⟨⟩⟩ m Q X hspec
  dsimp only [Func.spec, Func.wp, aeadOpenBody]
  sym =>
    fsteps
    · tactic =>
        rcases hspec with ⟨_, hq⟩ | ⟨_, _, _, ctTagBs, ctLen, _, hctL, _, _, _, hctLe, _, _,
            hctlEq, _⟩; · exact hq
        unfold aeadMaxPtLen at hctLe
        rw [hctlEq, hctL, BvBits.bv_toNat_ofNat_lt (show ctLen + 16 < 2 ^ 64 by frecipe o),
          show BitVec.toNat (16 : B64) = 16 from rfl] at hc; omega
    · tactic =>
        rename_i hge16
        have hgeNat : 16 ≤ ctlen.toNat := by
          rw [show BitVec.toNat (16 : B64) = 16 from rfl] at hge16; frecipe o
        rw [show BitVec.toNat (16 : B64) = 16 from rfl, mod_sub64_eq hgeNat ctlen.isLt,
          show BitVec.toNat (274877906880 : B64) = aeadMaxPtLen from rfl] at hc
        rcases hspec with ⟨h1 | _, hq⟩ | ⟨_, _, _, ctTagBs, ctLen, _, hctTagL, _, _, _, hctLe, _, _,
            hctlEq, _⟩
        · exact absurd h1 (by frecipe o)
        · exact hq
        · unfold aeadMaxPtLen at hctLe hc
          rw [hctlEq, hctTagL,
            BvBits.bv_toNat_ofNat_lt (show ctLen + 16 < 2 ^ 64 by frecipe o)] at hc
          omega
    · tactic =>
        rename_i hge16
        have hgeNat : 16 ≤ ctlen.toNat := by
          rw [show BitVec.toNat (16 : B64) = 16 from rfl] at hge16; frecipe o
        rw [show BitVec.toNat (16 : B64) = 16 from rfl, mod_sub64_eq hgeNat ctlen.isLt,
          show BitVec.toNat (274877906880 : B64) = aeadMaxPtLen from rfl] at hc
        rcases hspec with ⟨h1 | h2, _⟩ | ⟨ws0, knBs, aadBs, ctTagBs, ctLen, R, hctTagL, hws0L,
            hknL, haadLt, hctLe, hwsLe, halEq, hctlEq, hm, hQ⟩
        · exact absurd h1 (by frecipe o)
        · omega
        have hctLt64 : ctLen + 16 < 2 ^ 64 := by unfold aeadMaxPtLen at hctLe; frecipe o
        have hsub16 : ctlen - 16 = b64 ctLen := BitVec.eq_of_toNat_eq (by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (show (16 : B64).toNat ≤ ctlen.toNat from
              hgeNat)), hctlEq, hctTagL, BvBits.bv_toNat_ofNat_lt hctLt64,
            BvBits.bv_toNat_ofNat_lt (show ctLen < 2 ^ 64 by frecipe o),
            show (16 : B64).toNat = 16 from rfl]; frecipe o)
        let ws72 := pout + (ctlen - 16); let calc_tag := ws72 + 72; let tag_in := pct + (ctlen - 16)
        let keyBs := knBs.take 32; let nonceBs := knBs.drop 32
        let ctBs := ctTagBs.take ctLen; let tagIn := ctTagBs.drop ctLen
        have hkeyL : keyBs.length = 32 := List.length_take_of_le (by frecipe o)
        have hnonceL : nonceBs.length = 12 := by dsimp only [nonceBs]; rw [List.length_drop, hknL]
        have hctBsL : ctBs.length = ctLen := List.length_take_of_le (by frecipe o)
        have htagInL : tagIn.length = 16 := by
          dsimp only [tagIn]; rw [List.length_drop, hctTagL]; frecipe o
        obtain ⟨hout0L, hks0L, htail8L, hcalc0L, hwsSplit⟩ :=
          eq_At_split4_ws (p := pout) ctLen 64 8 16 hws0L (hws0L ▸ hwsLe) hsub16.symm
        have hknSplit : Eq (knBs.At pkn) = (Eq (keyBs.At pkn) ⋆ Eq (nonceBs.At (pkn + 32))) :=
          eq_At_split2 32 (by frecipe o) (nat_le64 (by frecipe o))
        have hctSplit : Eq (ctTagBs.At pct) = (Eq (ctBs.At pct) ⋆ Eq (tagIn.At tag_in)) := by
          rw [eq_At_split2 ctLen (by frecipe o) (by frecipe o)]; dsimp only [tag_in]; rw [← hsub16]
        refine aead_otk_mac_wp (tagPtr := calc_tag) (wsPtr := ws72) (keyPtr := pkn)
          (noncePtr := pkn + 32) (aadPtr := paad) (alen := alen) (ctPtr := pct) (clen := ctlen - 16)
          (ctBs := ctBs) (R := Eq ((ws0.take ctLen).At pout) ⋆ Eq (tagIn.At tag_in) ⋆
            R) hcalc0L hks0L
          htail8L hkeyL hnonceL haadLt (by rw [hctBsL]; frecipe o) halEq (by rw [hsub16, hctBsL])
          (by rw [hwsSplit, hknSplit, hctSplit] at hm; dsimp only [ws72, calc_tag]
              rw [show b64 64 = 64 from rfl, show b64 (64 + 8) = 72 from rfl] at hm; fperm hm)
          fun scr40' m2 hscr40'L hm2 => ?_
        let otk := aeadPoly1305Key keyBs nonceBs
        let expTag := poly1305_mac otk (aeadMacData aadBs ctBs)
        have hotkL : otk.length = 32 :=
          List.length_take_of_le (by rw [chacha20BlockBytes_length]; frecipe o)
        have hexpTagL : expTag.length = 16 := poly1305_mac_length _ _
        let Rf : MPred := Eq (tagIn.At tag_in) ⋆ Eq (aadBs.At paad) ⋆ Eq (ctBs.At pct) ⋆
          Eq (keyBs.At pkn) ⋆
          Eq (nonceBs.At (pkn + 32)) ⋆ R
        frecipe sc; refine ⟨tagIn, expTag, Eq ((ws0.take ctLen).At pout) ⋆ Eq (otk.At ws72) ⋆
            Eq (scr40'.At (ws72 + 32)) ⋆ Eq (aadBs.At paad) ⋆ Eq (ctBs.At pct) ⋆ Eq (keyBs.At pkn) ⋆
            Eq (nonceBs.At (pkn + 32)) ⋆ R, htagInL, hexpTagL,
          by dsimp only [otk, expTag, ws72, calc_tag, tag_in] at hm2 ⊢; fperm hm2, fun m3 hm3 => ?_⟩
        let ks64_1 := otk ++ scr40'.take 32; let tail8_1 := scr40'.drop 32
        have hks64_1L : ks64_1.length = 64 := by
          dsimp only [ks64_1]; rw [List.length_append, hotkL, List.length_take_of_le (by frecipe o)]
        have htail8_1L : tail8_1.length = 8 := by
          dsimp only [tail8_1]; rw [List.length_drop, hscr40'L]
        have hAtKs64_1 : (Eq (otk.At ws72) ⋆ Eq (scr40'.At (ws72 + 32))) =
            (Eq (ks64_1.At ws72) ⋆ Eq (tail8_1.At (ws72 + 64))) := by
          rw [eq_app_At (ws72 + 32) (a := otk)
            (nat_le64 (by rw [hotkL,
              List.length_take_of_le (by frecipe o)]; frecipe o)) (by rw [hotkL]; rfl),
            eq_At_split2 (p := ws72 + 32) (bs :=
              scr40') 32 (by frecipe o) (nat_le64 (by frecipe o)),
            show b64 32 = 32 from rfl,
            show (ws72 + 32 + 32 : B64) = ws72 + 64 from by rw [BitVec.add_assoc]; rfl, sep_assoc]
        frecipe sc
        refine ⟨ws0.take ctLen, ks64_1, ctBs, keyBs, nonceBs, Eq (tail8_1.At (ws72 + 64)) ⋆
            Eq (expTag.At calc_tag) ⋆ Eq (tagIn.At tag_in) ⋆ Eq (aadBs.At paad) ⋆ R,
          hout0L.trans hctBsL.symm, hks64_1L, hkeyL, hnonceL, by rw [hctBsL]; frecipe o,
          by rw [hsub16, hctBsL], ?_, fun ks64_2 m4 hks64_2L hm4 => ?_⟩
        · have hm3s : ((Eq (otk.At ws72) ⋆ Eq (scr40'.At (ws72 + 32))) ⋆
          Eq ((ws0.take ctLen).At pout) ⋆
              Eq (expTag.At calc_tag) ⋆ Rf) m3 := by
            dsimp only [Rf, ws72, calc_tag, tag_in] at hm3 ⊢; fperm hm3
          rw [hAtKs64_1] at hm3s; dsimp only [Rf, ws72, calc_tag, tag_in] at hm3s ⊢; fperm hm3s
        · let decPt := chacha20_xor keyBs 1#32 nonceBs ctBs
          have hdecPtL : decPt.length = ctLen := (chacha20_xor_length _ _ _ _).trans hctBsL
          sym =>
            fsteps
            tactic =>
              frecipe sc; refine ⟨decPt, Eq (ks64_2.At ws72) ⋆ Eq (tail8_1.At (ws72 + 64)) ⋆
                  Eq (expTag.At calc_tag) ⋆ Rf, by frecipe o, by rw [hsub16, hdecPtL],
                by dsimp only [Rf, ws72, calc_tag, tag_in] at hm4 ⊢; fperm hm4, fun m5 hm5 => ?_⟩
              rw [show ((if ctEq16 tagIn expTag = true then 1#64 else 0#64) == 1) =
                ctEq16 tagIn expTag by cases ctEq16 tagIn expTag <;> rfl] at hm5
              let ws88 := ks64_2 ++ tail8_1 ++ expTag
              let ptOut := if ctEq16 tagIn expTag then decPt else List.replicate decPt.length 0
              have hws88L : ws88.length = 88 := by
                dsimp only [ws88]; rw [List.length_append, List.length_append, hks64_2L, htail8_1L,
                  hexpTagL]
              frecipe sc
              refine ⟨ws88, Eq (ptOut.At pout) ⋆ Rf, by frecipe o, by rw [hws88L]; rfl, ?_,
                fun m6 hm6 => ?_⟩
              · rw [eq_app3_At (ws72 + 64) calc_tag (a := ks64_2) (b := tail8_1) (c := expTag)
                  (nat_le64 (by frecipe o)) (by rw [hks64_2L]; rfl)
                  (by rw [htail8_1L]; dsimp only [calc_tag]; rw [BitVec.add_assoc]; rfl)]
                dsimp only [Rf, ws72, calc_tag, tag_in] at hm5 ⊢; fperm hm5
              · rw [hws88L] at hm6; rw [wp_ret]
                have hptOutL : ptOut.length = ctLen := by
                  dsimp only [ptOut]; split; exact hdecPtL; rw [List.length_replicate, hdecPtL]
                have hopenEq : aeadOpenCT keyBs nonceBs aadBs ctBs tagIn =
                    (ctEq16 tagIn expTag, ptOut) := by
                  unfold aeadOpenCT; rw [hctBsL, decide_eq_true hctLe]
                  dsimp only [ptOut, decPt, expTag, otk]; rw [hdecPtL]
                  cases ctEq16 tagIn (poly1305_mac (aeadPoly1305Key keyBs nonceBs)
                    (aeadMacData aadBs ctBs)) <;> rfl
                rw [hopenEq] at hQ; dsimp only at hQ; refine hQ m6 ?_; rw [eq_app_At ws72 (b :=
                  List.replicate 88 0) (by rw [hptOutL, List.length_replicate]; exact hwsLe)
                  (by rw [hptOutL]; dsimp only [ws72]; rw [hsub16]), hknSplit, hctSplit]
                dsimp only [Rf] at hm6; fperm hm6

private theorem chaChaPolyMod_allWf : ∀ fn ∈ chaChaPolyMod.fns, fn.Wf := by
  intro _ h
  simp only [chaChaPolyMod, chaChaPolyFns, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ctEq16Body_wf
  · exact memzeroBytesBody_wf
  · exact ctMaskBytesBody_wf
  · exact poly1305BlocksBody_wf
  · exact poly1305StepBlockBody_wf
  · exact poly1305HornerTailBody_wf
  · exact poly1305FinishBody_wf
  · exact poly1305FeedPaddedBody_wf
  · exact poly1305AeadMacBody_wf
  · exact chachaQrMemBody_wf
  · exact chacha20BlockBody_wf
  · exact chacha20XorCoreBody_wf
  · exact poly1305MacBody_wf
  · exact chacha20XorBody_wf
  · exact aeadSealBody_wf
  · exact aeadOpenBody_wf

/-- Closed `ModuleOk` functional certificate for all 16 functions in `chaChaPolyMod`. -/
public theorem chaChaPolyMod_ok : ModuleOk chaChaPolyEnv chaChaPolyMod :=
  Module.moduleOk_of_checkAcyclic chaChaPolyMod_checkAcyclic chaChaPolyMod_allWf
    (fun _ h xs m Q X hc => by
      simp only [chaChaPolyMod, chaChaPolyFns, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ctEq16_wp chaChaPolyEnv xs m Q X hc
      · exact memzeroBytes_wp chaChaPolyEnv xs m Q X hc
      · exact ctMaskBytes_wp chaChaPolyEnv xs m Q X hc
      · exact poly1305Blocks_wp chaChaPolyEnv xs m Q X hc
      · exact poly1305StepBlock_wp chaChaPolyEnv xs m Q X hc
      · exact poly1305HornerTail_wp chaChaPolyEnv xs m Q X hc
      · exact poly1305Finish_wp chaChaPolyEnv xs m Q X hc
      · exact poly1305FeedPadded_wp xs m Q X hc
      · exact poly1305AeadMac_wp xs m Q X hc
      · exact chachaQrMem_wp chaChaPolyEnv xs m Q X hc
      · exact chacha20Block_wp xs m Q X hc
      · exact chacha20XorCore_wp xs m Q X hc
      · exact poly1305Mac_wp xs m Q X hc
      · exact chacha20Xor_wp xs m Q X hc
      · exact aeadSeal_wp xs m Q X hc
      · exact aeadOpen_wp xs m Q X hc)

/-! ## 6. Compositional SmoothCT Noninterference & Closed `ModuleOkG` Certificate -/

private theorem bv_add_64_8 (x : BitVec 64) : x + 64#64 + 8#64 = x + 72#64 := by
  rw [BitVec.add_assoc]; rfl

private theorem at_to_reg {a : BitVec 64} {bs : List UInt8} {n : Nat} (hn : bs.length = n) :
    ∀ m, Eq (bs.At a) m → region a n m := fun _ h => ⟨bs, hn, h.symm⟩

local fc_recipe! csp := "repeat (rw [CtKit.wpGen_ct_let]; dsimp only [Op.wp, OpCode.wp, \
  OpCode.isDoitSafe, vals, Arg.val, lift1, lift2, lift3, liftCmp, Ty.hasFloat, Ty.isFloatTree, \
  CmpOp.evalBits]; refine ⟨by first | rfl | decide, ?_⟩)"

private theorem bv64_cugtl_maxPt {x : Nat} (hx : x < 2 ^ 64) :
    ((274877906880 : BitVec 64).ult (BitVec.ofNat 64 x)) = decide (aeadMaxPtLen < x) := by
  simpa only [show (274877906880 : BitVec 64) = BitVec.ofNat 64 aeadMaxPtLen from rfl] using
    bv64_ult_const_iff aeadMaxPtLen x (by unfold aeadMaxPtLen; omega) hx

/-- CT soundness of `poly1305_mac`. -/
public theorem poly1305Mac_ct_sound :
    ∀ args m tr Q X,
      chaChaPolyCtEnv.call "poly1305_mac" [i64, i64, i64, i64, i64] [i64] args m tr Q X →
      Func.wpGen ObsSem.ct chaChaPolyCtEnv poly1305MacBody args m tr Q X := by
  rintro ⟨tag_ws, key32, key_len, msg, msg_len, ⟨⟩⟩ m tr₀ Q X
    ⟨kLen, n, R, hkLt, hnLt, rfl, rfl, hm, hQ⟩
  revert tag_ws key32 msg hm hQ
  intro (tag_ws : BitVec 64) (key32 : BitVec 64) (msg : BitVec 64) hm hQ
  dsimp only [Func.wpGen, poly1305MacBody]
  frecipe csp
  rw [wpGen_ct_jnz_eq]; dsimp only [Arg.val]
  have hkEq : decide (BitVec.ofNat 64 kLen = 32) = decide (kLen = 32) :=
    bv64_beq_const_iff kLen 32 hkLt (by decide)
  rw [hkEq]
  refine ⟨fun hkT => ?_, fun hkF => ?_⟩
  · have hk32 : kLen = 32 := of_decide_eq_true hkT
    have hm32 := hm hk32
    let nb := n / 16
    let rem := n % 16
    have hnbEq : BitVec.ofNat 64 n >>> ((4#64).toNat % 64) = BitVec.ofNat 64 nb := by
      simpa only [BitVec.ofNat_eq_ofNat] using feedPadded_lshr4_nat hnLt
    have hremEq : BitVec.ofNat 64 n &&& 15#64 = BitVec.ofNat 64 rem := by
      simpa only [BitVec.ofNat_eq_ofNat] using (feedPadded_shifts hnLt).2.2.2
    have hoffEq : BitVec.ofNat 64 nb <<< ((4#64).toNat % 64) = BitVec.ofNat 64 (16 * nb) := by
      simpa only [BitVec.ofNat_eq_ofNat] using feedPadded_shl4_nat (by omega)
    have hregTag : region tag_ws 56 =
        (region tag_ws 16 ⋆ region (tag_ws + 16#64) 24 ⋆ region (tag_ws + 40#64) 16) := by
      rw [show (56 : Nat) = 16 + 40 from rfl, region_split (le_pow64_of_le128 (by decide)),
        show (40 : Nat) = 24 + 16 from rfl, region_split (le_pow64_of_le128 (by decide)),
        show tag_ws + 16#64 + 24#64 = tag_ws + 40#64 from by rw [BitVec.add_assoc]; rfl,
        ← sep_assoc]
    have hregSt40 : region (tag_ws + 16#64) 40 =
        (region (tag_ws + 16#64) 24 ⋆ region (tag_ws + 40#64) 16) := by
      rw [show (40 : Nat) = 24 + 16 from rfl, region_split (le_pow64_of_le128 (by decide)),
        show tag_ws + 16#64 + 24#64 = tag_ws + 40#64 from by rw [BitVec.add_assoc]; rfl]
    have hregKey : region key32 32 = (region key32 16 ⋆ region (key32 + 16#64) 16) := by
      rw [show (32 : Nat) = 16 + 16 from rfl, region_split (le_pow64_of_le128 (by decide))]
    have hregMsg : region msg n =
        (region msg (16 * nb) ⋆ region (msg + BitVec.ofNat 64 (16 * nb)) rem) := by
      rw [show n = 16 * nb + rem by omega]
      exact region_split (by omega : 16 * nb + rem ≤ 2 ^ 64)
    frecipe csp
    apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
    try simp only [BitVec.ofNat_eq_ofNat]
    refine ⟨24, region tag_ws 16 ⋆ region (tag_ws + 40#64) 16 ⋆ region key32 32 ⋆
        region msg n ⋆ R,
      by decide, rfl,
      by rw [hregTag] at hm32; fperm hm32,
      fun m1 hm1 => ?_⟩
    dsimp only
    frecipe csp
    rw [hnbEq]
    apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
    try simp only [BitVec.ofNat_eq_ofNat]
    refine ⟨nb, region tag_ws 16 ⋆ region (tag_ws + 40#64) 16 ⋆ region (key32 + 16#64) 16 ⋆
        region (msg + BitVec.ofNat 64 (16 * nb)) rem ⋆ R,
      by omega, rfl,
      by rw [hregKey, hregMsg] at hm1; fperm hm1,
      fun m2 hm2 => ?_⟩
    dsimp only
    frecipe csp
    rw [hremEq]
    have hfinish : ∀ (mj : Mem 64) (trj : LeakTrace),
        (region tag_ws 16 ⋆ region (tag_ws + 16#64) 24 ⋆ region (tag_ws + 40#64) 16 ⋆
          region key32 32 ⋆ region msg n ⋆ R) mj →
        trj = tr₀ ++ [.branch (decide (kLen = 32))] ++ [.call "memzero_bytes"] ++
          memzeroBytesLeak (tag_ws + 16#64) 24 ++
          [.call "poly1305_blocks"] ++ poly1305BlocksLeak (tag_ws + 16#64) msg nb key32 ++
          [.branch (decide (rem ≠ 0))] ++
          (if rem ≠ 0 then
            [.call "poly1305_horner_tail"] ++
              poly1305HornerTailLeak (msg + BitVec.ofNat 64 (16 * nb)) rem (tag_ws + 40#64) ++
            [.load i64 (tag_ws + 40#64)] ++ [.load i64 (tag_ws + 40#64 + 8#64)] ++
              [.call "poly1305_step_block"] ++ poly1305StepBlockLeak (tag_ws + 16#64) key32
           else []) →
        wpGen ObsSem.ct chaChaPolyCtEnv Q X
          (.call "poly1305_finish" (as := [i64, i64, i64]) (bs := [])
            (Arg.var tag_ws, Arg.var (tag_ws + 16#64), Arg.var key32, ()) fun _ =>
            .call "memzero_bytes" (as := [i64, i64]) (bs := [])
              (Arg.var (tag_ws + 16#64), Arg.imm 40#64, ()) fun _ =>
              .ret (Arg.imm 1#64, ())) mj trj := by
      intro mj trj hmj htrj
      apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
      try simp only [BitVec.ofNat_eq_ofNat]
      refine ⟨region (tag_ws + 40#64) 16 ⋆ region msg n ⋆ R, by fperm hmj,
        fun m3 hm3 => ?_⟩
      frecipe csp
      apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
      try simp only [BitVec.ofNat_eq_ofNat]
      refine ⟨40, region tag_ws 16 ⋆ region key32 32 ⋆ region msg n ⋆ R,
        by decide, rfl,
        by have hm3a : (region tag_ws 16 ⋆ (region (tag_ws + 16#64) 24 ⋆
               region (tag_ws + 40#64) 16) ⋆ region key32 32 ⋆ region msg n ⋆ R) m3 := by fperm hm3
           rw [← hregSt40] at hm3a; fperm hm3a,
        fun m4 hm4 => ?_⟩
      dsimp only [wpGen, vals, Arg.val]
      have htr : trj ++ [.call "poly1305_finish"] ++
          poly1305FinishLeak tag_ws (tag_ws + 16#64) key32 ++
          [.call "memzero_bytes"] ++ memzeroBytesLeak (tag_ws + 16#64) 40 =
          tr₀ ++ poly1305MacLeak tag_ws key32 kLen msg n := by
        rw [htrj, hkT]
        simp only [poly1305MacLeak, hk32, beq_self_eq_true, ↓reduceIte, nb, rem,
          BitVec.ofNat_eq_ofNat, List.append_assoc, List.cons_append, List.nil_append]
      rw [htr]
      exact hQ 1#64 m4 (fun _ => by
        have hm4a : ((region tag_ws 16 ⋆ region (tag_ws + 16#64) 24 ⋆
            region (tag_ws + 40#64) 16) ⋆ region key32 32 ⋆ region msg n ⋆ R) m4 := by
          have hm4s : (region tag_ws 16 ⋆ (region (tag_ws + 16#64) 24 ⋆
              region (tag_ws + 40#64) 16) ⋆ region key32 32 ⋆ region msg n ⋆ R) m4 := by
            rw [← hregSt40]; fperm hm4
          fperm hm4s
        rw [← hregTag] at hm4a; fperm hm4a)
    rw [wpGen_ct_jnz_eq]; dsimp only [Arg.val]
    have hmoreEq : decide (BitVec.ofNat 64 rem ≠ 0#64) = decide (rem ≠ 0) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, ← bne_iff_ne, show 0#64 = (0 : B64) from rfl,
        bv64_bne_zero rem (by omega), decide_eq_true_eq]
    rw [hmoreEq]
    refine ⟨fun hrem => ?_, fun h0 => ?_⟩
    · have hremNe : rem ≠ 0 := of_decide_eq_true hrem
      have hremPos : 1 ≤ rem := by omega
      frecipe csp
      rw [hoffEq]
      apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
      try simp only [BitVec.ofNat_eq_ofNat]
      refine ⟨rem,
        region (tag_ws + 16#64) 24 ⋆ region msg (16 * nb) ⋆ region (key32 + 16#64) 16 ⋆
          region tag_ws 16 ⋆ region key32 16 ⋆ R,
        hremPos, by omega, rfl, by fperm hm2,
        fun m3 hm3 => ?_⟩
      have hm3T : (region (tag_ws + 40#64) 16 ⋆ (region (msg + BitVec.ofNat 64 (16 * nb)) rem ⋆
          region (tag_ws + 16#64) 24 ⋆ region msg (16 * nb) ⋆ region (key32 + 16#64) 16 ⋆
          region tag_ws 16 ⋆ region key32 16 ⋆ R)) m3 := by fperm hm3
      have h16 : 16 ≤ 2 ^ 64 := le_pow64_of_le64 (by decide)
      refine wpGen_ct_load_region (Or.inr (Or.inr rfl)) hm3T (off := 0)
        (by dsimp only [Arg.val]; rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero])
        (by decide) h16 fun _ => ?_
      frecipe csp
      refine wpGen_ct_load_region (Or.inr (Or.inr rfl)) hm3T (off := 8)
        rfl (by decide) h16 fun _ => ?_
      apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
      try simp only [BitVec.ofNat_eq_ofNat]
      refine ⟨region (msg + BitVec.ofNat 64 (16 * nb)) rem ⋆ region (tag_ws + 40#64) 16 ⋆
          region msg (16 * nb) ⋆ region (key32 + 16#64) 16 ⋆ region tag_ws 16 ⋆ R, by fperm hm3,
        fun m4 hm4 => ?_⟩
      have hm4' : (region tag_ws 16 ⋆ region (tag_ws + 16#64) 24 ⋆ region (tag_ws + 40#64) 16 ⋆
          region key32 32 ⋆ region msg n ⋆ R) m4 := by
        have hm4a : (region tag_ws 16 ⋆ region (tag_ws + 16#64) 24 ⋆
            region (tag_ws + 40#64) 16 ⋆
            (region key32 16 ⋆ region (key32 + 16#64) 16) ⋆
            (region msg (16 * nb) ⋆ region (msg + BitVec.ofNat 64 (16 * nb)) rem) ⋆ R) m4 := by
          fperm hm4
        rw [← hregKey, ← hregMsg] at hm4a; exact hm4a
      refine hfinish m4 _ hm4' ?_
      simp only [nb, rem, eq_true (by exact hremNe : n % 16 ≠ 0),
        decide_true, ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append]
    · have hrem0 : ¬ rem ≠ 0 := of_decide_eq_false h0
      have hm2' : (region tag_ws 16 ⋆ region (tag_ws + 16#64) 24 ⋆ region (tag_ws + 40#64) 16 ⋆
          region key32 32 ⋆ region msg n ⋆ R) m2 := by
        have hm2a : (region tag_ws 16 ⋆ region (tag_ws + 16#64) 24 ⋆
            region (tag_ws + 40#64) 16 ⋆
            (region key32 16 ⋆ region (key32 + 16#64) 16) ⋆
            (region msg (16 * nb) ⋆ region (msg + BitVec.ofNat 64 (16 * nb)) rem) ⋆ R) m2 := by
          fperm hm2
        rw [← hregKey, ← hregMsg] at hm2a; exact hm2a
      refine hfinish m2 _ hm2' ?_
      simp only [show ¬ n % 16 ≠ 0 from hrem0, ↓reduceIte, nb, rem,
        List.append_assoc, List.append_nil, List.cons_append, List.nil_append]
  · have hkNe : kLen ≠ 32 := of_decide_eq_false hkF
    frecipe csp
    dsimp only [wpGen, vals, Arg.val]
    have hbk : (kLen == 32) = false := Bool.eq_false_iff.mpr fun h => hkNe (beq_iff_eq.mp h)
    simpa only [poly1305MacLeak, hbk, Bool.false_eq_true, ↓reduceIte, hkF, List.append_assoc] using
      hQ 0 m (fun h => absurd h hkNe)

/-- `poly1305_mac` satisfies SmoothCT `Func.IsCT`. -/
public theorem poly1305Mac_isCT :
    Func.IsCT (Pub := BitVec 64 × BitVec 64 × Nat × BitVec 64 × Nat) (Sec := Mem 64)
      chaChaPolyCtEnv poly1305MacBody
      (fun (tag_ws, key32, kLen, msg, n) _ =>
        (tag_ws, key32, BitVec.ofNat 64 kLen, msg, BitVec.ofNat 64 n, ()))
      (fun _ m => m)
      (fun (tag_ws, key32, kLen, msg, n) m =>
        kLen < 2 ^ 64 ∧ n < 2 ^ 64 ∧
        (kLen = 32 → ∃ R, (region tag_ws 56 ⋆ region key32 32 ⋆ region msg n ⋆ R) m))
      (fun (tag_ws, key32, kLen, msg, n) => poly1305MacLeak tag_ws key32 kLen msg n) := by
  rintro ⟨tag_ws, key32, kLen, msg, n⟩ m tr₀ ⟨hk, hn, hm⟩
  by_cases h32 : kLen = 32
  · obtain ⟨R, hmR⟩ := hm h32
    exact poly1305Mac_ct_sound
      (tag_ws, key32, BitVec.ofNat 64 kLen, msg, BitVec.ofNat 64 n, ()) m tr₀ _ _
      ⟨kLen, n, R, hk, hn, rfl, rfl, fun _ => hmR, fun _ _ _ => rfl⟩
  · exact poly1305Mac_ct_sound
      (tag_ws, key32, BitVec.ofNat 64 kLen, msg, BitVec.ofNat 64 n, ()) m tr₀ _ _
      ⟨kLen, n, fun _ => False, hk, hn, rfl, rfl, fun h => absurd h h32, fun _ _ _ => rfl⟩

/-- CT soundness of `chacha20_xor`. -/
public theorem chacha20Xor_ct_sound :
    ∀ args m tr Q X,
      chaChaPolyCtEnv.call "chacha20_xor" [i64, i64, i64, i64, i64, i64] [i64] args m tr Q X →
      Func.wpGen ObsSem.ct chaChaPolyCtEnv chacha20XorBody args m tr Q X := by
  rintro ⟨out, ks64, knc48, knc_len, inp, len, ⟨⟩⟩ m tr₀ Q X
    ⟨kLen, n, R, hkLt, hnLt, rfl, rfl, hm, hQ⟩
  revert out ks64 knc48 inp hm hQ
  intro (out : BitVec 64) (ks64 : BitVec 64) (knc48 : BitVec 64) (inp : BitVec 64) hm hQ
  dsimp only [Func.wpGen, chacha20XorBody]
  frecipe csp
  rw [wpGen_ct_jnz_eq]; dsimp only [Arg.val]
  have hkEq : decide (BitVec.ofNat 64 kLen = 48) = decide (kLen = 48) :=
    bv64_beq_const_iff kLen 48 hkLt (by decide)
  rw [hkEq]
  refine ⟨fun hkT => ?_, fun hkF => ?_⟩
  · have hk48 : kLen = 48 := of_decide_eq_true hkT
    have hm48 := hm hk48
    have h48 : 48 ≤ 2 ^ 64 := le_pow64_of_le64 (by decide)
    have hregKnc : region knc48 48 = (region knc48 44 ⋆ region (knc48 + 44#64) 4) := by
      rw [show (48 : Nat) = 44 + 4 from rfl, region_split h48]
    have hmK : (region knc48 48 ⋆ (region out n ⋆ region ks64 64 ⋆ region inp n ⋆ R)) m := by
      fperm hm48
    frecipe csp
    refine wpGen_ct_load_region (Or.inr (Or.inl rfl)) hmK (off := 44) rfl (by decide) h48
      fun _ => ?_
    apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
    try simp only [BitVec.ofNat_eq_ofNat]
    refine ⟨n, region (knc48 + 44#64) 4 ⋆ R, hnLt, rfl,
      by rw [hregKnc] at hm48; fperm hm48,
      fun m1 hm1 => ?_⟩
    apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
    try simp only [BitVec.ofNat_eq_ofNat]
    refine ⟨64, region out n ⋆ region knc48 44 ⋆ region (knc48 + 44#64) 4 ⋆
        region inp n ⋆ R, le_pow64_of_le128 (by decide), rfl, by fperm hm1, fun m2 hm2 => ?_⟩
    dsimp only [wpGen, vals, Arg.val]
    have htr : tr₀ ++ [.branch true, .load i32 (knc48 + 44#64), .call "chacha20_xor_core"] ++
        chacha20XorCoreLeak out ks64 inp n knc48 ++
        [.call "memzero_bytes"] ++ memzeroBytesLeak ks64 64 =
        tr₀ ++ chacha20XorLeak out ks64 knc48 kLen inp n := by
      simp only [chacha20XorLeak, hk48, beq_self_eq_true, ↓reduceIte, BitVec.ofNat_eq_ofNat,
        List.append_assoc, List.cons_append, List.nil_append]
    rw [show tr₀ ++ [.branch (decide (kLen = 48))] ++ [.load i32 (knc48 + 44#64)] ++
        [.call "chacha20_xor_core"] ++ chacha20XorCoreLeak out ks64 inp n knc48 ++
        [.call "memzero_bytes"] ++ memzeroBytesLeak ks64 64 =
        tr₀ ++ chacha20XorLeak out ks64 knc48 kLen inp n by
      simpa only [hkT, List.append_assoc, List.cons_append, List.nil_append] using htr]
    exact hQ 1#64 m2 (fun _ => by
      have hm2a : ((region knc48 44 ⋆ region (knc48 + 44#64) 4) ⋆
          region out n ⋆ region ks64 64 ⋆ region inp n ⋆ R) m2 := by fperm hm2
      rw [← hregKnc] at hm2a; fperm hm2a)
  · have hkNe : kLen ≠ 48 := of_decide_eq_false hkF
    frecipe csp
    dsimp only [wpGen, vals, Arg.val]
    have hbk : (kLen == 48) = false := Bool.eq_false_iff.mpr fun h => hkNe (beq_iff_eq.mp h)
    simpa only [chacha20XorLeak, hbk, Bool.false_eq_true, ↓reduceIte, hkF, List.append_assoc] using
      hQ 0 m (fun h => absurd h hkNe)

/-- `chacha20_xor` satisfies SmoothCT `Func.IsCT`. -/
public theorem chacha20Xor_isCT :
    Func.IsCT (Pub := BitVec 64 × BitVec 64 × BitVec 64 × Nat × BitVec 64 × Nat)
      (Sec := Mem 64)
      chaChaPolyCtEnv chacha20XorBody
      (fun (out, ks64, knc48, kLen, inp, n) _ =>
        (out, ks64, knc48, BitVec.ofNat 64 kLen, inp, BitVec.ofNat 64 n, ()))
      (fun _ m => m)
      (fun (out, ks64, knc48, kLen, inp, n) m =>
        kLen < 2 ^ 64 ∧ n < 2 ^ 64 ∧
        (kLen = 48 →
          ∃ R, (region out n ⋆ region ks64 64 ⋆ region knc48 48 ⋆ region inp n ⋆ R) m))
      (fun (out, ks64, knc48, kLen, inp, n) => chacha20XorLeak out ks64 knc48 kLen inp n) := by
  rintro ⟨out, ks64, knc48, kLen, inp, n⟩ m tr₀ ⟨hk, hn, hm⟩
  by_cases h48 : kLen = 48
  · obtain ⟨R, hmR⟩ := hm h48
    exact chacha20Xor_ct_sound
      (out, ks64, knc48, BitVec.ofNat 64 kLen, inp, BitVec.ofNat 64 n, ()) m tr₀ _ _
      ⟨kLen, n, R, hk, hn, rfl, rfl, fun _ => hmR, fun _ _ _ => rfl⟩
  · exact chacha20Xor_ct_sound
      (out, ks64, knc48, BitVec.ofNat 64 kLen, inp, BitVec.ofNat 64 n, ()) m tr₀ _ _
      ⟨kLen, n, fun _ => False, hk, hn, rfl, rfl, fun h => absurd h h48, fun _ _ _ => rfl⟩

/-- CT soundness of `aead_chacha20_poly1305_seal` covering both RFC 8439 §2.8 overflow
rejection and full AEAD seal execution. -/
public theorem aeadSeal_ct_sound :
    ∀ args m tr Q X,
      chaChaPolyCtEnv.call "aead_chacha20_poly1305_seal" [i64, i64, i64, i64, i64, i64] [i64]
        args m tr Q X →
      Func.wpGen ObsSem.ct chaChaPolyCtEnv aeadSealBody args m tr Q X := by
  rintro ⟨out_ws, kn44, aad, aad_len, pt, pt_len, ⟨⟩⟩ m tr₀ Q X
    (⟨hov, hQ⟩ |
      ⟨aadLen, ptLen, R, haadLt, hptMax, hpt88Le, rfl, rfl, hm, hQ⟩)
  · dsimp only [Func.wpGen, aeadSealBody]
    frecipe csp
    rw [wpGen_ct_jnz_eq]; dsimp only [Arg.val]
    have hult : ((274877906880 : BitVec 64).ult pt_len) = true := by
      rw [show pt_len = BitVec.ofNat 64 pt_len.toNat from
          (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt pt_len.isLt])).symm,
        bv64_cugtl_maxPt pt_len.isLt]
      exact decide_eq_true hov
    rw [hult]
    refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
    frecipe csp
    dsimp only [wpGen, vals, Arg.val]
    simpa only [aeadSealLeakAux, hov, ↓reduceIte, List.append_assoc] using hQ 0
  · revert out_ws kn44 aad pt hm hQ
    intro (out_ws : BitVec 64) (kn44 : BitVec 64) (aad : BitVec 64) (pt : BitVec 64) hm hQ
    have hptLt : ptLen < 2 ^ 64 := by omega
    let tag_p := out_ws + BitVec.ofNat 64 ptLen
    let ws72 := tag_p + 16#64
    have hregWs : region out_ws (ptLen + 88) =
        (region out_ws ptLen ⋆ region tag_p 16 ⋆ region ws72 64 ⋆ region (ws72 + 64#64) 8) := by
      rw [region_split hpt88Le, show (88 : Nat) = 16 + 72 from rfl,
        region_split (le_pow64_of_le128 (by decide)), show (72 : Nat) = 64 + 8 from rfl,
        region_split (le_pow64_of_le128 (by decide))]
      dsimp only [tag_p, ws72]; rw [← sep_assoc, ← sep_assoc]
    have hregWs72 : region ws72 72 = (region ws72 64 ⋆ region (ws72 + 64#64) 8) := by
      rw [show (72 : Nat) = 64 + 8 from rfl, region_split (le_pow64_of_le128 (by decide))]
    have hregKn : region kn44 44 = (region kn44 32 ⋆ region (kn44 + 32#64) 12) := by
      rw [show (44 : Nat) = 32 + 12 from rfl, region_split (le_pow64_of_le64 (by decide))]
    dsimp only [Func.wpGen, aeadSealBody]
    frecipe csp
    rw [wpGen_ct_jnz_eq]; dsimp only [Arg.val]
    have hok : ((274877906880 : BitVec 64).ult (BitVec.ofNat 64 ptLen)) = false := by
      rw [bv64_cugtl_maxPt hptLt]; exact decide_eq_false (Nat.not_lt_of_ge hptMax)
    rw [hok]
    refine ⟨fun h => False.elim (Bool.false_ne_true h), fun _ => ?_⟩
    frecipe csp
    apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
    try simp only [BitVec.ofNat_eq_ofNat]
    refine ⟨ptLen,
      region tag_p 16 ⋆ region (ws72 + 64#64) 8 ⋆ region aad aadLen ⋆ R,
      hptLt, rfl,
      by rw [hregWs] at hm; dsimp only [tag_p, ws72] at hm ⊢; fperm hm,
      fun m1 hm1 => ?_⟩
    apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
    try simp only [BitVec.ofNat_eq_ofNat]
    refine ⟨region out_ws ptLen ⋆ region tag_p 16 ⋆ region (ws72 + 64#64) 8 ⋆
        region aad aadLen ⋆ region pt ptLen ⋆ R,
      by rw [hregKn] at hm1; dsimp only [tag_p, ws72] at hm1 ⊢; fperm hm1,
      fun m2 hm2 => ?_⟩
    apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
    try simp only [BitVec.ofNat_eq_ofNat]
    refine ⟨aadLen, ptLen,
      region kn44 44 ⋆ region pt ptLen ⋆ R,
      haadLt, hptLt, rfl, rfl,
      by have hm2' : ((region ws72 64 ⋆ region (ws72 + 64#64) 8) ⋆
           ((region kn44 32 ⋆ region (kn44 + 32#64) 12) ⋆
             region tag_p 16 ⋆ region aad aadLen ⋆ region out_ws ptLen ⋆
             region pt ptLen ⋆ R)) m2 := by
           dsimp only [tag_p, ws72] at hm2 ⊢; fperm hm2
         rw [← hregWs72, ← hregKn] at hm2'
         dsimp only [tag_p, ws72] at hm2' ⊢; fperm hm2',
      fun m3 hm3 => ?_⟩
    apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
    try simp only [BitVec.ofNat_eq_ofNat]
    refine ⟨72,
      region tag_p 16 ⋆ region out_ws ptLen ⋆ region aad aadLen ⋆
        region kn44 44 ⋆ region pt ptLen ⋆ R, le_pow64_of_le128 (by decide), rfl,
      by dsimp only [tag_p, ws72] at hm3 ⊢; fperm hm3, fun m4 hm4 => ?_⟩
    dsimp only [wpGen, vals, Arg.val]
    have hm4' : (region out_ws (ptLen + 88) ⋆ region kn44 44 ⋆
        region aad aadLen ⋆ region pt ptLen ⋆ R) m4 := by
      have hm4a : ((region out_ws ptLen ⋆ region tag_p 16 ⋆ region ws72 64 ⋆
          region (ws72 + 64#64) 8) ⋆
          region kn44 44 ⋆ region aad aadLen ⋆ region pt ptLen ⋆ R) m4 := by
        have hm4s : (region ws72 72 ⋆ region tag_p 16 ⋆ region out_ws ptLen ⋆
            region aad aadLen ⋆ region kn44 44 ⋆ region pt ptLen ⋆ R) m4 := by
          dsimp only [tag_p, ws72]; fperm hm4
        rw [hregWs72] at hm4s; fperm hm4s
      rw [← hregWs] at hm4a; fperm hm4a
    have htr : tr₀ ++ [.branch false, .call "chacha20_xor_core"] ++
        chacha20XorCoreLeak out_ws ws72 pt ptLen kn44 ++
        [.call "chacha20_block"] ++ chacha20BlockLeak ws72 kn44 (kn44 + 32#64) ++
        [.call "poly1305_aead_mac"] ++
        poly1305AeadMacLeak tag_p ws72 aad aadLen out_ws ptLen ++
        [.call "memzero_bytes"] ++ memzeroBytesLeak ws72 72 =
        tr₀ ++ aeadSealLeakAux out_ws kn44 aad aadLen pt ptLen := by
      have hnot : ¬ aeadMaxPtLen < ptLen := Nat.not_lt_of_ge hptMax
      simp only [aeadSealLeakAux, hnot, ↓reduceIte, tag_p, ws72, BitVec.ofNat_eq_ofNat,
        List.append_assoc, List.cons_append, List.nil_append]
    rw [show tr₀ ++ [.branch false] ++ [.call "chacha20_xor_core"] ++
        chacha20XorCoreLeak out_ws ws72 pt ptLen kn44 ++
        [.call "chacha20_block"] ++ chacha20BlockLeak ws72 kn44 (kn44 + 32#64) ++
        [.call "poly1305_aead_mac"] ++
        poly1305AeadMacLeak tag_p ws72 aad aadLen out_ws ptLen ++
        [.call "memzero_bytes"] ++ memzeroBytesLeak ws72 72 =
        tr₀ ++ aeadSealLeakAux out_ws kn44 aad aadLen pt ptLen by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using htr]
    exact hQ 1#64 m4 hm4'

/-- `aead_chacha20_poly1305_seal` satisfies SmoothCT `Func.IsCT`: secret keys, nonces, AAD bytes,
and plaintexts cannot influence the exact microarchitectural leakage trace! -/
public theorem aeadSeal_isCT :
    Func.IsCT (Pub := AeadSealPub) (Sec := Mem 64)
      chaChaPolyCtEnv aeadSealBody
      (fun p _ =>
        (p.out_ws, p.kn44, p.aad, BitVec.ofNat 64 p.aadLen, p.pt, BitVec.ofNat 64 p.ptLen, ()))
      (fun _ m => m)
      (fun p m => p.aadLen < 2 ^ 64 ∧ p.ptLen ≤ aeadMaxPtLen ∧ p.ptLen + 88 ≤ 2 ^ 64 ∧
        ∃ R, (region p.out_ws (p.ptLen + 88) ⋆ region p.kn44 44 ⋆
          region p.aad p.aadLen ⋆ region p.pt p.ptLen ⋆ R) m)
      aeadSealLeak := by
  rintro p m tr₀ ⟨haadLt, hptMax, hpt88Le, R, hm⟩
  exact aeadSeal_ct_sound _ m tr₀ _ _
    (Or.inr ⟨p.aadLen, p.ptLen, R, haadLt, hptMax, hpt88Le, rfl, rfl, hm, fun _ _ _ => rfl⟩)

/-- Two-run secret-input noninterference for `aead_chacha20_poly1305_seal`. -/
public theorem aeadSeal_noninterference (p : AeadSealPub) {m₁ m₂ : Mem 64}
    (hv₁ : p.aadLen < 2 ^ 64 ∧ p.ptLen ≤ aeadMaxPtLen ∧ p.ptLen + 88 ≤ 2 ^ 64 ∧
      ∃ R, (region p.out_ws (p.ptLen + 88) ⋆ region p.kn44 44 ⋆
        region p.aad p.aadLen ⋆ region p.pt p.ptLen ⋆ R) m₁)
    (hv₂ : p.aadLen < 2 ^ 64 ∧ p.ptLen ≤ aeadMaxPtLen ∧ p.ptLen + 88 ≤ 2 ^ 64 ∧
      ∃ R, (region p.out_ws (p.ptLen + 88) ⋆ region p.kn44 44 ⋆
        region p.aad p.aadLen ⋆ region p.pt p.ptLen ⋆ R) m₂) :
    ∃ L : LeakTrace,
      aeadSealBody.wpGen ObsSem.ct chaChaPolyCtEnv
        (p.out_ws, p.kn44, p.aad, BitVec.ofNat 64 p.aadLen, p.pt, BitVec.ofNat 64 p.ptLen, ())
        m₁ [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      aeadSealBody.wpGen ObsSem.ct chaChaPolyCtEnv
        (p.out_ws, p.kn44, p.aad, BitVec.ofNat 64 p.aadLen, p.pt, BitVec.ofNat 64 p.ptLen, ())
        m₂ [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference (pub := p) aeadSeal_isCT hv₁ hv₂

/-- CT soundness of `aead_chacha20_poly1305_open` covering both short/overflow rejection and
full authenticated decryption. -/
public theorem aeadOpen_ct_sound :
    ∀ args m tr Q X,
      chaChaPolyCtEnv.call "aead_chacha20_poly1305_open" [i64, i64, i64, i64, i64, i64] [i64]
        args m tr Q X →
      Func.wpGen ObsSem.ct chaChaPolyCtEnv aeadOpenBody args m tr Q X := by
  rintro ⟨out_ws, kn44, aad, aad_len, ct_tag, ct_tag_len, ⟨⟩⟩ m tr₀ Q X
    (⟨hbad, hQ⟩ |
      ⟨aadLen, ctLen, R, haadLt, hctMax, hct88Le, rfl, rfl, hm, hQ⟩)
  · dsimp only [Func.wpGen, aeadOpenBody]
    frecipe csp
    rw [wpGen_ct_jnz_eq]; dsimp only [Arg.val]
    have hult16 : (ct_tag_len.ult 16) = decide (ct_tag_len.toNat < 16) := by
      rw [Bool.eq_iff_iff, BitVec.ult_iff_toNat_lt, decide_eq_true_eq]
      rfl
    rw [hult16]
    refine ⟨fun hlt => ?_, fun hge => ?_⟩
    · have hlt16 : ct_tag_len.toNat < 16 := of_decide_eq_true hlt
      frecipe csp
      dsimp only [wpGen, vals, Arg.val]
      simpa only [aeadOpenLeakAux, hlt16, ↓reduceIte, decide_true, List.append_assoc] using hQ 0
    · have hge16 : 16 ≤ ct_tag_len.toNat := by
        have := of_decide_eq_false hge; omega
      have hov : aeadMaxPtLen < ct_tag_len.toNat - 16 := by
        rcases hbad with h1 | h2 <;> omega
      have hsubToNat : (ct_tag_len - 16).toNat = ct_tag_len.toNat - 16 := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simpa using hge16))]
        rfl
      frecipe csp
      rw [wpGen_ct_jnz_eq]; dsimp only [Arg.val]
      have hlong : ((274877906880 : BitVec 64).ult (ct_tag_len - 16)) = true := by
        rw [show (ct_tag_len - 16) = BitVec.ofNat 64 (ct_tag_len - 16).toNat from
            (BitVec.eq_of_toNat_eq (by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ct_tag_len - 16).isLt])).symm,
          hsubToNat, bv64_cugtl_maxPt (by omega)]
        exact decide_eq_true hov
      rw [hlong]
      refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
      frecipe csp
      dsimp only [wpGen, vals, Arg.val]
      have hnot16 : ¬ ct_tag_len.toNat < 16 := by omega
      simpa only [aeadOpenLeakAux, hnot16, hov, ↓reduceIte, decide_false, List.append_assoc,
        List.cons_append, List.nil_append] using hQ 0
  · revert out_ws kn44 aad ct_tag hm hQ
    intro (out_ws : BitVec 64) (kn44 : BitVec 64) (aad : BitVec 64) (ct_tag : BitVec 64) hm hQ
    have hctTagLt : ctLen + 16 < 2 ^ 64 := by omega
    have hctLt : ctLen < 2 ^ 64 := by omega
    have hnotShort : ((BitVec.ofNat 64 (ctLen + 16)).ult 16) = false := by
      rw [show (16 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
        bv64_ult_const_iff (ctLen + 16) 16 hctTagLt (by decide)]
      exact decide_eq_false (by omega)
    have hsub16 : BitVec.ofNat 64 (ctLen + 16) - 16 = BitVec.ofNat 64 ctLen := by
      rw [show BitVec.ofNat 64 (ctLen + 16) = BitVec.ofNat 64 ctLen + 16 from
        BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hctTagLt, Nat.mod_eq_of_lt hctLt]),
        BitVec.add_sub_cancel]
    have hnotLong : ((274877906880 : BitVec 64).ult (BitVec.ofNat 64 ctLen)) = false := by
      rw [bv64_cugtl_maxPt hctLt]; exact decide_eq_false (Nat.not_lt_of_ge hctMax)
    let tag_in := ct_tag + BitVec.ofNat 64 ctLen
    let ws72 := out_ws + BitVec.ofNat 64 ctLen
    let calc_tag := ws72 + 72#64
    have hregCt : region ct_tag (ctLen + 16) = (region ct_tag ctLen ⋆ region tag_in 16) :=
      region_split (Nat.le_of_lt hctTagLt)
    have hregWs : region out_ws (ctLen + 88) =
        (region out_ws ctLen ⋆ region ws72 64 ⋆ region (ws72 + 64#64) 8 ⋆
          region calc_tag 16) := by
      rw [region_split hct88Le, show (88 : Nat) = 64 + 24 from rfl,
        region_split (le_pow64_of_le128 (by decide)), show (24 : Nat) = 8 + 16 from rfl,
        region_split (le_pow64_of_le64 (by decide))]
      dsimp only [ws72, calc_tag]; rw [bv_add_64_8, ← sep_assoc, ← sep_assoc]
    have hregWs72 : region ws72 72 = (region ws72 64 ⋆ region (ws72 + 64#64) 8) := by
      rw [show (72 : Nat) = 64 + 8 from rfl, region_split (le_pow64_of_le128 (by decide))]
    have hregWs88 :
        region ws72 88 = (region ws72 64 ⋆ region (ws72 + 64#64) 8 ⋆ region calc_tag 16) := by
      rw [show (88 : Nat) = 72 + 16 from rfl,
        region_split (le_pow64_of_le128 (by decide)), hregWs72]
    have hregKn : region kn44 44 = (region kn44 32 ⋆ region (kn44 + 32#64) 12) := by
      rw [show (44 : Nat) = 32 + 12 from rfl, region_split (le_pow64_of_le64 (by decide))]
    dsimp only [Func.wpGen, aeadOpenBody]
    frecipe csp
    rw [wpGen_ct_jnz_eq]; dsimp only [Arg.val]
    rw [hnotShort]
    refine ⟨fun h => False.elim (Bool.false_ne_true h), fun _ => ?_⟩
    frecipe csp
    rw [hsub16]
    rw [wpGen_ct_jnz_eq]; dsimp only [Arg.val]
    rw [hnotLong]
    refine ⟨fun h => False.elim (Bool.false_ne_true h), fun _ => ?_⟩
    frecipe csp
    apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
    try simp only [BitVec.ofNat_eq_ofNat]
    refine ⟨region out_ws ctLen ⋆ region (ws72 + 64#64) 8 ⋆ region calc_tag 16 ⋆
        region aad aadLen ⋆ region ct_tag ctLen ⋆ region tag_in 16 ⋆ R,
      by rw [hregWs, hregKn, hregCt] at hm
         dsimp only [ws72, calc_tag, tag_in] at hm ⊢; fperm hm,
      fun m1 hm1 => ?_⟩
    apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
    try simp only [BitVec.ofNat_eq_ofNat]
    refine ⟨aadLen, ctLen,
      region out_ws ctLen ⋆ region kn44 44 ⋆ region tag_in 16 ⋆ R,
      haadLt, hctLt, rfl, rfl,
      by have hm1' : ((region ws72 64 ⋆ region (ws72 + 64#64) 8) ⋆
           ((region kn44 32 ⋆ region (kn44 + 32#64) 12) ⋆
             region calc_tag 16 ⋆ region aad aadLen ⋆ region ct_tag ctLen ⋆
             region out_ws ctLen ⋆ region tag_in 16 ⋆ R)) m1 := by
           dsimp only [ws72, calc_tag, tag_in] at hm1 ⊢; fperm hm1
         rw [← hregWs72, ← hregKn] at hm1'
         dsimp only [ws72, calc_tag, tag_in] at hm1' ⊢; fperm hm1',
      fun m2 hm2 => ?_⟩
    apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
    try simp only [BitVec.ofNat_eq_ofNat]
    refine ⟨region out_ws ctLen ⋆ region ws72 72 ⋆ region aad aadLen ⋆
        region ct_tag ctLen ⋆ region kn44 44 ⋆ R,
      by dsimp only [ws72, calc_tag, tag_in] at hm2 ⊢; fperm hm2,
      fun rc m3 hm3 => ?_⟩
    apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
    try simp only [BitVec.ofNat_eq_ofNat]
    refine ⟨ctLen,
      region (ws72 + 64#64) 8 ⋆ region calc_tag 16 ⋆ region tag_in 16 ⋆
        region aad aadLen ⋆ R,
      hctLt, rfl,
      by rw [hregWs72] at hm3
         dsimp only [ws72, calc_tag, tag_in] at hm3 ⊢; fperm hm3,
      fun m4 hm4 => ?_⟩
    dsimp only
    frecipe csp
    apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
    try simp only [BitVec.ofNat_eq_ofNat]
    refine ⟨ctLen,
      region ws72 88 ⋆ region ct_tag (ctLen + 16) ⋆ region kn44 44 ⋆ region aad aadLen ⋆ R,
      hctLt, rfl,
      by have hm4' : (region out_ws ctLen ⋆
           ((region ws72 64 ⋆ region (ws72 + 64#64) 8 ⋆ region calc_tag 16) ⋆
             (region ct_tag ctLen ⋆ region tag_in 16) ⋆
             region kn44 44 ⋆ region aad aadLen ⋆ R)) m4 := by
           dsimp only [ws72, calc_tag, tag_in] at hm4 ⊢; fperm hm4
         rw [← hregWs88, ← hregCt] at hm4'
         fperm hm4',
      fun m5 hm5 => ?_⟩
    apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
    try simp only [BitVec.ofNat_eq_ofNat]
    refine ⟨88,
      region out_ws ctLen ⋆ region ct_tag (ctLen + 16) ⋆
        region kn44 44 ⋆ region aad aadLen ⋆ R, le_pow64_of_le128 (by decide), rfl,
      by dsimp only [ws72] at hm5 ⊢; fperm hm5, fun m6 hm6 => ?_⟩
    dsimp only [wpGen, vals, Arg.val]
    have hm6' : (region out_ws (ctLen + 88) ⋆ region kn44 44 ⋆
        region aad aadLen ⋆ region ct_tag (ctLen + 16) ⋆ R) m6 := by
      have hm6a : ((region out_ws ctLen ⋆ region ws72 64 ⋆ region (ws72 + 64#64) 8 ⋆
          region calc_tag 16) ⋆
          region kn44 44 ⋆ region aad aadLen ⋆ region ct_tag (ctLen + 16) ⋆ R) m6 := by
        have hm6s : (region ws72 88 ⋆ region out_ws ctLen ⋆ region ct_tag (ctLen + 16) ⋆
            region kn44 44 ⋆ region aad aadLen ⋆ R) m6 := by
          dsimp only [ws72, calc_tag, tag_in]; fperm hm6
        rw [hregWs88] at hm6s; fperm hm6s
      rw [← hregWs] at hm6a; fperm hm6a
    have htr : tr₀ ++ [.branch false, .branch false] ++
        [.call "chacha20_block"] ++ chacha20BlockLeak ws72 kn44 (kn44 + 32#64) ++
        [.call "poly1305_aead_mac"] ++
        poly1305AeadMacLeak calc_tag ws72 aad aadLen ct_tag ctLen ++
        [.call "ct_eq16"] ++ ctEq16Leak tag_in calc_tag ++
        [.call "chacha20_xor_core"] ++ chacha20XorCoreLeak out_ws ws72 ct_tag ctLen kn44 ++
        [.call "ct_mask_bytes"] ++ ctMaskBytesLeak out_ws ctLen ++
        [.call "memzero_bytes"] ++ memzeroBytesLeak ws72 88 =
        tr₀ ++ aeadOpenLeakAux out_ws kn44 aad aadLen ct_tag (ctLen + 16) := by
      have h16 : ¬ ctLen + 16 < 16 := by omega
      have hnot : ¬ aeadMaxPtLen < ctLen := Nat.not_lt_of_ge hctMax
      simp only [aeadOpenLeakAux, h16, ↓reduceIte, Nat.add_sub_cancel, hnot,
        tag_in, ws72, calc_tag, BitVec.ofNat_eq_ofNat, List.append_assoc,
        List.cons_append, List.nil_append]
    rw [show tr₀ ++ [.branch false] ++ [.branch false] ++
        [.call "chacha20_block"] ++ chacha20BlockLeak ws72 kn44 (kn44 + 32#64) ++
        [.call "poly1305_aead_mac"] ++
        poly1305AeadMacLeak calc_tag ws72 aad aadLen ct_tag ctLen ++
        [.call "ct_eq16"] ++ ctEq16Leak tag_in calc_tag ++
        [.call "chacha20_xor_core"] ++ chacha20XorCoreLeak out_ws ws72 ct_tag ctLen kn44 ++
        [.call "ct_mask_bytes"] ++ ctMaskBytesLeak out_ws ctLen ++
        [.call "memzero_bytes"] ++ memzeroBytesLeak ws72 88 =
        tr₀ ++ aeadOpenLeakAux out_ws kn44 aad aadLen ct_tag (ctLen + 16) by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using htr]
    exact hQ _ m6 hm6'

/-- `aead_chacha20_poly1305_open` satisfies SmoothCT `Func.IsCT`: secret keys, nonces,
ciphertexts, and **valid vs forged authentication tags** produce identical microarchitectural
leakage traces! -/
public theorem aeadOpen_isCT :
    Func.IsCT (Pub := AeadOpenPub) (Sec := Mem 64)
      chaChaPolyCtEnv aeadOpenBody
      (fun p _ =>
        (p.out_ws, p.kn44, p.aad, BitVec.ofNat 64 p.aadLen,
          p.ct_tag, BitVec.ofNat 64 (p.ctLen + 16), ()))
      (fun _ m => m)
      (fun p m => p.aadLen < 2 ^ 64 ∧ p.ctLen ≤ aeadMaxPtLen ∧ p.ctLen + 88 ≤ 2 ^ 64 ∧
        ∃ R, (region p.out_ws (p.ctLen + 88) ⋆ region p.kn44 44 ⋆
          region p.aad p.aadLen ⋆ region p.ct_tag (p.ctLen + 16) ⋆ R) m)
      aeadOpenLeak := by
  rintro p m tr₀ ⟨haadLt, hctMax, hct88Le, R, hm⟩
  exact aeadOpen_ct_sound _ m tr₀ _ _
    (Or.inr ⟨p.aadLen, p.ctLen, R, haadLt, hctMax, hct88Le, rfl, rfl, hm, fun _ _ _ => rfl⟩)

/-- Two-run secret-input & valid-vs-tampered-tag noninterference for
`aead_chacha20_poly1305_open`. -/
public theorem aeadOpen_noninterference (p : AeadOpenPub) {m₁ m₂ : Mem 64}
    (hv₁ : p.aadLen < 2 ^ 64 ∧ p.ctLen ≤ aeadMaxPtLen ∧ p.ctLen + 88 ≤ 2 ^ 64 ∧
      ∃ R, (region p.out_ws (p.ctLen + 88) ⋆ region p.kn44 44 ⋆
        region p.aad p.aadLen ⋆ region p.ct_tag (p.ctLen + 16) ⋆ R) m₁)
    (hv₂ : p.aadLen < 2 ^ 64 ∧ p.ctLen ≤ aeadMaxPtLen ∧ p.ctLen + 88 ≤ 2 ^ 64 ∧
      ∃ R, (region p.out_ws (p.ctLen + 88) ⋆ region p.kn44 44 ⋆
        region p.aad p.aadLen ⋆ region p.ct_tag (p.ctLen + 16) ⋆ R) m₂) :
    ∃ L : LeakTrace,
      aeadOpenBody.wpGen ObsSem.ct chaChaPolyCtEnv
        (p.out_ws, p.kn44, p.aad, BitVec.ofNat 64 p.aadLen,
          p.ct_tag, BitVec.ofNat 64 (p.ctLen + 16), ())
        m₁ [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      aeadOpenBody.wpGen ObsSem.ct chaChaPolyCtEnv
        (p.out_ws, p.kn44, p.aad, BitVec.ofNat 64 p.aadLen,
          p.ct_tag, BitVec.ofNat 64 (p.ctLen + 16), ())
        m₂ [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference (pub := p) aeadOpen_isCT hv₁ hv₂

/-- Conjoined functional correctness + DOIT constant-time theorem for
`aead_chacha20_poly1305_open` via `Func.wp_and_ct_conj` (`ObsSem.plain.prod ObsSem.ct`). -/
public theorem aeadOpen_functional_and_ct (p : AeadOpenPub)
    (ws0 knBs aadBs ctTagBs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hctTagL : ctTagBs.length = p.ctLen + 16) (hwsL : ws0.length = p.ctLen + 88)
    (hknL : knBs.length = 44) (haadL : aadBs.length = p.aadLen)
    (haadLt : p.aadLen < 2 ^ 64) (hctMax : p.ctLen ≤ aeadMaxPtLen)
    (hct88Le : p.ctLen + 88 ≤ 2 ^ 64)
    (hm : (Eq (ws0.At p.out_ws) ⋆ Eq (knBs.At p.kn44) ⋆
      Eq (aadBs.At p.aad) ⋆ Eq (ctTagBs.At p.ct_tag) ⋆ R) m) :
    aeadOpenBody.wpGen (ObsSem.plain.prod ObsSem.ct)
      ((WpEnvG.ofEnv chaChaPolyEnv).Prod chaChaPolyCtEnv)
      (p.out_ws, p.kn44, p.aad, BitVec.ofNat 64 p.aadLen,
        p.ct_tag, BitVec.ofNat 64 (p.ctLen + 16), ())
      m ((), [])
      (fun (rc, ()) m' w =>
        let (ok, ptOut) := aeadOpenCT (knBs.take 32) (knBs.drop 32) aadBs
          (ctTagBs.take p.ctLen) (ctTagBs.drop p.ctLen)
        rc = (if ok then 1#64 else 0#64) ∧
        (Eq ((ptOut ++ List.replicate 88 0).At p.out_ws) ⋆
          Eq (knBs.At p.kn44) ⋆ Eq (aadBs.At p.aad) ⋆ Eq (ctTagBs.At p.ct_tag) ⋆ R) m' ∧
        w.2 = aeadOpenLeak p)
      (fun _ _ _ _ _ => False) := by
  have hwp := aeadOpen_wp
    (p.out_ws, p.kn44, p.aad, BitVec.ofNat 64 p.aadLen,
      p.ct_tag, BitVec.ofNat 64 (p.ctLen + 16), ()) m
    (fun (rc, ()) m' =>
      let (ok, ptOut) := aeadOpenCT (knBs.take 32) (knBs.drop 32) aadBs
        (ctTagBs.take p.ctLen) (ctTagBs.drop p.ctLen)
      rc = (if ok then 1#64 else 0#64) ∧
      (Eq ((ptOut ++ List.replicate 88 0).At p.out_ws) ⋆
        Eq (knBs.At p.kn44) ⋆ Eq (aadBs.At p.aad) ⋆ Eq (ctTagBs.At p.ct_tag) ⋆ R) m')
    (fun _ _ _ _ => False)
    (Or.inr ⟨ws0, knBs, aadBs, ctTagBs, p.ctLen, R,
      hctTagL, hwsL, hknL, haadL ▸ haadLt, hctMax, hct88Le,
      by rw [haadL], by rw [hctTagL], hm,
      fun m' hm' => ⟨rfl, hm'⟩⟩)
  have hreg : p.aadLen < 2 ^ 64 ∧ p.ctLen ≤ aeadMaxPtLen ∧ p.ctLen + 88 ≤ 2 ^ 64 ∧
      ∃ R', (region p.out_ws (p.ctLen + 88) ⋆ region p.kn44 44 ⋆
        region p.aad p.aadLen ⋆ region p.ct_tag (p.ctLen + 16) ⋆ R') m := by
    refine ⟨haadLt, hctMax, hct88Le, R, ?_⟩
    sep_frame hm using [at_to_reg hwsL, at_to_reg hknL, at_to_reg haadL, at_to_reg hctTagL]
  have hcomb := CtKit.wp_and_ct_conj_false aeadOpenBody_wf hwp (aeadOpen_isCT p m [] hreg)
  exact Func.wpGen_conseq (ObsSem.prod_mono ObsSem.plain_mono ObsSem.ct_mono)
    (fun _ _ _ _ _ _ _ _ h => h) aeadOpenBody_wf
    (fun (rc, ()) _ _ ⟨⟨hrc, hm'⟩, htr⟩ => ⟨hrc, hm', htr⟩)
    (fun _ _ _ _ _ hf => hf) hcomb

/-- Closed `ModuleOkG ObsSem.ct chaChaPolyCtEnv chaChaPolyMod` certificate covering ALL `16/16`
functions in the ChaCha20-Poly1305 AEAD module with real microarchitectural leakage traces and
zero stub specifications (`S6-02`). -/
public theorem chaChaPolyMod_ct_ok : ModuleOkG ObsSem.ct chaChaPolyCtEnv chaChaPolyMod :=
  moduleOkG_of_checkAcyclic chaChaPolyMod_checkAcyclic chaChaPolyMod_allWf
    (fun _ h xs m tr Q X hc => by
      simp only [chaChaPolyMod, chaChaPolyFns, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ctEq16_ct_sound chaChaPolyCtEnv xs m tr Q X hc
      · exact memzeroBytes_ct_sound chaChaPolyCtEnv xs m tr Q X hc
      · exact ctMaskBytes_ct_sound chaChaPolyCtEnv xs m tr Q X hc
      · exact poly1305Blocks_ct_sound chaChaPolyCtEnv xs m tr Q X hc
      · exact poly1305StepBlock_ct_sound chaChaPolyCtEnv xs m tr Q X hc
      · exact poly1305HornerTail_ct_sound chaChaPolyCtEnv xs m tr Q X hc
      · exact poly1305Finish_ct_sound chaChaPolyCtEnv xs m tr Q X hc
      · exact poly1305FeedPadded_ct_sound xs m tr Q X hc
      · exact poly1305AeadMac_ct_sound xs m tr Q X hc
      · exact chachaQrMem_ct_sound chaChaPolyCtEnv xs m tr Q X hc
      · exact chacha20Block_ct_sound xs m tr Q X hc
      · exact chacha20XorCore_ct_sound xs m tr Q X hc
      · exact poly1305Mac_ct_sound xs m tr Q X hc
      · exact chacha20Xor_ct_sound xs m tr Q X hc
      · exact aeadSeal_ct_sound xs m tr Q X hc
      · exact aeadOpen_ct_sound xs m tr Q X hc)

end LeanQbe.T.Examples.Crypto.ChaChaPoly
