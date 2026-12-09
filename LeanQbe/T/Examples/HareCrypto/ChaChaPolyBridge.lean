/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.Frontend.Hare.CompileSound
public import LeanQbe.T.Frontend.Hare.Notation
public import LeanQbe.T.Examples.Crypto.ChaChaPoly.CoreProofs
public import LeanQbe.T.Native.Portable
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.WfLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.WPGenConjLemmas
import LeanQbe.T.Logic.C0Grind

/-!
# Verified CT-Free `ChaChaPoly` `ModuleOk` Bridge (`ChaChaPolyBridge`)

Arch-free (`0` X64/Arm64 imports, `<= std3`) functional `ModuleOk` certificate over
unmodified `LeanQbe.T.Examples.Crypto.ChaChaPoly.Program.chaChaPolyMod`.
-/
set_option autoImplicit false

namespace LeanQbe.T.Examples.HareCrypto.ChaChaPolyBridge
open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Frontend.Hare LeanQbe.T.Native LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Crypto.ChaChaPoly
open scoped LeanQbe.T.Frontend.Hare LeanQbe.T.C0Grind
local notation "b64" => BitVec.ofNat 64
local notation "B64" => BitVec 64
local notation "Bytes" => List UInt8
local notation "MPred" => Mem 64 → Prop
local macro "EA(" bs:term ", " p:term ")" : term => `(Eq (($bs).At ($p)))
local macro "step_call" : tactic =>
  `(tactic| (apply wp_call_direct; simp only [vals_cons, vals_nil, Arg.val_var, Arg.val_imm]))
private theorem nat_le64 {k : Nat} (hk : k ≤ 4096) : k ≤ 2 ^ 64 := Nat.le_trans hk (by decide)
private theorem nat_lt64 {k : Nat} (hk : k < 4096) : k < 2 ^ 64 := Nat.lt_of_lt_of_le hk (by decide)
private theorem nat_mul8_le64_of {n : Nat} (h : n = 8) : 8 * n ≤ 2 ^ 64 := by rw [h]; decide
private theorem sep_lc (A B C : MPred) : A ⋆ (B ⋆ C) = (B ⋆ (A ⋆ C)) := by
  rw [← sep_assoc, sep_comm A B, sep_assoc]
private theorem sep_ac_mp {A B : MPred} (h : A = B) {m : Mem 64} : A m → B m := (h ▸ ·)
private theorem bv64_add64 (x : B64) (k : Nat) :
    x + b64 (64 * k) + (64 : B64) = x + b64 (64 * (k + 1)) := by
  rw [BitVec.add_assoc, show (64 : B64) = b64 64 from rfl, ← BitVec.ofNat_add, Nat.mul_add,
    Nat.mul_one]
private theorem bv64_sub64 {n k : Nat} (hle : 64 ≤ n - 64 * k) (hn : n - 64 * k < 2 ^ 64) :
    b64 (n - 64 * k) - (64 : B64) = b64 (n - 64 * (k + 1)) := by
  apply BitVec.eq_of_toNat_eq
  have hleBv : b64 64 ≤ b64 (n - 64 * k) := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
      show (64 : Nat) % 2 ^ 64 = 64 from rfl]; exact hle
  rw [show (64 : B64) = b64 64 from rfl, BitVec.toNat_sub_of_le hleBv, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn, BitVec.toNat_ofNat, show (64 : Nat) % 2 ^ 64 = 64 from rfl,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n - 64 * (k + 1) < 2 ^ 64)]
  omega
private theorem bv32_add1 (x : BitVec 32) (k : Nat) :
    x + BitVec.ofNat 32 k + (1 : BitVec 32) = x + BitVec.ofNat 32 (k + 1) := by
  rw [BitVec.add_assoc, show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl, ← BitVec.ofNat_add]
private theorem bv64_ule_iff (a : Nat) {b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ule (b64 a) (b64 b) = true ↔ a ≤ b := by
  rw [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hb, decide_eq_true_iff]
private theorem bv64_step_ult {s j : Nat} {b : B64} (hlt : s * (j + 1) < 2 ^ 64) :
    b64 (s * j) + b64 s = b64 (s * (j + 1)) ∧ BitVec.ult (b64 (s * j) + b64 s) b =
      decide (s * (j + 1) < b.toNat) := by
  have heq : b64 (s * j) + b64 s = b64 (s * (j + 1)) := by
    rw [← BitVec.ofNat_add, Nat.mul_add, Nat.mul_one]
  refine ⟨heq, ?_⟩
  rw [heq, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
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
    (hoff : p + b64 a.length = off) : EA(a ++ b, p) = (EA(a, p) ⋆ EA(b, off)) := by
  rw [eq_append_At p a b hle, hoff]
private theorem eq_app3_At {p : B64} (p1 p2 : B64) {a b c : Bytes}
    (hle : a.length + b.length + c.length ≤ 2 ^ 64) (h1 : p + b64 a.length = p1)
    (h2 : p1 + b64 b.length = p2) : EA(a ++ b ++ c, p) = (EA(a, p) ⋆ EA(b, p1) ⋆ EA(c, p2)) := by
  rw [eq_app_At p2 (a := a ++ b) (by rw [List.length_append]; omega) (by rw [List.length_append,
    BitVec.ofNat_add, ← BitVec.add_assoc, h1, h2]), eq_app_At p1 (by omega) h1, sep_assoc]
private theorem eq_At_split2 {p : B64} {bs : Bytes} (k : Nat) (hk : k ≤ bs.length)
    (hle : bs.length ≤ 2 ^ 64) : EA(bs, p) = (EA(bs.take k, p) ⋆ EA(bs.drop k, p + b64 k)) := by
  conv => lhs; rw [← List.take_append_drop k bs]
  rw [eq_append_At p (bs.take k) (bs.drop k)
    (by rw [← List.length_append, List.take_append_drop]; exact hle), List.length_take_of_le hk]
public theorem eq_At_split3 {p : B64} {bs : Bytes} (a b : Nat) (hab : a + b ≤ bs.length)
    (hle : bs.length ≤ 2 ^ 64) : EA(bs, p) = (EA(bs.take a, p) ⋆ EA((bs.drop a).take b, p + b64 a)
      ⋆ EA((bs.drop a).drop b, p + b64 (a + b))) := by
  rw [eq_At_split2 a (by omega) hle, eq_At_split2 (p := p + b64 a) (bs := bs.drop a) b
    (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega), BitVec.add_assoc,
    ← BitVec.ofNat_add, ← sep_assoc]
private theorem u64ToLE_len (x : B64) : (u64ToLE x).length = 8 := natToLEBytes_length _ _
private theorem eq_At_to_array32_1 {p : B64} {bs : Bytes} (h4 : bs.length = 4) :
    EA(bs, p) = array (t := i32) p [u32FromLE bs] := by
  rw [array32_eq_At _ [u32FromLE bs] (by rw [List.length_singleton]; exact (by decide)),
    List.flatMap_singleton, u32ToLE_u32FromLE (by omega), List.take_of_length_le (by omega)]
private theorem eq_At_to_array64_2 {p : B64} {bs : Bytes} (h16 : bs.length = 16) :
    ∃ a b : B64, EA(bs, p) = array64 p [a, b] := by
  obtain ⟨hl, hf⟩ := bytesToWords64_spec 2 bs (by omega)
  rcases hw : bytesToWords64 2 bs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
  · rw [hw, List.length_nil] at hl; cases hl
  · rw [hw, List.length_cons, List.length_nil] at hl; cases hl
  · exact ⟨a, b, by rw [array64_eq_At _ [a, b]
      (by rw [List.length_cons, List.length_cons, List.length_nil]; decide), ← hf, hw]⟩
  · rw [hw, List.length_cons, List.length_cons, List.length_cons] at hl; omega
private theorem array64_2_eq_At_16 {p a b : B64} : ∃ bs : Bytes, bs.length = 16 ∧
    EA(bs, p) = array64 p [a, b] := ⟨[a, b].flatMap u64ToLE,
  by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
    u64ToLE_len],
  (array64_eq_At p _ (by rw [List.length_cons, List.length_cons, List.length_nil]; decide)).symm⟩
private theorem array64_3_eq_At_24 {p a b c : B64} : ∃ bs : Bytes, bs.length = 24 ∧
    EA(bs, p) = array64 p [a, b, c] := ⟨[a, b, c].flatMap u64ToLE,
  by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
    u64ToLE_len],
  (array64_eq_At p _
    (by rw [List.length_cons, List.length_cons, List.length_cons, List.length_nil]
        exact nat_le64 (by decide))).symm⟩
private theorem eq_replicate24_array64_0 (p : B64) : EA(List.replicate 24 0, p) =
    array64 p [0#64, 0#64, 0#64] := by rw [array64_eq_At p _ (by decide),
  show ([0#64, 0#64, 0#64] : List (B64)).flatMap u64ToLE = List.replicate 24 0 by decide]
private theorem chacha20XorAux_congr : ∀ f1 f2 (msg keyBs : Bytes) (ctr : BitVec 32)
    (nonceBs : Bytes), msg.length ≤ f1 → msg.length ≤ f2 →
      chacha20XorAux f1 keyBs ctr nonceBs msg = chacha20XorAux f2 keyBs ctr nonceBs msg
  | 0, f2, msg, _, _, _, h1, _ => by
      rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h1)]; cases f2 <;> rfl
  | _ + 1, 0, _, _, _, _, _, h2 => by
      rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h2)]; rfl
  | _ + 1, _ + 1, [], _, _, _, _, _ => rfl
  | f1 + 1, f2 + 1, b :: rest, keyBs, ctr, nonceBs, h1, h2 => by
      simp only [chacha20XorAux]; congr 1
      exact chacha20XorAux_congr f1 f2 ((b :: rest).drop 64) keyBs (ctr + 1#32) nonceBs
        (by rw [List.length_cons] at h1; rw [List.length_drop, List.length_cons]; omega)
        (by rw [List.length_cons] at h2; rw [List.length_drop, List.length_cons]; omega)
private theorem chacha20_xor_step (msg keyBs : Bytes) (ctr : BitVec 32) (nonceBs : Bytes)
    (hle : 64 ≤ msg.length) : chacha20_xor keyBs ctr nonceBs msg = xorBytes (msg.take 64)
      (chacha20BlockBytes keyBs ctr nonceBs) ++ chacha20_xor keyBs (ctr + 1#32) nonceBs
      (msg.drop 64) := by cases msg with | nil => exact absurd hle (by decide) | cons b rest =>
  unfold chacha20_xor; rw [List.length_cons]; simp only [chacha20XorAux]; congr 1
  exact chacha20XorAux_congr rest.length ((b :: rest).drop 64).length _ _ _ _
    (by simp only [List.length_drop, List.length_cons]; omega) (Nat.le_refl _)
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
    (hlt : clen.toNat < 64) (hm : (EA(remOut, cout) ⋆ EA(ks, pks) ⋆ EA(remIn, cinp) ⋆ R) m)
    (hQ : ∀ m', (EA(xorBytes remIn ks, cout) ⋆ EA(ks, pks) ⋆ EA(remIn, cinp) ⋆ R) m' → Q () m') :
    wp chaChaPolyEnv Q X (.group (fun _ => .cons (fun _ => .ret ()) .nil) fun Js =>
      .group (fun (Js₁ : Tup Cont [[i64]]) => .cons (fun p =>
        xorLoopBody i8 1 (.var clen) cinp pks cout p.fst Js₁.fst Js.fst) .nil)
      fun Js₁ => .jump Js₁.fst (.imm 0, ())) m := by
  have hxorL : (xorBytes remIn ks).length = remIn.length :=
    xorBytes_length_left _ _ (by omega)
  refine wp_loop_break_group
    (fun _ m' => (EA(xorBytes remIn ks, cout) ⋆ EA(ks, pks) ⋆ EA(remIn, cinp) ⋆ R) m')
    (fun n (idx, ()) m1 => ∃ j < clen.toNat, n = clen.toNat - 1 - j ∧ idx = b64 j ∧
      (EA(List.take j (xorBytes remIn ks) ++ List.drop j remOut, cout) ⋆
        (EA(ks, pks) ⋆ EA(remIn, cinp) ⋆ R)) m1) (fun _ ⟨⟩ m' hm' => by
      t_wp_unfold; exact hQ m' (sep_ac hm')) (fun B L n ⟨idx, ⟨⟩⟩ m1 hB hL ⟨j, hjLt, hn, hidx,
      hm1⟩ => ?_) (fun B L _ hL => by
      t_wp_unfold; exact hL (clen.toNat - 1) (0#64, ()) m ⟨0, hpos, rfl, rfl,
        by rw [List.take_zero, List.drop_zero, List.nil_append]; exact sep_ac hm⟩); subst hidx
  have hcurL : (List.take j (xorBytes remIn ks) ++ List.drop j remOut).length = clen.toNat := by
    rw [List.length_append, List.length_take_of_le (by omega), List.length_drop]; omega
  t_wp_unfold; rw [loadu8_At (base := cinp) (bs := remIn) (i := j) (by omega) (by omega)
    (R := EA(ks, pks) ⋆ EA(List.take j (xorBytes remIn ks) ++ List.drop j remOut, cout) ⋆ R)
    (sep_ac hm1), loadu8_At (base := pks) (bs := ks) (i := j) (by omega) (by omega) (R :=
    EA(List.take j (xorBytes remIn ks) ++ List.drop j remOut, cout) ⋆ EA(remIn, cinp) ⋆ R)
    (sep_ac hm1)]; t_wp_unfold
  have ⟨hok, hm2⟩ := storeu8_At (base := cout) (bs := List.take j (xorBytes remIn ks) ++ List.drop
      j remOut) (i := j) (BitVec.ofNat 8 remIn[j].toNat ^^^ BitVec.ofNat 8 ks[j].toNat)
    (by omega) (by omega) (sep_ac hm1 : (EA(List.take j (xorBytes remIn ks) ++ List.drop j remOut,
      cout) ⋆ (EA(ks, pks) ⋆ EA(remIn, cinp) ⋆ R)) m1)
  refine ⟨hok, ?_⟩; rw [show (List.take j (xorBytes remIn ks) ++ List.drop j remOut).set j
      (UInt8.ofNat (BitVec.ofNat 8 remIn[j].toNat ^^^ BitVec.ofNat 8 ks[j].toNat).toNat) = List.take
      (j + 1) (xorBytes remIn ks) ++ List.drop (j + 1) remOut by rw [uint8_bv8_xor,
      ← xorBytes_getElem remIn ks j (by omega) (by omega), take_append_drop_set (xorBytes remIn ks)
      remOut j (by omega) (by omega)]] at hm2
  obtain ⟨hjAdd, hultEq⟩ := bv64_step_ult (s := 1) (j := j) (b := clen) (by omega)
  simp only [Nat.one_mul, show (1#64 : B64) = 1 from rfl] at hjAdd hultEq
  refine ⟨fun hmore => ?_, fun hdone => ?_⟩
  · rw [hultEq, decide_eq_true_eq] at hmore; rw [hjAdd]
    exact hL (clen.toNat - 1 - (j + 1)) (b64 (j + 1), ()) _ (by omega) ⟨j + 1, hmore, rfl, rfl, hm2⟩
  · rw [hultEq, decide_eq_false_iff_not] at hdone; rw [show j + 1 = clen.toNat by omega,
      List.take_of_length_le (by omega), List.drop_of_length_le (by omega), List.append_nil] at hm2
    exact hB () _ (sep_ac hm2)
private theorem chacha20XorCore_wordXor_wp {cout pks cinp : B64} {out64 ks64 in64 : Bytes}
    {R : MPred} {Q : Post []} {X : XPost} {m : Mem 64} {J : Cont []} (houtL : out64.length = 64)
    (hksL : ks64.length = 64) (hinL : in64.length = 64) (hm : (EA(out64, cout) ⋆ EA(ks64, pks) ⋆
        EA(in64, cinp) ⋆ R) m) (hJ : ∀ m', (EA(xorBytes in64 ks64, cout) ⋆ EA(ks64, pks) ⋆
        EA(in64, cinp) ⋆ R) m' → J () m') : wp chaChaPolyEnv Q X (.group (fun (Js₂ : Tup
    Cont [[i64]]) => .cons (fun p => xorLoopBody i64 8 (.imm 64) cinp pks cout p.fst Js₂.fst J)
    .nil) fun Js₂ => .jump Js₂.fst (.imm 0, ())) m := by
  obtain ⟨hlO, hfO⟩ := bytesToWords64_spec 8 out64 (by omega)
  obtain ⟨hlK, hfK⟩ := bytesToWords64_spec 8 ks64 (by omega)
  obtain ⟨hlI, hfI⟩ := bytesToWords64_spec 8 in64 (by omega)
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
    (fun L hL => by t_wp_unfold; exact hL 7 (0#64, ()) m ⟨0, by decide, rfl, rfl, sep_ac hmArr⟩)
  subst hk; have hcurWL : (List.take j xorW ++ List.drop j outW).length = 8 := by
    rw [List.length_append, List.length_take_of_le (by omega), List.length_drop, hlO]; omega
  t_wp_unfold; rw [loadVal_array64 (i := j) (by rw [hlI]; exact hjLt) (sep_ac hm1 : (array64 cinp
    inW ⋆ (array64 pks ksW ⋆ array64 cout (List.take j xorW ++ List.drop j outW) ⋆ R)) m1),
    loadVal_array64 (i := j) (by rw [hlK]; exact hjLt) (sep_ac hm1 : (array64 pks ksW ⋆ (array64
    cinp inW ⋆ array64 cout (List.take j xorW ++ List.drop j outW) ⋆ R)) m1)]; t_wp_unfold
  have ⟨hok, hm2⟩ := store_array64 (a := cout) (xs := List.take j xorW ++ List.drop j outW) (i := j)
    (inW[j] ^^^ ksW[j]) (by rw [hcurWL]; exact hjLt) hm1
  refine ⟨hok, ?_⟩; have hzw : xorW[j]'(by omega) = inW[j] ^^^ ksW[j] := by
    dsimp only [xorW]; rw [List.getElem_zipWith]; rfl
  have hsetEq : (List.take j xorW ++ List.drop j outW).set j (inW[j] ^^^ ksW[j]) =
      List.take (j + 1) xorW ++ List.drop (j + 1) outW := by
    rw [← hzw, take_append_drop_set xorW outW j (by omega) (by rw [hxorWL, hlO])]
  rw [hsetEq] at hm2
  obtain ⟨hjAdd, hultEq⟩ := bv64_step_ult (s := 8) (j := j) (b := (64 : B64)) (by omega)
  rw [show (b64 8 : B64) = 8 from rfl] at hjAdd hultEq
  rw [show (64 : B64).toNat = 64 from rfl] at hultEq; refine ⟨fun hmore => ?_, fun hdone => ?_⟩
  · rw [hultEq, decide_eq_true_eq] at hmore; rw [hjAdd]
    exact hL (7 - (j + 1)) _ _ (by omega) ⟨j + 1, by omega, rfl, rfl, hm2⟩
  · rw [hultEq, decide_eq_false_iff_not] at hdone; rw [show j + 1 = 8 by omega,
      List.take_of_length_le (by omega), List.drop_of_length_le (by rw [hlO]; omega),
      List.append_nil, array64_eq_At cout xorW (nat_mul8_le64_of hxorWL),
      array64_eq_At pks ksW (nat_mul8_le64_of hlK),
      array64_eq_At cinp inW (nat_mul8_le64_of hlI),
      flatMap_u64ToLE_zipWith_xor inW ksW (by rw [hlI, hlK]), hfI, hfK] at hm2
    exact hJ _ (sep_ac hm2)
private theorem chacha20_xor_split_blocks : ∀ k (msg keyBs : Bytes) (ctr : BitVec 32)
    (nonceBs : Bytes), 64 * k ≤ msg.length → chacha20_xor keyBs ctr nonceBs msg =
      chacha20_xor keyBs ctr nonceBs (msg.take (64 * k)) ++
        chacha20_xor keyBs (ctr + BitVec.ofNat 32 k) nonceBs (msg.drop (64 * k))
  | 0, msg, keyBs, ctr, nonceBs, _ => by
      rw [Nat.mul_zero, List.take_zero, List.drop_zero,
        show chacha20_xor keyBs ctr nonceBs [] = [] from rfl, List.nil_append, BitVec.add_zero]
  | k + 1, msg, keyBs, ctr, nonceBs, hle => by
    have hs1 := chacha20_xor_step msg keyBs ctr nonceBs (by omega)
    have htL : (msg.take (64 * (k + 1))).length = 64 * (k + 1) := List.length_take_of_le hle
    rw [hs1, chacha20_xor_split_blocks k (msg.drop 64) keyBs (ctr + 1#32) nonceBs (by
        rw [List.length_drop]; omega), chacha20_xor_step (msg.take (64 * (k + 1))) keyBs ctr nonceBs
        (by omega), List.take_take, Nat.min_eq_left (by omega), List.drop_take,
      show 64 * (k + 1) - 64 = 64 * k by omega, List.drop_drop, show 64 + 64 * k = 64 * (k + 1)
        by omega, BitVec.add_assoc, show (1#32 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
      ← BitVec.ofNat_add, Nat.add_comm 1 k, List.append_assoc]
private theorem chacha20XorCore_tail_wp {cout pks cinp clen pkn pnon : B64} {cctr : BitVec 32}
    {remOut ks0 remIn keyBs nonceBs : Bytes} {R : MPred} {Q : Post []} {X : XPost} {m : Mem 64}
    (houtL : remOut.length = clen.toNat) (hksL : ks0.length = 64) (hinL : remIn.length = clen.toNat)
    (hkeyL : keyBs.length = 32) (hnonceL : nonceBs.length = 12) (hlt : clen.toNat < 64) (hm :
    (EA(remOut, cout) ⋆ EA(ks0, pks) ⋆ EA(remIn, cinp) ⋆ EA(keyBs, pkn) ⋆ EA(nonceBs, pnon) ⋆ R) m)
    (hQ : ∀ ks1 : Bytes, ∀ m', ks1.length = 64 → (EA(chacha20_xor keyBs cctr nonceBs remIn, cout) ⋆
    EA(ks1, pks) ⋆ EA(remIn, cinp) ⋆ EA(keyBs, pkn) ⋆ EA(nonceBs, pnon) ⋆ R) m' → Q () m') : wp
    chaChaPolyEnv Q X (.let_ { sig := [i64, i64], code := .cmp .ne i64 .bool, args := (.var clen,
    .imm 0, ()) } fun p2 => .jnz (.var p2.fst) (.call "chacha20_block" (as := [i64, i64, i32, i64])
    (bs := []) (.var pks, .var pkn, .var cctr, .var pnon, ()) fun _ => .group (fun _ => .cons
    (fun _ => .ret ()) .nil) fun Js => .group (fun (Js₁ : Tup Cont [[i64]]) => .cons (fun p =>
    xorLoopBody i8 1 (.var clen) cinp pks cout p.fst Js₁.fst Js.fst) .nil) fun Js₁ => .jump
    Js₁.fst (.imm 0, ())) (.ret (PUnit.unit : Tup (Arg Val) []))) m := by
  t_wp_unfold; refine ⟨fun hne => ?_, fun heq => ?_⟩
  · have hpos : 1 ≤ clen.toNat := Nat.pos_of_ne_zero fun h0 => hne (BitVec.eq_of_toNat_eq h0)
    step_call; refine ⟨ks0, keyBs, nonceBs, EA(remOut, cout) ⋆ EA(remIn, cinp) ⋆ R, hksL, hkeyL,
      hnonceL, sep_ac hm, fun m1 hm1 => ?_⟩
    let ks1 := chacha20BlockBytes keyBs cctr nonceBs
    refine chacha20XorCore_byteXor_wp houtL (chacha20BlockBytes_length keyBs cctr nonceBs) hinL
      hpos hlt (R := EA(keyBs, pkn) ⋆ EA(nonceBs, pnon) ⋆ R) (sep_ac hm1) fun m2 hm2 => by
      rw [← chacha20_xor_le64 remIn keyBs cctr nonceBs (by omega) (by omega)] at hm2
      exact hQ ks1 m2 (chacha20BlockBytes_length keyBs cctr nonceBs) (sep_ac hm2)
  · have h0 : clen.toNat = 0 := by rw [heq]; rfl
    have hnilO := List.eq_nil_of_length_eq_zero (by omega : remOut.length = 0)
    have hnilI := List.eq_nil_of_length_eq_zero (by omega : remIn.length = 0); subst hnilO hnilI
    exact hQ ks0 m hksL (by rw [show chacha20_xor keyBs cctr nonceBs [] = [] from rfl]; exact hm)
private theorem aead_otk_split (keyBs nonceBs tail8 : Bytes) (base : B64) (htail8L : tail8.length
    = 8) :
    let blk0 := chacha20BlockBytes keyBs 0#32 nonceBs; let otk := aeadPoly1305Key keyBs nonceBs
    let scr40 := blk0.drop 32 ++ tail8
    otk.length = 32 ∧ scr40.length = 40 ∧ (EA(blk0, base) ⋆ EA(tail8, base + 64)) =
      (EA(otk, base) ⋆ EA(scr40, base + 32)) := by
  intro blk0 otk scr40; have hblk0L : blk0.length = 64 := chacha20BlockBytes_length _ _ _
  refine ⟨by dsimp only [otk, aeadPoly1305Key]; rw [List.length_take_of_le (by rw [hblk0L]; omega)],
    by dsimp only [scr40]; rw [List.length_append, List.length_drop, hblk0L, htail8L], ?_⟩
  rw [eq_At_split2 32 (by rw [hblk0L]; omega) (nat_le64 (by rw [hblk0L]; omega)),
    show scr40 = blk0.drop 32 ++ tail8 from rfl, show b64 32 = 32 from rfl, eq_app_At (base + 64)
      (nat_le64 (by rw [List.length_drop, hblk0L, htail8L]; omega))
      (by rw [List.length_drop, hblk0L]; rw [BitVec.add_assoc]; rfl)]
  dsimp only [otk, aeadPoly1305Key]; rw [sep_assoc]
private theorem aead_otk_mac_wp {rs : List Ty} {tagPtr wsPtr keyPtr noncePtr aadPtr alen ctPtr clen
    : B64} {tag0 blk0 tail8 aadBs ctBs keyBs nonceBs : Bytes} {R : MPred} {Q : Post rs} {X : XPost}
    {m : Mem 64} {k : PUnit → Expr Val Cont rs} (htag0L : tag0.length = 16) (hblk0L : blk0.length =
    64) (htail8L : tail8.length = 8) (hkeyL : keyBs.length = 32) (hnonceL : nonceBs.length = 12)
    (haadLt : aadBs.length < 2 ^ 64) (hctLt : ctBs.length < 2 ^ 64) (hal : alen = b64 aadBs.length)
    (hcl : clen = b64 ctBs.length) (hm : (EA(blk0, wsPtr) ⋆ EA(tail8, wsPtr + 64) ⋆ EA(tag0,
    tagPtr) ⋆ EA(keyBs, keyPtr) ⋆ EA(nonceBs, noncePtr) ⋆ EA(aadBs, aadPtr) ⋆ EA(ctBs, ctPtr) ⋆ R)
    m) (hk : ∀ scr40' : Bytes, ∀ m', scr40'.length = 40 → let otk := aeadPoly1305Key keyBs nonceBs
    (EA(poly1305_mac otk (aeadMacData aadBs ctBs), tagPtr) ⋆ EA(otk, wsPtr) ⋆ EA(scr40', wsPtr +
      32) ⋆ EA(aadBs, aadPtr) ⋆ EA(ctBs, ctPtr) ⋆ EA(keyBs, keyPtr) ⋆ EA(nonceBs, noncePtr) ⋆ R) m'
    → wp chaChaPolyEnv Q X (k ()) m') : wp chaChaPolyEnv Q X (.call "chacha20_block" (as := [i64,
    i64, i32, i64]) (bs := []) (.var wsPtr, .var keyPtr, .imm 0, .var noncePtr, ()) fun _ => .call
    "poly1305_aead_mac" (as := [i64, i64, i64, i64, i64, i64]) (bs := []) (.var tagPtr, .var wsPtr,
    .var aadPtr, .var alen, .var ctPtr, .var clen, ()) k) m := by
  step_call; refine ⟨blk0, keyBs, nonceBs, EA(tail8, wsPtr + 64) ⋆ EA(tag0, tagPtr) ⋆
    EA(aadBs, aadPtr) ⋆ EA(ctBs, ctPtr) ⋆ R, hblk0L, hkeyL, hnonceL, sep_ac hm, fun m1 hm1 => ?_⟩
  obtain ⟨hotkL, hscr40L, hAtS⟩ := aead_otk_split keyBs nonceBs tail8 wsPtr htail8L
  let otk := aeadPoly1305Key keyBs nonceBs
  let scr40 := (chacha20BlockBytes keyBs 0#32 nonceBs).drop 32 ++ tail8
  have h1 : ((EA(chacha20BlockBytes keyBs 0#32 nonceBs, wsPtr) ⋆ EA(tail8, wsPtr + 64)) ⋆
      EA(tag0, tagPtr) ⋆ EA(aadBs, aadPtr) ⋆ EA(ctBs, ctPtr) ⋆ EA(keyBs, keyPtr) ⋆
      EA(nonceBs, noncePtr) ⋆ R) m1 := sep_ac hm1
  rw [hAtS] at h1
  step_call; refine ⟨tag0, otk, scr40, aadBs, ctBs, EA(keyBs, keyPtr) ⋆ EA(nonceBs, noncePtr) ⋆ R,
    htag0L, hotkL, hscr40L, haadLt, hctLt, hal, hcl, sep_ac h1, fun scr40' m2 hscr40'L hm2 =>
    hk scr40' m2 hscr40'L (by dsimp only [otk] at hm2; exact sep_ac hm2)⟩
private theorem poly1305_finish_post {pout pkey pmsg : B64} {Q : Post [i64]} {X : XPost}
    {m : Mem 64}
    {tag0 blk keyBs msgBs : Bytes} {h0 h1 h2 : B64} {R : MPred} (htag0L : tag0.length = 16)
    (hblkL : blk.length = 16) (hkey32 : keyBs.length = 32) (hh2 : h2.toNat ≤ 4) (hm : (array64 (pout
    + 16) [h0, h1, h2] ⋆ EA(tag0, pout) ⋆ EA(blk, pout + 40) ⋆ EA(keyBs, pkey) ⋆ EA(msgBs, pmsg)
    ⋆ R) m) (hblks : poly1305AccVal h0 h1 h2 = poly1305Blocks (poly1305Clamp (leBytesToNat
    (keyBs.take 16))) 0 msgBs) (hQ : ∀ (rc : B64) (tagOut wsTail : Bytes) (m' : Mem 64),
    tagOut.length = 16 → wsTail.length = 40 → rc = 0#64 ∨ rc = 1#64 → (rc = 1#64 ↔ keyBs.length =
    32) → (rc = 1#64 → tagOut = poly1305_mac keyBs msgBs ∧ wsTail = List.replicate 40 0) →
    (EA(tagOut ++ wsTail, pout) ⋆ EA(keyBs, pkey) ⋆ EA(msgBs, pmsg) ⋆ R) m' → Q (rc, ()) m') : wp
    chaChaPolyEnv Q X (.call "poly1305_finish" (as := [i64, i64, i64]) (bs := []) (.var pout, .var
    (pout + 16), .var pkey, ()) fun _ => .call "memzero_bytes" (as := [i64, i64]) (bs := []) (.var
    (pout + 16), .imm 40, ()) fun _ => .ret (.imm 1, ())) m := by
  step_call; refine ⟨h0, h1, h2, tag0, keyBs, EA(blk, pout + 40) ⋆ EA(msgBs, pmsg) ⋆ R, hh2, htag0L,
    hkey32, sep_ac hm, fun m3 hm3 => ?_⟩
  obtain ⟨st24, hst24L, hst24Eq⟩ :=
    array64_3_eq_At_24 (p := pout + 16) (a := h0) (b := h1) (c := h2)
  let tagOut := natToLEBytes 16 ((poly1305AccVal h0 h1 h2 + leBytesToNat
    ((keyBs.drop 16).take 16)) % 2 ^ 128)
  have hws40At : EA(st24 ++ blk, pout + 16) =
      (array64 (pout + 16) [h0, h1, h2] ⋆ EA(blk, pout + 40)) := by
    rw [eq_app_At (pout + 40) (nat_le64 (by rw [hst24L, hblkL]; omega))
      (by rw [hst24L, BitVec.add_assoc]; rfl), hst24Eq]
  have hstblkL : (st24 ++ blk).length = 40 := by rw [List.length_append, hst24L, hblkL]
  step_call; refine ⟨st24 ++ blk, EA(tagOut, pout) ⋆ EA(keyBs, pkey) ⋆ EA(msgBs, pmsg) ⋆ R,
    by rw [hstblkL]; omega, by rw [hstblkL]; rfl,
    by rw [hws40At]; dsimp only [tagOut]; exact sep_ac hm3, fun m4 hm4 => ?_⟩
  rw [hstblkL] at hm4; t_wp_unfold
  exact hQ 1#64 tagOut (List.replicate 40 0) m4 (natToLEBytes_length _ _) List.length_replicate
    (Or.inr rfl) ⟨fun _ => hkey32, fun _ => rfl⟩
    (fun _ => ⟨by unfold poly1305_mac; dsimp only; rw [← hblks], rfl⟩)
    (by rw [eq_app_At (pout + 16)
          (nat_le64 (by rw [natToLEBytes_length, List.length_replicate]; omega))
          (by rw [natToLEBytes_length]; rfl)]; exact sep_ac hm4)
private theorem poly1305_merge_msg {pmsg pt pout pkey h0 h1 h2 : B64} {msgBs msgPre msgTail tag0 blk
    keyBs : Bytes} {R : MPred} {m : Mem 64} (hm : (array64 (pout + 16) [h0, h1, h2] ⋆ EA(msgPre,
    pmsg) ⋆ EA(keyBs, pkey) ⋆ (EA(msgTail, pt) ⋆ EA(tag0, pout) ⋆ EA(blk, pout + 40) ⋆ R)) m)
    (hmsgSplit : EA(msgBs, pmsg) = (EA(msgPre, pmsg) ⋆ EA(msgTail, pt))) : (array64 (pout + 16) [h0,
    h1, h2] ⋆ EA(tag0, pout) ⋆ EA(blk, pout + 40) ⋆ EA(keyBs, pkey) ⋆ EA(msgBs, pmsg) ⋆ R) m := by
  have h1 : ((EA(msgPre, pmsg) ⋆ EA(msgTail, pt)) ⋆ array64 (pout + 16) [h0, h1, h2] ⋆
      EA(tag0, pout) ⋆ EA(blk, pout + 40) ⋆ EA(keyBs, pkey) ⋆ R) m := sep_ac hm
  rw [← hmsgSplit] at h1; exact sep_ac h1
public theorem chacha20XorCore_wp : ∀ args m Q X, chacha20XorCoreSpec args m Q X →
      Func.spec chaChaPolyEnv chacha20XorCoreBody args m Q X := by
  rintro ⟨pout, pks, pinp, ilen, pkn, ctr, ⟨⟩⟩ m Q X
    ⟨oldOut, oldKs, inBs, keyBs, nonceBs, R, houtL, hksL, hkeyL, hnonceL, hinLt, hilenEq, hm, hQ⟩
  let totBlks := inBs.length / 64; let Rkn := EA(keyBs, pkn) ⋆ EA(nonceBs, pkn + 32); let
    xorSt (db : Nat) (remOut ksCur : Bytes) (cout cinp clen : B64) (cctr : BitVec 32) (m' : Mem 64)
    : Prop := db * 64 ≤ inBs.length ∧ cout = pout + b64 (64 * db) ∧ cinp = pinp + b64 (64 * db) ∧
    clen = b64 (inBs.length - 64 * db) ∧ cctr = ctr + BitVec.ofNat 32 db ∧ remOut.length =
    inBs.length - 64 * db ∧ ksCur.length = 64 ∧ (EA(chacha20_xor keyBs ctr nonceBs (inBs.take (64 *
        db)) ++ remOut, pout) ⋆ EA(ksCur, pks) ⋆ EA(inBs, pinp) ⋆ Rkn ⋆ R) m'
  let tailPost : Tup Val [i64, i64, i64, i32] → MPred := fun (co, ci, cl, cc, ()) m' =>
    cl.toNat < 64 ∧ ∃ remOut ksCur, xorSt totBlks remOut ksCur co ci cl cc m'
  dsimp only [Func.spec, Func.wp, chacha20XorCoreBody]; t_wp_unfold; refine wp_loop_group (fun n xs
    m1 => n = 0 ∧ tailPost xs m1) (fun _ n ⟨cout, cinp, clen, cctr, ⟨⟩⟩ m1 _ ⟨_, hlt, remOut, ksCur,
    hle, hcout, hcinp, hclen, hcctr, hroL, hksCurL, hm1⟩ => ?_) (fun J hJ => ?_)
  · subst hcout hcinp hcctr; have hclN : clen.toNat = inBs.length - 64 * totBlks := by
      rw [hclen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have htotLe := Nat.mul_div_le inBs.length 64
    let outPre := chacha20_xor keyBs ctr nonceBs (inBs.take (64 * totBlks))
    have houtPreL : outPre.length = 64 * totBlks := by
      dsimp only [outPre]; rw [chacha20_xor_length, List.length_take_of_le htotLe]
    have hinSp := eq_At_split2 (p := pinp) (bs := inBs) (64 * totBlks) htotLe (Nat.le_of_lt hinLt)
    rw [eq_app_At (pout + b64 (64 * totBlks)) (a := outPre) (b := remOut)
      (by rw [houtPreL, hroL]; omega) (by rw [houtPreL]), hinSp] at hm1; dsimp only [Rkn] at hm1
    refine chacha20XorCore_tail_wp (hroL.trans hclN.symm) hksCurL (by rw [List.length_drop, hclN])
      hkeyL hnonceL hlt (R := EA(outPre, pout) ⋆ EA(inBs.take (64 * totBlks), pinp) ⋆ R)
      (sep_ac hm1) fun ks1 m2 hks1L hm2 => hQ ks1 m2 hks1L ?_
    rw [chacha20_xor_split_blocks totBlks inBs keyBs ctr nonceBs htotLe,
      eq_app_At (pout + b64 (64 * totBlks)) (a := outPre)
        (by rw [houtPreL, chacha20_xor_length, List.length_drop]; omega) (by rw [houtPreL]), hinSp]
    exact sep_ac hm2
  · t_wp_unfold; refine ⟨fun hge64 => ?_, fun hlt64 => ?_⟩
    · have hlenGe := (bv64_ule_iff 64 (nat_lt64 (by decide)) hinLt).mp (hilenEq ▸ hge64)
      refine wp_loop_break_group tailPost (fun n (co, ci, cl, cc, ()) m1 => ∃ d < totBlks,
          n = totBlks - 1 - d ∧ ∃ remOut ksCur, xorSt d remOut ksCur co ci cl cc m1)
        (fun _ xs m' htp => by t_wp_unfold; exact hJ 0 xs m' ⟨rfl, htp⟩) (fun B L n ⟨cout, cinp,
          clen, cctr, ⟨⟩⟩ m1 hB hL ⟨d, hdLt, hn, remOut, ksCur, hle, hcout, hcinp, hclen, hcctr,
          hroL, hksCurL, hm1⟩ => ?_) (fun B L _ hL => by
          t_wp_unfold; refine hL (totBlks - 1) (pout, pinp, ilen, ctr, ()) m ⟨0, Nat.div_pos hlenGe
            (by decide), rfl, oldOut, oldKs, Nat.zero_le _,
            by rw [Nat.mul_zero]; exact (BitVec.add_zero pout).symm,
            by rw [Nat.mul_zero]; exact (BitVec.add_zero pinp).symm,
            by rw [Nat.mul_zero, Nat.sub_zero, hilenEq], by rw [BitVec.add_zero],
            by rw [Nat.mul_zero, Nat.sub_zero, houtL], hksL, ?_⟩
          rw [Nat.mul_zero, List.take_zero, show chacha20_xor keyBs ctr nonceBs [] = [] from rfl,
            List.nil_append]; dsimp only [Rkn]; exact sep_ac hm); subst hcout hcinp hcctr
      have hoff64 : 64 * d + 64 ≤ inBs.length := (by have : d + 1 ≤ inBs.length / 64 := hdLt; omega)
      let outDone := chacha20_xor keyBs ctr nonceBs (inBs.take (64 * d))
      let outBlk := remOut.take 64; let remOut' := remOut.drop 64; let inPre := inBs.take (64 * d)
      let inBlk := (inBs.drop (64 * d)).take 64; let inPost := inBs.drop (64 * d + 64)
      let po1 := pout + b64 (64 * d); let po2 := pout + b64 (64 * d + 64)
      let pi1 := pinp + b64 (64 * d); let pi2 := pinp + b64 (64 * d + 64)
      have houtDoneL : outDone.length = 64 * d := by
        dsimp only [outDone]; rw [chacha20_xor_length, List.length_take_of_le (by omega)]
      have houtBlkL : outBlk.length = 64 := List.length_take_of_le (by omega)
      have hinBlkL : inBlk.length = 64 := List.length_take_of_le (by rw [List.length_drop]; omega)
      have hremOut'L : remOut'.length = inBs.length - (64 * d + 64) := by
        dsimp only [remOut']; rw [List.length_drop, hroL]; omega
      have houtSplit : EA(outDone ++ remOut, pout) =
          (EA(outDone, pout) ⋆ EA(outBlk, po1) ⋆ EA(remOut', po2)) := by
        rw [eq_app_At po1 (by rw [houtDoneL, hroL]; omega) (by rw [houtDoneL]),
          eq_At_split2 (p := po1) (bs := remOut) 64 (by rw [hroL]; omega) (by rw [hroL]; omega),
          BitVec.add_assoc, ← BitVec.ofNat_add, ← sep_assoc]
      have hinSplit : EA(inBs, pinp) = (EA(inPre, pinp) ⋆ EA(inBlk, pi1) ⋆ EA(inPost, pi2)) := by
        rw [eq_At_split3 (64 * d) 64 hoff64 (Nat.le_of_lt hinLt), List.drop_drop]
      rw [houtSplit, hinSplit] at hm1; dsimp only [Rkn] at hm1; step_call
      let Rf := EA(outDone, pout) ⋆ EA(remOut', po2) ⋆ EA(inPre, pinp) ⋆ EA(inPost, pi2) ⋆ R
      refine ⟨ksCur, keyBs, nonceBs, EA(outBlk, po1) ⋆ EA(inBlk, pi1) ⋆ Rf, hksCurL, hkeyL, hnonceL,
        by dsimp only [Rf]; exact sep_ac hm1, fun m2 hm2 => ?_⟩
      let ks1 := chacha20BlockBytes keyBs (ctr + BitVec.ofNat 32 d) nonceBs
      have hks1L : ks1.length = 64 := chacha20BlockBytes_length _ _ _
      refine wp_loop_group (fun n (_ : Tup Val []) m3 => n = 0 ∧ (EA(xorBytes inBlk ks1, po1) ⋆
          EA(inBlk, pi1) ⋆ EA(ks1, pks) ⋆ Rkn ⋆ Rf) m3) (fun _ _ _ m3 _ ⟨_, hm3⟩ => ?_)
        (fun J2 hJ2 => chacha20XorCore_wordXor_wp houtBlkL hks1L hinBlkL (R := Rkn ⋆ Rf)
          (by dsimp only [ks1, po1, pi1, Rkn] at hm2 ⊢; exact sep_ac hm2) fun m3 hm3 =>
          hJ2 0 () m3 ⟨rfl, by dsimp only [ks1, po1, pi1, Rkn] at hm3 ⊢; exact sep_ac hm3⟩)
      have hlenSub := bv64_sub64 (n := inBs.length) (k := d) (by omega) (by omega)
      have hstepDone : outDone ++ xorBytes inBlk ks1 =
          chacha20_xor keyBs ctr nonceBs (inBs.take (64 * (d + 1))) := by
        rw [chacha20_xor_split_blocks d (inBs.take (64 * (d + 1))) keyBs ctr nonceBs
            (by rw [List.length_take_of_le (by omega)]; omega), List.take_take, Nat.min_eq_left
          (by omega), List.drop_take, show 64 * (d + 1) - 64 * d = 64 by omega]
        exact congrArg (outDone ++ ·)
          (chacha20_xor_le64 inBlk keyBs _ nonceBs (by omega) (by omega)).symm
      have hxorL : (xorBytes inBlk ks1).length = 64 := by
        rw [xorBytes_length_left _ _ (by omega), hinBlkL]
      have hm3' : (EA(chacha20_xor keyBs ctr nonceBs (inBs.take (64 * (d + 1))) ++ remOut', pout) ⋆
          EA(ks1, pks) ⋆ EA(inBs, pinp) ⋆ Rkn ⋆ R) m3 := by
        dsimp only [Rf] at hm3; rw [← hstepDone, eq_app3_At po1 po2 (a := outDone)
          (b := xorBytes inBlk ks1) (c := remOut') (by rw [houtDoneL, hxorL, hremOut'L]; omega)
          (by rw [houtDoneL]) (by rw [hxorL, BitVec.add_assoc, ← BitVec.ofNat_add]), hinSplit]
        exact sep_ac hm3
      t_wp_unfold; rw [hclen]; refine ⟨fun hmore => ?_, fun hdone => ?_⟩
      · have hltTot : d + 1 < totBlks := by
          have hu : BitVec.ule (b64 64) (b64 (inBs.length - 64 * d) - b64 64) = true := hmore
          rw [show (b64 64 : B64) = (64 : B64) from rfl, hlenSub] at hu
          have hge := (bv64_ule_iff 64 (nat_lt64 (by decide)) (by omega)).mp hu
          have hdiv := Nat.div_le_div_right (c := 64) (by omega : 64 * (d + 2) ≤ inBs.length)
          rw [Nat.mul_div_cancel_left _ (by decide)] at hdiv; omega
        rw [bv64_add64 pout, bv64_add64 pinp, hlenSub, bv32_add1]; exact hL (totBlks - 1 - (d + 1))
          _ _ (by omega) ⟨d + 1, hltTot, rfl, remOut', ks1, by omega, rfl, rfl, rfl, rfl,
            by rw [hremOut'L]; omega, hks1L, hm3'⟩
      · have hltRem : inBs.length - 64 * (d + 1) < 64 := Nat.not_le.mp fun hc => by
          have hu := (bv64_ule_iff 64 (nat_lt64 (by decide)) (by omega)).mpr hc
          rw [← hlenSub, show b64 64 = 64 from rfl, hdone] at hu; cases hu
        have heqTot : d + 1 = totBlks := by
          rw [show totBlks = (64 * (d + 1) + (inBs.length - 64 * (d + 1))) / 64 from
            congrArg (· / 64) (by omega), Nat.mul_add_div (by decide), Nat.div_eq_of_lt hltRem]
        rw [bv64_add64 pout, bv64_add64 pinp, hlenSub, bv32_add1]; rw [heqTot] at hm3' ⊢
        refine hB _ _ ⟨?_, remOut', ks1, (by rw [Nat.mul_comm]; exact Nat.mul_div_le _ 64), rfl,
          rfl, rfl, rfl, by rw [hremOut'L]; omega, hks1L, hm3'⟩
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : inBs.length - 64 * totBlks < 2 ^ 64),
          ← heqTot]; exact hltRem
    · have hlenLt : inBs.length < 64 := Nat.not_le.mp fun hc => by
        have hu : BitVec.ule 64 ilen = true := by
          rw [hilenEq]; exact (bv64_ule_iff 64 (nat_lt64 (by decide)) hinLt).mpr hc
        rw [hlt64] at hu; cases hu
      have htot0 : totBlks = 0 := Nat.div_eq_of_lt hlenLt; have hclLt : ilen.toNat < 64 := by
        rw [hilenEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hinLt]; exact hlenLt
      refine hJ 0 (pout, pinp, ilen, ctr, ()) m ⟨rfl, hclLt, oldOut, oldKs,
        by rw [htot0]; exact Nat.zero_le _,
        by rw [htot0, Nat.mul_zero]; exact (BitVec.add_zero pout).symm,
        by rw [htot0, Nat.mul_zero]; exact (BitVec.add_zero pinp).symm,
        by rw [htot0, Nat.mul_zero, Nat.sub_zero, hilenEq],
        by rw [htot0, BitVec.add_zero], by rw [htot0, Nat.mul_zero, Nat.sub_zero, houtL], hksL, ?_⟩
      rw [htot0, Nat.mul_zero, List.take_zero, show chacha20_xor keyBs ctr nonceBs [] = [] from rfl,
        List.nil_append]; dsimp only [Rkn]; exact sep_ac hm
public theorem poly1305Mac_wp : ∀ args m Q X, poly1305MacEnvSpec args m Q X →
      Func.spec chaChaPolyEnv poly1305MacBody args m Q X := by
  rintro ⟨pout, pkey, klen, pmsg, mlen, ⟨⟩⟩ m Q X
    ⟨ws0, keyBs, msgBs, R, hws0L, hkeyLt, hmsgLt, hklenEq, hmlenEq, hm, hQ⟩
  dsimp only [Func.spec, Func.wp, poly1305MacBody]; t_wp_unfold
  refine ⟨fun hk32 => ?_, fun hkNot32 => ?_⟩
  · have hkey32 : keyBs.length = 32 := by
      have hk := congrArg BitVec.toNat hk32
      rw [hklenEq, show (32 : B64).toNat = 32 from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkeyLt]
        at hk; exact hk
    let tag0 := ws0.take 16; let st0 := (ws0.drop 16).take 24; let blk0 := (ws0.drop 16).drop 24
    have htag0L : tag0.length = 16 := List.length_take_of_le (by omega)
    have hblk0L : blk0.length = 16 := by
      dsimp only [blk0]; rw [List.length_drop, List.length_drop, hws0L]
    have hwsSplit : EA(ws0, pout) = (EA(tag0, pout) ⋆ EA(st0, pout + 16) ⋆
        EA(blk0, pout + 40)) := by
      rw [eq_At_split3 16 24 (by omega) (nat_le64 (by rw [hws0L]; omega)),
        show b64 16 = 16 from rfl, show b64 (16 + 24) = 40 from rfl]
    have hst0L : st0.length = 24 := by
      dsimp only [st0]; rw [List.length_take_of_le (by rw [List.length_drop, hws0L]; omega)]
    step_call; refine ⟨st0, EA(tag0, pout) ⋆ EA(blk0, pout + 40) ⋆ EA(keyBs, pkey) ⋆
        EA(msgBs, pmsg) ⋆ R, nat_le64 (by rw [hst0L]; omega), by rw [hst0L]; rfl,
      by rw [hwsSplit] at hm; exact sep_ac hm, fun m1 hm1 => ?_⟩
    rw [hst0L, eq_replicate24_array64_0] at hm1
    obtain ⟨hnblkShift, hremShift, hshlShift, hremEqBv⟩ := feedPadded_shifts hmsgLt
    let nblk := msgBs.length / 16; let msgPre := msgBs.take (16 * nblk)
    let msgTail := msgBs.drop (16 * nblk); let pt := pmsg + b64 (16 * nblk)
    have hnblkToNat : (mlen >>> (4 : Nat)).toNat = nblk := hmlenEq ▸ hnblkShift
    have hpreL : msgPre.length = 16 * (mlen >>> (4 : Nat)).toNat :=
      hnblkToNat ▸ List.length_take_of_le (Nat.mul_div_le msgBs.length 16)
    have htailL : msgTail.length = msgBs.length % 16 := by
      have := Nat.div_add_mod msgBs.length 16
      dsimp only [msgTail, nblk]; rw [List.length_drop]; omega
    have hmsgSplit : EA(msgBs, pmsg) = (EA(msgPre, pmsg) ⋆ EA(msgTail, pt)) :=
        eq_At_split2 (16 * nblk) (Nat.mul_div_le msgBs.length 16) (Nat.le_of_lt hmsgLt)
    have hkeyLe : keyBs.length ≤ 2 ^ 64 := nat_le64 (by rw [hkey32]; omega)
    step_call; refine ⟨0#64, 0#64, 0#64, msgPre, keyBs, EA(msgTail, pt) ⋆
        EA(tag0, pout) ⋆ EA(blk0, pout + 40) ⋆ R, Nat.zero_le 4, by rw [hkey32]; decide,
      by omega, hpreL, by rw [hpreL, hnblkToNat]; omega, by rw [hmsgSplit] at hm1; exact sep_ac hm1,
      fun h0 h1 h2 m2 hh2 hacc hm2 => ?_⟩
    rw [show poly1305AccVal 0#64 0#64 0#64 = 0 by simp only [poly1305AccVal]; rfl] at hacc
    have hremNat : (mlen &&& (15 : B64)).toNat = msgBs.length % 16 := hmlenEq ▸ hremShift
    have hshlEq := hmlenEq ▸ hshlShift; have hremEq := hmlenEq ▸ hremEqBv
    t_wp_unfold; refine ⟨fun hremNe => ?_, fun hremEq' => ?_⟩
    · have htailPos : 1 ≤ msgTail.length := by
        have hnz : (mlen &&& (15 : B64)).toNat ≠ 0 :=
          fun h0 => hremNe (BitVec.eq_of_toNat_eq h0)
        omega
      have htailLt : msgTail.length < 16 := htailL ▸ Nat.mod_lt _ (by decide)
      obtain ⟨b0, b1, hblkEq⟩ := eq_At_to_array64_2 hblk0L; rw [hblkEq] at hm2; step_call
      refine ⟨msgTail, b0, b1, array64 (pout + 16) [h0, h1, h2] ⋆ EA(msgPre, pmsg) ⋆
          EA(tag0, pout) ⋆ EA(keyBs, pkey) ⋆ R, htailPos, htailLt, by simp only [hremEq, htailL],
        by decide,
        (by rw [hshlEq]; refine sep_ac_mp ?_ hm2; simp only [sep_assoc]
            rw [sep_lc (array64 (pout + 40) [b0, b1]) (array64 (pout + 16) [h0, h1, h2])]
            ac_rfl),
        fun lm0 lm1 m3 hlm hm3 => ?_⟩
      rw [hshlEq] at hm3
      have hm3a : (array64 (pout + 40) [lm0, lm1] ⋆ (EA(msgTail, pt) ⋆ array64 (pout + 16)
          [h0, h1, h2] ⋆ EA(msgPre, pmsg) ⋆ EA(tag0, pout) ⋆ EA(keyBs, pkey) ⋆ R)) m3 := by
        refine sep_ac_mp ?_ hm3; simp only [sep_assoc]
        rw [sep_lc (array64 (pout + 40) [lm0, lm1]) (array64 (pout + 16) [h0, h1, h2])]; ac_rfl
      t_wp_unfold
      have hld0 : loadVal m3 i64 (pout + 40) = some lm0 := by
        have h := loadVal_array64 (i := 0)
          (by rw [List.length_cons, List.length_cons]; exact Nat.zero_lt_succ 1) hm3a
        rwa [Nat.mul_zero, BitVec.add_zero] at h
      have hld1 : loadVal m3 i64 (pout + 40 + 8) = some lm1 := by
        have h := loadVal_array64 (i := 1)
          (by rw [List.length_cons, List.length_cons]; exact Nat.lt_succ_self 1) hm3a
        rwa [Nat.mul_one] at h
      rw [hld0, hld1]
      t_wp_unfold; step_call; refine ⟨h0, h1, h2, keyBs, EA(msgTail, pt) ⋆ array64 (pout + 40)
          [lm0, lm1] ⋆ EA(msgPre, pmsg) ⋆ EA(tag0, pout) ⋆ R, hh2,
        by decide, by rw [hkey32]; decide, by rw [hkey32]; decide,
        sep_ac hm3a, fun fh0 fh1 fh2 m4 hfh2 hfacc hm4 => ?_⟩
      obtain ⟨blk1, hblk1L, hblk1Eq⟩ := array64_2_eq_At_16 (p := pout + 40) (a := lm0) (b := lm1)
      have hblks : poly1305AccVal fh0 fh1 fh2 =
          poly1305Blocks (poly1305Clamp (leBytesToNat (keyBs.take 16))) 0 msgBs := by
        rw [← List.take_append_drop (16 * nblk) msgBs, poly1305Blocks_append _ msgPre msgTail 0
            (by rw [hpreL, hnblkToNat, Nat.mul_mod_right]), ← hacc, poly1305Blocks_chunk _ _ msgTail
            (fun h => by rw [h] at htailPos; cases htailPos),
          List.take_of_length_le (Nat.le_of_lt htailLt),
          List.drop_eq_nil_of_le (Nat.le_of_lt htailLt), poly1305Blocks_nil, poly1305BlockVal,
          hfacc, hlm]
        congr 2; rw [show (0 : B64).toNat = 0 from rfl, show (1 : B64).toNat = 1 from rfl]; omega
      rw [← hblk1Eq] at hm4; exact poly1305_finish_post htag0L hblk1L hkey32 hfh2
        (poly1305_merge_msg (sep_ac hm4) hmsgSplit) hblks hQ
    · have hmtNil : msgTail = [] := List.eq_nil_of_length_eq_zero (by
        have h0 : (mlen &&& (15 : B64)).toNat = 0 := by
          rw [show mlen &&& 15 = 0 from hremEq']; rfl
        rw [hremNat] at h0; omega)
      have hmsgFull : msgPre = msgBs := by
        have h := List.take_append_drop (16 * nblk) msgBs; change msgPre ++ msgTail = msgBs at h
        rwa [hmtNil, List.append_nil] at h
      exact poly1305_finish_post htag0L hblk0L hkey32 hh2 (poly1305_merge_msg hm2 hmsgSplit)
        (hmsgFull ▸ hacc) hQ
  · have hkeyNe : keyBs.length ≠ 32 := fun h32 => hkNot32 (by rw [hklenEq, h32]; rfl)
    exact hQ 0#64 (ws0.take 16) (ws0.drop 16) m (List.length_take_of_le (by omega))
      (by rw [List.length_drop, hws0L]) (Or.inl rfl)
      ⟨fun h => (by cases h), fun h => absurd h hkeyNe⟩
      (fun h => by cases h) (by rwa [List.take_append_drop])
public theorem chacha20Xor_wp : ∀ args m Q X, chacha20XorEnvSpec args m Q X →
      Func.spec chaChaPolyEnv chacha20XorBody args m Q X := by
  rintro ⟨pout, pks, pknc, klen, pinp, ilen, ⟨⟩⟩ m Q X
    ⟨out0, ks0, kncBs, inBs, R, hout0L, hks0L, hkncLt, hinLt, hklenEq, hilenEq, hm, hQ⟩
  dsimp only [Func.spec, Func.wp, chacha20XorBody]; t_wp_unfold
  refine ⟨fun hk48 => ?_, fun hkNot48 => ?_⟩
  · have hknc48 : kncBs.length = 48 := by
      have hk := congrArg BitVec.toNat hk48; rw [hklenEq, BitVec.toNat_ofNat, show (48 : B64).toNat
        = 48 from rfl, Nat.mod_eq_of_lt hkncLt] at hk; exact hk
    let keyBs := kncBs.take 32; let nonceBs := (kncBs.drop 32).take 12
    let ctrBs := (kncBs.drop 32).drop 12
    have hkeyL : keyBs.length = 32 := List.length_take_of_le (by omega)
    have hnonceL : nonceBs.length = 12 := by
      dsimp only [nonceBs]; rw [List.length_take_of_le (by rw [List.length_drop, hknc48]; omega)]
    have hkncSplit : EA(kncBs, pknc) =
        (EA(keyBs, pknc) ⋆ EA(nonceBs, pknc + 32) ⋆ EA(ctrBs, pknc + 44)) := by
      rw [eq_At_split3 32 12 (by omega) (nat_le64 (by rw [hknc48]; omega)),
        show b64 32 = 32 from rfl, show b64 (32 + 12) = 44 from rfl]
    have hctrL : ctrBs.length = 4 := by
      dsimp only [ctrBs]; rw [List.length_drop, List.length_drop, hknc48]
    have hm0 : (array (t := i32) (pknc + 44) [u32FromLE ctrBs] ⋆ (EA(out0, pout) ⋆ EA(ks0, pks) ⋆
        EA(inBs, pinp) ⋆ EA(keyBs, pknc) ⋆ EA(nonceBs, pknc + 32) ⋆ R)) m := by
      rw [hkncSplit, eq_At_to_array32_1 hctrL] at hm; exact sep_ac hm
    have hldCtr : loadVal m i32 (pknc + 44) = some (u32FromLE ctrBs) := by
      have h := loadVal_array (t := i32) (i := 0) (by decide)
        (by rw [List.length_singleton]; exact Nat.zero_lt_one) hm0
      rwa [Nat.mul_zero, BitVec.add_zero] at h
    dsimp only [wp]; rw [hldCtr]
    refine ⟨u32FromLE ctrBs, rfl, _, X, ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
    simp only [vals_cons, vals_nil, Arg.val_var, Arg.val_imm]
    refine ⟨out0, ks0, inBs, keyBs, nonceBs, EA(ctrBs, pknc + 44) ⋆ R, hout0L, hks0L, hkeyL,
      hnonceL, hinLt, hilenEq, by rw [hkncSplit] at hm; exact sep_ac hm, fun ks1 m1 hks1L hm1 => ?_⟩
    dsimp only; refine ⟨_, X, ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
    refine ⟨ks1, EA(chacha20_xor keyBs (u32FromLE ctrBs) nonceBs inBs, pout) ⋆ EA(inBs, pinp) ⋆
        EA(keyBs, pknc) ⋆ EA(nonceBs, pknc + 32) ⋆ EA(ctrBs, pknc + 44) ⋆ R,
      nat_lt64 (by rw [hks1L]; omega), by rw [hks1L]; rfl, sep_ac hm1,
      fun m2 hm2 => ?_⟩; rw [hks1L] at hm2
    refine hQ 1#64 (chacha20_xor keyBs (u32FromLE ctrBs) nonceBs inBs) (List.replicate 64 0) m2
      (chacha20_xor_length _ _ _ _) List.length_replicate (Or.inr rfl)
      ⟨fun _ => hknc48, fun _ => rfl⟩
      (fun _ => ⟨by dsimp only [keyBs, nonceBs, ctrBs]; rw [List.drop_drop], rfl⟩)
      (by rw [hkncSplit]; exact sep_ac hm2)
  · have hne48 : kncBs.length ≠ 48 := fun h48 => hkNot48 (by rw [hklenEq, h48]; rfl)
    exact hQ 0#64 out0 ks0 m hout0L hks0L (Or.inl rfl)
      ⟨fun h => (by cases h), fun h => absurd h hne48⟩ (fun h => by cases h) hm
public theorem aeadSeal_wp : ∀ args m Q X, aeadSealEnvSpec args m Q X →
      Func.spec chaChaPolyEnv aeadSealBody args m Q X := by
  rintro ⟨pout, pkn, paad, alen, ppt, plen, ⟨⟩⟩ m Q X hspec
  dsimp only [Func.spec, Func.wp, aeadSealBody]; t_wp_unfold
  refine ⟨fun htooLong => ?_, fun hfit => ?_⟩
  · rcases hspec with ⟨_, hq⟩ | ⟨ws0, knBs, aadBs, ptBs, R, _, _, _, hptLe, _, _, hplen, _⟩
    · exact hq
    · have hlt : 274877906880 < plen.toNat := BitVec.ult_iff_toNat_lt.mp htooLong
      rw [hplen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
        (by unfold aeadMaxPtLen at hptLe; omega)] at hlt; unfold aeadMaxPtLen at hptLe; omega
  · rcases hspec with ⟨htoo, _⟩ |
        ⟨ws0, knBs, aadBs, ptBs, R, hws0L, hknL, haadLt, hptLe, hwsLe, halEq, hplEq, hm, hQ⟩
    · have hult : BitVec.ult (274877906880 : B64) plen = true := BitVec.ult_iff_toNat_lt.mpr htoo
      rw [hult] at hfit; cases hfit
    let ct0 := ws0.take ptBs.length; let tag0 := (ws0.drop ptBs.length).take 16
    let ws64 := ((ws0.drop ptBs.length).drop 16).take 64
    let tail8 := ((ws0.drop ptBs.length).drop 16).drop 64
    let keyBs := knBs.take 32; let nonceBs := knBs.drop 32
    have hct0L : ct0.length = ptBs.length := List.length_take_of_le (by omega)
    have htag0L : tag0.length = 16 := by
      dsimp only [tag0]; rw [List.length_take_of_le (by rw [List.length_drop, hws0L]; omega)]
    have hws64L : ws64.length = 64 := by
      dsimp only [ws64]
      rw [List.length_take_of_le (by rw [List.length_drop, List.length_drop, hws0L]; omega)]
    have htail8L : tail8.length = 8 := by
      dsimp only [tail8]
      rw [List.length_drop, List.length_drop, List.length_drop, hws0L]; omega
    have hkeyL : keyBs.length = 32 := List.length_take_of_le (by omega)
    have hnonceL : nonceBs.length = 12 := by
      dsimp only [nonceBs]; rw [List.length_drop, hknL]
    have hknSplit : EA(knBs, pkn) = (EA(keyBs, pkn) ⋆ EA(nonceBs, pkn + 32)) := by
      rw [eq_At_split2 32 (by omega) (nat_le64 (by rw [hknL]; omega))]; rfl
    have hwsSplit : EA(ws0, pout) = (EA(ct0, pout) ⋆ EA(tag0, pout + plen) ⋆
        EA(ws64, pout + plen + 16) ⋆ EA(tail8, pout + plen + 80)) := by
      rw [eq_At_split2 ptBs.length (by omega) (by rw [hws0L]; exact hwsLe), ← hplEq, eq_At_split3
          (p := pout + plen) (bs := ws0.drop ptBs.length) 16 64 (by rw [List.length_drop]; omega)
          (by rw [List.length_drop, hws0L]; omega), show b64 16 = 16 from rfl,
        show b64 (16 + 64) = 80 from rfl]
      dsimp only [ct0, tag0, ws64, tail8]; simp only [sep_assoc]
    have hptLt64 : ptBs.length < 2 ^ 64 := by unfold aeadMaxPtLen at hptLe; omega
    step_call; refine ⟨ct0, ws64, ptBs, keyBs, nonceBs, EA(tag0, pout + plen) ⋆
        EA(tail8, pout + plen + 80) ⋆ EA(aadBs, paad) ⋆ R, hct0L, hws64L, hkeyL, hnonceL, hptLt64,
      hplEq, by rw [hwsSplit, hknSplit] at hm; exact sep_ac hm, fun ws1 m1 hws1L hm1 => ?_⟩
    let ct := chacha20_xor keyBs 1#32 nonceBs ptBs
    have hctL : ct.length = ptBs.length := chacha20_xor_length _ _ _ _
    refine aead_otk_mac_wp (tagPtr := pout + plen) (wsPtr := pout + plen + 16) (keyPtr := pkn)
      (noncePtr := pkn + 32) (aadPtr := paad) (alen := alen) (ctPtr := pout) (clen := plen)
      (R := EA(ptBs, ppt) ⋆ R) htag0L hws1L htail8L hkeyL hnonceL haadLt
      (by rw [hctL]; exact hptLt64) halEq (by rw [hplEq, hctL])
      (by rw [← show (pout + plen + 80 : B64) = pout + plen + 16 + 64 by
            simp only [BitVec.add_assoc]; rfl]
          dsimp only [ct] at hm1 ⊢; exact sep_ac hm1) fun scr40' m3 hscr40'L hm3 => ?_
    let otk := aeadPoly1305Key keyBs nonceBs; let tag := poly1305_mac otk (aeadMacData aadBs ct)
    let ws72 := otk ++ scr40'
    have hotkL : otk.length = 32 := by
      dsimp only [otk, aeadPoly1305Key]
      rw [List.length_take_of_le (by rw [chacha20BlockBytes_length]; omega)]
    have htagL : tag.length = 16 := poly1305_mac_length _ _
    have hws72L : ws72.length = 72 := by
      dsimp only [ws72]; rw [List.length_append, hotkL, hscr40'L]
    step_call; refine ⟨ws72, EA(ct, pout) ⋆ EA(tag, pout + plen) ⋆ EA(aadBs, paad) ⋆
        EA(keyBs, pkn) ⋆ EA(nonceBs, pkn + 32) ⋆ EA(ptBs, ppt) ⋆ R, by rw [hws72L]; omega,
      by rw [hws72L]; rfl, ?_, fun m4 hm4 => ?_⟩
    · rw [eq_app_At (pout + plen + 16 + 32) (a := otk) (b := scr40')
        (nat_le64 (by rw [hotkL, hscr40'L]; omega)) (by rw [hotkL]; rfl)]
      dsimp only [otk, tag] at hm3 ⊢; exact sep_ac hm3
    · rw [hws72L] at hm4; t_wp_unfold; refine hQ m4 ?_
      rw [show aeadSealCombined keyBs nonceBs aadBs ptBs = ct ++ tag by rfl,
        eq_app3_At (pout + plen) (pout + plen + 16) (a := ct) (b := tag) (c := List.replicate 72 0)
          (by rw [hctL, htagL, List.length_replicate]; exact hwsLe) (by rw [hctL, hplEq])
          (by rw [htagL]; rfl), hknSplit]; exact sep_ac hm4
public theorem aeadOpen_wp : ∀ args m Q X, aeadOpenEnvSpec args m Q X →
      Func.spec chaChaPolyEnv aeadOpenBody args m Q X := by
  rintro ⟨pout, pkn, paad, alen, pct, ctlen, ⟨⟩⟩ m Q X hspec; dsimp only [Func.spec, Func.wp,
    aeadOpenBody]; t_wp_unfold; refine ⟨fun hlt16 => ?_, fun hge16 => ?_⟩
  · rcases hspec with ⟨_, hq⟩ | ⟨_, _, _, ctTagBs, ctLen, _, hctL, _, _, _, _, _, _, hctlEq, _⟩
    · exact hq
    · have h16 := BitVec.ult_iff_toNat_lt.mp hlt16; rw [hctlEq, hctL, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : ctLen + 16 < 2 ^ 64), show BitVec.toNat (16 : B64) = 16
        from rfl] at h16; omega
  · have hgeNat : 16 ≤ ctlen.toNat :=
      Nat.not_lt.mp fun hlt => by rw [BitVec.ult_iff_toNat_lt.mpr hlt] at hge16; cases hge16
    rcases hspec with ⟨h1 | h2, hq⟩ | ⟨ws0, knBs, aadBs, ctTagBs, ctLen, R, hctTagL, hws0L, hknL,
        haadLt, hctLe, hwsLe, halEq, hctlEq, hm, hQ⟩
    · exact absurd h1 (by omega)
    · refine ⟨fun _ => hq, fun hnot => ?_⟩
      have hsub : (ctlen - 16).toNat = ctlen.toNat - 16 := by
        rw [BitVec.toNat_sub_of_le
          (BitVec.le_def.mpr (show (16 : B64).toNat ≤ ctlen.toNat from hgeNat))]; rfl
      rw [show BitVec.ult 274877906880 (ctlen - 16) = true from by rw [BitVec.ult_iff_toNat_lt,
        hsub, show (274877906880 : B64).toNat = aeadMaxPtLen from rfl]; omega] at hnot; cases hnot
    have hsub16 : ctlen - 16 = b64 ctLen := BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_sub_of_le
          (BitVec.le_def.mpr (show (16 : B64).toNat ≤ ctlen.toNat from hgeNat)), hctlEq, hctTagL,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : ctLen + 16 < 2 ^ 64), BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : ctLen < 2 ^ 64), show (16 : B64).toNat = 16 from rfl]; omega)
    have hctLt64 : ctLen < 2 ^ 64 := (by omega); refine ⟨fun htooLong => ?_, fun _ => ?_⟩
    · rw [hsub16, BitVec.ult_iff_toNat_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hctLt64,
        show (274877906880 : B64).toNat = aeadMaxPtLen from rfl] at htooLong; omega
    let ws72 := pout + (ctlen - 16); let calc_tag := ws72 + 72; let tag_in := pct + (ctlen - 16)
    let keyBs := knBs.take 32; let nonceBs := knBs.drop 32; let ctBs := ctTagBs.take ctLen
    let tagIn := ctTagBs.drop ctLen; let out0 := ws0.take ctLen; let ks0 := (ws0.drop ctLen).take 64
    let tail8 := ((ws0.drop ctLen).drop 64).take 8
    let calcTag0 := ((ws0.drop ctLen).drop 64).drop 8
    have hkeyL : keyBs.length = 32 := List.length_take_of_le (by omega)
    have hnonceL : nonceBs.length = 12 := by dsimp only [nonceBs]; rw [List.length_drop, hknL]
    have hctBsL : ctBs.length = ctLen := List.length_take_of_le (by omega)
    have htagInL : tagIn.length = 16 := by dsimp only [tagIn]; rw [List.length_drop, hctTagL]; omega
    have hout0L : out0.length = ctLen := List.length_take_of_le (by omega)
    have hks0L : ks0.length = 64 := by
      dsimp only [ks0]; rw [List.length_take_of_le (by rw [List.length_drop, hws0L]; omega)]
    have htail8L : tail8.length = 8 := by
      dsimp only [tail8]
      rw [List.length_take_of_le (by rw [List.length_drop, List.length_drop, hws0L]; omega)]
    have hcalc0L : calcTag0.length = 16 := by
      dsimp only [calcTag0]
      rw [List.length_drop, List.length_drop, List.length_drop, hws0L]; omega
    have hknSplit : EA(knBs, pkn) = (EA(keyBs, pkn) ⋆ EA(nonceBs, pkn + 32)) := by
      rw [eq_At_split2 32 (by omega) (nat_le64 (by rw [hknL]; omega))]; rfl
    have hctSplit : EA(ctTagBs, pct) = (EA(ctBs, pct) ⋆ EA(tagIn, tag_in)) := by
      rw [eq_At_split2 ctLen (by omega) (by rw [hctTagL]; omega)]
      dsimp only [tag_in]; rw [← hsub16]
    have hwsSplit : EA(ws0, pout) = (EA(out0, pout) ⋆ EA(ks0, ws72) ⋆
        EA(tail8, ws72 + 64) ⋆ EA(calcTag0, calc_tag)) := by
      rw [eq_At_split2 ctLen (by omega) (by rw [hws0L]; exact hwsLe),
        show pout + b64 ctLen = ws72 from by dsimp only [ws72]; rw [hsub16],
        eq_At_split3 (p := ws72) (bs := ws0.drop ctLen) 64 8 (by rw [List.length_drop]; omega)
          (by rw [List.length_drop, hws0L]; omega), show b64 64 = 64 from rfl,
        show b64 (64 + 8) = 72 from rfl]
      dsimp only [calc_tag, out0, ks0, tail8, calcTag0]; simp only [sep_assoc]
    refine aead_otk_mac_wp (tagPtr := calc_tag) (wsPtr := ws72) (keyPtr := pkn)
      (noncePtr := pkn + 32) (aadPtr := paad) (alen := alen) (ctPtr := pct) (clen := ctlen - 16)
      (R := EA(out0, pout) ⋆ EA(tagIn, tag_in) ⋆ R) hcalc0L hks0L htail8L hkeyL hnonceL haadLt
      (by rw [hctBsL]; exact hctLt64) halEq (by rw [hsub16, hctBsL])
      (by rw [hwsSplit, hknSplit, hctSplit] at hm; exact sep_ac hm) fun scr40' m2 hscr40'L hm2 => ?_
    let otk := aeadPoly1305Key keyBs nonceBs
    let expTag := poly1305_mac otk (aeadMacData aadBs ctBs)
    have hotkL : otk.length = 32 := by
      dsimp only [otk, aeadPoly1305Key]
      rw [List.length_take_of_le (by rw [chacha20BlockBytes_length]; omega)]
    have hexpTagL : expTag.length = 16 := poly1305_mac_length _ _
    let Rf : MPred := EA(tagIn, tag_in) ⋆ EA(aadBs, paad) ⋆ EA(ctBs, pct) ⋆ EA(keyBs, pkn) ⋆
      EA(nonceBs, pkn + 32) ⋆ R
    step_call; refine ⟨tagIn, expTag, EA(out0, pout) ⋆ EA(otk, ws72) ⋆ EA(scr40', ws72 + 32) ⋆
        EA(aadBs, paad) ⋆ EA(ctBs, pct) ⋆ EA(keyBs, pkn) ⋆ EA(nonceBs, pkn + 32) ⋆ R, htagInL,
      hexpTagL, by dsimp only [otk, expTag, ws72, calc_tag, tag_in] at hm2 ⊢; exact sep_ac hm2,
      fun m3 hm3 => ?_⟩
    let ks64_1 := otk ++ scr40'.take 32; let tail8_1 := scr40'.drop 32
    have hks64_1L : ks64_1.length = 64 := by
      dsimp only [ks64_1]
      rw [List.length_append, hotkL, List.length_take_of_le (by rw [hscr40'L]; omega)]
    have htail8_1L : tail8_1.length = 8 := by
      dsimp only [tail8_1]; rw [List.length_drop, hscr40'L]
    have hAtKs64_1 : (EA(otk, ws72) ⋆ EA(scr40', ws72 + 32)) =
        (EA(ks64_1, ws72) ⋆ EA(tail8_1, ws72 + 64)) := by
      rw [eq_app_At (ws72 + 32) (a := otk)
        (nat_le64 (by rw [hotkL, List.length_take_of_le (by omega)]; omega))
          (by rw [hotkL]; rfl), eq_At_split2 (p := ws72 + 32) (bs := scr40') 32 (by omega)
          (nat_le64 (by rw [hscr40'L]; omega)), show b64 32 = 32 from rfl,
        show (ws72 + 32 + 32 : B64) = ws72 + 64 from by rw [BitVec.add_assoc]; rfl]
      rw [sep_assoc]
    step_call; refine ⟨out0, ks64_1, ctBs, keyBs, nonceBs, EA(tail8_1, ws72 + 64) ⋆
        EA(expTag, calc_tag) ⋆ EA(tagIn, tag_in) ⋆ EA(aadBs, paad) ⋆ R, hout0L.trans hctBsL.symm,
      hks64_1L, hkeyL, hnonceL, by rw [hctBsL]; exact hctLt64, by rw [hsub16, hctBsL], ?_,
      fun ks64_2 m4 hks64_2L hm4 => ?_⟩
    · have hm3s : ((EA(otk, ws72) ⋆ EA(scr40', ws72 + 32)) ⋆ EA(out0, pout) ⋆
          EA(expTag, calc_tag) ⋆ Rf) m3 := by
        dsimp only [Rf, ws72, calc_tag, tag_in] at hm3 ⊢
        generalize pout + (ctlen - 16) = pws at hm3 ⊢; exact sep_ac hm3
      rw [hAtKs64_1] at hm3s; dsimp only [Rf, ws72, calc_tag, tag_in] at hm3s ⊢
      generalize pout + (ctlen - 16) = pws at hm3s ⊢; exact sep_ac hm3s
    · let decPt := chacha20_xor keyBs 1#32 nonceBs ctBs
      have hdecPtL : decPt.length = ctLen := (chacha20_xor_length _ _ _ _).trans hctBsL
      t_wp_unfold; step_call; refine ⟨decPt, EA(ks64_2, ws72) ⋆ EA(tail8_1, ws72 + 64) ⋆
          EA(expTag, calc_tag) ⋆ Rf, by omega, by rw [hsub16, hdecPtL], ?_, fun m5 hm5 => ?_⟩
      · dsimp only [Rf, ws72, calc_tag, tag_in] at hm4 ⊢
        generalize pout + (ctlen - 16) = pws at hm4 ⊢; exact sep_ac hm4
      · rw [show ((if ctEq16 tagIn expTag = true then 1#64 else 0#64) == 1) = ctEq16 tagIn expTag
          by cases ctEq16 tagIn expTag <;> rfl] at hm5
        let ws88 := ks64_2 ++ tail8_1 ++ expTag
        let ptOut := if ctEq16 tagIn expTag then decPt else List.replicate decPt.length 0
        have hws88L : ws88.length = 88 := by
          dsimp only [ws88]
          rw [List.length_append, List.length_append, hks64_2L, htail8_1L, hexpTagL]
        step_call; refine ⟨ws88, EA(ptOut, pout) ⋆ Rf, by rw [hws88L]; omega, by rw [hws88L]; rfl,
          ?_, fun m6 hm6 => ?_⟩
        · rw [eq_app3_At (ws72 + 64) calc_tag (a := ks64_2) (b := tail8_1) (c := expTag)
            (nat_le64 (by rw [hks64_2L, htail8_1L, hexpTagL]; omega)) (by rw [hks64_2L]; rfl)
            (by rw [htail8_1L]; dsimp only [calc_tag]; rw [BitVec.add_assoc]; rfl)]
          dsimp only [Rf, ws72, calc_tag, tag_in] at hm5 ⊢
          generalize pout + (ctlen - 16) = pws at hm5 ⊢; exact sep_ac hm5
        · rw [hws88L] at hm6; t_wp_unfold
          have hptOutL : ptOut.length = ctLen := by
            dsimp only [ptOut]; split
            · exact hdecPtL
            · rw [List.length_replicate, hdecPtL]
          have hopenEq : aeadOpenCT keyBs nonceBs aadBs ctBs tagIn =
              (ctEq16 tagIn expTag, ptOut) := by
            unfold aeadOpenCT; rw [hctBsL, decide_eq_true hctLe]
            dsimp only [ptOut, decPt, expTag, otk]
            rw [hdecPtL]
            cases ctEq16 tagIn (poly1305_mac (aeadPoly1305Key keyBs nonceBs)
              (aeadMacData aadBs ctBs)) <;> rfl
          rw [hopenEq] at hQ; dsimp only at hQ; refine hQ m6 ?_; rw [eq_app_At ws72 (b :=
            List.replicate 88 0) (by rw [hptOutL, List.length_replicate]; exact hwsLe)
            (by rw [hptOutL]; dsimp only [ws72]; rw [hsub16]), hknSplit, hctSplit]
          dsimp only [Rf] at hm6; exact sep_ac hm6
local macro "cwp" f:term "," fn:ident : tactic =>
  `(tactic| exact fun xs m Q X h => $f _ xs m Q X (by unfold $fn at h; exact h))
local macro "cwp0" f:term "," fn:ident : tactic =>
  `(tactic| exact fun xs m Q X h => $f xs m Q X (by unfold $fn at h; exact h))
public theorem chaChaPolyMod_ok : ModuleOk chaChaPolyEnv chaChaPolyMod := by
  refine Module.moduleOk_of_checkAcyclic chaChaPolyMod_checkAcyclic (fun fn hfn => ?_)
    (fun fn hfn => ?_) <;> simp only [chaChaPolyMod, chaChaPolyFns, List.mem_cons, List.not_mem_nil,
    or_false] at hfn <;> rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
  | exact ctEq16Body_wf | exact memzeroBytesBody_wf | exact ctMaskBytesBody_wf
  | exact poly1305BlocksBody_wf | exact poly1305StepBlockBody_wf | exact poly1305HornerTailBody_wf
  | exact poly1305FinishBody_wf | exact poly1305FeedPaddedBody_wf | exact poly1305AeadMacBody_wf
  | exact chachaQrMemBody_wf | exact chacha20BlockBody_wf | exact chacha20XorCoreBody_wf
  | exact poly1305MacBody_wf | exact chacha20XorBody_wf | exact aeadSealBody_wf
  | exact aeadOpenBody_wf | cwp ctEq16_wp, ctEq16Fn | cwp memzeroBytes_wp, memzeroBytesFn
  | cwp ctMaskBytes_wp, ctMaskBytesFn | cwp poly1305Blocks_wp, poly1305BlocksFn
  | cwp poly1305StepBlock_wp, poly1305StepBlockFn | cwp poly1305HornerTail_wp, poly1305HornerTailFn
  | cwp poly1305Finish_wp, poly1305FinishFn
  | cwp0 poly1305FeedPadded_wp, poly1305FeedPaddedFn | cwp0 poly1305AeadMac_wp, poly1305AeadMacFn
  | cwp chachaQrMem_wp, chachaQrMemFn | cwp0 chacha20Block_wp, chacha20BlockFn
  | cwp0 chacha20XorCore_wp, chacha20XorCoreFn | cwp0 poly1305Mac_wp, poly1305MacFn
  | cwp0 chacha20Xor_wp, chacha20XorFn | cwp0 aeadSeal_wp, aeadSealFn | cwp0 aeadOpen_wp, aeadOpenFn
end LeanQbe.T.Examples.HareCrypto.ChaChaPolyBridge
