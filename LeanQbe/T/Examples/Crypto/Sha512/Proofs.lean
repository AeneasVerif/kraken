/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.Sha512.ProofsWp
public import LeanQbe.T.Examples.Crypto.CtKit
public import LeanQbe.T.Examples.FastInterp.KitLemmas
public import LeanQbe.T.SemExt.CT
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.OpsLemmas
import LeanQbe.T.FlatLemmas

/-!
# Verified Constant-Time Proofs for FIPS 180-4 SHA-512 & RFC 2104 HMAC (`Sha512.Proofs`)
Proves (`≤ std3`, `0` sorry, `0` warnings): DOIT CT (`ObsSem.ct`, `Func.IsCT`, noninterference)
and re-exports `Sha512.ProofsWp` (`Func.wp` contracts for all core SHA-512 / HMAC procedures).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.Sha512

open LeanQbe.T
open LeanQbe.T.SemExt
open LeanQbe.T.Examples.Crypto.CtKit
open LeanQbe.T.Examples.Crypto.Sha512.Spec
open Std.ExtHashMap

section ConstantTime

open Detail

private theorem d_true {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h
private theorem n_mul8_add_le {i n m : Nat} (hi : i < n) (h : 8 * n ≤ m) : 8 * i + 8 ≤ m :=
  Nat.le_trans (Nat.mul_succ 8 i ▸ Nat.mul_le_mul_left 8 (Nat.succ_le_of_lt hi)) h
private theorem n_rem_dec {a n : Nat} (hn : n ≤ a) (hi : a - n < a) : a - (a - n + 1) < n := by
  rw [Nat.sub_succ', Nat.sub_sub_self hn]
  exact Nat.sub_lt (Nat.sub_sub_self hn ▸ Nat.sub_pos_of_lt hi) Nat.zero_lt_one

private theorem wpGen_ct_initKRange {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {kptr : BitVec 64} {R : Mem 64 → Prop}
    {k : Expr Val (ContG LeakTrace) rs} (count start : Nat) (hbound : start + count ≤ 80)
    {m : Mem 64} {tr : LeakTrace} (hm : (region kptr 640 ⋆ R) m) (hk : ∀ m', (region kptr 640 ⋆
      R) m' → wpGen ObsSem.ct Γ Q X k m' (tr ++ iterLeak start count fun i =>
      [.store i64 (kptr + BitVec.ofNat 64 (8 * i))])) :
    wpGen ObsSem.ct Γ Q X (initKRangeK kptr count start k) m tr := by
  induction count generalizing start m tr with
  | zero => simpa [initKRangeK, iterLeak] using hk m hm
  | succ c ih =>
    dsimp only [initKRangeK]; t_ct_unfold_raw
    have hs80 : start < 80 :=
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ c)) hbound
    have hst := store_region_u64 (k512Imm start) (a := kptr) (len := 640) (off := 8 * start)
      (n_mul8_add_le hs80 (Nat.le_refl 640)) (d_true rfl) hm
    exact ⟨hst.1, ih (start + 1) (Nat.add_right_comm start 1 c ▸ Nat.add_assoc start c 1 ▸ hbound)
      hst.2 fun m' hm' => by simpa only [iterLeak, ← List.append_assoc] using hk m' hm'⟩
private theorem wpGen_ct_for1 {Γ : WpEnvG LeakTrace} {rs : List Ty} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace} {lim : Arg Val i64} {nLim : BitVec 64} (hlim : lim.val = nLim)
    (step : Val i64 → ContG LeakTrace [i64] → Expr Val (ContG LeakTrace) rs)
    {k : Expr Val (ContG LeakTrace) rs} (Inv : Nat → Mem 64 → Prop) (lstep : Nat → LeakTrace)
    {m : Mem 64} {tr : LeakTrace} (hm : Inv 0 m) (hstep : ∀ J i m' tr', i < nLim.toNat → Inv i m' →
      tr' = tr ++ iterLeak 0 i (fun j => [.branch true] ++ lstep j) ++ [.branch true] →
      (∀ m'' tr'', Inv (i + 1) m'' → tr'' = tr' ++ lstep i → J (BitVec.ofNat 64 (i + 1), ()) m''
        tr'') → wpGen ObsSem.ct Γ Q X (step (BitVec.ofNat 64 i) J) m' tr') (hk : ∀ m',
      Inv nLim.toNat m' → wpGen ObsSem.ct Γ Q X k m' (tr ++ forLeak nLim.toNat lstep)) :
    wpGen ObsSem.ct Γ Q X (.group (sig := [[]]) (fun _ => .cons (fun _ => k) .nil) fun Js =>
        .group (sig := [[i64]]) (fun Ls => .cons (fun p =>
            .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool rfl, args := (.var p.1, lim,
              ()) } fun c => .jnz (.var c.1) (step p.1 Ls.1) (.jump Js.1 ())) .nil)
          fun Ls => .jump Ls.1 (.imm 0#64, ())) m tr := by
  subst hlim
  refine wpGen_ct_join_group (fun _ m' tr' => Inv lim.val.toNat m' ∧ tr' = tr ++
      forLeak lim.val.toNat lstep) ?_ ?_
  · exact fun _ _ m' tr' ⟨hm', htr'⟩ => htr' ▸ hk m' hm'
  · intro Jdone hJdone
    refine wpGen_ct_loop_group (fun n (idx, _) m' tr' => n ≤ lim.val.toNat ∧
        idx = BitVec.ofNat 64 (lim.val.toNat - n) ∧ Inv (lim.val.toNat - n) m' ∧
        tr' = tr ++ iterLeak 0 (lim.val.toNat - n) fun j => [.branch true] ++ lstep j) ?_ ?_
    · intro J n (idx, _) m' tr' ih ⟨hn, hidx, hm', htr'⟩
      t_ct_unfold_raw; dsimp only [CmpOp.evalBits]; let i := lim.val.toNat - n
      have hult := bv64_ult_iff (i := i) (c := lim.val)
        (Nat.lt_of_le_of_lt (Nat.sub_le _ _) lim.val.isLt); rw [← hidx] at hult
      refine ⟨fun hc => ?_, fun hc => ?_⟩
      · have hi := hult.1 hc; rw [hc, hidx]
        refine hstep J i m' _ hi hm' (htr' ▸ rfl) fun m'' tr'' hm'' htr'' => ?_
        have hsub : lim.val.toNat - (lim.val.toNat - (i + 1)) = i + 1 :=
          Nat.sub_sub_self (Nat.succ_le_of_lt hi)
        refine ih (lim.val.toNat - (i + 1)) _ _ _ (n_rem_dec hn hi)
          ⟨Nat.sub_le _ _, by rw [hsub], by rw [hsub]; exact hm'', ?_⟩
        rw [hsub, htr'', htr']; exact forLeak_step tr i lstep
      · have heq : i = lim.val.toNat := Nat.le_antisymm (Nat.sub_le _ _) (hult.2 hc)
        rw [hc]; refine hJdone () _ _ ⟨heq ▸ hm', ?_⟩
        simp only [htr', i, heq, forLeak, List.append_assoc]
    · intro J hJ; t_ct_unfold_raw; exact hJ lim.val.toNat (0#64, ()) m tr
        ⟨Nat.le_refl _, by simp, (Nat.sub_self _).symm ▸ hm, by simp [iterLeak]⟩
private theorem wpGen_ct_zeroU64 {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} (dst count : BitVec 64)
    {len : Nat} {R : Mem 64 → Prop} {k : Expr Val (ContG LeakTrace) rs} {m : Mem 64}
    {tr : LeakTrace} (hfit : 8 * count.toNat ≤ len) (hle : len ≤ 2 ^ 64)
    (hm : (region dst len ⋆ R) m) (hk : ∀ m', (region dst len ⋆ R) m' → wpGen ObsSem.ct Γ Q X k m'
      (tr ++ forLeak count.toNat fun i => [.store i64 (dst + BitVec.ofNat 64 (8 * i))])) :
    wpGen ObsSem.ct Γ Q X (zeroU64K dst count k) m tr := by
  refine wpGen_ct_for1 (lim := .imm count) (nLim := count) rfl (k := k)
    (step := fun idx J => .let_ (op2 (.shl i64) (.var idx) (.imm 3)) fun (o, _) =>
      .let_ (op2 (.add i64) (.var dst) (.var o)) fun (p, _) => .store (t := i64) (.imm 0#64)
        (.var p) (.let_ (op2 (.add i64) (.var idx) (.imm 1)) fun (nx, _) => .jump J (.var nx, ())))
    (fun _ m' => (region dst len ⋆ R) m') (fun i => [.store i64 (dst + BitVec.ofNat 64 (8 * i))])
    hm ?_ hk
  rintro J i m' _ hi hm' rfl hJ; t_ct_unfold_raw; rw [bv64_shl3_eq]
  have hst := store_region_u64 0#64 (a := dst) (len := len) (off := 8 * i)
    (n_mul8_add_le hi hfit) hle hm'
  exact ⟨hst.1, bv64_ofNat_add_one i ▸ hJ _ _ hst.2 rfl⟩
private theorem wpGen_ct_copyBytes {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} (dst src nBytes : BitVec 64)
    {dlen slen : Nat} {R : Mem 64 → Prop} {k : Expr Val (ContG LeakTrace) rs} {m : Mem 64}
    {tr : LeakTrace} (hd : nBytes.toNat ≤ dlen) (hs : nBytes.toNat ≤ slen)
    (hdle : dlen ≤ 2 ^ 64) (hsle : slen ≤ 2 ^ 64) (hm : (region dst dlen ⋆ region src slen ⋆ R) m)
    (hk : ∀ m', (region dst dlen ⋆ region src slen ⋆ R) m' → wpGen ObsSem.ct Γ Q X k m'
      (tr ++ forLeak nBytes.toNat fun i =>
        [.load i8 (src + BitVec.ofNat 64 i), .store i8 (dst + BitVec.ofNat 64 i)])) :
    wpGen ObsSem.ct Γ Q X (copyBytesK dst src nBytes k) m tr := by
  refine wpGen_ct_for1 (lim := .var nBytes) (nLim := nBytes) rfl (k := k)
    (step := fun idx J => .let_ (op2 (.add i64) (.var src) (.var idx)) fun (sp, _) =>
      .load i8 (.var sp) fun b => .let_ (op2 (.add i64) (.var dst) (.var idx)) fun (dp, _) =>
      .store (.var b) (.var dp) (.let_ (op2 (.add i64) (.var idx) (.imm 1)) fun (nx, _) =>
      .jump J (.var nx, ()))) (fun _ m' => (region dst dlen ⋆ region src slen ⋆ R) m')
    (fun i => [.load i8 (src + BitVec.ofNat 64 i), .store i8 (dst + BitVec.ofNat 64 i)]) hm ?_ hk
  rintro J i m' _ hi hm' rfl hJ; t_ct_unfold_raw
  have ⟨v, hv⟩ := loadVal_region_u8 (a := src) (len := slen) (i := i) (R := region dst dlen ⋆ R)
    (Nat.lt_of_lt_of_le hi hs) hsle (sep_cast hm' (by ac_rfl))
  have hst := store_region_u8 v (a := dst) (len := dlen) (i := i) (R := region src slen ⋆ R)
    (Nat.lt_of_lt_of_le hi hd) hdle (by rw [← sep_assoc]; exact hm')
  exact ⟨v, hv, hst.1, bv64_ofNat_add_one i ▸
    hJ _ _ (by rw [sep_assoc]; exact hst.2) (by simp [List.append_assoc])⟩
private theorem wpGen_ct_xorPadBlock {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} (dst src padWord : BitVec 64)
    {R : Mem 64 → Prop} {k : Expr Val (ContG LeakTrace) rs} {m : Mem 64} {tr : LeakTrace}
    (hm : (region dst 128 ⋆ region src 128 ⋆ R) m)
    (hk : ∀ m', (region dst 128 ⋆ region src 128 ⋆ R) m' → wpGen ObsSem.ct Γ Q X k m'
      (tr ++ forLeak 16 fun i =>
        [.load i64 (src + BitVec.ofNat 64 (8 * i)), .store i64 (dst + BitVec.ofNat 64 (8 * i))])) :
    wpGen ObsSem.ct Γ Q X (xorPadBlockK dst src padWord k) m tr := by
  refine wpGen_ct_for1 (lim := .imm 16#64) (nLim := 16#64) rfl (k := k)
    (step := fun idx J => .let_ (op2 (.shl i64) (.var idx) (.imm 3)) fun (o, _) =>
      .let_ (op2 (.add i64) (.var src) (.var o)) fun (sp, _) => .load i64 (.var sp) fun v =>
      .let_ (op2 (.xor i64) (.var v) (.imm padWord)) fun (x, _) =>
      .let_ (op2 (.add i64) (.var dst) (.var o)) fun (dp, _) => .store (.var x) (.var dp)
        (.let_ (op2 (.add i64) (.var idx) (.imm 1)) fun (nx, _) => .jump J (.var nx, ())))
    (fun _ m' => (region dst 128 ⋆ region src 128 ⋆ R) m')
    (fun i => [.load i64 (src + BitVec.ofNat 64 (8 * i)),
      .store i64 (dst + BitVec.ofNat 64 (8 * i))]) hm ?_ hk
  rintro J i m' _ hi hm' rfl hJ; t_ct_unfold_raw; rw [bv64_shl3_eq]
  rw [show (16#64 : BitVec 64).toNat = 16 by decide] at hi
  have ⟨v, hv⟩ := loadVal_region_u64 (a := src) (len := 128) (off := 8 * i)
    (R := region dst 128 ⋆ R) (n_mul8_add_le hi (Nat.le_refl 128)) (d_true rfl)
    (sep_cast hm' (by ac_rfl))
  have hst := store_region_u64 (v ^^^ padWord) (a := dst) (len := 128) (off := 8 * i)
    (R := region src 128 ⋆ R) (n_mul8_add_le hi (Nat.le_refl 128)) (d_true rfl)
    (sep_cast hm' (by ac_rfl))
  exact ⟨v, hv, hst.1, bv64_ofNat_add_one i ▸
    hJ _ _ (sep_cast hst.2 (by ac_rfl)) (by simp [List.append_assoc])⟩
private theorem wpGen_ct_round1K {Γ : WpEnvG LeakTrace} {rs : List Ty} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace} (a b c d e f g h kt wt : BitVec 64) (k : BitVec 64 → BitVec 64 →
      BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG
      LeakTrace) rs) {m : Mem 64} {tr : LeakTrace} (hk : ∀ a' b' c' d' e' f' g' h',
      wpGen ObsSem.ct Γ Q X (k a' b' c' d' e' f' g' h') m tr) :
    wpGen ObsSem.ct Γ Q X (sha512Round1K a b c d e f g h kt wt k) m tr := by
  dsimp only [sha512Round1K]; t_ct_unfold_raw; exact hk _ _ _ _ _ _ _ _
@[expose] public def loads8 (st : BitVec 64) : LeakTrace :=
  ([st, st + 8, st + 16, st + 24, st + 32, st + 40, st + 48, st + 56] : List _).map (.load i64)
@[expose] public def stores8 (st : BitVec 64) : LeakTrace :=
  ([st, st + 8, st + 16, st + 24, st + 32, st + 40, st + 48, st + 56] : List _).map (.store i64)
@[expose] public def sha512InitKLeak (kptr : BitVec 64) : LeakTrace :=
  iterLeak 0 80 fun i => [.store i64 (kptr + BitVec.ofNat 64 (8 * i))]
@[expose] public def sha512InitIvLeak (st : BitVec 64) : LeakTrace := stores8 st
@[expose] public def sha512StoreBeLeak (out st : BitVec 64) : LeakTrace := forLeak 8 fun i =>
  [.load i64 (st + BitVec.ofNat 64 (8 * i)), .store i64 (out + BitVec.ofNat 64 (8 * i))]
@[expose] public def sha512CompressWLeak (st blk kptr wptr : BitVec 64) : LeakTrace :=
  loads8 st ++ doWhileLeak 0 16 (fun i => [.load i64 (blk + BitVec.ofNat 64 (8 * i)),
    .store i64 (wptr + BitVec.ofNat 64 (8 * i)), .load i64 (kptr + BitVec.ofNat 64 (8 * i))]) ++
  doWhileLeak 16 64 (fun i => [.load i64 (wptr + BitVec.ofNat 64 (8 * (i % 16))),
    .load i64 (wptr + BitVec.ofNat 64 (8 * ((i + 1) % 16))), .load i64 (wptr + BitVec.ofNat 64
      (8 * ((i + 9) % 16))), .load i64 (wptr + BitVec.ofNat 64 (8 * ((i + 14) % 16))),
    .store i64 (wptr + BitVec.ofNat 64 (8 * (i % 16))), .load i64 (kptr + BitVec.ofNat 64
      (8 * i))]) ++ stores8 st
@[expose] public def sha512CompressLeak (st blk wk : BitVec 64) : LeakTrace :=
  [.call "sha512_init_k"] ++ sha512InitKLeak wk ++ [.call "sha512_compress_w"] ++
  sha512CompressWLeak st blk wk (wk + 640)
public theorem sha512InitK_ct (Γ : WpEnvG LeakTrace) {kptr : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} {tr : LeakTrace} {Q : PostG LeakTrace []} {X : XPostG LeakTrace} (hm : (region
      kptr 640 ⋆ R) m) (hk : ∀ m', (region kptr 640 ⋆ R) m' → Q () m' (tr ++ sha512InitKLeak
      kptr)) : Func.wpGen ObsSem.ct Γ sha512InitKFn.body (kptr, ()) m tr Q X :=
  wpGen_ct_initKRange 80 0 (by decide) hm hk
public theorem sha512InitIv_ct (Γ : WpEnvG LeakTrace) {st : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} {tr : LeakTrace} {Q : PostG LeakTrace []} {X : XPostG LeakTrace} (hm : (region
      st 64 ⋆ R) m) (hk : ∀ m', (region st 64 ⋆ R) m' → Q () m' (tr ++ sha512InitIvLeak st)) :
    Func.wpGen ObsSem.ct Γ sha512InitIvFn.body (st, ()) m tr Q X := by
  dsimp only [Func.wpGen, sha512InitIvFn, sha512InitIvLeak, stores8]; t_ct_unfold_raw
  have s := store8_region_bits (b := 8) (by decide) (by decide) st initState512.h0 initState512.h1
    initState512.h2 initState512.h3 initState512.h4 initState512.h5 initState512.h6 initState512.h7
    hm
  exact ⟨s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1,
    s.2.2.2.2.2.2.2.1, by simpa [sha512InitIvLeak, stores8, List.append_assoc,
      BitVec.ofNat_eq_ofNat] using hk _ s.2.2.2.2.2.2.2.2⟩
public theorem sha512StoreBe_ct (Γ : WpEnvG LeakTrace) {out st : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} {tr : LeakTrace} {Q : PostG LeakTrace []} {X : XPostG LeakTrace}
    (hm : (region out 64 ⋆ region st 64 ⋆ R) m)
    (hk : ∀ m', (region out 64 ⋆ region st 64 ⋆ R) m' → Q () m' (tr ++ sha512StoreBeLeak out st)) :
    Func.wpGen ObsSem.ct Γ sha512StoreBeFn.body (out, st, ()) m tr Q X := by
  refine wpGen_ct_for1 (lim := .imm 8#64) (nLim := 8#64) rfl (k := .ret (rs := []) ())
    (step := fun idx J => .let_ (op2 (.shl i64) (.var idx) (.imm 3)) fun (o, _) =>
      .let_ (op2 (.add i64) (.var st) (.var o)) fun (sp, _) => .load i64 (.var sp) fun v =>
      .let_ (op1 (.bswap i64) (.var v)) fun (b, _) => .let_ (op2 (.add i64) (.var out) (.var o))
        fun (op, _) => .store (.var b) (.var op) (.let_ (op2 (.add i64) (.var idx) (.imm 1))
          fun (nx, _) => .jump J (.var nx, ())))
    (fun _ m' => (region out 64 ⋆ region st 64 ⋆ R) m') (fun i =>
      [.load i64 (st + BitVec.ofNat 64 (8 * i)), .store i64 (out + BitVec.ofNat 64 (8 * i))])
    hm ?_ (fun m' hm' => by simpa [wpGen, sha512StoreBeLeak] using hk m' hm')
  rintro J i m' _ hi hm' rfl hJ; t_ct_unfold_raw; rw [bv64_shl3_eq]
  rw [show (8#64 : BitVec 64).toNat = 8 by decide] at hi
  have ⟨v, hv⟩ := loadVal_region_u64 (a := st) (len := 64) (off := 8 * i) (R := region out 64 ⋆ R)
    (n_mul8_add_le hi (Nat.le_refl 64)) (d_true rfl) (sep_cast hm' (by ac_rfl))
  have hst := store_region_u64 (bswapBits v) (a := out) (len := 64) (off := 8 * i)
    (R := region st 64 ⋆ R) (n_mul8_add_le hi (Nat.le_refl 64)) (d_true rfl)
    (sep_cast hm' (by ac_rfl))
  exact ⟨v, hv, hst.1, bv64_ofNat_add_one i ▸ hJ _ _ (sep_cast hst.2 (by ac_rfl))
    (by simp [List.append_assoc])⟩
public theorem sha512CompressW_ct (Γ : WpEnvG LeakTrace) {st blk kptr wk : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} {tr : LeakTrace} {Q : PostG LeakTrace []}
    {X : XPostG LeakTrace}
    (hm : (region st 64 ⋆ region blk 128 ⋆ region kptr 640 ⋆ region wk 128 ⋆ R) m)
    (hk : ∀ m', (region st 64 ⋆ region blk 128 ⋆ region kptr 640 ⋆ region wk 128 ⋆ R) m' →
      Q () m' (tr ++ sha512CompressWLeak st blk kptr wk)) :
    Func.wpGen ObsSem.ct Γ sha512CompressWFn.body (st, blk, kptr, wk, ()) m tr Q X := by
  dsimp only [Func.wpGen, sha512CompressWFn, sha512CompressWLeak]; t_ct_unfold_raw
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7⟩ :=
    load8_region_bits (b := 8) (by decide) (by decide) st
      (sep_cast hm (by ac_rfl) :
        (region st 64 ⋆ (region blk 128 ⋆ region kptr 640 ⋆ region wk 128 ⋆ R)) m)
  refine ⟨h0, hl0, h1, hl1, h2, hl2, h3, hl3, h4, hl4, h5, hl5, h6, hl6, h7, hl7, ?_⟩
  let body1 : Nat → LeakTrace := fun i => [.load i64 (blk + BitVec.ofNat 64 (8 * i)),
    .store i64 (wk + BitVec.ofNat 64 (8 * i)), .load i64 (kptr + BitVec.ofNat 64 (8 * i))]
  let body2 : Nat → LeakTrace := fun i => [.load i64 (wk + BitVec.ofNat 64 (8 * (i % 16))),
    .load i64 (wk + BitVec.ofNat 64 (8 * ((i + 1) % 16))), .load i64 (wk + BitVec.ofNat 64
      (8 * ((i + 9) % 16))), .load i64 (wk + BitVec.ofNat 64 (8 * ((i + 14) % 16))),
    .store i64 (wk + BitVec.ofNat 64 (8 * (i % 16))), .load i64 (kptr + BitVec.ofNat 64 (8 * i))]
  let tr0 := tr ++ loads8 st; let tr1 := tr0 ++ doWhileLeak 0 16 body1
  refine wpGen_ct_join_group (ts := [i64, i64, i64, i64, i64, i64, i64, i64]) (fun _ m' tr' =>
      (region st 64 ⋆ region blk 128 ⋆ region kptr 640 ⋆ region wk 128 ⋆ R) m' ∧ tr' = tr1) ?_ ?_
  · rintro _ ⟨a'', b'', c'', d'', e'', f'', g'', h'', ⟨⟩⟩ m' tr' ⟨hm', htr'⟩
    subst htr'; t_ct_unfold_raw
    refine wpGen_ct_join_group (ts := [i64, i64, i64, i64, i64, i64, i64, i64]) (fun _ m'' tr'' =>
        (region st 64 ⋆ region blk 128 ⋆ region kptr 640 ⋆ region wk 128 ⋆ R) m'' ∧
        tr'' = tr1 ++ doWhileLeak 16 64 body2) ?_ ?_
    · rintro D ⟨a', b', c', d', e', f', g', h', ⟨⟩⟩ m'' tr'' ⟨hm'', htr''⟩; t_ct_unfold_raw
      have s := store8_region_bits (b := 8) (by decide) (by decide) st (h0 + a') (h1 + b')
        (h2 + c') (h3 + d') (h4 + e') (h5 + f') (h6 + g') (h7 + h') (sep_cast hm'' (by ac_rfl) :
          (region st 64 ⋆ (region blk 128 ⋆ region kptr 640 ⋆ region wk 128 ⋆ R)) m'')
      have htr_fin : tr1 ++ doWhileLeak 16 64 body2 ++ [.store i64 st] ++ [.store i64 (st + 8)] ++
          [.store i64 (st + 16)] ++ [.store i64 (st + 24)] ++ [.store i64 (st + 32)] ++
          [.store i64 (st + 40)] ++ [.store i64 (st + 48)] ++ [.store i64 (st + 56)] =
          tr ++ sha512CompressWLeak st blk kptr wk := by
        dsimp only [tr1, tr0, sha512CompressWLeak, stores8]
        simp only [List.append_assoc, List.map_cons, List.map_nil]; rfl
      exact ⟨s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1,
        s.2.2.2.2.2.2.2.1, htr'' ▸ htr_fin ▸ hk _ (sep_cast s.2.2.2.2.2.2.2.2 (by ac_rfl))⟩
    · intro Jdone2 hJdone2
      refine wpGen_ct_loop_group (fun n (idx, _, _, _, _, _, _, _, _, ()) m'' tr'' => 1 ≤ n ∧
          n ≤ 64 ∧ idx = BitVec.ofNat 64 (80 - n) ∧ (region st 64 ⋆ region blk 128 ⋆
            region kptr 640 ⋆ region wk 128 ⋆ R) m'' ∧ tr'' = tr1 ++ iterLeak 16 (64 - n) fun i =>
            body2 i ++ [.branch (decide (i + 1 < 80))]) ?_ ?_
      · intro J2 n (idx, a, b, c, d, e, f, g, h, ()) m'' tr'' ih ⟨hn1, hn64, hidx, hm'', htr''⟩
        t_ct_unfold_raw; let i := 80 - n
        have hm16 k : 8 * ((i + k) % 16) + 8 ≤ 128 :=
          n_mul8_add_le (Nat.mod_lt (i + k) (d_true rfl)) (Nat.le_refl 128)
        let hldW k := loadVal_region_u64 (a := wk) (len := 128) (off := 8 * ((i + k) % 16))
          (R := region st 64 ⋆ region blk 128 ⋆ region kptr 640 ⋆ R) (hm16 k) (by decide)
          (sep_cast hm'' (by ac_rfl))
        have hr0 : (BitVec.ofNat 64 i &&& (15 : BitVec 64)) <<< (BitVec.toNat (3 : BitVec 64) % 64)
            = BitVec.ofNat 64 (8 * (i % 16)) := by simpa using bv64_ring_mod16 i 0
        rw [hidx, hr0]; have ⟨w0, hw0⟩ : ∃ v, loadVal m'' i64 (wk + BitVec.ofNat 64 (8 * (i % 16)))
          = some v := by simpa only [Nat.add_zero] using hldW 0
        rw [show (80 - n : Nat) = i from rfl, bv64_ring_mod16 i 1, show (1 : BitVec 64).toNat = 1
          from rfl]; have ⟨w1, hw1⟩ := hldW 1
        rw [bv64_ring_mod16 i 9, show (9 : BitVec 64).toNat = 9 from rfl]; have ⟨w9, hw9⟩ := hldW 9
        rw [bv64_ring_mod16 i 14, show (14 : BitVec 64).toNat = 14 from rfl]
        have ⟨w14, hw14⟩ := hldW 14
        let wnew := w0 + (w1.rotateRight 1 ^^^ w1.rotateRight 8 ^^^ (w1 >>> 7)) + w9 +
          (w14.rotateRight 19 ^^^ w14.rotateRight 61 ^^^ (w14 >>> 6))
        have hst := store_region_u64 wnew (a := wk) (len := 128) (off := 8 * (i % 16)) (R := region
          st 64 ⋆ region blk 128 ⋆ region kptr 640 ⋆ R) (hm16 0) (by decide) (sep_cast hm'' (by
          ac_rfl))
        rw [bv64_shl3_eq]; have ⟨kt, hkt⟩ := loadVal_region_u64 (a := kptr) (len := 640) (off := 8
          * i) (R := region st 64 ⋆ region blk 128 ⋆ region wk 128 ⋆ R)
          (n_mul8_add_le (Nat.sub_lt (d_true rfl) hn1) (Nat.le_refl 640)) (d_true rfl)
          (sep_cast hst.2 (by ac_rfl))
        refine ⟨w0, hw0, w1, hw1, w9, hw9, w14, hw14, hst.1, kt, hkt,
          wpGen_ct_round1K _ _ _ _ _ _ _ _ kt wnew _ fun _ _ _ _ _ _ _ _ => ?_⟩
        exact wpGen_ct_doWhile8_step (start := 16) (count := 64) (body := body2) (Inv := region st
          64 ⋆ region blk 128 ⋆ region kptr 640 ⋆ region wk 128 ⋆ R) hn1 hn64 (by decide) rfl
          (sep_cast hst.2 (by ac_rfl)) (by rw [htr'']; simp only [body2, List.append_assoc]; rfl)
          ih hJdone2
      · intro J2 hJ2; t_ct_unfold_raw; exact hJ2 64 (16#64, _, _, _, _, _, _, _, _, ()) m' tr1
          ⟨by decide, Nat.le_refl _, rfl, hm', by simp [iterLeak]⟩
  · intro Jdone1 hJdone1
    refine wpGen_ct_loop_group (fun n (idx, _, _, _, _, _, _, _, _, ()) m' tr' => 1 ≤ n ∧ n ≤ 16
        ∧ idx = BitVec.ofNat 64 (16 - n) ∧ (region st 64 ⋆ region blk 128 ⋆ region kptr 640 ⋆
          region wk 128 ⋆ R) m' ∧ tr' = tr0 ++ iterLeak 0 (16 - n) fun i => body1 i ++ [.branch
          (decide (i + 1 < 16))]) ?_ ?_
    · intro J1 n (idx, a, b, c, d, e, f, g, h, ()) m' tr' ih ⟨hn1, hn16, hidx, hm', htr'⟩
      t_ct_unfold_raw; let i := 16 - n; rw [hidx, bv64_shl3_eq]
      have hi16 : i < 16 := Nat.sub_lt (d_true rfl) hn1
      have ⟨rv, hrv⟩ := loadVal_region_u64 (a := blk) (len := 128) (off := 8 * i) (R := region st
        64 ⋆ region kptr 640 ⋆ region wk 128 ⋆ R) (n_mul8_add_le hi16 (Nat.le_refl 128))
        (d_true rfl) (sep_cast hm' (by ac_rfl))
      have hst := store_region_u64 (bswapBits rv) (a := wk) (len := 128) (off := 8 * i) (R :=
        region st 64 ⋆ region blk 128 ⋆ region kptr 640 ⋆ R)
        (n_mul8_add_le hi16 (Nat.le_refl 128)) (d_true rfl) (sep_cast hm' (by ac_rfl))
      have ⟨kt, hkt⟩ := loadVal_region_u64 (a := kptr) (len := 640) (off := 8 * i) (R := region st
        64 ⋆ region blk 128 ⋆ region wk 128 ⋆ R)
        (n_mul8_add_le (n := 80) (Nat.lt_trans hi16 (d_true rfl)) (Nat.le_refl 640)) (d_true rfl)
        (sep_cast hst.2 (by ac_rfl))
      refine ⟨rv, hrv, hst.1, kt, hkt,
        wpGen_ct_round1K _ _ _ _ _ _ _ _ kt _ _ fun _ _ _ _ _ _ _ _ => ?_⟩
      exact wpGen_ct_doWhile8_step (start := 0) (count := 16) (body := body1) (Inv := region st 64
        ⋆ region blk 128 ⋆ region kptr 640 ⋆ region wk 128 ⋆ R) hn1 hn16 (by decide) rfl
        (sep_cast hst.2 (by ac_rfl)) (by rw [htr']; simp only [body1, List.append_assoc]; rfl) ih
        hJdone1
    · intro J1 hJ1; t_ct_unfold_raw
      refine hJ1 16 (0#64, _, _, _, _, _, _, _, _, ()) m _ ⟨by decide,
        Nat.le_refl _, by simp, hm, by simp [tr0, loads8, iterLeak, List.append_assoc,
        BitVec.ofNat_eq_ofNat]⟩

@[expose] public def sha512CompressBlocksLeak (st data n kptr wk : BitVec 64) : LeakTrace :=
  forLeak n.toNat fun i => [.call "sha512_compress_w"] ++ sha512CompressWLeak st (data +
    BitVec.ofNat 64 (128 * i)) kptr wk
@[expose] public def sha512FinalizeTailLeak (st tail len kptr wk : BitVec 64) : LeakTrace :=
  let blk := wk + 128
  forLeak 16 (fun i => [.store i64 (blk + BitVec.ofNat 64 (8 * i))]) ++
  forLeak len.toNat (fun i => [.load i8 (tail + BitVec.ofNat 64 i), .store i8 (blk + BitVec.ofNat
    64 i)]) ++ [.store i8 (blk + len)] ++ (if len.toNat < 112 then [.branch true, .store i64 (blk +
      112), .store i64 (blk + 120), .call "sha512_compress_w"] ++ sha512CompressWLeak st blk kptr wk
  else [.branch false, .call "sha512_compress_w"] ++ sha512CompressWLeak st blk kptr wk ++ forLeak
    14 (fun i => [.store i64 (blk + BitVec.ofNat 64 (8 * i))]) ++ [.store i64 (blk + 112), .store
    i64 (blk + 120), .call "sha512_compress_w"] ++ sha512CompressWLeak st blk kptr wk)
@[expose] public def sha512HashKLeak (out msg mlen kptr wk : BitVec 64) : LeakTrace :=
  if mlen.toNat < maxMsgBytes then [.branch false, .call "sha512_init_iv"] ++ sha512InitIvLeak wk
    ++ [.call "sha512_compress_blocks"] ++ sha512CompressBlocksLeak wk msg (mlen >>> (7 : BitVec
    64)) kptr (wk + 64) ++ [.call "sha512_finalize_tail"] ++ sha512FinalizeTailLeak wk (msg +
    (mlen &&& ~~~(127 : BitVec 64))) (mlen &&& (127 : BitVec 64)) kptr (wk + 64) ++ [.call
    "sha512_store_be"] ++ sha512StoreBeLeak out wk
  else [.branch true]
@[expose] public def sha512MemzeroLeak (buf len : BitVec 64) : LeakTrace :=
  if len = 0#64 then [.branch true]
  else [.branch false] ++ doWhileLeak 0 len.toNat fun i => [.store i8 (buf + BitVec.ofNat 64 i)]
@[expose] public def sha512HashLeak (out msg mlen wk : BitVec 64) : LeakTrace :=
  if mlen.toNat < maxMsgBytes then [.branch false, .call "sha512_init_k"] ++ sha512InitKLeak wk ++
    [.call "sha512_hash_k"] ++ sha512HashKLeak out msg mlen wk (wk + 640) ++
    [.call "sha512_memzero"] ++ sha512MemzeroLeak wk 960#64
  else [.branch true]
@[expose] public def hmacSha512Leak (out key klen msg mlen wk : BitVec 64) : LeakTrace :=
  if klen.toNat < maxMsgBytes then
    if mlen.toNat < maxMsgBytes then
      [.branch false, .branch false, .call "sha512_init_k"] ++ sha512InitKLeak wk ++
      forLeak 16 (fun i => [.store i64 ((wk + 960) + BitVec.ofNat 64 (8 * i))]) ++
      (if 128 < klen.toNat then [.branch true, .call "sha512_hash_k"] ++
          sha512HashKLeak (wk + 960) key klen wk (wk + 640)
      else [.branch false] ++ forLeak klen.toNat fun i =>
          [.load i8 (key + BitVec.ofNat 64 i), .store i8 ((wk + 960) + BitVec.ofNat 64 i)]) ++
      forLeak 16 (fun i => [.load i64 ((wk + 960) + BitVec.ofNat 64 (8 * i)),
         .store i64 ((wk + 832) + BitVec.ofNat 64 (8 * i))]) ++
      [.call "sha512_init_iv"] ++ sha512InitIvLeak (wk + 640) ++ [.call "sha512_compress_w"] ++
      sha512CompressWLeak (wk + 640) (wk + 832) wk (wk + 704) ++
      [.call "sha512_compress_blocks"] ++ sha512CompressBlocksLeak (wk + 640) msg
        (mlen >>> (7 : BitVec 64)) wk (wk + 704) ++ [.call "sha512_finalize_tail"] ++
      sha512FinalizeTailLeak (wk + 640) (msg + (mlen &&& ~~~(127 : BitVec 64)))
        (mlen &&& (127 : BitVec 64)) wk (wk + 704) ++ [.call "sha512_store_be"] ++
      sha512StoreBeLeak (wk + 1088) (wk + 640) ++ forLeak 16 (fun i =>
        [.load i64 ((wk + 960) + BitVec.ofNat 64 (8 * i)),
         .store i64 ((wk + 832) + BitVec.ofNat 64 (8 * i))]) ++
      [.call "sha512_init_iv"] ++ sha512InitIvLeak (wk + 640) ++ [.call "sha512_compress_w"] ++
      sha512CompressWLeak (wk + 640) (wk + 832) wk (wk + 704) ++ [.call "sha512_finalize_tail"] ++
      sha512FinalizeTailLeak (wk + 640) (wk + 1088) 64 wk (wk + 704) ++
      [.call "sha512_store_be"] ++ sha512StoreBeLeak out (wk + 640) ++
      [.call "sha512_memzero"] ++ sha512MemzeroLeak wk 1152#64
    else [.branch false, .branch true]
  else [.branch true]
@[expose] public def hkdfExtractSha512Leak (prk salt slen ikm ilen wk : BitVec 64) : LeakTrace :=
  [.call "hmac_sha512"] ++ hmacSha512Leak prk salt slen ikm ilen wk
public abbrev ctSpec (P : Mem 64 → Prop) (l : LeakTrace) :
    PostG LeakTrace [] → Mem 64 → LeakTrace → Prop :=
  fun Q m tr => ∃ R, (P ⋆ R) m ∧ ∀ m', (P ⋆ R) m' → Q () m' (tr ++ l)
public abbrev ctSpecCond (cond : Prop) [Decidable cond] (P : Mem 64 → Prop) (l : LeakTrace) :
    PostG LeakTrace [i64] → Mem 64 → LeakTrace → Prop := fun Q m tr => if cond then ∃ R, (P ⋆ R) m ∧
  ∀ m', (P ⋆ R) m' → Q (1#64, ()) m' (tr ++ l) else Q (0#64, ()) m (tr ++ l)
@[expose] public def sha512InitKCtSpec : SpecG LeakTrace [i64] [] := fun (kptr, ()) m tr Q _ =>
  ctSpec (region kptr 640) (sha512InitKLeak kptr) Q m tr
@[expose] public def sha512InitIvCtSpec : SpecG LeakTrace [i64] [] := fun (st, ()) m tr Q _ =>
  ctSpec (region st 64) (sha512InitIvLeak st) Q m tr
@[expose] public def sha512StoreBeCtSpec : SpecG LeakTrace [i64, i64] [] :=
  fun (out, st, ()) m tr Q _ => ctSpec (region out 64 ⋆ region st 64) (sha512StoreBeLeak out st)
    Q m tr
@[expose] public def sha512CompressWCtSpec : SpecG LeakTrace [i64, i64, i64, i64] [] :=
  fun (st, blk, kptr, wk, ()) m tr Q _ => ctSpec (region st 64 ⋆ region blk 128 ⋆ region kptr 640
    ⋆ region wk 128) (sha512CompressWLeak st blk kptr wk) Q m tr
@[expose] public def sha512CompressCtSpec : SpecG LeakTrace [i64, i64, i64] [] :=
  fun (st, blk, wk, ()) m tr Q _ => ctSpec (region st 64 ⋆ region blk 128 ⋆ region wk
    compressWorkBytes) (sha512CompressLeak st blk wk) Q m tr
@[expose] public def sha512CompressBlocksCtSpec : SpecG LeakTrace [i64, i64, i64, i64, i64] [] :=
  fun (st, data, nBlocks, kptr, wk, ()) m tr Q _ => ∃ dataLen R, 128 * nBlocks.toNat ≤ dataLen ∧
    dataLen ≤ 2 ^ 64 ∧ (region st 64 ⋆ region data dataLen ⋆ region kptr 640 ⋆ region wk 128 ⋆
    R) m ∧ ∀ m', (region st 64 ⋆ region data dataLen ⋆ region kptr 640 ⋆ region wk 128 ⋆ R) m' →
    Q () m' (tr ++ sha512CompressBlocksLeak st data nBlocks kptr wk)
@[expose] public def sha512FinalizeTailCtSpec :
    SpecG LeakTrace [i64, i64, i64, i64, i64, i64] [] :=
  fun (st, tail, len, _tot, kptr, wk, ()) m tr Q _ => ∃ tailLen R, len.toNat ≤ tailLen ∧
    len.toNat < 128 ∧ tailLen ≤ 2 ^ 64 ∧ (region st 64 ⋆ region tail tailLen ⋆ region kptr 640 ⋆
    region wk finalizeWorkBytes ⋆ R) m ∧ ∀ m', (region st 64 ⋆ region tail tailLen ⋆ region kptr
    640 ⋆ region wk finalizeWorkBytes ⋆ R) m' → Q () m' (tr ++ sha512FinalizeTailLeak st tail len
    kptr wk)
@[expose] public def sha512HashKCtSpec : SpecG LeakTrace [i64, i64, i64, i64, i64] [i64] :=
  fun (out, msg, mlen, kptr, wk, ()) m tr Q _ => ctSpecCond (mlen.toNat < maxMsgBytes) (region
    out 64 ⋆ region msg mlen.toNat ⋆ region kptr 640 ⋆ region wk hashKWorkBytes)
    (sha512HashKLeak out msg mlen kptr wk) Q m tr
@[expose] public def sha512HashCtSpec : SpecG LeakTrace [i64, i64, i64, i64] [i64] :=
  fun (out, msg, mlen, wk, ()) m tr Q _ => ctSpecCond (mlen.toNat < maxMsgBytes) (region out 64 ⋆
    region msg mlen.toNat ⋆ region wk hashWorkBytes) (sha512HashLeak out msg mlen wk) Q m tr
@[expose] public def hmacSha512CtSpec : SpecG LeakTrace [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (out, key, klen, msg, mlen, wk, ()) m tr Q _ => ctSpecCond (klen.toNat < maxMsgBytes ∧
    mlen.toNat < maxMsgBytes) (region out 64 ⋆ region key klen.toNat ⋆ region msg mlen.toNat ⋆
    region wk hmacWorkBytes) (hmacSha512Leak out key klen msg mlen wk) Q m tr
@[expose] public def hkdfExtractSha512CtSpec :
    SpecG LeakTrace [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (prk, salt, slen, ikm, ilen, wk, ()) m tr Q _ => ctSpecCond (slen.toNat < maxMsgBytes ∧
    ilen.toNat < maxMsgBytes) (region prk 64 ⋆ region salt slen.toNat ⋆ region ikm ilen.toNat ⋆
    region wk hmacWorkBytes) (hkdfExtractSha512Leak prk salt slen ikm ilen wk) Q m tr
@[expose] public def sha512MemzeroCtSpec : SpecG LeakTrace [i64, i64] [] :=
  fun (buf, len, ()) m tr Q _ => ctSpec (region buf len.toNat) (sha512MemzeroLeak buf len) Q m tr
@[expose] public def sha512CtEnv : WpEnvG LeakTrace where
  call f as bs := match f, as, bs with
    | "sha512_init_k", [Ty.bits 64], [] => sha512InitKCtSpec
    | "sha512_init_iv", [Ty.bits 64], [] => sha512InitIvCtSpec
    | "sha512_store_be", [Ty.bits 64, Ty.bits 64], [] => sha512StoreBeCtSpec
    | "sha512_memzero", [Ty.bits 64, Ty.bits 64], [] => sha512MemzeroCtSpec
    | "sha512_compress_w", [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [] =>
        sha512CompressWCtSpec
    | "sha512_compress", [Ty.bits 64, Ty.bits 64, Ty.bits 64], [] => sha512CompressCtSpec
    | "sha512_compress_blocks",
        [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [] =>
        sha512CompressBlocksCtSpec
    | "sha512_finalize_tail",
        [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [] =>
        sha512FinalizeTailCtSpec
    | "sha512_hash_k", [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64],
        [Ty.bits 64] => sha512HashKCtSpec
    | "sha512_hash", [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [Ty.bits 64] =>
        sha512HashCtSpec
    | "hmac_sha512", [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64],
        [Ty.bits 64] => hmacSha512CtSpec
    | "hkdf_extract_sha512",
        [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [Ty.bits 64] =>
        hkdfExtractSha512CtSpec
    | _, _, _ => fun _ _ _ _ _ => False
private theorem ctSpec_call {rs as : List Ty} {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    {f : Sym} {args : Tup (Arg Val) as} {k : Expr Val (ContG LeakTrace) rs} {P R : Mem 64 → Prop}
    {l : LeakTrace} {m : Mem 64} {tr : LeakTrace} (hhas : ∀ Q0 X0, ctSpec P l Q0 m (tr ++
      [.call f]) → sha512CtEnv.call f as [] (vals args) m (tr ++ [.call f]) Q0 X0) (hm : (P ⋆ R)
      m) (hk : ∀ m', (P ⋆ R) m' → wpGen ObsSem.ct sha512CtEnv Q X k m' ((tr ++ [.call f]) ++ l)) :
    wpGen ObsSem.ct sha512CtEnv Q X (.call (as := as) (bs := []) f args fun _ => k) m tr :=
  ⟨fun _ m' tr' => (P ⋆ R) m' ∧ tr' = (tr ++ [.call f]) ++ l, fun _ _ _ _ _ => False,
    hhas _ _ ⟨R, hm, fun _ hm' => ⟨hm', rfl⟩⟩, fun _ m' _ ⟨hm', htr'⟩ => htr' ▸ hk m' hm',
    fun _ _ _ _ _ hf => False.elim hf⟩
private theorem ctInitK_call {rs : List Ty} {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    (kptr : BitVec 64) (R : Mem 64 → Prop) {k : Expr Val (ContG LeakTrace) rs} {m : Mem 64}
    {tr : LeakTrace} (hm : (region kptr 640 ⋆ R) m) (hk : ∀ m', (region kptr 640 ⋆ R) m' → wpGen
      ObsSem.ct sha512CtEnv Q X k m' (tr ++ [.call "sha512_init_k"] ++ sha512InitKLeak kptr)) :
    wpGen ObsSem.ct sha512CtEnv Q X (.call (as := [i64]) (bs := []) "sha512_init_k" (.var kptr, ())
      fun _ => k) m tr :=
  ctSpec_call (P := region kptr 640) (R := R) (l := sha512InitKLeak kptr) (fun _ _ h => h) hm
    fun m' hm' => by simpa only [List.append_assoc] using hk m' hm'
private theorem ctInitIv_call {rs : List Ty} {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    (st : BitVec 64) (R : Mem 64 → Prop) {k : Expr Val (ContG LeakTrace) rs} {m : Mem 64}
    {tr : LeakTrace} (hm : (region st 64 ⋆ R) m) (hk : ∀ m', (region st 64 ⋆ R) m' → wpGen
      ObsSem.ct sha512CtEnv Q X k m' (tr ++ [.call "sha512_init_iv"] ++ sha512InitIvLeak st)) :
    wpGen ObsSem.ct sha512CtEnv Q X (.call (as := [i64]) (bs := []) "sha512_init_iv" (.var st, ())
      fun _ => k) m tr :=
  ctSpec_call (P := region st 64) (R := R) (l := sha512InitIvLeak st) (fun _ _ h => h) hm
    fun m' hm' => by simpa only [List.append_assoc] using hk m' hm'
private theorem ctCompressW_call {rs : List Ty} {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    (st blk kptr wk : BitVec 64) (R : Mem 64 → Prop) {k : Expr Val (ContG LeakTrace) rs}
    {m : Mem 64} {tr : LeakTrace} (hm : (region st 64 ⋆ region blk 128 ⋆ region kptr 640 ⋆
      region wk 128 ⋆ R) m) (hk : ∀ m', (region st 64 ⋆ region blk 128 ⋆ region kptr 640 ⋆
        region wk 128 ⋆ R) m' → wpGen ObsSem.ct sha512CtEnv Q X k m'
      (tr ++ [.call "sha512_compress_w"] ++ sha512CompressWLeak st blk kptr wk)) :
    wpGen ObsSem.ct sha512CtEnv Q X (.call (as := [i64, i64, i64, i64]) (bs := [])
      "sha512_compress_w" (.var st, .var blk, .var kptr, .var wk, ()) fun _ => k) m tr :=
  ctSpec_call (P := region st 64 ⋆ region blk 128 ⋆ region kptr 640 ⋆ region wk 128) (R := R)
    (l := sha512CompressWLeak st blk kptr wk) (fun _ _ h => h) hm
    fun m' hm' => by simpa only [List.append_assoc] using hk m' hm'
private theorem ctStoreBe_call {rs : List Ty} {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    (out st : BitVec 64) (R : Mem 64 → Prop) {k : Expr Val (ContG LeakTrace) rs} {m : Mem 64}
    {tr : LeakTrace} (hm : (region out 64 ⋆ region st 64 ⋆ R) m) (hk : ∀ m', (region out 64 ⋆
      region st 64 ⋆ R) m' → wpGen ObsSem.ct sha512CtEnv Q X k m'
      (tr ++ [.call "sha512_store_be"] ++ sha512StoreBeLeak out st)) :
    wpGen ObsSem.ct sha512CtEnv Q X (.call (as := [i64, i64]) (bs := []) "sha512_store_be"
      (.var out, .var st, ()) fun _ => k) m tr :=
  ctSpec_call (P := region out 64 ⋆ region st 64) (R := R) (l := sha512StoreBeLeak out st)
    (fun _ _ h => h) hm fun m' hm' => by simpa only [List.append_assoc] using hk m' hm'
public theorem sha512Memzero_ct (Γ : WpEnvG LeakTrace) :
    ∀ xs m tr Q X, sha512MemzeroCtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct Γ sha512MemzeroFn.body xs m tr Q X := by
  rintro ⟨buf, len, ⟨⟩⟩ m tr Q X ⟨R, hm, hQ⟩
  dsimp only [Func.wpGen, sha512MemzeroFn, sha512MemzeroLeak]; t_ct_unfold_raw
  dsimp only [CmpOp.evalBits]
  rw [show (0 : BitVec 64) = 0#64 from rfl]
  by_cases h0 : len = 0#64
  · subst h0; rw [decide_eq_true rfl]; refine ⟨fun _ => ?_, fun hne => Bool.noConfusion hne⟩
    simpa [sha512MemzeroLeak] using hQ m hm
  · rw [decide_eq_false h0]; refine ⟨fun heq => Bool.noConfusion heq, fun _ => ?_⟩
    refine wpGen_ct_doWhile_u64 (Inv := region buf len.toNat ⋆ R) len (fun _ => ())
      (fun i => [.store i8 (buf + BitVec.ofNat 64 i)]) h0 hm
      (fun _ mEnd hmEnd => by
        dsimp only [Blocks.get_here]; t_ct_unfold_raw
        simpa [sha512MemzeroLeak, h0, List.append_assoc] using hQ mEnd hmEnd)
      (fun _ _ hL => by t_ct_unfold_raw; exact hL)
      (fun _ _ i mL trL hilt hmL hNext => by
        dsimp only [Blocks.get_here]; t_ct_unfold_raw
        have hst := store_region_u8 0#8 (a := buf) (len := len.toNat) (i := i) (R := R)
          hilt (Nat.le_of_lt len.isLt) hmL
        exact ⟨hst.1, hNext _ _ hst.2 rfl⟩)

private theorem ctMemzero_call {rs : List Ty} {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    (buf len : BitVec 64) (R : Mem 64 → Prop) {k : Expr Val (ContG LeakTrace) rs} {m : Mem 64}
    {tr : LeakTrace} (hm : (region buf len.toNat ⋆ R) m) (hk : ∀ m', (region buf len.toNat ⋆ R) m'
      → wpGen ObsSem.ct sha512CtEnv Q X k m'
          (tr ++ [.call "sha512_memzero"] ++ sha512MemzeroLeak buf len)) :
    wpGen ObsSem.ct sha512CtEnv Q X (.call (as := [i64, i64]) (bs := []) "sha512_memzero"
      (.var buf, .imm len, ()) fun _ => k) m tr :=
  ctSpec_call (P := region buf len.toNat) (R := R) (l := sha512MemzeroLeak buf len) (fun _ _ h => h)
    hm fun m' hm' => by simpa only [List.append_assoc] using hk m' hm'

public theorem sha512Compress_ct :
    ∀ xs m tr Q X, sha512CompressCtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct sha512CtEnv sha512CompressFn.body xs m tr Q X := by
  rintro ⟨st, blk, wk, ⟨⟩⟩ m tr Q X ⟨R, hm, hQ⟩; dsimp only [Func.wpGen, sha512CompressFn]
  have hm1 := sep_region_split (a := wk) (n1 := 640) (n2 := 128) (by decide)
    (sep_cast hm (by ac_rfl) : (region wk (640 + 128) ⋆ (region st 64 ⋆ region blk 128 ⋆ R)) m)
  rw [show BitVec.ofNat 64 640 = (640 : BitVec 64) from rfl] at hm1
  refine ctInitK_call wk (region (wk + 640) 128 ⋆ region st 64 ⋆ region blk 128 ⋆ R)
    (sep_cast hm1 (by ac_rfl)) fun m1 hm1 => by
    t_ct_unfold_raw; refine ctCompressW_call st blk wk (wk + 640) R (sep_cast hm1 (by ac_rfl))
      fun m2 hm2 => by
        t_ct_unfold_raw; have hmg := sep_region_merge (a := wk) (n1 := 640) (n2 := 128) (by decide)
          (sep_cast hm2 (by ac_rfl) : (region wk 640 ⋆ region (wk + 640) 128 ⋆
            (region st 64 ⋆ region blk 128 ⋆ R)) m2)
        simpa [sha512CompressLeak, List.append_assoc] using hQ m2 (sep_cast hmg (by ac_rfl))
public theorem sha512CompressBlocks_ct :
    ∀ xs m tr Q X, sha512CompressBlocksCtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct sha512CtEnv sha512CompressBlocksFn.body xs m tr Q X := by
  rintro ⟨st, data, nBlocks, kptr, wk, ⟨⟩⟩ m tr Q X ⟨dataLen, R, hfit, hdle, hm, hQ⟩
  dsimp only [Func.wpGen, sha512CompressBlocksFn, sha512CompressBlocksLeak]
  let body : Nat → LeakTrace := fun i => [.call "sha512_compress_w"] ++
    sha512CompressWLeak st (data + BitVec.ofNat 64 (128 * i)) kptr wk
  refine wpGen_ct_join_group (ts := []) (fun _ m' tr' => (region st 64 ⋆ region data dataLen ⋆
      region kptr 640 ⋆ region wk 128 ⋆ R) m' ∧ tr' = tr ++ forLeak nBlocks.toNat body)
    (fun _ _ m' tr' ⟨hm', htr'⟩ => by t_ct_unfold_raw; exact htr' ▸ hQ m' hm')
    fun Jdone hJdone => by
      refine wpGen_ct_loop_group (fun n (idx, ptr, ()) m' tr' => n ≤ nBlocks.toNat ∧
          idx = BitVec.ofNat 64 (nBlocks.toNat - n) ∧ ptr = data + BitVec.ofNat 64
            (128 * (nBlocks.toNat - n)) ∧ (region st 64 ⋆ region data dataLen ⋆ region kptr 640 ⋆
            region wk 128 ⋆ R) m' ∧ tr' = tr ++ iterLeak 0 (nBlocks.toNat - n) fun i =>
            [.branch true] ++ body i) ?_ ?_
      · intro J n (idx, ptr, ()) m' tr' ih ⟨hn, hidx, hptr, hm', htr'⟩
        t_ct_unfold_raw; dsimp only [CmpOp.evalBits]; let i := nBlocks.toNat - n
        have hult := bv64_ult_iff (i := i) (c := nBlocks)
          (Nat.lt_of_le_of_lt (Nat.sub_le _ _) nBlocks.isLt); rw [← hidx] at hult
        refine ⟨fun hc => ?_, fun hc => ?_⟩
        · have hi := hult.1 hc; have hsp := hm'
          have hslice : 128 * i + 128 ≤ dataLen :=
            Nat.le_trans (Nat.mul_succ 128 i ▸ Nat.mul_le_mul_left 128 (Nat.succ_le_of_lt hi)) hfit
          rw [region_slice data (off := 128 * i) (slice := 128) (len := dataLen) hslice hdle]
            at hsp; rw [hc]; rw [← hptr] at hsp
          refine ctCompressW_call st ptr kptr wk (region data (128 * i) ⋆
              region (data + BitVec.ofNat 64 (128 * i + 128)) (dataLen - 128 * i - 128) ⋆ R)
            (sep_cast hsp (by ac_rfl)) fun m1 hm1 => by
            rw [hptr, show nBlocks.toNat - n = i from rfl] at hm1
            have hum : (region st 64 ⋆ (region data (128 * i) ⋆
                region (data + BitVec.ofNat 64 (128 * i)) 128 ⋆
                region (data + BitVec.ofNat 64 (128 * i + 128)) (dataLen - 128 * i - 128)) ⋆
                region kptr 640 ⋆ region wk 128 ⋆ R) m1 := sep_cast hm1 (by ac_rfl)
            rw [← region_slice data (off := 128 * i) (slice := 128) (len := dataLen)
              hslice hdle] at hum; t_ct_unfold_raw
            have hsub : nBlocks.toNat - (nBlocks.toNat - (i + 1)) = i + 1 :=
              Nat.sub_sub_self (Nat.succ_le_of_lt hi)
            refine ih (nBlocks.toNat - (i + 1)) _ _ _ (n_rem_dec hn hi) ⟨Nat.sub_le _ _,
              by rw [hsub, hidx, bv64_ofNat_add_one],
              by rw [hsub, hptr, BitVec.add_assoc, show (128 : BitVec 64) = BitVec.ofNat 64 128
                   from rfl, ← BitVec.ofNat_add, Nat.mul_succ],
              hum, by rw [hsub, htr', hptr]; simpa only [body, List.append_assoc] using
                forLeak_step tr i body⟩
        · have heq : i = nBlocks.toNat := Nat.le_antisymm (Nat.sub_le _ _) (hult.2 hc)
          rw [hc]; refine hJdone () _ _ ⟨hm', ?_⟩; simp [htr', i, heq, forLeak, List.append_assoc]
      · intro J hJ; t_ct_unfold_raw; exact hJ nBlocks.toNat (0#64, data, ()) m tr
          ⟨Nat.le_refl _, by simp, by simp [Nat.sub_self], hm, by simp [iterLeak]⟩
private theorem sha512FinalizeTail_ct_emit {st tail kptr wk vhi vlo p112 p120 : Val i64}
    {tailLen : Nat} {R : Mem 64 → Prop} {m : Mem 64} {trPfx : LeakTrace} {Q : PostG LeakTrace []}
    {X : XPostG LeakTrace} (hp112 : p112 = (wk + 128 : BitVec 64) + 112) (hp120 : p120 = (wk +
      128 : BitVec 64) + 120) (hm : (region (wk + 128) 128 ⋆ (region st 64 ⋆ region tail tailLen ⋆
      region kptr 640 ⋆ region wk 128 ⋆ R)) m) (htr : ∀ m', (region st 64 ⋆ region tail tailLen ⋆
      region kptr 640 ⋆ region wk finalizeWorkBytes ⋆ R) m' → Q () m' (trPfx ++ [.store i64 ((wk +
      128) + 112), .store i64 ((wk + 128) + 120), .call "sha512_compress_w"] ++
      sha512CompressWLeak st (wk + 128) kptr wk)) : wpGen ObsSem.ct sha512CtEnv Q X (.store (t :=
      i64) (.var vhi) (.var p112) (.store (t := i64) (.var vlo) (.var p120) (.call (as := [i64,
      i64, i64, i64]) (bs := []) "sha512_compress_w" (.var st, .var (wk + 128), .var kptr, .var wk,
      ()) fun _ => .ret ()))) m trPfx := by
  subst hp112 hp120; t_ct_unfold_raw
  have h112 := store_region_u64 vhi (a := wk + 128) (len := 128) (off := 112) (R := region tail
    tailLen ⋆ region st 64 ⋆ region wk 128 ⋆ region kptr 640 ⋆ R) (by decide) (by decide)
    (sep_cast hm (by ac_rfl))
  have h120 := store_region_u64 vlo (a := wk + 128) (len := 128) (off := 120) (R := region tail
    tailLen ⋆ region st 64 ⋆ region wk 128 ⋆ region kptr 640 ⋆ R) (by decide) (by decide) h112.2
  refine ⟨h112.1, h120.1, ctCompressW_call st (wk + 128) kptr wk (region tail tailLen ⋆ R)
    (sep_cast h120.2 (by ac_rfl)) fun m' hm' => by
      t_ct_unfold_raw; have hmg := sep_region_merge (a := wk) (n1 := 128) (n2 := 128) (by decide)
        (sep_cast hm' (by ac_rfl) : (region wk 128 ⋆ region (wk + 128) 128 ⋆
          (region st 64 ⋆ region tail tailLen ⋆ region kptr 640 ⋆ R)) m')
      simpa [List.append_assoc] using htr m' (sep_cast hmg (by ac_rfl))⟩
public theorem sha512FinalizeTail_ct :
    ∀ xs m tr Q X, sha512FinalizeTailCtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct sha512CtEnv sha512FinalizeTailFn.body xs m tr Q X := by
  rintro ⟨st, tail, len, tot, kptr, wk, ⟨⟩⟩ m tr Q X ⟨tailLen, R, hfit, hlen128, htlen, hm, hQ⟩
  dsimp only [Func.wpGen, sha512FinalizeTailFn, sha512FinalizeTailLeak]; t_ct_unfold_raw
  have hm0 := hm
  rw [show finalizeWorkBytes = 128 + 128 from rfl, region_split (by decide),
    show BitVec.ofNat 64 128 = (128 : BitVec 64) from rfl] at hm0
  refine wpGen_ct_zeroU64 (wk + 128) 16#64 (len := 128) (R := region st 64 ⋆ region tail tailLen ⋆
      region kptr 640 ⋆ region wk 128 ⋆ R) (by decide) (by decide) (sep_cast hm0 (by ac_rfl))
    fun m1 hm1 => wpGen_ct_copyBytes (wk + 128) tail len (dlen := 128) (slen := tailLen)
      (R := region st 64 ⋆ region kptr 640 ⋆ region wk 128 ⋆ R) (Nat.le_of_lt hlen128) hfit
      (d_true rfl) htlen (sep_cast hm1 (by ac_rfl)) fun m2 hm2 => by
    t_ct_unfold_raw
    have hst80 := store_region_u8 (128 : BitVec 8) (a := wk + 128) (len := 128) (i := len.toNat)
      (R := region tail tailLen ⋆ region st 64 ⋆ region wk 128 ⋆ region kptr 640 ⋆ R) hlen128
      (by decide) (sep_cast hm2 (by ac_rfl))
    rw [BitVec.ofNat_toNat] at hst80
    have hult := bv64_ult_const (x := len) (c := 112) (by decide); dsimp only [CmpOp.evalBits]
    refine ⟨hst80.1, fun hlt => ?_, fun hge => ?_⟩
    · have hlt112 := hult.1 hlt; have hlt' : len.ult 112#64 = true := hlt
      exact sha512FinalizeTail_ct_emit (tail := tail) (tailLen := tailLen) (R := R) rfl rfl
        (sep_cast hst80.2 (by ac_rfl)) fun m' hm' => by
          simpa [sha512FinalizeTailLeak, hlt', hlt112, List.append_assoc] using hQ m' hm'
    · have hge112 : ¬ len.toNat < 112 := Nat.not_lt.mpr (hult.2 hge)
      have hge' : len.ult 112#64 = false := hge
      refine ctCompressW_call st (wk + 128) kptr wk (region tail tailLen ⋆ R) (sep_cast hst80.2
        (by ac_rfl)) fun m3 hm3 => wpGen_ct_zeroU64 (wk + 128) 14#64 (len := 128) (R := region st
        64 ⋆ region tail tailLen ⋆ region kptr 640 ⋆ region wk 128 ⋆ R) (by decide) (by decide)
        (sep_cast hm3 (by ac_rfl)) fun m4 hm4 => sha512FinalizeTail_ct_emit (tail := tail)
          (tailLen := tailLen) (R := R) rfl rfl (sep_cast hm4 (by ac_rfl)) fun m' hm' => by
            simpa [sha512FinalizeTailLeak, hge112, hge', List.append_assoc] using hQ m' hm'
private theorem wpGen_ct_stream_steps {st wk256 out msg mlen kptr : BitVec 64}
    (add128 : Bool) {R : Mem 64 → Prop} {k : Expr Val (ContG LeakTrace) [i64]} {m : Mem 64}
    {tr : LeakTrace} (Q : PostG LeakTrace [i64]) (X : XPostG LeakTrace)
    (_hmok : mlen.toNat < maxMsgBytes) (hm : (region wk256 256 ⋆ region out 64 ⋆ region st 64 ⋆
      region msg mlen.toNat ⋆ region kptr 640 ⋆ R) m) (hk : ∀ m', (region out 64 ⋆
      region msg mlen.toNat ⋆ region kptr 640 ⋆ region st 64 ⋆ region wk256 256 ⋆ R) m' →
        wpGen ObsSem.ct sha512CtEnv Q X k m' (tr ++ [.call "sha512_compress_blocks"] ++
          sha512CompressBlocksLeak st msg (mlen >>> (7 : BitVec 64)) kptr wk256 ++
          [.call "sha512_finalize_tail"] ++ sha512FinalizeTailLeak st
            (msg + (mlen &&& ~~~(127 : BitVec 64))) (mlen &&& (127 : BitVec 64)) kptr wk256 ++
          [.call "sha512_store_be"] ++ sha512StoreBeLeak out st)) :
    wpGen ObsSem.ct sha512CtEnv Q X (.call "sha512_compress_blocks" (as := [i64, i64, i64, i64,
        i64]) (bs := []) (.var st, .var msg, .var (mlen >>> (BitVec.toNat (7 : BitVec 64) % 64)),
        .var kptr, .var wk256, ()) fun _ => .let_ (op2 (.add i64) (.var msg)
        (.var (mlen &&& ~~~(127 : BitVec 64)))) fun (tailp, _) => (
          let callFin := fun tot =>
            Expr.call "sha512_finalize_tail" (as := [i64, i64, i64, i64, i64, i64]) (bs := [])
              (.var st, .var tailp, .var (mlen &&& (127 : BitVec 64)), .var tot, .var kptr,
                .var wk256, ()) fun _ => Expr.call "sha512_store_be" (as := [i64, i64]) (bs := [])
                (.var out, .var st, ()) fun _ => k
          cond add128 (Expr.let_ (op2 (.add i64) (.var mlen) (.imm 128)) fun (tot, _) =>
            callFin tot) (callFin mlen))) m tr := by
  have ⟨hq, hrem, hal⟩ := bv64_stream_split mlen
  have hmul : 128 * (mlen >>> (7 : BitVec 64)).toNat ≤ mlen.toNat := by
    rw [show mlen >>> (7 : BitVec 64) = mlen >>> (7 : Nat) from rfl, hq]; exact Nat.mul_div_le _ _
  have hsp_w := hm
  rw [show (256 : Nat) = 128 + 128 from rfl, region_split (by decide),
    show BitVec.ofNat 64 128 = (128 : BitVec 64) from rfl] at hsp_w
  refine wpGen_ct_call_has (fun _ m1 tr1 => (region st 64 ⋆ region msg mlen.toNat ⋆
      region kptr 640 ⋆ region wk256 128 ⋆ (region (wk256 + 128) 128 ⋆ region out 64 ⋆ R)) m1 ∧
      tr1 = tr ++ [.call "sha512_compress_blocks"] ++ sha512CompressBlocksLeak st msg
        (mlen >>> (7 : BitVec 64)) kptr wk256) ?_ ?_
  · t_ct_unfold_raw
    refine ⟨mlen.toNat, region (wk256 + 128) 128 ⋆ region out 64 ⋆ R, hmul, Nat.le_of_lt mlen.isLt,
      sep_cast hsp_w (by ac_rfl), fun m1 hm1 => ⟨hm1, ?_⟩⟩
    rw [show mlen >>> (BitVec.toNat (7 : BitVec 64) % 64) = mlen >>> (7 : BitVec 64) from rfl]
  · rintro ⟨⟩ m1 tr1 ⟨hm1, rfl⟩; t_ct_unfold_raw
    have hmg_w : (region out 64 ⋆ region st 64 ⋆ (region wk256 128 ⋆ region
        (wk256 + BitVec.ofNat 64 128) 128) ⋆ region msg mlen.toNat ⋆ region kptr 640 ⋆ R) m1 :=
      sep_cast hm1 (by ac_rfl)
    rw [← region_split (by decide), show (128 : Nat) + 128 = 256 from rfl] at hmg_w
    have hfin (tot : BitVec 64) : wpGen ObsSem.ct sha512CtEnv Q X (.call "sha512_finalize_tail"
        (as := [i64, i64, i64, i64, i64, i64]) (bs := []) (.var st, .var (msg + (mlen &&& ~~~(127 :
          BitVec 64))), .var (mlen &&& (127 : BitVec 64)), .var tot, .var kptr, .var wk256, ())
          fun _ => .call "sha512_store_be" (as := [i64, i64]) (bs := []) (.var out, .var st, ())
            fun _ => k) m1 (tr ++ [.call "sha512_compress_blocks"] ++ sha512CompressBlocksLeak st
          msg (mlen >>> (7 : BitVec 64)) kptr wk256) := by
      have hdiv : 128 * (mlen.toNat / 128) + mlen.toNat % 128 = mlen.toNat := Nat.div_add_mod _ _
      have hdiv_le : 128 * (mlen.toNat / 128) + mlen.toNat % 128 ≤ 2 ^ 64 :=
        hdiv.symm ▸ Nat.le_of_lt mlen.isLt
      have hsp_t := hmg_w
      rw [show mlen.toNat = 128 * (mlen.toNat / 128) + mlen.toNat % 128 from hdiv.symm,
        region_split hdiv_le] at hsp_t
      refine wpGen_ct_call_has (fun _ m2 tr2 => (region st 64 ⋆ region (msg + BitVec.ofNat 64
          (128 * (mlen.toNat / 128))) (mlen.toNat % 128) ⋆ region kptr 640 ⋆ region wk256 256 ⋆
          (region msg (128 * (mlen.toNat / 128)) ⋆ region out 64 ⋆ R)) m2 ∧ tr2 = tr ++
          [.call "sha512_compress_blocks"] ++ sha512CompressBlocksLeak st msg (mlen >>>
          (7 : BitVec 64)) kptr wk256 ++ [.call "sha512_finalize_tail"] ++ sha512FinalizeTailLeak st
          (msg + (mlen &&& ~~~(127 : BitVec 64))) (mlen &&& (127 : BitVec 64)) kptr wk256) ?_ ?_
      · rw [show sha512CtEnv.call "sha512_finalize_tail" [i64, i64, i64, i64, i64, i64] [] =
            sha512FinalizeTailCtSpec from rfl]
        simp only [sha512FinalizeTailCtSpec, vals, Arg.val]
        refine ⟨mlen.toNat % 128, region msg (128 * (mlen.toNat / 128)) ⋆ region out 64 ⋆ R,
          by rw [hrem]; exact Nat.le_refl _, by rw [hrem]; exact Nat.mod_lt _ (d_true rfl),
          Nat.le_trans (Nat.mod_le _ _) (Nat.le_of_lt mlen.isLt),
          ?_, fun m2 hm2 => ⟨hal ▸ hm2, by simp⟩⟩
        rw [hal, show finalizeWorkBytes = 256 from rfl]; exact sep_cast hsp_t (by ac_rfl)
      · rintro ⟨⟩ m2 tr2 ⟨hm2, rfl⟩
        have hmg_m : (region out 64 ⋆ region st 64 ⋆ region wk256 256 ⋆ (region msg (128 *
            (mlen.toNat / 128)) ⋆ region (msg + BitVec.ofNat 64 (128 * (mlen.toNat / 128)))
            (mlen.toNat % 128)) ⋆ region kptr 640 ⋆ R) m2 := sep_cast hm2 (by ac_rfl)
        rw [← region_split hdiv_le, hdiv] at hmg_m
        exact ctStoreBe_call out st (region msg mlen.toNat ⋆ region kptr 640 ⋆ region wk256 256 ⋆
          R) (sep_cast hmg_m (by ac_rfl)) fun m3 hm3 => by
            simpa only [List.append_assoc] using hk m3 (sep_cast hm3 (by ac_rfl))
    cases add128
    · dsimp only [cond]; exact hfin _
    · dsimp only [cond]; t_ct_unfold_raw; exact hfin _
public theorem sha512HashK_ct :
    ∀ xs m tr Q X, sha512HashKCtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct sha512CtEnv sha512HashKFn.body xs m tr Q X := by
  rintro ⟨out, msg, mlen, kptr, wk, ⟨⟩⟩ m tr Q X hpre
  dsimp only [Func.wpGen, sha512HashKFn, sha512HashKLeak]; dsimp only [sha512HashKCtSpec] at hpre
  t_ct_unfold_raw; have hule := bv64_ule_maxMsg mlen; dsimp only [CmpOp.evalBits]
  refine ⟨fun hge => by simpa [sha512HashKLeak, hule.1 hge, hge] using hpre, fun hlt => ?_⟩
  have hmok := hule.2 hlt; simp only [hmok, ite_true] at hpre; rcases hpre with ⟨R, hm, hQ⟩
  have hm0 := hm; rw [show hashKWorkBytes = 64 + 256 from rfl, region_split (by decide),
    show BitVec.ofNat 64 64 = (64 : BitVec 64) from rfl] at hm0; rw [hlt]
  refine ctInitIv_call wk (region (wk + 64) 256 ⋆ region out 64 ⋆ region msg mlen.toNat ⋆
      region kptr 640 ⋆ R) (sep_cast hm0 (by ac_rfl)) fun m1 hm1 => by
    t_ct_unfold_raw; refine wpGen_ct_stream_steps false Q X hmok (st := wk) (wk256 := wk + 64)
      (out := out) (msg := msg) (kptr := kptr) (R := R) (sep_cast hm1 (by ac_rfl)) fun m2 hm2 => by
        t_ct_unfold_raw; have hmg : (region out 64 ⋆ region msg mlen.toNat ⋆ region kptr 640 ⋆
          (region wk 64 ⋆ region (wk + 64) 256) ⋆ R) m2 := sep_cast hm2 (by ac_rfl)
        rw [show (64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, ← region_split (by decide)] at hmg
        simpa [sha512HashKLeak, hmok, List.append_assoc] using hQ m2 hmg
public theorem sha512Hash_ct :
    ∀ xs m tr Q X, sha512HashCtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct sha512CtEnv sha512HashFn.body xs m tr Q X := by
  rintro ⟨out, msg, mlen, wk, ⟨⟩⟩ m tr Q X hpre
  dsimp only [Func.wpGen, sha512HashFn, sha512HashLeak]; dsimp only [sha512HashCtSpec] at hpre
  t_ct_unfold_raw; have hule := bv64_ule_maxMsg mlen; dsimp only [CmpOp.evalBits]
  refine ⟨fun hge => by simpa [sha512HashLeak, hule.1 hge, hge] using hpre, fun hlt => ?_⟩
  have hmok := hule.2 hlt; simp only [hmok, ite_true] at hpre; rcases hpre with ⟨R, hm, hQ⟩
  have hm0 := hm; rw [show hashWorkBytes = 640 + hashKWorkBytes from rfl, region_split (by decide),
    show BitVec.ofNat 64 640 = (640 : BitVec 64) from rfl] at hm0; rw [hlt]
  refine ctInitK_call wk (region (wk + 640) hashKWorkBytes ⋆ region out 64 ⋆
      region msg mlen.toNat ⋆ R) (sep_cast hm0 (by ac_rfl)) fun m1 hm1 => by
    t_ct_unfold_raw
    refine wpGen_ct_call_has (fun r m2 tr2 => r = (1#64, ()) ∧ (region out 64 ⋆
        region msg mlen.toNat ⋆ region wk 640 ⋆ region (wk + 640) hashKWorkBytes ⋆ R) m2 ∧
        tr2 = tr ++ [.branch false, .call "sha512_init_k"] ++ sha512InitKLeak wk ++
          [.call "sha512_hash_k"] ++ sha512HashKLeak out msg mlen wk (wk + 640)) ?_ ?_
    · rw [show sha512CtEnv.call "sha512_hash_k" [i64, i64, i64, i64, i64] [i64] =
          sha512HashKCtSpec from rfl]
      simp only [sha512HashKCtSpec, ctSpecCond, vals, Arg.val, hmok, ite_true]
      exact ⟨R, sep_cast hm1 (by ac_rfl), fun m2 hm2 => ⟨trivial, hm2, by simp [List.append_assoc]⟩⟩
    · rintro _ m2 tr2 ⟨rfl, hm2, rfl⟩
      have hmg : (region wk hashWorkBytes ⋆ (region out 64 ⋆ region msg mlen.toNat ⋆ R)) m2 := by
        have h1 : ((region wk 640 ⋆ region (wk + BitVec.ofNat 64 640) hashKWorkBytes) ⋆
            (region out 64 ⋆ region msg mlen.toNat ⋆ R)) m2 := sep_cast hm2 (by ac_rfl)
        rw [← region_split (by decide)] at h1; exact h1
      refine ctMemzero_call wk 960#64 (region out 64 ⋆ region msg mlen.toNat ⋆ R) hmg
        fun m3 hm3 => by
          t_ct_unfold_raw
          simpa [sha512HashLeak, hmok, List.append_assoc] using hQ m3 (sep_cast hm3 (by ac_rfl))
private theorem hmacSha512_ct_xor_iv_comp (wk pad : BitVec 64)
    {R0 : Mem 64 → Prop} {k : Expr Val (ContG LeakTrace) [i64]} {m : Mem 64} {tr0 : LeakTrace}
    (Q : PostG LeakTrace [i64]) (X : XPostG LeakTrace) (hm : (region wk 640 ⋆
      region (wk + 640) 64 ⋆ region (wk + 704) 256 ⋆ region (wk + 960) 128 ⋆ R0) m)
    (hk : ∀ m', (region wk 640 ⋆ region (wk + 640) 64 ⋆ region (wk + 704) 256 ⋆
        region (wk + 960) 128 ⋆ R0) m' → wpGen ObsSem.ct sha512CtEnv Q X k m'
        (tr0 ++ forLeak 16 (fun i => [.load i64 ((wk + 960) + BitVec.ofNat 64 (8 * i)),
          .store i64 ((wk + 832) + BitVec.ofNat 64 (8 * i))]) ++ [.call "sha512_init_iv"] ++
          sha512InitIvLeak (wk + 640) ++ [.call "sha512_compress_w"] ++
          sha512CompressWLeak (wk + 640) (wk + 832) wk (wk + 704))) :
    wpGen ObsSem.ct sha512CtEnv Q X (xorPadBlockK (wk + 832) (wk + 960) pad
        (.call "sha512_init_iv" (as := [i64]) (bs := []) (.var (wk + 640), ()) fun _ =>
         .call "sha512_compress_w" (as := [i64, i64, i64, i64]) (bs := [])
           (.var (wk + 640), .var (wk + 832), .var wk, .var (wk + 704), ()) fun _ => k))
      m tr0 := by
  have h704 : region (wk + 704) 256 = region (wk + 704) 128 ⋆ region (wk + 832) 128 := by
    rw [show (256 : Nat) = 128 + 128 from rfl, region_split (by decide),
      show (wk + 704) + BitVec.ofNat 64 128 = wk + 832 by rw [BitVec.add_assoc]; rfl]
  rw [h704] at hm; obtain ⟨Rxor, hRxor⟩ : ∃ Rxor, Rxor = region wk 640 ⋆ region (wk + 640) 64 ⋆
    region (wk + 704) 128 ⋆ R0 := ⟨_, rfl⟩
  refine wpGen_ct_xorPadBlock (wk + 832) (wk + 960) pad (R := Rxor)
    (by rw [hRxor]; exact sep_cast hm (by ac_rfl)) fun m1 hm1 => ?_
  rw [hRxor] at hm1
  refine ctInitIv_call (wk + 640) (region wk 640 ⋆ region (wk + 704) 128 ⋆
      region (wk + 832) 128 ⋆ region (wk + 960) 128 ⋆ R0) (sep_cast hm1 (by ac_rfl))
    fun m2 hm2 => ctCompressW_call (wk + 640) (wk + 832) wk (wk + 704) (region (wk + 960) 128 ⋆
      R0) (sep_cast hm2 (by ac_rfl)) fun m3 hm3 => by
    have hm3' : (region wk 640 ⋆ region (wk + 640) 64 ⋆ region (wk + 704) 256 ⋆
        region (wk + 960) 128 ⋆ R0) m3 := by rw [h704]; exact sep_cast hm3 (by ac_rfl)
    simpa only [List.append_assoc] using hk m3 hm3'
private theorem sep_hmac_m11_perm {A B C D E F G : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ (E ⋆ (F ⋆ G))) m) : ((F ⋆ A) ⋆ (B ⋆ C ⋆ D ⋆ E ⋆ G)) m := by
  have h1 : (((A ⋆ B ⋆ C) ⋆ D) ⋆ (E ⋆ F ⋆ G)) m := by simpa only [sep_assoc] using h
  have h2 : ((A ⋆ (B ⋆ C ⋆ D)) ⋆ (F ⋆ (E ⋆ G))) m := by
    rw [show E ⋆ F ⋆ G = F ⋆ (E ⋆ G) by ac_rfl] at h1; simpa only [sep_assoc] using h1
  simpa only [sep_assoc] using (sep_cast h2 (by ac_rfl) : ((F ⋆ A) ⋆ ((B ⋆ C ⋆ D) ⋆ (E ⋆ G))) m)
private theorem sep_hmac_m12_perm {A B C D E F G : Mem 64 → Prop} {m : Mem 64}
    (h : ((F ⋆ A) ⋆ (B ⋆ C ⋆ D ⋆ E ⋆ G)) m) : ((C ⋆ A ⋆ D ⋆ E ⋆ B) ⋆ (F ⋆ G)) m := by
  have h1 : ((F ⋆ A) ⋆ ((B ⋆ C ⋆ D) ⋆ (E ⋆ G))) m := by simpa only [sep_assoc] using h
  have h2 : ((A ⋆ (B ⋆ C ⋆ D) ⋆ E) ⋆ (F ⋆ G)) m := sep_cast h1 (by ac_rfl)
  rw [show A ⋆ (B ⋆ C ⋆ D) ⋆ E = C ⋆ A ⋆ D ⋆ E ⋆ B by ac_rfl] at h2; exact h2
private theorem ctFin64_call {st msg kptr wk : BitVec 64} {R : Mem 64 → Prop}
    {k : Expr Val (ContG LeakTrace) [i64]} {m : Mem 64} {tr : LeakTrace} (Q : PostG LeakTrace [i64])
    (X : XPostG LeakTrace) (hm : (region st 64 ⋆ region msg 64 ⋆ region kptr 640 ⋆
      region wk 256 ⋆ R) m) (hk : ∀ m', (region st 64 ⋆ region msg 64 ⋆ region kptr 640 ⋆
        region wk 256 ⋆ R) m' → wpGen ObsSem.ct sha512CtEnv Q X k m'
        (tr ++ [.call "sha512_finalize_tail"] ++ sha512FinalizeTailLeak st msg 64 kptr wk)) :
    wpGen ObsSem.ct sha512CtEnv Q X (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [])
      "sha512_finalize_tail" (.var st, .var msg, .imm 64, .imm 192, .var kptr, .var wk, ())
      fun _ => k) m tr := by
  refine wpGen_ct_call_has (fun _ m1 tr1 => (region st 64 ⋆ region msg 64 ⋆ region kptr 640 ⋆
      region wk 256 ⋆ R) m1 ∧ tr1 = (tr ++ [.call "sha512_finalize_tail"]) ++
      sha512FinalizeTailLeak st msg 64 kptr wk) ?_ ?_
  · rw [show sha512CtEnv.call "sha512_finalize_tail" [i64, i64, i64, i64, i64, i64] [] =
        sha512FinalizeTailCtSpec from rfl]
    simp only [sha512FinalizeTailCtSpec, vals, Arg.val]
    exact ⟨64, R, by decide, by decide, by decide, hm, fun _ hm1 => ⟨hm1, trivial⟩⟩
  · rintro ⟨⟩ m1 tr1 ⟨hm1, rfl⟩; simpa only [List.append_assoc] using hk m1 hm1
private theorem hmacSha512_ct_after_key {out key klen msg mlen wk : BitVec 64}
    {R : Mem 64 → Prop} {m3 : Mem 64} {tr trA : LeakTrace} (Q : PostG LeakTrace [i64])
    (X : XPostG LeakTrace) (hkok : klen.toNat < maxMsgBytes) (hmok : mlen.toNat < maxMsgBytes)
    (hQ : ∀ m', (region out 64 ⋆ region key klen.toNat ⋆ region msg mlen.toNat ⋆
        region wk hmacWorkBytes ⋆ R) m' →
      Q (1#64, ()) m' (tr ++ hmacSha512Leak out key klen msg mlen wk))
    (htrA : trA = tr ++ [.branch false, .branch false, .call "sha512_init_k"] ++
      sha512InitKLeak wk ++ forLeak 16 (fun i => [.store i64 ((wk + 960) + BitVec.ofNat 64
        (8 * i))]) ++ (if 128 < klen.toNat then [.branch true, .call "sha512_hash_k"] ++
          sha512HashKLeak (wk + 960) key klen wk (wk + 640) else [.branch false] ++ forLeak
          klen.toNat fun i => [.load i8 (key + BitVec.ofNat 64 i), .store i8 ((wk + 960) +
          BitVec.ofNat 64 i)])) (hm3 : (region wk 640 ⋆ region (wk + 640) 64 ⋆
      region (wk + 704) 256 ⋆ region (wk + 960) 128 ⋆ region (wk + 1088) 64 ⋆
      region out 64 ⋆ region key klen.toNat ⋆ region msg mlen.toNat ⋆ R) m3) :
    wpGen ObsSem.ct sha512CtEnv Q X (xorPadBlockK (wk + 832) (wk + 960) ipadWord64
        (.call "sha512_init_iv" (as := [i64]) (bs := []) (.var (wk + 640), ()) fun _ =>
         .call "sha512_compress_w" (as := [i64, i64, i64, i64]) (bs := [])
           (.var (wk + 640), .var (wk + 832), .var wk, .var (wk + 704), ()) fun _ =>
         .let_ (op2 (.lshr i64) (.var mlen) (.imm 7)) fun (nb, _) =>
         .let_ (op2 (.and i64) (.var mlen) (.imm 127)) fun (rem, _) =>
         .let_ (op1 (.not i64) (.imm 127)) fun (mask, _) =>
         .let_ (op2 (.and i64) (.var mlen) (.var mask)) fun (al, _) =>
         .call "sha512_compress_blocks" (as := [i64, i64, i64, i64, i64]) (bs := [])
           (.var (wk + 640), .var msg, .var nb, .var wk, .var (wk + 704), ()) fun _ =>
         .let_ (op2 (.add i64) (.var msg) (.var al)) fun (tailp, _) =>
         .let_ (op2 (.add i64) (.var mlen) (.imm 128)) fun (tot, _) =>
         .call "sha512_finalize_tail" (as := [i64, i64, i64, i64, i64, i64]) (bs := [])
           (.var (wk + 640), .var tailp, .var rem, .var tot, .var wk, .var (wk + 704), ()) fun _ =>
         .call "sha512_store_be" (as := [i64, i64]) (bs := [])
           (.var (wk + 1088), .var (wk + 640), ()) fun _ =>
         xorPadBlockK (wk + 832) (wk + 960) opadWord64
           (.call "sha512_init_iv" (as := [i64]) (bs := []) (.var (wk + 640), ()) fun _ =>
            .call "sha512_compress_w" (as := [i64, i64, i64, i64]) (bs := [])
              (.var (wk + 640), .var (wk + 832), .var wk, .var (wk + 704), ()) fun _ =>
            .call "sha512_finalize_tail" (as := [i64, i64, i64, i64, i64, i64]) (bs := [])
              (.var (wk + 640), .var (wk + 1088), .imm 64, .imm 192, .var wk, .var (wk + 704), ())
              fun _ => .call "sha512_store_be" (as := [i64, i64]) (bs := [])
              (.var out, .var (wk + 640), ()) fun _ => .call "sha512_memzero" (as := [i64, i64])
              (bs := []) (.var wk, .imm 1152, ()) fun _ => .ret (.imm 1, ())))) m3 trA := by
  obtain ⟨Rrest, hRrest⟩ : ∃ Rrest, Rrest = region key klen.toNat ⋆ region msg mlen.toNat :=
    ⟨_, rfl⟩
  obtain ⟨Rrr, hRrr⟩ : ∃ Rrr, Rrr = Rrest ⋆ R := ⟨_, rfl⟩
  obtain ⟨R0, hR0⟩ : ∃ R0, R0 = region (wk + 1088) 64 ⋆ region out 64 ⋆ Rrr := ⟨_, rfl⟩
  have hm3' : (region wk 640 ⋆ region (wk + 640) 64 ⋆ region (wk + 704) 256 ⋆
      region (wk + 960) 128 ⋆ R0) m3 := by rw [hR0, hRrr, hRrest]; exact sep_cast hm3 (by ac_rfl)
  refine hmacSha512_ct_xor_iv_comp wk ipadWord64 Q X (R0 := R0) hm3' fun m6 hm6 => by
    t_ct_unfold_raw; obtain ⟨R1, hR1⟩ : ∃ R1, R1 = region (wk + 960) 128 ⋆ region out 64 ⋆
      region key klen.toNat ⋆ R := ⟨_, rfl⟩
    refine wpGen_ct_stream_steps true Q X hmok (st := wk + 640) (wk256 := wk + 704)
      (out := wk + 1088) (msg := msg) (kptr := wk) (R := R1)
      (by rw [hR0, hRrr, hRrest] at hm6; rw [hR1]; exact sep_cast hm6 (by ac_rfl))
      fun m7 hm7 => ?_
    refine hmacSha512_ct_xor_iv_comp wk opadWord64 Q X (R0 := R0)
      (by rw [hR1] at hm7; rw [hR0, hRrr, hRrest]; exact sep_cast hm7 (by ac_rfl))
      fun m10 hm10 => ?_
    obtain ⟨Rext, hRext⟩ : ∃ Rext, Rext = region out 64 ⋆ Rrr := ⟨_, rfl⟩
    obtain ⟨Rfin, hRfin⟩ : ∃ Rfin, Rfin = region (wk + 960) 128 ⋆ Rext := ⟨_, rfl⟩
    have hmg2 : (region (wk + 640) 64 ⋆ region (wk + 1088) 64 ⋆ region wk 640 ⋆
        region (wk + 704) finalizeWorkBytes ⋆ Rfin) m10 := by
      rw [hR0] at hm10; rw [show finalizeWorkBytes = 256 from rfl, hRfin, hRext]
      exact sep_cast hm10 (by ac_rfl)
    refine ctFin64_call (R := Rfin) Q X (by simpa [finalizeWorkBytes] using hmg2) fun m11 hm11 => by
      rw [hRfin, hRext] at hm11; refine ctStoreBe_call out (wk + 640) (region (wk + 1088) 64 ⋆
          region wk 640 ⋆ region (wk + 704) 256 ⋆ region (wk + 960) 128 ⋆ Rrr)
          (sep_hmac_m11_perm hm11) fun m12 hm12 => by
        have hm12_wk : (region wk hmacWorkBytes ⋆ (region out 64 ⋆ Rrr)) m12 := by
          rw [region_hmacWorkBytes wk]; exact sep_hmac_m12_perm hm12
        refine ctMemzero_call wk 1152#64 (region out 64 ⋆ Rrr) hm12_wk fun m13 hm13 => by
          t_ct_unfold_raw; rw [hRrr, hRrest] at hm13
          have hfin := hQ m13 (sep_cast hm13 (by ac_rfl)); rw [htrA]
          simp only [hmacSha512Leak, hkok, hmok, ite_true, List.append_assoc] at hfin ⊢; exact hfin
public theorem hmacSha512_ct :
    ∀ xs m tr Q X, hmacSha512CtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct sha512CtEnv hmacSha512Fn.body xs m tr Q X := by
  rintro ⟨out, key, klen, msg, mlen, wk, ⟨⟩⟩ m tr Q X hpre
  dsimp only [Func.wpGen, hmacSha512Fn, hmacSha512Leak]; dsimp only [hmacSha512CtSpec] at hpre
  t_ct_unfold_raw; have huk := bv64_ule_maxMsg klen; have hum := bv64_ule_maxMsg mlen
  dsimp only [CmpOp.evalBits]; refine ⟨fun hge_k => ?_, fun hlt_k => ?_⟩
  · simpa [hmacSha512Leak, huk.1 hge_k, hge_k] using hpre
  · have hkok := huk.2 hlt_k; refine ⟨fun hge_m => ?_, fun hlt_m => ?_⟩
    · simpa [hmacSha512Leak, hkok, hum.1 hge_m, hlt_k, hge_m] using hpre
    · have hmok := hum.2 hlt_m; simp only [hkok, hmok, and_true, ite_true] at hpre
      rcases hpre with ⟨R, hm, hQ⟩
      have hwk_al : (region wk 640 ⋆ region (wk + 640) 64 ⋆ region (wk + 704) 256 ⋆ region (wk +
          960) 128 ⋆ region (wk + 1088) 64 ⋆ region out 64 ⋆ region key klen.toNat ⋆ region msg
          mlen.toNat ⋆ R) m := by rw [region_hmacWorkBytes wk] at hm; exact sep_cast hm (by ac_rfl)
      obtain ⟨Rk, hRk⟩ : ∃ Rk, Rk = region (wk + 640) 64 ⋆ region (wk + 704) 256 ⋆ region (wk +
        960) 128 ⋆ region (wk + 1088) 64 ⋆ region out 64 ⋆ region key klen.toNat ⋆ region msg
        mlen.toNat ⋆ R := ⟨_, rfl⟩
      rw [hlt_k, hlt_m]
      refine ctInitK_call wk Rk (by rw [hRk]; exact sep_cast hwk_al (by ac_rfl)) fun m1 hm1 => by
        t_ct_unfold_raw; rw [hRk] at hm1
        obtain ⟨Rz, hRz⟩ : ∃ Rz, Rz = region wk 640 ⋆ region (wk + 640) 64 ⋆ region (wk + 704)
          256 ⋆ region key klen.toNat ⋆ region (wk + 1088) 64 ⋆ region out 64 ⋆ region msg
          mlen.toNat ⋆ R := ⟨_, rfl⟩
        refine wpGen_ct_zeroU64 (wk + 960) 16#64 (len := 128) (R := Rz) (by decide) (by decide)
          (by rw [hRz]; exact sep_cast hm1 (by ac_rfl)) fun m2 hm2 => ?_
        t_ct_unfold_raw; rw [hRz] at hm2
        let trA := tr ++ [.branch false, .branch false, .call "sha512_init_k"] ++
          sha512InitKLeak wk ++ forLeak 16 (fun i => [.store i64 ((wk + 960) + BitVec.ofNat 64
            (8 * i))]) ++ (if 128 < klen.toNat then [.branch true, .call "sha512_hash_k"] ++
              sha512HashKLeak (wk + 960) key klen wk (wk + 640) else [.branch false] ++ forLeak
              klen.toNat fun i => [.load i8 (key + BitVec.ofNat 64 i), .store i8 ((wk + 960) +
              BitVec.ofNat 64 i)])
        let Inv0 : Mem 64 → Prop := region wk 640 ⋆ region (wk + 640) 64 ⋆ region (wk + 704) 256 ⋆
          region (wk + 960) 128 ⋆ region (wk + 1088) 64 ⋆ region out 64 ⋆ region key klen.toNat ⋆
          region msg mlen.toNat ⋆ R
        refine wpGen_ct_join_group (ts := []) (fun _ m' tr' => Inv0 m' ∧ tr' = trA) ?_ ?_
        · exact fun _ _ m3 tr3 ⟨hm3, htr3⟩ => by
            t_ct_unfold_raw; subst htr3; exact hmacSha512_ct_after_key Q X hkok hmok hQ rfl hm3
        · intro J hJ
          have hugt := bv64_ugt_const klen (c := 128) (by decide)
          have h960 : region (wk + 960) 128 = region (wk + 960) 64 ⋆ region (wk + 1024) 64 := by
            rw [show (128 : Nat) = 64 + 64 from rfl, region_split (by decide),
              show (wk + 960) + BitVec.ofNat 64 64 = wk + 1024 by rw [BitVec.add_assoc]; rfl]
          have hk320 : region (wk + 640) hashKWorkBytes = region (wk + 640) 64 ⋆
              region (wk + 704) 256 := by
            rw [show hashKWorkBytes = 64 + 256 from rfl, region_split (by decide),
              show (wk + 640) + BitVec.ofNat 64 64 = wk + 704 by rw [BitVec.add_assoc]; rfl]
          t_ct_unfold_raw; dsimp only [CmpOp.evalBits]; refine ⟨fun hgt => ?_, fun hle => ?_⟩
          · have hkgt := hugt.1 hgt
            obtain ⟨Rtail, hRtail⟩ : ∃ Rtail, Rtail = region (wk + 1088) 64 ⋆ region out 64 ⋆
              region msg mlen.toNat ⋆ R := ⟨_, rfl⟩
            have hm2_960 := hm2; rw [h960] at hm2_960
            have hm2_sp : (region (wk + 960) 64 ⋆ region key klen.toNat ⋆ region wk 640 ⋆
                region (wk + 640) hashKWorkBytes ⋆ (region (wk + 1024) 64 ⋆ Rtail)) m2 := by
              rw [hk320, hRtail]; exact sep_cast hm2_960 (by ac_rfl)
            refine wpGen_ct_call_has (fun _ m3 tr3 => (region (wk + 960) 64 ⋆ region key
                klen.toNat ⋆ region wk 640 ⋆ region (wk + 640) hashKWorkBytes ⋆
                (region (wk + 1024) 64 ⋆ Rtail)) m3 ∧ tr3 = trA) ?_ ?_
            · rw [show sha512CtEnv.call "sha512_hash_k" [i64, i64, i64, i64, i64] [i64] =
                  sha512HashKCtSpec from rfl]
              simp only [sha512HashKCtSpec, ctSpecCond, vals, Arg.val, hkok, ite_true]
              have h16 : (16#64 : BitVec 64).toNat = 16 := by decide
              exact ⟨region (wk + 1024) 64 ⋆ Rtail, hm2_sp, fun m3 hm3 => ⟨hm3, by
                rw [hgt]; dsimp only [trA]; simp [hkgt, h16, List.append_assoc]⟩⟩
            · rintro _ m3 tr3 ⟨hm3, rfl⟩; t_ct_unfold_raw
              have hm3' : (region wk 640 ⋆ region (wk + 640) hashKWorkBytes ⋆
                  (region (wk + 960) 64 ⋆ region (wk + 1024) 64) ⋆ Rtail ⋆
                  region key klen.toNat) m3 := sep_cast hm3 (by ac_rfl)
              rw [hk320, ← h960, hRtail] at hm3'
              exact hJ () m3 _ ⟨by dsimp only [Inv0]; exact sep_cast hm3' (by ac_rfl), rfl⟩
          · have hkle := hugt.2 hle; have hle' : (128#64).ult klen = false := hle
            obtain ⟨Rcpy, hRcpy⟩ : ∃ Rcpy, Rcpy = region wk 640 ⋆ region (wk + 640) 64 ⋆
              region (wk + 704) 256 ⋆ region (wk + 1088) 64 ⋆ region out 64 ⋆ region msg
              mlen.toNat ⋆ R := ⟨_, rfl⟩
            refine wpGen_ct_copyBytes (wk + 960) key klen (dlen := 128) (slen := klen.toNat) (R :=
              Rcpy) (Nat.le_of_not_lt hkle) (Nat.le_refl _) (by decide) (Nat.le_of_lt klen.isLt)
              (by rw [hRcpy]; exact sep_cast hm2 (by ac_rfl)) fun m3 hm3 => by
                t_ct_unfold_raw; rw [hRcpy] at hm3
                exact hJ () m3 _ ⟨by dsimp only [Inv0]; exact sep_cast hm3 (by ac_rfl),
                  by simp [trA, hkle, hle', List.append_assoc]⟩
public theorem hkdfExtractSha512_ct : ∀ xs m tr Q X, hkdfExtractSha512CtSpec xs m tr Q X →
    Func.wpGen ObsSem.ct sha512CtEnv hkdfExtractSha512Fn.body xs m tr Q X := by
  rintro ⟨prk, salt, slen, ikm, ilen, wk, ⟨⟩⟩ m tr Q X hpre
  dsimp only [Func.wpGen, hkdfExtractSha512Fn, hkdfExtractSha512Leak]
  dsimp only [hkdfExtractSha512CtSpec] at hpre
  by_cases hok : slen.toNat < maxMsgBytes ∧ ilen.toNat < maxMsgBytes
  · simp only [hok] at hpre; rcases hpre with ⟨R, hm, hQ⟩
    refine wpGen_ct_call_has (fun r m1 tr1 => r = (1#64, ()) ∧ Q (1#64, ()) m1 tr1 ∧
        tr1 = tr ++ hkdfExtractSha512Leak prk salt slen ikm ilen wk) ?_ ?_
    · rw [show sha512CtEnv.call "hmac_sha512" [i64, i64, i64, i64, i64, i64] [i64] =
          hmacSha512CtSpec from rfl]
      simp only [hmacSha512CtSpec, vals, Arg.val, hok]; exact ⟨R, hm, fun m1 hm1 =>
        ⟨rfl, List.append_assoc _ _ _ ▸ hQ m1 hm1, by simp [hkdfExtractSha512Leak,
        List.append_assoc]⟩⟩
    · rintro _ m1 tr1 ⟨rfl, hQ, rfl⟩; t_ct_unfold_raw; exact hQ
  · simp only [hok, ite_false] at hpre
    refine wpGen_ct_call_has (fun r m1 tr1 => r = (0#64, ()) ∧ Q (0#64, ()) m1 tr1 ∧
        tr1 = tr ++ hkdfExtractSha512Leak prk salt slen ikm ilen wk) ?_ ?_
    · rw [show sha512CtEnv.call "hmac_sha512" [i64, i64, i64, i64, i64, i64] [i64] =
          hmacSha512CtSpec from rfl]
      simp only [hmacSha512CtSpec, vals, Arg.val, hok, ite_false]; exact ⟨trivial,
        List.append_assoc _ _ _ ▸ hpre, by simp [hkdfExtractSha512Leak, List.append_assoc]⟩
    · rintro _ m1 tr1 ⟨rfl, hQ, rfl⟩; t_ct_unfold_raw; exact hQ
public abbrev hmacCtPre (out key klen msg mlen wk : BitVec 64) (m : Mem 64) : Prop :=
  if klen.toNat < maxMsgBytes ∧ mlen.toNat < maxMsgBytes then ∃ R, (region out 64 ⋆
    region key klen.toNat ⋆ region msg mlen.toNat ⋆ region wk hmacWorkBytes ⋆ R) m else True
public theorem sha512CompressW_isCT : Func.IsCT sha512CtEnv sha512CompressWFn.body (fun (p :
      BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) _ => (p.1, p.2.1, p.2.2.1, p.2.2.2, ()))
    (fun _ m => m) (fun p m => ∃ R, (region p.1 64 ⋆ region p.2.1 128 ⋆ region p.2.2.1 640 ⋆
      region p.2.2.2 128 ⋆ R) m) (fun p => sha512CompressWLeak p.1 p.2.1 p.2.2.1 p.2.2.2) :=
  fun _ _ _ ⟨_, hm⟩ => sha512CompressW_ct sha512CtEnv hm fun _ _ => rfl
private theorem isCT_of_cond_ct {as : List Ty} {body : Func as [i64]} {P : Type}
    {arg : P → Mem 64 → Tup Val as} {cond : P → Prop} [∀ p, Decidable (cond p)]
    {reg : P → Mem 64 → Prop} {leak : P → LeakTrace} (hct : ∀ p m tr₀ Q, ctSpecCond (cond p)
      (reg p) (leak p) Q m tr₀ → Func.wpGen ObsSem.ct sha512CtEnv body (arg p m) m tr₀ Q
      (fun _ _ _ _ _ => False)) : Func.IsCT sha512CtEnv body arg (fun _ m => m) (fun p m => if
      cond p then ∃ R, (reg p ⋆ R) m else True) leak := by
  intro p m tr₀ hval; apply hct p m tr₀; dsimp only [ctSpecCond]
  by_cases hok : cond p
  · rw [ite_eq_left hok] at hval ⊢; rcases hval with ⟨R, hm⟩; exact ⟨R, hm, fun _ _ => rfl⟩
  · rw [ite_eq_right hok]
public theorem sha512Hash_isCT : Func.IsCT sha512CtEnv sha512HashFn.body (fun (p :
      BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) _ => (p.1, p.2.1, p.2.2.1, p.2.2.2, ()))
    (fun _ m => m) (fun p m => if p.2.2.1.toNat < maxMsgBytes then ∃ R, (region p.1 64 ⋆
      region p.2.1 p.2.2.1.toNat ⋆ region p.2.2.2 hashWorkBytes ⋆ R) m else True)
    (fun p => sha512HashLeak p.1 p.2.1 p.2.2.1 p.2.2.2) :=
  isCT_of_cond_ct fun _ m tr₀ Q h => sha512Hash_ct _ m tr₀ Q _ h
public theorem hmacSha512_isCT : Func.IsCT sha512CtEnv hmacSha512Fn.body (fun (p : BitVec 64 ×
      BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) _ => (p.1, p.2.1, p.2.2.1,
      p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2, ())) (fun _ m => m) (fun p m => hmacCtPre p.1 p.2.1
      p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 m)
    (fun p => hmacSha512Leak p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) :=
  isCT_of_cond_ct fun _ m tr₀ Q h => hmacSha512_ct _ m tr₀ Q _ h
public theorem hkdfExtractSha512_isCT : Func.IsCT sha512CtEnv hkdfExtractSha512Fn.body (fun (p :
      BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) _ => (p.1, p.2.1,
      p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2, ())) (fun _ m => m) (fun p m => hmacCtPre p.1
      p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 m)
    (fun p => hkdfExtractSha512Leak p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) :=
  isCT_of_cond_ct fun _ m tr₀ Q h => hkdfExtractSha512_ct _ m tr₀ Q _ h
public theorem hmacSha512_noninterference {out key klen msg mlen wk : BitVec 64} {m₁ m₂ : Mem 64}
    (h1 : hmacCtPre out key klen msg mlen wk m₁) (h2 : hmacCtPre out key klen msg mlen wk m₂) :
    ∃ L, Func.wpGen ObsSem.ct sha512CtEnv hmacSha512Fn.body (out, key, klen, msg, mlen, wk, ()) m₁
        [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      Func.wpGen ObsSem.ct sha512CtEnv hmacSha512Fn.body (out, key, klen, msg, mlen, wk, ()) m₂
        [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference hmacSha512_isCT (pub := (out, key, klen, msg, mlen, wk)) h1 h2
end ConstantTime

end LeanQbe.T.Examples.Crypto.Sha512
