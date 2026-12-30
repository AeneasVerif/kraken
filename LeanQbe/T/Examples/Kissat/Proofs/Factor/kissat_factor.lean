/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Factor
public import LeanQbe.T.Examples.Kissat.Spec.Watch
public import LeanQbe.T.Examples.Kissat.Spec.Heap
public import LeanQbe.T.Examples.Kissat.Spec.Limits
public import LeanQbe.T.Examples.Kissat.Src.Factor
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Factor.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Factor.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Factor.FactorTopHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Factor.FactorTopWp
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# WP Soundness Proof for `kissat_factor` (`Proofs.Factor.kissat_factor`)

Verifies `Src.Factor.kissat_factor_body` against `Spec.Factor.factorSpec`
using direct `O(1)` `FC.Head` combinators.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Factor

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Factor
open LeanQbe.T.Examples.Kissat.Src.Factor

/-! ## 1. Pure `Nat`/`BitVec`, Separation, `ArrSet` & `FC.Head` Micro-Kit -/

section Kit
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}

private theorem kf_z64 (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
private theorem kf_add1_64 {x : BitVec 64} {n : Nat} (hx : x.toNat < n) (hn : n < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hx) hn)]
private theorem kf_add1_32 {x : BitVec 32} {n : Nat} (hx : x.toNat < n) (hn : n < 2 ^ 32) :
    (x + 1#32).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hx) hn)]
private theorem kf_sub1_32 {x : BitVec 32} (h : 0 < x.toNat) : (x - 1#32).toNat = x.toNat - 1 :=
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)
private theorem kf_sub_step {n k : Nat} (h : k < n) : n - (k + 1) < n - k :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self k)
private theorem kf_lt30 {n : Nat} (h : n < 2 * dimacsBound) : n < 2 ^ 30 :=
  Nat.lt_trans h (by decide)
private theorem kf_2lt32 {n : Nat} (h : n < 2 * dimacsBound) : 2 * n < 2 ^ 32 :=
  Nat.lt_trans (Nat.mul_lt_mul_of_pos_left h (by decide)) (by decide)
private theorem kf_2lt64 {n : Nat} (h : n < 2 * dimacsBound) : 2 * n < 2 ^ 64 :=
  Nat.lt_trans (Nat.mul_lt_mul_of_pos_left h (by decide)) (by decide)
private theorem kf_addr4 {b idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    b + idx * 4#64 = b + BitVec.ofNat 64 (i32.bytes * n) :=
  congrArg (b + ·) <| BitVec.eq_of_toNat_eq <| by
    change (idx * 4#64).toNat = (BitVec.ofNat 64 (4 * n)).toNat
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), hn, Nat.mul_comm]
private theorem kf_addr1 {b idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    b + idx = b + BitVec.ofNat 64 (i8.bytes * n) :=
  congrArg (b + ·) <| BitVec.eq_of_toNat_eq <| by
    change idx.toNat = (BitVec.ofNat 64 (1 * n)).toNat
    rw [Nat.one_mul, BitVec.toNat_ofNat, ← hn, Nat.mod_eq_of_lt idx.isLt]

private theorem kf_assoc {A B C : Mem 64 → Prop} (h : (A ⋆ B ⋆ C) m) : (A ⋆ (B ⋆ C)) m :=
  sep_assoc A B C ▸ h
private theorem kf_unassoc {A B C : Mem 64 → Prop} (h : (A ⋆ (B ⋆ C)) m) : (A ⋆ B ⋆ C) m :=
  (sep_assoc A B C).symm ▸ h
private theorem kf_ld_l {P S : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (hm : (P ⋆ S) m) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; loadVal_frame h1 (hl hp1)
private theorem kf_ld_r {P S : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (hm : (P ⋆ S) m) (hl : ∀ {m1}, S m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  kf_ld_l (sep_comm P S ▸ hm) hl
private theorem kf_st_l {P P' S : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (hm : (P ⋆ S) m) (hs : ∀ {m1}, P m1 → storeOk m1 t a ∧ P' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P' ⋆ S) (storeMem m t a v) :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; let ⟨hok, hp'⟩ := hs hp1
  ⟨storeOk_frame h1 hok, sep_eq_subst hp' (storeMem_frame h1 hok v)⟩
private theorem kf_st_r {P S S' : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (hm : (P ⋆ S) m) (hs : ∀ {m1}, S m1 → storeOk m1 t a ∧ S' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P ⋆ S') (storeMem m t a v) :=
  let ⟨hok, h'⟩ := kf_st_l (sep_comm P S ▸ hm) hs; ⟨hok, sep_comm S' P ▸ h'⟩

private theorem kf_hdr_ld_base {hp : BitVec 64} {h0 : FullHdr} {val : BitVec 64} {off : Nat}
    {m1 : Mem 64} (hoff : off + 8 ≤ 1152)
    (hs : (h0.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt) (hh : h0.At hp = m1) :
    loadVal m1 i64 (hp + BitVec.ofNat 64 off) = some val := by
  have hbl := FullHdr.toBytes_length h0
  have hsp := bytes_slice hp h0.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hs] at hsp; have hm1 : bytes hp h0.toBytes m1 := hh; rw [hsp] at hm1; exact loadVal_cell64 hm1
private theorem kf_hdr_st_base {hp : BitVec 64} {h0 h1 : FullHdr} {v0 v : BitVec 64} {off : Nat}
    {m1 : Mem 64} (hoff : off + 8 ≤ 1152)
    (hs : (h0.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h0.toBytes.take off ++ Int.toBytes 8 v.toInt ++ h0.toBytes.drop (off + 8) = h1.toBytes)
    (hh : h0.At hp = m1) : storeOk m1 i64 (hp + BitVec.ofNat 64 off) ∧
      Eq (h1.At hp) (storeMem m1 i64 (hp + BitVec.ofNat 64 off) v) := by
  have hbl := FullHdr.toBytes_length h0
  have hsp := bytes_slice hp h0.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hs] at hsp; have hm1 : bytes hp h0.toBytes m1 := hh; rw [hsp] at hm1
  have hr := store_cell64 v hm1; refine ⟨hr.1, ?_⟩; show bytes hp h1.toBytes _
  rw [← hupd, bytes_slice_replace hp h0.toBytes (Int.toBytes 8 v.toInt) off 8
    (hbl.symm ▸ hoff) (Int.toBytes_length _ _) (hbl.symm ▸ (by decide))]; exact hr.2
private theorem kf_ld_hdr {hp : BitVec 64} {h0 : FullHdr} {S : Mem 64 → Prop}
    {off : Nat} {val : BitVec 64} {k : Val i64 → Expr Val Cont rs}
    (hoff : off + 8 ≤ 1152) (hs : (h0.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (Eq (h0.At hp) ⋆ S) m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .load i64 (.var p.1) k) m :=
  head_wp_add rfl rfl <| head_wp_load rfl (kf_ld_l hm (kf_hdr_ld_base hoff hs)) hk
private theorem kf_st_hdr {hp : BitVec 64} {h0 h1 : FullHdr} {S : Mem 64 → Prop}
    {off : Nat} {v0 v : BitVec 64} {k : Expr Val Cont rs}
    (hoff : off + 8 ≤ 1152) (hs : (h0.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h0.toBytes.take off ++ Int.toBytes 8 v.toInt ++ h0.toBytes.drop (off + 8) = h1.toBytes)
    (hm : (Eq (h0.At hp) ⋆ S) m) (hk : ∀ m', (Eq (h1.At hp) ⋆ S) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .store (t := i64) (.var v) (.var p.1) k) m :=
  head_wp_add rfl rfl <| head_wp_store rfl rfl (kf_st_l hm (kf_hdr_st_base hoff hs hupd)) hk

private theorem kf_wp_ld32 {base : BitVec 64} {idx : Arg Val i64} {i : Nat} {v : BitVec 32}
    {k : Val i32 → Expr Val Cont rs}
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * i)) = some v)
    (hi : idx.val.toNat = i) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ ⟨.mul i64, (idx, .imm 4, ())⟩ fun p1 =>
      .let_ ⟨.add i64, (.var base, .var p1.1, ())⟩ fun p2 => .load i32 (.var p2.1) k) m :=
  head_wp_mul (va := idx.val) (vb := 4#64) rfl rfl <|
    head_wp_add (va := base) (vb := idx.val * 4#64) rfl rfl <|
    head_wp_load (kf_addr4 hi) hl hk
private theorem kf_wp_st32 {base : BitVec 64} {idx : Arg Val i64} {val : Arg Val i32}
    {i : Nat} {vv : BitVec 32} {P : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hs : storeOk m i32 (base + BitVec.ofNat 64 (i32.bytes * i)) ∧
      P (storeMem m i32 (base + BitVec.ofNat 64 (i32.bytes * i)) vv))
    (hi : idx.val.toNat = i) (hv : val.val = vv) (hk : ∀ m', P m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ ⟨.mul i64, (idx, .imm 4, ())⟩ fun p1 =>
      .let_ ⟨.add i64, (.var base, .var p1.1, ())⟩ fun p2 =>
      .store (t := i32) val (.var p2.1) k) m :=
  head_wp_mul (va := idx.val) (vb := 4#64) rfl rfl <|
    head_wp_add (va := base) (vb := idx.val * 4#64) rfl rfl <|
    ⟨kf_addr4 hi ▸ hs.1, hk _ (hv ▸ kf_addr4 hi ▸ hs.2)⟩
private theorem kf_wp_ld32_z {base : BitVec 64} {idx : Arg Val i32} {i : Nat} {v : BitVec 32}
    {k : Val i32 → Expr Val Cont rs}
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * i)) = some v)
    (hi : idx.val.toNat = i) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ ⟨.zext 32 64, (idx, ())⟩ fun p0 =>
      .let_ ⟨.mul i64, (.var p0.1, .imm 4, ())⟩ fun p1 =>
      .let_ ⟨.add i64, (.var base, .var p1.1, ())⟩ fun p2 => .load i32 (.var p2.1) k) m :=
  head_wp_zext (va := idx.val) rfl (by decide) <| kf_wp_ld32 hl ((kf_z64 idx.val).trans hi) hk
private theorem kf_wp_st32_z {base : BitVec 64} {idx val : Arg Val i32}
    {i : Nat} {vv : BitVec 32} {P : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hs : storeOk m i32 (base + BitVec.ofNat 64 (i32.bytes * i)) ∧
      P (storeMem m i32 (base + BitVec.ofNat 64 (i32.bytes * i)) vv))
    (hi : idx.val.toNat = i) (hv : val.val = vv) (hk : ∀ m', P m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ ⟨.zext 32 64, (idx, ())⟩ fun p0 =>
      .let_ ⟨.mul i64, (.var p0.1, .imm 4, ())⟩ fun p1 =>
      .let_ ⟨.add i64, (.var base, .var p1.1, ())⟩ fun p2 =>
      .store (t := i32) val (.var p2.1) k) m :=
  head_wp_zext (va := idx.val) rfl (by decide) <|
    kf_wp_st32 hs ((kf_z64 idx.val).trans hi) hv hk
private theorem kf_wp_ptr32_z {base : BitVec 64} {idx : Arg Val i32} {i : Nat}
    {k : K1 rs i64} (hi : idx.val.toNat = i)
    (hk : wp Γ Q X (k (base + BitVec.ofNat 64 (i32.bytes * i), ())) m) :
    wp Γ Q X (.let_ ⟨.zext 32 64, (idx, ())⟩ fun p0 =>
      .let_ ⟨.mul i64, (.var p0.1, .imm 4, ())⟩ fun p1 =>
      .let_ ⟨.add i64, (.var base, .var p1.1, ())⟩ k) m :=
  head_wp_zext (va := idx.val) rfl (by decide) <|
    head_wp_mul (va := idx.val.setWidth 64) (vb := 4#64) rfl rfl <|
    head_wp_add (va := base) (vb := idx.val.setWidth 64 * 4#64) rfl rfl <| by
      rw [kf_addr4 ((kf_z64 idx.val).trans hi)]; exact hk
private theorem kf_wp_ld32_s0 {base : BitVec 64} {v : BitVec 32} {k : Val i32 → Expr Val Cont rs}
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * 0)) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ ⟨.sext 32 64, (.imm (t := i32) 0, ())⟩ fun p0 =>
      .let_ ⟨.mul i64, (.var p0.1, .imm 4, ())⟩ fun p1 =>
      .let_ ⟨.add i64, (.var base, .var p1.1, ())⟩ fun p2 => .load i32 (.var p2.1) k) m :=
  head_wp_sext (va := 0#32) rfl (by decide) <| kf_wp_ld32 hl rfl hk
private theorem kf_wp_ptr32_s0 {base : BitVec 64} {k : K1 rs i64}
    (hk : wp Γ Q X (k (base + BitVec.ofNat 64 (i32.bytes * 0), ())) m) :
    wp Γ Q X (.let_ ⟨.sext 32 64, (.imm (t := i32) 0, ())⟩ fun p0 =>
      .let_ ⟨.mul i64, (.var p0.1, .imm 4, ())⟩ fun p1 =>
      .let_ ⟨.add i64, (.var base, .var p1.1, ())⟩ k) m :=
  head_wp_sext (va := 0#32) rfl (by decide) <|
    head_wp_mul (va := 0#64) (vb := 4#64) rfl rfl <|
    head_wp_add (va := base) (vb := 0#64) rfl rfl hk
private theorem kf_wp_st32_at {addr : BitVec 64} {val : Arg Val i32} {vv : BitVec 32}
    {P : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hs : storeOk m i32 addr ∧ P (storeMem m i32 addr vv))
    (hv : val.val = vv) (hk : ∀ m', P m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i32) val (.var addr) k) m :=
  ⟨hs.1, hk _ (hv ▸ hs.2)⟩
private theorem kf_wp_ld8 {base : BitVec 64} {idx : Arg Val i64} {i : Nat} {v : BitVec 8}
    {k : Val i8 → Expr Val Cont rs}
    (hl : loadVal m i8 (base + BitVec.ofNat 64 (i8.bytes * i)) = some v)
    (hi : idx.val.toNat = i) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ ⟨.add i64, (.var base, idx, ())⟩ fun p => .load i8 (.var p.1) k) m :=
  head_wp_add (va := base) (vb := idx.val) rfl rfl <| head_wp_load (kf_addr1 hi) hl hk
private theorem kf_wp_ld8_z {base : BitVec 64} {idx : Arg Val i32} {i : Nat} {v : BitVec 8}
    {k : Val i8 → Expr Val Cont rs}
    (hl : loadVal m i8 (base + BitVec.ofNat 64 (i8.bytes * i)) = some v)
    (hi : idx.val.toNat = i) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ ⟨.zext 32 64, (idx, ())⟩ fun p0 =>
      .let_ ⟨.add i64, (.var base, .var p0.1, ())⟩ fun p => .load i8 (.var p.1) k) m :=
  head_wp_zext (va := idx.val) rfl (by decide) <| kf_wp_ld8 hl ((kf_z64 idx.val).trans hi) hk

private theorem kf_jnz_ult {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont rs} (ha : a.val = va) (hb : b.val = vb)
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ult ha hb <| head_wp_jnz rfl (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem kf_jnz_ugt {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont rs} (ha : a.val = va) (hb : b.val = vb)
    (hT : vb.toNat < va.toNat → wp Γ Q X e₁ m) (hF : va.toNat ≤ vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ugt ha hb <| head_wp_jnz rfl (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem kf_jnz_ule {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont rs} (ha : a.val = va) (hb : b.val = vb)
    (hT : va.toNat ≤ vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat < va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ule (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ule ha hb <| head_wp_jnz rfl (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (Nat.lt_of_not_le (of_decide_eq_false hf)))
private theorem kf_jnz_uge {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont rs} (ha : a.val = va) (hb : b.val = vb)
    (hT : vb.toNat ≤ va.toNat → wp Γ Q X e₁ m) (hF : va.toNat < vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_uge ha hb <| head_wp_jnz rfl (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (Nat.lt_of_not_le (of_decide_eq_false hf)))
private theorem kf_jnz_eq {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont rs} (ha : a.val = va) (hb : b.val = vb)
    (hT : va = vb → wp Γ Q X e₁ m) (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_eq ha hb <| head_wp_jnz rfl (fun ht => hT (beq_iff_eq.mp ht))
    (fun hf => hF (beq_eq_false_iff_ne.mp hf))
private theorem kf_jnz_ne {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont rs} (ha : a.val = va) (hb : b.val = vb)
    (hT : va ≠ vb → wp Γ Q X e₁ m) (hF : va = vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ne ha hb <| head_wp_jnz rfl (fun ht => hT (bne_iff_ne.mp ht))
    (fun hf => hF (bne_eq_false_iff_eq.mp hf))

end Kit

/-! ## 2. Frame Views (`ZeroMem`, `MainMem`, `FilterMem`, `EndZeroMem`) & `ArrSet` Bridges -/

private def ZeroMem (hp : BitVec 64) (h : FullHdr) (ws tm tr : List (BitVec 32))
    (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (Eq (h.At hp) ⋆ (array (t := i32) h.wsort ws ⋆
    (array (t := i32) h.tarjan_mark tm ⋆ (array (t := i32) h.tarjan_reach tr ⋆ R)))) m
private def MainMem (hp : BitVec 64) (h : FullHdr) (v8 : List (BitVec 8))
    (fl rp tm tr : List (BitVec 32)) (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (Eq (h.At hp) ⋆ (array (t := i8) h.values v8 ⋆ (array (t := i32) h.flags fl ⋆
    (array (t := i32) h.repr rp ⋆ (array (t := i32) h.tarjan_mark tm ⋆
      (array (t := i32) h.tarjan_reach tr ⋆ R)))))) m
private def FilterMem (hp : BitVec 64) (h : FullHdr) (v8 : List (BitVec 8))
    (fl rp : List (BitVec 32)) (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (Eq (h.At hp) ⋆ (array (t := i8) h.values v8 ⋆
    (array (t := i32) h.flags fl ⋆ (array (t := i32) h.repr rp ⋆ R)))) m
private def EndZeroMem (hp : BitVec 64) (h : FullHdr) (tm tr : List (BitVec 32))
    (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (Eq (h.At hp) ⋆ (array (t := i32) h.tarjan_mark tm ⋆
    (array (t := i32) h.tarjan_reach tr ⋆ R))) m

private theorem kf_arrSet_zero (h : FullHdr) (vs : ArrVals) :
    ArrSet h facZeroArrs vs = (array (t := i32) h.wsort vs.wsort ⋆
      (array (t := i32) h.tarjan_mark vs.tarjan_mark ⋆
        array (t := i32) h.tarjan_reach vs.tarjan_reach)) := by
  change (array (t := i32) h.wsort vs.wsort ⋆ (array (t := i32) h.tarjan_mark vs.tarjan_mark ⋆
    (array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆ emp))) = _; rw [sep_emp]
private theorem kf_arrSet_main (h : FullHdr) (vs : ArrVals) :
    ArrSet h facMainArrs vs = (array (t := i8) h.values vs.values ⋆
      (array (t := i32) h.flags vs.flags ⋆ (array (t := i32) h.repr vs.repr ⋆
        (array (t := i32) h.tarjan_mark vs.tarjan_mark ⋆
          array (t := i32) h.tarjan_reach vs.tarjan_reach)))) := by
  change (array (t := i8) h.values vs.values ⋆ (array (t := i32) h.flags vs.flags ⋆
    (array (t := i32) h.repr vs.repr ⋆ (array (t := i32) h.tarjan_mark vs.tarjan_mark ⋆
      (array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆ emp))))) = _; rw [sep_emp]
private theorem kf_arrSet_filter (h : FullHdr) (vs : ArrVals) :
    ArrSet h facFilterArrs vs = (array (t := i8) h.values vs.values ⋆
      (array (t := i32) h.flags vs.flags ⋆ array (t := i32) h.repr vs.repr)) := by
  change (array (t := i8) h.values vs.values ⋆ (array (t := i32) h.flags vs.flags ⋆
    (array (t := i32) h.repr vs.repr ⋆ emp))) = _; rw [sep_emp]
private theorem kf_arrSet_endZero (h : FullHdr) (vs : ArrVals) :
    ArrSet h facEndZeroArrs vs = (array (t := i32) h.tarjan_mark vs.tarjan_mark ⋆
      array (t := i32) h.tarjan_reach vs.tarjan_reach) := by
  change (array (t := i32) h.tarjan_mark vs.tarjan_mark ⋆
    (array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆ emp)) = _; rw [sep_emp]

private theorem kf_zm_of_carve {hp h vs R m}
    (hm : (Eq (h.At hp) ⋆ ArrSet h facZeroArrs vs ⋆ R) m) :
    ZeroMem hp h vs.wsort vs.tarjan_mark vs.tarjan_reach R m := by
  rw [kf_arrSet_zero] at hm; dsimp only [ZeroMem]
  rwa [sep_assoc (Eq (h.At hp)), sep_assoc (array (t := i32) h.wsort vs.wsort),
    sep_assoc (array (t := i32) h.tarjan_mark vs.tarjan_mark)] at hm
private theorem kf_zm_to_left {hp h ws tm tr R m} (hm : ZeroMem hp h ws tm tr R m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.wsort ws ⋆ array (t := i32) h.tarjan_mark tm ⋆
      array (t := i32) h.tarjan_reach tr ⋆ R) m := by
  dsimp only [ZeroMem] at hm
  rwa [← sep_assoc (Eq (h.At hp)), ← sep_assoc (Eq (h.At hp) ⋆ _),
    ← sep_assoc ((Eq (h.At hp) ⋆ _) ⋆ _)] at hm
private theorem kf_mm_of_carve {hp h vs R m}
    (hm : (Eq (h.At hp) ⋆ ArrSet h facMainArrs vs ⋆ R) m) :
    MainMem hp h vs.values vs.flags vs.repr vs.tarjan_mark vs.tarjan_reach R m := by
  rw [kf_arrSet_main] at hm; dsimp only [MainMem]
  rwa [sep_assoc (Eq (h.At hp)), sep_assoc (array (t := i8) h.values vs.values),
    sep_assoc (array (t := i32) h.flags vs.flags), sep_assoc (array (t := i32) h.repr vs.repr),
    sep_assoc (array (t := i32) h.tarjan_mark vs.tarjan_mark)] at hm
private theorem kf_mm_to_carve {hp h} {vs : ArrVals} {fl tm tr R m}
    (hm : MainMem hp h vs.values fl vs.repr tm tr R m) :
    (Eq (h.At hp) ⋆ ArrSet h facMainArrs (facSetMain vs fl tm tr) ⋆ R) m := by
  rw [kf_arrSet_main]; dsimp only [MainMem] at hm
  rwa [← sep_assoc (array (t := i32) h.tarjan_mark tm),
    ← sep_assoc (array (t := i32) h.repr vs.repr), ← sep_assoc (array (t := i32) h.flags fl),
    ← sep_assoc (array (t := i8) h.values vs.values), ← sep_assoc (Eq (h.At hp))] at hm
private theorem kf_mm_to_left {hp h v8 fl rp tm tr R m}
    (hm : MainMem hp h v8 fl rp tm tr R m) :
    (Eq (h.At hp) ⋆ array (t := i8) h.values v8 ⋆ array (t := i32) h.flags fl ⋆
      array (t := i32) h.repr rp ⋆ array (t := i32) h.tarjan_mark tm ⋆
      array (t := i32) h.tarjan_reach tr ⋆ R) m := by
  dsimp only [MainMem] at hm
  rwa [← sep_assoc (Eq (h.At hp)), ← sep_assoc (Eq (h.At hp) ⋆ _),
    ← sep_assoc ((Eq (h.At hp) ⋆ _) ⋆ _), ← sep_assoc (((Eq (h.At hp) ⋆ _) ⋆ _) ⋆ _),
    ← sep_assoc ((((Eq (h.At hp) ⋆ _) ⋆ _) ⋆ _) ⋆ _)] at hm
private theorem kf_mm_of_left {hp h v8 fl rp tm tr R m}
    (hm : (Eq (h.At hp) ⋆ array (t := i8) h.values v8 ⋆ array (t := i32) h.flags fl ⋆
      array (t := i32) h.repr rp ⋆ array (t := i32) h.tarjan_mark tm ⋆
      array (t := i32) h.tarjan_reach tr ⋆ R) m) :
    MainMem hp h v8 fl rp tm tr R m := by
  dsimp only [MainMem]
  rwa [sep_assoc ((((Eq (h.At hp) ⋆ _) ⋆ _) ⋆ _) ⋆ _),
    sep_assoc (((Eq (h.At hp) ⋆ _) ⋆ _) ⋆ _), sep_assoc ((Eq (h.At hp) ⋆ _) ⋆ _),
    sep_assoc (Eq (h.At hp) ⋆ _), sep_assoc (Eq (h.At hp))] at hm
private theorem kf_fm_of_carve {hp h vs R m}
    (hm : (Eq (h.At hp) ⋆ ArrSet h facFilterArrs vs ⋆ R) m) :
    FilterMem hp h vs.values vs.flags vs.repr R m := by
  rw [kf_arrSet_filter] at hm; dsimp only [FilterMem]
  rwa [sep_assoc (Eq (h.At hp)), sep_assoc (array (t := i8) h.values vs.values),
    sep_assoc (array (t := i32) h.flags vs.flags)] at hm
private theorem kf_fm_to_carve {hp h} {vs : ArrVals} {fl R m}
    (hm : FilterMem hp h vs.values fl vs.repr R m) :
    (Eq (h.At hp) ⋆ ArrSet h facFilterArrs (vs.set .flags fl) ⋆ R) m := by
  rw [kf_arrSet_filter]; dsimp only [FilterMem] at hm
  rwa [← sep_assoc (array (t := i32) h.flags fl),
    ← sep_assoc (array (t := i8) h.values vs.values), ← sep_assoc (Eq (h.At hp))] at hm
private theorem kf_ez_of_carve {hp h vs R m}
    (hm : (Eq (h.At hp) ⋆ ArrSet h facEndZeroArrs vs ⋆ R) m) :
    EndZeroMem hp h vs.tarjan_mark vs.tarjan_reach R m := by
  rw [kf_arrSet_endZero] at hm; dsimp only [EndZeroMem]
  rwa [sep_assoc (Eq (h.At hp)), sep_assoc (array (t := i32) h.tarjan_mark vs.tarjan_mark)] at hm
private theorem kf_ez_to_carve {hp h} {vs : ArrVals} {tm tr R m}
    (hm : EndZeroMem hp h tm tr R m) :
    (Eq (h.At hp) ⋆ ArrSet h facEndZeroArrs (facSetTmTr vs tm tr) ⋆ R) m := by
  rw [kf_arrSet_endZero]; dsimp only [EndZeroMem] at hm
  rwa [← sep_assoc (array (t := i32) h.tarjan_mark tm), ← sep_assoc (Eq (h.At hp))] at hm

private theorem kf_zm_st_ws {hp h ws tm tr R m i} (v : BitVec 32) (hi : i < ws.length)
    (hm : ZeroMem hp h ws tm tr R m) :
    storeOk m i32 (h.wsort + BitVec.ofNat 64 (i32.bytes * i)) ∧
    ZeroMem hp h (ws.set i v) tm tr R
      (storeMem m i32 (h.wsort + BitVec.ofNat 64 (i32.bytes * i)) v) :=
  kf_st_r hm fun h1 => store_array (t := i32) v (by decide) hi h1
private theorem kf_zm_st_tm {hp h ws tm tr R m i} (v : BitVec 32) (hi : i < tm.length)
    (hm : ZeroMem hp h ws tm tr R m) :
    storeOk m i32 (h.tarjan_mark + BitVec.ofNat 64 (i32.bytes * i)) ∧
    ZeroMem hp h ws (tm.set i v) tr R
      (storeMem m i32 (h.tarjan_mark + BitVec.ofNat 64 (i32.bytes * i)) v) :=
  kf_st_r hm fun h1 => kf_st_r h1 fun h2 => store_array (t := i32) v (by decide) hi h2
private theorem kf_zm_st_tr {hp h ws tm tr R m i} (v : BitVec 32) (hi : i < tr.length)
    (hm : ZeroMem hp h ws tm tr R m) :
    storeOk m i32 (h.tarjan_reach + BitVec.ofNat 64 (i32.bytes * i)) ∧
    ZeroMem hp h ws tm (tr.set i v) R
      (storeMem m i32 (h.tarjan_reach + BitVec.ofNat 64 (i32.bytes * i)) v) :=
  kf_st_r hm fun h1 => kf_st_r h1 fun h2 => kf_st_r h2 fun h3 =>
    store_array (t := i32) v (by decide) hi h3
private theorem kf_mm_ld_val {hp h v8 fl rp tm tr R m i} (hi : i < v8.length)
    (hm : MainMem hp h v8 fl rp tm tr R m) :
    loadVal m i8 (h.values + BitVec.ofNat 64 (i8.bytes * i)) = some (v8[i]'hi) :=
  kf_ld_r hm fun h1 => loadVal_array (by decide) hi h1
private theorem kf_mm_ld_fl {hp h v8 fl rp tm tr R m i} (hi : i < fl.length)
    (hm : MainMem hp h v8 fl rp tm tr R m) :
    loadVal m i32 (h.flags + BitVec.ofNat 64 (i32.bytes * i)) = some (fl[i]'hi) :=
  kf_ld_r hm fun h1 => kf_ld_r h1 fun h2 => loadVal_array (by decide) hi h2
private theorem kf_mm_ld_rp {hp h v8 fl rp tm tr R m i} (hi : i < rp.length)
    (hm : MainMem hp h v8 fl rp tm tr R m) :
    loadVal m i32 (h.repr + BitVec.ofNat 64 (i32.bytes * i)) = some (rp[i]'hi) :=
  kf_ld_r hm fun h1 => kf_ld_r h1 fun h2 => kf_ld_r h2 fun h3 => loadVal_array (by decide) hi h3
private theorem kf_mm_ld_tm {hp h v8 fl rp tm tr R m i} (hi : i < tm.length)
    (hm : MainMem hp h v8 fl rp tm tr R m) :
    loadVal m i32 (h.tarjan_mark + BitVec.ofNat 64 (i32.bytes * i)) = some (tm[i]'hi) :=
  kf_ld_r hm fun h1 => kf_ld_r h1 fun h2 => kf_ld_r h2 fun h3 => kf_ld_r h3 fun h4 =>
    loadVal_array (by decide) hi h4
private theorem kf_mm_st_tm {hp h v8 fl rp tm tr R m i} (v : BitVec 32) (hi : i < tm.length)
    (hm : MainMem hp h v8 fl rp tm tr R m) :
    storeOk m i32 (h.tarjan_mark + BitVec.ofNat 64 (i32.bytes * i)) ∧
    MainMem hp h v8 fl rp (tm.set i v) tr R
      (storeMem m i32 (h.tarjan_mark + BitVec.ofNat 64 (i32.bytes * i)) v) :=
  kf_st_r hm fun h1 => kf_st_r h1 fun h2 => kf_st_r h2 fun h3 => kf_st_r h3 fun h4 =>
    store_array (t := i32) v (by decide) hi h4
private theorem kf_mm_st_tr {hp h v8 fl rp tm tr R m i} (v : BitVec 32) (hi : i < tr.length)
    (hm : MainMem hp h v8 fl rp tm tr R m) :
    storeOk m i32 (h.tarjan_reach + BitVec.ofNat 64 (i32.bytes * i)) ∧
    MainMem hp h v8 fl rp tm (tr.set i v) R
      (storeMem m i32 (h.tarjan_reach + BitVec.ofNat 64 (i32.bytes * i)) v) :=
  kf_st_r hm fun h1 => kf_st_r h1 fun h2 => kf_st_r h2 fun h3 => kf_st_r h3 fun h4 =>
    kf_st_r h4 fun h5 => store_array (t := i32) v (by decide) hi h5
private theorem kf_fm_ld_val {hp h v8 fl rp R m i} (hi : i < v8.length)
    (hm : FilterMem hp h v8 fl rp R m) :
    loadVal m i8 (h.values + BitVec.ofNat 64 (i8.bytes * i)) = some (v8[i]'hi) :=
  kf_ld_r hm fun h1 => loadVal_array (by decide) hi h1
private theorem kf_fm_ld_fl {hp h v8 fl rp R m i} (hi : i < fl.length)
    (hm : FilterMem hp h v8 fl rp R m) :
    loadVal m i32 (h.flags + BitVec.ofNat 64 (i32.bytes * i)) = some (fl[i]'hi) :=
  kf_ld_r hm fun h1 => kf_ld_r h1 fun h2 => loadVal_array (by decide) hi h2
private theorem kf_fm_st_fl {hp h v8 fl rp R m i} (v : BitVec 32) (hi : i < fl.length)
    (hm : FilterMem hp h v8 fl rp R m) :
    storeOk m i32 (h.flags + BitVec.ofNat 64 (i32.bytes * i)) ∧
    FilterMem hp h v8 (fl.set i v) rp R
      (storeMem m i32 (h.flags + BitVec.ofNat 64 (i32.bytes * i)) v) :=
  kf_st_r hm fun h1 => kf_st_r h1 fun h2 => store_array (t := i32) v (by decide) hi h2
private theorem kf_fm_ld_rp {hp h v8 fl rp R m i} (hi : i < rp.length)
    (hm : FilterMem hp h v8 fl rp R m) :
    loadVal m i32 (h.repr + BitVec.ofNat 64 (i32.bytes * i)) = some (rp[i]'hi) :=
  kf_ld_r hm fun h1 => kf_ld_r h1 fun h2 => kf_ld_r h2 fun h3 => loadVal_array (by decide) hi h3
private theorem kf_ez_ld_tm {hp h tm tr R m i} (hi : i < tm.length)
    (hm : EndZeroMem hp h tm tr R m) :
    loadVal m i32 (h.tarjan_mark + BitVec.ofNat 64 (i32.bytes * i)) = some (tm[i]'hi) :=
  kf_ld_r hm fun h1 => loadVal_array (by decide) hi h1
private theorem kf_ez_st_tr {hp h tm tr R m i} (v : BitVec 32) (hi : i < tr.length)
    (hm : EndZeroMem hp h tm tr R m) :
    storeOk m i32 (h.tarjan_reach + BitVec.ofNat 64 (i32.bytes * i)) ∧
    EndZeroMem hp h tm (tr.set i v) R
      (storeMem m i32 (h.tarjan_reach + BitVec.ofNat 64 (i32.bytes * i)) v) :=
  kf_st_r hm fun h1 => kf_st_r h1 fun h2 => store_array (t := i32) v (by decide) hi h2

/-! ## 3. Build Push-Literal & Try-Scan WP Helpers -/

private theorem fac_build_push_lit_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hUp : Γ.Has "kissat_factor_heap_up" factorHeapUpSpec)
    {hp flPtr rpPtr tmPtr trPtr : BitVec 64} {h_mem : FullHdr}
    (hfl_p : flPtr = h_mem.flags) (hrp_p : rpPtr = h_mem.repr)
    (htm_p : tmPtr = h_mem.tarjan_mark) (htr_p : trPtr = h_mem.tarjan_reach)
    {v8 : List (BitVec 8)} {fl rp tm tr : List (BitVec 32)} {Rb : Mem 64 → Prop} {m : Mem 64}
    {vb : BitVec 64} {lit hsz mask : BitVec 32} {J : Cont [i32]} {mv cv : Nat}
    (hmv_lt : h_mem.max_vars.toNat < 2 * dimacsBound)
    (hcv_eq : cv = h_mem.cur_vars.toNat) (hmv_eq : mv = h_mem.max_vars.toNat)
    (hcv_le : cv ≤ mv) (hvb_lt : vb.toNat < cv)
    (hfl_l : fl.length = mv) (hrp_l : rp.length = 2 * mv)
    (htm_l : tm.length = 2 * mv) (htr_l : tr.length = 2 * mv)
    (hlt : lit.toNat < 2 * cv) (hhsz_lt : hsz.toNat < 2 * cv)
    (htm_lt : ∀ i < hsz.toNat, (tm[i]?.getD 0#32).toNat < 2 * cv)
    (hm : MainMem hp h_mem v8 fl rp tm tr Rb m)
    (hJ : ∀ hsz' m',
      (hsz'.toNat ≤ hsz.toNat + 1 ∧ ∃ tm' tr',
        tm'.length = 2 * mv ∧ tr'.length = 2 * mv ∧
        (∀ i < hsz'.toNat, (tm'[i]?.getD 0#32).toNat < 2 * cv) ∧
        MainMem hp h_mem v8 fl rp tm' tr' Rb m') →
      J (hsz', ()) m') :
    wp Γ Q X
      (.let_ ⟨.mul i64, (.var vb, .imm 4, ())⟩ fun p1 =>
       .let_ ⟨.add i64, (.var flPtr, .var p1.1, ())⟩ fun p2 =>
       .load i32 (.var p2.1) fun ld1 =>
       .let_ ⟨.and i32, (.var ld1, .imm mask, ())⟩ fun p3 =>
       .let_ ⟨.cmp .ne i32 .bool rfl, (.var p3.1, .imm 0, ())⟩ fun p4 =>
       .jnz (.var p4.1)
         (.group (sig := [[i32]])
           (fun _ => Blocks.cons (fun r => .jump J (.var r.1, ())) Blocks.nil)
           fun J2 =>
           .let_ ⟨.zext 32 64, (.var lit, ())⟩ fun p5 =>
           .let_ ⟨.mul i64, (.var p5.1, .imm 4, ())⟩ fun p6 =>
           .let_ ⟨.add i64, (.var rpPtr, .var p6.1, ())⟩ fun p7 =>
           .load i32 (.var p7.1) fun ld2 =>
           .let_ ⟨.cmp .ugt i32 .bool rfl, (.var ld2, .imm 1, ())⟩ fun p8 =>
           .jnz (.var p8.1)
             (.let_ ⟨.zext 32 64, (.var hsz, ())⟩ fun p9 =>
              .let_ ⟨.mul i64, (.var p9.1, .imm 4, ())⟩ fun p10 =>
              .let_ ⟨.add i64, (.var tmPtr, .var p10.1, ())⟩ fun p11 =>
              .store (t := i32) (.var lit) (.var p11.1)
                (.let_ ⟨.zext 32 64, (.var lit, ())⟩ fun p12 =>
                 .let_ ⟨.mul i64, (.var p12.1, .imm 4, ())⟩ fun p13 =>
                 .let_ ⟨.add i64, (.var trPtr, .var p13.1, ())⟩ fun p14 =>
                 .store (t := i32) (.var hsz) (.var p14.1)
                   (.call (as := [i64, i64, i64, i32]) (bs := []) "kissat_factor_heap_up"
                     (.var tmPtr, .var trPtr, .var rpPtr, .var hsz, ()) fun _ =>
                     .let_ ⟨.add i32, (.var hsz, .imm 1, ())⟩ fun p15 =>
                     .jump J2.1 (.var p15.1, ()))))
             (.jump J2.1 (.var hsz, ())))
         (.jump J (.var hsz, ()))) m := by
  subst hfl_p hrp_p htm_p htr_p hcv_eq hmv_eq
  have hb_vb : vb.toNat < fl.length := hfl_l ▸ Nat.lt_of_lt_of_le hvb_lt hcv_le
  have hlt_rp : lit.toNat < rp.length :=
    hrp_l ▸ Nat.lt_of_lt_of_le hlt (Nat.mul_le_mul_left 2 hcv_le)
  have hhsz_tm : hsz.toNat < tm.length :=
    htm_l ▸ Nat.lt_of_lt_of_le hhsz_lt (Nat.mul_le_mul_left 2 hcv_le)
  have hlt_tr : lit.toNat < tr.length :=
    htr_l ▸ Nat.lt_of_lt_of_le hlt (Nat.mul_le_mul_left 2 hcv_le)
  refine kf_wp_ld32 (kf_mm_ld_fl hb_vb hm) rfl <| head_wp_and rfl rfl <|
    kf_jnz_ne rfl rfl (fun _ => ?_)
      (fun _ => head_wp_jump rfl rfl <| hJ hsz m ⟨Nat.le_succ _, tm, tr, htm_l, htr_l, htm_lt, hm⟩)
  refine wp_unroll_group fun J2 hJ2 => ?_
  have hret2 : ∀ hsz' m',
      (hsz'.toNat ≤ hsz.toNat + 1 ∧ ∃ tm' tr',
        tm'.length = 2 * h_mem.max_vars.toNat ∧ tr'.length = 2 * h_mem.max_vars.toNat ∧
        (∀ i < hsz'.toNat, (tm'[i]?.getD 0#32).toNat < 2 * h_mem.cur_vars.toNat) ∧
        MainMem hp h_mem v8 fl rp tm' tr' Rb m') →
      J2 (hsz', ()) m' := fun hsz' m' hp =>
    hJ2 (hsz', ()) m' (by rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJ hsz' m' hp))
  refine kf_wp_ld32_z (kf_mm_ld_rp hlt_rp hm) rfl <|
    kf_jnz_ugt rfl rfl (fun _ => ?_)
      (fun _ => head_wp_jump rfl rfl <|
        hret2 hsz m ⟨Nat.le_succ _, tm, tr, htm_l, htr_l, htm_lt, hm⟩)
  refine kf_wp_st32_z (kf_mm_st_tm lit hhsz_tm hm) rfl rfl fun m1 hm1 =>
    kf_wp_st32_z (kf_mm_st_tr hsz hlt_tr hm1) rfl rfl fun m2 hm2 => ?_
  obtain ⟨htm', htr', htm_le⟩ :=
    fac_heap_push_lists hcv_le rfl htm_l htr_l hlt hhsz_lt htm_lt rfl rfl
  refine fac_heapUp_arr hUp (h := h_mem) hmv_lt hcv_le hrp_l htm' htr'
    (Nat.le_refl _) hhsz_lt htm_le (kf_mm_to_left hm2) fun tm' tr' m' htm'' htr'' htm'_le hm' => ?_
  have hhsz_n : (hsz + 1#32).toNat = hsz.toNat + 1 :=
    kf_add1_32 hhsz_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hcv_le) (kf_2lt32 hmv_lt))
  exact head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
    hret2 (hsz + 1#32) m' ⟨hhsz_n ▸ Nat.le_refl _, tm', tr', htm'', htr'',
      fun i hi => htm'_le i (Nat.le_of_lt_succ (by rwa [hhsz_n] at hi)), kf_mm_of_left hm'⟩

private theorem fac_try_scan_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hCap : Γ.Has "kissat_factor_steps_cap" factorStepsCapSpec)
    (hTry : Γ.Has "kissat_factor_try_literal" factorTryLiteralSpec)
    (hUpd : Γ.Has "kissat_factor_update_literal" factorUpdateLiteralSpec)
    {F0 : CNF Nat} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {hp initCv tmPtr trPtr rpPtr flPtr valPtr : BitVec 64}
    {lit hsz' : BitVec 32} {cv : Nat} {J_loop : Cont [i32]} {m : Mem 64}
    (htm_p : tmPtr = h.tarjan_mark) (htr_p : trPtr = h.tarjan_reach)
    (hrp_p : rpPtr = h.repr) (hfl_p : flPtr = h.flags) (hval_p : valPtr = h.values)
    (hlit_lt : lit.toNat < 2 * cv)
    (hml_m : MainLoopInv F0 h vs hp R (cv, hsz') m)
    (hJ : ∀ (st' : Nat × BitVec 32) (m' : Mem 64),
      factorMainMeasure h.max_vars.toNat st'.1 st'.2.toNat <
        factorMainMeasure h.max_vars.toNat cv (hsz'.toNat + 1) →
      MainLoopInv F0 h vs hp R st' m' → J_loop (st'.2, PUnit.unit) m') :
    wp Γ Q X
      (.let_ ⟨.lshr i32, (.var lit, .imm 1, ())⟩ fun p =>
       .group (sig := [[i32]]) (fun _ => Blocks.cons (fun p_1 =>
         .let_ ⟨.zext 32 64, (.var p.1, ())⟩ fun p_2 =>
         .let_ ⟨.mul i64, (.var p_2.1, .imm 4, ())⟩ fun p_3 =>
         .let_ ⟨.add i64, (.var flPtr, .var p_3.1, ())⟩ fun p_4 =>
         .load i32 (.var p_4.1) fun ld =>
         .let_ ⟨.and i32, (.var ld, .imm 1, ())⟩ fun p_5 =>
         .let_ ⟨.cmp .eq i32 .bool rfl, (.var p_5.1, .imm 0, ())⟩ fun p_6 =>
         .jnz (.var p_6.1) (.jump J_loop (.var hsz', ()))
           (.let_ ⟨.zext 32 64, (.var p.1, ())⟩ fun p_7 =>
            .let_ ⟨.mul i64, (.var p_7.1, .imm 4, ())⟩ fun p_8 =>
            .let_ ⟨.add i64, (.var flPtr, .var p_8.1, ())⟩ fun p_9 =>
            .load i32 (.var p_9.1) fun ld =>
            .let_ ⟨.and i32, (.var ld, .var p_1.1, ())⟩ fun p_10 =>
            .let_ ⟨.cmp .eq i32 .bool rfl, (.var p_10.1, .imm 0, ())⟩ fun p_11 =>
            .jnz (.var p_11.1) (.jump J_loop (.var hsz', ()))
              (.let_ ⟨.zext 32 64, (.var lit, ())⟩ fun p_12 =>
               .let_ ⟨.add i64, (.var valPtr, .var p_12.1, ())⟩ fun p_13 =>
               .load i8 (.var p_13.1) fun ld =>
               .let_ ⟨.trunc 32 8, (.imm (t := i32) 0, ())⟩ fun p_14 =>
               .let_ ⟨.sext 8 32, (.var ld, ())⟩ fun p_15 =>
               .let_ ⟨.sext 8 32, (.var p_14.1, ())⟩ fun p_16 =>
               .let_ ⟨.cmp .ne i32 .bool rfl, (.var p_15.1, .var p_16.1, ())⟩ fun p_17 =>
               .jnz (.var p_17.1) (.jump J_loop (.var hsz', ()))
                 (.let_ ⟨.zext 32 64, (.var p.1, ())⟩ fun p_18 =>
                  .let_ ⟨.mul i64, (.var p_18.1, .imm 4, ())⟩ fun p_19 =>
                  .let_ ⟨.add i64, (.var flPtr, .var p_19.1, ())⟩ fun p_20 =>
                  .let_ ⟨.zext 32 64, (.var p.1, ())⟩ fun p_21 =>
                  .let_ ⟨.mul i64, (.var p_21.1, .imm 4, ())⟩ fun p_22 =>
                  .let_ ⟨.add i64, (.var flPtr, .var p_22.1, ())⟩ fun p_23 =>
                  .load i32 (.var p_23.1) fun ld =>
                  .let_ ⟨.not i32, (.var p_1.1, ())⟩ fun p_24 =>
                  .let_ ⟨.and i32, (.var ld, .var p_24.1, ())⟩ fun p_25 =>
                  .store (t := i32) (.var p_25.1) (.var p_20.1)
                    (.let_ ⟨.zext 32 64, (.var lit, ())⟩ fun p_26 =>
                     .let_ ⟨.mul i64, (.var p_26.1, .imm 4, ())⟩ fun p_27 =>
                     .let_ ⟨.add i64, (.var rpPtr, .var p_27.1, ())⟩ fun p_28 =>
                     .load i32 (.var p_28.1) fun ld =>
                     .let_ ⟨.cmp .ule i32 .bool rfl, (.var ld, .imm 1, ())⟩ fun p_29 =>
                     .jnz (.var p_29.1) (.jump J_loop (.var hsz', ()))
                       (.group (sig := [[i32]])
                         (fun _ => Blocks.cons (fun p_30 =>
                           .jump J_loop (.var p_30.1, ())) Blocks.nil)
                         fun Js_3 =>
                         .call (as := [i64, i32, i64]) (bs := [.bool]) "kissat_factor_try_literal"
                           (.var hp, .var lit, .var initCv, ()) fun p_31 =>
                         .jnz (.var p_31.1)
                           (facTouchScanExpr hp tmPtr trPtr rpPtr hsz' Js_3.1)
                           (.jump Js_3.1 (.var hsz', ()))))))))
         Blocks.nil) fun Js_2 =>
       .let_ ⟨.and i32, (.var lit, .imm 1, ())⟩ fun p_32 =>
       .let_ ⟨.cmp .ne i32 .bool rfl, (.var p_32.1, .imm 0, ())⟩ fun p_33 =>
       .jnz (.var p_33.1) (.jump Js_2.1 (.imm (t := i32) 64, ()))
         (.jump Js_2.1 (.imm (t := i32) 32, ()))) m := by
  have ⟨F_m, h_m, vs_m, hcv_m, hb_m, hlen_m, hw_m, hnod_m, hmrk_m, hlm_m, hdm_m, h_cv_le,
    h_al_le, h_refs, h_te_le, h_gu23, hlw0_m, h_is_all, hhsz_le, htm_lt, hm⟩ := hml_m
  subst hcv_m
  have hcv_mv := hb_m.cur_vars_le
  have hmv_m : h_m.max_vars = h.max_vars := by rw [h_is_all]; rfl
  have htm_m : tmPtr = h_m.tarjan_mark := htm_p.trans (by rw [h_is_all]; rfl)
  have htr_m : trPtr = h_m.tarjan_reach := htr_p.trans (by rw [h_is_all]; rfl)
  have hrp_m : rpPtr = h_m.repr := hrp_p.trans (by rw [h_is_all]; rfl)
  have hfl_m : flPtr = h_m.flags := hfl_p.trans (by rw [h_is_all]; rfl)
  have hval_m : valPtr = h_m.values := hval_p.trans (by rw [h_is_all]; rfl)
  have hu_div : (lit >>> (1 : Nat)).toNat = lit.toNat / 2 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  have hfl_l : vs_m.flags.length = h_m.max_vars.toNat := hlen_m .flags (by decide)
  have hval_l : vs_m.values.length = 2 * h_m.max_vars.toNat := hlen_m .values (by decide)
  have hrp_l : vs_m.repr.length = 2 * h_m.max_vars.toNat := hlen_m .repr (by decide)
  have hu_fl : (lit >>> (1 : Nat)).toNat < vs_m.flags.length :=
    hfl_l ▸ Nat.lt_of_lt_of_le (hu_div ▸ Nat.div_lt_of_lt_mul hlit_lt) hcv_mv
  have hlit_val : lit.toNat < vs_m.values.length :=
    hval_l ▸ Nat.lt_of_lt_of_le hlit_lt (Nat.mul_le_mul_left 2 hcv_mv)
  have hlit_rp : lit.toNat < vs_m.repr.length :=
    hrp_l ▸ Nat.lt_of_lt_of_le hlit_lt (Nat.mul_le_mul_left 2 hcv_mv)
  have hlt_step : factorMainMeasure h.max_vars.toNat h_m.cur_vars.toNat hsz'.toNat <
      factorMainMeasure h.max_vars.toNat h_m.cur_vars.toNat (hsz'.toNat + 1) :=
    factorMainMeasure_lt_of_hsz (Nat.lt_succ_self _)
  refine head_wp_lshr_imm (c := 1) rfl rfl <| wp_unroll_group fun Js_2 hJs_2 => ?_
  have hrun2 : ∀ mask : BitVec 32, Js_2 (mask, ()) m := fun mask =>
    hJs_2 (mask, ()) m <| by
      rw [Blocks.get_here]; dsimp only
      have hmf := arrSet_carve_sep facFilterArrs_sub factorAllArrs_nodup facFilterArrs_nodup hm
      generalize hRf : ArrSet h_m (factorAllArrs.filter fun x =>
        decide ¬x ∈ facFilterArrs) vs_m ⋆ R = Rf
      rw [hRf] at hmf
      have hmf' := kf_fm_of_carve hmf; clear hmf
      rw [hfl_m, hval_m, hrp_m]
      refine kf_wp_ld32_z (kf_fm_ld_fl hu_fl hmf') rfl <| head_wp_and rfl rfl <|
        kf_jnz_eq rfl rfl (fun _ => head_wp_jump rfl rfl <| hJ _ m hlt_step hml_m) fun _ =>
        kf_wp_ld32_z (kf_fm_ld_fl hu_fl hmf') rfl <| head_wp_and rfl rfl <|
        kf_jnz_eq rfl rfl (fun _ => head_wp_jump rfl rfl <| hJ _ m hlt_step hml_m) fun _ =>
        kf_wp_ld8_z (kf_fm_ld_val hlit_val hmf') rfl <|
        head_wp_trunc rfl (by decide) <| head_wp_sext rfl (by decide) <|
        head_wp_sext rfl (by decide) <|
        kf_jnz_ne rfl rfl (fun _ => head_wp_jump rfl rfl <| hJ _ m hlt_step hml_m) fun _ =>
        kf_wp_ptr32_z rfl <| kf_wp_ld32_z (kf_fm_ld_fl hu_fl hmf') rfl <|
        head_wp_not_bits rfl <| head_wp_and rfl rfl <|
        kf_wp_st32_at
          (kf_fm_st_fl ((vs_m.flags[(lit >>> (1 : Nat)).toNat]'hu_fl) &&& ~~~mask) hu_fl hmf')
          rfl fun mf hmf_out =>
        kf_wp_ld32_z (kf_fm_ld_rp hlit_rp hmf_out) rfl ?_
      let pk_fl := vs_m.flags.set (lit >>> (1 : Nat)).toNat
        ((vs_m.flags[(lit >>> (1 : Nat)).toNat]'hu_fl) &&& ~~~mask)
      let vs_f := vs_m.set .flags pk_fl
      have hlen_f : ArrLensOk h_m factorAllArrs vs_f :=
        arrLensOk_set hlen_m .flags pk_fl (List.length_set.trans hfl_l)
      have hm_f : (Eq (h_m.At hp) ⋆ ArrSet h_m factorAllArrs vs_f ⋆ R) mf := by
        have h1 := kf_fm_to_carve hmf_out
        rw [← hRf] at h1
        exact arrSet_uncarve_sep facFilterArrs_sub factorAllArrs_nodup facFilterArrs_nodup
          (FullHdr.CfgEq.refl h_m) (fun a ha hna => facSetFlags_out a ha hna) h1
      have hw_f : FactorWitnessInv F0 F_m h_m vs_f :=
        fac_witnessInv_arrs hw_m rfl rfl rfl rfl rfl rfl rfl rfl
      refine kf_jnz_ule rfl rfl
        (fun _ => head_wp_jump rfl rfl <| hJ (h_m.cur_vars.toNat, hsz') mf hlt_step
          ⟨F_m, h_m, vs_f, rfl, hb_m, hlen_f, hw_f, hnod_m, hmrk_m, hlm_m, hdm_m,
            h_cv_le, h_al_le, h_refs, h_te_le, h_gu23, hlw0_m, h_is_all, hhsz_le, htm_lt, hm_f⟩)
        fun _ => ?_
      clear hmf' hmf_out hRf Rf
      refine wp_unroll_group fun Js_3 hJs_3 => ?_
      have hret3 : ∀ (hsz3 : BitVec 32) (cv3 : Nat) (m3 : Mem 64),
          factorMainMeasure h.max_vars.toNat cv3 hsz3.toNat <
            factorMainMeasure h.max_vars.toNat h_m.cur_vars.toNat (hsz'.toNat + 1) →
          MainLoopInv F0 h vs hp R (cv3, hsz3) m3 → Js_3 (hsz3, ()) m3 :=
        fun hsz3 cv3 m3 hlt3 hml3 =>
          hJs_3 (hsz3, ()) m3 <| by
            rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJ _ m3 hlt3 hml3)
      have hm_try := arrSet_carve_sep factorTryLitArrs_sub_all factorAllArrs_nodup
        factorTryLitArrs_nodup hm_f
      have hlen_try : ArrLensOk h_m factorTryLitArrs vs_f :=
        fun a ha => hlen_f a (factorTryLitArrs_sub_all ha)
      refine head_wp_call rfl (hTry (hp, lit, initCv, ()) mf _ _
        ⟨F0, F_m, h_m, vs_f, _, hb_m, hlen_try, hw_f, hnod_m, hmrk_m, hlm_m, hdm_m, hlit_lt,
          hm_try, ?_⟩)
      intro ok cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc' oom'
        bva' asz' rsz' vs_sub m_t h_t hb_t hlen_sub hw_ex hnod_t hmrk_t hlm_t
        hdm_t ht_cv_le ht_al_le ht_refs ht_te_le ht_gu23 hok_bva hm_t
      obtain ⟨F_t, hw_t⟩ := hw_ex
      let vs_t := facSetTryLit vs_sub vs_f
      have hcfg_mt : h_m.CfgEq h_t := factorTryLitHdr_cfgEq h_m cv' al' ag' wl' wu'
        te' unass' unfl' ni' nb' hl' qf' ql' inc' oom' bva' asz' rsz'
      have hlen_t := facSetTryLit_arrLensOk hcfg_mt hlen_sub hlen_f
      have hm_t_rw : (Eq (h_t.At hp) ⋆ ArrSet h_t factorTryLitArrs vs_t ⋆
          (ArrSet h_m (factorAllArrs.filter fun x =>
            decide ¬x ∈ factorTryLitArrs) vs_f ⋆ R)) m_t := by
        rw [ArrSet.congr_vals (h := h_t) (as := factorTryLitArrs) (vs := vs_sub) (vs' := vs_t)
          (fun a ha => (facSetTryLit_in a ha).symm)]
        exact hm_t
      have hm_t_all := arrSet_uncarve_sep factorTryLitArrs_sub_all factorAllArrs_nodup
        factorTryLitArrs_nodup hcfg_mt (fun a ha hna => facSetTryLit_out a ha hna) hm_t_rw
      have h_t_all := fac_tryLitHdr_of_allHdr h h_m h_is_all cv' al' ag' wl' wu' te'
        unass' unfl' ni' nb' hl' qf' ql' inc' oom' bva' asz' rsz'
      have hw_t' : FactorWitnessInv F0 F_t h_t vs_t :=
        fac_witnessInv_arrs hw_t rfl rfl rfl rfl rfl rfl rfl rfl
      have htm_lt_t : ∀ i < hsz'.toNat,
          (vs_t.tarjan_mark[i]?.getD 0#32).toNat < 2 * h_t.cur_vars.toNat := fun i hi =>
        Nat.lt_of_lt_of_le (htm_lt i hi) (Nat.mul_le_mul_left 2 ht_cv_le)
      have h_refs_t := fac_arenaClauseRefs_mono_trans h_refs ht_refs
      have hmv_eq : h_t.max_vars.toNat = h.max_vars.toNat :=
        congrArg BitVec.toNat ((rfl : h_t.max_vars = h_m.max_vars).trans hmv_m)
      have hgu23_t : vs_t.glue_used[23]? = vs.glue_used[23]? := ht_gu23.trans h_gu23
      cases ok with
      | false =>
        refine head_wp_jnz rfl (fun h => by cases h) fun _ => head_wp_jump rfl rfl ?_
        have hlt_ok : factorMainMeasure h.max_vars.toNat h_t.cur_vars.toNat hsz'.toNat <
            factorMainMeasure h.max_vars.toNat h_m.cur_vars.toNat (hsz'.toNat + 1) := by
          by_cases hlt : h_m.cur_vars.toNat < h_t.cur_vars.toNat
          · exact factorMainMeasure_lt_of_cv hlt (hmv_eq ▸ hb_t.cur_vars_le)
              (Nat.le_trans hhsz_le
                (Nat.mul_le_mul_left 2 (Nat.le_trans ht_cv_le (hmv_eq ▸ hb_t.cur_vars_le))))
          · rw [Nat.le_antisymm (Nat.le_of_not_lt hlt) ht_cv_le]
            exact factorMainMeasure_lt_of_hsz (Nat.lt_succ_self _)
        exact hret3 hsz' h_t.cur_vars.toNat m_t hlt_ok
          ⟨F_t, h_t, vs_t, rfl, hb_t, hlen_t, hw_t', hnod_t, hmrk_t, hlm_t, hdm_t,
            Nat.le_trans h_cv_le ht_cv_le, Nat.le_trans h_al_le ht_al_le, h_refs_t,
            Nat.le_trans h_te_le ht_te_le, hgu23_t, hw_t'.cur_level_zero, h_t_all,
            Nat.le_trans hhsz_le (Nat.mul_le_mul_left 2 ht_cv_le), htm_lt_t, hm_t_all⟩
      | true =>
        obtain ⟨hcv_strict, bk, hbva⟩ := hok_bva rfl
        refine head_wp_jnz rfl (fun _ => ?_) (fun h => by cases h)
        exact fac_touch_scan_wp hCap hUpd (h_t := h_t)
          (htm_m.trans (rfl : h_m.tarjan_mark = h_t.tarjan_mark))
          (htr_m.trans (rfl : h_m.tarjan_reach = h_t.tarjan_reach))
          (rfl : h_m.repr = h_t.repr) hb_t hlen_t hw_t' hlm_t
          (Nat.le_trans hhsz_le (Nat.mul_le_mul_left 2 ht_cv_le)) htm_lt_t hbva hm_t_all
          fun hsz'' vs'' m'' hhsz''_le hlen'' hlm'' hout'' hwv'' htm'' hm'' =>
          have hlt_t : factorMainMeasure h.max_vars.toNat h_t.cur_vars.toNat hsz''.toNat <
              factorMainMeasure h.max_vars.toNat h_m.cur_vars.toNat (hsz'.toNat + 1) :=
            factorMainMeasure_lt_of_cv hcv_strict (hmv_eq ▸ hb_t.cur_vars_le)
              (Nat.le_trans hhsz''_le (Nat.mul_le_mul_left 2 (hmv_eq ▸ hb_t.cur_vars_le)))
          have har : vs''.arena = vs_t.arena := hout'' .arena (by decide) (by decide) (by decide)
          have hw'' : FactorWitnessInv F0 F_t h_t vs'' :=
            fac_witnessInv_arrs hw_t' har
              (hout'' .values (by decide) (by decide) (by decide))
              (hout'' .trail (by decide) (by decide) (by decide))
              (hout'' .level (by decide) (by decide) (by decide))
              (hout'' .trail_pos (by decide) (by decide) (by decide))
              (hout'' .reason (by decide) (by decide) (by decide))
              hwv'' (hout'' .watch_stk (by decide) (by decide) (by decide))
          have hmrk'' : MrkZero h_t vs'' := fun v hv => by
            rw [show vs''.mark = vs''.get .mark from rfl,
              hout'' .mark (by decide) (by decide) (by decide)]; exact hmrk_t v hv
          have hgu23'' : vs''.glue_used[23]? = vs.glue_used[23]? := by
            change (vs''.get .glue_used)[23]? = vs.glue_used[23]?
            rw [hout'' .glue_used (by decide) (by decide) (by decide)]; exact hgu23_t
          hret3 hsz'' h_t.cur_vars.toNat m'' hlt_t
            ⟨F_t, h_t, vs'', rfl, hb_t, hlen'', hw'', har ▸ hnod_t, hmrk'', hlm'', hdm_t,
              Nat.le_trans h_cv_le ht_cv_le, Nat.le_trans h_al_le ht_al_le, har ▸ h_refs_t,
              Nat.le_trans h_te_le ht_te_le, hgu23'', hw''.cur_level_zero, h_t_all,
              hhsz''_le, htm'', hm''⟩
  exact head_wp_and rfl rfl <| kf_jnz_ne rfl rfl
    (fun _ => head_wp_jump rfl rfl <| hrun2 64#32)
    (fun _ => head_wp_jump rfl rfl <| hrun2 32#32)

/-! ## 4. Main `Func.wp` Theorem for `kissat_factor` -/

public theorem kissat_factor_wp (Γ : Env)
    (hCap : Γ.Has "kissat_factor_steps_cap" factorStepsCapSpec)
    (hConn : Γ.Has "kissat_factor_connect_clauses" factorConnectClausesSpec)
    (hFlush : Γ.Has "kissat_factor_flush_large" factorFlushLargeSpec)
    (hBubbleDown : Γ.Has "kissat_bubble_down" Heap.bubbleDownSpec)
    (hUp : Γ.Has "kissat_factor_heap_up" factorHeapUpSpec)
    (hDown : Γ.Has "kissat_factor_heap_down" factorHeapDownSpec)
    (hTry : Γ.Has "kissat_factor_try_literal" factorTryLiteralSpec)
    (hUpd : Γ.Has "kissat_factor_update_literal" factorUpdateLiteralSpec)
    (hExtGet : Γ.Has "kissat_ext_get64" Limits.extGet64Spec)
    (hExtSet : Γ.Has "kissat_ext_set64" Limits.extSet64Spec) :
    ∀ a m Q X, factorSpec a m Q X → Func.wp Γ kissat_factor_body a m Q X := by
  rintro ⟨hp, budget, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, h, vs, R, hb, hlen, hlw, hnod, hmrk, hlm, hdm, hm, hQ⟩
  have hret1 : Q (1#64, ()) m := by
    have hself := factorAllHdr_self h
    exact hQ 1#64 h.cur_vars h.arena_len h.arena_garbage h.wlen h.wusable h.trail_end
      h.unassigned h.unflushed h.num_irred h.num_binary h.heap_len h.q_first h.q_last
      h.inconsistent h.oom h.bva_cnt h.q_cur_stamp h.q_search_idx h.q_search_stamp
      h.ant_sz h.res_sz vs m hb hlen ⟨F_cur, hself ▸ hlw⟩ hnod hmrk hlm
      (hself ▸ hdm) (Nat.le_refl _) (Nat.le_refl _) (fun _ hr => hr) (Nat.le_refl _)
      rfl rfl (by simpa only [hself] using hm)
  show wp Γ Q X (@kissat_factor_body Val Cont (hp, budget, ())) m
  dsimp only [kissat_factor_body, Prod.fst, Prod.snd]
  -- Entry: steps cap, early-exit guards, connect_clauses, OOM flush, store ant_sz, load pointers
  have hm_hdr := kf_assoc hm
  refine kf_ld_hdr (by decide) h.slice_scratch_cap hm_hdr <|
    head_wp_call rfl <| hCap (h.scratch_cap, ()) m _ _ <|
    kf_ld_hdr (by decide) h.slice_cur_vars hm_hdr <|
    kf_ld_hdr (by decide) h.slice_max_vars hm_hdr <|
    kf_jnz_uge rfl rfl (fun _ => head_wp_ret rfl hret1) fun _ =>
    kf_jnz_eq rfl rfl (fun _ => head_wp_ret rfl hret1) fun _ =>
    kf_jnz_eq rfl rfl (fun _ => head_wp_ret rfl hret1) fun _ => ?_
  have hm_conn := arrSet_carve_sep factorConnectArrs_sub_all factorAllArrs_nodup
    factorConnectArrs_nodup hm
  have hlen_conn : ArrLensOk h factorConnectArrs vs :=
    fun a ha => hlen a (factorConnectArrs_sub_all ha)
  refine head_wp_call rfl <| hConn (hp, ()) m _ _
    ⟨F_cur, h, vs, _, hb, hlen_conn, hlw.cur_level_zero, hdm, hlw.arena,
      hlw.watches, level0WitnessInv_watchValsSound hlw, hm_conn, ?_⟩
  intro wlen1 wu1 oom1 fl1 wvec1 rp1 wstk1 ws1 ws1_1 ws2_1 tm1 m1 h1 vs1_raw hb1 hlen1 hfw1 hm1
  let vs1 := facSetConnect vs fl1 wvec1 rp1 wstk1 ws1 ws1_1 ws2_1 tm1
  have hh1_eq : h1 = (factorFlushHdr h wlen1 wu1).set_oom oom1 := rfl
  have hvs1_eq : vs1_raw = vs1 := by dsimp only [vs1_raw]; cases vs; rfl
  obtain ⟨hcfg1, hlen1_all, hw1, hnod1, hmrk1, hlm1, hdm1, hm1_all⟩ :=
    fac_conn_post hlen hlw hnod hmrk hlm hdm hh1_eq hvs1_eq hlen1 hfw1 hm1
  clear hm1 hm hm_hdr hm_conn
  have hm1_hdr := kf_assoc hm1_all
  refine kf_ld_hdr (by decide) h1.slice_oom hm1_hdr <|
    kf_jnz_ne rfl rfl (fun _ => ?_) (fun _ => ?_)
  · clear hm1_hdr
    have hfl_arr := factorFlushLargeArr_of_spec factorAllArrs hFlush
    refine head_wp_call rfl <| hfl_arr (hp, ()) m1 _ _
      ⟨h1, F_cur, vs1, R, watchPushArrs_sub_all, factorAllArrs_nodup,
        factorHdrBounds_toWatch hb1, hlen1_all,
        factorWatchesInv_toBinFlush hw1.watches, hm1_all, ?_⟩
    intro wvec2 wstk2 ws2 wlen2 wu2 m2 h2 vs2 hb2 hlen2 hinv2 hm2
    exact head_wp_ret rfl <| fac_oom_flush_q hh1_eq rfl hlw.cur_level_zero hb1 hw1 hnod1
      hmrk1 hlm1 hdm1 hb2 hlen2 (hinv2 h2.arena_len.toNat vs2.arena).1 rfl hm2
      rfl rfl rfl rfl rfl rfl (fun _ => rfl) (fun _ => rfl) rfl hQ
  · let h1a := h1.set_ant_sz budget
    have hcfg1a : h1.CfgEq h1a := by
      rw [show h1a = h1.set_ant_sz budget from rfl, hh1_eq,
        factorFlushHdr_oom_to_tryLitHdr, factorTryLitHdr_set_ant_sz]
      have := factorTryLitHdr_cfgEq h h.cur_vars h.arena_len h.arena_garbage
        wlen1 wu1 h.trail_end h.unassigned h.unflushed h.num_irred h.num_binary
        h.heap_len h.q_first h.q_last h.inconsistent oom1 h.bva_cnt budget h.res_sz
      exact FullHdr.CfgEq.trans (FullHdr.CfgEq.symm hcfg1) this
    refine kf_st_hdr (by decide) h1.slice_ant_sz (h1.set_ant_sz_toBytes budget) hm1_hdr
      fun m1a hm1a => ?_
    have hm1a_all : (Eq (h1a.At hp) ⋆ ArrSet h1a factorAllArrs vs1 ⋆ R) m1a := by
      rw [ArrSet.congr_hdr hcfg1a] at hm1a; exact kf_unassoc hm1a
    clear hm1_hdr hm1_all
    refine kf_ld_hdr (by decide) h1a.slice_cur_vars hm1a <|
      kf_ld_hdr (by decide) h1a.slice_max_vars hm1a <|
      head_wp_sext_lit (by decide) rfl <| head_wp_shl_imm (c := 1) rfl rfl <|
      kf_ld_hdr (by decide) h1a.slice_wsort hm1a <|
      kf_ld_hdr (by decide) h1a.slice_tarjan_mark hm1a <|
      kf_ld_hdr (by decide) h1a.slice_tarjan_reach hm1a <|
      kf_ld_hdr (by decide) h1a.slice_flags hm1a <|
      kf_ld_hdr (by decide) h1a.slice_repr hm1a <|
      kf_ld_hdr (by decide) h1a.slice_values hm1a ?_
    clear hm1a
    have hmv_lt : h.max_vars.toNat < 2 * dimacsBound := hb1.max_vars_lt
    have hmx2 : (h1a.max_vars <<< (1 : Nat)).toNat = 2 * h.max_vars.toNat :=
      fac_bv64_shl1_toNat (Nat.lt_trans (kf_lt30 hmv_lt) (by decide))
    have hws_l : vs1.wsort.length = 2 * h.max_vars.toNat := hlen1_all .wsort (by decide)
    have htm_l : vs1.tarjan_mark.length = 2 * h.max_vars.toNat :=
      hlen1_all .tarjan_mark (by decide)
    have htr_l : vs1.tarjan_reach.length = 2 * h.max_vars.toNat :=
      hlen1_all .tarjan_reach (by decide)
    have hm_z := arrSet_carve_sep facZeroArrs_sub factorAllArrs_nodup facZeroArrs_nodup hm1a_all
    clear hm1a_all
    generalize hRz : ArrSet h1a (factorAllArrs.filter fun x => decide ¬x ∈ facZeroArrs) vs1 ⋆ R =
      Rz
    rw [hRz] at hm_z
    have hm_z' := kf_zm_of_carve hm_z; clear hm_z
    -- Zero loop: tmark[zi]=0, fheap[zi]=0, fpos[zi]=0xFFFFFFFF
    refine wp_while_state1 (id : BitVec 64 → BitVec 64) (fun zi => 2 * h.max_vars.toNat - zi.toNat)
      (fun zi mx => zi.toNat ≤ 2 * h.max_vars.toNat ∧ ∃ ws tm tr,
        ws.length = 2 * h.max_vars.toNat ∧ tm.length = 2 * h.max_vars.toNat ∧
        tr.length = 2 * h.max_vars.toNat ∧ ZeroMem hp h1a ws tm tr Rz mx)
      (fun Jz hJz => head_wp_jump rfl rfl <| hJz 0#64 m1a
        ⟨Nat.zero_le _, vs1.wsort, vs1.tarjan_mark, vs1.tarjan_reach, hws_l, htm_l, htr_l, hm_z'⟩)
      ?_
    rintro Jz zi mz ⟨_hzi_le, ws_z, tm_z, tr_z, hwsz, htmz, htrz, hmz⟩ hrecz
    rw [Blocks.get_here]; dsimp only
    refine kf_jnz_ult (va := zi) (vb := h1a.max_vars <<< (1 : Nat)) rfl rfl
      (fun hzi_lt' => ?_) (fun _ => ?_)
    · have hzi_lt : zi.toNat < 2 * h.max_vars.toNat := hmx2 ▸ hzi_lt'
      have hzi1 : (zi + 1#64).toNat = zi.toNat + 1 := kf_add1_64 hzi_lt (kf_2lt64 hmv_lt)
      refine kf_wp_st32 (kf_zm_st_ws 0#32 (hwsz.symm ▸ hzi_lt) hmz) rfl rfl fun m_1 hm_1 =>
        kf_wp_st32 (kf_zm_st_tm 0#32 (htmz.symm ▸ hzi_lt) hm_1) rfl rfl fun m_2 hm_2 =>
        kf_wp_st32 (kf_zm_st_tr 0xFFFFFFFF#32 (htrz.symm ▸ hzi_lt) hm_2) rfl rfl fun m_3 hm_3 =>
        head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
        hrecz (zi + 1#64) m_3 (hzi1 ▸ kf_sub_step hzi_lt)
          ⟨hzi1 ▸ hzi_lt, _, _, _, List.length_set.trans hwsz, List.length_set.trans htmz,
            List.length_set.trans htrz, hm_3⟩
    · clear hrecz
      let vs_z := facSetZero vs1 ws_z tm_z tr_z
      obtain ⟨_, _, hh1a_mv, hh1a_cv, hh1a_lvl, hlen_z, hw_z, hmrk_z, hlm_z, hm_b⟩ :=
        fac_zero_exit_prep (h1 := h1) (budget := budget) rfl hcfg1 hlw.cur_level_zero hlen1_all
          hw1 hmrk1 hlm1 hwsz htmz htrz (by rw [← hRz] at hmz; exact kf_zm_to_left hmz)
      clear hm_z' hmz hRz Rz
      generalize hRb : ArrSet h1a (factorAllArrs.filter fun x => decide ¬x ∈ facMainArrs) vs_z ⋆ R =
        Rb
      rw [hRb] at hm_b
      have hm_b' := kf_mm_of_carve hm_b; clear hm_b
      have hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat := hb1.cur_vars_le
      have hv8_l : vs_z.values.length = 2 * h.max_vars.toNat := hlen_z .values (by decide)
      have hfl_l : vs_z.flags.length = h.max_vars.toNat := hlen_z .flags (by decide)
      have hrp_l : vs_z.repr.length = 2 * h.max_vars.toNat := hlen_z .repr (by decide)
      have htm_zb : vs_z.tarjan_mark.length = 2 * h.max_vars.toNat :=
        hlen_z .tarjan_mark (by decide)
      have htr_zb : vs_z.tarjan_reach.length = 2 * h.max_vars.toNat :=
        hlen_z .tarjan_reach (by decide)
      -- Build loop: push active unassigned literals with degree > 1 onto heap
      refine wp_while_state (α := BitVec 32 × BitVec 64) (fun st => (st.1, st.2, ()))
        (fun st => h.cur_vars.toNat - st.2.toNat)
        (fun st mx => st.2.toNat ≤ h.cur_vars.toNat ∧ ∃ tm tr,
          st.1.toNat ≤ 2 * st.2.toNat ∧ tm.length = 2 * h.max_vars.toNat ∧
          tr.length = 2 * h.max_vars.toNat ∧
          (∀ i < st.1.toNat, (tm[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
          MainMem hp h1a vs_z.values vs_z.flags vs_z.repr tm tr Rb mx)
        (fun Jb hJb => head_wp_jump rfl rfl <| hJb (0#32, 0#64) mz
          ⟨Nat.zero_le _, vs_z.tarjan_mark, vs_z.tarjan_reach, Nat.zero_le _, htm_zb, htr_zb,
            fun _ hi => absurd hi (Nat.not_lt_zero _), hm_b'⟩) ?_
      rintro Jb ⟨hsz, vb⟩ mb ⟨hvb_le, tm_b, tr_b, hhsz_le, htmb, htrb, htm_lt, hmb⟩ hrecb
      rw [Blocks.get_here]; dsimp only
      refine kf_jnz_ult (va := vb) (vb := h1a.cur_vars) rfl rfl (fun hvb_lt' => ?_) (fun _ => ?_)
      · have hvb_lt : vb.toNat < h.cur_vars.toNat := hh1a_cv ▸ hvb_lt'
        have hvb_30 : vb.toNat < 2 ^ 30 := Nat.lt_trans (Nat.lt_of_lt_of_le hvb_lt hcv_le)
          (kf_lt30 hmv_lt)
        have hvb1 : (vb + 1#64).toNat = vb.toNat + 1 :=
          kf_add1_64 hvb_lt (Nat.lt_trans (Nat.lt_of_le_of_lt hcv_le (kf_lt30 hmv_lt)) (by decide))
        have hvb_fl : vb.toNat < vs_z.flags.length := hfl_l ▸ Nat.lt_of_lt_of_le hvb_lt hcv_le
        have hvb_shl1 : (vb <<< (1 : Nat)).toNat = 2 * vb.toNat :=
          fac_bv64_shl1_toNat (Nat.lt_trans hvb_30 (by decide))
        have hvb_val : 2 * vb.toNat < vs_z.values.length :=
          hv8_l ▸ Nat.mul_lt_mul_of_pos_left (Nat.lt_of_lt_of_le hvb_lt hcv_le) (by decide)
        refine wp_unroll_group fun Js0 hJs0 => ?_
        have hret0 : ∀ (hsz' : BitVec 32) (tm' tr' : List (BitVec 32)) (mb' : Mem 64),
            hsz'.toNat ≤ 2 * vb.toNat + 2 → tm'.length = 2 * h.max_vars.toNat →
            tr'.length = 2 * h.max_vars.toNat →
            (∀ i < hsz'.toNat, (tm'[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) →
            MainMem hp h1a vs_z.values vs_z.flags vs_z.repr tm' tr' Rb mb' →
            Js0 (hsz', ()) mb' := fun hsz' tm' tr' mb' hs1 hs2 hs3 hs4 hs5 =>
          hJs0 (hsz', ()) mb' <| by
            rw [Blocks.get_here]; dsimp only
            exact head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
              hrecb (hsz', vb + 1#64) mb' (hvb1 ▸ kf_sub_step hvb_lt)
                ⟨hvb1 ▸ hvb_lt, tm', tr', by rw [hvb1, Nat.mul_succ]; exact hs1,
                  hs2, hs3, hs4, hs5⟩
        have hskip0 : Js0 (hsz, ()) mb :=
          hret0 hsz tm_b tr_b mb (Nat.le_trans hhsz_le (Nat.le_add_right _ 2))
            htmb htrb htm_lt hmb
        refine kf_wp_ld32 (kf_mm_ld_fl hvb_fl hmb) rfl <| head_wp_and rfl rfl <|
          kf_jnz_ne rfl rfl (fun _ => ?_) (fun _ => head_wp_jump rfl rfl hskip0)
        refine head_wp_sext_lit (by decide) rfl <| head_wp_shl_imm (c := 1) rfl rfl <|
          kf_wp_ld8 (kf_mm_ld_val hvb_val hmb) hvb_shl1 <|
          head_wp_trunc rfl (by decide) <| head_wp_sext rfl (by decide) <|
          head_wp_sext rfl (by decide) <|
          kf_jnz_eq rfl rfl (fun _ => ?_) (fun _ => head_wp_jump rfl rfl hskip0)
        have hpl_nat : (BitVec.setWidth 32 (vb <<< (1 : Nat))).toNat = 2 * vb.toNat :=
          fac_bv32_of_u64_shl1 hvb_30
        have hnl_nat :
            ((BitVec.setWidth 32 (vb <<< (1 : Nat))) ||| 1#32).toNat = 2 * vb.toNat + 1 :=
          fac_bv32_shl1_or1 hvb_30
        refine head_wp_sext_lit (by decide) rfl <| head_wp_shl_imm (c := 1) rfl rfl <|
          head_wp_trunc rfl (by decide) <| head_wp_or rfl rfl <|
          wp_unroll_group fun Js1 hJs1 => ?_
        have hret1 : ∀ (hsz1 : BitVec 32) (tm1 tr1 : List (BitVec 32)) (mb1 : Mem 64),
            hsz1.toNat ≤ 2 * vb.toNat + 1 → tm1.length = 2 * h.max_vars.toNat →
            tr1.length = 2 * h.max_vars.toNat →
            (∀ i < hsz1.toNat, (tm1[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) →
            MainMem hp h1a vs_z.values vs_z.flags vs_z.repr tm1 tr1 Rb mb1 →
            Js1 (hsz1, ()) mb1 := fun hsz1 tm1 tr1 mb1 hs1 hs2 hs3 hs4 hs5 =>
          hJs1 (hsz1, ()) mb1 <| by
            rw [Blocks.get_here]; dsimp only
            refine wp_unroll_group fun Js2 hJs2 => ?_
            exact fac_build_push_lit_wp hUp (h_mem := h1a) (mask := 64#32) rfl rfl rfl rfl
              (hh1a_mv ▸ hmv_lt) (congrArg BitVec.toNat hh1a_cv.symm)
              (congrArg BitVec.toNat hh1a_mv.symm) hcv_le hvb_lt hfl_l hrp_l hs2 hs3
              (hnl_nat ▸ Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.mul_le_mul_left 2 hvb_lt))
              (Nat.lt_of_le_of_lt hs1
                (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.mul_le_mul_left 2 hvb_lt)))
              hs4 hs5 fun hsz2 m2 ⟨hle2, tm2, tr2, a, b, c, d⟩ =>
                hJs2 (hsz2, ()) m2 <| by
                  rw [Blocks.get_here]; dsimp only
                  exact head_wp_jump rfl rfl <|
                    hret0 hsz2 tm2 tr2 m2 (Nat.le_trans hle2 (Nat.succ_le_succ hs1)) a b c d
        exact fac_build_push_lit_wp hUp (h_mem := h1a) (mask := 32#32) rfl rfl rfl rfl
          (hh1a_mv ▸ hmv_lt) (congrArg BitVec.toNat hh1a_cv.symm)
          (congrArg BitVec.toNat hh1a_mv.symm) hcv_le hvb_lt hfl_l hrp_l htmb htrb
          (hpl_nat ▸ Nat.mul_lt_mul_of_pos_left hvb_lt (by decide))
          (Nat.lt_of_le_of_lt hhsz_le (Nat.mul_lt_mul_of_pos_left hvb_lt (by decide)))
          htm_lt hmb fun hsz1 m1 ⟨hle1, tm1, tr1, a, b, c, d⟩ =>
            hret1 hsz1 tm1 tr1 m1 (Nat.le_trans hle1 (Nat.succ_le_succ hhsz_le)) a b c d
      · clear hrecb
        let vs_m0 := facSetMain vs_z vs_z.flags tm_b tr_b
        have hm_b_all : (Eq (h1a.At hp) ⋆ ArrSet h1a factorAllArrs vs_m0 ⋆ R) mb := by
          have h1_m := kf_mm_to_carve hmb
          rw [← hRb] at h1_m
          exact arrSet_uncarve_sep facMainArrs_sub factorAllArrs_nodup facMainArrs_nodup
            (FullHdr.CfgEq.refl h1a) (fun a ha hna => facSetMain_out a ha hna) h1_m
        have hb1a := factorHdrBounds_set_ant_sz hb1 budget
        have hlen_m0 := facSetMain_arrLensOk hlen_z hfl_l htmb htrb
        have hw_m0 : FactorWitnessInv F0 F_cur h1a vs_m0 :=
          fac_witnessInv_arrs hw_z rfl rfl rfl rfl rfl rfl rfl rfl
        have h_is_all0 := fac_h1a_allHdr h wlen1 wu1 oom1 budget
        have hmin0 : MainLoopInv F0 h vs hp R (h.cur_vars.toNat, hsz) mb :=
          ⟨F_cur, h1a, vs_m0, hh1a_cv ▸ rfl, hb1a, hlen_m0, hw_m0, hnod1, hmrk_z, hlm_z, hdm1,
            Nat.le_refl _, Nat.le_refl _, fun _ hr => hr, Nat.le_refl _, rfl, hh1a_lvl, h_is_all0,
            Nat.le_trans hhsz_le (Nat.mul_le_mul_left 2 hvb_le), htm_lt, hm_b_all⟩
        -- Main factoring loop: pop top literal from heap, sift down, try_literal & touch scan
        refine wp_while_state (α := Nat × BitVec 32) (fun st => (st.2, ()))
          (fun st => factorMainMeasure h.max_vars.toNat st.1 st.2.toNat) (MainLoopInv F0 h vs hp R)
          (fun Js hJs => head_wp_jump rfl rfl <| hJs (h.cur_vars.toNat, hsz) mb hmin0) ?_
        rintro Js ⟨cv, hszM⟩ mx ⟨F_m, h_m, vs_m, hcv_m, hb_m, hlen_m, hw_m, hnod_m, hmrk_m, hlm_m,
          hdm_m, h_cv_le, h_al_le, h_refs, h_te_le, h_gu23_m, hlw0_m, h_is_all, hhszM_le, htmM_lt,
          hm_x⟩ hrec
        dsimp only at hcv_m hhszM_le htmM_lt
        rw [Blocks.get_here]; dsimp only
        have hcfg_tm : h1a.tarjan_mark = h_m.tarjan_mark := by rw [h_is_all]; rfl
        have hcfg_tr : h1a.tarjan_reach = h_m.tarjan_reach := by rw [h_is_all]; rfl
        have hcfg_rp : h1a.repr = h_m.repr := by rw [h_is_all]; rfl
        refine wp_unroll_group fun J2 hJ2 => ?_
        have hexit : J2 () mx := hJ2 () mx <| by
          rw [Blocks.get_here]
          exact fac_end_exit_wp hExtGet hExtSet hFlush hBubbleDown hcfg_tm hcfg_tr
            hb_m hlen_m hw_m hnod_m hmrk_m hlm_m hdm_m h_cv_le h_al_le h_refs h_te_le h_gu23_m
            hlw0_m h_is_all hm_x hQ
        have hm_hdr := kf_assoc hm_x
        refine kf_jnz_ugt (va := hszM) (vb := 0#32) rfl rfl (fun hhsz_pos => ?_)
          (fun _ => head_wp_jump rfl rfl hexit)
        refine kf_ld_hdr (by decide) h_m.slice_cur_vars hm_hdr <|
          kf_ld_hdr (by decide) h_m.slice_max_vars hm_hdr <|
          kf_jnz_ult rfl rfl (fun _ => ?_) (fun _ => head_wp_jump rfl rfl hexit)
        refine kf_ld_hdr (by decide) h_m.slice_ant_sz hm_hdr <|
          kf_jnz_ugt rfl rfl (fun _ => ?_) (fun _ => head_wp_jump rfl rfl hexit)
        refine kf_ld_hdr (by decide) h_m.slice_oom hm_hdr <|
          kf_jnz_eq rfl rfl (fun _ => ?_) (fun _ => head_wp_jump rfl rfl hexit)
        have hcv_mv := hb_m.cur_vars_le
        have htmM_l : vs_m.tarjan_mark.length = 2 * h_m.max_vars.toNat :=
          hlen_m .tarjan_mark (by decide)
        have htrM_l : vs_m.tarjan_reach.length = 2 * h_m.max_vars.toNat :=
          hlen_m .tarjan_reach (by decide)
        have hflM_l : vs_m.flags.length = h_m.max_vars.toNat := hlen_m .flags (by decide)
        have hrpM_l : vs_m.repr.length = 2 * h_m.max_vars.toNat := hlen_m .repr (by decide)
        have h0_tm : 0 < vs_m.tarjan_mark.length :=
          htmM_l ▸ Nat.lt_of_lt_of_le hhsz_pos
            (Nat.le_trans hhszM_le (Nat.mul_le_mul_left 2 hcv_mv))
        have hm_ez := arrSet_carve_sep facEndZeroArrs_sub factorAllArrs_nodup facEndZeroArrs_nodup
          hm_x
        generalize hRe : ArrSet h_m (factorAllArrs.filter fun x => decide ¬x ∈ facEndZeroArrs)
          vs_m ⋆ R = Re
        rw [hRe] at hm_ez
        have hm_ez' := kf_ez_of_carve hm_ez; clear hm_ez
        let f0 := vs_m.tarjan_mark[0]'h0_tm
        have htm0_lt : f0.toNat < 2 * h_m.cur_vars.toNat := by
          have hlt := htmM_lt 0 hhsz_pos
          rwa [List.getElem?_eq_getElem h0_tm, Option.getD_some] at hlt
        have htm0_tr : f0.toNat < vs_m.tarjan_reach.length :=
          htrM_l ▸ Nat.lt_of_lt_of_le htm0_lt (Nat.mul_le_mul_left 2 hcv_mv)
        refine kf_wp_ld32_s0 (hcfg_tm ▸ kf_ez_ld_tm h0_tm hm_ez') <|
          head_wp_sub (va := hszM) (vb := 1#32) rfl rfl <|
          kf_wp_st32_z (hcfg_tr ▸ kf_ez_st_tr 0xFFFFFFFF#32 htm0_tr hm_ez') rfl rfl
            fun m1 hm1 => ?_
        let pk_tr := vs_m.tarjan_reach.set f0.toNat 0xFFFFFFFF#32
        have hpk_tr_len : pk_tr.length = 2 * h_m.max_vars.toNat := List.length_set.trans htrM_l
        let vs_1 := facSetTmTr vs_m vs_m.tarjan_mark pk_tr
        have hlen_1 := facSetTmTr_arrLensOk hlen_m htmM_l hpk_tr_len
        have hm_1 : (Eq (h_m.At hp) ⋆ ArrSet h_m factorAllArrs vs_1 ⋆ R) m1 := by
          have h1 := kf_ez_to_carve (vs := vs_m) hm1
          rw [← hRe] at h1
          exact arrSet_uncarve_sep facEndZeroArrs_sub factorAllArrs_nodup facEndZeroArrs_nodup
            (FullHdr.CfgEq.refl h_m) (fun a ha hna => facSetTmTr_out a ha hna) h1
        have hw_1 : FactorWitnessInv F0 F_m h_m vs_1 :=
          fac_witnessInv_arrs hw_m rfl rfl rfl rfl rfl rfl rfl rfl
        have hhsz_pos1 : 1 ≤ hszM.toNat := hhsz_pos
        have hsz1_nat : (hszM - 1#32).toNat = hszM.toNat - 1 := kf_sub1_32 hhsz_pos
        have hsz1_lt : (hszM - 1#32).toNat < 2 * h_m.cur_vars.toNat :=
          hsz1_nat ▸ Nat.lt_of_lt_of_le (Nat.sub_lt hhsz_pos (by decide)) hhszM_le
        have htm_1 : ∀ i < (hszM - 1#32).toNat + 1,
            (vs_1.tarjan_mark[i]?.getD 0#32).toNat < 2 * h_m.cur_vars.toNat := fun i hi =>
          htmM_lt i (by rw [hsz1_nat, Nat.sub_add_cancel hhsz_pos1] at hi; exact hi)
        -- Pop sift-down step if hszM - 1 > 0, then fac_try_scan_wp
        refine wp_unroll_group fun Js_1 hJs_1 => ?_
        have hrun1 : ∀ (vs_2 : ArrVals) (mx2 : Mem 64),
            ArrLensOk h_m factorAllArrs vs_2 → FactorWitnessInv F0 F_m h_m vs_2 →
            ArenaVarsNodup h_m.arena_len.toNat vs_2.arena → MrkZero h_m vs_2 → LmZero h_m vs_2 →
            (∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
              r ∈ arenaClauseRefs vs_2.arena h_m.arena_len.toNat) →
            vs_2.glue_used[23]? = vs.glue_used[23]? →
            (∀ i < (hszM - 1#32).toNat,
              (vs_2.tarjan_mark[i]?.getD 0#32).toNat < 2 * h_m.cur_vars.toNat) →
            (Eq (h_m.At hp) ⋆ ArrSet h_m factorAllArrs vs_2 ⋆ R) mx2 → Js_1 () mx2 :=
          fun vs_2 mx2 h1 h2 h3 h4 h5 h6 h7 h8 h9 => hJs_1 () mx2 <| by
            rw [Blocks.get_here]
            exact fac_try_scan_wp hCap hTry hUpd rfl rfl rfl rfl rfl htm0_lt
              ⟨F_m, h_m, vs_2, rfl, hb_m, h1, h2, h3, h4, h5, hdm_m, h_cv_le, h_al_le, h6,
                h_te_le, h7, hlw0_m, h_is_all, Nat.le_of_lt hsz1_lt, h8, h9⟩
              fun st' m'' hmeas hmin' => hrec st' m''
                (by
                  dsimp only at hmeas ⊢
                  rw [hcv_m, hsz1_nat, Nat.sub_add_cancel hhsz_pos1] at hmeas; exact hmeas)
                hmin'
        refine kf_jnz_ugt (va := hszM - 1#32) (vb := 0#32) rfl rfl (fun hs1_pos => ?_)
          (fun _ => head_wp_jump rfl rfl <| hrun1 vs_1 m1 hlen_1 hw_1 hnod_m hmrk_m hlm_m h_refs
            h_gu23_m (fun i hi => htm_1 i (Nat.lt_succ_of_lt hi)) hm_1)
        have hm_c := arrSet_carve_sep facMainArrs_sub factorAllArrs_nodup facMainArrs_nodup hm_1
        generalize hRm : ArrSet h_m (factorAllArrs.filter fun x => decide ¬x ∈ facMainArrs)
          vs_1 ⋆ R = Rm
        rw [hRm] at hm_c
        have hm_c' := kf_mm_of_carve hm_c; clear hm_c
        have hsz_tm : (hszM - 1#32).toNat < vs_1.tarjan_mark.length :=
          htmM_l ▸ Nat.lt_of_lt_of_le hsz1_lt (Nat.mul_le_mul_left 2 hcv_mv)
        let lastV := vs_1.tarjan_mark[(hszM - 1#32).toNat]'hsz_tm
        let pk_tm := vs_1.tarjan_mark.set 0 lastV
        have hpk_len : pk_tm.length = 2 * h_m.max_vars.toNat := List.length_set.trans htmM_l
        have hpk0_lt : 0 < pk_tm.length := hpk_len.symm ▸ htmM_l ▸ h0_tm
        have hpk0_eq : pk_tm[0]'hpk0_lt = lastV := List.getElem_set_self hpk0_lt
        have hlast_lt : lastV.toNat < 2 * h_m.cur_vars.toNat := by
          have hlt := htm_1 (hszM - 1#32).toNat (Nat.lt_succ_self _)
          rwa [List.getElem?_eq_getElem hsz_tm, Option.getD_some] at hlt
        have hpk0_tr : (pk_tm[0]'hpk0_lt).toNat < vs_1.tarjan_reach.length :=
          hpk_tr_len ▸ hpk0_eq ▸ Nat.lt_of_lt_of_le hlast_lt (Nat.mul_le_mul_left 2 hcv_mv)
        refine kf_wp_ptr32_s0 <|
          kf_wp_ld32_z (hcfg_tm ▸ kf_mm_ld_tm hsz_tm hm_c') rfl <|
          kf_wp_st32_at (hcfg_tm ▸ kf_mm_st_tm lastV h0_tm hm_c') rfl fun m2 hm2 =>
          kf_wp_ld32_s0 (hcfg_tm ▸ kf_mm_ld_tm hpk0_lt hm2) <|
          kf_wp_st32_z (hcfg_tr ▸ kf_mm_st_tr 0#32 hpk0_tr hm2) rfl rfl fun m3 hm3 => ?_
        have hpk_lt_n : ∀ i < (hszM - 1#32).toNat,
            (pk_tm[i]?.getD 0#32).toNat < 2 * h_m.cur_vars.toNat := by
          intro i hi
          rcases Nat.eq_or_lt_of_le (Nat.zero_le i) with rfl | hi_pos
          · rw [List.getElem?_eq_getElem hpk0_lt, Option.getD_some, hpk0_eq]; exact hlast_lt
          · rw [List.getElem?_set_ne (Nat.ne_of_lt hi_pos)]; exact htm_1 i (Nat.lt_succ_of_lt hi)
        rw [hcfg_tm, hcfg_tr, hcfg_rp]
        refine fac_heapDown_arr hDown hb_m.max_vars_lt hcv_mv hrpM_l hpk_len
          (List.length_set.trans hpk_tr_len) (Nat.le_of_lt hsz1_lt) hs1_pos hpk_lt_n
          (kf_mm_to_left hm3) fun tm' tr' m'' htm' htr' htm'' hm'' => head_wp_jump rfl rfl ?_
        let vs_2 := facSetMain vs_1 vs_1.flags tm' tr'
        have hlen_2 := facSetMain_arrLensOk hlen_1 hflM_l htm' htr'
        have hm_out : (Eq (h_m.At hp) ⋆ ArrSet h_m factorAllArrs vs_2 ⋆ R) m'' := by
          have h1 := kf_mm_to_carve (kf_mm_of_left hm'')
          rw [← hRm] at h1
          exact arrSet_uncarve_sep facMainArrs_sub factorAllArrs_nodup facMainArrs_nodup
            (FullHdr.CfgEq.refl h_m) (fun a ha hna => facSetMain_out a ha hna) h1
        have hw_2 : FactorWitnessInv F0 F_m h_m vs_2 :=
          fac_witnessInv_arrs hw_1 rfl rfl rfl rfl rfl rfl rfl rfl
        exact hrun1 vs_2 m'' hlen_2 hw_2 hnod_m hmrk_m hlm_m h_refs h_gu23_m htm'' hm_out

end LeanQbe.T.Examples.Kissat.Proofs.Factor
