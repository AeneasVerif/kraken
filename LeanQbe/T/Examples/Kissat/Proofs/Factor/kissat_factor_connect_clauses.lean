/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Factor
public import LeanQbe.T.Examples.Kissat.Proofs.Watch.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Factor.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Factor.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Factor.ConnectHelpers
public import LeanQbe.T.Examples.Kissat.Src.Factor
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# WP Soundness Proof for `kissat_factor_connect_clauses`
(`Proofs.Factor.kissat_factor_connect_clauses`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Factor

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch LeanQbe.T.Examples.Kissat.Spec.Factor
open LeanQbe.T.Examples.Kissat.Proofs.Dense LeanQbe.T.Examples.Kissat.Proofs.Watch
open LeanQbe.T.Examples.Kissat.Src.Factor

/-! ## 0. Pure `Nat`/`BitVec`, Separation & `O(1)` `FC.Head` Micro-Kit -/

private theorem cc_sub_succ_lt {n k : Nat} (hk : k < n) : n - (k + 1) < n - k :=
  Nat.sub_lt_sub_left hk (Nat.lt_succ_self k)
private theorem cc_sub_lt {n a b : Nat} (ha : a < b) (hb : b ≤ n) : n - b < n - a :=
  Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le ha hb) ha
private theorem cc_eq_of_le_not_lt {a b : Nat} (hle : a ≤ b) (hnl : ¬a < b) : a = b :=
  Nat.le_antisymm hle (Nat.le_of_not_lt hnl)
private theorem cc_z64 (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
private theorem cc_trunc32 {x : BitVec 64} (h : x.toNat < 2 ^ 32) :
    (x.setWidth 32).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h]
private theorem cc_add64 {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
private theorem cc_mul4_eq (idx : BitVec 64) :
    idx * 4#64 = BitVec.ofNat 64 (i32.bytes * idx.toNat) :=
  BitVec.eq_of_toNat_eq <| by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), Nat.mul_comm]; rfl
private theorem cc_addr4_n {base idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    base + idx * 4#64 = base + BitVec.ofNat 64 (i32.bytes * n) := by
  rw [cc_mul4_eq, hn]
private theorem cc_getElem_eq (xs : List (BitVec 32)) {i : Nat} (hi : i < xs.length) :
    xs[i]'hi = xs[i]?.getD 0#32 := by
  rw [List.getElem?_eq_getElem hi, Option.getD_some]
private theorem cc_two_lt_u64 {a : Nat} (h : a < 2 * dimacsBound) : a < 2 ^ 64 :=
  Nat.lt_trans h (by decide)
private theorem cc_two_lt_u32 {a : Nat} (h : a < 2 * dimacsBound) : a < 2 ^ 32 :=
  Nat.lt_trans h (by decide)
private theorem cc_2mul_lt_2mv {a cv mv : Nat} (ha : a < 2 * cv) (hcv : cv ≤ mv) :
    a < 2 * mv := Nat.lt_of_lt_of_le ha (Nat.mul_le_mul_left 2 hcv)
private theorem cc_lt_of_add3_le {a k al ar : Nat} (hk : k < 3) (h3 : a + 3 ≤ al) (hal : al ≤ ar) :
    a + k < ar :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk a) (Nat.le_trans h3 hal)
private theorem cc_lt_of_add3_le0 {a al ar : Nat} (h3 : a + 3 ≤ al) (hal : al ≤ ar) : a < ar :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3)) (Nat.le_trans h3 hal)
private theorem cc_ar_add2_lt {a al ar : Nat} (h3 : a + 3 ≤ al) (hal : al ≤ ar) : a + 2 < ar :=
  cc_lt_of_add3_le (by decide : 2 < 3) h3 hal
private theorem cc_ar_add2_lt_al {a al : Nat} (h3 : a + 3 ≤ al) : a + 2 < al :=
  cc_ar_add2_lt h3 (Nat.le_refl al)

private theorem sep_sr {A B C : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ B ⋆ C) m) :
    (A ⋆ (B ⋆ C)) m := sep_assoc A B C ▸ h
private theorem sep_sl {A B C : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ (B ⋆ C)) m) :
    (A ⋆ B ⋆ C) m := (sep_assoc A B C).symm ▸ h
private theorem sep_sw {A B : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ B) m) :
    (B ⋆ A) m := sep_comm A B ▸ h
private theorem cc_ld_l {P S : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (P ⋆ S) m) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; loadVal_frame h1 (hl hp1)
private theorem cc_ld_r {P S : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (P ⋆ S) m) (hl : ∀ {m1}, S m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  cc_ld_l (sep_sw hm) hl
private theorem cc_st_l {P P' S : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (P ⋆ S) m) (hs : ∀ {m1}, P m1 → storeOk m1 t a ∧ P' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P' ⋆ S) (storeMem m t a v) :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; let ⟨hok, hp'⟩ := hs hp1
  ⟨storeOk_frame h1 hok, sep_eq_subst hp' (storeMem_frame h1 hok v)⟩
private theorem cc_st_r {P S S' : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (P ⋆ S) m) (hs : ∀ {m1}, S m1 → storeOk m1 t a ∧ S' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P ⋆ S') (storeMem m t a v) :=
  let ⟨hok, h'⟩ := cc_st_l (sep_sw hm) hs; ⟨hok, sep_sw h'⟩
private theorem cc_ld_arr32 {a : BitVec 64} {xs : List (BitVec 32)} {i : Nat} {m : Mem 64}
    (hi : i < xs.length) (h : array (t := i32) a xs m) :
    loadVal m i32 (a + BitVec.ofNat 64 (i32.bytes * i)) = some (xs[i]'hi) :=
  loadVal_array (t := i32) (by decide) hi ((sep_emp (array (t := i32) a xs)).symm ▸ h)
private theorem cc_st_arr32 {a : BitVec 64} {xs : List (BitVec 32)} {i : Nat} (v : BitVec 32)
    {m : Mem 64} (hi : i < xs.length) (h : array (t := i32) a xs m) :
    storeOk m i32 (a + BitVec.ofNat 64 (i32.bytes * i)) ∧
      array (t := i32) a (xs.set i v) (storeMem m i32 (a + BitVec.ofNat 64 (i32.bytes * i)) v) :=
  let ⟨hok, hs⟩ := store_array (t := i32) v (by decide) hi
    ((sep_emp (array (t := i32) a xs)).symm ▸ h)
  ⟨hok, sep_emp (array (t := i32) a (xs.set i v)) ▸ hs⟩
private theorem cc_ld_hdr_only {h : FullHdr} {hp : BitVec 64} {off : Nat} {val : BitVec 64}
    {m : Mem 64} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt) (hm : Eq (h.At hp) m) :
    loadVal m i64 (hp + BitVec.ofNat 64 off) = some val := by
  have hbl := FullHdr.toBytes_length h
  have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hslice] at hsp; have hm1 : bytes hp h.toBytes m := hm; rw [hsp] at hm1
  exact loadVal_cell64 hm1
private theorem cc_st_hdr_only {h h' : FullHdr} {hp : BitVec 64} {off : Nat} {v0 v : BitVec 64}
    {m : Mem 64} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 v.toInt ++ h.toBytes.drop (off + 8) = h'.toBytes)
    (hm : Eq (h.At hp) m) :
    storeOk m i64 (hp + BitVec.ofNat 64 off) ∧
      Eq (h'.At hp) (storeMem m i64 (hp + BitVec.ofNat 64 off) v) := by
  have hlen : off + 8 ≤ h.toBytes.length := (FullHdr.toBytes_length h).symm ▸ hoff
  have hfit : h.toBytes.length ≤ 2 ^ 64 := (FullHdr.toBytes_length h).symm ▸ (by decide)
  have hsp := bytes_slice hp h.toBytes off 8 hlen hfit; rw [hslice] at hsp
  have hm1 : bytes hp h.toBytes m := hm; rw [hsp] at hm1
  let ⟨hok, hm'⟩ := store_cell64 v hm1
  refine ⟨hok, ?_⟩
  change bytes hp h'.toBytes _
  rw [← hupd, bytes_slice_replace hp h.toBytes (Int.toBytes 8 v.toInt) off 8 hlen
    (Int.toBytes_length _ _) hfit]; exact hm'

/-! ## 1. Compact IR AST Builders & `O(1)` Head-Step Rules -/

private noncomputable abbrev ccE32 {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (op : OpCode [i32, i32] [i32]) (a b : Arg V i32) (k : V i32 → Expr V L rs) : Expr V L rs :=
  Expr.let_ { sig := [i32, i32], code := op, args := (a, b, ()) } fun p => k p.fst
private noncomputable abbrev ccE64 {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (op : OpCode [i64, i64] [i64]) (a b : Arg V i64) (k : V i64 → Expr V L rs) : Expr V L rs :=
  Expr.let_ { sig := [i64, i64], code := op, args := (a, b, ()) } fun p => k p.fst
private noncomputable abbrev ccCmp32 {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (c : CmpOp) (a b : Arg V i32) (k : V .bool → Expr V L rs) : Expr V L rs :=
  Expr.let_ { sig := [i32, i32], code := OpCode.cmp c i32 .bool rfl, args := (a, b, ()) }
    fun p => k p.fst
private noncomputable abbrev ccCmp64 {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (c : CmpOp) (a b : Arg V i64) (k : V .bool → Expr V L rs) : Expr V L rs :=
  Expr.let_ { sig := [i64, i64], code := OpCode.cmp c i64 .bool rfl, args := (a, b, ()) }
    fun p => k p.fst
private noncomputable abbrev ccZext {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (x : Arg V i32) (k : V i64 → Expr V L rs) : Expr V L rs :=
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (x, ()) } fun p => k p.fst
private noncomputable abbrev ccSext {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (x : Arg V i32) (k : V i64 → Expr V L rs) : Expr V L rs :=
  Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (x, ()) } fun p => k p.fst
private noncomputable abbrev ccTrunc64_32 {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (a : Arg V i64) (k : V i32 → Expr V L rs) : Expr V L rs :=
  Expr.let_ { sig := [i64], code := OpCode.trunc 64 32, args := (a, ()) } fun p => k p.fst
private noncomputable abbrev ccArr4 {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (pArr idx64 : V i64) (k : V i64 → Expr V L rs) : Expr V L rs :=
  ccE64 (.mul i64) (.var idx64) (.imm 4) fun p1 =>
  ccE64 (.add i64) (.var pArr) (.var p1) k
private noncomputable abbrev ccFld64 {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (hp : V i64) (off : BitVec 64) (k : V i64 → Expr V L rs) : Expr V L rs :=
  ccE64 (.add i64) (.var hp) (.imm off) fun p => .load i64 (.var p) k
private noncomputable abbrev ccIdxBase {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (pArr base64 : V i64) (idx : V i32) (k : V i64 → Expr V L rs) : Expr V L rs :=
  ccZext (.var idx) fun p0 => ccE64 (.add i64) (.var base64) (.var p0) fun p1 => ccArr4 pArr p1 k

section HeadKit
variable {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}

private theorem cc_wp_fld64 {hp off val : BitVec 64} {k : Val i64 → Expr Val Cont []}
    (hl : loadVal m i64 (hp + off) = some val) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (ccFld64 hp off k) m :=
  head_wp_add rfl rfl (head_wp_load rfl hl hk)
private theorem cc_wp_ld32 {base idx : BitVec 64} {n : Nat} {val : BitVec 32}
    {k : Val i32 → Expr Val Cont []} (hn : idx.toNat = n)
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * n)) = some val)
    (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (ccArr4 base idx fun p => .load i32 (.var p) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_load rfl (cc_addr4_n hn ▸ hl) hk
private theorem cc_wp_zext {va : BitVec 32} {k : Val i64 → Expr Val Cont []}
    (hk : wp Γ Q X (k (va.setWidth 64)) m) : wp Γ Q X (ccZext (.var va) k) m :=
  head_wp_zext (va := va) rfl (by decide) hk
private theorem cc_wp_ld32_32 {base : BitVec 64} {idx : BitVec 32} {val : BitVec 32}
    {k : Val i32 → Expr Val Cont []}
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * idx.toNat)) = some val)
    (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (ccZext (.var idx) fun z => ccArr4 base z fun p => .load i32 (.var p) k) m :=
  cc_wp_zext <| cc_wp_ld32 (cc_z64 idx) hl hk
private theorem cc_wp_st32 {base idx : BitVec 64} {n : Nat} {v : Arg Val i32}
    {k : Expr Val Cont []} {P' : Mem 64 → Prop} (hn : idx.toNat = n)
    (hs : storeOk m i32 (base + BitVec.ofNat 64 (i32.bytes * n)) ∧
      P' (storeMem m i32 (base + BitVec.ofNat 64 (i32.bytes * n)) v.val))
    (hk : ∀ m', P' m' → wp Γ Q X k m') :
    wp Γ Q X (ccArr4 base idx fun p => .store (t := i32) v (.var p) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    ⟨cc_addr4_n hn ▸ hs.1, hk _ (cc_addr4_n hn ▸ hs.2)⟩
private theorem cc_jnz_ult {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont []}
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult (.bits n) .bool rfl) (.var va, .var vb, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem cc_jnz_ult_i {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont []}
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult (.bits n) .bool rfl) (.var va, .imm vb, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem cc_jnz_ule {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont []}
    (hT : va.toNat ≤ vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat < va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ule (.bits n) .bool rfl) (.var va, .var vb, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ule rfl rfl <| head_wp_jnz rfl (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (Nat.lt_of_not_le (of_decide_eq_false hf)))
private theorem cc_jnz_ule_i {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont []}
    (hT : va.toNat ≤ vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat < va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ule (.bits n) .bool rfl) (.var va, .imm vb, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ule rfl rfl <| head_wp_jnz rfl (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (Nat.lt_of_not_le (of_decide_eq_false hf)))
private theorem cc_jnz_ugt_i {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont []}
    (hT : vb.toNat < va.toNat → wp Γ Q X e₁ m) (hF : va.toNat ≤ vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt (.bits n) .bool rfl) (.var va, .imm vb, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem cc_jnz_uge_i {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont []}
    (hT : vb.toNat ≤ va.toNat → wp Γ Q X e₁ m) (hF : va.toNat < vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge (.bits n) .bool rfl) (.var va, .imm vb, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_uge rfl rfl <| head_wp_jnz rfl (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (Nat.lt_of_not_le (of_decide_eq_false hf)))
private theorem cc_jnz_eq {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont []}
    (hT : va = vb → wp Γ Q X e₁ m) (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (.var va, .var vb, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl (fun ht => hT (beq_iff_eq.mp ht))
    (fun hf => hF (beq_eq_false_iff_ne.mp hf))
private theorem cc_jnz_eq_i {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont []}
    (hT : va = vb → wp Γ Q X e₁ m) (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (.var va, .imm vb, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl (fun ht => hT (beq_iff_eq.mp ht))
    (fun hf => hF (beq_eq_false_iff_ne.mp hf))
private theorem cc_jnz_ne_i {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont []}
    (hT : va ≠ vb → wp Γ Q X e₁ m) (hF : va = vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne (.bits n) .bool rfl) (.var va, .imm vb, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ne (va := va) (vb := vb) rfl rfl <| head_wp_jnz (vc := (va != vb)) rfl
    (fun ht => hT (bne_iff_ne.mp ht)) (fun hf => hF (by
      cases h : (va == vb)
      · rw [bne, h] at hf; exact Bool.noConfusion hf
      · exact beq_iff_eq.mp h))
private theorem cc_sat_inc64 {base idx : BitVec 64} {n : Nat} {val : BitVec 32}
    {J : Cont []} {P' : Mem 64 → Prop} (hn : idx.toNat = n)
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * n)) = some val)
    (hs : storeOk m i32 (base + BitVec.ofNat 64 (i32.bytes * n)) ∧
      P' (storeMem m i32 (base + BitVec.ofNat 64 (i32.bytes * n)) (val + 1#32)))
    (hSt : ∀ m', P' m' → J () m') (hNoop : J () m) :
    wp Γ Q X (ccArr4 base idx fun p1 => .load i32 (.var p1) fun v =>
      ccCmp32 .ult (.var v) (.imm 4294967295#32) fun b => .jnz (.var b)
        (ccArr4 base idx fun q1 => ccArr4 base idx fun q2 => .load i32 (.var q2) fun v2 =>
         ccE32 (.add i32) (.var v2) (.imm 1#32) fun v3 => .store (.var v3) (.var q1) (.jump J ()))
        (.jump J ())) m :=
  cc_wp_ld32 hn hl <| cc_jnz_ult_i
    (fun _ => head_wp_mul rfl rfl <| head_wp_add rfl rfl <| cc_wp_ld32 hn hl <|
      head_wp_add rfl rfl
        ⟨cc_addr4_n hn ▸ hs.1, head_wp_jump rfl rfl (hSt _ (cc_addr4_n hn ▸ hs.2))⟩)
    (fun _ => head_wp_jump rfl rfl hNoop)
private theorem cc_sat_inc32 {base : BitVec 64} {idx : BitVec 32} {val : BitVec 32}
    {J : Cont []} {P' : Mem 64 → Prop}
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * idx.toNat)) = some val)
    (hs : storeOk m i32 (base + BitVec.ofNat 64 (i32.bytes * idx.toNat)) ∧
      P' (storeMem m i32 (base + BitVec.ofNat 64 (i32.bytes * idx.toNat)) (val + 1#32)))
    (hSt : ∀ m', P' m' → J () m') (hNoop : J () m) :
    wp Γ Q X (ccZext (.var idx) fun z0 => ccArr4 base z0 fun p1 => .load i32 (.var p1) fun v =>
      ccCmp32 .ult (.var v) (.imm 4294967295#32) fun b => .jnz (.var b)
        (ccZext (.var idx) fun z1 => ccArr4 base z1 fun q1 =>
         ccZext (.var idx) fun z2 => ccArr4 base z2 fun q2 => .load i32 (.var q2) fun v2 =>
         ccE32 (.add i32) (.var v2) (.imm 1#32) fun v3 => .store (.var v3) (.var q1) (.jump J ()))
        (.jump J ())) m :=
  head_wp_zext rfl (by decide) <| cc_wp_ld32 (cc_z64 idx) hl <| cc_jnz_ult_i
    (fun _ => head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
      cc_wp_ld32_32 hl <| head_wp_add rfl rfl
        ⟨cc_addr4_n (cc_z64 idx) ▸ hs.1,
         head_wp_jump rfl rfl (hSt _ (cc_addr4_n (cc_z64 idx) ▸ hs.2))⟩)
    (fun _ => head_wp_jump rfl rfl hNoop)
private theorem cc_clause_guard {hdr sz : BitVec 32} {eBody eSkip : Expr Val Cont []}
    (hBody : hdr &&& (524288#32 ||| 4194304#32) = 0#32 → 3 ≤ sz.toNat → sz.toNat ≤ 5 →
      wp Γ Q X eBody m)
    (hSkip : wp Γ Q X eSkip m) :
    wp Γ Q X (ccE32 (.or i32) (.imm 524288) (.imm 4194304) fun p1 =>
      ccE32 (.and i32) (.var hdr) (.var p1) fun p2 =>
      ccCmp32 .eq (.var p2) (.imm 0) fun p3 => .jnz (.var p3)
        (ccCmp32 .uge (.var sz) (.imm 3) fun p4 => .jnz (.var p4)
          (ccCmp32 .ule (.var sz) (.imm 5) fun p5 => .jnz (.var p5) eBody eSkip) eSkip)
        eSkip) m :=
  head_wp_or rfl rfl <| head_wp_and rfl rfl <| cc_jnz_eq_i
    (fun hng => cc_jnz_uge_i
      (fun hge3 => cc_jnz_ule_i (fun hle5 => hBody hng hge3 hle5) (fun _ => hSkip))
      (fun _ => hSkip))
    (fun _ => hSkip)

end HeadKit

/-! ## 2. Exact C0 Sub-ASTs & State Predicates -/

private noncomputable def connLoop1Ast (nlits pTm pWs1 : BitVec 64)
    (cont : Expr Val Cont []) : Expr Val Cont [] :=
  Expr.group (sig := [[i64]]) (fun Js => Blocks.cons (fun p =>
    ccCmp64 .ult (.var p.fst) (.var nlits) fun b => .jnz (.var b)
      (ccArr4 pTm p.fst fun p1 => .store (.imm (t := i32) 0) (.var p1)
        (ccArr4 pWs1 p.fst fun p2 => .store (.imm (t := i32) 0) (.var p2)
          (ccE64 (.add i64) (.var p.fst) (.imm 1) fun pn => .jump Js.fst (.var pn, ()))))
      cont) Blocks.nil) fun Js => .jump Js.fst (.imm 0, ())

private noncomputable def connLoop2InnerAst (nlits pTm pWs i2 off64 end64 : BitVec 64)
    (Js1 : Cont []) : Expr Val Cont [] :=
  Expr.group (sig := [[i64]]) (fun Js => Blocks.cons (fun p =>
    ccCmp64 .ult (.var p.fst) (.var end64) fun b => .jnz (.var b)
      (ccArr4 pWs p.fst fun pw => .load i32 (.var pw) fun w0 =>
       ccE64 (.add i64) (.var p.fst) (.imm 1) fun pn =>
       Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
         .jump Js.fst (.var pn, ())) Blocks.nil) fun J_next =>
       ccE32 (.and i32) (.var w0) (.imm 2147483648) fun hb =>
       ccCmp32 .ne (.var hb) (.imm 0) fun bb => .jnz (.var bb)
         (ccE32 (.and i32) (.var w0) (.imm 2147483647) fun oth =>
          Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
            .jump J_next.fst ()) Blocks.nil) fun J_oth =>
          ccZext (.var oth) fun o1 => ccCmp64 .ule (.var i2) (.var o1) fun b1 => .jnz (.var b1)
            (ccZext (.var oth) fun o2 => ccCmp64 .ult (.var o2) (.var nlits) fun b2 =>
             .jnz (.var b2)
               (Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
                  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
                    .jump J_oth.fst ()) Blocks.nil) fun J_b2 =>
                  ccZext (.var oth) fun z0 => ccArr4 pTm z0 fun q0 => .load i32 (.var q0) fun v0 =>
                  ccCmp32 .ult (.var v0) (.imm 4294967295) fun bu => .jnz (.var bu)
                    (ccZext (.var oth) fun z1 => ccArr4 pTm z1 fun q1 =>
                     ccZext (.var oth) fun z2 => ccArr4 pTm z2 fun q2 =>
                     .load i32 (.var q2) fun v1 => ccE32 (.add i32) (.var v1) (.imm 1) fun v2 =>
                     .store (.var v2) (.var q1) (.jump J_b2.fst ()))
                    (.jump J_b2.fst ())) Blocks.nil) fun J_b1 =>
                ccArr4 pTm i2 fun q0 => .load i32 (.var q0) fun v0 =>
                ccCmp32 .ult (.var v0) (.imm 4294967295) fun bu => .jnz (.var bu)
                  (ccArr4 pTm i2 fun q1 => ccArr4 pTm i2 fun q2 =>
                   .load i32 (.var q2) fun v1 => ccE32 (.add i32) (.var v1) (.imm 1) fun v2 =>
                   .store (.var v2) (.var q1) (.jump J_b1.fst ()))
                  (.jump J_b1.fst ()))
               (.jump J_oth.fst ()))
            (.jump J_oth.fst ()))
         (.jump J_next.fst ()))
      (.jump Js1 ())) Blocks.nil) fun Js => .jump Js.fst (.var off64, ())

private noncomputable def connLoop2Ast (nlits pTm pWv pWs pFl : BitVec 64)
    (cont : Val i64 → Expr Val Cont []) : Expr Val Cont [] :=
  Expr.group (sig := [[i64]]) (fun Js => Blocks.cons (fun p =>
    ccCmp64 .ult (.var p.fst) (.var nlits) fun b => .jnz (.var b)
      (Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
         ccE64 (.add i64) (.var p.fst) (.imm 1) fun pn => .jump Js.fst (.var pn, ())) Blocks.nil)
       fun J_i =>
       ccSext (.imm 1) fun s1 => ccE64 (.lshr i64) (.var p.fst) (.var s1) fun shr =>
       ccArr4 pFl shr fun pfl => .load i32 (.var pfl) fun fl =>
       ccE32 (.and i32) (.var fl) (.imm 1) fun fa =>
       ccCmp32 .ne (.var fa) (.imm 0) fun bf => .jnz (.var bf)
         (ccSext (.imm 1) fun s2 => ccE64 (.shl i64) (.var p.fst) (.var s2) fun sh0 =>
          ccArr4 pWv sh0 fun pw0 => .load i32 (.var pw0) fun woff =>
          ccZext (.var woff) fun off64 =>
          ccSext (.imm 1) fun s3 => ccE64 (.shl i64) (.var p.fst) (.var s3) fun sh1 =>
          ccE64 (.add i64) (.var sh1) (.imm 1) fun sh1p =>
          ccArr4 pWv sh1p fun pw1 => .load i32 (.var pw1) fun wsz =>
          ccZext (.var wsz) fun sz64 =>
          ccE64 (.add i64) (.var off64) (.var sz64) fun end64 =>
          connLoop2InnerAst nlits pTm pWs p.fst off64 end64 J_i.fst)
         (.jump J_i.fst ()))
      (cont p.fst)) Blocks.nil) fun Js => .jump Js.fst (.imm 0, ())

private noncomputable def connLoop3Ast (hp pArena pWs1 : BitVec 64)
    (cont : Tup Val [i64, i64] → Expr Val Cont []) : Expr Val Cont [] :=
  Expr.group (sig := [[i64, i64]]) (fun Js => Blocks.cons (fun p =>
    ccFld64 hp 48 fun ld => ccCmp64 .ult (.var p.snd.fst) (.var ld) fun p_2 =>
    .jnz (.var p_2)
      (ccArr4 pArena p.snd.fst fun p_4 => .load i32 (.var p_4) fun ld =>
       ccE64 (.add i64) (.var p.snd.fst) (.imm 2) fun p_5 =>
       ccArr4 pArena p_5 fun p_7 => .load i32 (.var p_7) fun ld_1 =>
       ccTrunc64_32 (.var p.snd.fst) fun p_8 =>
       .call "kissat_arena_next" (as := [i64, i32]) (bs := [i32]) (.var hp, .var p_8, ()) fun p_9 =>
       ccZext (.var p_9.fst) fun p_10 =>
       Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun pc =>
         .jump Js.fst (.var pc.fst, .var p_10, ())) Blocks.nil) fun Js_c =>
       ccE32 (.or i32) (.imm 524288) (.imm 4194304) fun p_11 =>
       ccE32 (.and i32) (.var ld) (.var p_11) fun p_12 =>
       ccCmp32 .eq (.var p_12) (.imm 0) fun p_13 => .jnz (.var p_13)
         (ccCmp32 .uge (.var ld_1) (.imm 3) fun p_14 => .jnz (.var p_14)
           (ccCmp32 .ule (.var ld_1) (.imm 5) fun p_15 => .jnz (.var p_15)
             (Expr.group (sig := [[i32]]) (fun Js_i => Blocks.cons (fun p_i =>
               ccCmp32 .ult (.var p_i.fst) (.var ld_1) fun p_16 =>
               .jnz (.var p_16)
                 (ccE64 (.add i64) (.var p.snd.fst) (.imm 3) fun p_17 =>
                  ccIdxBase pArena p_17 p_i.fst fun p_18 => .load i32 (.var p_18) fun ld_lit =>
                  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
                    ccE32 (.add i32) (.var p_i.fst) (.imm 1) fun p_19 =>
                    .jump Js_i.fst (.var p_19, ())) Blocks.nil) fun Js_ic =>
                  ccZext (.var ld_lit) fun p_20 => ccArr4 pWs1 p_20 fun p_21 =>
                  .load i32 (.var p_21) fun ld_cnt =>
                  ccCmp32 .ult (.var ld_cnt) (.imm 4294967295) fun p_22 => .jnz (.var p_22)
                    (ccZext (.var ld_lit) fun q1 => ccArr4 pWs1 q1 fun q2 =>
                     ccZext (.var ld_lit) fun q3 => ccArr4 pWs1 q3 fun q4 =>
                     .load i32 (.var q4) fun ld_old =>
                     ccE32 (.add i32) (.var ld_old) (.imm 1) fun q5 =>
                     .store (.var q5) (.var q2) (.jump Js_ic.fst ()))
                    (.jump Js_ic.fst ()))
                 (ccE64 (.add i64) (.var p.fst) (.imm 1) fun p_23 =>
                  .jump Js_c.fst (.var p_23, ()))) Blocks.nil)
              fun Js_i => .jump Js_i.fst (.imm 0, ()))
             (.jump Js_c.fst (.var p.fst, ())))
           (.jump Js_c.fst (.var p.fst, ())))
         (.jump Js_c.fst (.var p.fst, ())))
      (cont p)) Blocks.nil)
  fun Js => .jump Js.fst (.imm 0, .imm 0, ())

private noncomputable def connClauseEligAst (pAr pTm pWs1 c : BitVec 64) (sz : BitVec 32)
    (cont : Tup Val [.bool, i32] → Expr Val Cont []) : Expr Val Cont [] :=
  Expr.group (sig := [[.bool, i32]]) (fun _ => Blocks.cons cont Blocks.nil) fun Js =>
  Expr.group (sig := [[i32]]) (fun Js_k => Blocks.cons (fun pk =>
    ccCmp32 .ult (.var pk.fst) (.var sz) fun b => .jnz (.var b)
      (ccE64 (.add i64) (.var c) (.imm 3) fun c3 => ccIdxBase pAr c3 pk.fst fun pa =>
       .load i32 (.var pa) fun lit =>
       ccZext (.var lit) fun lit64b => ccArr4 pTm lit64b fun ptm => .load i32 (.var ptm) fun tm =>
       ccZext (.var tm) fun tm64 =>
       ccZext (.var lit) fun lit64c => ccArr4 pWs1 lit64c fun pws1 =>
       .load i32 (.var pws1) fun ws1 => ccZext (.var ws1) fun ws1_64 =>
       ccE64 (.add i64) (.var tm64) (.var ws1_64) fun deg =>
       ccCmp64 .ult (.var deg) (.imm 2) fun bdeg => .jnz (.var bdeg)
         (.jump Js.fst (.imm false, .var pk.fst, ()))
         (ccE32 (.add i32) (.var pk.fst) (.imm 1) fun kn => .jump Js_k.fst (.var kn, ())))
      (.jump Js.fst (.imm true, .var pk.fst, ()))) Blocks.nil)
  fun Js_k => .jump Js_k.fst (.imm 0, ())

private noncomputable def connPruneBumpAst (pAr pWs2 p4 : BitVec 64) (sz : BitVec 32)
    (nc0 : BitVec 64) (cont : Tup (Arg Val) [i64, i32] → Expr Val Cont []) : Expr Val Cont [] :=
  Expr.group (sig := [[i32]]) (fun Js_k => Blocks.cons (fun pk =>
    ccCmp32 .ult (.var pk.fst) (.var sz) fun bk => .jnz (.var bk)
      (ccE64 (.add i64) (.var p4) (.imm 3) fun c3 => ccIdxBase pAr c3 pk.fst fun pa =>
       .load i32 (.var pa) fun lit =>
       Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
         ccE32 (.add i32) (.var pk.fst) (.imm 1) fun kn => .jump Js_k.fst (.var kn, ())) Blocks.nil)
       fun Js_kn =>
       ccZext (.var lit) fun lit64a => ccArr4 pWs2 lit64a fun pw2a =>
       .load i32 (.var pw2a) fun c0 => ccCmp32 .ult (.var c0) (.imm 4294967295) fun bu =>
       .jnz (.var bu)
         (ccZext (.var lit) fun lit64b => ccArr4 pWs2 lit64b fun pw2b =>
          ccZext (.var lit) fun lit64c => ccArr4 pWs2 lit64c fun pw2c =>
          .load i32 (.var pw2c) fun c1 => ccE32 (.add i32) (.var c1) (.imm 1) fun c1p =>
          .store (.var c1p) (.var pw2b) (.jump Js_kn.fst ()))
         (.jump Js_kn.fst ()))
      (ccE64 (.add i64) (.var nc0) (.imm 1) fun nc => cont (.var nc, .var pk.fst, ())))
    Blocks.nil) fun Js_k => .jump Js_k.fst (.imm 0, ())

private noncomputable def connLoop4Ast
    (hp nlits pAr pWs1 pWs2 pTm initDl initCands initP3 : BitVec 64)
    (cont : Tup Val [i64, i64, i64, i32] → Expr Val Cont []) : Expr Val Cont [] :=
  Expr.group (sig := [[i64, i64, i64, i32]]) (fun _ => Blocks.cons cont Blocks.nil) fun Js =>
  Expr.group (sig := [[i64, i64, i64, i32]]) (fun Js_1 => Blocks.cons (fun p =>
    ccCmp32 .ult (.var p.snd.snd.snd.fst) (.imm 2) fun p_1 => .jnz (.var p_1)
      (ccCmp64 .ugt (.var p.snd.fst) (.imm 0) fun p_2 => .jnz (.var p_2)
        (Expr.group (sig := [[i64]]) (fun Js_2 => Blocks.cons (fun p_3 =>
          ccCmp64 .ult (.var p_3.fst) (.var nlits) fun p_4 => .jnz (.var p_4)
            (ccArr4 pWs2 p_3.fst fun pw => .store (.imm (t := i32) 0) (.var pw)
              (ccE64 (.add i64) (.var p_3.fst) (.imm 1) fun pn => .jump Js_2.fst (.var pn, ())))
            (Expr.group (sig := [[i64, i64]]) (fun Js_3 => Blocks.cons (fun p_5 =>
              ccFld64 hp 48 fun al => ccCmp64 .ult (.var p_5.fst) (.var al) fun p_7 =>
              .jnz (.var p_7)
                (ccArr4 pAr p_5.fst fun pa0 => .load i32 (.var pa0) fun ld =>
                 ccE64 (.add i64) (.var p_5.fst) (.imm 2) fun pa2_ =>
                 ccArr4 pAr pa2_ fun pa2 => .load i32 (.var pa2) fun ld_1 =>
                 ccTrunc64_32 (.var p_5.fst) fun p5_32 =>
                 .call "kissat_arena_next" (as := [i64, i32]) (bs := [i32])
                   (.var hp, .var p5_32, ()) fun p_next32 =>
                 ccZext (.var p_next32.fst) fun p_next =>
                 Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun p_8 =>
                   .jump Js_3.fst (.var p_next, .var p_8.fst, ())) Blocks.nil) fun Js_next =>
                 ccE32 (.or i32) (.imm 524288) (.imm 4194304) fun mask =>
                 ccE32 (.and i32) (.var ld) (.var mask) fun masked =>
                 ccCmp32 .eq (.var masked) (.imm 0) fun bmask => .jnz (.var bmask)
                   (ccCmp32 .uge (.var ld_1) (.imm 3) fun bge3 => .jnz (.var bge3)
                     (ccCmp32 .ule (.var ld_1) (.imm 5) fun ble5 => .jnz (.var ble5)
                       (connClauseEligAst pAr pTm pWs1 p_5.fst ld_1 fun p_el =>
                         Expr.group (sig := [[i64, i32]]) (fun _ => Blocks.cons
                           (fun p_inc => .jump Js_next.fst (.var p_inc.fst, ())) Blocks.nil)
                         fun Js_inc => .jnz (.var p_el.fst)
                           (connPruneBumpAst pAr pWs2 p_5.fst ld_1 p_5.snd.fst
                             (fun st => .jump Js_inc.fst st))
                           (.jump Js_inc.fst (.var p_5.snd.fst, .var p_el.snd.fst, ())))
                       (.jump Js_next.fst (.var p_5.snd.fst, ())))
                     (.jump Js_next.fst (.var p_5.snd.fst, ())))
                   (.jump Js_next.fst (.var p_5.snd.fst, ())))
                (Expr.group (sig := [[i64]]) (fun Js_4 => Blocks.cons (fun p_8 =>
                  ccCmp64 .ult (.var p_8.fst) (.var nlits) fun p_9 => .jnz (.var p_9)
                    (ccArr4 pWs1 p_8.fst fun pw1 => ccArr4 pWs2 p_8.fst fun pw2 =>
                     .load i32 (.var pw2) fun ld => .store (.var ld) (.var pw1)
                       (ccE64 (.add i64) (.var p_8.fst) (.imm 1) fun pn =>
                        .jump Js_4.fst (.var pn, ())))
                    (ccCmp64 .eq (.var p_5.snd.fst) (.var p.snd.fst) fun p_10 => .jnz (.var p_10)
                      (.jump Js.fst (.var p_8.fst, .var p.snd.fst, .var p_5.fst,
                         .var p.snd.snd.snd.fst, ()))
                      (ccE32 (.add i32) (.var p.snd.snd.snd.fst) (.imm 1) fun pr =>
                       .jump Js_1.fst (.var p_8.fst, .var p_5.snd.fst, .var p_5.fst, .var pr, ()))))
                  Blocks.nil) fun Js_4 => .jump Js_4.fst (.imm 0, ())))
              Blocks.nil) fun Js_3 => .jump Js_3.fst (.imm 0, .imm 0, ())))
          Blocks.nil) fun Js_2 => .jump Js_2.fst (.imm 0, ()))
        (.jump Js.fst (.var p.fst, .var p.snd.fst, .var p.snd.snd.fst, .var p.snd.snd.snd.fst, ())))
      (.jump Js.fst (.var p.fst, .var p.snd.fst, .var p.snd.snd.fst, .var p.snd.snd.snd.fst, ())))
    Blocks.nil) fun Js_1 =>
    .jump Js_1.fst (.var initDl, .var initCands, .var initP3, .imm 0, ())

private noncomputable def connPushLoopAst (hp pAr p5 : BitVec 64) (sz : BitVec 32)
    (cont : Tup (Arg Val) [i32] → Expr Val Cont []) : Expr Val Cont [] :=
  Expr.group (sig := [[i32]]) (fun Js_k => Blocks.cons (fun p_19 =>
    ccCmp32 .ult (.var p_19.fst) (.var sz) fun p_20 => .jnz (.var p_20)
      (ccE64 (.add i64) (.var p5) (.imm 3) fun p_21 => ccIdxBase pAr p_21 p_19.fst fun p_25 =>
       .load i32 (.var p_25) fun lit => ccTrunc64_32 (.var p5) fun cr32 =>
       .call "kissat_push_watch" (as := [i64, i32, i32, i32, i32]) (bs := [.bool])
         (.var hp, .var lit, .var cr32, .imm 0, .imm 1, ()) fun ok =>
       .jnz (.var ok.fst)
         (ccE32 (.add i32) (.var p_19.fst) (.imm 1) fun kn => .jump Js_k.fst (.var kn, ()))
         (ccE64 (.add i64) (.var hp) (.imm 760) fun p_oom =>
          .store (.imm (t := i64) 1) (.var p_oom) (cont (.var p_19.fst, ()))))
      (cont (.var p_19.fst, ()))) Blocks.nil) fun Js_k => .jump Js_k.fst (.imm 0, ())

private noncomputable def connLoop5Ast (hp pAr pWs1 pTm : BitVec 64) (inner : Expr Val Cont []) :
    Expr Val Cont [] :=
  Expr.group (sig := [[i64]]) (fun Js => Blocks.cons (fun p =>
    Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => inner) Blocks.nil) fun Js_1 =>
    ccFld64 hp 48 fun ld => ccCmp64 .ult (.var p.fst) (.var ld) fun p_2 => .jnz (.var p_2)
      (ccFld64 hp 760 fun ld => ccCmp64 .eq (.var ld) (.imm 0) fun p_4 => .jnz (.var p_4)
         (ccArr4 pAr p.fst fun pa0 => .load i32 (.var pa0) fun ld =>
          ccE64 (.add i64) (.var p.fst) (.imm 2) fun pa2_ =>
          ccArr4 pAr pa2_ fun pa2 => .load i32 (.var pa2) fun ld_1 =>
          ccTrunc64_32 (.var p.fst) fun p_10 =>
          .call "kissat_arena_next" (as := [i64, i32]) (bs := [i32]) (.var hp, .var p_10, ())
            fun p_11 => ccZext (.var p_11.fst) fun p_12 =>
          Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
            .jump Js.fst (.var p_12, ())) Blocks.nil) fun Js_2 =>
          ccE32 (.or i32) (.imm 524288) (.imm 4194304) fun p_13 =>
          ccE32 (.and i32) (.var ld) (.var p_13) fun p_14 =>
          ccCmp32 .eq (.var p_14) (.imm 0) fun p_15 => .jnz (.var p_15)
            (ccCmp32 .uge (.var ld_1) (.imm 3) fun p_16 => .jnz (.var p_16)
              (ccCmp32 .ule (.var ld_1) (.imm 5) fun p_17 => .jnz (.var p_17)
                (connClauseEligAst pAr pTm pWs1 p.fst ld_1 fun p_18 =>
                  Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun _ =>
                    .jump Js_2.fst ()) Blocks.nil) fun Js_3 => .jnz (.var p_18.fst)
                    (Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun pw =>
                      .jump Js_3.fst (.var pw.fst, ())) Blocks.nil) fun Js_4 =>
                     connPushLoopAst hp pAr p.fst ld_1 (fun st => .jump Js_4.fst st))
                    (.jump Js_3.fst (.var p_18.snd.fst, ())))
                (.jump Js_2.fst ()))
              (.jump Js_2.fst ()))
            (.jump Js_2.fst ()))
         (.jump Js_1.fst ()))
      (.jump Js_1.fst ())) Blocks.nil) fun Js => .jump Js.fst (.imm 0, ())

private noncomputable def connLoop6Ast (hp nlits pRepr : BitVec 64) (cont : Expr Val Cont []) :
    Expr Val Cont [] :=
  Expr.group (sig := [[i64]]) (fun Js => Blocks.cons (fun p =>
    ccCmp64 .ult (.var p.fst) (.var nlits) fun p_1 => .jnz (.var p_1)
      (ccArr4 pRepr p.fst fun p_3 => ccTrunc64_32 (.var p.fst) fun p_4 =>
       .call "kissat_factor_count_literal_degree" (as := [i64, i32]) (bs := [i32])
         (.var hp, .var p_4, ()) fun p_5 =>
       .store (.var p_5.fst) (.var p_3)
         (ccE64 (.add i64) (.var p.fst) (.imm 1) fun pn => .jump Js.fst (.var pn, ())))
      cont) Blocks.nil) fun Js => .jump Js.fst (.imm 0, ())

private noncomputable abbrev connRestArrs (sub : List ArrayFieldTag) (h1 : FullHdr) (vs : ArrVals)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  ArrSet h1 (factorConnectArrs.filter fun x => decide (x ∉ sub)) vs ⋆ R

private noncomputable def ConnPruneMem (hp : BitVec 64) (h1 : FullHdr)
    (ar tm ws1 ws2 : List (BitVec 32)) (vl : List (BitVec 8)) (R_p : Mem 64 → Prop)
    (m : Mem 64) : Prop :=
  (Eq (h1.At hp) ⋆ (array (t := i32) h1.arena ar ⋆ array (t := i8) h1.values vl ⋆
    array (t := i32) h1.tarjan_mark tm ⋆ array (t := i32) h1.work_stk1 ws1 ⋆
    array (t := i32) h1.work_stk2 ws2) ⋆ R_p) m

private theorem conn_pruneMem_of_carve {hp : BitVec 64} {h1 : FullHdr} {vs : ArrVals}
    {R_p : Mem 64 → Prop} {m : Mem 64} (hm : (Eq (h1.At hp) ⋆ ArrSet h1 connPruneArrs vs ⋆ R_p) m) :
    ConnPruneMem hp h1 vs.arena vs.tarjan_mark vs.work_stk1 vs.work_stk2 vs.values R_p m := by
  rw [connPruneArrs_eq] at hm; exact hm

private theorem conn_carve_of_pruneMem {hp : BitVec 64} {h1 : FullHdr} {vs : ArrVals}
    {R_p : Mem 64 → Prop} {m : Mem 64}
    (hm : ConnPruneMem hp h1 vs.arena vs.tarjan_mark vs.work_stk1 vs.work_stk2 vs.values R_p m) :
    (Eq (h1.At hp) ⋆ ArrSet h1 connPruneArrs vs ⋆ R_p) m := by
  rw [connPruneArrs_eq]; exact hm

private theorem conn_degArrs_eq (h : FullHdr) (vs : ArrVals) :
    ArrSet h connDegArrs vs =
      (array (t := i32) h.watch_vec vs.watch_vec ⋆ array (t := i32) h.repr vs.repr) := by
  change (array (t := i32) h.watch_vec vs.watch_vec ⋆ (array (t := i32) h.repr vs.repr ⋆ emp)) = _
  rw [sep_emp]

private theorem conn_cntDegArrs_eq (h : FullHdr) (vs : ArrVals) :
    ArrSet h factorCountDegArrs vs = array (t := i32) h.watch_vec vs.watch_vec := by
  change (array (t := i32) h.watch_vec vs.watch_vec ⋆ emp) = _; rw [sep_emp]

/-! ## 3. Loop 1 & Loop 2 WP Proofs -/

private theorem conn_loop1_wp {Γ : Env} {Q : Post []} {X : XPost}
    {h1 : FullHdr} {hp nlits : BitVec 64} {tm0 ws1_0 : List (BitVec 32)}
    {R0 : Mem 64 → Prop} {kAfter1 : Expr Val Cont []} {m1 : Mem 64}
    (hbd : FactorHdrBounds h1) (hnl_eq : nlits.toNat = 2 * h1.cur_vars.toNat)
    (htm0_v : tm0.length = 2 * h1.max_vars.toNat)
    (hws1_0_v : ws1_0.length = 2 * h1.max_vars.toNat)
    (hm1 : (Eq (h1.At hp) ⋆ (array (t := i32) h1.tarjan_mark tm0 ⋆
      array (t := i32) h1.work_stk1 ws1_0) ⋆ R0) m1)
    (hCont : ∀ tm' ws1' m1', tm'.length = tm0.length → ws1'.length = ws1_0.length →
      (Eq (h1.At hp) ⋆ (array (t := i32) h1.tarjan_mark tm' ⋆
        array (t := i32) h1.work_stk1 ws1') ⋆ R0) m1' → wp Γ Q X kAfter1 m1') :
    wp Γ Q X (connLoop1Ast nlits h1.tarjan_mark h1.work_stk1 kAfter1) m1 := by
  unfold connLoop1Ast
  have hcv1 := hbd.cur_vars_le
  refine wp_while_state1 (t := i64) (α := BitVec 64) (fun i => i)
    (fun i => 2 * h1.cur_vars.toNat - i.toNat)
    (fun i mx => ∃ tm' ws1', tm'.length = tm0.length ∧ ws1'.length = ws1_0.length ∧
      i.toNat ≤ 2 * h1.cur_vars.toNat ∧
      (Eq (h1.At hp) ⋆ (array (t := i32) h1.tarjan_mark tm' ⋆
        array (t := i32) h1.work_stk1 ws1') ⋆ R0) mx)
    (fun _ hL => head_wp_jump rfl rfl <| hL 0#64 m1 ⟨tm0, ws1_0, rfl, rfl, Nat.zero_le _, hm1⟩)
    (fun _ i m1' ⟨tm', ws1', htm_l, hws1_l, _, hm1'⟩ ih => ?_)
  dsimp only [Blocks.get]
  refine cc_jnz_ult (fun hi_lt => ?_) (fun _ => hCont tm' ws1' m1' htm_l hws1_l hm1')
  rw [hnl_eq] at hi_lt
  have hi1 := conn_i_add1 hbd hi_lt
  have hti : i.toNat < tm'.length := (htm_l.trans htm0_v).symm ▸ cc_2mul_lt_2mv hi_lt hcv1
  have hwi : i.toNat < ws1'.length := (hws1_l.trans hws1_0_v).symm ▸ cc_2mul_lt_2mv hi_lt hcv1
  refine cc_wp_st32 rfl
    (cc_st_l hm1' fun ha => cc_st_r ha fun hb => cc_st_l hb (cc_st_arr32 0#32 hti))
    fun ma hma => cc_wp_st32 rfl
      (cc_st_l hma fun ha => cc_st_r ha fun hb => cc_st_r hb (cc_st_arr32 0#32 hwi))
      fun mb hmb => head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
        ih (i + 1#64) mb (hi1.symm ▸ cc_sub_succ_lt hi_lt)
          ⟨_, _, List.length_set.trans htm_l, List.length_set.trans hws1_l,
           hi1.symm ▸ Nat.succ_le_of_lt hi_lt, hmb⟩

private theorem conn_loop2_inner_wp {Γ : Env} {Q : Post []} {X : XPost}
    {F_cur : List (List Nat)} {h1 : FullHdr} {hp nlits i2 off64 end64 : BitVec 64}
    {ar fl wv ws tm2 : List (BitVec 32)} {vl : List (BitVec 8)} {off_nat cnt_nat tm0_len : Nat}
    {R2 : Mem 64 → Prop} {Js1 : Cont []} {m2 : Mem 64}
    (hbd : FactorHdrBounds h1)
    (htm0_v : tm0_len = 2 * h1.max_vars.toNat) (htm2_len : tm2.length = tm0_len)
    (hws_v : ws.length = h1.wcap.toNat) (h_obd : off_nat + cnt_nat ≤ h1.wlen.toNat)
    (hslice : FactorWatchSliceOk F_cur h1.cur_vars.toNat h1.arena_len.toNat
      ar ws i2.toNat off_nat cnt_nat)
    (hoff_n : off64.toNat = off_nat) (hend_n : end64.toNat = off_nat + cnt_nat)
    (hm2 : (Eq (h1.At hp) ⋆ (array (t := i32) h1.flags fl ⋆ array (t := i8) h1.values vl ⋆
      array (t := i32) h1.watch_vec wv ⋆ array (t := i32) h1.watch_stk ws ⋆
      array (t := i32) h1.tarjan_mark tm2) ⋆ R2) m2)
    (hJs1 : ∀ tm_out m_out, tm_out.length = tm0_len →
      (Eq (h1.At hp) ⋆ (array (t := i32) h1.flags fl ⋆ array (t := i8) h1.values vl ⋆
        array (t := i32) h1.watch_vec wv ⋆ array (t := i32) h1.watch_stk ws ⋆
        array (t := i32) h1.tarjan_mark tm_out) ⋆ R2) m_out → Js1 () m_out) :
    wp Γ Q X (connLoop2InnerAst nlits h1.tarjan_mark h1.watch_stk i2 off64 end64 Js1) m2 := by
  unfold connLoop2InnerAst
  have hcv2 := hbd.cur_vars_le; have hwlen_le := hbd.wlen_le
  have hcap64 := cc_two_lt_u64 hbd.wcap_lt
  have h_end_cap : off_nat + cnt_nat ≤ h1.wcap.toNat := Nat.le_trans h_obd hwlen_le
  have h_end64 : off_nat + cnt_nat < 2 ^ 64 := Nat.lt_of_le_of_lt h_end_cap hcap64
  let InvTm (tm_x : List (BitVec 32)) (mx : Mem 64) : Prop :=
    tm_x.length = tm0_len ∧
    (Eq (h1.At hp) ⋆ (array (t := i32) h1.flags fl ⋆ array (t := i8) h1.values vl ⋆
      array (t := i32) h1.watch_vec wv ⋆ array (t := i32) h1.watch_stk ws ⋆
      array (t := i32) h1.tarjan_mark tm_x) ⋆ R2) mx
  refine wp_while_state1 (t := i64) (α := BitVec 64) (fun j => j)
    (fun j => off_nat + cnt_nat - j.toNat)
    (fun j mx => off_nat ≤ j.toNat ∧ j.toNat ≤ off_nat + cnt_nat ∧ ∃ tm_c, InvTm tm_c mx)
    (fun _ hL => head_wp_jump rfl rfl <| hL off64 m2
      ⟨hoff_n.symm ▸ Nat.le_refl _, hoff_n.symm ▸ Nat.le_add_right _ _, tm2, htm2_len, hm2⟩)
    (fun _ j mx ⟨hj_ge, _, tm_c, htmc_l, hmc⟩ ihi => ?_)
  dsimp only [Blocks.get]
  refine cc_jnz_ult (fun hj_lt => ?_)
    (fun _ => head_wp_jump rfl rfl (hJs1 tm_c mx htmc_l hmc))
  rw [hend_n] at hj_lt
  have hj_stk : j.toNat < ws.length := hws_v.symm ▸ Nat.lt_of_lt_of_le hj_lt h_end_cap
  have hj1 := conn_bv64_add1 hj_lt h_end64
  have hstep : ∀ tm_x mx', InvTm tm_x mx' →
      off_nat ≤ (j + 1#64).toNat ∧ (j + 1#64).toNat ≤ off_nat + cnt_nat ∧
      ∃ t, InvTm t mx' := fun tm_x mx' h =>
    ⟨hj1.symm ▸ Nat.le_trans hj_ge (Nat.le_succ _), hj1.symm ▸ Nat.succ_le_of_lt hj_lt, tm_x, h⟩
  refine cc_wp_ld32 rfl
    (cc_ld_l hmc fun ha => cc_ld_r ha fun hb => cc_ld_l hb fun hc =>
      cc_ld_r hc (cc_ld_arr32 hj_stk)) <| head_wp_add rfl rfl <|
    wp_join0 (fun mz => ∃ tm_x, InvTm tm_x mz)
      (fun _ mz ⟨tm_x, hx⟩ => by
        dsimp only [Blocks.get]
        exact head_wp_jump rfl rfl <| ihi (j + 1#64) mz (hj1.symm ▸ cc_sub_succ_lt hj_lt)
          (hstep tm_x mz hx))
      fun _ hJn => head_wp_and rfl rfl <| cc_jnz_ne_i (fun hbin => ?_)
        (fun _ => head_wp_jump rfl rfl (hJn mx ⟨tm_c, htmc_l, hmc⟩))
  refine head_wp_and rfl rfl <|
    wp_join0 (fun mz => ∃ tm_x, InvTm tm_x mz)
      (fun _ mz hx => by dsimp only [Blocks.get]; exact head_wp_jump rfl rfl (hJn mz hx))
      fun Jo hJo =>
      have hnoop : wp Γ Q X (.jump Jo ()) mx := head_wp_jump rfl rfl (hJo mx ⟨tm_c, htmc_l, hmc⟩)
      head_wp_zext rfl (by decide) <| cc_jnz_ule (fun hi2_le =>
        head_wp_zext rfl (by decide) <| cc_jnz_ult (fun hot_nl => ?_) (fun _ => hnoop))
        (fun _ => hnoop)
  have hot_cv : (ws[j.toNat]'hj_stk &&& 0x7FFFFFFF#32).toNat < 2 * h1.cur_vars.toNat :=
    conn_factorWatchSliceOk_bin_lt hslice (j := j.toNat - off_nat)
      (Nat.sub_lt_left_of_lt_add hj_ge (Nat.add_comm cnt_nat off_nat ▸ hj_lt))
      (by rw [Nat.add_sub_cancel' hj_ge]; exact List.getElem?_eq_getElem hj_stk) hbin
  have hi2_lt : i2.toNat < 2 * h1.cur_vars.toNat :=
    Nat.lt_of_le_of_lt (cc_z64 _ ▸ hi2_le) hot_cv
  have hi2_tm : i2.toNat < tm_c.length := (htmc_l.trans htm0_v).symm ▸ cc_2mul_lt_2mv hi2_lt hcv2
  refine wp_join0 (fun mz => ∃ tm_b, InvTm tm_b mz)
    (fun _ mb ⟨tm_b, htmb_l, hmb⟩ => by
      dsimp only [Blocks.get]
      have hot_b : (ws[j.toNat]'hj_stk &&& 0x7FFFFFFF#32).toNat < tm_b.length :=
        (htmb_l.trans htm0_v).symm ▸ cc_2mul_lt_2mv hot_cv hcv2
      exact wp_join0 (fun mz => ∃ tm_d, InvTm tm_d mz)
        (fun _ md hd => head_wp_jump rfl rfl (hJo md hd))
        fun _ hJb2 => cc_sat_inc32
          (cc_ld_l hmb fun ha => cc_ld_r ha fun hb => cc_ld_r hb (cc_ld_arr32 hot_b))
          (cc_st_l hmb fun ha => cc_st_r ha fun hb => cc_st_r hb (cc_st_arr32 _ hot_b))
          (fun m1 hm1 => hJb2 m1 ⟨_, List.length_set.trans htmb_l, hm1⟩)
          (hJb2 mb ⟨tm_b, htmb_l, hmb⟩))
    fun _ hJb1 => cc_sat_inc64 rfl
      (cc_ld_l hmc fun ha => cc_ld_r ha fun hb => cc_ld_r hb (cc_ld_arr32 hi2_tm))
      (cc_st_l hmc fun ha => cc_st_r ha fun hb => cc_st_r hb (cc_st_arr32 _ hi2_tm))
      (fun m1 hm1 => hJb1 m1 ⟨_, List.length_set.trans htmc_l, hm1⟩)
      (hJb1 mx ⟨tm_c, htmc_l, hmc⟩)

private theorem conn_loop2_wp {Γ : Env} {Q : Post []} {X : XPost}
    {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals} {hp nlits : BitVec 64}
    {R R2 : Mem 64 → Prop} {h1 : FullHdr} {vs2 : ArrVals}
    {cont : Val i64 → Expr Val Cont []} {m1' : Mem 64}
    (hc2 : ConnInv F_cur h vs hp R h1 vs2 m1') (hnl_eq : nlits.toNat = 2 * h1.cur_vars.toNat)
    (hm_in : (Eq (h1.At hp) ⋆ (array (t := i32) h1.flags vs2.flags ⋆
      array (t := i8) h1.values vs2.values ⋆ array (t := i32) h1.watch_vec vs2.watch_vec ⋆
      array (t := i32) h1.watch_stk vs2.watch_stk ⋆
      array (t := i32) h1.tarjan_mark vs2.tarjan_mark) ⋆ R2) m1')
    (hCont : ∀ i_end tm2 m2, tm2.length = vs2.tarjan_mark.length →
      (Eq (h1.At hp) ⋆ (array (t := i32) h1.flags vs2.flags ⋆
        array (t := i8) h1.values vs2.values ⋆ array (t := i32) h1.watch_vec vs2.watch_vec ⋆
        array (t := i32) h1.watch_stk vs2.watch_stk ⋆
        array (t := i32) h1.tarjan_mark tm2) ⋆ R2) m2 → wp Γ Q X (cont i_end) m2) :
    wp Γ Q X (connLoop2Ast nlits h1.tarjan_mark h1.watch_vec h1.watch_stk h1.flags cont) m1' := by
  unfold connLoop2Ast
  have htm0_v : vs2.tarjan_mark.length = 2 * h1.max_vars.toNat := hc2.hlen .tarjan_mark (by decide)
  have hfl_v : vs2.flags.length = h1.max_vars.toNat := hc2.hlen .flags (by decide)
  have hwv_v : vs2.watch_vec.length = 4 * h1.max_vars.toNat := hc2.hlen .watch_vec (by decide)
  have hws_v : vs2.watch_stk.length = h1.wcap.toNat := hc2.hlen .watch_stk (by decide)
  refine wp_while_state1 (t := i64) (α := BitVec 64) (fun i2 => i2)
    (fun i2 => 2 * h1.cur_vars.toNat - i2.toNat)
    (fun i2 mx => ∃ tm2, tm2.length = vs2.tarjan_mark.length ∧ i2.toNat ≤ 2 * h1.cur_vars.toNat ∧
      (Eq (h1.At hp) ⋆ (array (t := i32) h1.flags vs2.flags ⋆
        array (t := i8) h1.values vs2.values ⋆ array (t := i32) h1.watch_vec vs2.watch_vec ⋆
        array (t := i32) h1.watch_stk vs2.watch_stk ⋆
        array (t := i32) h1.tarjan_mark tm2) ⋆ R2) mx)
    (fun _ hL => head_wp_jump rfl rfl <| hL 0#64 m1' ⟨vs2.tarjan_mark, rfl, Nat.zero_le _, hm_in⟩)
    (fun _ i2 m2 ⟨tm2, htm2_l, _, hm2⟩ ih2 => ?_)
  dsimp only [Blocks.get]
  refine cc_jnz_ult (fun hi2_lt => ?_) (fun _ => hCont i2 tm2 m2 htm2_l hm2)
  rw [hnl_eq] at hi2_lt
  have hi2_1 := conn_i_add1 hc2.hbd hi2_lt
  have hfl_lt : (i2 >>> (1 : Nat)).toNat < vs2.flags.length :=
    hfl_v.symm ▸ (conn_i_div2_lt hc2.hbd hi2_lt).2
  obtain ⟨hshl_eq, hshl1_eq, hshl1_lt⟩ := conn_i_shl1 hc2.hbd hi2_lt
  have hwv1_lt : 2 * i2.toNat + 1 < vs2.watch_vec.length := hwv_v.symm ▸ hshl1_lt
  have hwv0_lt : 2 * i2.toNat < vs2.watch_vec.length := Nat.lt_of_succ_lt hwv1_lt
  refine wp_join0 (fun mx => ∃ tm_x, tm_x.length = vs2.tarjan_mark.length ∧
      (Eq (h1.At hp) ⋆ (array (t := i32) h1.flags vs2.flags ⋆
        array (t := i8) h1.values vs2.values ⋆ array (t := i32) h1.watch_vec vs2.watch_vec ⋆
        array (t := i32) h1.watch_stk vs2.watch_stk ⋆
        array (t := i32) h1.tarjan_mark tm_x) ⋆ R2) mx)
    (fun _ mx ⟨tm_x, htm_x, hmx⟩ => by
      dsimp only [Blocks.get]
      exact head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
        ih2 (i2 + 1#64) mx (hi2_1.symm ▸ cc_sub_succ_lt hi2_lt)
          ⟨tm_x, htm_x, hi2_1.symm ▸ Nat.succ_le_of_lt hi2_lt, hmx⟩)
    fun J_i hJi => head_wp_sext rfl (by decide) <| head_wp_lshr_imm (c := 1) rfl (by decide) <|
      cc_wp_ld32 rfl
        (cc_ld_l hm2 fun ha => cc_ld_r ha fun hb => cc_ld_l hb fun hc =>
          cc_ld_l hc fun hd => cc_ld_l hd fun he => cc_ld_l he (cc_ld_arr32 hfl_lt)) <|
      head_wp_and rfl rfl <| cc_jnz_ne_i (fun _ => ?_)
        (fun _ => head_wp_jump rfl rfl (hJi m2 ⟨tm2, htm2_l, hm2⟩))
  have h_obd := hc2.hfw.layout.bounds i2.toNat hi2_lt
  unfold watchOff watchSize at h_obd
  rw [← cc_getElem_eq vs2.watch_vec hwv0_lt, ← cc_getElem_eq vs2.watch_vec hwv1_lt] at h_obd
  have hslice := hc2.hfw.slices i2.toNat hi2_lt
  unfold watchOff watchSize at hslice
  rw [← cc_getElem_eq vs2.watch_vec hwv0_lt, ← cc_getElem_eq vs2.watch_vec hwv1_lt] at hslice
  have hsum64 : (vs2.watch_vec[2 * i2.toNat]'hwv0_lt).toNat +
      (vs2.watch_vec[2 * i2.toNat + 1]'hwv1_lt).toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_trans h_obd hc2.hbd.wlen_le) (cc_two_lt_u64 hc2.hbd.wcap_lt)
  have hoff_cnt : ((vs2.watch_vec[2 * i2.toNat]'hwv0_lt).setWidth 64 +
      (vs2.watch_vec[2 * i2.toNat + 1]'hwv1_lt).setWidth 64).toNat =
      (vs2.watch_vec[2 * i2.toNat]'hwv0_lt).toNat +
        (vs2.watch_vec[2 * i2.toNat + 1]'hwv1_lt).toNat := by
    rw [cc_add64 (by rw [cc_z64, cc_z64]; exact hsum64), cc_z64, cc_z64]
  refine head_wp_sext rfl (by decide) <| head_wp_shl_imm (c := 1) rfl (by decide) <|
    cc_wp_ld32 hshl_eq
      (cc_ld_l hm2 fun ha => cc_ld_r ha fun hb => cc_ld_l hb fun hc =>
        cc_ld_l hc fun hd => cc_ld_r hd (cc_ld_arr32 hwv0_lt)) <|
    cc_wp_zext <|
    head_wp_sext rfl (by decide) <| head_wp_shl_imm (c := 1) rfl (by decide) <|
    head_wp_add rfl rfl <|
    cc_wp_ld32 hshl1_eq
      (cc_ld_l hm2 fun ha => cc_ld_r ha fun hb => cc_ld_l hb fun hc =>
        cc_ld_l hc fun hd => cc_ld_r hd (cc_ld_arr32 hwv1_lt)) <|
    cc_wp_zext <| head_wp_add rfl rfl <|
    conn_loop2_inner_wp hc2.hbd htm0_v htm2_l hws_v h_obd hslice (cc_z64 _) hoff_cnt hm2
      fun tm_out m_out htm_out hm_out => hJi m_out ⟨tm_out, htm_out, hm_out⟩

/-! ## 4. Loop 3, Clause Eligibility & Prune-Bump WP Proofs -/

private theorem conn_loop3_wp {Γ : Env} {Q : Post []} {X : XPost}
    {F_cur : List (List Nat)} {h h1 : FullHdr} {vs vs3 : ArrVals} {hp : BitVec 64}
    {R R3 : Mem 64 → Prop} {m2 : Mem 64}
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hc3 : ConnInv F_cur h vs hp R h1 vs3 m2)
    (hm2_carve : (Eq (h1.At hp) ⋆ ArrSet h1 connCandsArrs vs3 ⋆ R3) m2)
    (cont : Tup Val [i64, i64] → Expr Val Cont [])
    (hCont : ∀ (cands p3 : BitVec 64) (ws1_c : List (BitVec 32)) (m3 : Mem 64),
      ws1_c.length = vs3.work_stk1.length → p3.toNat = h1.arena_len.toNat →
      (Eq (h1.At hp) ⋆ ArrSet h1 connCandsArrs (vs3.set .work_stk1 ws1_c) ⋆ R3) m3 →
      wp Γ Q X (cont (cands, p3, ())) m3) :
    wp Γ Q X (connLoop3Ast hp h1.arena h1.work_stk1 cont) m2 := by
  unfold connLoop3Ast
  have hc3_mem : (Eq (h1.At hp) ⋆ (array (t := i32) h1.arena vs3.arena ⋆
      array (t := i8) h1.values vs3.values ⋆ array (t := i32) h1.work_stk1 vs3.work_stk1) ⋆ R3)
      m2 :=
    connCandsArrs_eq h1 vs3 ▸ hm2_carve
  have hNextCands := arenaNextArr_of_spec connCandsArrs hNext
  have har_v : vs3.arena.length = h1.arena_cap.toNat := hc3.hlen .arena (by decide)
  have hws1_v : vs3.work_stk1.length = 2 * h1.max_vars.toNat := hc3.hlen .work_stk1 (by decide)
  have hal_le := hc3.hbd.arena_len_le
  have hal_ar : h1.arena_len.toNat ≤ vs3.arena.length := har_v.symm ▸ hal_le
  have hcap64 := cc_two_lt_u64 hc3.hbd.arena_cap_lt
  have hcap32 := cc_two_lt_u32 hc3.hbd.arena_cap_lt
  refine wp_while_state (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
    (fun s => (s.1, s.2, ())) (fun s => h1.arena_len.toNat - s.2.toNat)
    (fun s mx => ∃ ws1_c, ws1_c.length = vs3.work_stk1.length ∧ s.2.toNat ≤ h1.arena_len.toNat ∧
      (s.2.toNat = h1.arena_len.toNat ∨ s.2.toNat ∈ arenaClauseRefs vs3.arena h1.arena_len.toNat) ∧
      (Eq (h1.At hp) ⋆ (array (t := i32) h1.arena vs3.arena ⋆
        array (t := i8) h1.values vs3.values ⋆ array (t := i32) h1.work_stk1 ws1_c) ⋆ R3) mx)
    (fun _ hL => head_wp_jump rfl rfl <| hL (0#64, 0#64) m2
      ⟨vs3.work_stk1, rfl, Nat.zero_le _, conn_arena_zero hc3.har, hc3_mem⟩)
    (fun _ s m3 ⟨ws1_c, hws1c_l, hp3_le, hp3_ref, hm3⟩ ih3 => ?_)
  dsimp only [Blocks.get]
  refine cc_wp_fld64
      (cc_ld_l hm3 fun ha => cc_ld_l ha (cc_ld_hdr_only (by decide) h1.slice_arena_len))
    <| cc_jnz_ult (fun hp3_lt => ?_) (fun hp3_ge => hCont s.1 s.2 ws1_c m3 hws1c_l
      (cc_eq_of_le_not_lt hp3_le (Nat.not_lt.mpr hp3_ge))
      (connCandsArrs_eq h1 (vs3.set .work_stk1 ws1_c) |>.symm ▸ hm3))
  have hp3_mem := hp3_ref.resolve_left (Nat.ne_of_lt hp3_lt)
  have hwf := hc3.har.refs_wf s.2.toNat hp3_mem
  have hp3_32 := (conn_arena_lt32 hc3.hbd hp3_lt).1
  have hp3_2 := conn_bv64_add2 (cc_ar_add2_lt_al hwf.1)
    (Nat.le_of_lt (Nat.lt_of_le_of_lt hal_le hcap64))
  have hp3_ar0 := cc_lt_of_add3_le0 hwf.1 hal_ar
  have hp3_ar2 := cc_ar_add2_lt hwf.1 hal_ar
  obtain ⟨hnext_gt, hnext_le⟩ := conn_arenaNext_gt hc3.har hp3_mem
  have hnp_n := conn_bv64_next_toNat (Nat.lt_of_le_of_lt (Nat.le_trans hnext_le hal_le) hcap32)
  let np := BitVec.setWidth 64 (BitVec.ofNat 32
    (arenaNextOff vs3.arena h1.arena_len.toNat (s.2.setWidth 32).toNat))
  have hnp_eq : np.toNat = arenaNextOff vs3.arena h1.arena_len.toNat s.2.toNat := by
    dsimp only [np]; rw [hp3_32]; exact hnp_n
  have hnp_ref : np.toNat = h1.arena_len.toNat ∨
      np.toNat ∈ arenaClauseRefs vs3.arena h1.arena_len.toNat := by
    rw [hnp_eq]; exact conn_arena_step hc3.har hp3_mem
  have hm3_pk : (Eq (h1.At hp) ⋆ ArrSet h1 connCandsArrs (vs3.set .work_stk1 ws1_c) ⋆ R3) m3 :=
    connCandsArrs_eq h1 (vs3.set .work_stk1 ws1_c) |>.symm ▸ hm3
  refine cc_wp_ld32 rfl
    (cc_ld_l hm3 fun ha => cc_ld_r ha fun hb => cc_ld_l hb fun hc =>
      cc_ld_l hc (cc_ld_arr32 hp3_ar0)) <|
    head_wp_add rfl rfl <|
    cc_wp_ld32 hp3_2
      (cc_ld_l hm3 fun ha => cc_ld_r ha fun hb => cc_ld_l hb fun hc =>
        cc_ld_l hc (cc_ld_arr32 hp3_ar2)) <|
    head_wp_trunc rfl (by decide) <| head_wp_call rfl <|
    hNextCands (hp, s.2.setWidth 32, ()) m3 _ X
      ⟨h1, vs3.set .work_stk1 ws1_c, R3, by decide, connCandsArrs_nodup, hc3.hbd.arena_cap_lt,
       hal_le, fun tag ht => conn_arrLensOk_set_same_len hc3.hlen (by decide) hws1c_l tag
         (connCandsArrs_sub ht), hm3_pk, ?_⟩
  refine cc_wp_zext <|
    wp_join_state (ts := [i64]) (α := BitVec 64) (fun c => (c, ()))
      (fun _ mx => ∃ ws1_n, ws1_n.length = vs3.work_stk1.length ∧
        (Eq (h1.At hp) ⋆ (array (t := i32) h1.arena vs3.arena ⋆
          array (t := i8) h1.values vs3.values ⋆ array (t := i32) h1.work_stk1 ws1_n) ⋆ R3) mx)
      (fun _ c mx ⟨ws1_n, hws1n_l, hmn⟩ => by
        dsimp only [Blocks.get]
        exact head_wp_jump rfl rfl <| ih3 (c, np) mx
          (by dsimp only; rw [hnp_eq]; exact cc_sub_lt hnext_gt hnext_le)
          ⟨ws1_n, hws1n_l, by rw [hnp_eq]; exact hnext_le, hnp_ref, hmn⟩)
      fun _ hJc => cc_clause_guard (fun hng _ hle5 => ?_)
        (head_wp_jump rfl rfl (hJc s.1 m3 ⟨ws1_c, hws1c_l, hm3⟩))
  have hc_ng : vs3.arena[s.2.toNat]?.getD 0#32 &&& (524288#32 ||| 4194304#32) = 0#32 :=
    cc_getElem_eq vs3.arena hp3_ar0 ▸ hng
  let sz := vs3.arena[s.2.toNat + 2]'hp3_ar2
  refine wp_while_state1 (t := i32) (α := BitVec 32) (fun k => k) (fun k => sz.toNat - k.toNat)
    (fun k mi => k.toNat ≤ sz.toNat ∧ ∃ ws1_k, ws1_k.length = vs3.work_stk1.length ∧
      (Eq (h1.At hp) ⋆ (array (t := i32) h1.arena vs3.arena ⋆
        array (t := i8) h1.values vs3.values ⋆ array (t := i32) h1.work_stk1 ws1_k) ⋆ R3) mi)
    (fun _ hLi => head_wp_jump rfl rfl <| hLi 0#32 m3 ⟨Nat.zero_le _, ws1_c, hws1c_l, hm3⟩)
    (fun _ ki mi ⟨_, ws1_k, hws1k_l, hmi⟩ ihi => ?_)
  dsimp only [Blocks.get]
  refine cc_jnz_ult (fun hki_lt => ?_)
    (fun _ => head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
      hJc (s.1 + 1#64) mi ⟨ws1_k, hws1k_l, hmi⟩)
  have hki_sz : ki.toNat < (vs3.arena[s.2.toNat + 2]?.getD 0#32).toNat :=
    cc_getElem_eq vs3.arena hp3_ar2 ▸ hki_lt
  obtain ⟨hidx_eq, hidx_lt, hlit_lt_f⟩ :=
    conn_loop3_lit_bounds hc3.hbd rfl rfl har_v hc3.har hp3_mem hc_ng hki_sz
  have hlit_ws : (vs3.arena[s.2.toNat + 3 + ki.toNat]'hidx_lt).toNat < ws1_k.length :=
    (hws1k_l.trans hws1_v).symm ▸ (cc_z64 _ ▸ hlit_lt_f hidx_lt)
  have hki1 := conn_bv32_add1 hki_lt (Nat.lt_of_le_of_lt hle5 (by decide))
  refine head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    cc_wp_ld32 hidx_eq
      (cc_ld_l hmi fun ha => cc_ld_r ha fun hb => cc_ld_l hb fun hc =>
        cc_ld_l hc (cc_ld_arr32 hidx_lt)) <|
    wp_join0 (fun mx => ∃ ws1_n, ws1_n.length = vs3.work_stk1.length ∧
      (Eq (h1.At hp) ⋆ (array (t := i32) h1.arena vs3.arena ⋆
        array (t := i8) h1.values vs3.values ⋆ array (t := i32) h1.work_stk1 ws1_n) ⋆ R3) mx)
      (fun _ mx ⟨ws1_n, hws1n_l, hmx⟩ => by
        dsimp only [Blocks.get]
        exact head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
          ihi (ki + 1#32) mx (hki1.symm ▸ cc_sub_succ_lt hki_lt)
            ⟨hki1.symm ▸ Nat.succ_le_of_lt hki_lt, ws1_n, hws1n_l, hmx⟩)
      fun _ hKc => cc_sat_inc32
        (cc_ld_l hmi fun ha => cc_ld_r ha fun hb => cc_ld_r hb (cc_ld_arr32 hlit_ws))
        (cc_st_l hmi fun ha => cc_st_r ha fun hb => cc_st_r hb (cc_st_arr32 _ hlit_ws))
        (fun m1 hm1 => hKc m1 ⟨_, List.length_set.trans hws1k_l, hm1⟩)
        (hKc mi ⟨ws1_k, hws1k_l, hmi⟩)

private theorem conn_clause_elig_wp {Γ : Env} {Q : Post []} {X : XPost}
    {F_cur : List (List Nat)} {h1 : FullHdr} {hp c : BitVec 64} {sz : BitVec 32}
    {ar tm ws1 ws2 : List (BitVec 32)} {vl : List (BitVec 8)} {R_p : Mem 64 → Prop} {m : Mem 64}
    (hbd : FactorHdrBounds h1) (har_l : ar.length = h1.arena_cap.toNat)
    (htm_l : tm.length = 2 * h1.max_vars.toNat) (hws1_l : ws1.length = 2 * h1.max_vars.toNat)
    (har_inv : ArenaClausesInv F_cur h1.cur_vars.toNat h1.arena_len.toNat ar)
    (hc_in : c.toNat ∈ arenaClauseRefs ar h1.arena_len.toNat)
    (hhdr_ok : ar[c.toNat]?.getD 0#32 &&& (524288#32 ||| 4194304#32) = 0#32)
    (hsz_eq : sz.toNat = (ar[c.toNat + 2]?.getD 0#32).toNat) (hsz_le : sz.toNat ≤ 5)
    (hm : ConnPruneMem hp h1 ar tm ws1 ws2 vl R_p m)
    (cont : Tup Val [.bool, i32] → Expr Val Cont [])
    (hCont : ∀ (keep : Bool) (k : BitVec 32), wp Γ Q X (cont (keep, k, ())) m) :
    wp Γ Q X (connClauseEligAst h1.arena h1.tarjan_mark h1.work_stk1 c sz cont) m := by
  unfold connClauseEligAst
  refine wp_join_state (ts := [.bool, i32]) (α := Bool × BitVec 32)
    (fun s => (s.1, s.2, ())) (fun _ mz => mz = m)
    (fun _ s mz hmz => by subst mz; exact hCont s.1 s.2)
    fun _ hJs => wp_while_state_pure (ts := [i32]) (α := BitVec 32) (fun k => (k, ()))
      (fun k => sz.toNat - k.toNat) (fun _ => True)
      (fun _ hLi => head_wp_jump rfl rfl (hLi 0#32 trivial))
      fun _ k _ ih => ?_
  dsimp only [Blocks.get]
  refine cc_jnz_ult (fun hk_lt => ?_) (fun _ => head_wp_jump rfl rfl (hJs (true, k) m rfl))
  obtain ⟨hc_idx, har_idx, hlit_lt⟩ :=
    conn_loop3_lit_bounds hbd rfl rfl har_l har_inv hc_in hhdr_ok (hsz_eq ▸ hk_lt)
  have hlt_mv := cc_z64 _ ▸ hlit_lt har_idx
  have htm_i : (ar[c.toNat + 3 + k.toNat]'har_idx).toNat < tm.length := htm_l.symm ▸ hlt_mv
  have hws_i : (ar[c.toNat + 3 + k.toNat]'har_idx).toNat < ws1.length := hws1_l.symm ▸ hlt_mv
  have hk1 := conn_bv32_add1 hk_lt (Nat.lt_of_le_of_lt hsz_le (by decide))
  refine head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    cc_wp_ld32 hc_idx
      (cc_ld_l hm fun ha => cc_ld_r ha fun hb => cc_ld_l hb fun hc =>
        cc_ld_l hc fun hd => cc_ld_l hd fun he => cc_ld_l he (cc_ld_arr32 har_idx)) <|
    cc_wp_ld32_32
      (cc_ld_l hm fun ha => cc_ld_r ha fun hb => cc_ld_l hb fun hc =>
        cc_ld_l hc fun hd => cc_ld_r hd (cc_ld_arr32 htm_i)) <|
    head_wp_zext rfl (by decide) <|
    cc_wp_ld32_32
      (cc_ld_l hm fun ha => cc_ld_r ha fun hb => cc_ld_l hb fun hc =>
        cc_ld_r hc (cc_ld_arr32 hws_i)) <|
    head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| cc_jnz_ult_i
      (fun _ => head_wp_jump rfl rfl (hJs (false, k) m rfl))
      (fun _ => head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
        ih (k + 1#32) (hk1.symm ▸ cc_sub_succ_lt hk_lt) trivial)

private theorem conn_prune_bump_wp {Γ : Env} {Q : Post []} {X : XPost}
    {F_cur : List (List Nat)} {h1 : FullHdr} {hp p4 nc0 : BitVec 64} {sz : BitVec 32}
    {ar tm ws1 ws2_0 : List (BitVec 32)} {vl : List (BitVec 8)} {R_p : Mem 64 → Prop} {m : Mem 64}
    (hbd : FactorHdrBounds h1) (har_l : ar.length = h1.arena_cap.toNat)
    (hws2_l : ws2_0.length = 2 * h1.max_vars.toNat)
    (har : ArenaClausesInv F_cur h1.cur_vars.toNat h1.arena_len.toNat ar)
    (hp4_ref : p4.toNat ∈ arenaClauseRefs ar h1.arena_len.toNat)
    (hhdr_ok : ar[p4.toNat]?.getD 0#32 &&& (524288#32 ||| 4194304#32) = 0#32)
    (hsz_eq : sz.toNat = (ar[p4.toNat + 2]?.getD 0#32).toNat) (hsz_le : sz.toNat ≤ 5)
    (hm : ConnPruneMem hp h1 ar tm ws1 ws2_0 vl R_p m)
    (cont : Tup (Arg Val) [i64, i32] → Expr Val Cont [])
    (hCont : ∀ (ws2_n : List (BitVec 32)) (pk : BitVec 32) (mn : Mem 64),
      ws2_n.length = ws2_0.length → ConnPruneMem hp h1 ar tm ws1 ws2_n vl R_p mn →
      wp Γ Q X (cont (.var (nc0 + 1), .var pk, ())) mn) :
    wp Γ Q X (connPruneBumpAst h1.arena h1.work_stk2 p4 sz nc0 cont) m := by
  unfold connPruneBumpAst
  refine wp_while_state1 (t := i32) (α := BitVec 32) (fun pk => pk) (fun pk => sz.toNat - pk.toNat)
    (fun pk mk => ∃ ws2k, ws2k.length = ws2_0.length ∧ pk.toNat ≤ sz.toNat ∧
      ConnPruneMem hp h1 ar tm ws1 ws2k vl R_p mk)
    (fun _ hLi => head_wp_jump rfl rfl <| hLi 0#32 m ⟨ws2_0, rfl, Nat.zero_le _, hm⟩)
    (fun _ pk mk ⟨ws2k, hws2k_l, _, hmk⟩ ihk => ?_)
  dsimp only [Blocks.get]
  refine cc_jnz_ult (fun hpk_lt => ?_)
    (fun _ => head_wp_add rfl rfl (hCont ws2k pk mk hws2k_l hmk))
  obtain ⟨hc_idx, har_idx, hlit_lt⟩ :=
    conn_loop3_lit_bounds hbd rfl rfl har_l har hp4_ref hhdr_ok (hsz_eq ▸ hpk_lt)
  have hws2_i : (ar[p4.toNat + 3 + pk.toNat]'har_idx).toNat < ws2k.length :=
    (hws2k_l.trans hws2_l).symm ▸ (cc_z64 _ ▸ hlit_lt har_idx)
  have hpk1 := conn_bv32_add1 hpk_lt (Nat.lt_of_le_of_lt hsz_le (by decide))
  refine head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    cc_wp_ld32 hc_idx
      (cc_ld_l hmk fun ha => cc_ld_r ha fun hb => cc_ld_l hb fun hc =>
        cc_ld_l hc fun hd => cc_ld_l hd fun he => cc_ld_l he (cc_ld_arr32 har_idx)) <|
    wp_join0 (fun mn => ∃ ws2n, ws2n.length = ws2_0.length ∧
      ConnPruneMem hp h1 ar tm ws1 ws2n vl R_p mn)
      (fun _ mn ⟨ws2n, hws2n_l, hmn⟩ => by
        dsimp only [Blocks.get]
        exact head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
          ihk (pk + 1#32) mn (hpk1.symm ▸ cc_sub_succ_lt hpk_lt)
            ⟨ws2n, hws2n_l, hpk1.symm ▸ Nat.succ_le_of_lt hpk_lt, hmn⟩)
      fun _ hJk => cc_sat_inc32
        (cc_ld_l hmk fun ha => cc_ld_r ha fun hb => cc_ld_r hb (cc_ld_arr32 hws2_i))
        (cc_st_l hmk fun ha => cc_st_r ha fun hb => cc_st_r hb (cc_st_arr32 _ hws2_i))
        (fun m1 hm1 => hJk m1 ⟨_, List.length_set.trans hws2k_l, hm1⟩)
        (hJk mk ⟨ws2k, hws2k_l, hmk⟩)

/-! ## 5. Loop 4 (2-Round Candidate Pruning) WP Proofs -/

private theorem conn_loop4_zero_ws2_wp {Γ : Env} {Q : Post []} {X : XPost}
    {F_cur : List (List Nat)} {h h1 : FullHdr} {vs vs_cur : ArrVals} {hp nlits : BitVec 64}
    {R : Mem 64 → Prop} {mx : Mem 64}
    (hcc : ConnInv F_cur h vs hp R h1 vs_cur mx) (hnl_eq : nlits.toNat = 2 * h1.cur_vars.toNat)
    (cont : Expr Val Cont [])
    (hCont : ∀ (vs_a : ArrVals) (ma : Mem 64),
      ConnInv F_cur h vs hp R h1 vs_a ma → wp Γ Q X cont ma) :
    wp Γ Q X (Expr.group (sig := [[i64]]) (fun Js_2 => Blocks.cons (fun p_3 =>
      ccCmp64 .ult (.var p_3.fst) (.var nlits) fun p_4 => .jnz (.var p_4)
        (ccArr4 h1.work_stk2 p_3.fst fun pw => .store (.imm (t := i32) 0) (.var pw)
          (ccE64 (.add i64) (.var p_3.fst) (.imm 1) fun pn => .jump Js_2.fst (.var pn, ())))
        cont) Blocks.nil) fun Js_2 => .jump Js_2.fst (.imm 0, ())) mx := by
  have hcv_le := hcc.hbd.cur_vars_le
  have hws2_l : vs_cur.work_stk2.length = 2 * h1.max_vars.toNat := hcc.hlen .work_stk2 (by decide)
  have hm_p :=
    conn_pruneMem_of_carve (hcc.carve connPruneArrs connPruneArrs_sub connPruneArrs_nodup)
  refine wp_while_state1 (t := i64) (α := BitVec 64) (fun i => i)
    (fun i => 2 * h1.cur_vars.toNat - i.toNat)
    (fun i ma => ∃ ws2a, ws2a.length = vs_cur.work_stk2.length ∧ i.toNat ≤ 2 * h1.cur_vars.toNat ∧
      ConnPruneMem hp h1 vs_cur.arena vs_cur.tarjan_mark vs_cur.work_stk1 ws2a vs_cur.values
        (connRestArrs connPruneArrs h1 vs_cur R) ma)
    (fun _ hL => head_wp_jump rfl rfl <| hL 0#64 mx ⟨vs_cur.work_stk2, rfl, Nat.zero_le _, hm_p⟩)
    (fun _ i ma ⟨ws2a, hws2a_l, _, hma⟩ ih => ?_)
  dsimp only [Blocks.get]
  refine cc_jnz_ult (fun hi_lt => ?_)
    (fun _ => hCont (vs_cur.set .work_stk2 ws2a) ma
      (hcc.after_ws2 connPruneArrs_sub connPruneArrs_nodup (by decide) hws2a_l
        (conn_carve_of_pruneMem (vs := vs_cur.set .work_stk2 ws2a) hma)))
  rw [hnl_eq] at hi_lt
  have hi1 := conn_i_add1 hcc.hbd hi_lt
  have hwi : i.toNat < ws2a.length := (hws2a_l.trans hws2_l).symm ▸ cc_2mul_lt_2mv hi_lt hcv_le
  exact cc_wp_st32 rfl
    (cc_st_l hma fun ha => cc_st_r ha fun hb => cc_st_r hb (cc_st_arr32 0#32 hwi))
    fun m1 hm1 => head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
      ih (i + 1#64) m1 (hi1.symm ▸ cc_sub_succ_lt hi_lt)
        ⟨_, List.length_set.trans hws2a_l, hi1.symm ▸ Nat.succ_le_of_lt hi_lt, hm1⟩

private theorem conn_loop4_copy_wp {Γ : Env} {Q : Post []} {X : XPost}
    {F_cur : List (List Nat)} {h h1 : FullHdr} {vs vs_b : ArrVals} {hp nlits : BitVec 64}
    {R : Mem 64 → Prop} {mb : Mem 64}
    (hcb : ConnInv F_cur h vs hp R h1 vs_b mb) (hnl_eq : nlits.toNat = 2 * h1.cur_vars.toNat)
    (cont : Val i64 → Expr Val Cont [])
    (hCont : ∀ (p8 : BitVec 64) (vs_c : ArrVals) (mc : Mem 64),
      ConnInv F_cur h vs hp R h1 vs_c mc → wp Γ Q X (cont p8) mc) :
    wp Γ Q X (Expr.group (sig := [[i64]]) (fun Js_4 => Blocks.cons (fun p_8 =>
      ccCmp64 .ult (.var p_8.fst) (.var nlits) fun p_9 => .jnz (.var p_9)
        (ccArr4 h1.work_stk1 p_8.fst fun pw1 => ccArr4 h1.work_stk2 p_8.fst fun pw2 =>
         .load i32 (.var pw2) fun ld => .store (.var ld) (.var pw1)
           (ccE64 (.add i64) (.var p_8.fst) (.imm 1) fun pn => .jump Js_4.fst (.var pn, ())))
        (cont p_8.fst)) Blocks.nil) fun Js_4 => .jump Js_4.fst (.imm 0, ())) mb := by
  have hcv_le := hcb.hbd.cur_vars_le
  have hws1_l : vs_b.work_stk1.length = 2 * h1.max_vars.toNat := hcb.hlen .work_stk1 (by decide)
  have hws2_l : vs_b.work_stk2.length = 2 * h1.max_vars.toNat := hcb.hlen .work_stk2 (by decide)
  have hm_p :=
    conn_pruneMem_of_carve (hcb.carve connPruneArrs connPruneArrs_sub connPruneArrs_nodup)
  refine wp_while_state1 (t := i64) (α := BitVec 64) (fun p8 => p8)
    (fun p8 => 2 * h1.cur_vars.toNat - p8.toNat)
    (fun p8 mc => ∃ ws1c, ws1c.length = vs_b.work_stk1.length ∧ p8.toNat ≤ 2 * h1.cur_vars.toNat ∧
      ConnPruneMem hp h1 vs_b.arena vs_b.tarjan_mark ws1c vs_b.work_stk2 vs_b.values
        (connRestArrs connPruneArrs h1 vs_b R) mc)
    (fun _ hL => head_wp_jump rfl rfl <| hL 0#64 mb ⟨vs_b.work_stk1, rfl, Nat.zero_le _, hm_p⟩)
    (fun _ p8 mc ⟨ws1c, hws1c_l, _, hmc⟩ ih => ?_)
  dsimp only [Blocks.get]
  refine cc_jnz_ult (fun hp8_lt => ?_)
    (fun _ => hCont p8 (vs_b.set .work_stk1 ws1c) mc
      (hcb.after_ws1 connPruneArrs_sub connPruneArrs_nodup (by decide) hws1c_l
        (conn_carve_of_pruneMem (vs := vs_b.set .work_stk1 ws1c) hmc)))
  rw [hnl_eq] at hp8_lt
  have hp8_1 := conn_i_add1 hcb.hbd hp8_lt
  have hw1i : p8.toNat < ws1c.length := (hws1c_l.trans hws1_l).symm ▸ cc_2mul_lt_2mv hp8_lt hcv_le
  have hw2i : p8.toNat < vs_b.work_stk2.length := hws2_l.symm ▸ cc_2mul_lt_2mv hp8_lt hcv_le
  have hst := cc_st_l hmc fun ha => cc_st_r ha fun hb => cc_st_l hb fun hc =>
    cc_st_r hc (cc_st_arr32 (vs_b.work_stk2[p8.toNat]'hw2i) hw1i)
  exact head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    cc_wp_ld32 rfl
      (cc_ld_l hmc fun ha => cc_ld_r ha fun hb => cc_ld_r hb (cc_ld_arr32 hw2i)) <|
    ⟨cc_addr4_n rfl ▸ hst.1, head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
      ih (p8 + 1#64) _ (hp8_1.symm ▸ cc_sub_succ_lt hp8_lt)
        ⟨_, List.length_set.trans hws1c_l, hp8_1.symm ▸ Nat.succ_le_of_lt hp8_lt,
         cc_addr4_n rfl ▸ hst.2⟩⟩

private theorem conn_loop4_wp {Γ : Env} {Q : Post []} {X : XPost}
    {F_cur : List (List Nat)} {h h1 : FullHdr} {vs vs4 : ArrVals}
    {hp nlits dl0 cands0 p3_0 : BitVec 64} {R : Mem 64 → Prop} {m3 : Mem 64}
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hc4 : ConnInv F_cur h vs hp R h1 vs4 m3) (hnl_eq : nlits.toNat = 2 * h1.cur_vars.toNat)
    (cont : Tup Val [i64, i64, i64, i32] → Expr Val Cont [])
    (hCont : ∀ (vs4' : ArrVals) (st' : Tup Val [i64, i64, i64, i32]) (m4 : Mem 64),
      ConnInv F_cur h vs hp R h1 vs4' m4 → wp Γ Q X (cont st') m4) :
    wp Γ Q X (connLoop4Ast hp nlits h1.arena h1.work_stk1 h1.work_stk2 h1.tarjan_mark
      dl0 cands0 p3_0 cont) m3 := by
  unfold connLoop4Ast
  have hNextP := arenaNextArr_of_spec connPruneArrs hNext
  refine wp_join_state (ts := [i64, i64, i64, i32])
    (α := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32)
    (fun st => (st.1, st.2.1, st.2.2.1, st.2.2.2, ()))
    (fun _ mx => ∃ vs_x, ConnInv F_cur h vs hp R h1 vs_x mx)
    (fun _ st mx ⟨vs_x, hcx⟩ => hCont vs_x _ mx hcx)
    fun J_exit hJs => wp_while_state (ts := [i64, i64, i64, i32])
      (α := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32)
      (fun st => (st.1, st.2.1, st.2.2.1, st.2.2.2, ())) (fun st => 2 - st.2.2.2.toNat)
      (fun _ mx => ∃ vs_x, ConnInv F_cur h vs hp R h1 vs_x mx)
      (fun _ hLi => head_wp_jump rfl rfl <| hLi (dl0, cands0, p3_0, 0#32) m3 ⟨vs4, hc4⟩)
      fun J_loop st mx ⟨vs_cur, hcc⟩ ih => ?_
  dsimp only [Blocks.get]
  have hexit : wp Γ Q X (.jump J_exit
      (.var st.1, .var st.2.1, .var st.2.2.1, .var st.2.2.2, ())) mx :=
    head_wp_jump rfl rfl (hJs st mx ⟨vs_cur, hcc⟩)
  refine cc_jnz_ult_i (fun hrnd_lt => cc_jnz_ugt_i (fun _ => ?_) (fun _ => hexit))
    (fun _ => hexit)
  refine conn_loop4_zero_ws2_wp hcc hnl_eq _ fun vs_a ma hc_a =>
    wp_while_state (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
      (fun s => (s.1, s.2, ())) (fun s => h1.arena_len.toNat - s.1.toNat)
      (fun s mb => ∃ vs_b, ConnInv F_cur h vs hp R h1 vs_b mb ∧
        (s.1.toNat = h1.arena_len.toNat ∨
          s.1.toNat ∈ arenaClauseRefs vs_b.arena h1.arena_len.toNat))
      (fun _ hLi4b => head_wp_jump rfl rfl <| hLi4b (0#64, 0#64) ma
        ⟨vs_a, hc_a, conn_arena_zero hc_a.har⟩)
      fun _ s mb ⟨vs_b, hcb, hp4_in⟩ ih4b => ?_
  dsimp only [Blocks.get]
  have har_lb : vs_b.arena.length = h1.arena_cap.toNat := hcb.hlen .arena (by decide)
  have htm_lb : vs_b.tarjan_mark.length = 2 * h1.max_vars.toNat := hcb.hlen .tarjan_mark (by decide)
  have hws1_lb : vs_b.work_stk1.length = 2 * h1.max_vars.toNat := hcb.hlen .work_stk1 (by decide)
  have hws2_lb : vs_b.work_stk2.length = 2 * h1.max_vars.toNat := hcb.hlen .work_stk2 (by decide)
  have hal_le := hcb.hbd.arena_len_le
  have hal_ar : h1.arena_len.toNat ≤ vs_b.arena.length := har_lb.symm ▸ hal_le
  have hmb_pk := hcb.carve connPruneArrs connPruneArrs_sub connPruneArrs_nodup
  have hmb_p := conn_pruneMem_of_carve hmb_pk
  refine cc_wp_fld64
      (cc_ld_l hmb_p fun ha => cc_ld_l ha (cc_ld_hdr_only (by decide) h1.slice_arena_len))
    <| cc_jnz_ult (fun hp4_lt => ?_) (fun _ => ?_)
  · have hp4_ref := hp4_in.resolve_left (Nat.ne_of_lt hp4_lt)
    have hwf := hcb.har.refs_wf s.1.toNat hp4_ref
    have hp4_32 := (conn_arena_lt32 hcb.hbd hp4_lt).1
    have hp4_ar0 := cc_lt_of_add3_le0 hwf.1 hal_ar
    have hp4_ar2 := cc_ar_add2_lt hwf.1 hal_ar
    have hp4_2 := conn_bv64_add2 (cc_ar_add2_lt_al hwf.1)
      (Nat.le_of_lt (Nat.lt_of_le_of_lt hal_le (cc_two_lt_u64 hcb.hbd.arena_cap_lt)))
    obtain ⟨hnext_gt, hnext_le⟩ := conn_arenaNext_gt hcb.har hp4_ref
    let np := BitVec.setWidth 64 (BitVec.ofNat 32
      (arenaNextOff vs_b.arena h1.arena_len.toNat (s.1.setWidth 32).toNat))
    have hnxt_eq : np.toNat = arenaNextOff vs_b.arena h1.arena_len.toNat s.1.toNat := by
      dsimp only [np]; rw [hp4_32]
      exact conn_bv64_next_toNat (Nat.lt_of_le_of_lt (Nat.le_trans hnext_le hal_le)
        (cc_two_lt_u32 hcb.hbd.arena_cap_lt))
    refine cc_wp_ld32 rfl
      (cc_ld_l hmb_p fun ha => cc_ld_r ha fun hb => cc_ld_l hb fun hc =>
        cc_ld_l hc fun hd => cc_ld_l hd fun he => cc_ld_l he (cc_ld_arr32 hp4_ar0)) <|
      head_wp_add rfl rfl <|
      cc_wp_ld32 hp4_2
        (cc_ld_l hmb_p fun ha => cc_ld_r ha fun hb => cc_ld_l hb fun hc =>
          cc_ld_l hc fun hd => cc_ld_l hd fun he => cc_ld_l he (cc_ld_arr32 hp4_ar2)) <|
      head_wp_trunc rfl (by decide) <| head_wp_call rfl <|
      hNextP (hp, s.1.setWidth 32, ()) mb _ X
        ⟨h1, vs_b, connRestArrs connPruneArrs h1 vs_b R, by decide, connPruneArrs_nodup,
         hcb.hbd.arena_cap_lt, hal_le, fun tag ht => hcb.hlen tag (connPruneArrs_sub ht),
         hmb_pk, ?_⟩
    refine cc_wp_zext <|
      wp_join_state (ts := [i64]) (α := BitVec 64) (fun x => (x, ()))
        (fun _ mn => ∃ vs_n, ConnInv F_cur h vs hp R h1 vs_n mn ∧ vs_n.arena = vs_b.arena)
        (fun _ nc' mn ⟨vs_n, hcn, har_n⟩ => by
          dsimp only [Blocks.get]
          exact head_wp_jump rfl rfl <| ih4b (np, nc') mn
            (by dsimp only; rw [hnxt_eq]; exact cc_sub_lt hnext_gt hnext_le)
            ⟨vs_n, hcn, by rw [hnxt_eq, har_n]; exact conn_arena_step hcb.har hp4_ref⟩)
        fun _ hJnext => cc_clause_guard (fun hng _ hle5 => ?_)
          (head_wp_jump rfl rfl (hJnext s.2 mb ⟨vs_b, hcb, rfl⟩))
    have hhdr_ok : vs_b.arena[s.1.toNat]?.getD 0#32 &&& (524288#32 ||| 4194304#32) = 0#32 :=
      cc_getElem_eq vs_b.arena hp4_ar0 ▸ hng
    have hsz_eq : (vs_b.arena[s.1.toNat + 2]'hp4_ar2).toNat =
        (vs_b.arena[s.1.toNat + 2]?.getD 0#32).toNat :=
      congrArg BitVec.toNat (cc_getElem_eq vs_b.arena hp4_ar2)
    refine conn_clause_elig_wp hcb.hbd har_lb htm_lb hws1_lb hcb.har hp4_ref hhdr_ok hsz_eq hle5
      hmb_p _ fun keep k =>
      wp_join_state (ts := [i64, i32]) (α := BitVec 64 × BitVec 32) (fun u => (u.1, u.2, ()))
        (fun _ mi => ∃ vs_i, ConnInv F_cur h vs hp R h1 vs_i mi ∧ vs_i.arena = vs_b.arena)
        (fun _ u mi hmi => by
          dsimp only [Blocks.get]; exact head_wp_jump rfl rfl (hJnext u.1 mi hmi))
        fun _ hJinc => head_wp_jnz rfl
          (fun _ => conn_prune_bump_wp hcb.hbd har_lb hws2_lb hcb.har hp4_ref hhdr_ok hsz_eq hle5
            hmb_p _ fun ws2_n pk mn hws2n_l hmn =>
            head_wp_jump rfl rfl <| hJinc (s.2 + 1#64, pk) mn
              ⟨vs_b.set .work_stk2 ws2_n,
               hcb.after_ws2 connPruneArrs_sub connPruneArrs_nodup (by decide) hws2n_l
                 (conn_carve_of_pruneMem (vs := vs_b.set .work_stk2 ws2_n) hmn), rfl⟩)
          (fun _ => head_wp_jump rfl rfl (hJinc (s.2, k) mb ⟨vs_b, hcb, rfl⟩))
  · refine conn_loop4_copy_wp hcb hnl_eq (fun p8 =>
      ccCmp64 .eq (.var s.2) (.var st.2.1) fun p_10 => .jnz (.var p_10)
        (.jump J_exit (.var p8, .var st.2.1, .var s.1, .var st.2.2.2, ()))
        (ccE32 (.add i32) (.var st.2.2.2) (.imm 1) fun pr =>
          .jump J_loop (.var p8, .var s.2, .var s.1, .var pr, ()))) fun p8 vs_c mc hc_c =>
      cc_jnz_eq
        (fun _ => head_wp_jump rfl rfl (hJs (p8, st.2.1, s.1, st.2.2.2) mc ⟨vs_c, hc_c⟩))
        (fun _ =>
          have hrnd1 := conn_bv32_add1 hrnd_lt (by decide : 2 < 2 ^ 32)
          head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
            ih (p8, s.2, s.1, st.2.2.2 + 1#32) mc
              (by dsimp only; rw [hrnd1]; exact cc_sub_succ_lt hrnd_lt) ⟨vs_c, hc_c⟩)

/-! ## 6. Loop 5 (Watch Push) & Loop 6 (Degree Count) WP Proofs -/

private theorem conn_push_loop_wp {Γ : Env} {Q : Post []} {X : XPost}
    {F_cur : List (List Nat)} {h h_in : FullHdr} {vs vs_in : ArrVals} {hp p5 : BitVec 64}
    {sz : BitVec 32} {R : Mem 64 → Prop} {m_in : Mem 64}
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    (hc : ConnInv F_cur h vs hp R h_in vs_in m_in)
    (hp5_ref : p5.toNat ∈ arenaClauseRefs vs_in.arena h_in.arena_len.toNat)
    (hhdr_ok : vs_in.arena[p5.toNat]?.getD 0#32 &&& (524288#32 ||| 4194304#32) = 0#32)
    (hsz_eq : sz.toNat = (vs_in.arena[p5.toNat + 2]?.getD 0#32).toNat) (hsz_le : sz.toNat ≤ 5)
    (cont : Tup (Arg Val) [i32] → Expr Val Cont [])
    (hCont : ∀ (h_out : FullHdr) (vs_out : ArrVals) (pk : BitVec 32) (m_out : Mem 64),
      ConnInv F_cur h vs hp R h_out vs_out m_out → wp Γ Q X (cont (.var pk, ())) m_out) :
    wp Γ Q X (connPushLoopAst hp h.arena p5 sz cont) m_in := by
  unfold connPushLoopAst
  have hPushArr := pushWatchArr_of_spec connPushArrs hPush
  have h_in_al : h_in.arena_len = h.arena_len := by rcases hc.1 with ⟨_, _, _, h0⟩; rw [h0]; rfl
  refine wp_while_state1 (t := i32) (α := BitVec 32) (fun pk => pk) (fun pk => sz.toNat - pk.toNat)
    (fun pk mk => ∃ h_k vs_k, ConnInv F_cur h vs hp R h_k vs_k mk ∧ pk.toNat ≤ sz.toNat)
    (fun _ hLi => head_wp_jump rfl rfl <| hLi 0#32 m_in ⟨h_in, vs_in, hc, Nat.zero_le _⟩)
    (fun _ pk mk ⟨h_k, vs_k, hck, _⟩ ihk => ?_)
  dsimp only [Blocks.get]
  refine cc_jnz_ult (fun hpk_lt => ?_) (fun _ => hCont h_k vs_k pk mk hck)
  rcases hck.1 with ⟨_, _, _, h_keq⟩
  have hk_ar_ptr : h_k.arena = h.arena := by rw [h_keq]; rfl
  have hk_al_eq : h_k.arena_len = h.arena_len := by rw [h_keq]; rfl
  have har_lenk : vs_k.arena.length = h_k.arena_cap.toNat := hck.hlen .arena (by decide)
  have har_eqk : vs_k.arena = vs_in.arena := hck.9.trans hc.9.symm
  have hp5_refk : p5.toNat ∈ arenaClauseRefs vs_k.arena h_k.arena_len.toNat := by
    rw [har_eqk, hk_al_eq, ← h_in_al]; exact hp5_ref
  have hhdr_okk : vs_k.arena[p5.toNat]?.getD 0#32 &&& (524288#32 ||| 4194304#32) = 0#32 :=
    har_eqk.symm ▸ hhdr_ok
  obtain ⟨hc_idx, har_idx, _⟩ :=
    conn_loop3_lit_bounds hck.hbd rfl rfl har_lenk hck.har hp5_refk hhdr_okk
      (har_eqk.symm ▸ hsz_eq ▸ hpk_lt)
  have hwf := hck.har.refs_wf p5.toNat hp5_refk
  have hp5_lt : p5.toNat < h_k.arena_len.toNat :=
    cc_lt_of_add3_le0 hwf.1 (Nat.le_refl _)
  obtain ⟨hp5_32, hp5_ne, hp5_u31⟩ := conn_arena_lt32 hck.hbd hp5_lt
  have hmk_pk := hck.carve connPushArrs (by decide) (by decide)
  have hmk_eq := connPushArrs_eq h_k vs_k ▸ hmk_pk
  refine head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    cc_wp_ld32 hc_idx (hk_ar_ptr ▸ cc_ld_l hmk_eq fun ha => cc_ld_r ha fun hb =>
      cc_ld_l hb fun hc => cc_ld_l hc fun hd => cc_ld_l hd fun he =>
      cc_ld_l he fun hf => cc_ld_l hf fun hg => cc_ld_l hg (cc_ld_arr32 har_idx)) <|
    head_wp_trunc rfl (by decide) <| head_wp_call rfl <|
    hPushArr (hp, vs_k.arena[p5.toNat + 3 + pk.toNat]'har_idx, p5.setWidth 32, 0#32, 1#32, ())
      mk _ X
      ⟨h_k, vs_k, connRestArrs connPushArrs h_k vs_k R, by decide, by decide,
       factorHdrBounds_toWatch hck.hbd, fun tag ht => hck.hlen tag (by
         have : connPushArrs ⊆ factorConnectArrs := by decide
         exact this ht), hck.hfw.layout, fun _ => hp5_ne, fun h2 => absurd h2 (by decide),
       hmk_pk, ?_⟩
  dsimp only
  intro ok wvec' wstk' wsort' wlen' wu' mk' hwbd' hlen' hwl' hpres hok_t hok_f hm_out
  refine head_wp_jnz rfl (fun hok => ?_) (fun hok => ?_)
  · have hpk1 := conn_bv32_add1 hpk_lt (Nat.lt_of_le_of_lt hsz_le (by decide))
    obtain ⟨hlit_cv, _, hwsz, hpres_lit, hnew_w, _⟩ := hok_t hok
    have hfw' := conn_factorWatchesInv_of_push rfl (hck.hlen .watch_stk (by decide))
      hck.hbd.wlen_le hck.hfw hwl' hpres hlit_cv hwsz hpres_lit
      (Nat.add_zero _ ▸ hnew_w) (hp5_32.symm ▸ hp5_u31) (hp5_32.symm ▸ hp5_refk)
    exact head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
      ihk (pk + 1#32) mk' (hpk1.symm ▸ cc_sub_succ_lt hpk_lt)
        ⟨_, _, hck.after_push hwbd' hlen' hfw' hm_out, hpk1.symm ▸ Nat.succ_le_of_lt hpk_lt⟩
  · obtain ⟨hpres_lit, _⟩ := hok_f hok
    have hfw' := factorWatchesInv_of_defrag hck.hfw hwl' fun l hl => by
      by_cases heq : l = (vs_k.arena[p5.toNat + 3 + pk.toNat]'har_idx).toNat
      · rw [heq]; exact hpres_lit (heq ▸ hl)
      · exact hpres l hl heq
    have hc_pre := hck.after_push hwbd' hlen' hfw' hm_out
    have hst := cc_st_l hm_out fun ha => cc_st_l ha
      (cc_st_hdr_only (by decide) (factorFlushHdr h_k wlen' wu').slice_oom
        (FullHdr.set_oom_toBytes _ 1#64))
    refine head_wp_add rfl rfl ⟨hst.1, ?_⟩
    have hRk_eq : ArrSet (factorFlushHdr h_k wlen' wu')
        (factorConnectArrs.filter fun x => decide (x ∉ connPushArrs))
        (((vs_k.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort') ⋆ R =
        connRestArrs connPushArrs h_k vs_k R := by
      dsimp only [connRestArrs]
      rw [ArrSet.congr_hdr (h := factorFlushHdr h_k wlen' wu') (h' := h_k) rfl,
        ArrSet.set_of_not_mem (a := .wsort) (by decide) wsort',
        ArrSet.set_of_not_mem (a := .watch_stk) (by decide) wstk',
        ArrSet.set_of_not_mem (a := .watch_vec) (by decide) wvec']
    have hm_oom := hst.2
    rw [← hRk_eq] at hm_oom
    exact hCont _ _ pk _ (hc_pre.after_oom1 hm_oom)

private theorem conn_loop5_wp {Γ : Env} {Q : Post []} {X : XPost}
    {F_cur : List (List Nat)} {h h_in : FullHdr} {vs vs_in : ArrVals} {hp : BitVec 64}
    {R : Mem 64 → Prop} {m_in : Mem 64}
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    (hc5 : ConnInv F_cur h vs hp R h_in vs_in m_in) (inner : Expr Val Cont [])
    (hInner : ∀ (h_out : FullHdr) (vs_out : ArrVals) (m_out : Mem 64),
      ConnInv F_cur h vs hp R h_out vs_out m_out → wp Γ Q X inner m_out) :
    wp Γ Q X (connLoop5Ast hp h.arena h.work_stk1 h.tarjan_mark inner) m_in := by
  unfold connLoop5Ast
  have hNextP := arenaNextArr_of_spec connPruneArrs hNext
  have h0_al : h_in.arena_len = h.arena_len := by rcases hc5.1 with ⟨_, _, _, h0⟩; rw [h0]; rfl
  refine wp_while_state1 (t := i64) (α := BitVec 64) (fun p5 => p5)
    (fun p5 => h.arena_len.toNat - p5.toNat)
    (fun p5 m5 => ∃ h5 vs5, ConnInv F_cur h vs hp R h5 vs5 m5 ∧
      (p5.toNat = h.arena_len.toNat ∨ p5.toNat ∈ arenaClauseRefs vs5.arena h.arena_len.toNat))
    (fun _ hL => head_wp_jump rfl rfl <|
      hL 0#64 m_in ⟨h_in, vs_in, hc5, h0_al ▸ conn_arena_zero hc5.har⟩)
    (fun _ p5 m5 ⟨h5, vs5, hc5', hp5_in⟩ ih5 => ?_)
  dsimp only [Blocks.get]
  rcases hc5'.1 with ⟨_, _, _, h5_eq⟩
  have h5_al : h5.arena_len = h.arena_len := by rw [h5_eq]; rfl
  have h5_ar : h5.arena = h.arena := by rw [h5_eq]; rfl
  have h5_tm : h5.tarjan_mark = h.tarjan_mark := by rw [h5_eq]; rfl
  have h5_ws1 : h5.work_stk1 = h.work_stk1 := by rw [h5_eq]; rfl
  have har_l : vs5.arena.length = h5.arena_cap.toNat := hc5'.hlen .arena (by decide)
  have htm_l : vs5.tarjan_mark.length = 2 * h5.max_vars.toNat := hc5'.hlen .tarjan_mark (by decide)
  have hws1_l : vs5.work_stk1.length = 2 * h5.max_vars.toNat := hc5'.hlen .work_stk1 (by decide)
  have hal_le := hc5'.hbd.arena_len_le
  have hal_ar : h5.arena_len.toNat ≤ vs5.arena.length := har_l.symm ▸ hal_le
  refine wp_join0 (fun mx => ∃ hx vsx, ConnInv F_cur h vs hp R hx vsx mx)
    (fun _ mx ⟨hx, vsx, hcx⟩ => hInner hx vsx mx hcx)
    fun J1 hJs1 => ?_
  have hm5_pk := hc5'.carve connPruneArrs connPruneArrs_sub connPruneArrs_nodup
  have hm5_p := conn_pruneMem_of_carve hm5_pk
  have hdone : wp Γ Q X (.jump J1 ()) m5 := head_wp_jump rfl rfl (hJs1 m5 ⟨h5, vs5, hc5'⟩)
  refine cc_wp_fld64
      (cc_ld_l hm5_p fun ha => cc_ld_l ha (cc_ld_hdr_only (by decide) h5.slice_arena_len))
    <| cc_jnz_ult (fun hp5_lt =>
      cc_wp_fld64 (cc_ld_l hm5_p fun ha => cc_ld_l ha (cc_ld_hdr_only (by decide) h5.slice_oom))
      <| cc_jnz_eq_i (fun _ => ?_) (fun _ => hdone))
    (fun _ => hdone)
  have hp5_ref : p5.toNat ∈ arenaClauseRefs vs5.arena h5.arena_len.toNat :=
    h5_al.symm ▸ hp5_in.resolve_left (Nat.ne_of_lt (h5_al ▸ hp5_lt))
  have hwf := hc5'.har.refs_wf p5.toNat hp5_ref
  have hp5_32 := (conn_arena_lt32 hc5'.hbd hp5_lt).1
  have hp5_ar0 := cc_lt_of_add3_le0 hwf.1 hal_ar
  have hp5_ar2 := cc_ar_add2_lt hwf.1 hal_ar
  have hp5_2 := conn_bv64_add2 (cc_ar_add2_lt_al hwf.1)
    (Nat.le_of_lt (Nat.lt_of_le_of_lt hal_le (cc_two_lt_u64 hc5'.hbd.arena_cap_lt)))
  obtain ⟨hnext_gt, hnext_le⟩ := conn_arenaNext_gt hc5'.har hp5_ref
  let np := BitVec.setWidth 64 (BitVec.ofNat 32
    (arenaNextOff vs5.arena h5.arena_len.toNat (p5.setWidth 32).toNat))
  have hnxt_eq : np.toNat = arenaNextOff vs5.arena h5.arena_len.toNat p5.toNat := by
    dsimp only [np]; rw [hp5_32]
    exact conn_bv64_next_toNat (Nat.lt_of_le_of_lt (Nat.le_trans hnext_le hal_le)
      (cc_two_lt_u32 hc5'.hbd.arena_cap_lt))
  refine cc_wp_ld32 rfl
    (h5_ar ▸ cc_ld_l hm5_p fun ha => cc_ld_r ha fun hb => cc_ld_l hb fun hc =>
      cc_ld_l hc fun hd => cc_ld_l hd fun he => cc_ld_l he (cc_ld_arr32 hp5_ar0)) <|
    head_wp_add rfl rfl <|
    cc_wp_ld32 hp5_2
      (h5_ar ▸ cc_ld_l hm5_p fun ha => cc_ld_r ha fun hb => cc_ld_l hb fun hc =>
        cc_ld_l hc fun hd => cc_ld_l hd fun he => cc_ld_l he (cc_ld_arr32 hp5_ar2)) <|
    head_wp_trunc rfl (by decide) <| head_wp_call rfl <|
    hNextP (hp, p5.setWidth 32, ()) m5 _ X
      ⟨h5, vs5, connRestArrs connPruneArrs h5 vs5 R, by decide, connPruneArrs_nodup,
       hc5'.hbd.arena_cap_lt, hal_le, fun tag ht => hc5'.hlen tag (connPruneArrs_sub ht),
       hm5_pk, ?_⟩
  refine cc_wp_zext <|
    wp_join0 (fun mn => ∃ hn vsn, ConnInv F_cur h vs hp R hn vsn mn ∧ vsn.arena = vs5.arena)
      (fun _ mn ⟨hn, vsn, hcn, har_n⟩ => by
        dsimp only [Blocks.get]
        exact head_wp_jump rfl rfl <| ih5 np mn
          (by rw [hnxt_eq, ← h5_al]; exact cc_sub_lt hnext_gt hnext_le)
          ⟨hn, vsn, hcn, by rw [hnxt_eq, har_n, ← h5_al]; exact conn_arena_step hc5'.har hp5_ref⟩)
      fun _ hJs2 =>
      cc_clause_guard (fun hng _ hle5 => ?_) (head_wp_jump rfl rfl (hJs2 m5 ⟨h5, vs5, hc5', rfl⟩))
  have hhdr_ok : vs5.arena[p5.toNat]?.getD 0#32 &&& (524288#32 ||| 4194304#32) = 0#32 :=
    cc_getElem_eq vs5.arena hp5_ar0 ▸ hng
  have hsz_eq : (vs5.arena[p5.toNat + 2]'hp5_ar2).toNat =
      (vs5.arena[p5.toNat + 2]?.getD 0#32).toNat :=
    congrArg BitVec.toNat (cc_getElem_eq vs5.arena hp5_ar2)
  rw [← h5_ar, ← h5_tm, ← h5_ws1]
  refine conn_clause_elig_wp hc5'.hbd har_l htm_l hws1_l hc5'.har hp5_ref hhdr_ok hsz_eq hle5
    hm5_p _ fun keep k =>
    wp_join_state (ts := [i32]) (α := BitVec 32) (fun x => (x, ()))
      (fun _ m3' => ∃ h3 vs3, ConnInv F_cur h vs hp R h3 vs3 m3' ∧ vs3.arena = vs5.arena)
      (fun _ _ m3' hm3' => by dsimp only [Blocks.get]; exact head_wp_jump rfl rfl (hJs2 m3' hm3'))
      fun _ hJs3 => head_wp_jnz rfl
        (fun _ => wp_join_state (ts := [i32]) (α := BitVec 32) (fun x => (x, ()))
          (fun _ m4 => ∃ h4 vs4, ConnInv F_cur h vs hp R h4 vs4 m4 ∧ vs4.arena = vs5.arena)
          (fun _ k4 m4 hm4 => by
            dsimp only [Blocks.get]; exact head_wp_jump rfl rfl (hJs3 k4 m4 hm4))
          fun _ hJs4 => by
            rw [h5_ar]
            exact conn_push_loop_wp hPush hc5' hp5_ref hhdr_ok hsz_eq hle5 _
              fun h_out vs_out pk m_out hc_out => head_wp_jump rfl rfl <|
                hJs4 pk m_out ⟨h_out, vs_out, hc_out, hc_out.9.trans hc5'.9.symm⟩)
        (fun _ => head_wp_jump rfl rfl (hJs3 k m5 ⟨h5, vs5, hc5', rfl⟩))

private theorem conn_loop6_wp {Γ : Env} {Q : Post []} {X : XPost}
    {F_cur : List (List Nat)} {h h_in : FullHdr} {vs vs_in : ArrVals} {hp nlits : BitVec 64}
    {R : Mem 64 → Prop} {m_in : Mem 64}
    (hDeg : Γ.Has "kissat_factor_count_literal_degree" factorCountLitDegSpec)
    (hc6 : ConnInv F_cur h vs hp R h_in vs_in m_in)
    (hnl_eq : nlits.toNat = 2 * h_in.cur_vars.toNat) (cont : Expr Val Cont [])
    (hCont : ∀ (vs6' : ArrVals) (m6 : Mem 64),
      ConnInv F_cur h vs hp R h_in vs6' m6 → wp Γ Q X cont m6) :
    wp Γ Q X (connLoop6Ast hp nlits h_in.repr cont) m_in := by
  unfold connLoop6Ast
  have hrp_l0 : vs_in.repr.length = 2 * h_in.max_vars.toNat := hc6.hlen .repr (by decide)
  have hcv_le := hc6.hbd.cur_vars_le
  have hmv_lt := hc6.hbd.max_vars_lt
  have h2cv32 : 2 * h_in.cur_vars.toNat < 2 ^ 32 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hcv_le)
      (Nat.mul_lt_mul_of_pos_left hmv_lt (by decide : 0 < 2))) (by decide)
  have hc6_mem : (Eq (h_in.At hp) ⋆ (array (t := i32) h_in.watch_vec vs_in.watch_vec ⋆
      array (t := i32) h_in.repr vs_in.repr) ⋆ connRestArrs connDegArrs h_in vs_in R) m_in :=
    conn_degArrs_eq h_in vs_in ▸ hc6.carve connDegArrs (by decide) (by decide)
  refine wp_while_state1 (t := i64) (α := BitVec 64) (fun i => i)
    (fun i => 2 * h_in.cur_vars.toNat - i.toNat)
    (fun i mx => ∃ rp, rp.length = vs_in.repr.length ∧ i.toNat ≤ 2 * h_in.cur_vars.toNat ∧
      (Eq (h_in.At hp) ⋆ (array (t := i32) h_in.watch_vec vs_in.watch_vec ⋆
        array (t := i32) h_in.repr rp) ⋆ connRestArrs connDegArrs h_in vs_in R) mx)
    (fun _ hL => head_wp_jump rfl rfl <| hL 0#64 m_in ⟨vs_in.repr, rfl, Nat.zero_le _, hc6_mem⟩)
    (fun _ i mx ⟨rp, hrp_l, _, hmx⟩ ih => ?_)
  dsimp only [Blocks.get]
  refine cc_jnz_ult (fun hi_lt => ?_)
    (fun _ => hCont (vs_in.set .repr rp) mx
      (hc6.after_rp (by decide) (by decide) (by decide) hrp_l
        (conn_degArrs_eq h_in (vs_in.set .repr rp) |>.symm ▸ hmx)))
  rw [hnl_eq] at hi_lt
  have hi1 := conn_i_add1 hc6.hbd hi_lt
  have hi32 := cc_trunc32 (Nat.lt_trans hi_lt h2cv32)
  have hi_rp : i.toNat < rp.length := (hrp_l.trans hrp_l0).symm ▸ cc_2mul_lt_2mv hi_lt hcv_le
  have hmx_deg : (Eq (h_in.At hp) ⋆ ArrSet h_in factorCountDegArrs vs_in ⋆
      (array (t := i32) h_in.repr rp ⋆ connRestArrs connDegArrs h_in vs_in R)) mx :=
    conn_cntDegArrs_eq h_in vs_in |>.symm ▸ sep_sr (sep_mono (fun _ => sep_sl) hmx)
  have hst := cc_st_l hmx fun ha => cc_st_r ha fun hb =>
    cc_st_r hb (cc_st_arr32
      (BitVec.ofNat 32 (watchSize vs_in.watch_vec (i.setWidth 32).toNat)) hi_rp)
  exact head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_trunc rfl (by decide) <|
    head_wp_call rfl <| hDeg (hp, i.setWidth 32, ()) mx _ X
      ⟨h_in, vs_in, array (t := i32) h_in.repr rp ⋆ connRestArrs connDegArrs h_in vs_in R,
       hmv_lt, hcv_le, hi32.symm ▸ hi_lt, fun tag ht => hc6.hlen tag (by
         have : factorCountDegArrs ⊆ factorConnectArrs := by decide
         exact this ht), hmx_deg,
       ⟨cc_addr4_n rfl ▸ hst.1, head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
         ih (i + 1#64) _ (hi1.symm ▸ cc_sub_succ_lt hi_lt)
           ⟨_, List.length_set.trans hrp_l, hi1.symm ▸ Nat.succ_le_of_lt hi_lt,
            cc_addr4_n rfl ▸ hst.2⟩⟩⟩

/-! ## 7. Main Soundness Theorem (`kissat_factor_connect_clauses_wp`) -/

public theorem kissat_factor_connect_clauses_wp (Γ : Env)
    (hFlush : Γ.Has "kissat_factor_flush_large" factorFlushLargeSpec)
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    (hDeg : Γ.Has "kissat_factor_count_literal_degree" factorCountLitDegSpec) :
    ∀ a m Q X, factorConnectClausesSpec a m Q X →
      Func.wp Γ kissat_factor_connect_clauses_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F_cur, h, vs, R, hbd, hlen, hlev, hdm, har_inv, hmw, hv0, hm0, hQ⟩
  have hdw : DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk := by
    dsimp only [ModeWatchesInv] at hmw
    rwa [ite_eq_right_iff.mpr fun hd => absurd hd hdm] at hmw
  have hFlushArr := factorFlushLargeArr_of_spec factorConnectArrs hFlush
  show wp Γ Q X (@kissat_factor_connect_clauses_body Val Cont (hp, ())) m
  dsimp only [kissat_factor_connect_clauses_body]
  refine head_wp_call rfl <| hFlushArr (hp, ()) m _ X
    ⟨h, F_cur, vs, R, watchPushArrs_sub_connect, factorConnectArrs_nodup,
     factorHdrBounds_toWatch hbd, hlen, denseWatchesInv_to_binFlush hdw, hm0, ?_⟩
  dsimp only
  intro wvec1 wstk1 ws1 wlen1 wu1 m1 hwbd1 hlen1 hinv1 hm1
  have hc1 := ConnInv.of_flush hbd har_inv hv0 hwbd1 hlen1 hinv1 hm1
  obtain ⟨hnl_eq, _⟩ := conn_cur_vars_shl1 hc1.hbd
  let h1 := factorFlushHdr h wlen1 wu1
  let vs1 := ((vs.set .watch_vec wvec1).set .watch_stk wstk1).set .wsort ws1
  let ldH {off : Nat} {val : BitVec 64} (hoff : off + 8 ≤ 1152)
      (hsl : (h1.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt) :=
    cc_ld_l hm1 fun ha => cc_ld_l ha (cc_ld_hdr_only hoff hsl)
  refine cc_wp_fld64 (ldH (by decide) h1.slice_cur_vars) <|
    head_wp_sext rfl (by decide) <| head_wp_shl_imm (c := 1) rfl (by decide) <|
    cc_wp_fld64 (ldH (by decide) h1.slice_tarjan_mark) <|
    cc_wp_fld64 (ldH (by decide) h1.slice_work_stk1) <|
    cc_wp_fld64 (ldH (by decide) h1.slice_work_stk2) <|
    cc_wp_fld64 (ldH (by decide) h1.slice_watch_vec) <|
    cc_wp_fld64 (ldH (by decide) h1.slice_watch_stk) <|
    cc_wp_fld64 (ldH (by decide) h1.slice_arena) <|
    cc_wp_fld64 (ldH (by decide) h1.slice_flags) <|
    cc_wp_fld64 (ldH (by decide) h1.slice_repr) ?_
  have hc1_mem :=
    connZeroArrs_eq h1 vs1 ▸ hc1.carve connZeroArrs connZeroArrs_sub connZeroArrs_nodup
  refine conn_loop1_wp hc1.hbd hnl_eq (hc1.hlen .tarjan_mark (by decide))
    (hc1.hlen .work_stk1 (by decide)) hc1_mem fun tm' ws1' m1' htm_l hws1_l hm1' => ?_
  let vs2 := (vs1.set .tarjan_mark tm').set .work_stk1 ws1'
  have hc2 := hc1.after_tm_ws1 htm_l hws1_l ((connZeroArrs_eq h1 vs2).symm ▸ hm1')
  have hc2_mem := connBinArrs_eq h1 vs2 ▸ hc2.carve connBinArrs connBinArrs_sub connBinArrs_nodup
  show wp Γ Q X (connLoop2Ast (h1.cur_vars <<< 1#64) h1.tarjan_mark h1.watch_vec h1.watch_stk
    h1.flags fun i2_end => connLoop3Ast hp h1.arena h1.work_stk1 fun p =>
      connLoop4Ast hp (h1.cur_vars <<< 1#64) h1.arena h1.work_stk1 h1.work_stk2 h1.tarjan_mark
        i2_end p.fst p.snd.fst fun _ =>
          connLoop5Ast hp h1.arena h1.work_stk1 h1.tarjan_mark
            (connLoop6Ast hp (h1.cur_vars <<< 1#64) h1.repr (.ret ()))) m1'
  refine conn_loop2_wp hc2 hnl_eq hc2_mem fun i2_end tm2 m2 htm2_l hm2 => ?_
  have hc3 := hc2.after_tm connBinArrs_sub connBinArrs_nodup (by decide) htm2_l
    ((connBinArrs_eq h1 (vs2.set .tarjan_mark tm2)).symm ▸ hm2)
  have hc3_carve := hc3.carve connCandsArrs connCandsArrs_sub connCandsArrs_nodup
  refine conn_loop3_wp hNext hc3 hc3_carve _ fun cands p3 ws1_c m3 hws1c_l _ hm3_pk => ?_
  have hc4 := hc3.after_ws1 connCandsArrs_sub connCandsArrs_nodup (by decide) hws1c_l hm3_pk
  refine conn_loop4_wp hNext hc4 hnl_eq _ fun vs4' _ m4 hc4' => ?_
  refine conn_loop5_wp hNext hPush hc4' _ fun h5' vs5' m5' hc5' => ?_
  rcases hc5'.1 with ⟨_, _, _, h5eq⟩
  have hnl5 : (h1.cur_vars <<< 1#64).toNat = 2 * h5'.cur_vars.toNat := by
    rw [hnl_eq, h5eq]; rfl
  have hrp5 : h5'.repr = h1.repr := by rw [h5eq]; rfl
  rw [← hrp5]
  exact conn_loop6_wp hDeg hc5' hnl5 _ fun _ _ hc6' => head_wp_ret rfl (hc6'.to_Q hQ)

end LeanQbe.T.Examples.Kissat.Proofs.Factor
