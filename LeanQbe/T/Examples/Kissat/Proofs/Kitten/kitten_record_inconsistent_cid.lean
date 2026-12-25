/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Kitten
public import LeanQbe.T.Examples.Kissat.Spec.Kitten
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Ptrs
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K2Analyze
import LeanQbe.T.Examples.Kissat.Proofs.Lib.KissatBvKit
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.MemLemmas

/-!
# WP Proof of `kitten_record_inconsistent_cid`

Proves `Func.wp Γ kitten_record_inconsistent_cid_body` against `kittenRecordInconsistentCidSpec`
using direct `O(1)` `FC.Head` combinators.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Kitten

open Std.ExtHashMap
open LeanQbe.T FC.Head
open LeanQbe.T.Examples.Kissat.Src.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Kitten

/-! ## 1. Pure `Nat`/`BitVec`, Separation & `FC.Head` Micro-Kit -/

private theorem kric_z64_eq (x : BitVec 32) : BitVec.ofNat 64 x.toNat = x.setWidth 64 :=
  BitVec.eq_of_toNat_eq <| by
    have hx : x.toNat < 2 ^ 64 := Nat.lt_trans x.isLt (by decide)
    rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hx]

private theorem kric_addr4 (b : BitVec 64) {x : BitVec 32} {i : Nat} (hi : x.toNat = i) :
    b + x.setWidth 64 * 4#64 = b + BitVec.ofNat 64 (i32.bytes * i) := by
  subst hi; congr 1; rw [← kric_z64_eq]
  change BitVec.ofNat 64 x.toNat * 4#64 = BitVec.ofNat 64 (4 * x.toNat)
  rw [BitVec.ofNat_mul, BitVec.mul_comm]

private theorem kric_add32 {a b : BitVec 32} (h : a.toNat + b.toNat < 2 ^ 32) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

private theorem kric_add1 {x : BitVec 32} {n : Nat} (hx : x.toNat < n) (hn : n < 2 ^ 32) :
    (x + 1#32).toNat = x.toNat + 1 :=
  kric_add32 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hx) hn)

private theorem kric_sub_lt {i n : Nat} (hi : i < n) : n - (i + 1) < n - i :=
  Nat.sub_lt_sub_left hi (Nat.lt_succ_self _)

private theorem kric_hdr_lt25 (ks : KittenState) {i : Nat} (hi : i < 25) :
    i < (kittenHdrWords ks).length :=
  Nat.lt_of_lt_of_le hi (by rw [kittenHdrWords, List.length_append]; exact Nat.le_add_right 25 _)

private def KricBox (E : KittenSub) (kPtr : BitVec 64) (ks : KittenState)
    (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  K2AnalyzeMem E kPtr ks R m

private theorem kric_ld_l {P Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (h : (P ⋆ Q) m) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  let ⟨_, hp, hm⟩ := sep_extract_eq2 h; loadVal_frame hm (hl hp)

private theorem kric_ld_r {P Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (h : (P ⋆ Q) m) (hl : ∀ {m1}, Q m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  kric_ld_l (sep_comm P Q ▸ h) hl

private theorem kric_ld_r4 {A B C D E : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    {m : Mem 64} (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ E)))) m)
    (hl : ∀ {m1}, E m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  kric_ld_r h fun h => kric_ld_r h fun h => kric_ld_r h fun h => kric_ld_r h hl

private theorem kric_st_l {P P' Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (h : (P ⋆ Q) m) (hs : ∀ {m1}, P m1 → storeOk m1 t a ∧ P' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P' ⋆ Q) (storeMem m t a v) :=
  let ⟨_, hp, hm⟩ := sep_extract_eq2 h; let ⟨hok, hp'⟩ := hs hp
  ⟨storeOk_frame hm hok, sep_eq_subst hp' (storeMem_frame hm hok v)⟩

private theorem kric_st_r {P Q Q' : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (h : (P ⋆ Q) m) (hs : ∀ {m1}, Q m1 → storeOk m1 t a ∧ Q' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P ⋆ Q') (storeMem m t a v) :=
  let ⟨hok, h'⟩ := kric_st_l (sep_comm P Q ▸ h) hs; ⟨hok, sep_comm Q' P ▸ h'⟩

private theorem kric_st_r4 {A B C D E E' : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    {m : Mem 64} (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ E)))) m)
    (hs : ∀ {m1}, E m1 → storeOk m1 t a ∧ E' (storeMem m1 t a v)) :
    storeOk m t a ∧ (A ⋆ (B ⋆ (C ⋆ (D ⋆ E')))) (storeMem m t a v) :=
  kric_st_r h fun h => kric_st_r h fun h => kric_st_r h fun h => kric_st_r h hs

private theorem kric_ld_hdr {E kPtr ks R m} {i : Nat}
    (hi : i < (kittenHdrWords ks).length) (hm : KricBox E kPtr ks R m) :
    loadVal m i32 (kPtr + BitVec.ofNat 64 (i32.bytes * i)) = some ((kittenHdrWords ks)[i]'hi) :=
  loadVal_array (by decide) hi hm

private theorem kric_st_hdr_alen {E kPtr ks R m} (v : BitVec 32) (hm : KricBox E kPtr ks R m) :
    storeOk m i32 (kPtr + BitVec.ofNat 64 (i32.bytes * 13)) ∧
    KricBox E kPtr { ks with alen := v } R
      (storeMem m i32 (kPtr + BitVec.ofNat 64 (i32.bytes * 13)) v) := by
  change K2AnalyzeMem _ _ _ _ _ at hm
  obtain ⟨hs1, hs2⟩ :=
    store_array (t := i32) v (by decide) (kric_hdr_lt25 ks (i := 13) (by decide)) hm
  cases ks; exact ⟨hs1, hs2⟩

private theorem kric_st_hdr_nc {E kPtr ks R m} (v : BitVec 32) (hm : KricBox E kPtr ks R m) :
    storeOk m i32 (kPtr + BitVec.ofNat 64 (i32.bytes * 1)) ∧
    KricBox E kPtr { ks with nc := v } R
      (storeMem m i32 (kPtr + BitVec.ofNat 64 (i32.bytes * 1)) v) := by
  change K2AnalyzeMem _ _ _ _ _ at hm
  obtain ⟨hs1, hs2⟩ :=
    store_array (t := i32) v (by decide) (kric_hdr_lt25 ks (i := 1) (by decide)) hm
  cases ks; exact ⟨hs1, hs2⟩

private theorem kric_st_hdr_ticks {E kPtr ks R m} (v : BitVec 32) (hm : KricBox E kPtr ks R m) :
    storeOk m i32 (kPtr + BitVec.ofNat 64 (i32.bytes * 11)) ∧
    KricBox E kPtr { ks with ticks := v } R
      (storeMem m i32 (kPtr + BitVec.ofNat 64 (i32.bytes * 11)) v) := by
  change K2AnalyzeMem _ _ _ _ _ at hm
  obtain ⟨hs1, hs2⟩ :=
    store_array (t := i32) v (by decide) (kric_hdr_lt25 ks (i := 11) (by decide)) hm
  cases ks; exact ⟨hs1, hs2⟩

private theorem kric_ld_lvl {E kPtr ks R m} {i : Nat}
    (hi : i < ks.lvlArr.length) (hm : KricBox E kPtr ks R m) :
    loadVal m i32 (kPtr + BitVec.ofNat 64 (4 * E.oLvl) + BitVec.ofNat 64 (i32.bytes * i)) =
      some (ks.lvlArr[i]'hi) :=
  kric_ld_r hm fun h => loadVal_array (by decide) hi h

private theorem kric_ld_rsn {E kPtr ks R m} {i : Nat}
    (hi : i < ks.rsn.length) (hm : KricBox E kPtr ks R m) :
    loadVal m i32 (kPtr + BitVec.ofNat 64 (4 * E.oRsn) + BitVec.ofNat 64 (i32.bytes * i)) =
      some (ks.rsn[i]'hi) :=
  kric_ld_r hm fun h => kric_ld_r h fun h => loadVal_array (by decide) hi h

private theorem kric_ld_flags {E kPtr ks R m} {i : Nat}
    (hi : i < ks.flags.length) (hm : KricBox E kPtr ks R m) :
    loadVal m i32 (kPtr + BitVec.ofNat 64 (4 * E.oFlags) + BitVec.ofNat 64 (i32.bytes * i)) =
      some (ks.flags[i]'hi) :=
  kric_ld_r4 hm fun h => loadVal_array (by decide) hi h

private theorem kric_st_flags {E kPtr ks R m} {i : Nat} (v : BitVec 32)
    (hi : i < ks.flags.length) (hm : KricBox E kPtr ks R m) :
    storeOk m i32 (kPtr + BitVec.ofNat 64 (4 * E.oFlags) + BitVec.ofNat 64 (i32.bytes * i)) ∧
    KricBox E kPtr { ks with flags := ks.flags.set i v } R
      (storeMem m i32
        (kPtr + BitVec.ofNat 64 (4 * E.oFlags) + BitVec.ofNat 64 (i32.bytes * i)) v) :=
  kric_st_r4 hm fun h => store_array (t := i32) v (by decide) hi h

private theorem kric_ld_ana {E kPtr ks R m} {i : Nat}
    (hi : i < ks.ana.length) (hm : KricBox E kPtr ks R m) :
    loadVal m i32 (kPtr + BitVec.ofNat 64 (4 * E.oAna) + BitVec.ofNat 64 (i32.bytes * i)) =
      some (ks.ana[i]'hi) :=
  kric_ld_r4 hm fun h => kric_ld_r h fun h => loadVal_array (by decide) hi h

private theorem kric_st_ana {E kPtr ks R m} {i : Nat} (v : BitVec 32)
    (hi : i < ks.ana.length) (hm : KricBox E kPtr ks R m) :
    storeOk m i32 (kPtr + BitVec.ofNat 64 (4 * E.oAna) + BitVec.ofNat 64 (i32.bytes * i)) ∧
    KricBox E kPtr { ks with ana := ks.ana.set i v } R
      (storeMem m i32 (kPtr + BitVec.ofNat 64 (4 * E.oAna) + BitVec.ofNat 64 (i32.bytes * i)) v) :=
  kric_st_r4 hm fun h => kric_st_r h fun h => store_array (t := i32) v (by decide) hi h

private theorem kric_ld_clOff {E kPtr ks R m} {i : Nat}
    (hi : i < ks.clOff.length) (hm : KricBox E kPtr ks R m) :
    loadVal m i32 (kPtr + BitVec.ofNat 64 (4 * E.oClOff) + BitVec.ofNat 64 (i32.bytes * i)) =
      some (ks.clOff[i]'hi) :=
  kric_ld_r4 hm fun h => kric_ld_r h fun h => kric_ld_r h fun h => kric_ld_r h fun h =>
    loadVal_array (by decide) hi h

private theorem kric_st_clOff {E kPtr ks R m} {i : Nat} (v : BitVec 32)
    (hi : i < ks.clOff.length) (hm : KricBox E kPtr ks R m) :
    storeOk m i32 (kPtr + BitVec.ofNat 64 (4 * E.oClOff) + BitVec.ofNat 64 (i32.bytes * i)) ∧
    KricBox E kPtr { ks with clOff := ks.clOff.set i v } R
      (storeMem m i32 (kPtr + BitVec.ofNat 64 (4 * E.oClOff) + BitVec.ofNat 64 (i32.bytes * i))
        v) :=
  kric_st_r4 hm fun h => kric_st_r h fun h => kric_st_r h fun h => kric_st_r h fun h =>
    store_array (t := i32) v (by decide) hi h

private theorem kric_ld_clSz {E kPtr ks R m} {i : Nat}
    (hi : i < ks.clSz.length) (hm : KricBox E kPtr ks R m) :
    loadVal m i32 (kPtr + BitVec.ofNat 64 (4 * E.oClSz) + BitVec.ofNat 64 (i32.bytes * i)) =
      some (ks.clSz[i]'hi) :=
  kric_ld_r4 hm fun h => kric_ld_r4 h fun h => loadVal_array (by decide) hi h

private theorem kric_st_clSz {E kPtr ks R m} {i : Nat} (v : BitVec 32)
    (hi : i < ks.clSz.length) (hm : KricBox E kPtr ks R m) :
    storeOk m i32 (kPtr + BitVec.ofNat 64 (4 * E.oClSz) + BitVec.ofNat 64 (i32.bytes * i)) ∧
    KricBox E kPtr { ks with clSz := ks.clSz.set i v } R
      (storeMem m i32 (kPtr + BitVec.ofNat 64 (4 * E.oClSz) + BitVec.ofNat 64 (i32.bytes * i))
        v) :=
  kric_st_r4 hm fun h => kric_st_r4 h fun h => store_array (t := i32) v (by decide) hi h

private theorem kric_ld_arena {E kPtr ks R m} {i : Nat}
    (hi : i < ks.arena.length) (hm : KricBox E kPtr ks R m) :
    loadVal m i32 (kPtr + BitVec.ofNat 64 (4 * E.oArena) + BitVec.ofNat 64 (i32.bytes * i)) =
      some (ks.arena[i]'hi) :=
  kric_ld_r4 hm fun h => kric_ld_r4 h fun h => kric_ld_r h fun h => loadVal_array (by decide) hi h

private theorem kric_st_arena {E kPtr ks R m} {i : Nat} (v : BitVec 32)
    (hi : i < ks.arena.length) (hm : KricBox E kPtr ks R m) :
    storeOk m i32 (kPtr + BitVec.ofNat 64 (4 * E.oArena) + BitVec.ofNat 64 (i32.bytes * i)) ∧
    KricBox E kPtr { ks with arena := ks.arena.set i v } R
      (storeMem m i32 (kPtr + BitVec.ofNat 64 (4 * E.oArena) + BitVec.ofNat 64 (i32.bytes * i))
        v) :=
  kric_st_r4 hm fun h => kric_st_r4 h fun h => kric_st_r h fun h =>
    store_array (t := i32) v (by decide) hi h

section HeadComb
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}

private theorem kric_wp_ptr32 {base : BitVec 64} {idx : Arg Val i32} {i : Nat}
    {k : K1 rs i64} (hi : idx.val.toNat = i)
    (hk : wp Γ Q X (k (base + BitVec.ofNat 64 (i32.bytes * i), ())) m) :
    wp Γ Q X (.let_ ⟨.zext 32 64, (idx, ())⟩ fun p1 =>
      .let_ ⟨.mul i64, (.var p1.1, .imm 4, ())⟩ fun p2 =>
      .let_ ⟨.add i64, (.var base, .var p2.1, ())⟩ k) m :=
  head_wp_zext (va := idx.val) rfl (by decide) <|
    head_wp_mul (va := idx.val.setWidth 64) (vb := 4#64) rfl rfl <|
    head_wp_add (va := base) (vb := idx.val.setWidth 64 * 4#64) rfl rfl <| by
      rw [kric_addr4 base hi]; exact hk

private theorem kric_wp_ld32 {base : BitVec 64} {idx : Arg Val i32} {i : Nat} {v : BitVec 32}
    {k : Val i32 → Expr Val Cont rs}
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * i)) = some v)
    (hi : idx.val.toNat = i) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ ⟨.zext 32 64, (idx, ())⟩ fun p1 =>
      .let_ ⟨.mul i64, (.var p1.1, .imm 4, ())⟩ fun p2 =>
      .let_ ⟨.add i64, (.var base, .var p2.1, ())⟩ fun p3 => .load i32 (.var p3.1) k) m :=
  head_wp_zext (va := idx.val) rfl (by decide) <|
    head_wp_mul (va := idx.val.setWidth 64) (vb := 4#64) rfl rfl <|
    head_wp_add (va := base) (vb := idx.val.setWidth 64 * 4#64) rfl rfl <|
    head_wp_load (kric_addr4 base hi) hl hk

private theorem kric_wp_st32 {base : BitVec 64} {idx val : Arg Val i32} {i : Nat} {vv : BitVec 32}
    {P : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hs : storeOk m i32 (base + BitVec.ofNat 64 (i32.bytes * i)) ∧
      P (storeMem m i32 (base + BitVec.ofNat 64 (i32.bytes * i)) vv))
    (hi : idx.val.toNat = i) (hv : val.val = vv) (hk : ∀ m', P m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ ⟨.zext 32 64, (idx, ())⟩ fun p1 =>
      .let_ ⟨.mul i64, (.var p1.1, .imm 4, ())⟩ fun p2 =>
      .let_ ⟨.add i64, (.var base, .var p2.1, ())⟩ fun p3 =>
      .store (t := i32) val (.var p3.1) k) m :=
  head_wp_zext (va := idx.val) rfl (by decide) <|
    head_wp_mul (va := idx.val.setWidth 64) (vb := 4#64) rfl rfl <|
    head_wp_add (va := base) (vb := idx.val.setWidth 64 * 4#64) rfl rfl <|
    ⟨kric_addr4 base hi ▸ hs.1, hk _ (hv ▸ kric_addr4 base hi ▸ hs.2)⟩

private theorem kric_wp_st {addr : BitVec 64} {val : Arg Val i32} {vv : BitVec 32}
    {P : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hs : storeOk m i32 addr ∧ P (storeMem m i32 addr vv))
    (hv : val.val = vv) (hk : ∀ m', P m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i32) val (.var addr) k) m :=
  ⟨hs.1, hk _ (hv ▸ hs.2)⟩

private theorem kric_jnz_ult {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont rs} (ha : a.val = va) (hb : b.val = vb)
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ult ha hb <| head_wp_jnz rfl (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))

private theorem kric_jnz_ugt {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont rs} (ha : a.val = va) (hb : b.val = vb)
    (hT : vb.toNat < va.toNat → wp Γ Q X e₁ m) (hF : va.toNat ≤ vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ugt ha hb <| head_wp_jnz rfl (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))

private theorem kric_jnz_uge {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont rs} (ha : a.val = va) (hb : b.val = vb)
    (hT : vb.toNat ≤ va.toNat → wp Γ Q X e₁ m) (hF : va.toNat < vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_uge ha hb <| head_wp_jnz rfl (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (Nat.lt_of_not_le (of_decide_eq_false hf)))

private theorem kric_jnz_eq {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont rs} (ha : a.val = va) (hb : b.val = vb)
    (hT : va = vb → wp Γ Q X e₁ m) (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_eq ha hb <| head_wp_jnz rfl (fun ht => hT (beq_iff_eq.mp ht))
    (fun hf => hF (beq_eq_false_iff_ne.mp hf))

private theorem kric_jnz_ne {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont rs} (ha : a.val = va) (hb : b.val = vb)
    (hT : va ≠ vb → wp Γ Q X e₁ m) (hF : va = vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ne ha hb <| head_wp_jnz rfl (fun ht => hT (bne_iff_ne.mp ht))
    (fun hf => hF (bne_eq_false_iff_eq.mp hf))

end HeadComb

/-! ## 2. Pure Soundness, Push & Learned-Empty-Clause Preservation Lemmas -/

private theorem kric_confl_unsat {E : KittenSub} {P : (Nat → Bool) → Prop} {ks : KittenState}
    {confl : BitVec 32} (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    (hlvl0 : ks.lvl = 0#32) (hconfl_lt : confl.toNat < ks.nc.toNat)
    (hfals : ∀ l ∈ kittenClauseLits ks confl.toNat, ks.vals[l]? = some 2#8) :
    ∀ β, ¬ P β := by
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hwf := hcl.cl_wf confl.toNat hconfl_lt
  refine kittenSemEntails_unsat_of_falsified hwf.2.2.1 fun l hl => ?_
  have hl_lt := hwf.2.1 l hl
  have hlv : ks.vals[l]? = some 2#8 := hfals l hl
  have hnz : ks.vals[l]?.getD 0#8 ≠ 0#8 := by rw [hlv]; decide
  obtain ⟨j, hj_lt, hj_var⟩ := (hinv.assign.vals_nz_iff_trl l hl_lt).mp hnz
  have hj_le := hinv.assign.trl_lvl_le (l / 2) (Nat.div_lt_of_lt_mul hl_lt)
  rw [hlvl0] at hj_le
  have hj_lvl0 : ks.lvlArr[(ks.trl[j]?.getD 0#32).toNat / 2]?.getD 0#32 = 0#32 := by
    rw [hj_var]; apply BitVec.eq_of_toNat_eq; exact Nat.le_zero.mp hj_le
  obtain ⟨ht1, _, hent⟩ := hinv.assign.lvl0_ok j hj_lt hj_lvl0
  let t := (ks.trl[j]?.getD 0#32).toNat
  have hne : l ≠ t := by intro h; rw [h, ht1] at hlv; cases hlv
  have hlt_eq : t = l ^^^ 1 := by
    have hl_dm := (Nat.div_add_mod l 2).symm
    have ht_dm := (Nat.div_add_mod t 2).symm
    have hq : t / 2 = l / 2 := hj_var
    rcases k1_nat_xor1_cases l with ⟨hl0, hx⟩ | ⟨hl1, hx⟩
    · rcases Nat.mod_two_eq_zero_or_one t with ht0 | ht1m
      · exact absurd (by rw [hl_dm, ht_dm, hl0, ht0, hq]) hne
      · rw [hx, ht_dm, hq, ht1m]; rw [hl0, Nat.add_zero] at hl_dm; rw [← hl_dm]
    · rcases Nat.mod_two_eq_zero_or_one t with ht0 | ht1m
      · rw [hx, ht_dm, hq, ht0, Nat.add_zero]
        rw [hl1] at hl_dm
        exact Nat.eq_sub_of_add_eq hl_dm.symm
      · exact absurd (by rw [hl_dm, ht_dm, hl1, ht1m, hq]) hne
  rwa [← hlt_eq]

private theorem kric_rsn_bound {E : KittenSub} {P : (Nat → Bool) → Prop} {ks : KittenState}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    {v : Nat} (hv : v < ks.nv.toNat) :
    ks.rsn[v]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∨
      (ks.rsn[v]?.getD 0xFFFFFFFF#32).toNat < ks.nc.toNat := by
  have hsh := kittenInv_shapes_at hE hinv hmv
  have hnv := (kittenInv_clauses_at hE hinv hmv).nv_le
  have hr_len : v < ks.rsn.length := hsh.rsn_len ▸ Nat.lt_of_lt_of_le hv hnv
  by_cases hz : ks.vals[2 * v]?.getD 0#8 = 0#8
  · left
    have h0 := (hinv.assign.unass_lvl_zero v hv hz).2
    rw [List.getElem?_eq_getElem hr_len, Option.getD_some] at h0 ⊢
    exact h0
  · obtain ⟨i, hi_lt, hiv⟩ := (hinv.assign.vals_nz_iff_trl (2 * v)
      (Nat.mul_lt_mul_of_pos_left hv (by decide))).mp hz
    have hi_r := hinv.reasons i hi_lt
    have hv_eq : (ks.trl[i]?.getD 0#32).toNat / 2 = v :=
      hiv.trans (Nat.mul_div_cancel_left v (by decide))
    dsimp only at hi_r
    rw [hv_eq] at hi_r
    rcases hi_r with hneg | ⟨hlt, _⟩
    · exact Or.inl hneg
    · exact Or.inr hlt

private theorem kric_ana_push_preserves {nv effV : Nat} {v_bv nana : BitVec 32}
    {fls ana : List (BitVec 32)}
    (hnv : nv ≤ effV) (heff : effV ≤ 8192)
    (hfl_len : fls.length = effV) (hana_len : ana.length = effV)
    (hv_lt : v_bv.toNat < nv) (hfl0 : (fls[v_bv.toNat]?.getD 0#32 &&& 2#32) = 0#32)
    (hna_le : nana.toNat ≤ effV)
    (hseen : ∀ w < nv, ((fls[w]?.getD 0#32 &&& 2#32) ≠ 0#32) ↔
      ∃ i < nana.toNat, (ana[i]?.getD 0#32).toNat = w)
    (hana_lt : ∀ i < nana.toNat, (ana[i]?.getD 0#32).toNat < nv)
    (hnd : ((ana.take nana.toNat).map BitVec.toNat).Nodup) :
    let fls' := fls.set v_bv.toNat (fls[v_bv.toNat]?.getD 0#32 ||| 2#32)
    let ana' := ana.set nana.toNat v_bv
    nana.toNat < effV ∧ (nana + 1#32).toNat = nana.toNat + 1 ∧ (nana + 1#32).toNat ≤ effV ∧
    fls'.length = effV ∧ ana'.length = effV ∧
    (∀ w < nv, ((fls'[w]?.getD 0#32 &&& 2#32) ≠ 0#32) ↔
      ∃ i < (nana + 1#32).toNat, (ana'[i]?.getD 0#32).toNat = w) ∧
    (∀ i < (nana + 1#32).toNat, (ana'[i]?.getD 0#32).toNat < nv) ∧
    ((ana'.take (nana + 1#32).toNat).map BitVec.toNat).Nodup ∧
    (∀ w, nv ≤ w → w < effV → fls'[w]? = fls[w]?) := by
  intro fls' ana'
  have hnot_mem : v_bv.toNat ∉ (ana.take nana.toNat).map BitVec.toNat := by
    intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨x, hx, hxv⟩ := hmem
    obtain ⟨i, hi_len, rfl⟩ := List.getElem_of_mem hx
    rw [List.length_take] at hi_len
    have hi_na : i < nana.toNat := Nat.lt_of_lt_of_le hi_len (Nat.min_le_left _ _)
    have hi_an : i < ana.length := hana_len ▸ Nat.lt_of_lt_of_le hi_na hna_le
    have hget : (ana[i]?.getD 0#32).toNat = v_bv.toNat := by
      rw [List.getElem_take] at hxv
      rw [List.getElem?_eq_getElem hi_an, Option.getD_some, hxv]
    exact (hseen v_bv.toNat hv_lt).mpr ⟨i, hi_na, hget⟩ hfl0
  have hsub_len : (v_bv.toNat :: (ana.take nana.toNat).map BitVec.toNat).length ≤ nv := by
    refine Lib.KissatBvKit.list_nodup_subset_length (List.nodup_cons.mpr ⟨hnot_mem, hnd⟩) fun x hx
      => ?_
    rcases List.mem_cons.mp hx with rfl | hx_tl
    · exact hv_lt
    · rw [List.mem_map] at hx_tl
      obtain ⟨y, hy, rfl⟩ := hx_tl
      obtain ⟨i, hi_len, rfl⟩ := List.getElem_of_mem hy
      rw [List.length_take] at hi_len
      have hi_na : i < nana.toNat := Nat.lt_of_lt_of_le hi_len (Nat.min_le_left _ _)
      have hi_an : i < ana.length := hana_len ▸ Nat.lt_of_lt_of_le hi_na hna_le
      have h1 := hana_lt i hi_na
      rw [List.getElem_take]
      rwa [List.getElem?_eq_getElem hi_an, Option.getD_some] at h1
  have hna_lt_nv : nana.toNat < nv := by
    simp only [List.length_cons, List.length_map, List.length_take, hana_len,
      Nat.min_eq_left hna_le] at hsub_len
    exact hsub_len
  have hna_lt_eff : nana.toNat < effV := Nat.lt_of_lt_of_le hna_lt_nv hnv
  have hna_an : nana.toNat < ana.length := hana_len ▸ hna_lt_eff
  have hna1 : (nana + 1#32).toNat = nana.toNat + 1 :=
    kric_add1 hna_lt_eff (Nat.lt_of_le_of_lt heff (by decide))
  have hv_l : v_bv.toNat < fls.length := hfl_len ▸ Nat.lt_of_lt_of_le hv_lt hnv
  have hfls_v : (fls'[v_bv.toNat]?.getD 0#32 &&& 2#32) ≠ 0#32 := by
    simp only [fls', List.getElem?_set_self hv_l, Option.getD_some]
    intro hc
    have h2 : ((fls[v_bv.toNat]?.getD 0#32 ||| 2#32) &&& 2#32) = 2#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i _
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
      cases (2#32 : BitVec 32).getLsbD i <;> simp only [Bool.or_true, Bool.or_false,
        Bool.and_true, Bool.and_false]
    rw [h2] at hc; exact absurd hc (by decide)
  have htake1 : ana'.take (nana.toNat + 1) = ana.take nana.toNat ++ [v_bv] := by
    apply List.ext_getElem
    · simp only [ana', List.length_take, List.length_set, List.length_append, List.length_singleton,
        hana_len, Nat.min_eq_left hna_lt_eff, Nat.min_eq_left hna_le]
    · intro i hi1 _
      rw [List.length_take, List.length_set, hana_len, Nat.min_eq_left hna_lt_eff] at hi1
      simp only [ana', List.getElem_take]
      by_cases hil : i < nana.toNat
      · rw [List.getElem_set_ne (Nat.ne_of_gt hil),
          List.getElem_append_left
            (by rw [List.length_take, hana_len, Nat.min_eq_left hna_le]; exact hil),
          List.getElem_take]
      · have hie : i = nana.toNat :=
          Nat.le_antisymm (Nat.le_of_lt_succ hi1) (Nat.le_of_not_lt hil)
        subst hie
        rw [List.getElem_set_self (by rw [List.length_set]; exact hna_an),
          List.getElem_append_right (by
            rw [List.length_take, hana_len, Nat.min_eq_left hna_le]; exact Nat.le_refl _)]
        simp only [List.length_take, hana_len, Nat.min_eq_left hna_le, Nat.sub_self,
          List.getElem_cons_zero]
  refine ⟨hna_lt_eff, hna1, hna1 ▸ hna_lt_eff, List.length_set.trans hfl_len,
    List.length_set.trans hana_len, ?_, ?_, ?_, ?_⟩
  · intro w hw; rw [hna1]
    constructor
    · intro hne
      by_cases hvw : w = v_bv.toNat
      · refine ⟨nana.toNat, Nat.lt_succ_self _, ?_⟩
        rw [List.getElem?_set_self hna_an, Option.getD_some]; exact hvw.symm
      · have hw_old : (fls[w]?.getD 0#32 &&& 2#32) ≠ 0#32 := by
          dsimp only [fls'] at hne; rw [List.getElem?_set_ne (Ne.symm hvw)] at hne; exact hne
        obtain ⟨i, hi, hie⟩ := (hseen w hw).mp hw_old
        refine ⟨i, Nat.lt_succ_of_lt hi, ?_⟩
        rw [List.getElem?_set_ne (Nat.ne_of_gt hi)]; exact hie
    · rintro ⟨i, hi, hie⟩
      by_cases hin : i = nana.toNat
      · subst hin
        rw [List.getElem?_set_self hna_an, Option.getD_some] at hie
        rw [← hie]; exact hfls_v
      · rw [List.getElem?_set_ne (Ne.symm hin)] at hie
        have hi_lt : i < nana.toNat := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) hin
        have hw_old : (fls[w]?.getD 0#32 &&& 2#32) ≠ 0#32 := (hseen w hw).mpr ⟨i, hi_lt, hie⟩
        by_cases hvw : w = v_bv.toNat
        · subst hvw; exact hfls_v
        · dsimp only [fls']; rw [List.getElem?_set_ne (Ne.symm hvw)]; exact hw_old
  · intro i hi; rw [hna1] at hi
    by_cases hin : i = nana.toNat
    · subst hin; rw [List.getElem?_set_self hna_an, Option.getD_some]; exact hv_lt
    · rw [List.getElem?_set_ne (Ne.symm hin)]
      exact hana_lt i (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) hin)
  · rw [hna1, htake1, List.map_append, List.map_singleton, List.nodup_append]
    refine ⟨hnd, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, fun x hx y hy hxy => ?_⟩
    simp only [List.mem_singleton] at hy; subst hy; subst hxy
    exact hnot_mem hx
  · intro w hw _; exact List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hv_lt hw))

private theorem kric_csz_bits (enc_na : BitVec 32) (henc_16 : enc_na.toNat ≤ 65535) :
    let cszVal : BitVec 32 := (0#32 ||| 16384#32) ||| (enc_na <<< 16#32)
    (cszVal &&& 0x3FFF#32) = 0#32 ∧ (cszVal &&& 0x8000#32) = 0#32 ∧
      (cszVal >>> 16).toNat = enc_na.toNat := by
  intro cszVal
  have hsh_eq : enc_na <<< 16#32 = enc_na <<< (16 : Nat) := rfl
  have h14 : ∀ j : Fin 32, (0x3FFF#32 : BitVec 32).getLsbD j.1 = decide (j.1 < 14) := by decide
  have h16k : ∀ j : Fin 32, (16384#32 : BitVec 32).getLsbD j.1 = decide (j.1 = 14) := by decide
  have h8k : ∀ j : Fin 32, (0x8000#32 : BitVec 32).getLsbD j.1 = decide (j.1 = 15) := by decide
  have h016 : (0#32 ||| 16384#32 : BitVec 32) = 16384#32 := by decide
  have hsz : (cszVal &&& 0x3FFF#32) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [cszVal, h016, hsh_eq, BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, h14 ⟨i, hi⟩, h16k ⟨i, hi⟩, BitVec.getLsbD_zero]
    by_cases hlt : i < 14
    · have hne14 : ¬ i = 14 := Nat.ne_of_lt hlt
      have hlt16 : i < 16 := Nat.lt_trans hlt (by decide)
      simp only [hlt, hne14, hlt16, decide_true, decide_false, Bool.not_true, Bool.and_false,
        Bool.false_and, Bool.or_false]
    · simp only [hlt, decide_false, Bool.and_false]
  have hres : (cszVal &&& 0x8000#32) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [cszVal, h016, hsh_eq, BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, h8k ⟨i, hi⟩, h16k ⟨i, hi⟩, BitVec.getLsbD_zero]
    by_cases h15 : i = 15
    · subst h15
      simp only [show (15 = 14) = False by decide, show (15 < 16) = True by decide, decide_false,
        decide_true, Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false]
    · simp only [h15, decide_false, Bool.and_false]
  have hna : cszVal >>> 16 = enc_na := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [cszVal, h016, hsh_eq, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft]
    by_cases hlt : i < 16
    · have h16i : 16 + i < 32 := Nat.add_lt_add_left hlt 16
      have hne14 : ¬ 16 + i = 14 :=
        Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right 16 i))
      have hnl16 : ¬ 16 + i < 16 := Nat.not_lt_of_ge (Nat.le_add_right 16 i)
      rw [h16k ⟨16 + i, h16i⟩]
      simp only [h16i, hne14, hnl16, decide_false, decide_true, Bool.not_false, Bool.true_and,
        Bool.false_or, Nat.add_sub_cancel_left]
    · have hge : 16 ≤ i := Nat.le_of_not_lt hlt
      have hge32 : 32 ≤ 16 + i := Nat.add_le_add_left hge 16
      have hnl32 : ¬ 16 + i < 32 := Nat.not_lt_of_ge hge32
      rw [BitVec.getLsbD_of_ge _ _ hge32]
      simp only [hnl32, decide_false, Bool.false_and, Bool.or_false]
      symm; rw [BitVec.getLsbD]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_le_of_lt henc_16
        (Nat.lt_of_lt_of_le (by decide : 65535 < 2 ^ 16) (Nat.pow_le_pow_right (by decide) hge)))
  exact ⟨hsz, hres, congrArg BitVec.toNat hna⟩

private theorem kric_learn_empty_preserves {E : KittenSub} {P : (Nat → Bool) → Prop}
    {ks : KittenState} {fls ana ar : List (BitVec 32)} {nant enc_na tk' : BitVec 32}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    (hsync : KittenTrailSynced ks) (hunsat : ∀ β, ¬ P β)
    (hnc_lt : ks.nc.toNat < E.maxCl) (hal_le : ks.alen.toNat + nant.toNat ≤ E.acap)
    (henc_le : enc_na.toNat ≤ nant.toNat) (henc_16 : enc_na.toNat ≤ 65535)
    (hant : ∀ j < nant.toNat, (ar[ks.alen.toNat + j]?.getD 0#32).toNat < ks.nc.toNat)
    (har_old : ∀ i < ks.alen.toNat, ar[i]? = ks.arena[i]?)
    (har_len : ar.length = E.acap) (hfl_len : fls.length = E.effV)
    (hana_len : ana.length = E.effV)
    (hfl_cln : ∀ v < ks.nv.toNat, (fls[v]?.getD 0#32 &&& 2#32) = 0#32)
    (hfl_tail : ∀ v, ks.nv.toNat ≤ v → v < E.effV → fls[v]? = ks.flags[v]?) :
    let st' : KittenState := { ks with
      flags := fls
      ana := ana
      clOff := ks.clOff.set ks.nc.toNat (ks.alen + nant)
      clSz := ks.clSz.set ks.nc.toNat ((0#32 ||| 16384#32) ||| (enc_na <<< 16#32))
      ticks := tk'
      alen := ks.alen + nant
      nc := ks.nc + 1#32
      arena := ar }
    KittenInv E.cap P st' ∧ KittenTrailSynced st' ∧ kittenTailEq E.cap ks st' ∧
      ks.nc.toNat < st'.nc.toNat := by
  intro st'
  have hmc_b := kittenSub_maxCl_bounds hE
  have hac_b := kittenSub_acap_bounds hE
  have hac_lt32 : E.acap < 2 ^ 32 := Nat.lt_trans hac_b.2 (by decide)
  have hsh := kittenInv_shapes_at hE hinv hmv
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hnc1 : (ks.nc + 1#32).toNat = ks.nc.toNat + 1 :=
    kric_add1 hnc_lt (Nat.lt_of_le_of_lt hmc_b.2 (by decide))
  have hal1 : (ks.alen + nant).toNat = ks.alen.toNat + nant.toNat :=
    kric_add32 (Nat.lt_of_le_of_lt hal_le hac_lt32)
  have hco_len : ks.nc.toNat < ks.clOff.length := hsh.clOff_len ▸ hnc_lt
  have hcs_len : ks.nc.toNat < ks.clSz.length := hsh.clSz_len ▸ hnc_lt
  have hsh' : st'.ShapesOk E :=
    { hsh with
      flags_len := hfl_len
      ana_len := hana_len
      clOff_len := List.length_set.trans hsh.clOff_len
      clSz_len := List.length_set.trans hsh.clSz_len
      arena_len := har_len }
  let cszVal : BitVec 32 := (0#32 ||| 16384#32) ||| (enc_na <<< 16#32)
  obtain ⟨hcsz_sz, hcsz_res, hcsz_na⟩ := kric_csz_bits enc_na henc_16
  have hcl_old : ∀ c < ks.nc.toNat,
      kittenClauseOff st' c = kittenClauseOff ks c ∧
      kittenClauseSize st' c = kittenClauseSize ks c ∧
      kittenClauseLits st' c = kittenClauseLits ks c := fun c hc => by
    have ho : kittenClauseOff st' c = kittenClauseOff ks c := by
      unfold kittenClauseOff; dsimp only [st']; rw [List.getElem?_set_ne (Nat.ne_of_gt hc)]
    have hs : kittenClauseSize st' c = kittenClauseSize ks c := by
      unfold kittenClauseSize; dsimp only [st']; rw [List.getElem?_set_ne (Nat.ne_of_gt hc)]
    have hwf := hcl.cl_wf c hc
    refine ⟨ho, hs, ?_⟩
    unfold kittenClauseLits; rw [ho, hs]; dsimp only [st']; congr 1
    apply List.ext_getElem
      (by simp only [List.length_take, List.length_drop, har_len, hsh.arena_len])
    intro k hk1 _
    rw [List.length_take] at hk1
    have hk_sz : k < kittenClauseSize ks c := Nat.lt_of_lt_of_le hk1 (Nat.min_le_left _ _)
    simp only [List.getElem_take, List.getElem_drop]
    have hk_al : kittenClauseOff ks c + k < ks.alen.toNat :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk_sz _) hwf.1
    have hl1 : kittenClauseOff ks c + k < ar.length :=
      har_len ▸ Nat.lt_of_lt_of_le hk_al hcl.alen_le
    have hl2 : kittenClauseOff ks c + k < ks.arena.length :=
      hsh.arena_len ▸ Nat.lt_of_lt_of_le hk_al hcl.alen_le
    have hg := har_old (kittenClauseOff ks c + k) hk_al
    rw [List.getElem?_eq_getElem hl1, List.getElem?_eq_getElem hl2] at hg
    exact Option.some.inj hg
  have hnew_off : kittenClauseOff st' ks.nc.toNat = (ks.alen + nant).toNat := by
    unfold kittenClauseOff; dsimp only [st']
    rw [List.getElem?_set_self hco_len, Option.getD_some]
  have hnew_sz : kittenClauseSize st' ks.nc.toNat = 0 := by
    unfold kittenClauseSize; dsimp only [st']
    rw [List.getElem?_set_self hcs_len, Option.getD_some, hcsz_sz]; rfl
  have hnew_lits : kittenClauseLits st' ks.nc.toNat = [] := by
    unfold kittenClauseLits; rw [hnew_sz]; rfl
  have hcl' : KittenClausesOk E P st' := by
    refine ⟨hcl.acap_eq, hcl.max_v_eq, hcl.max_orig_eq, hcl.max_cl_eq, hcl.nv_le,
      by dsimp only [st']; rw [hnc1]; exact hnc_lt,
      by dsimp only [st']; rw [hal1]; exact hal_le,
      hcl.nassump_le, hcl.nkl_le, hcl.nana_le, hcl.nunits_le,
      fun cid hc => ?_, fun c1 c2 h12 h2 => ?_, fun i hi => ?_, ?_,
      hcl.incons_ok, hcl.assump_ok, hfl_cln⟩
    · dsimp only [st'] at hc ⊢; rw [hnc1] at hc; rw [hal1]
      by_cases hcid : cid = ks.nc.toNat
      · subst hcid; rw [hnew_off, hnew_sz, hnew_lits, hal1]
        have hcs_self : (ks.clSz.set ks.nc.toNat cszVal)[ks.nc.toNat]?.getD 0#32 = cszVal := by
          rw [List.getElem?_set_self hcs_len, Option.getD_some]
        refine ⟨Nat.le_refl _, fun _ h => absurd h List.not_mem_nil,
          fun β hβ => absurd hβ (hunsat β), by rw [hcs_self]; exact hcsz_res, fun _ => ?_⟩
        rw [hcs_self, hcsz_na]
        refine ⟨Nat.le_trans henc_le (Nat.le_add_left _ _), fun c1 hc1 => ?_, fun j hj => ?_⟩
        · obtain ⟨ho1, hs1, _⟩ := hcl_old c1 hc1; rw [ho1, hs1]
          have hwf1 := (hcl.cl_wf c1 hc1).1
          exact Nat.le_trans hwf1 (by
            rw [Nat.add_sub_assoc henc_le]; exact Nat.le_add_right _ _)
        · have hj_na : nant.toNat - enc_na.toNat + j < nant.toNat := by
            have := Nat.add_lt_add_left hj (nant.toNat - enc_na.toNat)
            rwa [Nat.sub_add_cancel henc_le] at this
          have hidx_eq : ks.alen.toNat + nant.toNat - enc_na.toNat + j =
              ks.alen.toNat + (nant.toNat - enc_na.toNat + j) := by
            rw [Nat.add_sub_assoc henc_le, Nat.add_assoc]
          rw [hidx_eq]; exact hant _ hj_na
      · have hcid_lt : cid < ks.nc.toNat := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hc) hcid
        obtain ⟨ho, hs, hl⟩ := hcl_old cid hcid_lt; rw [ho, hs, hl]
        have hw := hcl.cl_wf cid hcid_lt
        have hcs_ne : (ks.clSz.set ks.nc.toNat cszVal)[cid]?.getD 0#32 =
            ks.clSz[cid]?.getD 0#32 := by
          rw [List.getElem?_set_ne (Ne.symm hcid)]
        refine ⟨Nat.le_trans hw.1 (Nat.le_add_right _ _), hw.2.1, hw.2.2.1,
          by rw [hcs_ne]; exact hw.2.2.2.1, fun hlr => ?_⟩
        rw [hcs_ne] at hlr ⊢
        obtain ⟨hna_le, hna_prev, hna_ant⟩ := hw.2.2.2.2 hlr
        refine ⟨hna_le, fun c1 hc1 => ?_, fun j hj => ?_⟩
        · obtain ⟨ho1, hs1, _⟩ := hcl_old c1 (Nat.lt_trans hc1 hcid_lt)
          rw [ho1, hs1]; exact hna_prev c1 hc1
        · have hidx_lt : kittenClauseOff ks cid - (ks.clSz[cid]?.getD 0#32 >>> 16).toNat + j <
              ks.alen.toNat := by
            have h1 := Nat.add_lt_add_left hj
              (kittenClauseOff ks cid - (ks.clSz[cid]?.getD 0#32 >>> 16).toNat)
            rw [Nat.sub_add_cancel hna_le] at h1
            exact Nat.lt_of_lt_of_le h1 (Nat.le_trans (Nat.le_add_right _ _) hw.1)
          rw [har_old _ hidx_lt]; exact hna_ant j hj
    · dsimp only [st'] at h2; rw [hnc1] at h2
      have h1_lt : c1 < ks.nc.toNat := Nat.lt_of_lt_of_le h12 (Nat.le_of_lt_succ h2)
      have ho1 := hcl_old c1 h1_lt; rw [ho1.1, ho1.2.1]
      by_cases h2e : c2 = ks.nc.toNat
      · subst h2e; rw [hnew_off, hal1]
        exact Nat.le_trans (hcl.cl_wf c1 h1_lt).1 (Nat.le_add_right _ _)
      · have h2_lt : c2 < ks.nc.toNat := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h2) h2e
        rw [(hcl_old c2 h2_lt).1]; exact hcl.cl_mono c1 c2 h12 h2_lt
    · obtain ⟨hu_nc, hu_sz⟩ := hcl.units_ok i hi
      refine ⟨by dsimp only [st']; rw [hnc1]; exact Nat.lt_succ_of_lt hu_nc,
        by rw [(hcl_old _ hu_nc).2.1]; exact hu_sz⟩
    · rcases hcl.fail_cid_ok with hf | hf
      · exact Or.inl hf
      · exact Or.inr (by dsimp only [st']; rw [hnc1]; exact Nat.lt_succ_of_lt hf)
  have hw' : KittenWatchesOk st' := by
    obtain ⟨chains, wslot, hlen, hnd, hwsum, hwc, hbnd⟩ := hinv.watches
    refine ⟨chains, fun w => if w / 2 < ks.nc.toNat then wslot w else w % 2, hlen, hnd, ?_, hwc,
      fun l hl w hw => ?_⟩
    · intro cid hcid; dsimp only [st'] at hcid; rw [hnc1] at hcid
      have h20 : (2 * cid) / 2 = cid := Nat.mul_div_cancel_left cid (by decide)
      have h21 : (2 * cid + 1) / 2 = cid := by
        rw [Nat.mul_add_div (by decide : 0 < 2), show 1 / 2 = 0 from rfl, Nat.add_zero]
      by_cases hco : cid < ks.nc.toNat
      · simp only [h20, h21, hco, ↓reduceIte]; exact hwsum cid hco
      · simp only [h20, h21, hco, ↓reduceIte]
        rw [Nat.mul_mod_right, Nat.mul_add_mod]
    · obtain ⟨hw1, hw2, hw3, hw4, hw5, hw6, hw7⟩ := hbnd l hl w hw
      have hcid : w / 2 < ks.nc.toNat := Nat.div_lt_of_lt_mul hw1
      have hws_eq : (if w / 2 < ks.nc.toNat then wslot w else w % 2) = wslot w := k1a_ite_t hcid
      have hws_lt : wslot w < 2 := by
        have hs := hwsum (w / 2) hcid
        have hdm := Nat.div_add_mod w 2
        rcases Nat.mod_two_eq_zero_or_one w with hm0 | hm1
        · rw [hm0, Nat.add_zero] at hdm; rw [hdm] at hs
          exact Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hs))
        · rw [hm1] at hdm; rw [hdm] at hs
          exact Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq hs))
      have ho := hcl_old (w / 2) hcid; have hwf := hcl.cl_wf (w / 2) hcid
      have har_get : ∀ d < 2, st'.arena[kittenClauseOff ks (w / 2) + d]? =
          ks.arena[kittenClauseOff ks (w / 2) + d]? := fun d hd => by
        dsimp only [st']
        exact har_old _ (Nat.lt_of_lt_of_le
          (Nat.add_lt_add_left (Nat.lt_of_lt_of_le hd hw2) _) hwf.1)
      dsimp only; rw [hws_eq]
      refine ⟨by dsimp only [st']; rw [hnc1]
                 exact Nat.lt_trans hw1
                   (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (by decide)),
        by rw [ho.2.1]; exact hw2,
        by rw [ho.1, har_get (wslot w) hws_lt]; exact hw3,
        hw4, by change (ks.wblit[w]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat ∈
          kittenClauseLits st' (w / 2); rw [ho.2.2]; exact hw5,
        by rw [ho.2.1]; exact hw6, fun h2 => by
          rw [ho.2.1] at h2
          change (ks.wblit[w]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat = _
          have hxor_lt : wslot w ^^^ 1 < 2 := by
            match hw0 : wslot w with
            | 0 => decide
            | 1 => decide
            | k + 2 =>
              rw [hw0] at hws_lt
              exact absurd hws_lt (Nat.not_lt_of_le (Nat.le_add_left 2 k))
          rw [ho.1, har_get (wslot w ^^^ 1) hxor_lt]
          exact hw7 h2⟩
  have hre' : KittenReasonOk st' := fun i hi => by
    rcases hinv.reasons i hi with hnone | ⟨hr_lt, hmem, hoth⟩
    · exact Or.inl hnone
    · right; rw [(hcl_old _ hr_lt).2.2]; dsimp only [st']; rw [hnc1]
      exact ⟨Nat.lt_succ_of_lt hr_lt, hmem, hoth⟩
  have htl' : kittenTailEq E.cap ks st' := ⟨rfl, rfl, fun v hv hvm => by
    have hv_e : v < E.effV := by rw [← kittenSub_mv32_toNat hE, ← hmv]; exact hvm
    exact ⟨rfl, rfl, hfl_tail v hv hv_e, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  exact ⟨kittenInv_of_sub hE hsh' hcl' hw' (kittenBaseAssignOk_cast hinv.assign) hre',
    kittenTrailSynced_cast hsync, htl', by dsimp only [st']; rw [hnc1]; exact Nat.lt_succ_self _⟩

/-! ## 3. Main `Func.wp` Theorem for `kitten_record_inconsistent_cid` -/

/-- FrameCalc `Func.wp` proof for `kitten_record_inconsistent_cid`. -/
public theorem kitten_record_inconsistent_cid_wp (Γ : Env) :
    ∀ args m Q X, kittenRecordInconsistentCidSpec args m Q X →
      Func.wp Γ kitten_record_inconsistent_cid_body args m Q X := by
  rintro ⟨kPtr, confl, ⟨⟩⟩ m Q X
    ⟨E, P, ks, R, hE, hinv, hsync, hmv, hlvl0, hconfl_ok, hconfl_fals, hm, hQ⟩
  have hev := kittenSub_effV_bounds hE
  have hmc_b := kittenSub_maxCl_bounds hE
  have hac_b := kittenSub_acap_bounds hE
  have hac_lt32 : E.acap < 2 ^ 32 := Nat.lt_trans hac_b.2 (by decide)
  have hsh := kittenInv_shapes_at hE hinv hmv
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hnv := hcl.nv_le
  have hmc : ks.max_cl = E.mc32 := hcl.max_cl_eq
  have hmv_nat : E.mv32.toNat = E.effV := kittenSub_mv32_toNat hE
  have hmc_nat : E.mc32.toNat = E.maxCl := kittenSub_mc32_toNat hE
  have hac_nat : ks.acap.toNat = E.acap := by
    rw [hcl.acap_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hac_lt32]
  have hmA : KricBox E kPtr ks R m := kittenMem_to_k2Analyze hm
  show wp Γ Q X (@kitten_record_inconsistent_cid_body Val Cont (kPtr, confl, ())) m
  dsimp only [kitten_record_inconsistent_cid_body, Prod.fst, Prod.snd]
  -- Entry: load mv, mc; compute 7 slab pointers; load nc, alen, acap
  refine kric_wp_ld32 (kric_ld_hdr (i := 21) (kric_hdr_lt25 ks (by decide)) hmA) rfl <|
    kric_wp_ld32 (kric_ld_hdr (i := 23) (kric_hdr_lt25 ks (by decide)) hmA) rfl ?_
  have hmv_w : (kittenHdrWords ks)[21]'(kric_hdr_lt25 ks (by decide)) = E.mv32 := hmv
  have hmc_w : (kittenHdrWords ks)[23]'(kric_hdr_lt25 ks (by decide)) = E.mc32 := hmc
  rw [hmv_w, hmc_w]
  refine head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <|
    head_wp_add rfl rfl <|
    head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <|
    head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <|
    head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_lshr_imm (c := 1) rfl rfl <|
    head_wp_add rfl rfl <| head_wp_shl_imm (c := 2) rfl rfl <| head_wp_add rfl rfl <|
    head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl ?_
  dsimp only [Arg.val, Prod.fst]
  rw [k1_ptr_lvl kPtr (E := E), k1_ptr_rsn kPtr hE, k1_ptr_flags kPtr hE,
    k1_ptr_ana kPtr hE, k2a_ptr_cloff kPtr hE]
  refine head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl ?_
  dsimp only [Arg.val, Prod.fst]
  rw [k1_ptr_clsz_step kPtr hE]
  refine head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_mul rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <|
    head_wp_add rfl rfl ?_
  dsimp only [Arg.val, Prod.fst]
  rw [k1_ptr_arena_step kPtr hE]
  refine kric_wp_ld32 (kric_ld_hdr (i := 1) (kric_hdr_lt25 ks (by decide)) hmA) rfl <|
    kric_wp_ld32 (kric_ld_hdr (i := 13) (kric_hdr_lt25 ks (by decide)) hmA) rfl <|
    kric_wp_ld32 (kric_ld_hdr (i := 14) (kric_hdr_lt25 ks (by decide)) hmA) rfl ?_
  have hnc_w : (kittenHdrWords ks)[1]'(kric_hdr_lt25 ks (by decide)) = ks.nc := rfl
  have hal_w : (kittenHdrWords ks)[13]'(kric_hdr_lt25 ks (by decide)) = ks.alen := rfl
  have hac_w : (kittenHdrWords ks)[14]'(kric_hdr_lt25 ks (by decide)) = ks.acap := rfl
  rw [hnc_w, hal_w, hac_w]
  refine kric_jnz_uge rfl rfl
    (fun _ => head_wp_ret rfl <| hQ confl ks m hinv hsync (kittenTailEq_refl E.cap ks)
      rfl rfl rfl rfl rfl rfl hconfl_ok hm)
    fun hnc_lt_mc => kric_jnz_eq rfl rfl
      (fun hcf_eq => head_wp_ret rfl <| hQ confl ks m hinv hsync (kittenTailEq_refl E.cap ks)
        rfl rfl rfl rfl rfl rfl (Or.inl hcf_eq) hm)
      fun hcf_ne => ?_
  clear hm
  have hnc_lt : ks.nc.toNat < E.maxCl := hmc_nat ▸ hnc_lt_mc
  have hconfl_lt : confl.toNat < ks.nc.toNat := by
    rcases hconfl_ok with h | h
    · exact absurd h hcf_ne
    · exact h
  have hunsat : ∀ β, ¬ P β := kric_confl_unsat hE hinv hmv hlvl0 hconfl_lt (hconfl_fals hcf_ne)
  let BrkState := BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 ×
    List (BitVec 32) × List (BitVec 32) × List (BitVec 32)
  let proj : BrkState → Tup Val [i32, i32, i32, i32] :=
    fun st => (st.1, st.2.1, st.snd.snd.1, st.snd.snd.snd.1, ())
  let BrkPost : BrkState → Mem 64 → Prop := fun st mb =>
    let na := st.1; let nant := st.snd.snd.1
    let fls := st.snd.snd.snd.snd.1; let ana := st.snd.snd.snd.snd.snd.1
    let ar := st.snd.snd.snd.snd.snd.snd
    na.toNat ≤ E.effV ∧ fls.length = E.effV ∧ ana.length = E.effV ∧
    ar.length = E.acap ∧ ks.alen.toNat + nant.toNat ≤ E.acap ∧
    (∀ j < nant.toNat, (ar[ks.alen.toNat + j]?.getD 0#32).toNat < ks.nc.toNat) ∧
    (∀ i < ks.alen.toNat, ar[i]? = ks.arena[i]?) ∧
    (∀ v < ks.nv.toNat, ((fls[v]?.getD 0#32 &&& 2#32) ≠ 0#32) →
      ∃ i < na.toNat, (ana[i]?.getD 0#32).toNat = v) ∧
    (∀ i < na.toNat, (ana[i]?.getD 0#32).toNat < ks.nv.toNat) ∧
    (∀ v, ks.nv.toNat ≤ v → v < E.effV → fls[v]? = ks.flags[v]?) ∧
    KricBox E kPtr { ks with flags := fls, ana := ana, arena := ar } R mb
  let Inv : BrkState → Mem 64 → Prop := fun st mi =>
    let na := st.1; let hd := st.2.1; let nant := st.snd.snd.1; let cid := st.snd.snd.snd.1
    let fls := st.snd.snd.snd.snd.1; let ana := st.snd.snd.snd.snd.snd.1
    let ar := st.snd.snd.snd.snd.snd.snd
    hd.toNat ≤ na.toNat ∧ na.toNat ≤ E.effV ∧
    fls.length = E.effV ∧ ana.length = E.effV ∧ ar.length = E.acap ∧
    ks.alen.toNat + nant.toNat ≤ E.acap ∧
    (∀ j < nant.toNat, (ar[ks.alen.toNat + j]?.getD 0#32).toNat < ks.nc.toNat) ∧
    (∀ i < ks.alen.toNat, ar[i]? = ks.arena[i]?) ∧
    (∀ w < ks.nv.toNat, ((fls[w]?.getD 0#32 &&& 2#32) ≠ 0#32) ↔
      ∃ i < na.toNat, (ana[i]?.getD 0#32).toNat = w) ∧
    (∀ i < na.toNat, (ana[i]?.getD 0#32).toNat < ks.nv.toNat) ∧
    ((ana.take na.toNat).map BitVec.toNat).Nodup ∧
    (∀ v, ks.nv.toNat ≤ v → v < E.effV → fls[v]? = ks.flags[v]?) ∧
    (cid = 0xFFFFFFFF#32 ∨ cid.toNat < ks.nc.toNat) ∧
    KricBox E kPtr { ks with flags := fls, ana := ana, arena := ar } R mi
  refine wp_while_break_state proj BrkPost proj (fun st => E.effV - st.2.1.toNat) Inv ?_ ?_ ?_
  · -- Break block: clear flags, store cl_off/cl_sz/alen/nc/ticks, return nc
    rintro B ⟨nana, _hd, nant, _cid, fls, ana, ar⟩ mb
      ⟨hna_le, hfl_len, hana_len, har_len, hal_le, hant, har_old, hseen, hana_lt, hfl_tail, hmb⟩
    rw [Blocks.get_here]
    refine wp_while_state1 (fun p : BitVec 32 × List (BitVec 32) => p.1)
      (fun p => nana.toNat - p.1.toNat)
      (fun p mi => p.1.toNat ≤ nana.toNat ∧ p.2.length = E.effV ∧
        (∀ v < ks.nv.toNat, (∃ j < p.1.toNat, (ana[j]?.getD 0#32).toNat = v) →
          (p.2[v]?.getD 0#32 &&& 2#32) = 0#32) ∧
        (∀ v < ks.nv.toNat, (fls[v]?.getD 0#32 &&& 2#32) = 0#32 →
          (p.2[v]?.getD 0#32 &&& 2#32) = 0#32) ∧
        (∀ v, ks.nv.toNat ≤ v → v < E.effV → p.2[v]? = ks.flags[v]?) ∧
        KricBox E kPtr { ks with flags := p.2, ana := ana, arena := ar } R mi)
      (fun Js hJs => head_wp_jump rfl rfl <| hJs (0#32, fls) mb
        ⟨Nat.zero_le _, hfl_len, fun _ _ ⟨_, hj, _⟩ => absurd hj (Nat.not_lt_zero _),
         fun _ _ h0 => h0, hfl_tail, hmb⟩) ?_
    rintro Js ⟨ai, fls_i⟩ mi ⟨hai_le, hfl_i_len, hcl_done, hcl_orig, htl_fl_i, hmi⟩ ih
    rw [Blocks.get_here]; dsimp only
    refine kric_jnz_ult (va := ai) (vb := nana) rfl rfl (fun hai_lt => ?_) (fun hai_ge => ?_)
    · have hav_lt : (ana[ai.toNat]?.getD 0#32).toNat < ks.nv.toNat := hana_lt ai.toNat hai_lt
      have hai_ana : ai.toNat < ana.length := hana_len ▸ Nat.lt_of_lt_of_le hai_lt hna_le
      have hav_fl : (ana[ai.toNat]'hai_ana).toNat < fls_i.length := by
        rw [hfl_i_len]; have h1 := hav_lt
        rw [List.getElem?_eq_getElem hai_ana, Option.getD_some] at h1
        exact Nat.lt_of_lt_of_le h1 hnv
      have hai1 : (ai + 1#32).toNat = ai.toNat + 1 :=
        kric_add1 (Nat.lt_of_lt_of_le hai_lt hna_le) (Nat.lt_of_le_of_lt hev.2.1 (by decide))
      let stI : KittenState := { ks with flags := fls_i, ana := ana, arena := ar }
      let v_ai := ana[ai.toNat]'hai_ana
      let fls_i' := fls_i.set v_ai.toNat (fls_i[v_ai.toNat]'hav_fl &&& ~~~2#32)
      refine kric_wp_ld32 (kric_ld_ana (ks := stI) hai_ana hmi) rfl <|
        kric_wp_ptr32 rfl <|
        kric_wp_ld32 (kric_ld_ana (ks := stI) hai_ana hmi) rfl <|
        kric_wp_ld32 (kric_ld_flags (ks := stI) hav_fl hmi) rfl <|
        head_wp_not_bits rfl <| head_wp_and rfl rfl <|
        kric_wp_st (kric_st_flags (ks := stI) (fls_i[v_ai.toNat]'hav_fl &&& ~~~2#32) hav_fl hmi)
          rfl fun m1 hm1 =>
        head_wp_add rfl rfl <| head_wp_jump rfl rfl <| ?_
      let stB : KittenState := { ks with flags := fls, ana := ana, nana := nana }
      have hst := k2a_clear_flags_step_inv (stB := stB) hfl_i_len hnv hai_lt hav_lt hai1
        hcl_done hcl_orig (fun v h1 h2 => (htl_fl_i v h1 h2).trans (hfl_tail v h1 h2).symm)
      dsimp only at hst
      rw [List.getElem?_eq_getElem hai_ana, Option.getD_some,
        List.getElem?_eq_getElem hav_fl, Option.getD_some] at hst
      exact ih (ai + 1#32, fls_i') m1 (hai1 ▸ kric_sub_lt hai_lt)
        ⟨hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1,
          fun v h1 h2 => (hst.2.2.2.2 v h1 h2).trans (hfl_tail v h1 h2), hm1⟩
    · have hai_eq : ai.toNat = nana.toNat := Nat.le_antisymm hai_le hai_ge
      have hfl_cln : ∀ v < ks.nv.toNat, (fls_i[v]?.getD 0#32 &&& 2#32) = 0#32 := fun v hv => by
        by_cases hz : (fls[v]?.getD 0#32 &&& 2#32) = 0#32
        · exact hcl_orig v hv hz
        · exact hcl_done v hv (hai_eq ▸ hseen v hv hz)
      have hco_len : ks.nc.toNat < ks.clOff.length := hsh.clOff_len ▸ hnc_lt
      have hcs_len : ks.nc.toNat < ks.clSz.length := hsh.clSz_len ▸ hnc_lt
      let stI : KittenState := { ks with flags := fls_i, ana := ana, arena := ar }
      let stCo : KittenState := { stI with clOff := ks.clOff.set ks.nc.toNat (ks.alen + nant) }
      refine kric_wp_ptr32 rfl <| head_wp_add rfl rfl <|
        kric_wp_st (kric_st_clOff (ks := stI) (ks.alen + nant) hco_len hmi) rfl fun mCo hmCo =>
        wp_unroll_group fun JsE hJsE => ?_
      have hrunE : ∀ (enc_na : BitVec 32), enc_na.toNat ≤ nant.toNat → enc_na.toNat ≤ 65535 →
          JsE (enc_na, ()) mCo := fun enc_na henc_le henc_16 =>
        hJsE (enc_na, ()) mCo <| by
          rw [Blocks.get_here]; dsimp only
          let cszV : BitVec 32 := (0#32 ||| 16384#32) ||| (enc_na <<< 16#32)
          let stCs : KittenState := { stCo with clSz := ks.clSz.set ks.nc.toNat cszV }
          let stAl : KittenState := { stCs with alen := ks.alen + nant }
          let stFin : KittenState := { stAl with nc := ks.nc + 1#32 }
          refine kric_wp_ptr32 rfl <| head_wp_or rfl rfl <| head_wp_shl_imm (c := 16) rfl rfl <|
            head_wp_or rfl rfl <|
            kric_wp_st (kric_st_clSz (ks := stCo) cszV hcs_len hmCo) rfl fun mCs hmCs =>
            kric_wp_ptr32 rfl <| head_wp_add rfl rfl <|
            kric_wp_st (kric_st_hdr_alen (ks := stCs) (ks.alen + nant) hmCs) rfl fun mAl hmAl =>
            kric_wp_ptr32 rfl <| head_wp_add rfl rfl <|
            kric_wp_st (kric_st_hdr_nc (ks := stAl) (ks.nc + 1#32) hmAl) rfl fun mFin hmFin =>
            wp_unroll_group fun JsT hJsT =>
            kric_wp_ld32 (kric_ld_hdr (i := 11) (kric_hdr_lt25 stFin (by decide)) hmFin) rfl <|
            kric_jnz_ult rfl rfl
              (fun _ =>
                kric_wp_ptr32 rfl <|
                kric_wp_ld32 (kric_ld_hdr (i := 11) (kric_hdr_lt25 stFin (by decide)) hmFin) rfl <|
                head_wp_add rfl rfl <|
                kric_wp_st (kric_st_hdr_ticks (ks := stFin)
                  ((kittenHdrWords stFin)[11]'(kric_hdr_lt25 stFin (by decide)) + 1#32) hmFin)
                  rfl fun mTk hmTk =>
                head_wp_jump rfl rfl <| hJsT () mTk <| by
                  rw [Blocks.get_here]
                  have ⟨hinv', hsync', htl', hnc_lt'⟩ :=
                    kric_learn_empty_preserves
                      (tk' := (kittenHdrWords stFin)[11]'(kric_hdr_lt25 stFin (by decide)) + 1#32)
                      hE hinv hmv hsync hunsat hnc_lt hal_le henc_le henc_16 hant
                      har_old har_len hfl_i_len hana_len hfl_cln htl_fl_i
                  exact head_wp_ret rfl <| hQ ks.nc _ _ hinv' hsync' htl'
                    rfl rfl rfl rfl rfl rfl (Or.inr hnc_lt') (k2Analyze_to_kittenMem hmTk))
              (fun _ =>
                head_wp_jump rfl rfl <| hJsT () mFin <| by
                  rw [Blocks.get_here]
                  have ⟨hinv', hsync', htl', hnc_lt'⟩ :=
                    kric_learn_empty_preserves (tk' := stFin.ticks) hE hinv hmv hsync hunsat
                      hnc_lt hal_le henc_le henc_16 hant har_old har_len hfl_i_len hana_len
                      hfl_cln htl_fl_i
                  exact head_wp_ret rfl <| hQ ks.nc _ _ hinv' hsync' htl'
                    rfl rfl rfl rfl rfl rfl (Or.inr hnc_lt') (k2Analyze_to_kittenMem hmFin))
      exact kric_jnz_ugt (va := nant) (vb := 65535#32) rfl rfl
        (fun hgt => head_wp_jump rfl rfl <| hrunE 65535#32 (Nat.le_of_lt hgt) (by decide))
        (fun hle => head_wp_jump rfl rfl <| hrunE nant (Nat.le_refl _) hle)
  · -- Outer loop body
    rintro B L ⟨na, head, nant, cid, fls, ana, ar⟩ mi hB hL
      ⟨hhd_le, hna_le, hfl_len, hana_len, har_len, hal_le, hant, har_old, hseen,
        hana_lt, hnd, hfl_tail, hcid_ok, hmi⟩
    rw [Blocks.get_here]; dsimp only
    refine kric_jnz_ne rfl rfl (fun hcid_ne => ?_) (fun _ => head_wp_jump rfl rfl <|
      hB (na, head, nant, cid, fls, ana, ar) mi
        ⟨hna_le, hfl_len, hana_len, har_len, hal_le, hant, har_old,
          fun w hw h => (hseen w hw).mp h, hana_lt, hfl_tail, hmi⟩)
    have hcid_lt : cid.toNat < ks.nc.toNat := by
      rcases hcid_ok with h | h
      · exact absurd h hcid_ne
      · exact h
    have hco_len : cid.toNat < ks.clOff.length :=
      hsh.clOff_len ▸ Nat.lt_trans hcid_lt hnc_lt
    have hcs_len : cid.toNat < ks.clSz.length :=
      hsh.clSz_len ▸ Nat.lt_trans hcid_lt hnc_lt
    refine wp_unroll_group fun Js2 hJs2 => ?_
    have hrun2 : ∀ nant' ar' m2,
        ks.alen.toNat + nant'.toNat ≤ E.acap → ar'.length = E.acap →
        (∀ j < nant'.toNat, (ar'[ks.alen.toNat + j]?.getD 0#32).toNat < ks.nc.toNat) →
        (∀ i < ks.alen.toNat, ar'[i]? = ks.arena[i]?) →
        KricBox E kPtr { ks with flags := fls, ana := ana, arena := ar' } R m2 →
        Js2 (nant', ()) m2 :=
      fun nant' ar' m2 hal' har_len' hant' har_old' hm2 => hJs2 (nant', ()) m2 <| by
        rw [Blocks.get_here]; dsimp only
        let st2 : KittenState := { ks with flags := fls, ana := ana, arena := ar' }
        let c_off := ks.clOff[cid.toNat]'hco_len
        let c_sz := ks.clSz[cid.toNat]'hcs_len &&& 16383#32
        have hwf := hcl.cl_wf cid.toNat hcid_lt
        have hco_eq : c_off.toNat = kittenClauseOff ks cid.toNat := by
          unfold kittenClauseOff; rw [List.getElem?_eq_getElem hco_len, Option.getD_some]
        have hcs_eq : c_sz.toNat = kittenClauseSize ks cid.toNat := by
          unfold kittenClauseSize; rw [List.getElem?_eq_getElem hcs_len, Option.getD_some]
        refine kric_wp_ld32 (kric_ld_clOff (ks := st2) hco_len hm2) rfl <|
          kric_wp_ld32 (kric_ld_clSz (ks := st2) hcs_len hm2) rfl <|
          head_wp_and rfl rfl ?_
        -- Inner j-loop over clause literals
        refine wp_while_state
          (fun p : BitVec 32 × BitVec 32 × List (BitVec 32) × List (BitVec 32) =>
            (p.1, p.2.1, ()))
          (fun p => c_sz.toNat - p.2.1.toNat)
          (fun p mj =>
            let na := p.1; let j := p.2.1; let fls_j := p.snd.snd.1; let ana_j := p.snd.snd.snd
            j.toNat ≤ c_sz.toNat ∧ na.toNat ≤ E.effV ∧
            fls_j.length = E.effV ∧ ana_j.length = E.effV ∧
            (∀ w < ks.nv.toNat, ((fls_j[w]?.getD 0#32 &&& 2#32) ≠ 0#32) ↔
              ∃ i < na.toNat, (ana_j[i]?.getD 0#32).toNat = w) ∧
            (∀ i < na.toNat, (ana_j[i]?.getD 0#32).toNat < ks.nv.toNat) ∧
            ((ana_j.take na.toNat).map BitVec.toNat).Nodup ∧
            (∀ w, ks.nv.toNat ≤ w → w < E.effV → fls_j[w]? = ks.flags[w]?) ∧
            KricBox E kPtr { ks with flags := fls_j, ana := ana_j, arena := ar' } R mj)
          (fun Js3 hJs3 => head_wp_jump rfl rfl <| hJs3 (na, 0#32, fls, ana) m2
            ⟨Nat.zero_le _, hna_le, hfl_len, hana_len, hseen, hana_lt, hnd, hfl_tail, hm2⟩) ?_
        rintro Js3 ⟨na_j, j, fls_j, ana_j⟩ mj
          ⟨hj_le, hna_j_le, hfl_j_len, hana_j_len, hseen_j, hana_j_lt, hnd_j, hfl_j_tail, hmj⟩ ihj
        rw [Blocks.get_here]; dsimp only
        let stJ : KittenState := { ks with flags := fls_j, ana := ana_j, arena := ar' }
        refine kric_jnz_ult rfl rfl (fun hj_lt => ?_) (fun _ => ?_)
        · have hcs_le : c_off.toNat + c_sz.toNat ≤ ks.alen.toNat :=
            hco_eq ▸ hcs_eq ▸ hwf.1
          have hcj_al : c_off.toNat + j.toNat < ks.alen.toNat :=
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj_lt c_off.toNat) hcs_le
          have hadd : (c_off + j).toNat = c_off.toNat + j.toNat :=
            kric_add32 (Nat.lt_of_lt_of_le hcj_al
              (Nat.le_trans hcl.alen_le (Nat.le_of_lt hac_lt32)))
          have har_idx : c_off.toNat + j.toNat < ar'.length :=
            har_len' ▸ Nat.lt_of_lt_of_le hcj_al hcl.alen_le
          have hj1 : (j + 1#32).toNat = j.toNat + 1 :=
            kric_add1 hj_lt (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) hcs_le)
              (Nat.lt_of_le_of_lt hcl.alen_le hac_lt32))
          let lit := ar'[c_off.toNat + j.toNat]'har_idx
          have hlit_mem : lit.toNat ∈ kittenClauseLits ks cid.toNat := by
            have har_eq : ar'[c_off.toNat + j.toNat]?.getD 0#32 =
                ks.arena[kittenClauseOff ks cid.toNat + j.toNat]?.getD 0#32 := by
              rw [hco_eq, har_old' _ (hco_eq ▸ hcj_al)]
            have hlt_a : kittenClauseOff ks cid.toNat + j.toNat < ks.arena.length :=
              hsh.arena_len ▸ Nat.lt_of_lt_of_le (hco_eq ▸ hcj_al) hcl.alen_le
            have hget_l : ((ks.arena.drop (kittenClauseOff ks cid.toNat)).take
                (kittenClauseSize ks cid.toNat))[j.toNat]? = some lit := by
              rw [List.getElem?_take_of_lt (hcs_eq ▸ hj_lt), List.getElem?_drop,
                List.getElem?_eq_getElem hlt_a]
              have h1 := har_eq
              rw [List.getElem?_eq_getElem har_idx, List.getElem?_eq_getElem hlt_a,
                Option.getD_some, Option.getD_some] at h1
              exact congrArg some h1.symm
            unfold kittenClauseLits; rw [List.mem_map]
            exact ⟨lit, List.mem_of_getElem? hget_l, rfl⟩
          have hv_b := k1_bv32_div2_lt (hwf.2.1 _ hlit_mem)
          let v_lit := lit >>> (1 : Nat)
          have hv_lt : v_lit.toNat < ks.nv.toNat := hv_b.2
          have hv_lvl : v_lit.toNat < ks.lvlArr.length :=
            hsh.lvlArr_len ▸ Nat.lt_of_lt_of_le hv_lt hnv
          have hv_fl : v_lit.toNat < fls_j.length :=
            hfl_j_len ▸ Nat.lt_of_lt_of_le hv_lt hnv
          refine head_wp_add rfl rfl <|
            kric_wp_ld32 (kric_ld_arena (ks := stJ) har_idx hmj) hadd <|
            head_wp_lshr_imm rfl rfl <| wp_unroll_group fun JsI hJsI => ?_
          have hnext : ∀ na' fls' ana' m',
              na'.toNat ≤ E.effV → fls'.length = E.effV → ana'.length = E.effV →
              (∀ w < ks.nv.toNat, ((fls'[w]?.getD 0#32 &&& 2#32) ≠ 0#32) ↔
                ∃ i < na'.toNat, (ana'[i]?.getD 0#32).toNat = w) →
              (∀ i < na'.toNat, (ana'[i]?.getD 0#32).toNat < ks.nv.toNat) →
              ((ana'.take na'.toNat).map BitVec.toNat).Nodup →
              (∀ w, ks.nv.toNat ≤ w → w < E.effV → fls'[w]? = ks.flags[w]?) →
              KricBox E kPtr { ks with flags := fls', ana := ana', arena := ar' } R m' →
              JsI (na', ()) m' :=
            fun na' fls' ana' m' h1 h2 h3 h4 h5 h6 h7 hm' => hJsI (na', ()) m' <| by
              rw [Blocks.get_here]; dsimp only
              exact head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
                ihj (na', j + 1#32, fls', ana') m' (hj1 ▸ kric_sub_lt hj_lt)
                  ⟨hj1 ▸ hj_lt, h1, h2, h3, h4, h5, h6, h7, hm'⟩
          refine kric_wp_ld32 (kric_ld_lvl (ks := stJ) hv_lvl hmj) rfl <|
            kric_jnz_eq rfl rfl (fun _ => ?_) (fun _ => head_wp_jump rfl rfl <|
              hnext na_j fls_j ana_j mj hna_j_le hfl_j_len hana_j_len hseen_j hana_j_lt
                hnd_j hfl_j_tail hmj)
          refine kric_wp_ld32 (kric_ld_flags (ks := stJ) hv_fl hmj) rfl <|
            head_wp_and rfl rfl <|
            kric_jnz_eq rfl rfl (fun hfl0_e => ?_) (fun _ => head_wp_jump rfl rfl <|
              hnext na_j fls_j ana_j mj hna_j_le hfl_j_len hana_j_len hseen_j hana_j_lt
                hnd_j hfl_j_tail hmj)
          have hfl0 : (fls_j[v_lit.toNat]?.getD 0#32 &&& 2#32) = 0#32 := by
            rwa [List.getElem?_eq_getElem hv_fl, Option.getD_some]
          have hpush := kric_ana_push_preserves hnv hev.2.1 hfl_j_len hana_j_len hv_lt hfl0
            hna_j_le hseen_j hana_j_lt hnd_j
          let fls_j' := fls_j.set v_lit.toNat (fls_j[v_lit.toNat]'hv_fl ||| 2#32)
          have hfls_eq : fls_j' =
              fls_j.set v_lit.toNat (fls_j[v_lit.toNat]?.getD 0#32 ||| 2#32) := by
            rw [List.getElem?_eq_getElem hv_fl, Option.getD_some]
          refine kric_wp_ptr32 rfl <|
            kric_wp_ld32 (kric_ld_flags (ks := stJ) hv_fl hmj) rfl <|
            head_wp_or rfl rfl <|
            kric_wp_st (kric_st_flags (ks := stJ) (fls_j[v_lit.toNat]'hv_fl ||| 2#32) hv_fl hmj)
              rfl fun mFl hmFl =>
            wp_unroll_group fun Js4 hJs4 =>
            kric_jnz_ult rfl rfl
              (fun _ =>
                have hna_an : na_j.toNat < ana_j.length := hana_j_len ▸ hpush.1
                kric_wp_st32
                  (kric_st_ana (ks := { stJ with flags := fls_j' }) v_lit hna_an hmFl) rfl rfl
                  fun mAn hmAn =>
                head_wp_add rfl rfl <| head_wp_jump rfl rfl <| hJs4 (na_j + 1#32, ()) mAn <| by
                  rw [Blocks.get_here]; dsimp only
                  rw [hfls_eq] at hmAn
                  exact head_wp_jump rfl rfl <| hnext (na_j + 1#32) _ _ mAn
                    hpush.2.2.1 hpush.2.2.2.1 hpush.2.2.2.2.1 hpush.2.2.2.2.2.1
                    hpush.2.2.2.2.2.2.1 hpush.2.2.2.2.2.2.2.1
                    (fun w hw1 hw2 => by
                      rw [hpush.2.2.2.2.2.2.2.2 w hw1 hw2]; exact hfl_j_tail w hw1 hw2) hmAn)
              (fun hge => absurd hpush.1 (Nat.not_lt_of_le (hmv_nat ▸ hge)))
        · -- Exit inner j-loop: check next >= nana, else pop ana[next] & load rsn
          refine kric_jnz_uge rfl rfl
            (fun _ => head_wp_jump rfl rfl <|
              hB (na_j, head, nant', cid, fls_j, ana_j, ar') mj
                ⟨hna_j_le, hfl_j_len, hana_j_len, har_len', hal', hant', har_old',
                  fun w hw h => (hseen_j w hw).mp h, hana_j_lt, hfl_j_tail, hmj⟩)
            fun hhd_lt => ?_
          have hhd1 : (head + 1#32).toNat = head.toNat + 1 :=
            kric_add1 (Nat.lt_of_lt_of_le hhd_lt hna_j_le)
              (Nat.lt_of_le_of_lt hev.2.1 (by decide))
          have hhd_ana : head.toNat < ana_j.length :=
            hana_j_len ▸ Nat.lt_of_lt_of_le hhd_lt hna_j_le
          have hv_lt : (ana_j[head.toNat]?.getD 0#32).toNat < ks.nv.toNat :=
            hana_j_lt head.toNat hhd_lt
          have hv_rsn : (ana_j[head.toNat]'hhd_ana).toNat < ks.rsn.length := by
            rw [hsh.rsn_len]; have h1 := hv_lt
            rw [List.getElem?_eq_getElem hhd_ana, Option.getD_some] at h1
            exact Nat.lt_of_lt_of_le h1 hnv
          refine kric_wp_ld32 (kric_ld_ana (ks := stJ) hhd_ana hmj) rfl <|
            kric_wp_ld32 (kric_ld_rsn (ks := stJ) hv_rsn hmj) rfl <|
            head_wp_add rfl rfl <| head_wp_jump rfl rfl <| ?_
          let nxt := ks.rsn[(ana_j[head.toNat]'hhd_ana).toNat]'hv_rsn
          have hnxt_b : nxt = 0xFFFFFFFF#32 ∨ nxt.toNat < ks.nc.toNat := by
            have hb := kric_rsn_bound hE hinv hmv hv_lt
            rwa [List.getElem?_eq_getElem hhd_ana, Option.getD_some,
              List.getElem?_eq_getElem hv_rsn, Option.getD_some] at hb
          exact hL (na_j, head + 1#32, nant', nxt, fls_j, ana_j, ar') mj
            (hhd1 ▸ kric_sub_lt (Nat.lt_of_lt_of_le hhd_lt hna_j_le))
            ⟨hhd1 ▸ hhd_lt, hna_j_le, hfl_j_len, hana_j_len, har_len', hal', hant', har_old',
              hseen_j, hana_j_lt, hnd_j, hfl_j_tail, hnxt_b, hmj⟩
    -- Record cid as antecedent if alen + nant < acap
    have hal_add : (ks.alen + nant).toNat = ks.alen.toNat + nant.toNat :=
      kric_add32 (Nat.lt_of_le_of_lt hal_le hac_lt32)
    refine head_wp_add rfl rfl <| kric_jnz_ult (va := ks.alen + nant) (vb := ks.acap) rfl rfl
      (fun halt_bv => ?_)
      (fun _ => head_wp_jump rfl rfl <| hrun2 nant ar mi hal_le har_len hant har_old hmi)
    have halt : ks.alen.toNat + nant.toNat < E.acap := by
      rw [hal_add, hac_nat] at halt_bv; exact halt_bv
    have har_idx : ks.alen.toNat + nant.toNat < ar.length := har_len ▸ halt
    have hna1 : (nant + 1#32).toNat = nant.toNat + 1 :=
      kric_add1 (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) halt) hac_lt32
    let stI : KittenState := { ks with flags := fls, ana := ana, arena := ar }
    refine head_wp_add rfl rfl <|
      kric_wp_st32 (kric_st_arena (ks := stI) cid har_idx hmi) hal_add rfl fun mAr hmAr =>
      head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
      hrun2 (nant + 1#32) (ar.set (ks.alen.toNat + nant.toNat) cid) mAr
        (hna1 ▸ halt) (List.length_set.trans har_len) ?_ ?_ hmAr
    · intro j hj; rw [hna1] at hj
      by_cases hje : j = nant.toNat
      · subst hje; rw [List.getElem?_set_self har_idx, Option.getD_some]; exact hcid_lt
      · have hj_lt : j < nant.toNat := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hje
        rw [List.getElem?_set_ne (fun h => hje (Nat.add_left_cancel h.symm))]
        exact hant j hj_lt
    · intro i hi
      rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)))]
      exact har_old i hi
  · -- Outer loop entry jump
    intro B L _hB hL
    exact head_wp_jump rfl rfl <|
      hL (0#32, 0#32, 0#32, confl, ks.flags, ks.ana, ks.arena) m
        ⟨Nat.zero_le _, Nat.zero_le _, hsh.flags_len, hsh.ana_len, hsh.arena_len,
          by rw [show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.add_zero]; exact hcl.alen_le,
          fun _ hj => absurd hj (Nat.not_lt_zero _),
          fun _ _ => rfl,
          fun w hw => ⟨fun h => absurd (hcl.flags_clean w hw) h,
            fun ⟨_, hj, _⟩ => absurd hj (Nat.not_lt_zero _)⟩,
          fun _ hj => absurd hj (Nat.not_lt_zero _),
          List.nodup_nil, fun _ _ _ => rfl, Or.inr hconfl_lt, hmA⟩

end LeanQbe.T.Examples.Kissat.Proofs.Kitten
