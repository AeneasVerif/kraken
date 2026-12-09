/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Parse.ar_parse_art_header_and_tables
public import LeanQbe.T.Examples.Arisca.Spec.Header.ar_next_word
public import LeanQbe.T.Examples.Arisca.Spec.Header.ar_aalloc
public import LeanQbe.T.Examples.Arisca.Src.Parse
import LeanQbe.T.Examples.Arisca.Proofs.Parse.Basic
import LeanQbe.T.Examples.Arisca.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.Arith
meta import Lean.Elab.Command

/-! # WP Soundness Proof for `ar_parse_art_header_and_tables` -/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Arisca.Proofs.Parse

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.Examples.Arisca.Proofs.Lib
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.FC.Ext
open scoped LeanQbe.T.C0Grind LeanQbe.T.Examples.Arisca.Proofs.Lib
open LeanQbe.T.Examples.Arisca LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header LeanQbe.T.Examples.Arisca.Spec.Parse
open LeanQbe.T.Examples.Arisca.Src.Parse

/-! ## Pure Arithmetic, List & `ArCtx` Byte Helpers -/

private structure OpaqueEq {α : Type} (a b : α) : Prop where
  eq : a = b

private theorem wp_slice_opaque {Γ : LeanQbe.T.Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {α : Type} {f : α → Expr Val Cont rs} {e : Expr Val Cont rs} {k0 : α}
    (heq : e = f k0) (h : ∀ k : α, OpaqueEq k k0 → wp Γ Q X (f k) m) : wp Γ Q X e m :=
  FC.Ext.wp_congr_expr heq (h k0 ⟨rfl⟩)

private theorem u64_and3_shr2 {x : BitVec 64} (h : (x &&& 3#64) = 0#64) :
    4 * (x >>> 2).toNat = x.toNat := by
  have hx : x.toNat % 4 = 0 := by
    have h1 : (x &&& 3#64).toNat = 0 := by rw [h]; rfl
    rwa [BitVec.toNat_and, show (3#64 : BitVec 64).toNat = 2 ^ 2 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod] at h1
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega

private theorem u32_and1_even {x : BitVec 32} (h : (x &&& 1#32) = 0#32) : x.toNat % 2 = 0 := by
  have h1 : (x &&& 1#32).toNat = 0 := by rw [h]; rfl
  rwa [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 2 ^ 1 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod] at h1

private theorem bv64_mul4_setWidth32 (x : BitVec 32) :
    ((4 : BitVec 64) * x.setWidth 64).toNat = 4 * x.toNat := by
  have h1 := FC.Ext.bv64_setWidth32_toNat x
  have hlt : 4 * x.toNat < 2 ^ 64 := by have := x.isLt; omega
  rw [BitVec.toNat_mul, h1, show (4 : BitVec 64).toNat = 4 from rfl, Nat.mod_eq_of_lt hlt]

private theorem u32_shr1_le128 {x : BitVec 32}
    (h : ¬ (128 : BitVec 32) < x >>> (1 : BitVec 32).toNat) : x.toNat / 2 ≤ 128 := by
  rw [BitVec.lt_def, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h
  exact Nat.le_of_not_lt h

private theorem art_pos_sum_le {nw : BitVec 64} {nNets nIn nOut : BitVec 32}
    (hnw10 : 10 ≤ nw.toNat) (hn : nNets.toNat ≤ 0x3FFFFFFF) (hi : nIn.toNat ≤ 0x3FFFFFFF)
    (ho : nOut.toNat ≤ 256) (hc : ¬ (2 ^ 64 - 10 + nw.toNat) % 2 ^ 64 <
      (nNets.toNat + nIn.toNat + nOut.toNat) % 2 ^ 64) :
    10 + nNets.toNat + nIn.toNat + nOut.toNat ≤ nw.toNat := by
  have := nw.isLt
  rw [show 2 ^ 64 - 10 + nw.toNat = 2 ^ 64 + (nw.toNat - 10) by omega,
    Nat.add_mod_left, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hc
  omega

private theorem bv64_shl_setWidth_lt64 {x : BitVec 32} (hx : x.toNat < 64) :
    ((1 : BitVec 64) <<< ((x.setWidth 64).toNat % 64)) = 1#64 <<< x.setWidth 64 := by
  have h2 := FC.Ext.bv64_setWidth32_toNat x
  rw [h2, Nat.mod_eq_of_lt hx]; exact congrArg (1#64 <<< ·) h2.symm

private theorem bv64_shl_sub64_lt128 {x : BitVec 32} (h1 : 64 ≤ x.toNat) (h2 : x.toNat ≤ 128)
    (hne : x ≠ 128#32) : ((1 : BitVec 64) <<< (((x - (64 : BitVec 32)).setWidth 64).toNat % 64)) =
      1#64 <<< (x - 64#32).setWidth 64 := by
  have hxlt : x.toNat < 128 := Nat.lt_of_le_of_ne h2 (fun h => hne (BitVec.eq_of_toNat_eq h))
  have hsub : (x - 64#32).toNat = x.toNat - 64 := by
    have hle : (64#32 : BitVec 32) ≤ x :=
      BitVec.le_def.mpr (show (64#32 : BitVec 32).toNat ≤ _ from h1)
    rw [BitVec.toNat_sub_of_le hle]; rfl
  have hs : ((x - 64#32).setWidth 64).toNat = x.toNat - 64 := by
    rw [FC.Ext.bv64_setWidth32_toNat, hsub]
  have hlt : x.toNat - 64 < 64 := Nat.sub_lt_left_of_lt_add h1 hxlt
  rw [show (64 : BitVec 32) = 64#32 from rfl, hs, Nat.mod_eq_of_lt hlt]
  exact congrArg (1#64 <<< ·) hs.symm

private theorem add_mod8_zero {a b : Nat} (ha : a % 8 = 0) (hb : b % 8 = 0) : (a + b) % 8 = 0 := by
  omega

private theorem align8_add_right {a b : Nat} (ha : a % 8 = 0) : align8 (a + b) = a + align8 b := by
  unfold align8; omega

private theorem bv32_add1_toNat {a b : BitVec 32} (h : a.toNat < b.toNat) :
    (a + 1#32).toNat = a.toNat + 1 := by
  have hlt : a.toNat + 1 < 2 ^ 32 := Nat.lt_of_le_of_lt h b.isLt
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt hlt]

private theorem bv32_spec_cases {h2 : BitVec 32} (h : ¬ (2 : BitVec 32).toNat < h2.toNat) :
    h2 = 0#32 ∨ h2 = 1#32 ∨ h2 = 2#32 := by
  have hle : h2.toNat ≤ 2 := Nat.le_of_not_lt h
  have : h2.toNat = 0 ∨ h2.toNat = 1 ∨ h2.toNat = 2 := by omega
  rcases this with h0 | h1 | h2'
  · exact Or.inl (BitVec.eq_of_toNat_eq h0)
  · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h1))
  · exact Or.inr (Or.inr (BitVec.eq_of_toNat_eq h2'))

private theorem bv32_le_2M1 {b M : BitVec 32} (hM : M.toNat ≤ 0x3FFFFFF0)
    (h : ¬ ((2 : BitVec 32).toNat * M.toNat + (1 : BitVec 32).toNat) % 2 ^ 32 < b.toNat) :
    b.toNat ≤ 2 * M.toNat + 1 := by
  rw [show (2 : BitVec 32).toNat = 2 from rfl, show (1 : BitVec 32).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (by omega)] at h
  exact Nat.le_of_not_lt h

private theorem bv32_mul2_add1_toNat {i lim : BitVec 32}
    (hi : i.toNat < lim.toNat) (hlim : lim.toNat ≤ 0x3FFFFFFF) :
    (2 * (i + 1) : BitVec 32).toNat = 2 * (i.toNat + 1) := by
  rw [BitVec.toNat_mul, BitVec.toNat_add, show (2 : BitVec 32).toNat = 2 from rfl,
    show (1 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

private theorem kpos_add1_lt64 {k : Nat} {nw : BitVec 64} (hk : k < nw.toNat) : k + 1 < 2 ^ 64 :=
  Nat.lt_of_le_of_lt hk nw.isLt

private theorem loop_inv_step {P : Nat → Prop} {n : Nat}
    (hprev : ∀ k < n, P k) (hcur : P n) : ∀ k < n + 1, P k := fun k hk =>
  (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk)).elim (hprev k) (fun h => h ▸ hcur)

private theorem getD_set_self {α : Type} (d : α) (xs : List α) {i : Nat} (v : α)
    (hi : i < xs.length) : (xs.set i v).getD i d = v := by
  rw [getD_set_nat d xs i v hi]; simp only [↓reduceIte]

private theorem getD_set_other {α : Type} (d : α) (xs : List α) {i k : Nat} (v : α)
    (hi : i < xs.length) (hlt : k < i) : (xs.set i v).getD k d = xs.getD k d := by
  rw [getD_set_nat d xs i v hi]; simp only [Nat.ne_of_lt hlt, ↓reduceIte]

private theorem getD_eq_getElem {α : Type} (d : α) (xs : List α) {i : Nat} (hi : i < xs.length) :
    xs.getD i d = xs[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem arCtxLengthsOk_copy {s s' : ArCtxState} (h : ArCtxLengthsOk s)
    (h1 : s'.g_lmask = s.g_lmask := by rfl) (h2 : s'.g_tin = s.g_tin := by rfl)
    (h3 : s'.g_tto = s.g_tto := by rfl) (h4 : s'.tm = s.tm := by rfl)
    (h5 : s'.ts = s.ts := by rfl) (h6 : s'.tl = s.tl := by rfl)
    (h7 : s'.th = s.th := by rfl) (h8 : s'.pool = s.pool := by rfl)
    (h9 : s'.g_outs = s.g_outs := by rfl) (h10 : s'.g_innet = s.g_innet := by rfl)
    (h11 : s'.g_inneg = s.g_inneg := by rfl) (h12 : s'.g_lnode = s.g_lnode := by rfl)
    (h13 : s'.g_vs = s.g_vs := by rfl) : ArCtxLengthsOk s' :=
  ⟨h1 ▸ h.1, h2 ▸ h.2, h3 ▸ h.3, h4 ▸ h.4, h5 ▸ h.5, h6 ▸ h.6, h7 ▸ h.7,
   h8 ▸ h.8, h9 ▸ h.9, h10 ▸ h.10, h11 ▸ h.11, h12 ▸ h.12, h13 ▸ h.13⟩

private theorem arCtx_set_pos_set_pos (r : ArCtx) (p1 p2 : BitVec 64) :
    (r.set_pos p1).set_pos p2 = r.set_pos p2 := by cases r; rfl

private theorem arCtx_set_pos_eq_self {r : ArCtx} {p : BitVec 64} (h : r.pos = p) :
    r.set_pos p = r := by cases r; dsimp only at h; subst h; rfl

private theorem bytes_to_arCtxMem_frame {cx : BitVec 64} {r : ArCtx} {s : ArCtxState}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (bytes cx r.toBytes ⋆ R) m)
    (hr : r = s.toArCtx) (hl : ArCtxLengthsOk s) : (arCtxMem cx s ⋆ R) m := by
  rw [hr] at hm; exact sep_mono (fun m0 h0 => arCtxMem_of_bytes_rule cx s hl m0 h0) hm

private theorem bytes_to_arCtxMem_toState {cx : BitVec 64} {r : ArCtx}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (bytes cx r.toBytes ⋆ R) m) :
    (arCtxMem cx (toArCtxState r) ⋆ R) m :=
  bytes_to_arCtxMem_frame hm (toArCtx_toArCtxState r).symm (arCtxLengthsOk_toArCtxState r)

/-- Direct `bytes cx r.toBytes` step for `ar_next_word` without dependent tuple matchers. -/
private theorem wp_ar_next_word_bytes {Γ : LeanQbe.T.Env}
    (hNW : Γ.Has "ar_next_word" arNextWordSpec)
    {cx : BitVec 64} {r : ArCtx} {k : Nat} {artBytes : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [.bool, i32]} {X : XPost}
    (hk_lt : k + 1 < 2 ^ 64) (hr_pos : r.pos = BitVec.ofNat 64 k)
    (hart : r.art.toNat + artBytes.length < 2 ^ 64) (hnw : 4 * r.nw.toNat ≤ artBytes.length)
    (hm : (bytes cx r.toBytes ⋆ (bytes r.art artBytes ⋆ R)) m)
    (hQ : ∀ (ok : Bool) (v : BitVec 32) (m' : Mem 64),
      (ok = true → k < r.nw.toNat ∧ v = BitVec.ofNat 32 (wordAt artBytes k) ∧
        (bytes cx (r.set_pos (BitVec.ofNat 64 (k + 1))).toBytes ⋆
          (bytes r.art artBytes ⋆ R)) m') →
      (ok = false → ¬ k < r.nw.toNat ∧
        (bytes cx r.toBytes ⋆ (bytes r.art artBytes ⋆ R)) m') →
      Q (ok, v, ⟨⟩) m') :
    Γ "ar_next_word" [i64] [.bool, i32] (cx, ⟨⟩) m Q X := by
  let s := toArCtxState r
  have hpos_nat : s.pos.toNat = k := by
    change r.pos.toNat = k; rw [hr_pos, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hm_s : (arCtxMem cx s ⋆ bytes s.art artBytes ⋆ R) m := by
    rw [sep_assoc]; exact bytes_to_arCtxMem_toState hm
  refine hNW (cx, ⟨⟩) m Q X ⟨s, artBytes, R, hart, hnw, hm_s, fun ok v s' m' hif hm' => ?_⟩
  refine hQ ok v m' (fun hok => ?_) (fun hok => ?_)
  · by_cases hlt : s.pos.toNat < s.nw.toNat
    · simp only [hlt, ↓reduceIte] at hif; rcases hif with ⟨_, hv, rfl⟩
      have hpos1 : s.pos + 1 = BitVec.ofNat 64 (k + 1) := BitVec.eq_of_toNat_eq (by
        change (r.pos + 1).toNat = _
        simp only [hr_pos, BitVec.toNat_add, BitVec.toNat_ofNat,
          show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)])
      have hm1 : (arCtxMem cx { s with pos := s.pos + 1 } ⋆ (bytes r.art artBytes ⋆ R)) m' := by
        rw [← sep_assoc]; exact hm'
      have hm_b := sep_mono (fun m0 h0 => (arCtxMem_to_bytes_rule cx _ m0 h0).2) hm1
      rw [← toArCtx_set_pos, toArCtx_toArCtxState, hpos1] at hm_b
      exact ⟨hpos_nat ▸ hlt, hpos_nat ▸ hv, hm_b⟩
    · simp only [hlt, ↓reduceIte] at hif; exact absurd hok (by rw [hif.1]; decide)
  · by_cases hlt : s.pos.toNat < s.nw.toNat <;> simp only [hlt, ↓reduceIte] at hif
    · exact absurd hok (by rw [hif.1]; decide)
    · rcases hif with ⟨_, _, rfl⟩
      have hm1 : (arCtxMem cx s ⋆ (bytes r.art artBytes ⋆ R)) m' := by
        rw [← sep_assoc]; exact hm'
      have hm_b := sep_mono (fun m0 h0 => (arCtxMem_to_bytes_rule cx _ m0 h0).2) hm1
      rw [toArCtx_toArCtxState] at hm_b; exact ⟨hpos_nat ▸ hlt, hm_b⟩

/-- Direct `bytes cx (rBase.set_pos k).toBytes` step when `k < rBase.nw.toNat` is known. -/
private theorem wp_ar_next_word_known_bytes {Γ : LeanQbe.T.Env}
    (hNW : Γ.Has "ar_next_word" arNextWordSpec)
    {cx art : BitVec 64} {rBase : ArCtx} {k : Nat} {artBytes : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [.bool, i32]} {X : XPost}
    (hk_lt : k + 1 < 2 ^ 64) (hr_art : rBase.art = art)
    (hart : art.toNat + artBytes.length < 2 ^ 64) (hnw : 4 * rBase.nw.toNat ≤ artBytes.length)
    (hk : k < rBase.nw.toNat)
    (hm : (bytes cx (rBase.set_pos (BitVec.ofNat 64 k)).toBytes ⋆ (bytes art artBytes ⋆ R)) m)
    (hQ : ∀ (v : BitVec 32) (m' : Mem 64), v = BitVec.ofNat 32 (wordAt artBytes k) →
      (bytes cx (rBase.set_pos (BitVec.ofNat 64 (k + 1))).toBytes ⋆
        (bytes art artBytes ⋆ R)) m' → Q (true, v, ⟨⟩) m') :
    Γ "ar_next_word" [i64] [.bool, i32] (cx, ⟨⟩) m Q X := by
  have hm' : (bytes cx (rBase.set_pos (BitVec.ofNat 64 k)).toBytes ⋆
      (bytes (rBase.set_pos (BitVec.ofNat 64 k)).art artBytes ⋆ R)) m := by
    change (bytes cx _ ⋆ (bytes rBase.art _ ⋆ R)) m; rwa [hr_art]
  refine wp_ar_next_word_bytes (r := rBase.set_pos (BitVec.ofNat 64 k)) hNW hk_lt rfl
    (by change rBase.art.toNat + _ < _; rwa [hr_art]) hnw hm' fun ok v m' ht hf => ?_
  cases ok
  · exact absurd hk (hf rfl).1
  · obtain ⟨_, hv, hm1⟩ := ht rfl; rw [arCtx_set_pos_set_pos] at hm1
    change (bytes cx _ ⋆ (bytes rBase.art _ ⋆ R)) m' at hm1; rw [hr_art] at hm1
    exact hQ v m' hv hm1

private abbrev AllocStep (w prevTop pX nextTop : BitVec 64) (sz : Nat) : Prop :=
  (pX = 0#64 ∧ nextTop = prevTop) ∨
    (pX ≠ 0#64 ∧ pX = w + BitVec.ofNat 64 (align8 prevTop.toNat) ∧
      nextTop.toNat = align8 prevTop.toNat + sz)

private theorem allocStep_ok {w prevTop pX nextTop : BitVec 64} {sz : Nat}
    (h : AllocStep w prevTop pX nextTop sz) (hne : pX ≠ 0#64) :
    pX = w + BitVec.ofNat 64 (align8 prevTop.toNat) ∧
      nextTop.toNat = align8 prevTop.toNat + sz := by
  rcases h with ⟨rfl, _⟩ | ⟨_, hp, ht⟩; · exact absurd rfl hne
  · exact ⟨hp, ht⟩

/-- Direct `bytes cx r.toBytes` step for sequential `ar_aalloc` calls (`O(1)` AST growth). -/
private theorem ar_aalloc_bytes_step (Γ : LeanQbe.T.Env)
    (hAlloc : Γ.Has "ar_aalloc" arAallocSpec)
    {cx nbytes w wlen top : BitVec 64} {r : ArCtx} {baseTop : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hrw : r.w = w) (hrwl : r.wlen = wlen) (hrt : r.top = top)
    (hwpos : 0 < w.toNat) (hfit : w.toNat + wlen.toNat < 2 ^ 64)
    (hbase : baseTop ≤ top.toNat) (htop : top.toNat ≤ wlen.toNat)
    (hm : (bytes cx r.toBytes ⋆ (region (w + BitVec.ofNat 64 baseTop) (top.toNat - baseTop) ⋆
      (region (w + top) (wlen.toNat - top.toNat) ⋆ R))) m)
    (hk : ∀ (ret newTop : BitVec 64) (m' : Mem 64),
      baseTop ≤ newTop.toNat → newTop.toNat ≤ wlen.toNat →
      AllocStep w top ret newTop nbytes.toNat →
      (bytes cx (r.set_top newTop).toBytes ⋆
        (region (w + BitVec.ofNat 64 baseTop) (newTop.toNat - baseTop) ⋆
         (region (w + newTop) (wlen.toNat - newTop.toNat) ⋆ R))) m' →
      Q (ret, ⟨⟩) m') :
    Γ "ar_aalloc" [i64, i64] [i64] (cx, nbytes, ⟨⟩) m Q X := by
  let s := toArCtxState r
  have hsw : s.w = w := hrw; have hswl : s.wlen = wlen := hrwl; have hst : s.top = top := hrt
  have hm_s : (arCtxMem cx s ⋆ (region (s.w + BitVec.ofNat 64 baseTop) (s.top.toNat - baseTop) ⋆
      (region (s.w + s.top) (s.wlen.toNat - s.top.toNat) ⋆ R))) m := by
    rw [hsw, hswl, hst]; exact bytes_to_arCtxMem_toState hm
  refine ar_aalloc_seq_step Γ hAlloc (s := s) (baseTop := baseTop) (R := R)
    (hsw ▸ hwpos) (hsw ▸ hswl ▸ hfit) (hst ▸ hbase) (hst ▸ hswl ▸ htop) hm_s ?_
  intro ret newTop m' hb ht hstep hm'
  have hm_b0 := sep_mono (fun m0 h0 => (arCtxMem_to_bytes_rule cx _ m0 h0).2) hm'
  rw [← toArCtx_set_top, toArCtx_toArCtxState, hsw, hswl] at hm_b0
  exact hk ret newTop m' hb (hswl ▸ ht) (hsw ▸ hst ▸ hstep) hm_b0

private theorem art_pre_collapse {cx art w top aigPtr olitPtr : BitVec 64}
    {s' : ArCtxState} {aig : List (BitVec 64)} {olit : List (BitVec 32)} {artBytes : List UInt8}
    {wlen : Nat} {R : Mem 64 → Prop} {m : Mem 64} (hfit : w.toNat + wlen < 2 ^ 64)
    (htop : top.toNat = 776 + 8 * aig.length + 4 * olit.length)
    (hle : top.toNat ≤ wlen) (haig : aigPtr = w + 776#64)
    (hol : olitPtr = w + BitVec.ofNat 64 (776 + 8 * aig.length))
    (hm : (arCtxMem cx s' ⋆ (bytes art artBytes ⋆ (array64 aigPtr aig ⋆
      (array (t := i32) olitPtr olit ⋆ (region (w + top) (wlen - top.toNat) ⋆ R))))) m) :
    (arCtxMem cx s' ⋆ region (w + 776#64) (wlen - 776) ⋆ bytes art artBytes ⋆ R) m :=
  sep_cast (aigArraysPre_collapse hfit htop hle haig hol
    (m := m) (R := arCtxMem cx s' ⋆ bytes art artBytes ⋆ R) (sep_cast hm (by ac_rfl))) (by ac_rfl)

private theorem art_mid_collapse {cx art w top0 top' aigPtr olitPtr : BitVec 64}
    {s' : ArCtxState} {aig : List (BitVec 64)} {olit : List (BitVec 32)} {artBytes : List UInt8}
    {wlen : Nat} {R : Mem 64 → Prop} {m : Mem 64} (hfit : w.toNat + wlen < 2 ^ 64)
    (htop : top0.toNat = 776 + 8 * aig.length + 4 * olit.length)
    (hbt : top0.toNat ≤ top'.toNat) (hle : top'.toNat ≤ wlen) (haig : aigPtr = w + 776#64)
    (hol : olitPtr = w + BitVec.ofNat 64 (776 + 8 * aig.length))
    (hm : (arCtxMem cx s' ⋆ (region (w + BitVec.ofNat 64 top0.toNat) (top'.toNat - top0.toNat) ⋆
      (region (w + top') (wlen - top'.toNat) ⋆ (bytes art artBytes ⋆ (array64 aigPtr aig ⋆
       (array (t := i32) olitPtr olit ⋆ R)))))) m) :
    (arCtxMem cx s' ⋆ region (w + 776#64) (wlen - 776) ⋆ bytes art artBytes ⋆ R) m := by
  have hmerg : (region (w + BitVec.ofNat 64 top0.toNat) (top'.toNat - top0.toNat) ⋆
      region (w + top') (wlen - top'.toNat)) = region (w + top0) (wlen - top0.toNat) := by
    rw [← addr_add_toNat w top', region_merge_offset w hbt hle hfit, addr_add_toNat]
  have hm1 : ((region (w + BitVec.ofNat 64 top0.toNat) (top'.toNat - top0.toNat) ⋆
      region (w + top') (wlen - top'.toNat)) ⋆ (arCtxMem cx s' ⋆ bytes art artBytes ⋆
        array64 aigPtr aig ⋆ array (t := i32) olitPtr olit ⋆ R)) m := sep_cast hm (by ac_rfl)
  rw [hmerg] at hm1
  exact art_pre_collapse hfit htop (Nat.le_trans hbt hle) haig hol (sep_cast hm1 (by ac_rfl))

private theorem art_build_geom {w t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 : BitVec 64}
    {s : ArCtxState} {aigLen O nNets nIn nOut : Nat}
    (htop0 : t0.toNat = 776 + 8 * aigLen + 4 * O) (hs_w : s.w = w)
    (hsB : s.bind = w + BitVec.ofNat 64 (align8 t0.toNat))
    (htB : t1.toNat = align8 t0.toNat + 4 * nNets)
    (hsRo : s.rule_off = w + BitVec.ofNat 64 (align8 t1.toNat))
    (htRo : t2.toNat = align8 t1.toNat + 4 * nNets)
    (hsRn : s.rule_n = w + BitVec.ofNat 64 (align8 t2.toNat))
    (htRn : t3.toNat = align8 t2.toNat + 4 * nNets)
    (hsP : s.partner = w + BitVec.ofNat 64 (align8 t3.toNat))
    (htP : t4.toNat = align8 t3.toNat + 4 * nNets)
    (hsF : s.flipped = w + BitVec.ofNat 64 (align8 t4.toNat))
    (htF : t5.toNat = align8 t4.toNat + nNets)
    (hsIn : s.in_net = w + BitVec.ofNat 64 (align8 t5.toNat))
    (htIn : t6.toNat = align8 t5.toNat + 4 * nIn)
    (hsOu : s.out_ref = w + BitVec.ofNat 64 (align8 t6.toNat))
    (htOu : t7.toNat = align8 t6.toNat + 4 * nOut)
    (hsSn : s.stk_n = w + BitVec.ofNat 64 (align8 t7.toNat))
    (htSn : t8.toNat = align8 t7.toNat + 4 * arTTStk)
    (hsSp : s.stk_p = w + BitVec.ofNat 64 (align8 t8.toNat))
    (htSp : t9.toNat = align8 t8.toNat + 4 * arTTStk)
    (hsMn : s.memo_n = w + BitVec.ofNat 64 (align8 t9.toNat))
    (htMn : t10.toNat = align8 t9.toNat + 4 * arTTMaxAnd)
    (hsMv : s.memo_v = w + BitVec.ofNat 64 (align8 t10.toNat))
    (htMv : t11.toNat = align8 t10.toNat + 8 * arTTMaxAnd)
    (hsD : s.dense = w + BitVec.ofNat 64 (align8 t11.toNat))
    (htD : t12.toNat = align8 t11.toNat + 8 * 128)
    (hsGy : s.gsy = w + BitVec.ofNat 64 (align8 t12.toNat))
    (htGy : t13.toNat = align8 t12.toNat + 4 * 85)
    (hsCl : s.gcl = w + BitVec.ofNat 64 (align8 t13.toNat))
    (htCl : t14.toNat = align8 t13.toNat + 8 * 16)
    (hsCh : s.gch = w + BitVec.ofNat 64 (align8 t14.toNat))
    (htCh : t15.toNat = align8 t14.toNat + 8 * 16)
    (haig : s.aig = w + 776#64) (hol : s.olit = w + BitVec.ofNat 64 (776 + 8 * aigLen)) :
    TablesGeom s aigLen O nNets nIn nOut t15.toNat := by
  have h776 : (776 + 8 * aigLen) % 8 = 0 := by omega
  let b0 := 776 + 8 * aigLen + align8 (4 * O)
  have hm0 : b0 % 8 = 0 := add_mod8_zero h776 (align8_mod (4 * O))
  have ha0 : align8 t0.toNat = b0 := by rw [htop0, align8_add_right h776]
  have hstep : ∀ {p nxt sz off : Nat}, nxt = align8 p + sz → align8 p = off → off % 8 = 0 →
      align8 nxt = off + align8 sz ∧ (off + align8 sz) % 8 = 0 :=
    fun hnxt hp hoff => ⟨by rw [hnxt, hp, align8_add_right hoff], add_mod8_zero hoff (align8_mod _)⟩
  obtain ⟨ha1, hm1⟩ := hstep htB ha0 hm0; obtain ⟨ha2, hm2⟩ := hstep htRo ha1 hm1
  obtain ⟨ha3, hm3⟩ := hstep htRn ha2 hm2; obtain ⟨ha4, hm4⟩ := hstep htP ha3 hm3
  obtain ⟨ha5, hm5⟩ := hstep htF ha4 hm4; obtain ⟨ha6, hm6⟩ := hstep htIn ha5 hm5
  obtain ⟨ha7, _⟩ := hstep htOu ha6 hm6
  have hstk : align8 (4 * arTTStk) = 4 * arTTStk := by simp [arTTStk]; decide
  have ha8 : align8 t8.toNat = align8 t7.toNat + 4 * arTTStk := by
    rw [htSn, align8_add_right (align8_mod _), hstk]
  have ha9 : align8 t9.toNat = align8 t8.toNat + 4 * arTTStk := by
    rw [htSp, align8_add_right (align8_mod _), hstk]
  have ha10 : align8 t10.toNat = align8 t9.toNat + 4 * arTTMaxAnd := by
    rw [htMn, align8_add_right (align8_mod _)]; rfl
  have ha11 : align8 t11.toNat = align8 t10.toNat + 8 * arTTMaxAnd := by
    rw [htMv, align8_add_right (align8_mod _)]; rfl
  have ha12 : align8 t12.toNat = align8 t11.toNat + 8 * 128 := by
    rw [htD, align8_add_right (align8_mod _)]; rfl
  have ha13 : align8 t13.toNat = align8 t12.toNat + align8 (4 * 85) := by
    rw [htGy, align8_add_right (align8_mod _)]
  have ha14 : align8 t14.toNat = align8 t13.toNat + 8 * 16 := by
    rw [htCl, align8_add_right (align8_mod _)]; rfl
  refine ⟨?_, hs_w ▸ haig, hs_w ▸ hol, by rw [hs_w, hsB, ha0],
    by rw [hsRo, hsB, ha1, ha0, addr_add_ofNat],
    by rw [hsRn, hsRo, ha2, ha1, addr_add_ofNat, Nat.add_assoc],
    by rw [hsP, hsRn, ha3, ha2, addr_add_ofNat, Nat.add_assoc],
    by rw [hsF, hsP, ha4, ha3, addr_add_ofNat, Nat.add_assoc],
    by rw [hsIn, hsF, ha5, ha4, addr_add_ofNat, Nat.add_assoc],
    by rw [hsOu, hsIn, ha6, ha5, addr_add_ofNat, Nat.add_assoc],
    by rw [hsSn, hsOu, ha7, ha6, addr_add_ofNat, Nat.add_assoc],
    by rw [hsSp, hsSn, ha8, addr_add_ofNat], by rw [hsMn, hsSp, ha9, addr_add_ofNat],
    by rw [hsMv, hsMn, ha10, addr_add_ofNat], by rw [hsD, hsMv, ha11, addr_add_ofNat],
    by rw [hsGy, hsD, ha12, addr_add_ofNat], by rw [hsCl, hsGy, ha13, addr_add_ofNat],
    by rw [hsCh, hsCl, ha14, addr_add_ofNat]⟩
  rw [htCh, ha14, ha13, ha12, ha11, ha10, ha9, ha8, ha7, tablesEndTop]

/-! ## Postcondition & Phase Contexts -/

private abbrev ArtTruePost (cx art : BitVec 64) (s : ArCtxState) (g : Aig)
    (aig : List (BitVec 64)) (olit : List (BitVec 32)) (artBytes : List UInt8) (R : Mem 64 → Prop)
    (ok : Bool) (m' : Mem 64) : Prop :=
  ok = true ∧ ∃ (s' : ArCtxState)
    (bindArr ruleOff ruleN partnerArr : List (BitVec 32)) (flippedArr : List (BitVec 8))
    (inNetArr outRefArr stkN stkP memoN : List (BitVec 32))
    (memoV dense : List (BitVec 64)) (gsy : List (BitVec 32)) (gcl gch : List (BitVec 64)),
    s'.w = s.w ∧ s'.wlen = s.wlen ∧ s'.art = art ∧ 4 * s'.nw.toNat = artBytes.length ∧
    s'.pos.toNat = 10 + s'.n_nets.toNat + s'.n_in.toNat + s'.n_out.toNat ∧
    s'.pos.toNat ≤ s'.nw.toNat ∧ s'.M = s.M ∧ s'.I = s.I ∧ s'.A = s.A ∧ s'.O = s.O ∧
    s'.n_nets.toNat ≤ 0x3FFFFFFF ∧ s'.spec = BitVec.ofNat 32 (wordAt artBytes 2) ∧
    (s'.spec = 0#32 ∨ s'.spec = 1#32 ∨ s'.spec = 2#32) ∧
    s'.rs_n = 0#32 ∧ s'.rs_ptop = 0#64 ∧ s'.rs_cap = 0#32 ∧ s'.rs_pcap = 0#64 ∧
    s'.ptop = s.ptop ∧ s'.tn = s.tn ∧ s'.qn = s.qn ∧ s'.pc = s.pc ∧ s'.tc = s.tc ∧
    s'.cur_nr = s.cur_nr ∧ s'.top.toNat = tablesEndTop (g.I + 1 + g.ands.length) g.outs.length
      s'.n_nets.toNat s'.n_in.toNat s'.n_out.toNat ∧
    s'.top.toNat ≤ s'.wlen.toNat ∧ TablesGeom s' (g.I + 1 + g.ands.length) g.outs.length
      s'.n_nets.toNat s'.n_in.toNat s'.n_out.toNat s'.top.toNat ∧
    MasksOk s'.modW s'.mlo s'.mhi ∧ BindRep s' g bindArr inNetArr outRefArr ∧
    bindArr.length = s'.n_nets.toNat ∧ ruleOff.length = s'.n_nets.toNat ∧
    ruleN.length = s'.n_nets.toNat ∧ partnerArr.length = s'.n_nets.toNat ∧
    flippedArr.length = s'.n_nets.toNat ∧ inNetArr.length = s'.n_in.toNat ∧
    outRefArr.length = s'.n_out.toNat ∧ stkN.length = arTTStk ∧ stkP.length = arTTStk ∧
    memoN.length = arTTMaxAnd ∧ memoV.length = arTTMaxAnd ∧ dense.length = 128 ∧
    gsy.length = 85 ∧ gcl.length = 16 ∧ gch.length = 16 ∧
    (∀ i < s'.n_nets.toNat, flippedArr.getD i 0#8 = 0#8) ∧
    (∀ σ : Nat → Bool, PartnerRep σ s'.n_nets.toNat partnerArr ∧
      RulesRep s'.modW σ s' ruleOff ruleN [] [] [] []) ∧
    (arCtxMem cx s' ⋆ aigArraysMem s' aig olit ⋆
      netTablesMem s' bindArr ruleOff ruleN partnerArr flippedArr inNetArr outRefArr ⋆
      gateScratchMem s' stkN stkP memoN memoV dense gsy gcl gch ⋆
      region (s'.w + s'.top) (s'.wlen.toNat - s'.top.toNat) ⋆ bytes art artBytes ⋆ R) m'

private abbrev ArtQSpec (cx art : BitVec 64) (s : ArCtxState) (g : Aig)
    (aig : List (BitVec 64)) (olit : List (BitVec 32)) (artBytes : List UInt8) (R : Mem 64 → Prop)
    (Q : Post [.bool]) : Prop :=
  ∀ (ok : Bool) (m' : Mem 64),
    ((ok = false ∧ ∃ s'' : ArCtxState, s''.w = s.w ∧ s''.wlen = s.wlen ∧
        (arCtxMem cx s'' ⋆ region (s.w + 776#64) (s.wlen.toNat - 776) ⋆
          bytes art artBytes ⋆ R) m') ∨
      ArtTruePost cx art s g aig olit artBytes R ok m') → Q (ok, ⟨⟩) m'

private structure ArtPreCtx where
  (cx art art_len : BitVec 64)
  s : ArCtxState
  g : Aig
  aig : List (BitVec 64)
  olit : List (BitVec 32)
  artBytes : List UInt8
  R : Mem 64 → Prop
  Q : Post [.bool]
  hlen_s : ArCtxLengthsOk s
  hwpos : 0 < s.w.toNat
  hfit : s.w.toNat + s.wlen.toNat < 2 ^ 64
  htop_pre : s.top.toNat = 776 + 8 * (g.I + 1 + g.ands.length) + 4 * g.outs.length
  htop_le : s.top.toNat ≤ s.wlen.toNat
  haig_ptr : s.aig = s.w + 776#64
  hol_ptr : s.olit = s.w + BitVec.ofNat 64 (776 + 8 * (g.I + 1 + g.ands.length))
  hrep : AigRep g aig olit
  hM_le : g.M ≤ 0x3FFFFFF0
  hdims : s.M.toNat = g.M ∧ s.I.toNat = g.I ∧ s.A.toNat = g.ands.length ∧ s.O.toNat = g.outs.length
  hrs0 : s.rs_n = 0#32 ∧ s.rs_ptop = 0#64 ∧ s.rs_cap = 0#32 ∧ s.rs_pcap = 0#64
  hart_len : art_len.toNat = artBytes.length
  hart_fit : art.toNat + artBytes.length < 2 ^ 64
  hQ : ArtQSpec cx art s g aig olit artBytes R Q

private def ArtPreCtx.framePre (P : ArtPreCtx) : Mem 64 → Prop :=
  array64 P.s.aig P.aig ⋆ (array (t := i32) P.s.olit P.olit ⋆
    (region (P.s.w + P.s.top) (P.s.wlen.toNat - P.s.top.toNat) ⋆ P.R))

private def ArtPreCtx.frameMid (P : ArtPreCtx) : Mem 64 → Prop :=
  bytes P.art P.artBytes ⋆ (array64 P.s.aig P.aig ⋆ (array (t := i32) P.s.olit P.olit ⋆ P.R))

private theorem art_pre_fail_bytes (P : ArtPreCtx) (r' : ArCtx)
    (hw' : r'.w = P.s.w) (hwl' : r'.wlen = P.s.wlen) (m' : Mem 64)
    (hm' : (bytes P.cx r'.toBytes ⋆ (bytes P.art P.artBytes ⋆ P.framePre)) m') :
    P.Q (false, ⟨⟩) m' :=
  P.hQ false m' (Or.inl ⟨rfl, toArCtxState r', hw', hwl', art_pre_collapse P.hfit
    (by rw [P.htop_pre, P.hrep.aig_len, P.hrep.olit_len]) P.htop_le P.haig_ptr
    (by rw [P.hol_ptr, P.hrep.aig_len]) (bytes_to_arCtxMem_toState hm')⟩)

private theorem art_mid_fail_bytes (P : ArtPreCtx) (r' : ArCtx) (top' : BitVec 64) (m' : Mem 64)
    (hw' : r'.w = P.s.w) (hwl' : r'.wlen = P.s.wlen)
    (hbt : P.s.top.toNat ≤ top'.toNat) (hle : top'.toNat ≤ P.s.wlen.toNat)
    (hm' : (bytes P.cx r'.toBytes ⋆
      (region (P.s.w + BitVec.ofNat 64 P.s.top.toNat) (top'.toNat - P.s.top.toNat) ⋆
       (region (P.s.w + top') (P.s.wlen.toNat - top'.toNat) ⋆ P.frameMid))) m') :
    P.Q (false, ⟨⟩) m' :=
  P.hQ false m' (Or.inl ⟨rfl, toArCtxState r', hw', hwl', art_mid_collapse P.hfit
    (by rw [P.htop_pre, P.hrep.aig_len, P.hrep.olit_len]) hbt hle P.haig_ptr
    (by rw [P.hol_ptr, P.hrep.aig_len]) (bytes_to_arCtxMem_toState hm')⟩)

private structure ArtHdrSt (P : ArtPreCtx) where
  (h2 h3 h4 h5 h6 h7 h8 : BitVec 32)
  (mlo mhi : BitVec 64)
  h4nw : 4 * (P.art_len >>> 2).toNat = P.artBytes.length
  hpos_le : 10 + h5.toNat + h3.toNat + h4.toNat ≤ (P.art_len >>> 2).toNat
  hh2_word : h2 = BitVec.ofNat 32 (wordAt P.artBytes 2)
  hspec : h2 = 0#32 ∨ h2 = 1#32 ∨ h2 = 2#32
  hh3_ev : h2 ≠ 2#32 → h3.toNat % 2 = 0 ∧ 2 ≤ h3.toNat
  hh3_I : h3 = P.s.I
  hh3_le : h3.toNat ≤ 0x3FFFFFFF
  hh4_bd : if h2 = 2#32 then h4.toNat % 2 = 0 ∧ 2 ≤ h4.toNat ∧ h4.toNat / 2 ≤ 128
           else 1 ≤ h4.toNat ∧ h4.toNat ≤ 128
  hh4_O : h4 = P.s.O
  hh5_le : h5.toNat ≤ 0x3FFFFFFF
  hmasks : MasksOk (if h2 = 2#32 then h4.toNat / 2 else h4.toNat) mlo mhi

private abbrev ArtHdrSt.mkS1 {P : ArtPreCtx} (H : ArtHdrSt P) : ArCtxState :=
  { P.s with
    art := P.art, nw := P.art_len >>> 2, pos := 10#64, spec := H.h2, n_in := H.h3, n_out := H.h4,
    n_nets := H.h5, n_gates := H.h6, n_cones := H.h7, n_main := H.h8, mlo := H.mlo, mhi := H.mhi }

private abbrev ArtHdrSt.mkSMid {P : ArtPreCtx} (H : ArtHdrSt P)
    (top7 pBind pRoff pRn pPart pFlip pIn pOut : BitVec 64) : ArCtxState :=
  { H.mkS1 with
    top := top7, bind := pBind, rule_off := pRoff, rule_n := pRn, partner := pPart,
    flipped := pFlip, in_net := pIn, out_ref := pOut }

private abbrev ArtHdrSt.mkS2 {P : ArtPreCtx} (H : ArtHdrSt P)
    (top15 pBind pRoff pRn pPart pFlip pIn pOut : BitVec 64)
    (pStkN pStkP pMemN pMemV pDense pGsy pGcl pGch : BitVec 64) : ArCtxState :=
  { H.mkSMid top15 pBind pRoff pRn pPart pFlip pIn pOut with
    stk_n := pStkN, stk_p := pStkP, memo_n := pMemN, memo_v := pMemV,
    dense := pDense, gsy := pGsy, gcl := pGcl, gch := pGch }

private structure ArtLoopSt where
  ok : Bool
  idx : BitVec 32

/-! ## Private Chained Sub-Expressions & Continuation Slices -/

local elab "emit_art_subexprs!" : command => do
  let rep (n : Nat) (s : String) := String.join (List.replicate n s)
  let p0 := "letSkip 2, jnzF, letSkip 1, storeSkip 1, letSkip 3, storeSkip 1, " ++
    "letSkip 1, storeSkip 1" ++ rep 10 ", callSkip 1, jnzT"
  let d1 := "letSkip 1, jnzF, letSkip 1, jnzF, letSkip 1, jnzF, group, body 0, " ++
    "letSkip 2, loadSkip 1, letSkip 1, jnzF, letSkip 1, jnzF" ++
    rep 7 ", letSkip 1, storeSkip 1" ++ ", group, body 0"
  let a2 := ", letSkip 1, loadSkip 1, letSkip 2, callSkip 1, letSkip 1, storeSkip 1"
  let d2 := "letSkip 1, loadSkip 1, letSkip 2, loadSkip 1, letSkip 3, loadSkip 1, " ++
    "letSkip 3, loadSkip 1, letSkip 1, loadSkip 1, letSkip 2, jnzF" ++ rep 4 a2 ++
    ", letSkip 1, loadSkip 1, letSkip 1, callSkip 1, letSkip 1, storeSkip 1" ++ rep 2 a2
  let d3 := "letSkip 2, callSkip 1, letSkip 1, storeSkip 1" ++
    rep 3 ", letSkip 2, callSkip 1, letSkip 1, storeSkip 1" ++
    rep 4 ", letSkip 1, callSkip 1, letSkip 1, storeSkip 1"
  let dA := "letSkip 1, loadSkip 1, letSkip 1, jnzF" ++
    rep 14 ", letSkip 1, loadSkip 1, letSkip 1, jnzF"
  let dB := "group, body 0, letSkip 1, loadSkip 1, letSkip 1, jnzF"
  let dC := "group, body 0, letSkip 1, loadSkip 1, letSkip 1, jnzF"
  let runCmd (cmd : String) : Lean.Elab.Command.CommandElabM Unit := do
    match Lean.Parser.runParserCategory (← Lean.getEnv) `command cmd "<art_subexprs>" with
    | .ok stx => Lean.Elab.Command.elabCommand stx
    | .error err => throwError "emit_art_subexprs!: {err}\n{cmd}"
  for (nm, src, steps) in #[
      ("artHdrChkExpr", "ar_parse_art_header_and_tables_body", p0),
      ("artAlloc1Expr", "artHdrChkExpr", d1), ("artAlloc2Expr", "artAlloc1Expr", d2),
      ("artNullChkExpr", "artAlloc2Expr", d3), ("artLoopAExpr", "artNullChkExpr", dA),
      ("artLoopBExpr", "artLoopAExpr", dB), ("artLoopCExpr", "artLoopBExpr", dC)] do
    runCmd s!"private c0_subexpr! {nm} from {src} at [{steps}]"
  for (nm, src, cutSteps) in #[
      ("artEntrySlice", "ar_parse_art_header_and_tables_body", p0),
      ("artHdrChkSlice", "artHdrChkExpr", d1), ("artAlloc1Slice", "artAlloc1Expr", d2),
      ("artAlloc2Slice", "artAlloc2Expr", d3), ("artNullChkSlice", "artNullChkExpr", dA),
      ("artLoopASlice", "artLoopAExpr", dB), ("artLoopBSlice", "artLoopBExpr", dC)] do
    runCmd s!"private c0_subexpr_slice! {nm} from {src} at [] cut [k at [{cutSteps}]]"

emit_art_subexprs!

private noncomputable def artHdrChkK := artHdrChkExpr
private noncomputable def artAlloc1K := artAlloc1Expr
private noncomputable def artAlloc2K := artAlloc2Expr
private noncomputable def artNullChkK := artNullChkExpr
private noncomputable def artLoopAK := artLoopAExpr

/-! ## Modular Loop WP Theorems (Minimal Framing + Opaque `ArCtx` Cursor) -/

private theorem art_loopC_wp (Γ : LeanQbe.T.Env) (hNW : Γ.Has "ar_next_word" arNextWordSpec)
    {cx art : BitVec 64} {rBase : ArCtx} {h2 h3 h4 h5 : BitVec 32} {g : Aig}
    {bC olit outRefArr : List (BitVec 32)} {artBytes : List UInt8}
    {RF : Mem 64 → Prop} {Q : Post [.bool]} {X : XPost} {m : Mem 64} (okB : Bool)
    (hr_art : rBase.art = art) (hr_spec : rBase.spec = h2) (hr_nout : rBase.n_out = h4)
    (hr_nnets : rBase.n_nets = h5) (hart_fit : art.toNat + artBytes.length < 2 ^ 64)
    (hnw_le : 4 * rBase.nw.toNat ≤ artBytes.length)
    (hpos_le : 10 + h5.toNat + h3.toNat + h4.toNat ≤ rBase.nw.toNat)
    (hO_eq : h4.toNat = g.outs.length) (hol_len : olit.length = g.outs.length)
    (hol_eq : ∀ k < g.outs.length, (olit.getD k 0#32).toNat = g.outs.getD k 0)
    (lb : bC.length = h5.toNat) (lou0 : outRefArr.length = h4.toNat)
    (hFail : ∀ (r' : ArCtx) (ouC : List (BitVec 32)) (m' : Mem 64),
      r'.w = rBase.w → r'.wlen = rBase.wlen → ouC.length = h4.toNat →
      (bytes cx r'.toBytes ⋆ (bytes art artBytes ⋆
        (array (t := i32) rBase.bind bC ⋆ (array (t := i32) rBase.olit olit ⋆
          (array (t := i32) rBase.out_ref ouC ⋆ RF))))) m' → Q (false, ⟨⟩) m')
    (hSucc : ∀ (ouC : List (BitVec 32)) (mC : Mem 64), ouC.length = h4.toNat →
      (∀ k < h4.toNat,
        (h2 = 2#32 ∧ ouC.getD k 0#32 = cNone32 ∧ g.outs.getD k 0 ≤ 1) ∨
        (((ouC.getD k 0#32) >>> 1).toNat < h5.toNat ∧
         let bk := bC.getD ((ouC.getD k 0#32) >>> 1).toNat 0#32
         bk ≠ cNone32 ∧ (bk ^^^ ((ouC.getD k 0#32) &&& 1#32)).toNat = g.outs.getD k 0)) →
      (bytes cx (rBase.set_pos (BitVec.ofNat 64 (10 + h5.toNat + h3.toNat + h4.toNat))).toBytes ⋆
        (bytes art artBytes ⋆ (array (t := i32) rBase.bind bC ⋆
          (array (t := i32) rBase.olit olit ⋆ (array (t := i32) rBase.out_ref ouC ⋆ RF))))) mC →
      Q (true, ⟨⟩) mC)
    (hm0 : (bytes cx (rBase.set_pos (BitVec.ofNat 64 (10 + h5.toNat + h3.toNat))).toBytes ⋆
      (bytes art artBytes ⋆ (array (t := i32) rBase.bind bC ⋆
        (array (t := i32) rBase.olit olit ⋆ (array (t := i32) rBase.out_ref outRefArr ⋆ RF))))) m) :
    wp Γ Q X (artLoopCExpr cx okB) m := by
  have hlb_r : bC.length = rBase.n_nets.toNat := hr_nnets ▸ lb
  refine wp_while_record_mem (α := ArtLoopSt) (fun st => (st.ok, st.idx, ()))
    (fun st => h4.toNat - st.idx.toNat)
    (fun st mC => ∃ ouC : List (BitVec 32), st.idx.toNat ≤ h4.toNat ∧ ouC.length = h4.toNat ∧
      (bytes cx (rBase.set_pos
          (BitVec.ofNat 64 (10 + h5.toNat + h3.toNat + st.idx.toNat))).toBytes ⋆
        (bytes art artBytes ⋆ (array (t := i32) rBase.bind bC ⋆
          (array (t := i32) rBase.olit olit ⋆ (array (t := i32) rBase.out_ref ouC ⋆ RF))))) mC ∧
      (∀ k < st.idx.toNat,
        (h2 = 2#32 ∧ ouC.getD k 0#32 = cNone32 ∧ g.outs.getD k 0 ≤ 1) ∨
        (((ouC.getD k 0#32) >>> 1).toNat < h5.toNat ∧
         let bk := bC.getD ((ouC.getD k 0#32) >>> 1).toNat 0#32
         bk ≠ cNone32 ∧ (bk ^^^ ((ouC.getD k 0#32) &&& 1#32)).toNat = g.outs.getD k 0)))
    (fun JC hJC => by
      conv => arg 4; whnf
      sym =>
        fsteps_nogrp
        ftactic =>
          exact hJC ⟨okB, 0#32⟩ m ⟨outRefArr, Nat.zero_le _, lou0,
            by simpa only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero] using hm0,
            fun _ hk => absurd hk (Nat.not_lt_zero _)⟩)
    (fun JC stC mC hInv hJC => by
      clear hm0 outRefArr lou0; rcases hInv with ⟨ouC, hjC, louC, hmC, hinvC⟩
      let kPos := 10 + h5.toNat + h3.toNat + stC.idx.toNat
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hjC_lt : stC.idx.toNat < h4.toNat := hr_nout ▸ ‹stC.idx.toNat < rBase.n_out.toNat›
            have hk_nw : kPos < rBase.nw.toNat := Nat.lt_of_lt_of_le
              (Nat.add_lt_add_left hjC_lt (10 + h5.toNat + h3.toNat)) hpos_le
            have hk_lt64 : kPos + 1 < 2 ^ 64 := kpos_add1_lt64 hk_nw
            have holj : stC.idx.toNat < olit.length := hol_len ▸ hO_eq ▸ hjC_lt
            have houj : stC.idx.toNat < ouC.length := louC ▸ hjC_lt
            have hjC1 : (stC.idx + 1#32).toNat = stC.idx.toNat + 1 := bv32_add1_toNat hjC_lt
            refine wp_call_of_spec _ _ (wp_ar_next_word_known_bytes hNW hk_lt64 hr_art
              hart_fit hnw_le hk_nw hmC ?_)
            intro r mC' _ hmC_ok; dsimp only [vals, Arg.val] at hmC_ok
            have hfailC : Q (false, ⟨⟩) mC' :=
              hFail (rBase.set_pos (BitVec.ofNat 64 (kPos + 1))) ouC mC' rfl rfl louC hmC_ok
          fsteps
          all_goals ftactic => try exact hfailC
          · ftactic =>
              have hspec2 : h2 = 2#32 := hr_spec ▸ ‹rBase.spec = 2›
              have hol_le1 : g.outs.getD stC.idx.toNat 0 ≤ 1 := by
                have hle1 : (olit[stC.idx.toNat]'holj).toNat ≤ (1 : BitVec 32).toNat :=
                  Nat.le_of_not_lt ‹¬ BitVec.toNat 1 < (olit[stC.idx.toNat]'holj).toNat›
                rwa [← hol_eq stC.idx.toNat (hO_eq ▸ hjC_lt), getD_eq_getElem 0#32 olit holj]
              refine hJC ⟨true, stC.idx + 1#32⟩ _
                (by dsimp only; rw [hjC1]; exact Nat.sub_lt_sub_left hjC_lt (Nat.lt_succ_self _))
                ⟨ouC.set stC.idx.toNat cNone32, by dsimp only; rw [hjC1]; exact hjC_lt,
                 by rw [List.length_set, louC], ?_, ?_⟩
              · rename_i hk_eq _ hm_nxt
                dsimp only
                rw [hjC1, ← Nat.add_assoc, show cNone32 = 4294967295#32 from rfl, ← hk_eq]
                exact hm_nxt
              · dsimp only; rw [hjC1]
                refine loop_inv_step (fun k hk => ?_) ?_
                · rw [getD_set_other 0#32 ouC cNone32 houj hk]; exact hinvC k hk
                · rw [getD_set_self 0#32 ouC cNone32 houj]; exact Or.inl ⟨hspec2, rfl, hol_le1⟩
          · ftactic =>
              have hr_lt : (r >>> 1#32).toNat < h5.toNat :=
                hr_nnets ▸ Nat.lt_of_not_ge ‹¬ rBase.n_nets.toNat ≤ (r >>> OfNat.ofNat 1).toNat›
              have hr_div : (r >>> 1#32).toNat = r.toNat / 2 := FC.Ext.bv32_ushr1_toNat r
              have hbi : r.toNat / 2 < bC.length := lb ▸ hr_div ▸ hr_lt
              have hget_b : bC.getD (r >>> 1#32).toNat 0#32 = bC[r.toNat / 2]'hbi := by
                rw [hr_div, getD_eq_getElem 0#32 bC hbi]
              have hb_ne : bC.getD (r >>> 1#32).toNat 0#32 ≠ cNone32 := by
                rw [hget_b]; exact ‹¬ bC[r.toNat / 2]'hbi = 4294967295›
              have hxor_eq : (bC.getD (r >>> 1#32).toNat 0#32 ^^^ (r &&& 1#32)) =
                  olit.getD stC.idx.toNat 0#32 := by
                rw [hget_b, getD_eq_getElem 0#32 olit holj]
                exact ‹(bC[r.toNat / 2]'hbi ^^^ (r &&& 1)) = olit[stC.idx.toNat]'holj›
              refine hJC ⟨true, stC.idx + 1#32⟩ _
                (by dsimp only; rw [hjC1]; exact Nat.sub_lt_sub_left hjC_lt (Nat.lt_succ_self _))
                ⟨ouC.set stC.idx.toNat r, by dsimp only; rw [hjC1]; exact hjC_lt,
                 by rw [List.length_set, louC], ?_, ?_⟩
              · rename_i hk_eq _ hm_nxt
                dsimp only; rw [hjC1, ← Nat.add_assoc, ← hk_eq]; exact hm_nxt
              · dsimp only; rw [hjC1]
                refine loop_inv_step (fun k hk => ?_) ?_
                · rw [getD_set_other 0#32 ouC r houj hk]; exact hinvC k hk
                · rw [getD_set_self 0#32 ouC r houj]
                  refine Or.inr ⟨hr_lt, hb_ne, ?_⟩
                  rw [show (r >>> 1 : BitVec 32).toNat = (r >>> 1#32).toNat from rfl, hxor_eq]
                  exact hol_eq stC.idx.toNat (hO_eq ▸ hjC_lt)
        · fsteps_nogrp
          ftactic =>
            have hjC_eq : stC.idx.toNat = h4.toNat := Nat.le_antisymm hjC
              (Nat.le_of_not_lt (hr_nout ▸ ‹¬ stC.idx.toNat < rBase.n_out.toNat›))
            exact hSucc ouC mC louC (fun k hk => hinvC k (hjC_eq ▸ hk)) (hjC_eq ▸ hmC))

private theorem art_loopB_wp (Γ : LeanQbe.T.Env) (hNW : Γ.Has "ar_next_word" arNextWordSpec)
    {cx art : BitVec 64} {rBase : ArCtx} {h2 h3 h4 h5 : BitVec 32}
    {bC inNetArr : List (BitVec 32)} {artBytes : List UInt8}
    {RF : Mem 64 → Prop} {Q : Post [.bool]} {X : XPost} {m : Mem 64} (okA : Bool)
    (kCont : Val .bool → Expr Val Cont [.bool])
    (hr_art : rBase.art = art) (hr_spec : rBase.spec = h2) (hr_nin : rBase.n_in = h3)
    (hr_nnets : rBase.n_nets = h5) (hh3_le : h3.toNat ≤ 0x3FFFFFFF)
    (hart_fit : art.toNat + artBytes.length < 2 ^ 64)
    (hnw_le : 4 * rBase.nw.toNat ≤ artBytes.length)
    (hpos_le : 10 + h5.toNat + h3.toNat + h4.toNat ≤ rBase.nw.toNat)
    (lb : bC.length = h5.toNat) (lin0 : inNetArr.length = h3.toNat)
    (hFail : ∀ (r' : ArCtx) (inC : List (BitVec 32)) (m' : Mem 64),
      r'.w = rBase.w → r'.wlen = rBase.wlen → inC.length = h3.toNat →
      (bytes cx r'.toBytes ⋆ (bytes art artBytes ⋆
        (array (t := i32) rBase.bind bC ⋆ (array (t := i32) rBase.in_net inC ⋆ RF)))) m' →
      Q (false, ⟨⟩) m')
    (hCont : ∀ (okB : Bool) (inC : List (BitVec 32)) (mB : Mem 64), inC.length = h3.toNat →
      (∀ k < h3.toNat, (h2 = 2#32 ∧ inC.getD k 0#32 = cNone32) ∨
        ((inC.getD k 0#32).toNat < h5.toNat ∧
         (bC.getD (inC.getD k 0#32).toNat 0#32).toNat = 2 * (k + 1))) →
      (bytes cx (rBase.set_pos (BitVec.ofNat 64 (10 + h5.toNat + h3.toNat))).toBytes ⋆
        (bytes art artBytes ⋆ (array (t := i32) rBase.bind bC ⋆
          (array (t := i32) rBase.in_net inC ⋆ RF)))) mB →
      wp Γ Q X (kCont okB) mB)
    (hm0 : (bytes cx (rBase.set_pos (BitVec.ofNat 64 (10 + h5.toNat))).toBytes ⋆
      (bytes art artBytes ⋆ (array (t := i32) rBase.bind bC ⋆
        (array (t := i32) rBase.in_net inNetArr ⋆ RF)))) m) :
    wp Γ Q X (artLoopBSlice cx okA kCont) m := by
  have hlb_r : bC.length = rBase.n_nets.toNat := hr_nnets ▸ lb
  refine wp_while_record_mem (α := ArtLoopSt) (fun st => (st.ok, st.idx, ()))
    (fun st => h3.toNat - st.idx.toNat)
    (fun st mB => ∃ inC : List (BitVec 32), st.idx.toNat ≤ h3.toNat ∧ inC.length = h3.toNat ∧
      (bytes cx (rBase.set_pos (BitVec.ofNat 64 (10 + h5.toNat + st.idx.toNat))).toBytes ⋆
        (bytes art artBytes ⋆ (array (t := i32) rBase.bind bC ⋆
          (array (t := i32) rBase.in_net inC ⋆ RF)))) mB ∧
      (∀ k < st.idx.toNat, (h2 = 2#32 ∧ inC.getD k 0#32 = cNone32) ∨
        ((inC.getD k 0#32).toNat < h5.toNat ∧
         (bC.getD (inC.getD k 0#32).toNat 0#32).toNat = 2 * (k + 1))))
    (fun JB hJB => by
      conv => arg 4; whnf
      sym =>
        fsteps_nogrp
        ftactic =>
          exact hJB ⟨okA, 0#32⟩ m ⟨inNetArr, Nat.zero_le _, lin0,
            by simpa only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero] using hm0,
            fun _ hk => absurd hk (Nat.not_lt_zero _)⟩)
    (fun JB stB mB hInv hJB => by
      clear hm0 inNetArr lin0; rcases hInv with ⟨inC, hiB, linC, hmB, hinvB⟩
      let kPos := 10 + h5.toNat + stB.idx.toNat
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hiB_lt : stB.idx.toNat < h3.toNat := hr_nin ▸ ‹stB.idx.toNat < rBase.n_in.toNat›
            have hk_nw : kPos < rBase.nw.toNat := Nat.lt_of_lt_of_le
              (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hiB_lt (10 + h5.toNat))
                (Nat.le_add_right _ h4.toNat)) hpos_le
            have hk_lt64 : kPos + 1 < 2 ^ 64 := kpos_add1_lt64 hk_nw
            have hini : stB.idx.toNat < inC.length := linC ▸ hiB_lt
            have hiB1 : (stB.idx + 1#32).toNat = stB.idx.toNat + 1 := bv32_add1_toNat hiB_lt
            refine wp_call_of_spec _ _ (wp_ar_next_word_known_bytes hNW hk_lt64 hr_art
              hart_fit hnw_le hk_nw hmB ?_)
            intro v mB' _ hmB_ok; dsimp only [vals, Arg.val] at hmB_ok
            have hfailB : Q (false, ⟨⟩) mB' :=
              hFail (rBase.set_pos (BitVec.ofNat 64 (kPos + 1))) inC mB' rfl rfl linC hmB_ok
          fsteps
          all_goals ftactic => try exact hfailB
          · ftactic =>
              have hspec2 : h2 = 2#32 := hr_spec ▸ ‹rBase.spec = 2›
              refine hJB ⟨true, stB.idx + 1#32⟩ _
                (by dsimp only; rw [hiB1]; exact Nat.sub_lt_sub_left hiB_lt (Nat.lt_succ_self _))
                ⟨inC.set stB.idx.toNat cNone32, by dsimp only; rw [hiB1]; exact hiB_lt,
                 by rw [List.length_set, linC], ?_, ?_⟩
              · rename_i hk_eq _ hm_nxt
                dsimp only
                rw [hiB1, ← Nat.add_assoc, show cNone32 = 4294967295#32 from rfl, ← hk_eq]
                exact hm_nxt
              · dsimp only; rw [hiB1]
                refine loop_inv_step (fun k hk => ?_) ?_
                · rw [getD_set_other 0#32 inC cNone32 hini hk]; exact hinvB k hk
                · rw [getD_set_self 0#32 inC cNone32 hini]; exact Or.inl ⟨hspec2, rfl⟩
          · ftactic =>
              have hv_lt : v.toNat < h5.toNat :=
                hr_nnets ▸ Nat.lt_of_not_ge ‹¬ rBase.n_nets.toNat ≤ v.toNat›
              have hbv_eq : (bC.getD v.toNat 0#32).toNat = 2 * (stB.idx.toNat + 1) := by
                have hb_get : bC.getD v.toNat 0#32 = 2 * (stB.idx + 1) := by
                  rw [getD_eq_getElem 0#32 bC (lb ▸ hv_lt)]
                  exact ‹bC[v.toNat]'(lb ▸ hv_lt) = 2 * (stB.idx + 1)›
                rw [hb_get, bv32_mul2_add1_toNat hiB_lt hh3_le]
              refine hJB ⟨true, stB.idx + 1#32⟩ _
                (by dsimp only; rw [hiB1]; exact Nat.sub_lt_sub_left hiB_lt (Nat.lt_succ_self _))
                ⟨inC.set stB.idx.toNat v, by dsimp only; rw [hiB1]; exact hiB_lt,
                 by rw [List.length_set, linC], ?_, ?_⟩
              · rename_i hk_eq _ hm_nxt
                dsimp only; rw [hiB1, ← Nat.add_assoc, ← hk_eq]; exact hm_nxt
              · dsimp only; rw [hiB1]
                refine loop_inv_step (fun k hk => ?_) ?_
                · rw [getD_set_other 0#32 inC v hini hk]; exact hinvB k hk
                · rw [getD_set_self 0#32 inC v hini]; exact Or.inr ⟨hv_lt, hbv_eq⟩
        · ftactic =>
            have hiB_eq : stB.idx.toNat = h3.toNat := Nat.le_antisymm hiB
              (Nat.le_of_not_lt (hr_nin ▸ ‹¬ stB.idx.toNat < rBase.n_in.toNat›))
            exact hCont stB.ok inC mB linC (fun k hk => hinvB k (hiB_eq ▸ hk)) (hiB_eq ▸ hmB))

private theorem art_loopA_wp (Γ : LeanQbe.T.Env) (hNW : Γ.Has "ar_next_word" arNextWordSpec)
    {cx art : BitVec 64} {rBase : ArCtx} {h3 h4 h5 : BitVec 32} {M_nat : Nat}
    {bindArr ruleOff ruleN partnerArr : List (BitVec 32)} {flippedArr : List (BitVec 8)}
    {artBytes : List UInt8} {RF : Mem 64 → Prop} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    (ok9 : Bool) (kCont : Val .bool → Expr Val Cont [.bool])
    (hr_art : rBase.art = art) (hr_nnets : rBase.n_nets = h5)
    (hr_M : rBase.M.toNat = M_nat) (hM_le : M_nat ≤ 0x3FFFFFF0)
    (hart_fit : art.toNat + artBytes.length < 2 ^ 64)
    (hnw_le : 4 * rBase.nw.toNat ≤ artBytes.length)
    (hpos_le : 10 + h5.toNat + h3.toNat + h4.toNat ≤ rBase.nw.toNat)
    (hb0 : bindArr.length = h5.toNat) (hro0 : ruleOff.length = h5.toNat)
    (hrn0 : ruleN.length = h5.toNat) (hp0 : partnerArr.length = h5.toNat)
    (hf0 : flippedArr.length = h5.toNat)
    (hFail : ∀ (r' : ArCtx) (bC roC rnC pC : List (BitVec 32)) (fC : List (BitVec 8)) (m' : Mem 64),
      r'.w = rBase.w → r'.wlen = rBase.wlen →
      bC.length = h5.toNat → roC.length = h5.toNat → rnC.length = h5.toNat →
      pC.length = h5.toNat → fC.length = h5.toNat →
      (bytes cx r'.toBytes ⋆ (bytes art artBytes ⋆
        (array (t := i32) rBase.bind bC ⋆ (array (t := i32) rBase.rule_off roC ⋆
          (array (t := i32) rBase.rule_n rnC ⋆ (array (t := i32) rBase.partner pC ⋆
            (array (t := i8) rBase.flipped fC ⋆ RF))))))) m' → Q (false, ⟨⟩) m')
    (hCont : ∀ (okA : Bool) (bC roC rnC pC : List (BitVec 32)) (fC : List (BitVec 8)) (mA : Mem 64),
      bC.length = h5.toNat → roC.length = h5.toNat → rnC.length = h5.toNat →
      pC.length = h5.toNat → fC.length = h5.toNat →
      (∀ k < h5.toNat,
        (bC.getD k 0#32 ≠ cNone32 → (bC.getD k 0#32).toNat ≤ 2 * M_nat + 1) ∧
        rnC.getD k 0#32 = cNone32 ∧ pC.getD k 0#32 = cNone32 ∧ fC.getD k 0#8 = 0#8) →
      (bytes cx (rBase.set_pos (BitVec.ofNat 64 (10 + h5.toNat))).toBytes ⋆
        (bytes art artBytes ⋆ (array (t := i32) rBase.bind bC ⋆
          (array (t := i32) rBase.rule_off roC ⋆ (array (t := i32) rBase.rule_n rnC ⋆
            (array (t := i32) rBase.partner pC ⋆ (array (t := i8) rBase.flipped fC ⋆ RF))))))) mA →
      wp Γ Q X (kCont okA) mA)
    (hm0 : (bytes cx (rBase.set_pos (BitVec.ofNat 64 (10 + 0))).toBytes ⋆
      (bytes art artBytes ⋆ (array (t := i32) rBase.bind bindArr ⋆
        (array (t := i32) rBase.rule_off ruleOff ⋆ (array (t := i32) rBase.rule_n ruleN ⋆
          (array (t := i32) rBase.partner partnerArr ⋆
            (array (t := i8) rBase.flipped flippedArr ⋆ RF))))))) m) :
    wp Γ Q X (artLoopASlice cx ok9 kCont) m := by
  refine wp_while_record_mem (α := ArtLoopSt) (fun st => (st.ok, st.idx, ()))
    (fun st => h5.toNat - st.idx.toNat)
    (fun st mA => ∃ (bC roC rnC pC : List (BitVec 32)) (fC : List (BitVec 8)),
      st.idx.toNat ≤ h5.toNat ∧ bC.length = h5.toNat ∧ roC.length = h5.toNat ∧
      rnC.length = h5.toNat ∧ pC.length = h5.toNat ∧ fC.length = h5.toNat ∧
      (bytes cx (rBase.set_pos (BitVec.ofNat 64 (10 + st.idx.toNat))).toBytes ⋆
        (bytes art artBytes ⋆ (array (t := i32) rBase.bind bC ⋆
          (array (t := i32) rBase.rule_off roC ⋆ (array (t := i32) rBase.rule_n rnC ⋆
            (array (t := i32) rBase.partner pC ⋆ (array (t := i8) rBase.flipped fC ⋆ RF))))))) mA ∧
      (∀ k < st.idx.toNat,
        (bC.getD k 0#32 ≠ cNone32 → (bC.getD k 0#32).toNat ≤ 2 * M_nat + 1) ∧
        rnC.getD k 0#32 = cNone32 ∧ pC.getD k 0#32 = cNone32 ∧ fC.getD k 0#8 = 0#8))
    (fun JA hJA => by
      conv => arg 4; whnf
      sym =>
        fsteps_nogrp
        ftactic =>
          exact hJA ⟨ok9, 0#32⟩ m ⟨bindArr, ruleOff, ruleN, partnerArr, flippedArr,
            Nat.zero_le _, hb0, hro0, hrn0, hp0, hf0, hm0,
            fun _ hk => absurd hk (Nat.not_lt_zero _)⟩)
    (fun JA stA mA hInv hJA => by
      clear hm0 bindArr ruleOff ruleN partnerArr flippedArr hb0 hro0 hrn0 hp0 hf0
      rcases hInv with ⟨bC, roC, rnC, pC, fC, hiA, lb, lro, lrn, lp, lf, hmA, hinvA⟩
      let kPos := 10 + stA.idx.toNat
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hiA_lt : stA.idx.toNat < h5.toNat :=
              hr_nnets ▸ ‹stA.idx.toNat < rBase.n_nets.toNat›
            have ⟨hbi, hrni, hroi, hpi, hfi⟩ :
                stA.idx.toNat < bC.length ∧ stA.idx.toNat < rnC.length ∧
                stA.idx.toNat < roC.length ∧ stA.idx.toNat < pC.length ∧
                stA.idx.toNat < fC.length :=
              ⟨lb ▸ hiA_lt, lrn ▸ hiA_lt, lro ▸ hiA_lt, lp ▸ hiA_lt, lf ▸ hiA_lt⟩
            have hiA1 : (stA.idx + 1#32).toNat = stA.idx.toNat + 1 := bv32_add1_toNat hiA_lt
            have hk_nw : kPos < rBase.nw.toNat := Nat.lt_of_lt_of_le
              (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hiA_lt 10)
                (Nat.le_trans (Nat.le_add_right _ h3.toNat) (Nat.le_add_right _ h4.toNat))) hpos_le
            have hk_lt64 : kPos + 1 < 2 ^ 64 := kpos_add1_lt64 hk_nw
            refine wp_call_of_spec _ _ (wp_ar_next_word_known_bytes hNW hk_lt64 hr_art
              hart_fit hnw_le hk_nw hmA ?_)
            intro b mA' _ hmA_ok; dsimp only [vals, Arg.val] at hmA_ok
            have hfailA : Q (false, ⟨⟩) mA' :=
              hFail (rBase.set_pos (BitVec.ofNat 64 (kPos + 1))) bC roC rnC pC fC mA' rfl rfl
                lb lro lrn lp lf hmA_ok
          fsteps_nogrp
          ftactic =>
            clear hmA
            refine wp_join_group (fun _ mJ1 =>
              (b ≠ cNone32 → b.toNat ≤ 2 * M_nat + 1) ∧ mJ1 = mA') ?_ ?_
            · intro J1 _ _ ⟨hb_ok, rfl⟩; clear hfailA
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine hJA ⟨true, stA.idx + 1#32⟩ _
                    (by dsimp only; rw [hiA1]
                        exact Nat.sub_lt_sub_left hiA_lt (Nat.lt_succ_self _))
                    ⟨bC.set stA.idx.toNat b, roC.set stA.idx.toNat 0#32,
                     rnC.set stA.idx.toNat cNone32, pC.set stA.idx.toNat cNone32,
                     fC.set stA.idx.toNat 0#8, by dsimp only; rw [hiA1]; exact hiA_lt,
                     by rw [List.length_set, lb], by rw [List.length_set, lro],
                     by rw [List.length_set, lrn], by rw [List.length_set, lp],
                     by rw [List.length_set, lf], ?_, ?_⟩
                  · rename_i h_b _ _ _ _ h_rn _ _ _ _ h_ro _ _ _ _ h_p _ _ _ _ h_f _ hmA_nxt
                    dsimp only
                    rw [hiA1, ← Nat.add_assoc, show cNone32 = 4294967295#32 from rfl,
                      ← h_b, ← h_ro, ← h_rn, ← h_p, ← h_f]
                    exact hmA_nxt
                  · dsimp only; rw [hiA1]
                    refine loop_inv_step (fun k hk => ?_) ?_
                    · rw [getD_set_other 0#32 bC b hbi hk, getD_set_other 0#32 rnC cNone32 hrni hk,
                        getD_set_other 0#32 pC cNone32 hpi hk, getD_set_other 0#8 fC 0#8 hfi hk]
                      exact hinvA k hk
                    · rw [getD_set_self 0#32 bC b hbi, getD_set_self 0#32 rnC cNone32 hrni,
                        getD_set_self 0#32 pC cNone32 hpi, getD_set_self 0#8 fC 0#8 hfi]
                      exact ⟨hb_ok, rfl, rfl, rfl⟩
            · intro J1 hJ1; clear hJA hinvA
              sym =>
                fsteps_nogrp
                all_goals ftactic => try exact hfailA
                · ftactic =>
                    exact ⟨fun _ => hr_M ▸ bv32_le_2M1 (hr_M.symm ▸ hM_le) ‹_›, rfl⟩
                · ftactic => exact ⟨fun h => absurd ‹b = 4294967295› h, rfl⟩
        · ftactic =>
            have hiA_eq : stA.idx.toNat = h5.toNat := Nat.le_antisymm hiA
              (Nat.le_of_not_lt (hr_nnets ▸ ‹¬ stA.idx.toNat < rBase.n_nets.toNat›))
            exact hCont stA.ok bC roC rnC pC fC mA lb lro lrn lp lf
              (fun k hk => hinvA k (hiA_eq ▸ hk)) (hiA_eq ▸ hmA))

/-! ## Table Collapse, Final Postcondition & Loop Chaining -/

private theorem art_tables_fail (P : ArtPreCtx) (H : ArtHdrSt P) (s2 : ArCtxState)
    {top15 : BitVec 64} {bC roC rnC pC inC ouC stkN stkP memoN : List (BitVec 32)}
    {fC : List (BitVec 8)} {memoV dense : List (BitVec 64)} {gsy : List (BitVec 32)}
    {gcl gch : List (BitVec 64)} {r' : ArCtx} {m' : Mem 64}
    (hs2_w : s2.w = P.s.w) (hs2_wl : s2.wlen = P.s.wlen)
    (hgeom : TablesGeom s2 (P.g.I + 1 + P.g.ands.length) P.g.outs.length
      H.h5.toNat H.h3.toNat H.h4.toNat top15.toNat)
    (h776 : 776 ≤ top15.toNat) (ht15 : top15.toNat ≤ P.s.wlen.toNat)
    (lb : bC.length = H.h5.toNat) (lro : roC.length = H.h5.toNat) (lrn : rnC.length = H.h5.toNat)
    (lp : pC.length = H.h5.toNat) (lf : fC.length = H.h5.toNat) (lin : inC.length = H.h3.toNat)
    (lou : ouC.length = H.h4.toNat) (hsn : stkN.length = arTTStk) (hsp : stkP.length = arTTStk)
    (hmn : memoN.length = arTTMaxAnd) (hmv : memoV.length = arTTMaxAnd) (hd : dense.length = 128)
    (hgy : gsy.length = 85) (hcl : gcl.length = 16) (hch : gch.length = 16)
    (hw' : r'.w = P.s.w) (hwl' : r'.wlen = P.s.wlen)
    (hm : (bytes P.cx r'.toBytes ⋆ (bytes P.art P.artBytes ⋆
      aigArraysMem s2 P.aig P.olit ⋆ netTablesMem s2 bC roC rnC pC fC inC ouC ⋆
      gateScratchMem s2 stkN stkP memoN memoV dense gsy gcl gch ⋆
      region (s2.w + BitVec.ofNat 64 top15.toNat) (s2.wlen.toNat - top15.toNat) ⋆ P.R)) m') :
    P.Q (false, ⟨⟩) m' := by
  have hm3 := tables_collapse_avail hgeom h776 (hs2_wl ▸ ht15)
    (hs2_w ▸ hs2_wl ▸ P.hfit) P.hrep.aig_len P.hrep.olit_len
    lb lro lrn lp lf lin lou hsn hsp hmn hmv hd hgy hcl hch
    (R := arCtxMem P.cx (toArCtxState r') ⋆ bytes P.art P.artBytes ⋆ P.R) (m := m')
    (sep_cast (bytes_to_arCtxMem_toState hm) (by ac_rfl))
  rw [hs2_w, hs2_wl] at hm3
  exact P.hQ false m' (Or.inl ⟨rfl, toArCtxState r', hw', hwl', sep_cast hm3 (by ac_rfl)⟩)

private theorem art_build_true_post (P : ArtPreCtx) (H : ArtHdrSt P)
    {top15 : BitVec 64} {s2 : ArCtxState} {r2 : ArCtx}
    {bC roC rnC pC inC ouC stkN stkP memoN : List (BitVec 32)} {fC : List (BitVec 8)}
    {memoV dense : List (BitVec 64)} {gsy : List (BitVec 32)} {gcl gch : List (BitVec 64)}
    {mC : Mem 64} (hs2_len : ArCtxLengthsOk s2) (hr2 : r2 = s2.toArCtx)
    (hs2_def : s2 = H.mkS2 top15 s2.bind s2.rule_off s2.rule_n s2.partner s2.flipped
      s2.in_net s2.out_ref s2.stk_n s2.stk_p s2.memo_n s2.memo_v s2.dense s2.gsy s2.gcl s2.gch)
    (ht15 : top15.toNat ≤ P.s.wlen.toNat)
    (hgeom : TablesGeom s2 (P.g.I + 1 + P.g.ands.length) P.g.outs.length
      H.h5.toNat H.h3.toNat H.h4.toNat top15.toNat)
    (lb : bC.length = H.h5.toNat) (lro : roC.length = H.h5.toNat) (lrn : rnC.length = H.h5.toNat)
    (lp : pC.length = H.h5.toNat) (lf : fC.length = H.h5.toNat) (linC : inC.length = H.h3.toNat)
    (louC : ouC.length = H.h4.toNat) (hsn : stkN.length = arTTStk) (hsp : stkP.length = arTTStk)
    (hmn : memoN.length = arTTMaxAnd) (hmv : memoV.length = arTTMaxAnd) (hd : dense.length = 128)
    (hgy : gsy.length = 85) (hcl : gcl.length = 16) (hch : gch.length = 16)
    (hinvA : ∀ k < H.h5.toNat,
      (bC.getD k 0#32 ≠ cNone32 → (bC.getD k 0#32).toNat ≤ 2 * P.g.M + 1) ∧
      rnC.getD k 0#32 = cNone32 ∧ pC.getD k 0#32 = cNone32 ∧ fC.getD k 0#8 = 0#8)
    (hinvB : ∀ k < H.h3.toNat, (H.h2 = 2#32 ∧ inC.getD k 0#32 = cNone32) ∨
      ((inC.getD k 0#32).toNat < H.h5.toNat ∧
       (bC.getD (inC.getD k 0#32).toNat 0#32).toNat = 2 * (k + 1)))
    (hinvC : ∀ k < H.h4.toNat,
      (H.h2 = 2#32 ∧ ouC.getD k 0#32 = cNone32 ∧ P.g.outs.getD k 0 ≤ 1) ∨
      (((ouC.getD k 0#32) >>> 1).toNat < H.h5.toNat ∧
       let bk := bC.getD ((ouC.getD k 0#32) >>> 1).toNat 0#32
       bk ≠ cNone32 ∧ (bk ^^^ ((ouC.getD k 0#32) &&& 1#32)).toNat = P.g.outs.getD k 0))
    (hmC : (bytes P.cx (r2.set_pos
        (BitVec.ofNat 64 (10 + H.h5.toNat + H.h3.toNat + H.h4.toNat))).toBytes ⋆
      (aigArraysMem s2 P.aig P.olit ⋆ netTablesMem s2 bC roC rnC pC fC inC ouC ⋆
       gateScratchMem s2 stkN stkP memoN memoV dense gsy gcl gch ⋆
       region (s2.w + s2.top) (s2.wlen.toNat - s2.top.toNat) ⋆ bytes P.art P.artBytes ⋆ P.R)) mC) :
    P.Q (true, ⟨⟩) mC := by
  let finPos := BitVec.ofNat 64 (10 + H.h5.toNat + H.h3.toNat + H.h4.toNat)
  let sFin : ArCtxState := { s2 with pos := finPos }
  have hsFin_len : ArCtxLengthsOk sFin := arCtxLengthsOk_copy hs2_len
  have hm_fin0 := bytes_to_arCtxMem_frame (r := r2.set_pos finPos) (s := sFin) hmC
    (by rw [hr2, toArCtx_set_pos]) hsFin_len
  have hm_fin : (arCtxMem P.cx sFin ⋆ aigArraysMem sFin P.aig P.olit ⋆
      netTablesMem sFin bC roC rnC pC fC inC ouC ⋆
      gateScratchMem sFin stkN stkP memoN memoV dense gsy gcl gch ⋆
      region (sFin.w + sFin.top) (sFin.wlen.toNat - sFin.top.toNat) ⋆
      bytes P.art P.artBytes ⋆ P.R) mC := sep_cast hm_fin0 (by ac_rfl)
  obtain ⟨hs2_w, hs2_wl, hs2_art, hs2_nw, hs2_M, hs2_I, hs2_A, hs2_O, hs2_spec, hs2_nin,
      hs2_nout, hs2_nnets, hs2_top, hptop, htn, hqn, hpc, htc, hcnr⟩ :
      s2.w = P.s.w ∧ s2.wlen = P.s.wlen ∧ s2.art = P.art ∧ s2.nw = P.art_len >>> 2 ∧
      s2.M = P.s.M ∧ s2.I = P.s.I ∧ s2.A = P.s.A ∧ s2.O = P.s.O ∧ s2.spec = H.h2 ∧
      s2.n_in = H.h3 ∧ s2.n_out = H.h4 ∧ s2.n_nets = H.h5 ∧ s2.top = top15 ∧
      s2.ptop = P.s.ptop ∧ s2.tn = P.s.tn ∧ s2.qn = P.s.qn ∧ s2.pc = P.s.pc ∧
      s2.tc = P.s.tc ∧ s2.cur_nr = P.s.cur_nr := by
    rw [hs2_def]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl⟩
  have h10_lt : 10 + H.h5.toNat + H.h3.toNat + H.h4.toNat < 2 ^ 64 := by
    have := H.h5.isLt; have := H.h3.isLt; have := H.h4.isLt; omega
  have hsFin_pos :
      sFin.pos.toNat = 10 + sFin.n_nets.toNat + sFin.n_in.toNat + sFin.n_out.toNat := by
    change finPos.toNat = 10 + s2.n_nets.toNat + s2.n_in.toNat + s2.n_out.toNat
    rw [hs2_nnets, hs2_nin, hs2_nout, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h10_lt]
  have hsFin_top : sFin.top.toNat = tablesEndTop (P.g.I + 1 + P.g.ands.length) P.g.outs.length
      sFin.n_nets.toNat sFin.n_in.toNat sFin.n_out.toNat := by
    change s2.top.toNat = _; rw [hs2_top, hs2_nnets, hs2_nin, hs2_nout]; exact hgeom.top_eq
  have hsFin_geom : TablesGeom sFin (P.g.I + 1 + P.g.ands.length) P.g.outs.length
      sFin.n_nets.toNat sFin.n_in.toNat sFin.n_out.toNat sFin.top.toNat := by
    rw [show sFin.n_nets = H.h5 from hs2_nnets, show sFin.n_in = H.h3 from hs2_nin,
      show sFin.n_out = H.h4 from hs2_nout, show sFin.top = top15 from hs2_top]
    exact ⟨hgeom.top_eq, hgeom.aig_eq, hgeom.olit_eq, hgeom.bind_eq, hgeom.rule_off_eq,
      hgeom.rule_n_eq, hgeom.partner_eq, hgeom.flipped_eq, hgeom.in_net_eq, hgeom.out_ref_eq,
      hgeom.stk_n_eq, hgeom.stk_p_eq, hgeom.memo_n_eq, hgeom.memo_v_eq, hgeom.dense_eq,
      hgeom.gsy_eq, hgeom.gcl_eq, hgeom.gch_eq⟩
  have hI3 : H.h3.toNat = P.g.I := by rw [← P.hdims.2.1, H.hh3_I]
  have hO4 : H.h4.toNat = P.g.outs.length := by rw [← P.hdims.2.2.2, H.hh4_O]
  have hmodW_eq : sFin.modW = if H.h2 = 2#32 then H.h4.toNat / 2 else H.h4.toNat := by
    dsimp only [ArCtxState.modW]; change (if s2.spec = 2#32 then s2.n_out.toNat / 2 else _) = _
    rw [hs2_spec, hs2_nout]
  have hmodW_bd : 1 ≤ sFin.modW ∧ sFin.modW ≤ 128 := by
    rw [hmodW_eq]; have hbd := H.hh4_bd
    by_cases hc2 : H.h2 = 2#32 <;> simp only [hc2, ↓reduceIte] at hbd ⊢ <;> omega
  have hbindRep : BindRep sFin P.g bC inC ouC :=
    ⟨hs2_nnets ▸ H.hh5_le, hs2_nnets ▸ Nat.le_of_eq lb.symm,
     fun v hv hne => (hinvA v (hs2_nnets ▸ hv)).1 hne, hs2_spec ▸ H.hspec,
     hs2_nin ▸ Nat.le_of_eq linC.symm, hs2_nin ▸ hI3,
     fun hns => hI3 ▸ H.hh3_ev (hs2_spec ▸ hns),
     fun i hi => by
       change s2.spec = _ ∧ _ ∨ _; rw [hs2_spec, hs2_nnets]; exact hinvB i (hs2_nin ▸ hi),
     hs2_nout ▸ Nat.le_of_eq louC.symm, hs2_nout ▸ hO4,
     fun hs2' => by
       have hbd := H.hh4_bd; simp only [hs2_spec ▸ hs2', ↓reduceIte] at hbd; exact hO4 ▸ hbd.1,
     hmodW_bd,
     fun j hj => by
       change s2.spec = _ ∧ _ ∨ _; rw [hs2_spec, hs2_nnets]; exact hinvC j (hs2_nout ▸ hj)⟩
  have hmasks : MasksOk sFin.modW sFin.mlo sFin.mhi := by
    rw [hmodW_eq]; change MasksOk _ s2.mlo s2.mhi; rw [hs2_def]; exact H.hmasks
  have hrs : sFin.rs_n = 0#32 ∧ sFin.rs_ptop = 0#64 ∧ sFin.rs_cap = 0#32 ∧ sFin.rs_pcap = 0#64 := by
    change s2.rs_n = _ ∧ s2.rs_ptop = _ ∧ s2.rs_cap = _ ∧ s2.rs_pcap = _
    rw [hs2_def]; exact P.hrs0
  refine P.hQ true mC (Or.inr ⟨rfl, sFin, bC, roC, rnC, pC, fC, inC, ouC,
    stkN, stkP, memoN, memoV, dense, gsy, gcl, gch,
    hs2_w, hs2_wl, hs2_art, hs2_nw ▸ H.h4nw, hsFin_pos,
    by rw [hsFin_pos, show sFin.n_nets = H.h5 from hs2_nnets, show sFin.n_in = H.h3 from hs2_nin,
      show sFin.n_out = H.h4 from hs2_nout, show sFin.nw = P.art_len >>> 2 from hs2_nw]
       exact H.hpos_le,
    hs2_M, hs2_I, hs2_A, hs2_O, hs2_nnets ▸ H.hh5_le, hs2_spec ▸ H.hh2_word, hs2_spec ▸ H.hspec,
    hrs.1, hrs.2.1, hrs.2.2.1, hrs.2.2.2, hptop, htn, hqn, hpc, htc, hcnr, hsFin_top,
    by change s2.top.toNat ≤ s2.wlen.toNat; rw [hs2_top, hs2_wl]; exact ht15,
    hsFin_geom, hmasks, hbindRep,
    hs2_nnets ▸ lb, hs2_nnets ▸ lro, hs2_nnets ▸ lrn, hs2_nnets ▸ lp, hs2_nnets ▸ lf,
    hs2_nin ▸ linC, hs2_nout ▸ louC, hsn, hsp, hmn, hmv, hd, hgy, hcl, hch,
    fun i hi => (hinvA i (hs2_nnets ▸ hi)).2.2.2,
    fun _ => ⟨⟨hs2_nnets ▸ Nat.le_of_eq lp.symm,
      fun v hv hne => absurd (hinvA v (hs2_nnets ▸ hv)).2.2.1 hne⟩,
      ⟨hs2_nnets ▸ Nat.le_of_eq lro.symm, hs2_nnets ▸ Nat.le_of_eq lrn.symm,
       by rw [hrs.1, hrs.2.2.1]; exact Nat.le_refl _,
       by rw [hrs.2.1, hrs.2.2.2]; exact Nat.le_refl _,
       by rw [hrs.2.2.1]; exact Nat.le_refl _, by rw [hrs.2.2.1]; exact Nat.le_refl _,
       by rw [hrs.2.2.1]; exact Nat.le_refl _, by rw [hrs.2.2.2]; exact Nat.le_refl _,
       fun _ hi => absurd (hrs.1 ▸ hi) (Nat.not_lt_zero _),
       fun v hv hne => absurd (hinvA v (hs2_nnets ▸ hv)).2.1 hne⟩⟩, hm_fin⟩)

private theorem art_loops_chain_wp (Γ : LeanQbe.T.Env) (hNW : Γ.Has "ar_next_word" arNextWordSpec)
    (P : ArtPreCtx) (H : ArtHdrSt P) (ok9 : Bool) {top15 : BitVec 64} {s2 : ArCtxState} {r2 : ArCtx}
    {X : XPost} {m_s2 : Mem 64}
    (hs2_len : ArCtxLengthsOk s2) (hr2 : r2 = s2.toArCtx)
    (hs2_def : s2 = H.mkS2 top15 s2.bind s2.rule_off s2.rule_n s2.partner s2.flipped
      s2.in_net s2.out_ref s2.stk_n s2.stk_p s2.memo_n s2.memo_v s2.dense s2.gsy s2.gcl s2.gch)
    (hb15 : P.s.top.toNat ≤ top15.toNat) (ht15 : top15.toNat ≤ P.s.wlen.toNat)
    (hgeom : TablesGeom s2 (P.g.I + 1 + P.g.ands.length) P.g.outs.length
      H.h5.toNat H.h3.toNat H.h4.toNat top15.toNat)
    (hm_s2 : (bytes P.cx r2.toBytes ⋆
      (region (P.s.w + BitVec.ofNat 64 P.s.top.toNat) (top15.toNat - P.s.top.toNat) ⋆
       (region (P.s.w + top15) (P.s.wlen.toNat - top15.toNat) ⋆ P.frameMid))) m_s2) :
    wp Γ P.Q X (artLoopAK P.cx ok9) m_s2 := by
  have hs2_w : s2.w = P.s.w := by rw [hs2_def]
  have hs2_wl : s2.wlen = P.s.wlen := by rw [hs2_def]
  have hs2_top : s2.top = top15 := by rw [hs2_def]
  have hm_for_pop : (array64 P.s.aig P.aig ⋆ (array (t := i32) P.s.olit P.olit ⋆
      (region (P.s.w + P.s.top) (top15.toNat - P.s.top.toNat) ⋆
        (bytes P.cx r2.toBytes ⋆ region (P.s.w + top15) (P.s.wlen.toNat - top15.toNat) ⋆
          bytes P.art P.artBytes ⋆ P.R)))) m_s2 := by
    dsimp only [ArtPreCtx.frameMid] at hm_s2; rw [addr_add_toNat] at hm_s2
    exact sep_cast hm_s2 (by ac_rfl)
  clear hm_s2
  obtain ⟨bindArr, ruleOff, ruleN, partnerArr, flippedArr, inNetArr, outRefArr, stkN, stkP,
      memoN, memoV, dense, gsy, gcl, gch, hb_len, hro_len, hrn_len, hp_len, hf_len, hin_len,
      hout_len, hsn_len, hsp_len, hmn_len, hmv_len, hd_len, hgy_len, hcl_len, hch_len, hm_pop⟩ :=
    art_tables_pop_alloc (s0 := P.s) (s := s2) hgeom (Nat.le_of_lt top15.isLt) P.htop_pre hs2_w
      (by rw [hs2_def]) (by rw [hs2_def]) P.hol_ptr P.hrep.olit_len (aig := P.aig) (m := m_s2)
      (R := bytes P.cx r2.toBytes ⋆ region (P.s.w + top15) (P.s.wlen.toNat - top15.toNat) ⋆
        bytes P.art P.artBytes ⋆ P.R) hm_for_pop
  clear hm_for_pop
  let padTail : Mem 64 → Prop :=
    array64 s2.aig P.aig ⋆
    region (s2.olit + BitVec.ofNat 64 (4 * P.g.outs.length))
      (align8 (4 * P.g.outs.length) - 4 * P.g.outs.length) ⋆
    region (s2.bind + BitVec.ofNat 64 (4 * H.h5.toNat))
      (align8 (4 * H.h5.toNat) - 4 * H.h5.toNat) ⋆
    region (s2.rule_off + BitVec.ofNat 64 (4 * H.h5.toNat))
      (align8 (4 * H.h5.toNat) - 4 * H.h5.toNat) ⋆
    region (s2.rule_n + BitVec.ofNat 64 (4 * H.h5.toNat))
      (align8 (4 * H.h5.toNat) - 4 * H.h5.toNat) ⋆
    region (s2.partner + BitVec.ofNat 64 (4 * H.h5.toNat))
      (align8 (4 * H.h5.toNat) - 4 * H.h5.toNat) ⋆
    region (s2.flipped + BitVec.ofNat 64 H.h5.toNat) (align8 H.h5.toNat - H.h5.toNat) ⋆
    region (s2.in_net + BitVec.ofNat 64 (4 * H.h3.toNat))
      (align8 (4 * H.h3.toNat) - 4 * H.h3.toNat) ⋆
    region (s2.out_ref + BitVec.ofNat 64 (4 * H.h4.toNat))
      (align8 (4 * H.h4.toNat) - 4 * H.h4.toNat) ⋆
    gateScratchMem s2 stkN stkP memoN memoV dense gsy gcl gch ⋆
    region (s2.w + top15) (s2.wlen.toNat - top15.toNat) ⋆ P.R
  have hpack_eq : ∀ (bC roC rnC pC inC ouC : List (BitVec 32)) (fC : List (BitVec 8)),
      bC.length = H.h5.toNat → roC.length = H.h5.toNat → rnC.length = H.h5.toNat →
      pC.length = H.h5.toNat → fC.length = H.h5.toNat →
      inC.length = H.h3.toNat → ouC.length = H.h4.toNat →
      (aigArraysMem s2 P.aig P.olit ⋆ netTablesMem s2 bC roC rnC pC fC inC ouC ⋆
        gateScratchMem s2 stkN stkP memoN memoV dense gsy gcl gch ⋆
        region (s2.w + top15) (s2.wlen.toNat - top15.toNat) ⋆ P.R) =
      (array (t := i32) s2.bind bC ⋆ (array (t := i32) s2.rule_off roC ⋆
        array (t := i32) s2.rule_n rnC ⋆ array (t := i32) s2.partner pC ⋆
        array (t := i8) s2.flipped fC) ⋆ array (t := i32) s2.in_net inC ⋆
        array (t := i32) s2.out_ref ouC ⋆ array (t := i32) s2.olit P.olit ⋆ padTail) := by
    intro bC roC rnC pC inC ouC fC lb lro lrn lp lf lin lou
    dsimp only [padTail, aigArraysMem, netTablesMem]
    simp only [fc_arrayPad, Ty.bytes, Ty.size, Nat.reduceDiv, Nat.reduceAdd, Nat.one_mul,
      P.hrep.olit_len, lb, lro, lrn, lp, lf, lin, lou]
    ac_rfl
  obtain ⟨hr2_art, hr2_spec, hr2_nin, hr2_nout, hr2_nnets, hr2_nw, hr2_M, hr2_w, hr2_wl, hr2_pos,
      hb_p, hro_p, hrn_p, hp_p, hf_p, hin_p, hou_p, hol_p⟩ :
      r2.art = P.art ∧ r2.spec = H.h2 ∧ r2.n_in = H.h3 ∧ r2.n_out = H.h4 ∧ r2.n_nets = H.h5 ∧
      r2.nw = P.art_len >>> 2 ∧ r2.M.toNat = P.g.M ∧ r2.w = P.s.w ∧ r2.wlen = P.s.wlen ∧
      r2.pos = BitVec.ofNat 64 (10 + 0) ∧ r2.bind = s2.bind ∧ r2.rule_off = s2.rule_off ∧
      r2.rule_n = s2.rule_n ∧ r2.partner = s2.partner ∧ r2.flipped = s2.flipped ∧
      r2.in_net = s2.in_net ∧ r2.out_ref = s2.out_ref ∧ r2.olit = s2.olit := by
    rw [hr2]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hs2_w, hs2_wl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · change s2.art = _; rw [hs2_def]
    · change s2.spec = _; rw [hs2_def]
    · change s2.n_in = _; rw [hs2_def]
    · change s2.n_out = _; rw [hs2_def]
    · change s2.n_nets = _; rw [hs2_def]
    · change s2.nw = _; rw [hs2_def]
    · change s2.M.toNat = _; rw [hs2_def]; exact P.hdims.1
    · change s2.pos = _; rw [hs2_def]
  have hr2_pos10 : r2.set_pos (BitVec.ofNat 64 (10 + 0)) = r2 := arCtx_set_pos_eq_self hr2_pos
  have h776 : 776 ≤ top15.toNat := by have := P.htop_pre; omega
  have hFailCore : ∀ (r' : ArCtx) (bC roC rnC pC inC ouC : List (BitVec 32))
      (fC : List (BitVec 8)) (m' : Mem 64),
      r'.w = r2.w → r'.wlen = r2.wlen →
      bC.length = H.h5.toNat → roC.length = H.h5.toNat → rnC.length = H.h5.toNat →
      pC.length = H.h5.toNat → fC.length = H.h5.toNat →
      inC.length = H.h3.toNat → ouC.length = H.h4.toNat →
      (bytes P.cx r'.toBytes ⋆ (bytes P.art P.artBytes ⋆
        (array (t := i32) s2.bind bC ⋆ (array (t := i32) s2.rule_off roC ⋆
          array (t := i32) s2.rule_n rnC ⋆ array (t := i32) s2.partner pC ⋆
          array (t := i8) s2.flipped fC) ⋆ array (t := i32) s2.in_net inC ⋆
          array (t := i32) s2.out_ref ouC ⋆ array (t := i32) s2.olit P.olit ⋆ padTail))) m' →
      P.Q (false, ⟨⟩) m' :=
      fun r' bC roC rnC pC inC ouC fC m' hw' hwl' lb lro lrn lp lf lin lou hm => by
    rw [← hpack_eq bC roC rnC pC inC ouC fC lb lro lrn lp lf lin lou,
      ← addr_add_toNat s2.w top15] at hm
    exact art_tables_fail P H s2 hs2_w hs2_wl hgeom h776 ht15
      lb lro lrn lp lf lin lou hsn_len hsp_len hmn_len hmv_len hd_len hgy_len hcl_len hch_len
      (hr2_w ▸ hw') (hr2_wl ▸ hwl') (sep_cast hm (by ac_rfl))
  have hm_unp : (bytes P.cx (r2.set_pos (BitVec.ofNat 64 (10 + 0))).toBytes ⋆
      (bytes P.art P.artBytes ⋆ (array (t := i32) r2.bind bindArr ⋆
        (array (t := i32) r2.rule_off ruleOff ⋆ (array (t := i32) r2.rule_n ruleN ⋆
          (array (t := i32) r2.partner partnerArr ⋆ (array (t := i8) r2.flipped flippedArr ⋆
            (array (t := i32) s2.in_net inNetArr ⋆ array (t := i32) s2.out_ref outRefArr ⋆
              array (t := i32) s2.olit P.olit ⋆ padTail)))))))) m_s2 := by
    rw [hr2_pos10, hb_p, hro_p, hrn_p, hp_p, hf_p]; rw [← hs2_w, ← hs2_wl] at hm_pop
    have hm1 : (bytes P.cx r2.toBytes ⋆ (bytes P.art P.artBytes ⋆
        (aigArraysMem s2 P.aig P.olit ⋆
          netTablesMem s2 bindArr ruleOff ruleN partnerArr flippedArr inNetArr outRefArr ⋆
          gateScratchMem s2 stkN stkP memoN memoV dense gsy gcl gch ⋆
          region (s2.w + top15) (s2.wlen.toNat - top15.toNat) ⋆ P.R))) m_s2 :=
      sep_cast hm_pop (by ac_rfl)
    rw [hpack_eq bindArr ruleOff ruleN partnerArr inNetArr outRefArr flippedArr
      hb_len hro_len hrn_len hp_len hf_len hin_len hout_len] at hm1
    exact sep_cast hm1 (by ac_rfl)
  clear hm_pop
  refine FC.Ext.wp_congr_expr (artLoopASlice_eq P.cx ok9) ?_
  refine art_loopA_wp Γ hNW (h3 := H.h3) (h4 := H.h4) (h5 := H.h5) (M_nat := P.g.M)
    ok9 (artLoopBExpr P.cx) hr2_art hr2_nnets hr2_M P.hM_le P.hart_fit
    (hr2_nw.symm ▸ Nat.le_of_eq H.h4nw) (hr2_nw.symm ▸ H.hpos_le)
    hb_len hro_len hrn_len hp_len hf_len
    (fun r' bC roC rnC pC fC m' hw' hwl' lb lro lrn lp lf hmA => by
      rw [hb_p, hro_p, hrn_p, hp_p, hf_p] at hmA
      exact hFailCore r' bC roC rnC pC inNetArr outRefArr fC m' hw' hwl'
        lb lro lrn lp lf hin_len hout_len (sep_cast hmA (by ac_rfl)))
    (fun okA bC roC rnC pC fC mA lb lro lrn lp lf hinvA hmA => ?_) hm_unp
  refine FC.Ext.wp_congr_expr (artLoopBSlice_eq P.cx okA) ?_
  let roGrp : Mem 64 → Prop := array (t := i32) s2.rule_off roC ⋆ array (t := i32) s2.rule_n rnC ⋆
    array (t := i32) s2.partner pC ⋆ array (t := i8) s2.flipped fC
  let RFB : Mem 64 → Prop :=
    roGrp ⋆ array (t := i32) s2.out_ref outRefArr ⋆ array (t := i32) s2.olit P.olit ⋆ padTail
  have hmB0 : (bytes P.cx (r2.set_pos (BitVec.ofNat 64 (10 + H.h5.toNat))).toBytes ⋆
      (bytes P.art P.artBytes ⋆ (array (t := i32) r2.bind bC ⋆
        (array (t := i32) r2.in_net inNetArr ⋆ RFB)))) mA := by
    rw [hb_p, hin_p]; rw [hb_p, hro_p, hrn_p, hp_p, hf_p] at hmA
    dsimp only [RFB, roGrp]; exact sep_cast hmA (by ac_rfl)
  refine art_loopB_wp Γ hNW (h2 := H.h2) (h3 := H.h3) (h4 := H.h4) (h5 := H.h5)
    okA (artLoopCExpr P.cx) hr2_art hr2_spec hr2_nin hr2_nnets H.hh3_le P.hart_fit
    (hr2_nw.symm ▸ Nat.le_of_eq H.h4nw) (hr2_nw.symm ▸ H.hpos_le) lb hin_len
    (fun r' inC m' hw' hwl' linC hmB => by
      rw [hb_p, hin_p] at hmB; dsimp only [RFB, roGrp] at hmB
      exact hFailCore r' bC roC rnC pC inC outRefArr fC m' hw' hwl'
        lb lro lrn lp lf linC hout_len (sep_cast hmB (by ac_rfl)))
    (fun okB inC mB linC hinvB hmB => ?_) hmB0
  let RFC : Mem 64 → Prop := roGrp ⋆ array (t := i32) s2.in_net inC ⋆ padTail
  have hmC0 : (bytes P.cx (r2.set_pos (BitVec.ofNat 64 (10 + H.h5.toNat + H.h3.toNat))).toBytes ⋆
      (bytes P.art P.artBytes ⋆ (array (t := i32) r2.bind bC ⋆ (array (t := i32) r2.olit P.olit ⋆
        (array (t := i32) r2.out_ref outRefArr ⋆ RFC))))) mB := by
    rw [hb_p, hol_p, hou_p]; rw [hb_p, hin_p] at hmB
    dsimp only [RFB, RFC] at hmB ⊢; exact sep_cast hmB (by ac_rfl)
  refine art_loopC_wp Γ hNW (h2 := H.h2) (h3 := H.h3) (h4 := H.h4) (h5 := H.h5) (g := P.g)
    okB hr2_art hr2_spec hr2_nout hr2_nnets P.hart_fit
    (hr2_nw.symm ▸ Nat.le_of_eq H.h4nw) (hr2_nw.symm ▸ H.hpos_le)
    (by rw [← P.hdims.2.2.2, H.hh4_O]) P.hrep.olit_len P.hrep.olit_eq lb hout_len
    (fun r' ouC m' hw' hwl' louC hmC => by
      rw [hb_p, hol_p, hou_p] at hmC; dsimp only [RFC, roGrp] at hmC
      exact hFailCore r' bC roC rnC pC inC ouC fC m' hw' hwl'
        lb lro lrn lp lf linC louC (sep_cast hmC (by ac_rfl)))
    (fun ouC mC louC hinvC hmC => by
      rw [hb_p, hol_p, hou_p] at hmC; dsimp only [RFC] at hmC
      have hm1 : (bytes P.cx (r2.set_pos
          (BitVec.ofNat 64 (10 + H.h5.toNat + H.h3.toNat + H.h4.toNat))).toBytes ⋆
          (bytes P.art P.artBytes ⋆ (array (t := i32) s2.bind bC ⋆ roGrp ⋆
            array (t := i32) s2.in_net inC ⋆ array (t := i32) s2.out_ref ouC ⋆
            array (t := i32) s2.olit P.olit ⋆ padTail))) mC := sep_cast hmC (by ac_rfl)
      dsimp only [roGrp] at hm1
      rw [← hpack_eq bC roC rnC pC inC ouC fC lb lro lrn lp lf linC louC, ← hs2_top] at hm1
      exact art_build_true_post P H hs2_len hr2 hs2_def ht15 hgeom
        lb lro lrn lp lf linC louC hsn_len hsp_len hmn_len hmv_len hd_len hgy_len hcl_len hch_len
        hinvA hinvB hinvC (sep_cast hm1 (by ac_rfl))) hmC0

/-! ## Pre-Loop Modular Phases (Opaque `ArCtx` Bytes + Sliced Continuations) -/

private theorem art_null_chk_wp (Γ : LeanQbe.T.Env) (hNW : Γ.Has "ar_next_word" arNextWordSpec)
    (P : ArtPreCtx) (H : ArtHdrSt P) (ok9 : Bool) {X : XPost}
    (pBind pRoff pRn pPart pFlip pIn pOut pStkN pStkP pMemN pMemV pDense pGsy pGcl pGch : BitVec 64)
    (top15 : BitVec 64) (hb15 : P.s.top.toNat ≤ top15.toNat) (ht15 : top15.toNat ≤ P.s.wlen.toNat)
    (s2 : ArCtxState) (r2 : ArCtx)
    (hs2_def : s2 = H.mkS2 top15 pBind pRoff pRn pPart pFlip pIn pOut
      pStkN pStkP pMemN pMemV pDense pGsy pGcl pGch)
    (hr2 : r2 = s2.toArCtx)
    (hGeomOf : pBind ≠ 0#64 → pRoff ≠ 0#64 → pRn ≠ 0#64 → pPart ≠ 0#64 → pFlip ≠ 0#64 →
      pIn ≠ 0#64 → pOut ≠ 0#64 → pStkN ≠ 0#64 → pStkP ≠ 0#64 → pMemN ≠ 0#64 → pMemV ≠ 0#64 →
      pDense ≠ 0#64 → pGsy ≠ 0#64 → pGcl ≠ 0#64 → pGch ≠ 0#64 →
      TablesGeom s2 (P.g.I + 1 + P.g.ands.length) P.g.outs.length
        H.h5.toNat H.h3.toNat H.h4.toNat top15.toNat) {m_s2 : Mem 64}
    (hm_s2 : (bytes P.cx r2.toBytes ⋆
      (region (P.s.w + BitVec.ofNat 64 P.s.top.toNat) (top15.toNat - P.s.top.toNat) ⋆
       (region (P.s.w + top15) (P.s.wlen.toNat - top15.toNat) ⋆ P.frameMid))) m_s2) :
    wp Γ P.Q X (artNullChkK P.cx ok9) m_s2 := by
  obtain ⟨hr2_w, hr2_wl, hfb, hfro, hfrn, hfp, hff, hfin, hfou, hfsn, hfsp, hfmn, hfmv, hfd, hfgy,
      hfcl, hfch⟩ :
      r2.w = P.s.w ∧ r2.wlen = P.s.wlen ∧ r2.bind = pBind ∧ r2.rule_off = pRoff ∧
      r2.rule_n = pRn ∧ r2.partner = pPart ∧ r2.flipped = pFlip ∧ r2.in_net = pIn ∧
      r2.out_ref = pOut ∧ r2.stk_n = pStkN ∧ r2.stk_p = pStkP ∧ r2.memo_n = pMemN ∧
      r2.memo_v = pMemV ∧ r2.dense = pDense ∧ r2.gsy = pGsy ∧ r2.gcl = pGcl ∧ r2.gch = pGch := by
    rw [hr2, hs2_def]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl⟩
  have hfail15 : P.Q (false, ⟨⟩) m_s2 :=
    art_mid_fail_bytes P r2 top15 m_s2 hr2_w hr2_wl hb15 ht15 hm_s2
  refine wp_slice_opaque (k0 := artLoopAK P.cx ok9) (artNullChkSlice_eq P.cx ok9)
    fun kNext hkNext => ?_
  sym =>
    fsteps_nogrp
    all_goals ftactic => try exact hfail15
    ftactic =>
      have hgeom := hGeomOf
        (hfb ▸ ‹¬ r2.bind = 0›) (hfro ▸ ‹¬ r2.rule_off = 0›) (hfrn ▸ ‹¬ r2.rule_n = 0›)
        (hfp ▸ ‹¬ r2.partner = 0›) (hff ▸ ‹¬ r2.flipped = 0›) (hfin ▸ ‹¬ r2.in_net = 0›)
        (hfou ▸ ‹¬ r2.out_ref = 0›) (hfsn ▸ ‹¬ r2.stk_n = 0›) (hfsp ▸ ‹¬ r2.stk_p = 0›)
        (hfmn ▸ ‹¬ r2.memo_n = 0›) (hfmv ▸ ‹¬ r2.memo_v = 0›) (hfd ▸ ‹¬ r2.dense = 0›)
        (hfgy ▸ ‹¬ r2.gsy = 0›) (hfcl ▸ ‹¬ r2.gcl = 0›) (hfch ▸ ‹¬ r2.gch = 0›)
      have hs2_len : ArCtxLengthsOk s2 := hs2_def ▸ arCtxLengthsOk_copy P.hlen_s
      have hs2_self : s2 = H.mkS2 top15 s2.bind s2.rule_off s2.rule_n s2.partner s2.flipped
          s2.in_net s2.out_ref s2.stk_n s2.stk_p s2.memo_n s2.memo_v s2.dense s2.gsy s2.gcl
          s2.gch := by rw [hs2_def]
      rw [hkNext.eq]
      exact art_loops_chain_wp Γ hNW P H ok9 hs2_len hr2 hs2_self hb15 ht15 hgeom hm_s2

local macro "art_alloc_b" Γ:ident hAlloc:ident P:ident rCur:ident hrw:ident hrwl:ident hrt:ident
    hbP:ident htP:ident pX:ident topX:ident hbX:ident htX:ident hX:ident hmNext:ident
    setFld:ident rNext:ident : grind =>
  `(grind| (
    fsteps_nogrp
    ftactic =>
      rename_i hmCur
      refine wp_call_of_spec _ _ (ar_aalloc_bytes_step $Γ $hAlloc (r := $rCur)
        (w := ($P).s.w) (wlen := ($P).s.wlen) (baseTop := ($P).s.top.toNat) (R := ($P).frameMid)
        $hrw $hrwl $hrt ($P).hwpos ($P).hfit $hbP $htP hmCur ?_)
      intro $pX $topX _ $hbX $htX $hX $hmNext
      let $rNext : ArCtx := (($rCur).set_top $topX).$setFld $pX))

private theorem arCtx_alloc2_eq {P : ArtPreCtx} {H : ArtHdrSt P} {rMid : ArCtx}
    {top7 top8 top9 top10 top11 top12 top13 top14 top15
      pBind pRoff pRn pPart pFlip pIn pOut
      pStkN pStkP pMemN pMemV pDense pGsy pGcl pGch : BitVec 64}
    (hrMid : rMid = (H.mkSMid top7 pBind pRoff pRn pPart pFlip pIn pOut).toArCtx) :
    (((((((((((((((rMid.set_top top8).set_stk_n pStkN).set_top top9).set_stk_p pStkP).set_top
      top10).set_memo_n pMemN).set_top top11).set_memo_v pMemV).set_top top12).set_dense
      pDense).set_top top13).set_gsy pGsy).set_top top14).set_gcl pGcl).set_top top15).set_gch
      pGch =
      (H.mkS2 top15 pBind pRoff pRn pPart pFlip pIn pOut
        pStkN pStkP pMemN pMemV pDense pGsy pGcl pGch).toArCtx := by
  subst hrMid; rfl

private theorem art_alloc2_wp (Γ : LeanQbe.T.Env)
    (hNW : Γ.Has "ar_next_word" arNextWordSpec) (hAlloc : Γ.Has "ar_aalloc" arAallocSpec)
    (P : ArtPreCtx) (H : ArtHdrSt P) (ok9 : Bool) {X : XPost}
    (pBind pRoff pRn pPart pFlip pIn pOut top1 top2 top3 top4 top5 top6 top7 : BitVec 64)
    (hb7 : P.s.top.toNat ≤ top7.toNat) (ht7 : top7.toNat ≤ P.s.wlen.toNat)
    (hB : AllocStep P.s.w P.s.top pBind top1 (4 * H.h5.toNat))
    (hRo : AllocStep P.s.w top1 pRoff top2 (4 * H.h5.toNat))
    (hRn : AllocStep P.s.w top2 pRn top3 (4 * H.h5.toNat))
    (hPa : AllocStep P.s.w top3 pPart top4 (4 * H.h5.toNat))
    (hFl : AllocStep P.s.w top4 pFlip top5 H.h5.toNat)
    (hIn : AllocStep P.s.w top5 pIn top6 (4 * H.h3.toNat))
    (hOu : AllocStep P.s.w top6 pOut top7 (4 * H.h4.toNat))
    (rMid : ArCtx) (hrMid : rMid = (H.mkSMid top7 pBind pRoff pRn pPart pFlip pIn pOut).toArCtx)
    {m7 : Mem 64} (hm7 : (bytes P.cx rMid.toBytes ⋆
      (region (P.s.w + BitVec.ofNat 64 P.s.top.toNat) (top7.toNat - P.s.top.toNat) ⋆
       (region (P.s.w + top7) (P.s.wlen.toNat - top7.toNat) ⋆ P.frameMid))) m7) :
    wp Γ P.Q X (artAlloc2K P.cx ok9) m7 := by
  have hrw : rMid.w = P.s.w := by rw [hrMid]; rfl
  have hrwl : rMid.wlen = P.s.wlen := by rw [hrMid]; rfl
  have hrt7 : rMid.top = top7 := by rw [hrMid]; rfl
  refine wp_slice_opaque (k0 := artNullChkK P.cx ok9) (artAlloc2Slice_eq P.cx ok9)
    fun kNext hkNext => ?_
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_of_spec _ _ (ar_aalloc_bytes_step Γ hAlloc (r := rMid)
        (w := P.s.w) (wlen := P.s.wlen) (baseTop := P.s.top.toNat) (R := P.frameMid)
        hrw hrwl hrt7 P.hwpos P.hfit hb7 ht7 hm7 ?_)
      intro pStkN top8 _ hb8 ht8 hSn hm8
      let r8 : ArCtx := (rMid.set_top top8).set_stk_n pStkN
    art_alloc_b Γ hAlloc P r8 hrw hrwl rfl hb8 ht8 pStkP top9 hb9 ht9 hSp hm9 set_stk_p r9
    art_alloc_b Γ hAlloc P r9 hrw hrwl rfl hb9 ht9 pMemN top10 hb10 ht10 hMn hm10 set_memo_n r10
    art_alloc_b Γ hAlloc P r10 hrw hrwl rfl hb10 ht10 pMemV top11 hb11 ht11 hMv hm11 set_memo_v r11
    art_alloc_b Γ hAlloc P r11 hrw hrwl rfl hb11 ht11 pDense top12 hb12 ht12 hD hm12 set_dense r12
    art_alloc_b Γ hAlloc P r12 hrw hrwl rfl hb12 ht12 pGsy top13 hb13 ht13 hGy hm13 set_gsy r13
    art_alloc_b Γ hAlloc P r13 hrw hrwl rfl hb13 ht13 pGcl top14 hb14 ht14 hCl hm14 set_gcl r14
    art_alloc_b Γ hAlloc P r14 hrw hrwl rfl hb14 ht14 pGch top15 hb15 ht15 hCh hm15 set_gch r2Raw
    fsteps_nogrp
    ftactic =>
      obtain ⟨s2, hs2_def⟩ : ∃ x : ArCtxState, x = H.mkS2 top15 pBind pRoff pRn pPart pFlip pIn
          pOut pStkN pStkP pMemN pMemV pDense pGsy pGcl pGch := ⟨_, rfl⟩
      have hr2_eq : r2Raw = s2.toArCtx :=
        (arCtx_alloc2_eq hrMid).trans (congrArg ArCtxState.toArCtx hs2_def.symm)
      rw [hkNext.eq]
      rename_i hm_r2
      refine art_null_chk_wp Γ hNW P H ok9 pBind pRoff pRn pPart pFlip pIn pOut
        pStkN pStkP pMemN pMemV pDense pGsy pGcl pGch top15 hb15 ht15 s2 r2Raw hs2_def hr2_eq
        ?_ hm_r2
      intro n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 n15
      rcases allocStep_ok hB n1, allocStep_ok hRo n2, allocStep_ok hRn n3,
        allocStep_ok hPa n4, allocStep_ok hFl n5 with
        ⟨⟨hpB, htB⟩, ⟨hpRo, htRo⟩, ⟨hpRn, htRn⟩, ⟨hpP, htP⟩, ⟨hpF, htF⟩⟩
      rcases allocStep_ok hIn n6, allocStep_ok hOu n7, allocStep_ok hSn n8,
        allocStep_ok hSp n9, allocStep_ok hMn n10 with
        ⟨⟨hpIn, htIn⟩, ⟨hpOu, htOu⟩, ⟨hpSn, htSn⟩, ⟨hpSp, htSp⟩, ⟨hpMn, htMn⟩⟩
      rcases allocStep_ok hMv n11, allocStep_ok hD n12, allocStep_ok hGy n13,
        allocStep_ok hCl n14, allocStep_ok hCh n15 with
        ⟨⟨hpMv, htMv⟩, ⟨hpD, htD⟩, ⟨hpGy, htGy⟩, ⟨hpCl, htCl⟩, ⟨hpCh, htCh⟩⟩
      exact art_build_geom P.htop_pre (by rw [hs2_def])
        (by rw [hs2_def]; exact hpB) htB (by rw [hs2_def]; exact hpRo) htRo
        (by rw [hs2_def]; exact hpRn) htRn (by rw [hs2_def]; exact hpP) htP
        (by rw [hs2_def]; exact hpF) htF (by rw [hs2_def]; exact hpIn) htIn
        (by rw [hs2_def]; exact hpOu) htOu (by rw [hs2_def]; exact hpSn) htSn
        (by rw [hs2_def]; exact hpSp) htSp (by rw [hs2_def]; exact hpMn) htMn
        (by rw [hs2_def]; exact hpMv) htMv (by rw [hs2_def]; exact hpD) htD
        (by rw [hs2_def]; exact hpGy) htGy (by rw [hs2_def]; exact hpCl) htCl
        (by rw [hs2_def]; exact hpCh) htCh
        (by rw [hs2_def]; exact P.haig_ptr) (by rw [hs2_def]; exact P.hol_ptr)

private theorem arCtx_alloc1_eq {P : ArtPreCtx} {H : ArtHdrSt P} {r1 : ArCtx}
    {top1 top2 top3 top4 top5 top6 top7 pBind pRoff pRn pPart pFlip pIn pOut : BitVec 64}
    (hr1 : r1 = H.mkS1.toArCtx) :
    (((((((((((((r1.set_top top1).set_bind pBind).set_top top2).set_rule_off pRoff).set_top
      top3).set_rule_n pRn).set_top top4).set_partner pPart).set_top top5).set_flipped
      pFlip).set_top top6).set_in_net pIn).set_top top7).set_out_ref pOut =
      (H.mkSMid top7 pBind pRoff pRn pPart pFlip pIn pOut).toArCtx := by
  subst hr1; rfl

private theorem art_alloc1_wp (Γ : LeanQbe.T.Env)
    (hNW : Γ.Has "ar_next_word" arNextWordSpec) (hAlloc : Γ.Has "ar_aalloc" arAallocSpec)
    (P : ArtPreCtx) {X : XPost} (ok9 : Bool) (h2 h3 h4 h5 h6 h7 h8 : BitVec 32)
    (mlo mhi : BitVec 64) (h4nw : 4 * (P.art_len >>> 2).toNat = P.artBytes.length)
    (hnw10 : 10 ≤ (P.art_len >>> 2).toNat) (hh2_word : h2 = BitVec.ofNat 32 (wordAt P.artBytes 2))
    (hspec : h2 = 0#32 ∨ h2 = 1#32 ∨ h2 = 2#32)
    (hh3_ev : h2 ≠ 2#32 → h3.toNat % 2 = 0 ∧ 2 ≤ h3.toNat) (hh3_I : h3 = P.s.I)
    (hh4_bd : if h2 = 2#32 then h4.toNat % 2 = 0 ∧ 2 ≤ h4.toNat ∧ h4.toNat / 2 ≤ 128
              else 1 ≤ h4.toNat ∧ h4.toNat ≤ 128)
    (hh4_O : h4 = P.s.O) (hh5_le : h5.toNat ≤ 0x3FFFFFFF)
    (hmasks : MasksOk (if h2 = 2#32 then h4.toNat / 2 else h4.toNat) mlo mhi)
    (r1 : ArCtx)
    (hr1 : r1 = ({ P.s with
      art := P.art, nw := P.art_len >>> 2, pos := 10#64, spec := h2, n_in := h3, n_out := h4,
      n_nets := h5, n_gates := h6, n_cones := h7, n_main := h8, mlo := mlo, mhi := mhi }).toArCtx)
    {mJ : Mem 64} (hmJ : (bytes P.cx r1.toBytes ⋆ (bytes P.art P.artBytes ⋆ P.framePre)) mJ) :
    wp Γ P.Q X (artAlloc1K P.cx ok9) mJ := by
  obtain ⟨hr1_w, hr1_wl, hr1_top, hr1_nn, hr1_ni, hr1_no, hr1_nw, hr1_pos⟩ :
      r1.w = P.s.w ∧ r1.wlen = P.s.wlen ∧ r1.top = P.s.top ∧ r1.n_nets = h5 ∧ r1.n_in = h3 ∧
      r1.n_out = h4 ∧ r1.nw = P.art_len >>> 2 ∧ r1.pos = 10#64 := by
    rw [hr1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hfail_s1 : P.Q (false, ⟨⟩) mJ := art_pre_fail_bytes P r1 hr1_w hr1_wl mJ hmJ
  have hb0_1 : P.s.top.toNat ≤ P.s.top.toNat := Nat.le_refl _
  have hmJ0 : (bytes P.cx r1.toBytes ⋆
      (region (P.s.w + BitVec.ofNat 64 P.s.top.toNat) (P.s.top.toNat - P.s.top.toNat) ⋆
       (region (P.s.w + P.s.top) (P.s.wlen.toNat - P.s.top.toNat) ⋆ P.frameMid))) mJ := by
    rw [Nat.sub_self, region_zero, emp_sep]
    dsimp only [ArtPreCtx.framePre, ArtPreCtx.frameMid] at hmJ ⊢; exact sep_cast hmJ (by ac_rfl)
  clear hmJ
  refine wp_slice_opaque (k0 := artAlloc2K P.cx ok9) (artAlloc1Slice_eq P.cx ok9)
    fun kNext hkNext => ?_
  sym =>
    fsteps_nogrp
    · ftactic => exact hfail_s1
    · ftactic =>
        have hh3_le : h3.toNat ≤ 0x3FFFFFFF := by
          rw [hh3_I, P.hdims.2.1]
          exact Nat.le_trans P.hrep.i_le_m (Nat.le_trans P.hM_le (by decide))
        have hh4_le256 : h4.toNat ≤ 256 := by
          by_cases hc2 : h2 = 2#32 <;> simp only [hc2, ↓reduceIte] at hh4_bd <;> omega
        have hpos_le : 10 + h5.toNat + h3.toNat + h4.toNat ≤ (P.art_len >>> 2).toNat := by
          have hc := ‹¬ (2 ^ 64 - r1.pos.toNat + r1.nw.toNat) % 2 ^ 64 < _›
          rw [hr1_pos, show (10#64 : BitVec 64).toNat = 10 from rfl,
            hr1_nw, hr1_nn, hr1_ni, hr1_no] at hc
          exact art_pos_sum_le hnw10 hh5_le hh3_le hh4_le256 hc
      fsteps_nogrp
      ftactic =>
        refine wp_call_of_spec _ _ (ar_aalloc_bytes_step Γ hAlloc (r := r1)
          (w := P.s.w) (wlen := P.s.wlen) (baseTop := P.s.top.toNat) (R := P.frameMid)
          hr1_w hr1_wl hr1_top P.hwpos P.hfit hb0_1 P.htop_le hmJ0 ?_)
        intro pBind top1 _ hb1 ht1 hB hm1
        let rA1 : ArCtx := (r1.set_top top1).set_bind pBind
      art_alloc_b Γ hAlloc P rA1 hr1_w hr1_wl rfl hb1 ht1 pRoff top2 hb2 ht2 hRo hm2
        set_rule_off rA2
      art_alloc_b Γ hAlloc P rA2 hr1_w hr1_wl rfl hb2 ht2 pRn top3 hb3 ht3 hRn hm3 set_rule_n rA3
      art_alloc_b Γ hAlloc P rA3 hr1_w hr1_wl rfl hb3 ht3 pPart top4 hb4 ht4 hPa hm4
        set_partner rA4
      art_alloc_b Γ hAlloc P rA4 hr1_w hr1_wl rfl hb4 ht4 pFlip top5 hb5 ht5 hFl hm5
        set_flipped rA5
      art_alloc_b Γ hAlloc P rA5 hr1_w hr1_wl rfl hb5 ht5 pIn top6 hb6 ht6 hIn hm6 set_in_net rA6
      art_alloc_b Γ hAlloc P rA6 hr1_w hr1_wl rfl hb6 ht6 pOut top7 hb7 ht7 hOu hm7
        set_out_ref rMidRaw
      fsteps_nogrp
      ftactic =>
        let H : ArtHdrSt P :=
          ⟨h2, h3, h4, h5, h6, h7, h8, mlo, mhi, h4nw, hpos_le, hh2_word, hspec, hh3_ev,
            hh3_I, hh3_le, hh4_bd, hh4_O, hh5_le, hmasks⟩
        have hrMid : rMidRaw = (H.mkSMid top7 pBind pRoff pRn pPart pFlip pIn pOut).toArCtx :=
          arCtx_alloc1_eq (H := H) hr1
        change AllocStep P.s.w P.s.top pBind top1
          ((4 : BitVec 64) * r1.n_nets.setWidth 64).toNat at hB
        change AllocStep P.s.w top1 pRoff top2
          ((4 : BitVec 64) * r1.n_nets.setWidth 64).toNat at hRo
        change AllocStep P.s.w top2 pRn top3 ((4 : BitVec 64) * r1.n_nets.setWidth 64).toNat at hRn
        change AllocStep P.s.w top3 pPart top4
          ((4 : BitVec 64) * r1.n_nets.setWidth 64).toNat at hPa
        change AllocStep P.s.w top4 pFlip top5 (r1.n_nets.setWidth 64).toNat at hFl
        change AllocStep P.s.w top5 pIn top6 ((4 : BitVec 64) * r1.n_in.setWidth 64).toNat at hIn
        change AllocStep P.s.w top6 pOut top7 ((4 : BitVec 64) * r1.n_out.setWidth 64).toNat at hOu
        rw [hr1_nn, bv64_mul4_setWidth32] at hB hRo hRn hPa
        rw [hr1_nn, FC.Ext.bv64_setWidth32_toNat] at hFl
        rw [hr1_ni, bv64_mul4_setWidth32] at hIn; rw [hr1_no, bv64_mul4_setWidth32] at hOu
        rw [hkNext.eq]
        rename_i hm_mid
        exact art_alloc2_wp Γ hNW hAlloc P H ok9 pBind pRoff pRn pPart pFlip pIn pOut
          top1 top2 top3 top4 top5 top6 top7 hb7 ht7 hB hRo hRn hPa hFl hIn hOu rMidRaw hrMid
          hm_mid

private theorem arCtx_hdr_eq {P : ArtPreCtx} {r0 : ArCtx}
    {h2 h3 h4 h5 h6 h7 h8 : BitVec 32} {mlo mhi : BitVec 64}
    (hr0 : r0 = ({ P.s with art := P.art, nw := P.art_len >>> 2, pos := 10#64 }).toArCtx) :
    ((((((((r0.set_spec h2).set_n_in h3).set_n_out h4).set_n_nets h5).set_n_gates h6).set_n_cones
      h7).set_n_main h8).set_mlo mlo).set_mhi mhi =
      ({ P.s with
        art := P.art, nw := P.art_len >>> 2, pos := 10#64, spec := h2, n_in := h3, n_out := h4,
        n_nets := h5, n_gates := h6, n_cones := h7, n_main := h8, mlo := mlo,
        mhi := mhi }).toArCtx := by
  subst hr0; rfl

private theorem art_hdr_chk_wp (Γ : LeanQbe.T.Env)
    (hNW : Γ.Has "ar_next_word" arNextWordSpec) (hAlloc : Γ.Has "ar_aalloc" arAallocSpec)
    (P : ArtPreCtx) {X : XPost} (ok9 : Bool) (h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 : BitVec 32)
    (h4nw : 4 * (P.art_len >>> 2).toNat = P.artBytes.length)
    (hnw_gt9 : 9 < (P.art_len >>> 2).toNat)
    (hh2_word : h2 = BitVec.ofNat 32 (wordAt P.artBytes 2))
    (r0 : ArCtx)
    (hr0 : r0 = ({ P.s with art := P.art, nw := P.art_len >>> 2, pos := 10#64 }).toArCtx)
    {m9 : Mem 64}
    (hm10 : (bytes P.cx r0.toBytes ⋆ (bytes P.art P.artBytes ⋆ P.framePre)) m9) :
    wp Γ P.Q X (artHdrChkK P.cx h0 h1 h2 h3 h4 h5 h6 h7 h8 ok9 h9) m9 := by
  obtain ⟨hr0_w, hr0_wl, hr0_I, hr0_O⟩ :
      r0.w = P.s.w ∧ r0.wlen = P.s.wlen ∧ r0.I = P.s.I ∧ r0.O = P.s.O := by
    rw [hr0]; exact ⟨rfl, rfl, rfl, rfl⟩
  have hfail9 : P.Q (false, ⟨⟩) m9 := art_pre_fail_bytes P r0 hr0_w hr0_wl m9 hm10
  refine wp_slice_opaque (k0 := artAlloc1K P.cx ok9)
    (artHdrChkSlice_eq P.cx h0 h1 h2 h3 h4 h5 h6 h7 h8 ok9 h9) fun kNext hkNext => ?_
  sym =>
    fsteps_nogrp
    all_goals ftactic =>
      try contradiction
      try exact hfail9
    ftactic =>
      have hspec : h2 = 0#32 ∨ h2 = 1#32 ∨ h2 = 2#32 :=
        bv32_spec_cases ‹¬ BitVec.toNat 2 < h2.toNat›
      refine wp_join_group (fun (v : Tup Val [i32]) mW => mW = m9 ∧
        (h2 ≠ 2#32 → h3.toNat % 2 = 0 ∧ 2 ≤ h3.toNat) ∧ h3 = P.s.I ∧
        (if h2 = 2#32 then h4.toNat % 2 = 0 ∧ 2 ≤ h4.toNat ∧ h4.toNat / 2 ≤ 128
         else 1 ≤ h4.toNat ∧ h4.toNat ≤ 128) ∧ h4 = P.s.O ∧
        v.1.toNat = (if h2 = 2#32 then h4.toNat / 2 else h4.toNat)) ?_ ?_
      · intro Jmw ⟨mw, ⟨⟩⟩ _ ⟨rfl, hh3_ev, hh3_I, hh4_bd, hh4_O, hmw_eq⟩
        have ⟨hmw_ge1, hmw_le128⟩ : 1 ≤ mw.toNat ∧ mw.toNat ≤ 128 := by
          rw [hmw_eq]; by_cases hc2 : h2 = 2#32 <;> simp only [hc2, ↓reduceIte] at hh4_bd ⊢ <;>
            omega
        let mlo : BitVec 64 :=
          if mw.toNat ≥ 64 then ~~~0#64 else (1#64 <<< mw.setWidth 64) - 1#64
        let mhi : BitVec 64 := if mw.toNat ≥ 64 then
            if mw = 128#32 then ~~~0#64 else (1#64 <<< (mw - 64#32).setWidth 64) - 1#64
          else 0#64
        have hmasks : MasksOk (if h2 = 2#32 then h4.toNat / 2 else h4.toNat) mlo mhi :=
          hmw_eq ▸ MasksOk.of_set_masks mw hmw_ge1 hmw_le128
        let r1Raw : ArCtx :=
          ((((((((r0.set_spec h2).set_n_in h3).set_n_out h4).set_n_nets h5).set_n_gates
            h6).set_n_cones h7).set_n_main h8).set_mlo mlo).set_mhi mhi
        sym =>
          fsteps_nogrp
          all_goals ftactic => try exact hfail9
          ftactic =>
            have hh5_le : h5.toNat ≤ (1073741823 : BitVec 32).toNat :=
              Nat.le_of_not_lt ‹¬ BitVec.toNat 1073741823 < h5.toNat›
            refine wp_join_group (fun _ mJ =>
              (bytes P.cx r1Raw.toBytes ⋆ (bytes P.art P.artBytes ⋆ P.framePre)) mJ) ?_ ?_
            · intro J _ mJ hmJ; clear hm10 hfail9; rw [hkNext.eq]
              exact art_alloc1_wp Γ hNW hAlloc P ok9 h2 h3 h4 h5 h6 h7 h8 mlo mhi h4nw hnw_gt9
                hh2_word hspec hh3_ev hh3_I hh4_bd hh4_O hh5_le hmasks r1Raw (arCtx_hdr_eq hr0) hmJ
            · intro J hJ; clear hfail9
              sym =>
                fsteps
                · ftactic =>
                    rename_i hm_r
                    have h128 : mw = 128#32 := ‹mw = 128›
                    have hmlo : mlo = ~~~0#64 := by dsimp only [mlo]; rw [h128]; decide
                    have hmhi : mhi = ~~~0#64 := by dsimp only [mhi]; rw [h128]; decide
                    dsimp only [r1Raw]; rw [hmlo, hmhi]; exact hm_r
                · ftactic =>
                    rename_i hm_r
                    have hne128 : mw ≠ 128#32 := ‹¬ mw = 128›
                    have hge64 : 64 ≤ mw.toNat := Nat.le_of_lt
                      ((show (64 : BitVec 32).toNat = 64 from rfl) ▸ ‹BitVec.toNat 64 < mw.toNat›)
                    have hmlo : mlo = ~~~0#64 := by dsimp only [mlo]; simp only [hge64, ↓reduceIte]
                    have hmhi : mhi = (1#64 <<< (mw - 64#32).setWidth 64) - 1#64 := by
                      dsimp only [mhi]; simp only [hge64, hne128, ↓reduceIte]
                    dsimp only [r1Raw]
                    rw [hmlo, hmhi, ← bv64_shl_sub64_lt128 hge64 hmw_le128 hne128]
                    exact hm_r
                · ftactic =>
                    rename_i hm_r
                    have heq64 : mw = 64#32 := ‹mw = 64›
                    have hmlo : mlo = ~~~0#64 := by dsimp only [mlo]; rw [heq64]; decide
                    have hmhi : mhi = 0#64 := by dsimp only [mhi]; rw [heq64]; decide
                    dsimp only [r1Raw]; rw [hmlo, hmhi]; exact hm_r
                · ftactic =>
                    rename_i hm_r
                    have hle64 : mw.toNat ≤ (64 : BitVec 32).toNat :=
                      Nat.le_of_not_lt ‹¬ BitVec.toNat 64 < mw.toNat›
                    have hlt64 : mw.toNat < 64 :=
                      Nat.lt_of_le_of_ne hle64 (fun h => ‹¬ mw = 64› (BitVec.eq_of_toNat_eq h))
                    have hmlo : mlo = (1#64 <<< mw.setWidth 64) - 1#64 :=
                      ite_eq_right fun h => absurd h (Nat.not_le.mpr hlt64)
                    have hmhi : mhi = 0#64 :=
                      ite_eq_right fun h => absurd h (Nat.not_le.mpr hlt64)
                    dsimp only [r1Raw]; rw [hmlo, hmhi, ← bv64_shl_setWidth_lt64 hlt64]
                    exact hm_r
      · intro Jmw hJmw
        sym =>
          fsteps_nogrp
          all_goals ftactic => try exact hfail9
          · ftactic =>
              have h2eq : h2 = 2#32 := ‹h2 = 2›
              have hh3_I : h3 = P.s.I := hr0_I ▸ ‹h3 = r0.I›
              have hh4_O : h4 = P.s.O := hr0_O ▸ ‹h4 = r0.O›
              have hh4_ge2 : (2 : BitVec 32).toNat ≤ h4.toNat :=
                Nat.le_of_not_lt ‹¬ h4.toNat < BitVec.toNat 2›
              refine ⟨rfl, fun h => absurd h2eq h, hh3_I,
                by simp only [h2eq, ↓reduceIte]
                   exact ⟨u32_and1_even ‹(h4 &&& 1) = 0›, hh4_ge2,
                     u32_shr1_le128 (by rw [BitVec.lt_def]; exact ‹¬ BitVec.toNat 128 < _›)⟩,
                hh4_O, ?_⟩
              simp only [h2eq, ↓reduceIte]; exact FC.Ext.bv32_ushr1_toNat h4
          · ftactic =>
              have h2ne : h2 ≠ 2#32 := ‹¬ h2 = 2›
              have hh3_I : h3 = P.s.I := hr0_I ▸ ‹h3 = r0.I›
              have hh4_O : h4 = P.s.O := hr0_O ▸ ‹h4 = r0.O›
              have hh3_ge2 : (2 : BitVec 32).toNat ≤ h3.toNat :=
                Nat.le_of_not_lt ‹¬ h3.toNat < BitVec.toNat 2›
              have hh4_ge1 : (1 : BitVec 32).toNat ≤ h4.toNat :=
                Nat.le_of_not_lt ‹¬ h4.toNat < BitVec.toNat 1›
              have hh4_le128 : h4.toNat ≤ (128 : BitVec 32).toNat :=
                Nat.le_of_not_lt ‹¬ BitVec.toNat 128 < h4.toNat›
              exact ⟨rfl, fun _ => ⟨u32_and1_even ‹(h3 &&& 1) = 0›, hh3_ge2⟩, hh3_I,
                by rw [ite_eq_right (fun h => absurd h h2ne)]; exact ⟨hh4_ge1, hh4_le128⟩,
                hh4_O, by rw [ite_eq_right (fun h => absurd h h2ne)]⟩

private theorem art_nw_step {Γ : LeanQbe.T.Env} (hNW : Γ.Has "ar_next_word" arNextWordSpec)
    (P : ArtPreCtx) {rBase : ArCtx} {k : Nat} {X : XPost} {m : Mem 64}
    {t : Tup Val [.bool, i32] → Expr Val Cont [.bool]}
    (hk_lt : k + 1 < 2 ^ 64)
    (hr_art : rBase.art = P.art) (hr_w : rBase.w = P.s.w) (hr_wl : rBase.wlen = P.s.wlen)
    (hnw_le : 4 * rBase.nw.toNat ≤ P.artBytes.length)
    (hm : (bytes P.cx (rBase.set_pos (BitVec.ofNat 64 k)).toBytes ⋆
      (bytes P.art P.artBytes ⋆ P.framePre)) m)
    (hk : ∀ (v : BitVec 32) (m' : Mem 64),
      k < rBase.nw.toNat → v = BitVec.ofNat 32 (wordAt P.artBytes k) →
      (bytes P.cx (rBase.set_pos (BitVec.ofNat 64 (k + 1))).toBytes ⋆
        (bytes P.art P.artBytes ⋆ P.framePre)) m' →
      wp Γ P.Q X (t (true, v, ())) m') :
    wp Γ P.Q X (Expr.call (as := [i64]) (bs := [.bool, i32]) "ar_next_word" (Arg.var P.cx, ())
      fun res => Expr.jnz (Arg.var res.1) (t res) (Expr.ret (Arg.imm false, ()))) m := by
  have hm' : (bytes P.cx (rBase.set_pos (BitVec.ofNat 64 k)).toBytes ⋆
      (bytes (rBase.set_pos (BitVec.ofNat 64 k)).art P.artBytes ⋆ P.framePre)) m := by
    change (bytes _ _ ⋆ (bytes rBase.art _ ⋆ _)) m; rwa [hr_art]
  refine wp_call_of_spec _ _ (wp_ar_next_word_bytes (r := rBase.set_pos (BitVec.ofNat 64 k))
    hNW hk_lt rfl (by change rBase.art.toNat + _ < _; rw [hr_art]; exact P.hart_fit)
    hnw_le hm' ?_)
  rintro (_ | _) v m' ht hf <;> rw [wp_jnz]
  · refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    rw [wp_ret]
    have hm_f := (hf rfl).2; change (bytes _ _ ⋆ (bytes rBase.art _ ⋆ _)) m' at hm_f
    rw [hr_art] at hm_f
    exact art_pre_fail_bytes P (rBase.set_pos (BitVec.ofNat 64 k)) hr_w hr_wl m' hm_f
  · refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
    obtain ⟨hlt, hv, hm1⟩ := ht rfl; rw [arCtx_set_pos_set_pos] at hm1
    change (bytes _ _ ⋆ (bytes rBase.art _ ⋆ _)) m' at hm1; rw [hr_art] at hm1
    exact hk v m' hlt hv hm1

private theorem art_entry_wp (Γ : LeanQbe.T.Env)
    (hNW : Γ.Has "ar_next_word" arNextWordSpec) (hAlloc : Γ.Has "ar_aalloc" arAallocSpec)
    (P : ArtPreCtx) {m : Mem 64} {X : XPost}
    (hm : (bytes P.cx P.s.toArCtx.toBytes ⋆ (bytes P.art P.artBytes ⋆ P.framePre)) m) :
    Func.wp Γ ar_parse_art_header_and_tables_body (P.cx, P.art, P.art_len, ⟨⟩) m P.Q X := by
  obtain ⟨rInit, hrInit⟩ : ∃ r : ArCtx, r = P.s.toArCtx := ⟨P.s.toArCtx, rfl⟩
  have hm_init : (bytes P.cx rInit.toBytes ⋆ (bytes P.art P.artBytes ⋆ P.framePre)) m :=
    hrInit.symm ▸ hm
  have hrInit_w : rInit.w = P.s.w := by rw [hrInit]; rfl
  have hrInit_wl : rInit.wlen = P.s.wlen := by rw [hrInit]; rfl
  clear hm
  refine FC.Ext.func_wp_eq (artEntrySlice_eq P.cx P.art P.art_len) ?_
  refine wp_slice_opaque (k0 := artHdrChkK P.cx) rfl fun kNext hkNext => ?_
  sym =>
    fsteps_nogrp
    · ftactic => exact art_pre_fail_bytes P rInit hrInit_w hrInit_wl m hm_init
    · ftactic =>
        rename_i m_init hm0
        have h4nw : 4 * (P.art_len >>> 2).toNat = P.artBytes.length := by
          rw [← P.hart_len]; exact u64_and3_shr2 ‹P.art_len &&& 3 = 0›
        let rBase : ArCtx := (rInit.set_art P.art).set_nw (P.art_len >>> 2)
        have hr_art : rBase.art = P.art := rfl
        have hr_w : rBase.w = P.s.w := hrInit_w; have hr_wl : rBase.wlen = P.s.wlen := hrInit_wl
        have hnw_le : 4 * rBase.nw.toNat ≤ P.artBytes.length := Nat.le_of_eq h4nw
        refine art_nw_step hNW P (k := 0) (by decide) hr_art hr_w hr_wl hnw_le hm0
          fun h0 _ _ _ hm1 => ?_
        refine art_nw_step hNW P (k := 1) (by decide) hr_art hr_w hr_wl hnw_le hm1
          fun h1 _ _ _ hm2 => ?_
        refine art_nw_step hNW P (k := 2) (by decide) hr_art hr_w hr_wl hnw_le hm2
          fun h2 _ _ hh2_word hm3 => ?_
        refine art_nw_step hNW P (k := 3) (by decide) hr_art hr_w hr_wl hnw_le hm3
          fun h3 _ _ _ hm4 => ?_
        refine art_nw_step hNW P (k := 4) (by decide) hr_art hr_w hr_wl hnw_le hm4
          fun h4 _ _ _ hm5 => ?_
        refine art_nw_step hNW P (k := 5) (by decide) hr_art hr_w hr_wl hnw_le hm5
          fun h5 _ _ _ hm6 => ?_
        refine art_nw_step hNW P (k := 6) (by decide) hr_art hr_w hr_wl hnw_le hm6
          fun h6 _ _ _ hm7 => ?_
        refine art_nw_step hNW P (k := 7) (by decide) hr_art hr_w hr_wl hnw_le hm7
          fun h7 _ _ _ hm8 => ?_
        refine art_nw_step hNW P (k := 8) (by decide) hr_art hr_w hr_wl hnw_le hm8
          fun h8 _ _ _ hm9 => ?_
        refine art_nw_step hNW P (k := 9) (by decide) hr_art hr_w hr_wl hnw_le hm9
          fun h9 m9 hnw_gt9 _ hm10 => ?_
        have hr0_eq : rBase.set_pos (BitVec.ofNat 64 (9 + 1)) =
            ({ P.s with art := P.art, nw := P.art_len >>> 2, pos := 10#64 }).toArCtx := by
          dsimp only [rBase]; subst hrInit; rfl
        rw [hkNext.eq]
        exact art_hdr_chk_wp Γ hNW hAlloc P true h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h4nw hnw_gt9
          hh2_word _ hr0_eq hm10

private theorem ar_parse_art_header_and_tables_wp_core (Γ : LeanQbe.T.Env)
    (hNW : Γ.Has "ar_next_word" arNextWordSpec) (hAlloc : Γ.Has "ar_aalloc" arAallocSpec)
    (cx art art_len : BitVec 64) (m : Mem 64) (Q : Post [.bool]) (X : XPost)
    (s : ArCtxState) (g : Aig) (aig : List (BitVec 64)) (olit : List (BitVec 32))
    (artBytes : List UInt8) (R : Mem 64 → Prop)
    (hwpos : 0 < s.w.toNat) (hfit : s.w.toNat + s.wlen.toNat < 2 ^ 64)
    (htop_pre : s.top.toNat = 776 + 8 * (g.I + 1 + g.ands.length) + 4 * g.outs.length)
    (htop_le : s.top.toNat ≤ s.wlen.toNat) (haig_ptr : s.aig = s.w + 776#64)
    (hol_ptr : s.olit = s.w + BitVec.ofNat 64 (776 + 8 * (g.I + 1 + g.ands.length)))
    (hrep : AigRep g aig olit) (hM_le : g.M ≤ 0x3FFFFFF0)
    (hM_eq : s.M.toNat = g.M) (hI_eq : s.I.toNat = g.I)
    (hA_eq : s.A.toNat = g.ands.length) (hO_eq : s.O.toNat = g.outs.length)
    (hrn0 : s.rs_n = 0#32) (hrpt0 : s.rs_ptop = 0#64)
    (hrc0 : s.rs_cap = 0#32) (hrpc0 : s.rs_pcap = 0#64)
    (hart_len : art_len.toNat = artBytes.length)
    (hart_fit : art.toNat + artBytes.length < 2 ^ 64)
    (hm : (arCtxMem cx s ⋆ array64 s.aig aig ⋆ array (t := i32) s.olit olit ⋆
      region (s.w + s.top) (s.wlen.toNat - s.top.toNat) ⋆ bytes art artBytes ⋆ R) m)
    (hQ : ArtQSpec cx art s g aig olit artBytes R Q) :
    Func.wp Γ ar_parse_art_header_and_tables_body (cx, art, art_len, ⟨⟩) m Q X := by
  have hm0 : (arCtxMem cx s ⋆ (bytes art artBytes ⋆ array64 s.aig aig ⋆
      array (t := i32) s.olit olit ⋆ region (s.w + s.top) (s.wlen.toNat - s.top.toNat) ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  have hlen_s : ArCtxLengthsOk s := arCtxMem_lengths hm0
  let P : ArtPreCtx :=
    ⟨cx, art, art_len, s, g, aig, olit, artBytes, R, Q, hlen_s, hwpos, hfit, htop_pre, htop_le,
      haig_ptr, hol_ptr, hrep, hM_le, ⟨hM_eq, hI_eq, hA_eq, hO_eq⟩, ⟨hrn0, hrpt0, hrc0, hrpc0⟩,
      hart_len, hart_fit, hQ⟩
  exact art_entry_wp Γ hNW hAlloc P (by
    have h1 := sep_mono (fun m0 h0 => (arCtxMem_to_bytes_rule cx s m0 h0).2) hm0
    dsimp only [P, ArtPreCtx.framePre]; exact sep_cast h1 (by ac_rfl))

/-- WP soundness proof for `ar_parse_art_header_and_tables` against
`arParseArtHeaderAndTablesSpec`. -/
public theorem ar_parse_art_header_and_tables_wp (Γ : LeanQbe.T.Env)
    (hNW : Γ.Has "ar_next_word" arNextWordSpec)
    (hAlloc : Γ.Has "ar_aalloc" arAallocSpec) :
    ∀ xs m Q X, arParseArtHeaderAndTablesSpec xs m Q X →
      Func.wp Γ ar_parse_art_header_and_tables_body xs m Q X := by
  intro xs m Q X hSpec
  have hxs : xs = (xs.1, xs.2.1, xs.2.2.1, ()) := rfl
  rw [hxs]
  exact
    hSpec.elim fun s e1 => e1.elim fun g e2 => e2.elim fun aig e3 =>
    e3.elim fun olit e4 => e4.elim fun artBytes e5 => e5.elim fun R a0 =>
    let a1 := a0.2; let a2 := a1.2; let a3 := a2.2; let a4 := a3.2
    let a5 := a4.2; let a6 := a5.2; let a7 := a6.2; let a8 := a7.2
    let a9 := a8.2; let a10 := a9.2; let a11 := a10.2; let a12 := a11.2
    let a13 := a12.2; let a14 := a13.2; let a15 := a14.2; let a16 := a15.2
    let a17 := a16.2; let a18 := a17.2
    ar_parse_art_header_and_tables_wp_core Γ hNW hAlloc xs.1 xs.2.1 xs.2.2.1 m Q X
      s g aig olit artBytes R a0.1 a1.1 a2.1 a3.1 a4.1 a5.1 a6.1 a7.1
      a8.1 a9.1 a10.1 a11.1 a12.1 a13.1 a14.1 a15.1 a16.1 a17.1 a18.1 a18.2

end LeanQbe.T.Examples.Arisca.Proofs.Parse
