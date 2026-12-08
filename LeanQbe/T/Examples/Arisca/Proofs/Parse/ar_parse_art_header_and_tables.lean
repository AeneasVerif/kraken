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

private theorem wp_bind_mem {Γ : LeanQbe.T.Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {e : Expr Val Cont rs} {m : Mem 64} (P : Mem 64 → Prop)
    (hP : P m) (hk : ∀ m', P m' → wp Γ Q X e m') : wp Γ Q X e m := hk m hP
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
    ((4 : BitVec 64) * x.setWidth 64).toNat = 4 * x.toNat := by bv_omega
private theorem u32_shr1_le128 {x : BitVec 32}
    (h : ¬ (128 : BitVec 32) < x >>> (1 : BitVec 32).toNat) : x.toNat / 2 ≤ 128 := by
  rw [BitVec.lt_def, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h
  exact Nat.le_of_not_lt h
private theorem art_pos_sum_le {nw : BitVec 64} {nNets nIn nOut : BitVec 32}
    (hnw10 : 10 ≤ nw.toNat) (hn : nNets.toNat ≤ 0x3FFFFFFF) (hi : nIn.toNat ≤ 0x3FFFFFFF)
    (ho : nOut.toNat ≤ 256) (hc : ¬ (2 ^ 64 - 10 + nw.toNat) % 2 ^ 64 <
      (nNets.toNat + nIn.toNat + nOut.toNat) % 2 ^ 64) :
    10 + nNets.toNat + nIn.toNat + nOut.toNat ≤ nw.toNat := by
  have := nw.isLt; rw [show 2 ^ 64 - 10 + nw.toNat = 2 ^ 64 + (nw.toNat - 10) by omega,
    Nat.add_mod_left, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hc; omega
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
private theorem arCtxState_pos_pos (s : ArCtxState) (p1 p2 : BitVec 64) :
    { { s with pos := p1 } with pos := p2 } = { s with pos := p2 } := by cases s; rfl

/-- `Env.Has.of_le` specialization of `arNextWordSpec` at fixed cursor index `k`. -/
private theorem hNW_at {Γ : LeanQbe.T.Env} (hNW : Γ.Has "ar_next_word" arNextWordSpec)
    (art : BitVec 64) (k : Nat) (hk_lt : k + 1 < 2 ^ 64) :
    Γ.Has "ar_next_word" ((fun ⟨cx, ⟨⟩⟩ m Q _ =>
      ∃ (sBase : ArCtxState) (artBytes : List UInt8) (R : Mem 64 → Prop),
        sBase.art = art ∧ art.toNat + artBytes.length < 2 ^ 64 ∧
        4 * sBase.nw.toNat ≤ artBytes.length ∧
        (arCtxMem cx { sBase with pos := BitVec.ofNat 64 k } ⋆ (bytes art artBytes ⋆ R)) m ∧
        ∀ (ok : Bool) (v : BitVec 32) (m' : Mem 64),
          (ok = true → k < sBase.nw.toNat ∧ v = BitVec.ofNat 32 (wordAt artBytes k) ∧
            (arCtxMem cx { sBase with pos := BitVec.ofNat 64 (k + 1) } ⋆
              (bytes art artBytes ⋆ R)) m') → (ok = false → ¬ k < sBase.nw.toNat ∧
            (arCtxMem cx { sBase with pos := BitVec.ofNat 64 k } ⋆
              (bytes art artBytes ⋆ R)) m') → Q (ok, v, ⟨⟩) m') : Spec [i64] [.bool, i32]) := by
  refine Env.Has.of_le (as := [i64]) (bs := [.bool, i32]) hNW fun ⟨cx, ⟨⟩⟩ m Q _
    ⟨sBase, artBytes, R, hs_art, hart, hnw, hm, hQ⟩ => ?_
  let s := { sBase with pos := BitVec.ofNat 64 k }
  have hpos_nat : s.pos.toNat = k := by
    change (BitVec.ofNat 64 k).toNat = k; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hs_art' : s.art = art := hs_art
  refine ⟨s, artBytes, R, hs_art' ▸ hart, hnw, by rw [hs_art', sep_assoc]; exact hm,
    fun ok v s' m' hif hm' => hQ ok v m' (fun hok => ?_) (fun hok => ?_)⟩
  · by_cases hlt : s.pos.toNat < s.nw.toNat
    · simp only [hlt, ↓reduceIte] at hif; rw [hpos_nat] at hif hlt; rcases hif with ⟨_, hv, rfl⟩
      have hpos1 : s.pos + 1 = BitVec.ofNat 64 (k + 1) := BitVec.eq_of_toNat_eq
        (by change (BitVec.ofNat 64 k + 1).toNat = _; simp [Nat.mod_eq_of_lt hk_lt])
      have hm'' : (arCtxMem cx { s with pos := BitVec.ofNat 64 (k + 1) } ⋆
          (bytes art artBytes ⋆ R)) m' := by rw [← sep_assoc, ← hpos1, ← hs_art']; exact hm'
      dsimp only [s] at hm''; rw [arCtxState_pos_pos] at hm''; exact ⟨hlt, hv, hm''⟩
    · simp only [hlt, ↓reduceIte] at hif; exact absurd hok (by rw [hif.1]; decide)
  · by_cases hlt : s.pos.toNat < s.nw.toNat <;> simp only [hlt, ↓reduceIte] at hif
    · exact absurd hok (by rw [hif.1]; decide)
    · rcases hif with ⟨_, _, rfl⟩
      exact ⟨hpos_nat ▸ hlt, by rw [← sep_assoc, ← hs_art']; exact hm'⟩

/-- `Env.Has.of_le` specialization of `arNextWordSpec` when `k < sBase.nw.toNat` is known. -/
private theorem hNW_known {Γ : LeanQbe.T.Env} (hNW : Γ.Has "ar_next_word" arNextWordSpec)
    (art : BitVec 64) (k : Nat) (hk_lt : k + 1 < 2 ^ 64) :
    Γ.Has "ar_next_word" ((fun ⟨cx, ⟨⟩⟩ m Q _ =>
      ∃ (sBase : ArCtxState) (artBytes : List UInt8) (R : Mem 64 → Prop),
        sBase.art = art ∧ art.toNat + artBytes.length < 2 ^ 64 ∧
        4 * sBase.nw.toNat ≤ artBytes.length ∧ k < sBase.nw.toNat ∧
        (arCtxMem cx { sBase with pos := BitVec.ofNat 64 k } ⋆ (bytes art artBytes ⋆ R)) m ∧
        ∀ (v : BitVec 32) (m' : Mem 64), v = BitVec.ofNat 32 (wordAt artBytes k) →
          (arCtxMem cx { sBase with pos := BitVec.ofNat 64 (k + 1) } ⋆
            (bytes art artBytes ⋆ R)) m' → Q (true, v, ⟨⟩) m') : Spec [i64] [.bool, i32]) :=
  Env.Has.of_le (as := [i64]) (bs := [.bool, i32]) (hNW_at hNW art k hk_lt) fun _ _ _ _
    ⟨sBase, artBytes, R, hs_art, hart, hnw, hk, hm, hQ⟩ =>
    ⟨sBase, artBytes, R, hs_art, hart, hnw, hm, fun ok v m' ht hf => by
      cases ok; · exact absurd hk (hf rfl).1
      · exact hQ v m' (ht rfl).2.1 (ht rfl).2.2⟩

private theorem art_pre_collapse {cx art w top aigPtr olitPtr : BitVec 64}
    {s' : ArCtxState} {aig : List (BitVec 64)} {olit : List (BitVec 32)} {artBytes : List UInt8}
    {wlen : Nat} {R : Mem 64 → Prop} {m : Mem 64} (hfit : w.toNat + wlen < 2 ^ 64)
    (htop : top.toNat = 776 + 8 * aig.length + 4 * olit.length)
    (hle : top.toNat ≤ wlen) (haig : aigPtr = w + 776#64)
    (hol : olitPtr = w + BitVec.ofNat 64 (776 + 8 * aig.length))
    (hm : (arCtxMem cx s' ⋆ (bytes art artBytes ⋆ (array64 aigPtr aig ⋆
      (array (t := i32) olitPtr olit ⋆ (region (w + top) (wlen - top.toNat) ⋆ R))))) m) :
    (arCtxMem cx s' ⋆ region (w + 776#64) (wlen - 776) ⋆ bytes art artBytes ⋆ R) m := by
  have h3 := aigArraysPre_collapse hfit htop hle haig hol
    (m := m) (R := arCtxMem cx s' ⋆ bytes art artBytes ⋆ R) (by framecalc [-FC.region_open])
  clear hm; framecalc [-FC.region_open]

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
  have := w.isLt; have := top0.isLt
  exact art_pre_collapse hfit htop (Nat.le_trans hbt hle) haig hol (by framecalc using hm)

private theorem bv64_shl_setWidth_lt64 {x : BitVec 32} (hx : x.toNat < 64) :
    ((1 : BitVec 64) <<< ((x.setWidth 64).toNat % 64)) = 1#64 <<< x.setWidth 64 := by
  have h2 : (x.setWidth 64).toNat = x.toNat := FC.Ext.bv64_setWidth32_toNat x
  rw [h2, Nat.mod_eq_of_lt hx]; exact congrArg (1#64 <<< ·) h2.symm

private theorem bv64_shl_sub64_lt128 {x : BitVec 32} (h1 : 64 ≤ x.toNat) (h2 : x.toNat ≤ 128)
    (hne : x ≠ 128#32) : ((1 : BitVec 64) <<< (((x - (64 : BitVec 32)).setWidth 64).toNat % 64)) =
      1#64 <<< (x - 64#32).setWidth 64 := by
  have hs : ((x - 64#32).setWidth 64).toNat = x.toNat - 64 := by bv_omega
  have hlt : x.toNat - 64 < 64 := by bv_omega
  rw [show (64 : BitVec 32) = 64#32 from rfl, hs, Nat.mod_eq_of_lt hlt]
  exact congrArg (1#64 <<< ·) hs.symm

private theorem align8_add_right {a b : Nat} (ha : a % 8 = 0) : align8 (a + b) = a + align8 b := by
  unfold align8; omega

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
  have hmO := align8_mod (4 * O); let b0 := 776 + 8 * aigLen + align8 (4 * O)
  have ha0 : align8 t0.toNat = b0 := by rw [htop0, align8_add_right h776]
  have hstep : ∀ {p nxt sz off : Nat}, nxt = align8 p + sz → align8 p = off → off % 8 = 0 →
      align8 nxt = off + align8 sz := fun hnxt hp hoff => by rw [hnxt, hp, align8_add_right hoff]
  have ha1 := hstep htB ha0 (by dsimp only [b0]; omega)
  have ha2 := hstep htRo ha1 (by have := align8_mod (4 * nNets); omega)
  have ha3 := hstep htRn ha2 (by have := align8_mod (4 * nNets); omega)
  have ha4 := hstep htP ha3 (by have := align8_mod (4 * nNets); omega)
  have ha5 := hstep htF ha4 (by have := align8_mod (4 * nNets); omega)
  have ha6 := hstep htIn ha5 (by have := align8_mod (4 * nNets); have := align8_mod nNets; omega)
  have ha7 := hstep htOu ha6 (by
    have := align8_mod (4 * nNets); have := align8_mod nNets; have := align8_mod (4 * nIn); omega)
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

private def artPadRest (s : ArCtxState) (aig : List (BitVec 64))
    (O nNets nIn nOut top0 : Nat) (stkN stkP memoN : List (BitVec 32))
    (memoV dense : List (BitVec 64)) (gsy : List (BitVec 32)) (gcl gch : List (BitVec 64))
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 s.aig aig ⋆ region (s.olit + BitVec.ofNat 64 (4 * O)) (align8 (4 * O) - 4 * O) ⋆
  region (s.bind + BitVec.ofNat 64 (4 * nNets)) (align8 (4 * nNets) - 4 * nNets) ⋆
  region (s.rule_off + BitVec.ofNat 64 (4 * nNets)) (align8 (4 * nNets) - 4 * nNets) ⋆
  region (s.rule_n + BitVec.ofNat 64 (4 * nNets)) (align8 (4 * nNets) - 4 * nNets) ⋆
  region (s.partner + BitVec.ofNat 64 (4 * nNets)) (align8 (4 * nNets) - 4 * nNets) ⋆
  region (s.flipped + BitVec.ofNat 64 nNets) (align8 nNets - nNets) ⋆
  region (s.in_net + BitVec.ofNat 64 (4 * nIn)) (align8 (4 * nIn) - 4 * nIn) ⋆
  region (s.out_ref + BitVec.ofNat 64 (4 * nOut)) (align8 (4 * nOut) - 4 * nOut) ⋆
  gateScratchMem s stkN stkP memoN memoV dense gsy gcl gch ⋆
  region (s.w + BitVec.ofNat 64 top0) (s.wlen.toNat - top0) ⋆ R

private abbrev ArtLoopMem (cx art : BitVec 64) (s2 sCur : ArCtxState)
    (bC roC rnC pC : List (BitVec 32)) (fC : List (BitVec 8))
    (inC ouC olit : List (BitVec 32)) (aig : List (BitVec 64)) (O nNets nIn nOut top0 : Nat)
    (stkN stkP memoN : List (BitVec 32)) (memoV dense : List (BitVec 64))
    (gsy : List (BitVec 32)) (gcl gch : List (BitVec 64))
    (artBytes : List UInt8) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  arCtxMem cx sCur ⋆ (bytes art artBytes ⋆ (array (t := i32) s2.bind bC ⋆
    array (t := i32) s2.rule_off roC ⋆ array (t := i32) s2.rule_n rnC ⋆
    array (t := i32) s2.partner pC ⋆ array (t := i8) s2.flipped fC ⋆
    array (t := i32) s2.in_net inC ⋆ array (t := i32) s2.out_ref ouC ⋆
    array (t := i32) s2.olit olit ⋆
    artPadRest s2 aig O nNets nIn nOut top0 stkN stkP memoN memoV dense gsy gcl gch R))

private theorem art_unpack_tables {cx art : BitVec 64} {s : ArCtxState}
    {O nNets nIn nOut top0 : Nat} {aig : List (BitVec 64)}
    {olit bindArr ruleOff ruleN partnerArr : List (BitVec 32)} {flippedArr : List (BitVec 8)}
    {inNetArr outRefArr stkN stkP memoN : List (BitVec 32)} {memoV dense : List (BitVec 64)}
    {gsy : List (BitVec 32)} {gcl gch : List (BitVec 64)} {artBytes : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hol : olit.length = O) (hb : bindArr.length = nNets) (hro : ruleOff.length = nNets)
    (hrn : ruleN.length = nNets) (hp : partnerArr.length = nNets) (hf : flippedArr.length = nNets)
    (hin : inNetArr.length = nIn) (hout : outRefArr.length = nOut) (htop : s.top.toNat = top0)
    (hm : (aigArraysMem s aig olit ⋆
      netTablesMem s bindArr ruleOff ruleN partnerArr flippedArr inNetArr outRefArr ⋆
      gateScratchMem s stkN stkP memoN memoV dense gsy gcl gch ⋆
      (arCtxMem cx s ⋆ (region (s.w + s.top) (s.wlen.toNat - s.top.toNat) ⋆
       (bytes art artBytes ⋆ R)))) m) :
    ArtLoopMem cx art s s bindArr ruleOff ruleN partnerArr flippedArr inNetArr outRefArr olit
      aig O nNets nIn nOut top0 stkN stkP memoN memoV dense gsy gcl gch artBytes R m := by
  have hlen_s : ArCtxLengthsOk s := by ar_ctx_lengths
  simp only [ArtLoopMem, aigArraysMem, netTablesMem, artPadRest, fc_arrayPad, Ty.bytes, Ty.size,
    Nat.reduceDiv, Nat.reduceAdd, Nat.one_mul, hol, hb, hro, hrn, hp, hf, hin, hout, ← htop,
    show BitVec.ofNat 64 s.top.toNat = s.top from by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]] at hm ⊢
  framecalc using hm

private theorem art_pack_pos {cx art pos' : BitVec 64} (s : ArCtxState)
    {O nNets nIn nOut top0 : Nat} {aig : List (BitVec 64)}
    {olit bC roC rnC pC : List (BitVec 32)} {fC : List (BitVec 8)}
    {inC ouC stkN stkP memoN : List (BitVec 32)} {memoV dense : List (BitVec 64)}
    {gsy : List (BitVec 32)} {gcl gch : List (BitVec 64)} {artBytes : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hol : olit.length = O) (hb : bC.length = nNets) (hro : roC.length = nNets)
    (hrn : rnC.length = nNets) (hp : pC.length = nNets) (hf : fC.length = nNets)
    (hin : inC.length = nIn) (hout : ouC.length = nOut) (htop : s.top.toNat = top0)
    (hm : ArtLoopMem cx art s { s with pos := pos' } bC roC rnC pC fC inC ouC
      olit aig O nNets nIn nOut top0 stkN stkP memoN memoV dense gsy gcl gch artBytes R m) :
    let s' := { s with pos := pos' }
    (arCtxMem cx s' ⋆ aigArraysMem s' aig olit ⋆ netTablesMem s' bC roC rnC pC fC inC ouC ⋆
      gateScratchMem s' stkN stkP memoN memoV dense gsy gcl gch ⋆
      region (s'.w + s'.top) (s'.wlen.toNat - s'.top.toNat) ⋆ bytes art artBytes ⋆ R) m := by
  dsimp only [ArtLoopMem] at hm; have hlen_s : ArCtxLengthsOk { s with pos := pos' } := by
    ar_ctx_lengths
  simp only [aigArraysMem, netTablesMem, gateScratchMem, artPadRest, fc_arrayPad, Ty.bytes, Ty.size,
    Nat.reduceDiv, Nat.reduceAdd, Nat.one_mul, hol, hb, hro, hrn, hp, hf, hin, hout, ← htop,
    show BitVec.ofNat 64 s.top.toNat = s.top from by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]] at hm ⊢; framecalc using hm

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

private structure ArtLoopCtx where
  (cx art top15 : BitVec 64)
  (s s2 : ArCtxState)
  g : Aig
  aig : List (BitVec 64)
  (olit stkN stkP memoN : List (BitVec 32))
  (memoV dense : List (BitVec 64))
  gsy : List (BitVec 32)
  (gcl gch : List (BitVec 64))
  artBytes : List UInt8
  R : Mem 64 → Prop
  Q : Post [.bool]
  (h2 h3 h4 h5 : BitVec 32)
  hs2_len : ArCtxLengthsOk s2
  hQ : ArtQSpec cx art s g aig olit artBytes R Q
  hrep : AigRep g aig olit
  hgeom : TablesGeom s2 (g.I + 1 + g.ands.length) g.outs.length
    h5.toNat h3.toNat h4.toNat top15.toNat
  hbounds : 776 ≤ top15.toNat ∧ top15.toNat ≤ s.wlen.toNat ∧ s.w.toNat + s.wlen.toNat < 2 ^ 64 ∧
    art.toNat + artBytes.length < 2 ^ 64 ∧ s.M.toNat ≤ 0x3FFFFFF0 ∧ s.M.toNat = g.M ∧
    s.I.toNat = g.I ∧ s.A.toNat = g.ands.length ∧ s.O.toNat = g.outs.length
  hs2_eqs : s2.w = s.w ∧ s2.wlen = s.wlen ∧ s2.art = art ∧ 4 * s2.nw.toNat = artBytes.length ∧
    4 * s2.nw.toNat ≤ artBytes.length ∧ 10 + h5.toNat + h3.toNat + h4.toNat ≤ s2.nw.toNat ∧
    s2.M = s.M ∧ s2.I = s.I ∧ s2.A = s.A ∧ s2.O = s.O ∧ s2.spec = h2 ∧ s2.n_in = h3 ∧
    s2.n_out = h4 ∧ s2.n_nets = h5 ∧ s2.rs_n = 0#32 ∧ s2.rs_ptop = 0#64 ∧
    s2.rs_cap = 0#32 ∧ s2.rs_pcap = 0#64 ∧ s2.ptop = s.ptop ∧ s2.tn = s.tn ∧
    s2.qn = s.qn ∧ s2.pc = s.pc ∧ s2.tc = s.tc ∧ s2.cur_nr = s.cur_nr ∧
    s2.top.toNat = top15.toNat ∧ MasksOk s2.modW s2.mlo s2.mhi
  hh_ok : h2 = BitVec.ofNat 32 (wordAt artBytes 2) ∧ (h2 = 0#32 ∨ h2 = 1#32 ∨ h2 = 2#32) ∧
    (h2 ≠ 2#32 → h3.toNat % 2 = 0 ∧ 2 ≤ h3.toNat) ∧ h3 = s.I ∧ h3.toNat ≤ 0x3FFFFFFF ∧
    (if h2 = 2#32 then h4.toNat % 2 = 0 ∧ 2 ≤ h4.toNat ∧ h4.toNat / 2 ≤ 128
     else 1 ≤ h4.toNat ∧ h4.toNat ≤ 128) ∧ h4 = s.O ∧ h5.toNat ≤ 0x3FFFFFFF
  hslens : stkN.length = arTTStk ∧ stkP.length = arTTStk ∧ memoN.length = arTTMaxAnd ∧
    memoV.length = arTTMaxAnd ∧ dense.length = 128 ∧ gsy.length = 85 ∧ gcl.length = 16 ∧
    gch.length = 16

private theorem art_fail_ctx (C : ArtLoopCtx) (s' : ArCtxState)
    {bC roC rnC pC inC ouC : List (BitVec 32)} {fC : List (BitVec 8)} {m : Mem 64}
    (lb : bC.length = C.h5.toNat) (lro : roC.length = C.h5.toNat) (lrn : rnC.length = C.h5.toNat)
    (lp : pC.length = C.h5.toNat) (lf : fC.length = C.h5.toNat) (lin : inC.length = C.h3.toNat)
    (lou : ouC.length = C.h4.toNat) (hw' : s'.w = C.s.w) (hwl' : s'.wlen = C.s.wlen)
    (hm : ArtLoopMem C.cx C.art C.s2 s' bC roC rnC pC fC inC ouC C.olit C.aig
      C.g.outs.length C.h5.toNat C.h3.toNat C.h4.toNat C.top15.toNat C.stkN C.stkP C.memoN C.memoV
      C.dense C.gsy C.gcl C.gch C.artBytes C.R m) : C.Q (false, ⟨⟩) m := by
  dsimp only [ArtLoopMem] at hm; have hlen_s' : ArCtxLengthsOk s' := by ar_ctx_lengths
  obtain ⟨h776, ht15, hfit, _⟩ := C.hbounds; obtain ⟨hs2_w, hs2_wl, _⟩ := C.hs2_eqs
  obtain ⟨hsn, hsp, hmn, hmv, hd, hgy, hcl, hch⟩ := C.hslens
  have hm3 := tables_collapse_avail C.hgeom h776 (hs2_wl ▸ ht15)
    (by rw [hs2_w, hs2_wl]; exact hfit) C.hrep.aig_len C.hrep.olit_len
    lb lro lrn lp lf lin lou hsn hsp hmn hmv hd hgy hcl hch
    (R := arCtxMem C.cx s' ⋆ bytes C.art C.artBytes ⋆ C.R) (m := m) (by
      simp only [aigArraysMem, netTablesMem, artPadRest, fc_arrayPad, Ty.bytes, Ty.size,
        Nat.reduceDiv, Nat.reduceAdd, Nat.one_mul, C.hrep.olit_len, lb, lro, lrn, lp, lf, lin,
        lou] at hm ⊢
      framecalc using hm)
  exact C.hQ false m (Or.inl ⟨rfl, s', hw', hwl',
    by clear hm; rw [hs2_w, hs2_wl] at hm3; framecalc using hm3⟩)

private theorem art_build_true_post (C : ArtLoopCtx)
    {bC roC rnC pC inC ouC : List (BitVec 32)} {fC : List (BitVec 8)} {mC : Mem 64}
    {idx : BitVec 32} (lb : bC.length = C.h5.toNat) (lro : roC.length = C.h5.toNat)
    (lrn : rnC.length = C.h5.toNat) (lp : pC.length = C.h5.toNat) (lf : fC.length = C.h5.toNat)
    (linC : inC.length = C.h3.toNat) (louC : ouC.length = C.h4.toNat)
    (hinvA : ∀ k < C.h5.toNat,
      (bC.getD k 0#32 ≠ cNone32 → (bC.getD k 0#32).toNat ≤ 2 * C.g.M + 1) ∧
      rnC.getD k 0#32 = cNone32 ∧ pC.getD k 0#32 = cNone32 ∧ fC.getD k 0#8 = 0#8)
    (hinvB : ∀ k < C.h3.toNat, (C.h2 = 2#32 ∧ inC.getD k 0#32 = cNone32) ∨
      ((inC.getD k 0#32).toNat < C.h5.toNat ∧
       (bC.getD (inC.getD k 0#32).toNat 0#32).toNat = 2 * (k + 1)))
    (hinvC : ∀ k < C.h4.toNat,
      (C.h2 = 2#32 ∧ ouC.getD k 0#32 = cNone32 ∧ C.g.outs.getD k 0 ≤ 1) ∨
      (((ouC.getD k 0#32) >>> 1).toNat < C.h5.toNat ∧
       let bk := bC.getD ((ouC.getD k 0#32) >>> 1).toNat 0#32
       bk ≠ cNone32 ∧ (bk ^^^ ((ouC.getD k 0#32) &&& 1#32)).toNat = C.g.outs.getD k 0))
    (hjC_eq : idx.toNat = C.h4.toNat)
    (hmC : ArtLoopMem C.cx C.art C.s2
      { C.s2 with pos := BitVec.ofNat 64 (10 + C.h5.toNat + C.h3.toNat + idx.toNat) }
      bC roC rnC pC fC inC ouC C.olit C.aig C.g.outs.length C.h5.toNat C.h3.toNat
      C.h4.toNat C.top15.toNat C.stkN C.stkP C.memoN C.memoV C.dense C.gsy C.gcl C.gch
      C.artBytes C.R mC) : C.Q (true, ⟨⟩) mC := by
  obtain ⟨_, ht15, _, _, _, _, hI_eq, _, hO_eq⟩ := C.hbounds
  obtain ⟨hs2_w, hs2_wl, hs2_art, hs2_nw4, _, hs2_pos_lt, hs2_M, hs2_I, hs2_A, hs2_O,
    hs2_spec, hs2_nin, hs2_nout, hs2_nnets, hs2_rn, hs2_rpt, hs2_rc, hs2_rpc,
    hs2_ptop, hs2_tn, hs2_qn, hs2_pc, hs2_tc, hs2_cnr, hs2_top, hmasks2⟩ := C.hs2_eqs
  obtain ⟨hh2_word, hspec, hh3_ev, hh3_I, _, hh4_bd, hh4_O, hh5_le⟩ := C.hh_ok
  obtain ⟨hsn, hsp, hmn, hmv, hd, hgy, hcl, hch⟩ := C.hslens
  let sFin : ArCtxState :=
    { C.s2 with pos := BitVec.ofNat 64 (10 + C.h5.toNat + C.h3.toNat + C.h4.toNat) }
  have hm_fin := art_pack_pos (pos' := BitVec.ofNat 64 (10 + C.h5.toNat + C.h3.toNat + C.h4.toNat))
    C.s2 C.hrep.olit_len lb lro lrn lp lf linC louC hs2_top (by rw [hjC_eq] at hmC; exact hmC)
  have h10_lt : 10 + C.h5.toNat + C.h3.toNat + C.h4.toNat < 2 ^ 64 := by
    have := C.h5.isLt; have := C.h3.isLt; have := C.h4.isLt; omega
  have hsFin_pos :
      sFin.pos.toNat = 10 + sFin.n_nets.toNat + sFin.n_in.toNat + sFin.n_out.toNat := by
    change (BitVec.ofNat 64 (10 + C.h5.toNat + C.h3.toNat + C.h4.toNat)).toNat =
      10 + C.s2.n_nets.toNat + C.s2.n_in.toNat + C.s2.n_out.toNat
    rw [hs2_nnets, hs2_nin, hs2_nout, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h10_lt]
  have hsFin_top : sFin.top.toNat = tablesEndTop (C.g.I + 1 + C.g.ands.length) C.g.outs.length
      sFin.n_nets.toNat sFin.n_in.toNat sFin.n_out.toNat := by
    change C.s2.top.toNat = _; rw [hs2_top, hs2_nnets, hs2_nin, hs2_nout]; exact C.hgeom.top_eq
  have hsFin_geom : TablesGeom sFin (C.g.I + 1 + C.g.ands.length) C.g.outs.length
      sFin.n_nets.toNat sFin.n_in.toNat sFin.n_out.toNat sFin.top.toNat := by
    rw [show sFin.n_nets = C.h5 from hs2_nnets, show sFin.n_in = C.h3 from hs2_nin,
      show sFin.n_out = C.h4 from hs2_nout, show sFin.top.toNat = C.top15.toNat from hs2_top]
    exact ⟨C.hgeom.top_eq, C.hgeom.aig_eq, C.hgeom.olit_eq, C.hgeom.bind_eq, C.hgeom.rule_off_eq,
      C.hgeom.rule_n_eq, C.hgeom.partner_eq, C.hgeom.flipped_eq, C.hgeom.in_net_eq,
      C.hgeom.out_ref_eq, C.hgeom.stk_n_eq, C.hgeom.stk_p_eq, C.hgeom.memo_n_eq, C.hgeom.memo_v_eq,
      C.hgeom.dense_eq, C.hgeom.gsy_eq, C.hgeom.gcl_eq, C.hgeom.gch_eq⟩
  have hI3 : C.h3.toNat = C.g.I := by rw [← hI_eq, hh3_I]
  have hO4 : C.h4.toNat = C.g.outs.length := by rw [← hO_eq, hh4_O]
  have hsFin_spec : sFin.spec = C.h2 := hs2_spec
  have hbindRep : BindRep sFin C.g bC inC ouC :=
    ⟨by change C.s2.n_nets.toNat ≤ 0x3FFFFFFF; rw [hs2_nnets]; exact hh5_le,
     by change C.s2.n_nets.toNat ≤ bC.length; rw [hs2_nnets]; omega,
     fun v hv hne => (hinvA v (hs2_nnets ▸ hv)).1 hne, hsFin_spec ▸ hspec,
     by change C.s2.n_in.toNat ≤ inC.length; rw [hs2_nin]; omega,
     by change C.s2.n_in.toNat = C.g.I; rw [hs2_nin]; exact hI3,
     fun hns => by rw [hsFin_spec] at hns; rw [← hI3]; exact hh3_ev hns,
     fun i hi => by rw [hs2_nin] at hi; rw [hsFin_spec, hs2_nnets]; exact hinvB i hi,
     by change C.s2.n_out.toNat ≤ ouC.length; rw [hs2_nout]; omega, hs2_nout ▸ hO4,
     fun hs2 => by
       rw [hsFin_spec] at hs2; simp only [hs2, ↓reduceIte] at hh4_bd; rw [← hO4]; exact hh4_bd.1,
     by dsimp only [ArCtxState.modW]; rw [hsFin_spec]
        change 1 ≤ (if C.h2 = 2#32 then C.s2.n_out.toNat / 2 else C.s2.n_out.toNat) ∧
          (if C.h2 = 2#32 then C.s2.n_out.toNat / 2 else C.s2.n_out.toNat) ≤ 128
        rw [hs2_nout]
        by_cases hc2 : C.h2 = 2#32 <;> simp only [hc2, ↓reduceIte] at hh4_bd ⊢ <;> omega,
     fun j hj => by rw [hs2_nout] at hj; rw [hsFin_spec, hs2_nnets]; exact hinvC j hj⟩
  refine C.hQ true mC (Or.inr ⟨rfl, sFin, bC, roC, rnC, pC, fC, inC, ouC,
    C.stkN, C.stkP, C.memoN, C.memoV, C.dense, C.gsy, C.gcl, C.gch,
    hs2_w, hs2_wl, hs2_art, hs2_nw4, hsFin_pos,
    by rw [hsFin_pos, show sFin.n_nets = C.h5 from hs2_nnets, show sFin.n_in = C.h3 from hs2_nin,
      show sFin.n_out = C.h4 from hs2_nout]; exact hs2_pos_lt,
    hs2_M, hs2_I, hs2_A, hs2_O, by change C.s2.n_nets.toNat ≤ _; rw [hs2_nnets]; exact hh5_le,
    hsFin_spec ▸ hh2_word, hsFin_spec ▸ hspec,
    hs2_rn, hs2_rpt, hs2_rc, hs2_rpc, hs2_ptop, hs2_tn, hs2_qn, hs2_pc, hs2_tc, hs2_cnr, hsFin_top,
    by change C.s2.top.toNat ≤ C.s2.wlen.toNat; rw [hs2_top, hs2_wl]; exact ht15,
    hsFin_geom, hmasks2, hbindRep,
    hs2_nnets ▸ lb, hs2_nnets ▸ lro, hs2_nnets ▸ lrn, hs2_nnets ▸ lp, hs2_nnets ▸ lf,
    hs2_nin ▸ linC, hs2_nout ▸ louC, hsn, hsp, hmn, hmv, hd, hgy, hcl, hch,
    fun i hi => (hinvA i (hs2_nnets ▸ hi)).2.2.2,
    fun σ => ⟨⟨by change C.s2.n_nets.toNat ≤ pC.length; rw [hs2_nnets]; omega,
      fun v hv hne => absurd (hinvA v (hs2_nnets ▸ hv)).2.2.1 hne⟩,
      ⟨by change C.s2.n_nets.toNat ≤ roC.length; rw [hs2_nnets]; omega,
       by change C.s2.n_nets.toNat ≤ rnC.length; rw [hs2_nnets]; omega,
       by change C.s2.rs_n.toNat ≤ C.s2.rs_cap.toNat; simp [hs2_rn, hs2_rc],
       by change C.s2.rs_ptop.toNat ≤ C.s2.rs_pcap.toNat; simp [hs2_rpt, hs2_rpc],
       by change C.s2.rs_cap.toNat ≤ 0; simp [hs2_rc],
       by change C.s2.rs_cap.toNat ≤ 0; simp [hs2_rc],
       by change C.s2.rs_cap.toNat ≤ 0; simp [hs2_rc],
       by change C.s2.rs_pcap.toNat ≤ 0; simp [hs2_rpc],
       fun i hi => by change i < C.s2.rs_n.toNat at hi; simp [hs2_rn] at hi,
       fun v hv hne => absurd (hinvA v (hs2_nnets ▸ hv)).2.1 hne⟩⟩, hm_fin⟩)

private structure ArtLoopSt where
  ok : Bool
  idx : BitVec 32

local elab "emit_art_subexprs!" : command => do
  let rep (n : Nat) (s : String) := String.join (List.replicate n s)
  let p0 := "letSkip 2, jnzF, letSkip 1, storeSkip 1, letSkip 3, storeSkip 1, " ++
    "letSkip 1, storeSkip 1" ++ rep 10 ", callSkip 1, jnzT"
  let p1 := p0 ++ ", letSkip 1, jnzF, letSkip 1, jnzF, letSkip 1, jnzF, group, body 0, " ++
    "letSkip 2, loadSkip 1, letSkip 1, jnzF, letSkip 1, jnzF" ++
    rep 7 ", letSkip 1, storeSkip 1" ++ ", group, body 0"
  let a2 := ", letSkip 1, loadSkip 1, letSkip 2, callSkip 1, letSkip 1, storeSkip 1"
  let p2 := p1 ++ ", letSkip 1, loadSkip 1, letSkip 2, loadSkip 1, letSkip 3, loadSkip 1, " ++
    "letSkip 3, loadSkip 1, letSkip 1, loadSkip 1, letSkip 2, jnzF" ++ rep 4 a2 ++
    ", letSkip 1, loadSkip 1, letSkip 1, callSkip 1, letSkip 1, storeSkip 1" ++ rep 2 a2
  let p3 := p2 ++ rep 4 ", letSkip 2, callSkip 1, letSkip 1, storeSkip 1" ++
    rep 4 ", letSkip 1, callSkip 1, letSkip 1, storeSkip 1"
  let pA := p3 ++ rep 15 ", letSkip 1, loadSkip 1, letSkip 1, jnzF"
  let pB := pA ++ ", group, body 0, letSkip 1, loadSkip 1, letSkip 1, jnzF"
  let pC := pB ++ ", group, body 0, letSkip 1, loadSkip 1, letSkip 1, jnzF"
  for (nm, steps) in #[("artHdrChkExpr", p0), ("artAlloc1Expr", p1), ("artAlloc2Expr", p2),
      ("artNullChkExpr", p3), ("artLoopAExpr", pA), ("artLoopBExpr", pB), ("artLoopCExpr", pC)] do
    let cmd := s!"c0_subexpr! {nm} from ar_parse_art_header_and_tables_body at [{steps}]"
    match Lean.Parser.runParserCategory (← Lean.getEnv) `command cmd "<art_subexprs>" with
    | .ok stx => Lean.Elab.Command.elabCommand stx
    | .error err => throwError "emit_art_subexprs!: {err}"

emit_art_subexprs!

private theorem art_loopC_wp (Γ : LeanQbe.T.Env) (hNW : Γ.Has "ar_next_word" arNextWordSpec)
    (C : ArtLoopCtx) {X : XPost} {bC roC rnC pC inC outRefArr : List (BitVec 32)}
    {fC : List (BitVec 8)} {m : Mem 64} (okB : Bool) (idxB : BitVec 32)
    (lb : bC.length = C.h5.toNat) (lro : roC.length = C.h5.toNat) (lrn : rnC.length = C.h5.toNat)
    (lp : pC.length = C.h5.toNat) (lf : fC.length = C.h5.toNat)
    (linC : inC.length = C.h3.toNat) (lou0 : outRefArr.length = C.h4.toNat)
    (hinvA : ∀ k < C.h5.toNat,
      (bC.getD k 0#32 ≠ cNone32 → (bC.getD k 0#32).toNat ≤ 2 * C.g.M + 1) ∧
      rnC.getD k 0#32 = cNone32 ∧ pC.getD k 0#32 = cNone32 ∧ fC.getD k 0#8 = 0#8)
    (hinvB : ∀ k < C.h3.toNat, (C.h2 = 2#32 ∧ inC.getD k 0#32 = cNone32) ∨
      ((inC.getD k 0#32).toNat < C.h5.toNat ∧
       (bC.getD (inC.getD k 0#32).toNat 0#32).toNat = 2 * (k + 1)))
    (hm0 : ArtLoopMem C.cx C.art C.s2
      { C.s2 with pos := BitVec.ofNat 64 (10 + C.h5.toNat + C.h3.toNat) }
      bC roC rnC pC fC inC outRefArr C.olit C.aig C.g.outs.length C.h5.toNat C.h3.toNat
      C.h4.toNat C.top15.toNat C.stkN C.stkP C.memoN C.memoV C.dense C.gsy C.gcl C.gch
      C.artBytes C.R m) : wp Γ C.Q X (artLoopCExpr C.cx 0#64 0#64 okB idxB) m := by
  obtain ⟨_, _, _, hart_fit, _, _, _, _, hO_eq⟩ := C.hbounds
  obtain ⟨hs2_w, hs2_wl, hs2_art, _, hs2_nw_le, hs2_pos_le, _, _, _, _, hs2_spec, _, hs2_nout,
      hs2_nnets, _⟩ := C.hs2_eqs
  obtain ⟨_, _, _, _, _, _, hh4_O, _⟩ := C.hh_ok
  have hlb_s2 : bC.length = C.s2.n_nets.toNat := by rw [lb, hs2_nnets]
  refine wp_while_record_mem (α := ArtLoopSt) (fun st => (st.ok, st.idx, ()))
    (fun st => C.h4.toNat - st.idx.toNat)
    (fun st mC => ∃ ouC : List (BitVec 32), st.idx.toNat ≤ C.h4.toNat ∧ ouC.length = C.h4.toNat ∧
      ArtLoopMem C.cx C.art C.s2
        { C.s2 with pos := BitVec.ofNat 64 (10 + C.h5.toNat + C.h3.toNat + st.idx.toNat) }
        bC roC rnC pC fC inC ouC C.olit C.aig C.g.outs.length C.h5.toNat C.h3.toNat
        C.h4.toNat C.top15.toNat C.stkN C.stkP C.memoN C.memoV C.dense C.gsy C.gcl C.gch
        C.artBytes C.R mC ∧ (∀ k < st.idx.toNat,
        (C.h2 = 2#32 ∧ ouC.getD k 0#32 = cNone32 ∧ C.g.outs.getD k 0 ≤ 1) ∨
        (((ouC.getD k 0#32) >>> 1).toNat < C.h5.toNat ∧
         let bk := bC.getD ((ouC.getD k 0#32) >>> 1).toNat 0#32
         bk ≠ cNone32 ∧ (bk ^^^ ((ouC.getD k 0#32) &&& 1#32)).toNat = C.g.outs.getD k 0)))
    (fun JC hJC => by
      conv => arg 4; whnf
      sym =>
        fsteps_nogrp
        ftactic =>
          exact hJC ⟨okB, 0#32⟩ m ⟨outRefArr, by simp, lou0, by simpa using hm0,
            fun k hk => by simp at hk⟩)
    (fun JC stC mC ⟨ouC, hjC, louC, hmC, hinvC⟩ hJC => by
      clear hm0 outRefArr lou0; dsimp only [ArtLoopMem] at hmC
      let kPos := 10 + C.h5.toNat + C.h3.toNat + stC.idx.toNat
      have hsC0_len : ArCtxLengthsOk { C.s2 with pos := BitVec.ofNat 64 kPos } :=
        arCtxLengthsOk_copy C.hs2_len
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hjC_lt : stC.idx.toNat < C.h4.toNat := by
              clear hmC hinvA hinvB hinvC hJC; rw [← hs2_nout]; c0_grind
            have hk_lt64 : kPos + 1 < 2 ^ 64 := by dsimp only [kPos]; omega
            have hk_nw : kPos < C.s2.nw.toNat := by dsimp only [kPos]; omega
            let sC1 := { C.s2 with pos := BitVec.ofNat 64 (kPos + 1) }
            have hsC1_len : ArCtxLengthsOk sC1 := arCtxLengthsOk_copy C.hs2_len
            have holj : stC.idx.toNat < C.olit.length := by
              rw [C.hrep.olit_len, ← hO_eq, ← congrArg BitVec.toNat hh4_O]; exact hjC_lt
            have houj : stC.idx.toNat < ouC.length := louC ▸ hjC_lt
            have hjC1 : (stC.idx + 1#32).toNat = stC.idx.toNat + 1 := by
              clear hmC hinvA hinvB hinvC hJC; bv_omega
            refine wp_call_of_spec _ _ ((hNW_known hNW C.art kPos hk_lt64) _ _ _ _
              ⟨C.s2, C.artBytes, _, hs2_art, hart_fit, hs2_nw_le, hk_nw, hmC, ?_⟩)
            intro r mC' _ hmC_ok
            have hfailC : C.Q (false, ⟨⟩) mC' :=
              art_fail_ctx C sC1 lb lro lrn lp lf linC louC hs2_w hs2_wl hmC_ok
          fsteps
          all_goals ftactic => try exact hfailC
          · ftactic =>
              have hspec2 : C.h2 = 2#32 := by
                clear hmC hmC_ok hinvA hinvB hinvC hfailC hJC; rw [← hs2_spec]; bv_omega
              have hol_le1 : C.g.outs.getD stC.idx.toNat 0 ≤ 1 := by
                have hle1 : (C.olit.getD stC.idx.toNat 0#32).toNat ≤ 1 := by
                  clear hmC hmC_ok hinvA hinvB hinvC hfailC hJC; c0_grind
                rwa [← C.hrep.olit_eq stC.idx.toNat
                  (by rw [← hO_eq, ← congrArg BitVec.toNat hh4_O]; exact hjC_lt)]
              refine hJC ⟨true, stC.idx + 1#32⟩ _
                (by dsimp only; rw [hjC1]; exact Nat.sub_lt_sub_left hjC_lt (Nat.lt_succ_self _))
                ⟨ouC.set stC.idx.toNat cNone32, by dsimp only; rw [hjC1]; exact hjC_lt,
                 by simp [louC], by
                   dsimp only [ArtLoopMem, kPos]
                   rw [hjC1, ← Nat.add_assoc, show cNone32 = (4294967295 : BitVec 32) from rfl]
                   clear hmC hmC_ok hinvA hinvB hinvC hfailC hJC; framecalc, fun k hk => ?_⟩
              dsimp only at hk; rw [hjC1] at hk
              rw [getD_set_nat 0#32 ouC stC.idx.toNat cNone32 (by omega)]
              by_cases hlt : k < stC.idx.toNat
              · simp only [show k ≠ stC.idx.toNat by omega, ↓reduceIte]; exact hinvC k hlt
              · simp only [show k = stC.idx.toNat by omega, ↓reduceIte]
                exact Or.inl ⟨hspec2, trivial, hol_le1⟩
          · ftactic =>
              have hr_lt : (r >>> 1#32).toNat < C.h5.toNat := by
                clear hmC hmC_ok hinvA hinvB hinvC hfailC hJC; rw [← hs2_nnets]
                change (r >>> (1 : BitVec 32)).toNat < C.s2.n_nets.toNat; c0_grind
              have hr_div : (r >>> 1#32).toNat = r.toNat / 2 := FC.Ext.bv32_ushr1_toNat r
              have hget_b : bC.getD (r >>> 1#32).toNat 0#32 =
                  bC[r.toNat / 2]'(by rw [lb, ← hr_div]; exact hr_lt) := by
                rw [List.getD_eq_getElem?_getD,
                  List.getElem?_eq_getElem (lb ▸ hr_lt), Option.getD_some]
                exact congrArg _ (by simp)
              have hb_ne : bC.getD (r >>> 1#32).toNat 0#32 ≠ cNone32 := by
                clear hmC hmC_ok hinvA hinvB hinvC hfailC hJC
                rw [hget_b]; dsimp only [cNone32]; c0_grind
              have hxor_eq : (bC.getD (r >>> 1#32).toNat 0#32 ^^^ (r &&& 1#32)) =
                  C.olit.getD stC.idx.toNat 0#32 := by
                clear hmC hmC_ok hinvA hinvB hinvC hfailC hJC
                rw [hget_b, List.getD_eq_getElem?_getD,
                  List.getElem?_eq_getElem holj, Option.getD_some]; c0_grind
              refine hJC ⟨true, stC.idx + 1#32⟩ _
                (by dsimp only; rw [hjC1]; exact Nat.sub_lt_sub_left hjC_lt (Nat.lt_succ_self _))
                ⟨ouC.set stC.idx.toNat r, by dsimp only; rw [hjC1]; exact hjC_lt, by simp [louC],
                 by dsimp only [ArtLoopMem, kPos]; rw [hjC1, ← Nat.add_assoc]
                    clear hmC hmC_ok hinvA hinvB hinvC hfailC hJC; framecalc, fun k hk => ?_⟩
              dsimp only at hk; rw [hjC1] at hk; rw [getD_set_nat 0#32 ouC _ r (by omega)]
              by_cases hlt : k < stC.idx.toNat
              · simp only [show k ≠ stC.idx.toNat by omega, ↓reduceIte]; exact hinvC k hlt
              · simp only [show k = stC.idx.toNat by omega, ↓reduceIte]
                refine Or.inr ⟨hr_lt, hb_ne, ?_⟩
                rw [show (r >>> 1 : BitVec 32).toNat = (r >>> 1#32).toNat from rfl, hxor_eq]
                exact C.hrep.olit_eq stC.idx.toNat
                  (by rw [← hO_eq, ← congrArg BitVec.toNat hh4_O]; exact hjC_lt)
        · fsteps
          ftactic =>
            have hjC_eq : stC.idx.toNat = C.h4.toNat := by
              clear hmC hinvA hinvB hinvC hJC; rw [← hs2_nout]; bv_omega
            exact art_build_true_post C lb lro lrn lp lf linC louC hinvA hinvB
              (fun k hk => hinvC k (hjC_eq ▸ hk)) hjC_eq hmC)

private theorem art_loopB_wp (Γ : LeanQbe.T.Env) (hNW : Γ.Has "ar_next_word" arNextWordSpec)
    (C : ArtLoopCtx) {X : XPost} {bC roC rnC pC inNetArr outRefArr : List (BitVec 32)}
    {fC : List (BitVec 8)} {m : Mem 64} (okA : Bool) (idxA : BitVec 32)
    (lb : bC.length = C.h5.toNat) (lro : roC.length = C.h5.toNat) (lrn : rnC.length = C.h5.toNat)
    (lp : pC.length = C.h5.toNat) (lf : fC.length = C.h5.toNat)
    (lin0 : inNetArr.length = C.h3.toNat) (lou0 : outRefArr.length = C.h4.toNat)
    (hinvA : ∀ k < C.h5.toNat,
      (bC.getD k 0#32 ≠ cNone32 → (bC.getD k 0#32).toNat ≤ 2 * C.g.M + 1) ∧
      rnC.getD k 0#32 = cNone32 ∧ pC.getD k 0#32 = cNone32 ∧ fC.getD k 0#8 = 0#8)
    (hm0 : ArtLoopMem C.cx C.art C.s2 { C.s2 with pos := BitVec.ofNat 64 (10 + C.h5.toNat) }
      bC roC rnC pC fC inNetArr outRefArr C.olit C.aig C.g.outs.length C.h5.toNat C.h3.toNat
      C.h4.toNat C.top15.toNat C.stkN C.stkP C.memoN C.memoV C.dense C.gsy C.gcl C.gch
      C.artBytes C.R m) : wp Γ C.Q X (artLoopBExpr C.cx 0#64 0#64 okA idxA) m := by
  obtain ⟨_, _, _, hart_fit, _⟩ := C.hbounds; obtain ⟨_, _, _, _, hh3_le, _⟩ := C.hh_ok
  obtain ⟨hs2_w, hs2_wl, hs2_art, _, hs2_nw_le, hs2_pos_le, _, _, _, _, hs2_spec, hs2_nin, _,
      hs2_nnets, _⟩ := C.hs2_eqs
  have hlb_s2 : bC.length = C.s2.n_nets.toNat := by rw [lb, hs2_nnets]
  refine wp_while_record_mem (α := ArtLoopSt) (fun st => (st.ok, st.idx, ()))
    (fun st => C.h3.toNat - st.idx.toNat)
    (fun st mB => ∃ inC : List (BitVec 32), st.idx.toNat ≤ C.h3.toNat ∧ inC.length = C.h3.toNat ∧
      ArtLoopMem C.cx C.art C.s2
        { C.s2 with pos := BitVec.ofNat 64 (10 + C.h5.toNat + st.idx.toNat) }
        bC roC rnC pC fC inC outRefArr C.olit C.aig C.g.outs.length C.h5.toNat C.h3.toNat
        C.h4.toNat C.top15.toNat C.stkN C.stkP C.memoN C.memoV C.dense C.gsy C.gcl C.gch
        C.artBytes C.R mB ∧ (∀ k < st.idx.toNat, (C.h2 = 2#32 ∧ inC.getD k 0#32 = cNone32) ∨
        ((inC.getD k 0#32).toNat < C.h5.toNat ∧
         (bC.getD (inC.getD k 0#32).toNat 0#32).toNat = 2 * (k + 1))))
    (fun JB hJB => by
      conv => arg 4; whnf
      sym =>
        fsteps_nogrp
        ftactic =>
          exact hJB ⟨okA, 0#32⟩ m ⟨inNetArr, by simp, lin0, by simpa using hm0,
            fun k hk => by simp at hk⟩)
    (fun JB stB mB ⟨inC, hiB, linC, hmB, hinvB⟩ hJB => by
      clear hm0 inNetArr lin0; dsimp only [ArtLoopMem] at hmB
      let kPos := 10 + C.h5.toNat + stB.idx.toNat
      have hsB0_len : ArCtxLengthsOk { C.s2 with pos := BitVec.ofNat 64 kPos } :=
        arCtxLengthsOk_copy C.hs2_len
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hiB_lt : stB.idx.toNat < C.h3.toNat := by
              clear hmB hinvA hinvB hJB; rw [← hs2_nin]; c0_grind
            have hk_lt64 : kPos + 1 < 2 ^ 64 := by dsimp only [kPos]; omega
            have hk_nw : kPos < C.s2.nw.toNat := by dsimp only [kPos]; omega
            let sB1 := { C.s2 with pos := BitVec.ofNat 64 (kPos + 1) }
            have hsB1_len : ArCtxLengthsOk sB1 := arCtxLengthsOk_copy C.hs2_len
            have hini : stB.idx.toNat < inC.length := linC ▸ hiB_lt
            have hiB1 : (stB.idx + 1#32).toNat = stB.idx.toNat + 1 := by
              clear hmB hinvA hinvB hJB; bv_omega
            refine wp_call_of_spec _ _ ((hNW_known hNW C.art kPos hk_lt64) _ _ _ _
              ⟨C.s2, C.artBytes, _, hs2_art, hart_fit, hs2_nw_le, hk_nw, hmB, ?_⟩)
            intro v mB' _ hmB_ok
            have hfailB : C.Q (false, ⟨⟩) mB' :=
              art_fail_ctx C sB1 lb lro lrn lp lf linC lou0 hs2_w hs2_wl hmB_ok
          fsteps
          all_goals ftactic => try exact hfailB
          · ftactic =>
              have hspec2 : C.h2 = 2#32 := by
                clear hmB hmB_ok hinvA hinvB hfailB hJB; rw [← hs2_spec]; bv_omega
              refine hJB ⟨true, stB.idx + 1#32⟩ _
                (by dsimp only; rw [hiB1]; exact Nat.sub_lt_sub_left hiB_lt (Nat.lt_succ_self _))
                ⟨inC.set stB.idx.toNat cNone32, by dsimp only; rw [hiB1]; exact hiB_lt,
                 by simp [linC], by
                   dsimp only [ArtLoopMem, kPos]
                   rw [hiB1, ← Nat.add_assoc, show cNone32 = (4294967295 : BitVec 32) from rfl]
                   clear hmB hmB_ok hinvA hinvB hfailB hJB; framecalc, fun k hk => ?_⟩
              dsimp only at hk; rw [hiB1] at hk; rw [getD_set_nat 0#32 inC _ cNone32 (by omega)]
              by_cases hlt : k < stB.idx.toNat
              · simp only [show k ≠ stB.idx.toNat by omega, ↓reduceIte]; exact hinvB k hlt
              · simp only [show k = stB.idx.toNat by omega, ↓reduceIte]
                exact Or.inl ⟨hspec2, trivial⟩
          · ftactic =>
              have hv_lt : v.toNat < C.h5.toNat := by
                clear hmB hmB_ok hinvA hinvB hfailB hJB; rw [← hs2_nnets]; bv_omega
              have hbv_eq : (bC.getD v.toNat 0#32).toNat = 2 * (stB.idx.toNat + 1) := by
                clear hmB hmB_ok hinvA hinvB hfailB hJB
                have h2eq : (2 * (stB.idx + 1) : BitVec 32).toNat = 2 * (stB.idx.toNat + 1) := by
                  bv_omega
                rw [show bC.getD v.toNat 0#32 = 2 * (stB.idx + 1) by c0_grind, h2eq]
              refine hJB ⟨true, stB.idx + 1#32⟩ _
                (by dsimp only; rw [hiB1]; exact Nat.sub_lt_sub_left hiB_lt (Nat.lt_succ_self _))
                ⟨inC.set stB.idx.toNat v, by dsimp only; rw [hiB1]; exact hiB_lt, by simp [linC],
                 by dsimp only [ArtLoopMem, kPos]; rw [hiB1, ← Nat.add_assoc]
                    clear hmB hmB_ok hinvA hinvB hfailB hJB; framecalc, fun k hk => ?_⟩
              dsimp only at hk; rw [hiB1] at hk; rw [getD_set_nat 0#32 inC _ v (by omega)]
              by_cases hlt : k < stB.idx.toNat
              · simp only [show k ≠ stB.idx.toNat by omega, ↓reduceIte]; exact hinvB k hlt
              · simp only [show k = stB.idx.toNat by omega, ↓reduceIte]
                exact Or.inr ⟨hv_lt, hbv_eq⟩
        · ftactic =>
            have hiB_eq : stB.idx.toNat = C.h3.toNat := by
              clear hmB hinvA hinvB hJB; rw [← hs2_nin]; bv_omega
            change wp Γ C.Q X (artLoopCExpr C.cx 0#64 0#64 stB.ok stB.idx) mB
            exact art_loopC_wp Γ hNW C stB.ok stB.idx lb lro lrn lp lf linC lou0 hinvA
              (fun k hk => hinvB k (hiB_eq ▸ hk)) (by rw [hiB_eq] at hmB; simpa using hmB))

private theorem art_loopA_wp (Γ : LeanQbe.T.Env) (hNW : Γ.Has "ar_next_word" arNextWordSpec)
    (C : ArtLoopCtx) {X : XPost}
    {bindArr ruleOff ruleN partnerArr inNetArr outRefArr : List (BitVec 32)}
    {flippedArr : List (BitVec 8)} {m : Mem 64} (ok9 : Bool)
    (hb0 : bindArr.length = C.h5.toNat) (hro0 : ruleOff.length = C.h5.toNat)
    (hrn0 : ruleN.length = C.h5.toNat) (hp0 : partnerArr.length = C.h5.toNat)
    (hf0 : flippedArr.length = C.h5.toNat) (lin0 : inNetArr.length = C.h3.toNat)
    (lou0 : outRefArr.length = C.h4.toNat)
    (hm0 : ArtLoopMem C.cx C.art C.s2 { C.s2 with pos := BitVec.ofNat 64 (10 + 0) }
      bindArr ruleOff ruleN partnerArr flippedArr inNetArr outRefArr C.olit C.aig
      C.g.outs.length C.h5.toNat C.h3.toNat C.h4.toNat C.top15.toNat C.stkN C.stkP C.memoN C.memoV
      C.dense C.gsy C.gcl C.gch C.artBytes C.R m) :
    wp Γ C.Q X (artLoopAExpr C.cx 0#64 0#64 ok9 0#32) m := by
  obtain ⟨_, _, _, hart_fit, hM_le, hM_eq, _⟩ := C.hbounds
  obtain ⟨hs2_w, hs2_wl, hs2_art, _, hs2_nw_le, hs2_pos_le, hs2_M, _, _, _, _, _, _,
      hs2_nnets, _⟩ := C.hs2_eqs
  refine wp_while_record_mem (α := ArtLoopSt) (fun st => (st.ok, st.idx, ()))
    (fun st => C.h5.toNat - st.idx.toNat)
    (fun st mA => ∃ (bC roC rnC pC : List (BitVec 32)) (fC : List (BitVec 8)),
      st.idx.toNat ≤ C.h5.toNat ∧ bC.length = C.h5.toNat ∧ roC.length = C.h5.toNat ∧
      rnC.length = C.h5.toNat ∧ pC.length = C.h5.toNat ∧ fC.length = C.h5.toNat ∧
      ArtLoopMem C.cx C.art C.s2 { C.s2 with pos := BitVec.ofNat 64 (10 + st.idx.toNat) }
        bC roC rnC pC fC inNetArr outRefArr C.olit C.aig C.g.outs.length C.h5.toNat
        C.h3.toNat C.h4.toNat C.top15.toNat C.stkN C.stkP C.memoN C.memoV C.dense C.gsy C.gcl
        C.gch C.artBytes C.R mA ∧ (∀ k < st.idx.toNat,
        (bC.getD k 0#32 ≠ cNone32 → (bC.getD k 0#32).toNat ≤ 2 * C.g.M + 1) ∧
        rnC.getD k 0#32 = cNone32 ∧ pC.getD k 0#32 = cNone32 ∧ fC.getD k 0#8 = 0#8))
    (fun JA hJA => by
      conv => arg 4; whnf
      sym =>
        fsteps_nogrp
        ftactic =>
          exact hJA ⟨ok9, 0#32⟩ m ⟨bindArr, ruleOff, ruleN, partnerArr, flippedArr,
            by simp, hb0, hro0, hrn0, hp0, hf0, hm0, fun k hk => by simp at hk⟩)
    (fun JA stA mA ⟨bC, roC, rnC, pC, fC, hiA, lb, lro, lrn, lp, lf, hmA, hinvA⟩ hJA => by
      clear hm0 bindArr ruleOff ruleN partnerArr flippedArr hb0 hro0 hrn0 hp0 hf0
      dsimp only [ArtLoopMem] at hmA; let kPos := 10 + stA.idx.toNat
      have hsA0_len : ArCtxLengthsOk { C.s2 with pos := BitVec.ofNat 64 kPos } :=
        arCtxLengthsOk_copy C.hs2_len
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hiA_lt : stA.idx.toNat < C.h5.toNat := by
              clear hmA hinvA hJA; rw [← hs2_nnets]; bv_omega
            have ⟨hbi, hrni, hroi, hpi, hfi⟩ :
                stA.idx.toNat < bC.length ∧ stA.idx.toNat < rnC.length ∧
                stA.idx.toNat < roC.length ∧ stA.idx.toNat < pC.length ∧
                stA.idx.toNat < fC.length :=
              ⟨lb ▸ hiA_lt, lrn ▸ hiA_lt, lro ▸ hiA_lt, lp ▸ hiA_lt, lf ▸ hiA_lt⟩
            have hiA1 : (stA.idx + 1#32).toNat = stA.idx.toNat + 1 := by
              have := C.h5.isLt
              rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            have hk_lt64 : kPos + 1 < 2 ^ 64 := by dsimp only [kPos]; omega
            have hk_nw : kPos < C.s2.nw.toNat := by dsimp only [kPos]; omega
            let sA1 := { C.s2 with pos := BitVec.ofNat 64 (kPos + 1) }
            have hsA1_len : ArCtxLengthsOk sA1 := arCtxLengthsOk_copy C.hs2_len
            refine wp_call_of_spec _ _ ((hNW_known hNW C.art kPos hk_lt64) _ _ _ _
              ⟨C.s2, C.artBytes, _, hs2_art, hart_fit, hs2_nw_le, hk_nw, hmA, ?_⟩)
            intro b mA' _ hmA_ok
            have hfailA : C.Q (false, ⟨⟩) mA' :=
              art_fail_ctx C sA1 lb lro lrn lp lf lin0 lou0 hs2_w hs2_wl hmA_ok
          fsteps_nogrp
          ftactic =>
            clear hmA
            refine wp_join_group (fun _ mJ1 =>
              (b ≠ cNone32 → b.toNat ≤ 2 * C.g.M + 1) ∧ mJ1 = mA') ?_ ?_
            · rintro J1 _ _ ⟨hb_ok, rfl⟩; clear hfailA
              sym =>
                fsteps
                ftactic =>
                  refine hJA ⟨true, stA.idx + 1#32⟩ _
                    (by dsimp only; rw [hiA1]
                        exact Nat.sub_lt_sub_left hiA_lt (Nat.lt_succ_self _))
                    ⟨bC.set stA.idx.toNat b, roC.set stA.idx.toNat 0#32,
                     rnC.set stA.idx.toNat cNone32, pC.set stA.idx.toNat cNone32,
                     fC.set stA.idx.toNat 0#8, by dsimp only; rw [hiA1]; exact hiA_lt,
                     by simp [lb], by simp [lro], by simp [lrn], by simp [lp], by simp [lf],
                     by dsimp only [ArtLoopMem, kPos]
                        rw [hiA1, ← Nat.add_assoc,
                          show cNone32 = (4294967295 : BitVec 32) from rfl]
                        clear hmA_ok hinvA hJA; framecalc, fun k hk => ?_⟩
                  dsimp only at hk; rw [hiA1] at hk
                  rw [getD_set_nat 0#32 bC stA.idx.toNat b (by omega),
                    getD_set_nat 0#32 rnC stA.idx.toNat cNone32 (by omega),
                    getD_set_nat 0#32 pC stA.idx.toNat cNone32 (by omega),
                    getD_set_nat 0#8 fC stA.idx.toNat 0#8 (by omega)]
                  by_cases hlt : k < stA.idx.toNat
                  · simp only [show k ≠ stA.idx.toNat by omega, ↓reduceIte]; exact hinvA k hlt
                  · simp only [show k = stA.idx.toNat by omega, ↓reduceIte]
                    exact ⟨hb_ok, trivial, trivial, trivial⟩
            · intro J1 hJ1; clear hJA hinvA
              sym =>
                fsteps
                all_goals ftactic => try exact hfailA
                · ftactic =>
                    refine ⟨fun _ => ?_, rfl⟩; clear hmA_ok hfailA hJ1
                    rw [← hM_eq, ← hs2_M]
                    have : C.s2.M.toNat ≤ 0x3FFFFFF0 := hs2_M ▸ hM_le
                    bv_omega
                · ftactic =>
                    refine ⟨fun h => absurd ?_ h, rfl⟩
                    clear hmA_ok hfailA hJ1; dsimp only [cNone32]; bv_omega
        · ftactic =>
            have hiA_eq : stA.idx.toNat = C.h5.toNat := by
              clear hmA hinvA hJA; rw [← hs2_nnets]; bv_omega
            change wp Γ C.Q X (artLoopBExpr C.cx 0#64 0#64 stA.ok stA.idx) mA
            exact art_loopB_wp Γ hNW C stA.ok stA.idx lb lro lrn lp lf lin0 lou0
              (fun k hk => hinvA k (hiA_eq ▸ hk)) (by rw [hiA_eq] at hmA; simpa using hmA))

/-! ## Pre-Loop Modular Phase Context & Theorems -/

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
private theorem art_pre_fail (P : ArtPreCtx) (s' : ArCtxState)
    (hw' : s'.w = P.s.w) (hwl' : s'.wlen = P.s.wlen) (m' : Mem 64)
    (hm' : (arCtxMem P.cx s' ⋆ (bytes P.art P.artBytes ⋆ P.framePre)) m') : P.Q (false, ⟨⟩) m' :=
  P.hQ false m' (Or.inl ⟨rfl, s', hw', hwl', art_pre_collapse P.hfit
    (by rw [P.htop_pre, P.hrep.aig_len, P.hrep.olit_len]) P.htop_le P.haig_ptr
    (by rw [P.hol_ptr, P.hrep.aig_len]) hm'⟩)
private theorem art_mid_fail (P : ArtPreCtx) (s' : ArCtxState) (top' : BitVec 64) (m' : Mem 64)
    (hw' : s'.w = P.s.w) (hwl' : s'.wlen = P.s.wlen)
    (hbt : P.s.top.toNat ≤ top'.toNat) (hle : top'.toNat ≤ P.s.wlen.toNat)
    (hm' : (arCtxMem P.cx s' ⋆
      (region (P.s.w + BitVec.ofNat 64 P.s.top.toNat) (top'.toNat - P.s.top.toNat) ⋆
       (region (P.s.w + top') (P.s.wlen.toNat - top'.toNat) ⋆ P.frameMid))) m') :
    P.Q (false, ⟨⟩) m' :=
  P.hQ false m' (Or.inl ⟨rfl, s', hw', hwl', art_mid_collapse P.hfit
    (by rw [P.htop_pre, P.hrep.aig_len, P.hrep.olit_len]) hbt hle P.haig_ptr
    (by rw [P.hol_ptr, P.hrep.aig_len]) hm'⟩)
private abbrev AllocStep (w prevTop pX nextTop : BitVec 64) (sz : Nat) : Prop :=
  (pX = 0#64 ∧ nextTop = prevTop) ∨ (pX ≠ 0#64 ∧ pX = w + BitVec.ofNat 64 (align8 prevTop.toNat) ∧
    nextTop.toNat = align8 prevTop.toNat + sz)
private theorem allocStep_ok {w prevTop pX nextTop : BitVec 64} {sz : Nat}
    (h : AllocStep w prevTop pX nextTop sz) (hne : pX ≠ 0#64) :
    pX = w + BitVec.ofNat 64 (align8 prevTop.toNat) ∧
      nextTop.toNat = align8 prevTop.toNat + sz := by
  rcases h with ⟨rfl, _⟩ | ⟨_, hp, ht⟩; · exact absurd rfl hne
  · exact ⟨hp, ht⟩

private structure ArtHdrSt (P : ArtPreCtx) where
  ok9 : Bool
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

private abbrev ArtHdrSt.mkSMid {P : ArtPreCtx} (H : ArtHdrSt P)
    (top7 pBind pRoff pRn pPart pFlip pIn pOut : BitVec 64) : ArCtxState :=
  { P.s with
    art := P.art, nw := P.art_len >>> 2, pos := 10#64, spec := H.h2, n_in := H.h3, n_out := H.h4,
    n_nets := H.h5, n_gates := H.h6, n_cones := H.h7, n_main := H.h8, mlo := H.mlo, mhi := H.mhi,
    top := top7, bind := pBind, rule_off := pRoff, rule_n := pRn, partner := pPart,
    flipped := pFlip, in_net := pIn, out_ref := pOut }

private abbrev ArtHdrSt.mkS2 {P : ArtPreCtx} (H : ArtHdrSt P)
    (top15 pBind pRoff pRn pPart pFlip pIn pOut : BitVec 64)
    (pStkN pStkP pMemN pMemV pDense pGsy pGcl pGch : BitVec 64) : ArCtxState :=
  { H.mkSMid top15 pBind pRoff pRn pPart pFlip pIn pOut with
    stk_n := pStkN, stk_p := pStkP, memo_n := pMemN, memo_v := pMemV,
    dense := pDense, gsy := pGsy, gcl := pGcl, gch := pGch }

private theorem art_null_chk_wp (Γ : LeanQbe.T.Env)
    (hNW : Γ.Has "ar_next_word" arNextWordSpec) (P : ArtPreCtx) (H : ArtHdrSt P) {X : XPost}
    (pBind pRoff pRn pPart pFlip pIn pOut pStkN pStkP pMemN pMemV pDense pGsy pGcl pGch : BitVec 64)
    (top15 : BitVec 64) (hb15 : P.s.top.toNat ≤ top15.toNat) (ht15 : top15.toNat ≤ P.s.wlen.toNat)
    (s2 : ArCtxState) (hs2_def : s2 = H.mkS2 top15 pBind pRoff pRn pPart pFlip pIn pOut
      pStkN pStkP pMemN pMemV pDense pGsy pGcl pGch)
    (hGeomOf : pBind ≠ 0#64 → pRoff ≠ 0#64 → pRn ≠ 0#64 → pPart ≠ 0#64 → pFlip ≠ 0#64 →
      pIn ≠ 0#64 → pOut ≠ 0#64 → pStkN ≠ 0#64 → pStkP ≠ 0#64 → pMemN ≠ 0#64 → pMemV ≠ 0#64 →
      pDense ≠ 0#64 → pGsy ≠ 0#64 → pGcl ≠ 0#64 → pGch ≠ 0#64 →
      TablesGeom s2 (P.g.I + 1 + P.g.ands.length) P.g.outs.length
        H.h5.toNat H.h3.toNat H.h4.toNat top15.toNat) {m_s2 : Mem 64}
    (hm_s2 : (arCtxMem P.cx s2 ⋆
      (region (P.s.w + BitVec.ofNat 64 P.s.top.toNat) (top15.toNat - P.s.top.toNat) ⋆
       (region (P.s.w + top15) (P.s.wlen.toNat - top15.toNat) ⋆ P.frameMid))) m_s2) :
    wp Γ P.Q X (artNullChkExpr P.cx 0#64 0#64 H.ok9 0#32) m_s2 := by
  have hs2_len : ArCtxLengthsOk s2 := hs2_def ▸ arCtxLengthsOk_copy P.hlen_s
  have ⟨hs2_w, hs2_wl, hs2_top⟩ : s2.w = P.s.w ∧ s2.wlen = P.s.wlen ∧ s2.top = top15 := by
    rw [hs2_def]; exact ⟨rfl, rfl, rfl⟩
  have hfail15 : P.Q (false, ⟨⟩) m_s2 := art_mid_fail P s2 top15 m_s2 hs2_w hs2_wl hb15 ht15 hm_s2
  sym =>
    fsteps_nogrp
    all_goals ftactic => try exact hfail15
    ftactic =>
      have hgeom : TablesGeom s2 (P.g.I + 1 + P.g.ands.length) P.g.outs.length
          H.h5.toNat H.h3.toNat H.h4.toNat top15.toNat := by
        apply hGeomOf <;>
          (subst hs2_def; intro h; subst h;
           dsimp only [ArtHdrSt.mkS2, ArtHdrSt.mkSMid] at *;
           exact ‹¬ 0#64 = (0 : BitVec 64)› rfl)
      clear hGeomOf hfail15
      have hm_for_pop : (array64 P.s.aig P.aig ⋆ (array (t := i32) P.s.olit P.olit ⋆
          (region (P.s.w + P.s.top) (top15.toNat - P.s.top.toNat) ⋆
            (arCtxMem P.cx s2 ⋆ region (P.s.w + top15) (P.s.wlen.toNat - top15.toNat) ⋆
              bytes P.art P.artBytes ⋆ P.R)))) m_s2 := by
        dsimp only [ArtPreCtx.frameMid] at hm_s2
        rw [show BitVec.ofNat 64 P.s.top.toNat = P.s.top from by
          rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]] at hm_s2
        framecalc using hm_s2 [-FC.region_open]
      clear hm_s2
      obtain ⟨bindArr, ruleOff, ruleN, partnerArr, flippedArr, inNetArr, outRefArr, stkN, stkP,
          memoN, memoV, dense, gsy, gcl, gch, hb_len, hro_len, hrn_len, hp_len, hf_len, hin_len,
          hout_len, hsn_len, hsp_len, hmn_len, hmv_len, hd_len, hgy_len, hcl_len, hch_len,
          hm_pop⟩ :=
        art_tables_pop_alloc (s0 := P.s) (s := s2) hgeom (by have := top15.isLt; omega)
          P.htop_pre hs2_w (by rw [hs2_def]) (by rw [hs2_def]) P.hol_ptr P.hrep.olit_len
          (aig := P.aig) (m := m_s2) (R := arCtxMem P.cx s2 ⋆
            region (P.s.w + top15) (P.s.wlen.toNat - top15.toNat) ⋆
            bytes P.art P.artBytes ⋆ P.R) hm_for_pop
      clear hm_for_pop
      have hm_unp0 : ArtLoopMem P.cx P.art s2 { s2 with pos := BitVec.ofNat 64 (10 + 0) }
          bindArr ruleOff ruleN partnerArr flippedArr inNetArr outRefArr
          P.olit P.aig P.g.outs.length H.h5.toNat H.h3.toNat H.h4.toNat top15.toNat
          stkN stkP memoN memoV dense gsy gcl gch P.artBytes P.R m_s2 := by
        have hp2 : s2.pos = 10#64 := by rw [hs2_def]
        rw [show { s2 with pos := BitVec.ofNat 64 (10 + 0) } = s2 from by
          cases s2; dsimp only at hp2; subst hp2; rfl]
        exact art_unpack_tables P.hrep.olit_len hb_len hro_len hrn_len hp_len hf_len hin_len
          hout_len (congrArg BitVec.toNat hs2_top)
          (by rw [← hs2_w, ← hs2_wl, ← hs2_top] at hm_pop; framecalc using hm_pop)
      clear hm_pop
      obtain ⟨hM_eq, hI_eq, hA_eq, hO_eq⟩ := P.hdims; obtain ⟨hrn0, hrpt0, hrc0, hrpc0⟩ := P.hrs0
      let C : ArtLoopCtx :=
        ⟨P.cx, P.art, top15, P.s, s2, P.g, P.aig, P.olit, stkN, stkP, memoN, memoV, dense, gsy,
          gcl, gch, P.artBytes, P.R, P.Q, H.h2, H.h3, H.h4, H.h5, hs2_len, P.hQ, P.hrep, hgeom,
          ⟨by have := P.htop_pre; omega, ht15, P.hfit, P.hart_fit, hM_eq ▸ P.hM_le,
           hM_eq, hI_eq, hA_eq, hO_eq⟩,
          by rw [hs2_def]; exact ⟨rfl, rfl, rfl, H.h4nw, Nat.le_of_eq H.h4nw, H.hpos_le, rfl, rfl,
               rfl, rfl, rfl, rfl, rfl, rfl, hrn0, hrpt0, hrc0, hrpc0, rfl, rfl, rfl, rfl, rfl,
               rfl, rfl, H.hmasks⟩,
          ⟨H.hh2_word, H.hspec, H.hh3_ev, H.hh3_I, H.hh3_le, H.hh4_bd, H.hh4_O, H.hh5_le⟩,
          ⟨hsn_len, hsp_len, hmn_len, hmv_len, hd_len, hgy_len, hcl_len, hch_len⟩⟩
      change wp Γ C.Q X (artLoopAExpr C.cx 0#64 0#64 H.ok9 0#32) m_s2
      exact art_loopA_wp Γ hNW C H.ok9 hb_len hro_len hrn_len hp_len hf_len hin_len hout_len
        hm_unp0

local macro "art_alloc_g" Γ:ident hAlloc:ident P:ident sCur:ident hsLen:ident
    hwpos:ident hfit:ident hbP:ident htP:ident pX:ident topX:ident hbX:ident htX:ident
    hX:ident hmNext:ident fld:ident sNext:ident : grind =>
  `(grind| (
    fsteps_nogrp
    ftactic =>
      have _ : ArCtxLengthsOk $sCur := arCtxLengthsOk_copy $hsLen
      refine wp_call_of_spec _ _ (ar_aalloc_seq_step $Γ $hAlloc (s := $sCur)
        (baseTop := ($P).s.top.toNat) (R := ($P).frameMid) $hwpos $hfit $hbP $htP
        (by dsimp only [vals, Arg.val]; framecalc [-FC.region_open]) ?_)
      intro $pX $topX _ $hbX $htX $hX $hmNext
      dsimp (config := { failIfUnchanged := false }) only [vals, Arg.val] at $hX $hmNext
      let $sNext : ArCtxState := { $sCur with top := $topX, $fld:ident := $pX }))

private theorem art_alloc2_wp (Γ : LeanQbe.T.Env)
    (hNW : Γ.Has "ar_next_word" arNextWordSpec) (hAlloc : Γ.Has "ar_aalloc" arAallocSpec)
    (P : ArtPreCtx) (H : ArtHdrSt P) {X : XPost}
    (pBind pRoff pRn pPart pFlip pIn pOut top1 top2 top3 top4 top5 top6 top7 : BitVec 64)
    (hb7 : P.s.top.toNat ≤ top7.toNat) (ht7 : top7.toNat ≤ P.s.wlen.toNat)
    (hB : AllocStep P.s.w P.s.top pBind top1 (4 * H.h5.toNat))
    (hRo : AllocStep P.s.w top1 pRoff top2 (4 * H.h5.toNat))
    (hRn : AllocStep P.s.w top2 pRn top3 (4 * H.h5.toNat))
    (hPa : AllocStep P.s.w top3 pPart top4 (4 * H.h5.toNat))
    (hFl : AllocStep P.s.w top4 pFlip top5 H.h5.toNat)
    (hIn : AllocStep P.s.w top5 pIn top6 (4 * H.h3.toNat))
    (hOu : AllocStep P.s.w top6 pOut top7 (4 * H.h4.toNat))
    (sMid : ArCtxState) (hsMid_def : sMid = H.mkSMid top7 pBind pRoff pRn pPart pFlip pIn pOut)
    {m7 : Mem 64} (hm7 : (arCtxMem P.cx sMid ⋆
      (region (P.s.w + BitVec.ofNat 64 P.s.top.toNat) (top7.toNat - P.s.top.toNat) ⋆
       (region (P.s.w + top7) (P.s.wlen.toNat - top7.toNat) ⋆ P.frameMid))) m7) :
    wp Γ P.Q X (artAlloc2Expr P.cx 0#64 0#64 H.ok9 0#32) m7 := by
  have hlM : ArCtxLengthsOk sMid := hsMid_def ▸ arCtxLengthsOk_copy P.hlen_s
  have ⟨hsMid_w, hsMid_wl, hsMid_top⟩ : sMid.w = P.s.w ∧ sMid.wlen = P.s.wlen ∧ sMid.top = top7 :=
    by rw [hsMid_def]; exact ⟨rfl, rfl, rfl⟩
  have hpM : 0 < sMid.w.toNat := hsMid_w ▸ P.hwpos
  have hfM : sMid.w.toNat + sMid.wlen.toNat < 2 ^ 64 := by rw [hsMid_w, hsMid_wl]; exact P.hfit
  have hb7M : P.s.top.toNat ≤ sMid.top.toNat := hsMid_top ▸ hb7
  have ht7M : sMid.top.toNat ≤ sMid.wlen.toNat := by rw [hsMid_top, hsMid_wl]; exact ht7
  have hm7' : (arCtxMem P.cx sMid ⋆
      (region (sMid.w + BitVec.ofNat 64 P.s.top.toNat) (sMid.top.toNat - P.s.top.toNat) ⋆
       (region (sMid.w + sMid.top) (sMid.wlen.toNat - sMid.top.toNat) ⋆ P.frameMid))) m7 := by
    rwa [hsMid_w, hsMid_wl, hsMid_top]
  clear hm7
  sym =>
    art_alloc_g Γ hAlloc P sMid hlM hpM hfM hb7M ht7M pStkN top8 hb8 ht8 hSn hm8 stk_n s8
    art_alloc_g Γ hAlloc P s8 hlM hpM hfM hb8 ht8 pStkP top9 hb9 ht9 hSp hm9 stk_p s9
    art_alloc_g Γ hAlloc P s9 hlM hpM hfM hb9 ht9 pMemN top10 hb10 ht10 hMn hm10 memo_n s10
    art_alloc_g Γ hAlloc P s10 hlM hpM hfM hb10 ht10 pMemV top11 hb11 ht11 hMv hm11 memo_v s11
    art_alloc_g Γ hAlloc P s11 hlM hpM hfM hb11 ht11 pDense top12 hb12 ht12 hD hm12 dense s12
    art_alloc_g Γ hAlloc P s12 hlM hpM hfM hb12 ht12 pGsy top13 hb13 ht13 hGy hm13 gsy s13
    art_alloc_g Γ hAlloc P s13 hlM hpM hfM hb13 ht13 pGcl top14 hb14 ht14 hCl hm14 gcl s14
    art_alloc_g Γ hAlloc P s14 hlM hpM hfM hb14 ht14 pGch top15 hb15 ht15 hCh hm15 gch s2Raw
    fstep; fstep
    ftactic =>
      have hs2Raw_len : ArCtxLengthsOk s2Raw := arCtxLengthsOk_copy hlM
      obtain ⟨s2, hs2_eq⟩ : ∃ x : ArCtxState, x = s2Raw := ⟨s2Raw, rfl⟩
      have hs2_def : s2 = H.mkS2 top15 pBind pRoff pRn pPart pFlip pIn pOut
          pStkN pStkP pMemN pMemV pDense pGsy pGcl pGch := by
        rw [hs2_eq]; dsimp only [s2Raw, s14, s13, s12, s11, s10, s9, s8,
          ArtHdrSt.mkS2, ArtHdrSt.mkSMid] at *; rw [hsMid_def]
      apply wp_bind_mem (arCtxMem P.cx s2 ⋆
        (region (P.s.w + BitVec.ofNat 64 P.s.top.toNat) (top15.toNat - P.s.top.toNat) ⋆
         (region (P.s.w + top15) (P.s.wlen.toNat - top15.toNat) ⋆ P.frameMid)))
      · rw [hs2_eq, ← hsMid_w, ← hsMid_wl]
        clear hm7' hm8 hm9 hm10 hm11 hm12 hm13 hm14 hm15; framecalc [-FC.region_open]
      clear hm7' hm8 hm9 hm10 hm11 hm12 hm13 hm14 hm15; intro m_s2 hm_s2
      dsimp only [s14, s13, s12, s11, s10, s9, s8] at hSp hMn hMv hD hGy hCl hCh ht15
      rw [hsMid_w, hsMid_top] at hSn; rw [hsMid_w] at hSp hMn hMv hD hGy hCl hCh
      rw [hsMid_wl] at ht15
      have hGeomOf : pBind ≠ 0#64 → pRoff ≠ 0#64 → pRn ≠ 0#64 → pPart ≠ 0#64 → pFlip ≠ 0#64 →
          pIn ≠ 0#64 → pOut ≠ 0#64 → pStkN ≠ 0#64 → pStkP ≠ 0#64 → pMemN ≠ 0#64 → pMemV ≠ 0#64 →
          pDense ≠ 0#64 → pGsy ≠ 0#64 → pGcl ≠ 0#64 → pGch ≠ 0#64 →
          TablesGeom s2 (P.g.I + 1 + P.g.ands.length) P.g.outs.length
            H.h5.toNat H.h3.toNat H.h4.toNat top15.toNat := by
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
      change wp Γ P.Q X (artNullChkExpr P.cx 0#64 0#64 H.ok9 0#32) m_s2
      exact art_null_chk_wp Γ hNW P H pBind pRoff pRn pPart pFlip pIn pOut
        pStkN pStkP pMemN pMemV pDense pGsy pGcl pGch top15 hb15 ht15 s2 hs2_def hGeomOf hm_s2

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
    (s1 : ArCtxState) (hs1_def : s1 = { P.s with
      art := P.art, nw := P.art_len >>> 2, pos := 10#64, spec := h2, n_in := h3, n_out := h4,
      n_nets := h5, n_gates := h6, n_cones := h7, n_main := h8, mlo := mlo, mhi := mhi })
    {mJ : Mem 64} (hmJ : (arCtxMem P.cx s1 ⋆ (bytes P.art P.artBytes ⋆ P.framePre)) mJ) :
    wp Γ P.Q X (artAlloc1Expr P.cx 0#64 0#64 ok9 0#32) mJ := by
  have hl1 : ArCtxLengthsOk s1 := hs1_def ▸ arCtxLengthsOk_copy P.hlen_s
  have ⟨hs1_w, hs1_wl, hs1_top⟩ : s1.w = P.s.w ∧ s1.wlen = P.s.wlen ∧ s1.top = P.s.top := by
    rw [hs1_def]; exact ⟨rfl, rfl, rfl⟩
  have ⟨hs1_nn, hs1_ni, hs1_no⟩ : s1.n_nets = h5 ∧ s1.n_in = h3 ∧ s1.n_out = h4 := by
    rw [hs1_def]; exact ⟨rfl, rfl, rfl⟩
  have ⟨hs1_nw, hs1_pos⟩ : s1.nw = P.art_len >>> 2 ∧ s1.pos = 10#64 := by
    rw [hs1_def]; exact ⟨rfl, rfl⟩
  have hfail_s1 : P.Q (false, ⟨⟩) mJ := art_pre_fail P s1 hs1_w hs1_wl mJ hmJ
  have hp1 : 0 < s1.w.toNat := hs1_w ▸ P.hwpos
  have hf1 : s1.w.toNat + s1.wlen.toNat < 2 ^ 64 := by rw [hs1_w, hs1_wl]; exact P.hfit
  have hb0_1 : P.s.top.toNat ≤ s1.top.toNat := hs1_top ▸ Nat.le_refl _
  have ht0_1 : s1.top.toNat ≤ s1.wlen.toNat := by rw [hs1_top, hs1_wl]; exact P.htop_le
  have hmJ0 : (arCtxMem P.cx s1 ⋆
      (region (s1.w + BitVec.ofNat 64 P.s.top.toNat) (s1.top.toNat - P.s.top.toNat) ⋆
       (region (s1.w + s1.top) (s1.wlen.toNat - s1.top.toNat) ⋆ P.frameMid))) mJ := by
    rw [hs1_w, hs1_wl, hs1_top, Nat.sub_self, region_zero, emp_sep]
    dsimp only [ArtPreCtx.framePre, ArtPreCtx.frameMid] at hmJ ⊢; exact sep_cast hmJ (by ac_rfl)
  clear hmJ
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
          have hc := ‹¬ (2 ^ 64 - s1.pos.toNat + s1.nw.toNat) % 2 ^ 64 < _›
          rw [hs1_pos, show (10#64 : BitVec 64).toNat = 10 from rfl,
            hs1_nw, hs1_nn, hs1_ni, hs1_no] at hc
          exact art_pos_sum_le hnw10 hh5_le hh3_le hh4_le256 hc
        let H : ArtHdrSt P :=
          ⟨ok9, h2, h3, h4, h5, h6, h7, h8, mlo, mhi, h4nw, hpos_le, hh2_word, hspec, hh3_ev,
            hh3_I, hh3_le, hh4_bd, hh4_O, hh5_le, hmasks⟩
      art_alloc_g Γ hAlloc P s1 hl1 hp1 hf1 hb0_1 ht0_1 pBind top1 hb1 ht1 hB hm1 bind sA1
      art_alloc_g Γ hAlloc P sA1 hl1 hp1 hf1 hb1 ht1 pRoff top2 hb2 ht2 hRo hm2 rule_off sA2
      art_alloc_g Γ hAlloc P sA2 hl1 hp1 hf1 hb2 ht2 pRn top3 hb3 ht3 hRn hm3 rule_n sA3
      art_alloc_g Γ hAlloc P sA3 hl1 hp1 hf1 hb3 ht3 pPart top4 hb4 ht4 hPa hm4 partner sA4
      art_alloc_g Γ hAlloc P sA4 hl1 hp1 hf1 hb4 ht4 pFlip top5 hb5 ht5 hFl hm5 flipped sA5
      art_alloc_g Γ hAlloc P sA5 hl1 hp1 hf1 hb5 ht5 pIn top6 hb6 ht6 hIn hm6 in_net sA6
      art_alloc_g Γ hAlloc P sA6 hl1 hp1 hf1 hb6 ht6 pOut top7 hb7 ht7 hOu hm7 out_ref sMidRaw
      fstep; fstep
      ftactic =>
        have hsMidRaw_len : ArCtxLengthsOk sMidRaw := arCtxLengthsOk_copy hl1
        obtain ⟨sMid, hsMid_eq⟩ : ∃ x : ArCtxState, x = sMidRaw := ⟨sMidRaw, rfl⟩
        have hsMid_def : sMid = H.mkSMid top7 pBind pRoff pRn pPart pFlip pIn pOut := by
          rw [hsMid_eq]; dsimp only [sMidRaw, sA6, sA5, sA4, sA3, sA2, sA1, ArtHdrSt.mkSMid, H]
          rw [hs1_def]
        apply wp_bind_mem (arCtxMem P.cx sMid ⋆
          (region (P.s.w + BitVec.ofNat 64 P.s.top.toNat) (top7.toNat - P.s.top.toNat) ⋆
           (region (P.s.w + top7) (P.s.wlen.toNat - top7.toNat) ⋆ P.frameMid)))
        · rw [hsMid_eq, ← hs1_w, ← hs1_wl]
          clear hmJ0 hm1 hm2 hm3 hm4 hm5 hm6 hm7; framecalc [-FC.region_open]
        clear hmJ0 hm1 hm2 hm3 hm4 hm5 hm6 hm7; intro m7_fin hm7_fin
        dsimp only [sA6, sA5, sA4, sA3, sA2, sA1] at hRo hRn hPa hFl hIn hOu ht7
        rw [hs1_w, hs1_top, hs1_nn, bv64_mul4_setWidth32] at hB
        rw [hs1_w, hs1_nn, bv64_mul4_setWidth32] at hRo hRn hPa
        rw [hs1_w, hs1_nn, FC.Ext.bv64_setWidth32_toNat] at hFl
        rw [hs1_w, hs1_ni, bv64_mul4_setWidth32] at hIn
        rw [hs1_w, hs1_no, bv64_mul4_setWidth32] at hOu
        rw [hs1_wl] at ht7
        change wp Γ P.Q X (artAlloc2Expr P.cx 0#64 0#64 H.ok9 0#32) m7_fin
        exact art_alloc2_wp Γ hNW hAlloc P H pBind pRoff pRn pPart pFlip pIn pOut
          top1 top2 top3 top4 top5 top6 top7 hb7 ht7 hB hRo hRn hPa hFl hIn hOu sMid hsMid_def
          hm7_fin

private theorem art_hdr_chk_wp (Γ : LeanQbe.T.Env)
    (hNW : Γ.Has "ar_next_word" arNextWordSpec) (hAlloc : Γ.Has "ar_aalloc" arAallocSpec)
    (P : ArtPreCtx) {X : XPost} (ok9 : Bool) (h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 : BitVec 32)
    (h4nw : 4 * (P.art_len >>> 2).toNat = P.artBytes.length)
    (hnw_gt9 : 9 < (P.art_len >>> 2).toNat)
    (hh2_word : h2 = BitVec.ofNat 32 (wordAt P.artBytes 2)) {m9 : Mem 64}
    (hm10 : (arCtxMem P.cx { P.s with art := P.art, nw := P.art_len >>> 2, pos := 10#64 } ⋆
      (bytes P.art P.artBytes ⋆ P.framePre)) m9) :
    wp Γ P.Q X (artHdrChkExpr P.cx 0#64 0#64
      true h0 true h1 true h2 true h3 true h4 true h5 true h6 true h7 true h8 ok9 h9) m9 := by
  have hlen_s10 : ArCtxLengthsOk { P.s with art := P.art, nw := P.art_len >>> 2, pos := 10#64 } :=
    arCtxLengthsOk_copy P.hlen_s
  have hfail9 : P.Q (false, ⟨⟩) m9 :=
    art_pre_fail P { P.s with art := P.art, nw := P.art_len >>> 2, pos := 10#64 } rfl rfl m9 hm10
  sym =>
    fsteps_nogrp
    all_goals ftactic =>
      try contradiction
      try exact hfail9
    ftactic =>
      have hspec : h2 = 0#32 ∨ h2 = 1#32 ∨ h2 = 2#32 := by
        have : h2.toNat = 0 ∨ h2.toNat = 1 ∨ h2.toNat = 2 := by bv_omega
        rcases this with h | h | h
        · exact Or.inl (BitVec.eq_of_toNat_eq (by simpa using h))
        · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq (by simpa using h)))
        · exact Or.inr (Or.inr (BitVec.eq_of_toNat_eq (by simpa using h)))
      refine wp_join_group (fun (v : Tup Val [i32]) mW => mW = m9 ∧
        (h2 ≠ 2#32 → h3.toNat % 2 = 0 ∧ 2 ≤ h3.toNat) ∧ h3 = P.s.I ∧
        (if h2 = 2#32 then h4.toNat % 2 = 0 ∧ 2 ≤ h4.toNat ∧ h4.toNat / 2 ≤ 128
         else 1 ≤ h4.toNat ∧ h4.toNat ≤ 128) ∧ h4 = P.s.O ∧
        v.1.toNat = (if h2 = 2#32 then h4.toNat / 2 else h4.toNat)) ?_ ?_
      · rintro Jmw ⟨mw, ⟨⟩⟩ _ ⟨rfl, hh3_ev, hh3_I, hh4_bd, hh4_O, hmw_eq⟩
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
        let s1Raw : ArCtxState :=
          { P.s with
            art := P.art, nw := P.art_len >>> 2, pos := 10#64, spec := h2, n_in := h3, n_out := h4,
            n_nets := h5, n_gates := h6, n_cones := h7, n_main := h8, mlo := mlo, mhi := mhi }
        have hs1Raw_len : ArCtxLengthsOk s1Raw := arCtxLengthsOk_copy P.hlen_s
        sym =>
          fsteps_nogrp
          all_goals ftactic => try exact hfail9
          ftactic =>
            have hh5_le : h5.toNat ≤ 0x3FFFFFFF := by bv_omega
            refine wp_join_group (fun _ mJ =>
              (arCtxMem P.cx s1Raw ⋆ (bytes P.art P.artBytes ⋆ P.framePre)) mJ) ?_ ?_
            · intro J _ mJ hmJ; clear hm10 hfail9
              obtain ⟨s1, hs1_def⟩ : ∃ x : ArCtxState, x = s1Raw := ⟨s1Raw, rfl⟩
              fsplit_wp (art_alloc1_wp Γ hNW hAlloc P ok9 h2 h3 h4 h5 h6 h7 h8 mlo mhi
                h4nw hnw_gt9 hh2_word hspec hh3_ev hh3_I hh4_bd hh4_O hh5_le hmasks s1 hs1_def)
              rwa [hs1_def]
            · intro J hJ; clear hfail9 hNW hAlloc
              sym =>
                fsteps
                · ftactic =>
                    have h128 : mw = 128#32 := by clear hJ hm10; bv_omega
                    dsimp only [s1Raw, mlo, mhi]
                    simp only [h128, show (128#32 : BitVec 32).toNat ≥ 64 from by decide,
                      ↓reduceIte]; clear hm10; framecalc [-FC.region_open]
                · ftactic =>
                    have hne128 : mw ≠ 128#32 := by clear hJ hm10; bv_omega
                    have hge64 : mw.toNat ≥ 64 := by clear hJ hm10; bv_omega
                    dsimp only [s1Raw, mlo, mhi]; simp only [hge64, ↓reduceIte, hne128]
                    rw [← bv64_shl_sub64_lt128 hge64 hmw_le128 hne128]
                    clear hm10; framecalc [-FC.region_open]
                · ftactic =>
                    have heq64 : mw = 64#32 := by clear hJ hm10; bv_omega
                    dsimp only [s1Raw, mlo, mhi]
                    simp only [heq64, show (64#32 : BitVec 32).toNat ≥ 64 from by decide,
                      show (64#32 : BitVec 32) ≠ 128#32 from by decide, ↓reduceIte]
                    clear hm10; framecalc [-FC.region_open]
                · ftactic =>
                    have hlt64 : mw.toNat < 64 := by clear hJ hm10; bv_omega
                    dsimp only [s1Raw, mlo, mhi]; simp only [show ¬ mw.toNat ≥ 64 by omega,
                      ↓reduceIte, ← bv64_shl_setWidth_lt64 hlt64]
                    clear hm10; framecalc [-FC.region_open]
      · intro Jmw hJmw
        sym =>
          fsteps
          all_goals ftactic => try exact hfail9
          · ftactic =>
              clear hm10 hfail9 hJmw
              have h2eq : h2 = 2#32 := by bv_omega
              have hh4_ge2 : 2 ≤ h4.toNat := by bv_omega
              refine ⟨rfl, fun h => absurd h2eq h, by bv_omega,
                by simp [h2eq, u32_and1_even ‹(h4 &&& 1) = 0›, hh4_ge2, u32_shr1_le128 ‹_›],
                by bv_omega, ?_⟩
              simp only [h2eq, ↓reduceIte]; exact FC.Ext.bv32_ushr1_toNat h4
          · ftactic =>
              clear hm10 hfail9 hJmw
              have h2ne : h2 ≠ 2#32 := by bv_omega
              have hh3_ge2 : 2 ≤ h3.toNat := by bv_omega
              have hh4_ge1 : 1 ≤ h4.toNat := by bv_omega
              have hh4_le128 : h4.toNat ≤ 128 := by bv_omega
              exact ⟨rfl, fun _ => ⟨u32_and1_even ‹(h3 &&& 1) = 0›, hh3_ge2⟩, by bv_omega,
                by simp [h2ne, hh4_ge1, hh4_le128], by bv_omega, by simp [h2ne]⟩

local macro "art_nw_t" k:num hNW:ident P:ident s0Base:ident hs0Art:ident hs0W:ident
    hs0Wl:ident hnw_le:ident hX:ident mX:ident hk_lt:rcasesPat hh_w:rcasesPat
    hmCur:ident hmNext:ident : tactic =>
  `(tactic| (
    refine wp_call_of_spec _ _ ((hNW_at $hNW ($P).art $k (by decide)) _ _ _ _
      ⟨$s0Base, _, ($P).framePre, $hs0Art, ($P).hart_fit, $hnw_le, $hmCur, ?_⟩)
    clear $hmCur; rintro (_ | _) $hX $mX h_t h_f <;> rw [wp_jnz]
    · refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
      t_wp_unfold
      exact art_pre_fail $P { $s0Base with pos := BitVec.ofNat 64 $k } $hs0W $hs0Wl $mX (h_f rfl).2
    refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
    obtain ⟨$hk_lt, $hh_w, $hmNext⟩ := h_t rfl))

private theorem art_entry_wp (Γ : LeanQbe.T.Env)
    (hNW : Γ.Has "ar_next_word" arNextWordSpec) (hAlloc : Γ.Has "ar_aalloc" arAallocSpec)
    (P : ArtPreCtx) {m : Mem 64} {X : XPost}
    (hm : (arCtxMem P.cx P.s ⋆ (bytes P.art P.artBytes ⋆ P.framePre)) m) :
    Func.wp Γ ar_parse_art_header_and_tables_body (P.cx, P.art, P.art_len, ⟨⟩) m P.Q X := by
  obtain ⟨s0Base, hs0B_eq⟩ : ∃ x : ArCtxState,
      x = { P.s with art := P.art, nw := P.art_len >>> 2 } := ⟨_, rfl⟩
  have hs0B_len : ArCtxLengthsOk s0Base := hs0B_eq ▸ arCtxLengthsOk_copy P.hlen_s
  have ⟨hs0_art, hs0_w, hs0_wl, hs0_nw⟩ :
      s0Base.art = P.art ∧ s0Base.w = P.s.w ∧ s0Base.wlen = P.s.wlen ∧
      s0Base.nw = P.art_len >>> 2 := by rw [hs0B_eq]; exact ⟨rfl, rfl, rfl, rfl⟩
  sym =>
    fsteps_nogrp
    · ftactic => exact art_pre_fail P P.s rfl rfl m hm
    · ftactic =>
        have h4nw : 4 * (P.art_len >>> 2).toNat = P.artBytes.length := by
          rw [← P.hart_len]; exact u64_and3_shr2 ‹P.art_len &&& 3 = 0›
        have hnw_le : 4 * s0Base.nw.toNat ≤ P.artBytes.length := hs0_nw ▸ Nat.le_of_eq h4nw
        apply wp_bind_mem (arCtxMem P.cx { s0Base with pos := BitVec.ofNat 64 0 } ⋆
          (bytes P.art P.artBytes ⋆ P.framePre))
        · have hs0_0 : ({ s0Base with pos := BitVec.ofNat 64 0 } : ArCtxState) =
              { P.s with art := P.art, nw := P.art_len >>> 2, pos := 0#64 } := by rw [hs0B_eq]
          have : ArCtxLengthsOk { P.s with art := P.art, nw := P.art_len >>> 2, pos := 0#64 } :=
            arCtxLengthsOk_copy P.hlen_s
          rw [hs0_0]; clear hm; framecalc [-FC.region_open]
        clear hm; intro m_init hm0
        art_nw_t 0 hNW P s0Base hs0_art hs0_w hs0_wl hnw_le h0 m0 _ _ hm0 hm1
        art_nw_t 1 hNW P s0Base hs0_art hs0_w hs0_wl hnw_le h1 m1 _ _ hm1 hm2
        art_nw_t 2 hNW P s0Base hs0_art hs0_w hs0_wl hnw_le h2 m2 _ hh2_word hm2 hm3
        art_nw_t 3 hNW P s0Base hs0_art hs0_w hs0_wl hnw_le h3 m3 _ _ hm3 hm4
        art_nw_t 4 hNW P s0Base hs0_art hs0_w hs0_wl hnw_le h4 m4 _ _ hm4 hm5
        art_nw_t 5 hNW P s0Base hs0_art hs0_w hs0_wl hnw_le h5 m5 _ _ hm5 hm6
        art_nw_t 6 hNW P s0Base hs0_art hs0_w hs0_wl hnw_le h6 m6 _ _ hm6 hm7
        art_nw_t 7 hNW P s0Base hs0_art hs0_w hs0_wl hnw_le h7 m7 _ _ hm7 hm8
        art_nw_t 8 hNW P s0Base hs0_art hs0_w hs0_wl hnw_le h8 m8 _ _ hm8 hm9
        art_nw_t 9 hNW P s0Base hs0_art hs0_w hs0_wl hnw_le h9 m9 hnw_gt9 _ hm9 hm10
        dsimp only [vals, Arg.val] at hm10
        have hs0_10 : ({ s0Base with pos := BitVec.ofNat 64 (9 + 1) } : ArCtxState) =
            { P.s with art := P.art, nw := P.art_len >>> 2, pos := 10#64 } := by rw [hs0B_eq]
        rw [hs0_10] at hm10; rw [hs0_nw] at hnw_gt9
        change wp Γ P.Q X (artHdrChkExpr P.cx 0#64 0#64
          true h0 true h1 true h2 true h3 true h4 true h5 true h6 true h7 true h8 true h9) m9
        exact art_hdr_chk_wp Γ hNW hAlloc P true h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
          h4nw hnw_gt9 hh2_word hm10

/-- WP soundness proof for `ar_parse_art_header_and_tables` against
`arParseArtHeaderAndTablesSpec`. -/
public theorem ar_parse_art_header_and_tables_wp (Γ : LeanQbe.T.Env)
    (hNW : Γ.Has "ar_next_word" arNextWordSpec)
    (hAlloc : Γ.Has "ar_aalloc" arAallocSpec) :
    ∀ xs m Q X, arParseArtHeaderAndTablesSpec xs m Q X →
      Func.wp Γ ar_parse_art_header_and_tables_body xs m Q X := by
  rintro ⟨cx, art, art_len, ⟨⟩⟩ m Q X ⟨s, g, aig, olit, artBytes, R, hwpos, hfit, htop_pre,
    htop_le, haig_ptr, hol_ptr, hrep, hM_le, hM_eq, hI_eq, hA_eq, hO_eq, hrn0, hrpt0, hrc0,
    hrpc0, hart_len, hart_fit, hm, hQ⟩
  have hlen_s : ArCtxLengthsOk s := by ar_ctx_lengths
  exact art_entry_wp Γ hNW hAlloc
    ⟨cx, art, art_len, s, g, aig, olit, artBytes, R, Q, hlen_s, hwpos, hfit, htop_pre, htop_le,
      haig_ptr, hol_ptr, hrep, hM_le, ⟨hM_eq, hI_eq, hA_eq, hO_eq⟩, ⟨hrn0, hrpt0, hrc0, hrpc0⟩,
      hart_len, hart_fit, hQ⟩
    (by dsimp only [ArtPreCtx.framePre]; framecalc [-FC.region_open])

end LeanQbe.T.Examples.Arisca.Proofs.Parse
