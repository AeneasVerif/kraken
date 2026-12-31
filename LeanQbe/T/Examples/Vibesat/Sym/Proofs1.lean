/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Sym.Program
public import LeanQbe.T.Examples.Vibesat.Sym.TheoryProofs
import LeanQbe.T.Logic.FrameCalc.HeadRules

/-! # `Vibesat.Sym.Proofs1`: `O(1)` Head-Step WP Proofs for `VSB1` Leaf & Clause-Check Primitives -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.Sym

open Std Std.ExtHashMap LeanQbe.T FC.Head
open LeanQbe.T.Examples.Vibesat.Common LeanQbe.T.Examples.Vibesat.Xor

/-! ## 0. Pure Bounds, Separation Framing & `O(1)` Head-Step Micro-Kit -/

private theorem s_add1 {a : BitVec 64} {n : Nat} (h : a.toNat < n) (hn : n < 2 ^ 64) :
    (a + 1#64).toNat = a.toNat + 1 := bv64_add_toNat a 1#64 (Nat.lt_of_le_of_lt h hn)
private theorem s_zshr1 (x : BitVec 32) : ((x >>> (1 : Nat)).setWidth 64).toNat = x.toNat / 2 := by
  rw [bv_setWidth64_toNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
private theorem s_spos2i {spos i nSupp : BitVec 64} {len : Nat}
    (hcert : spos.toNat + 2 * nSupp.toNat ≤ len) (hf : len < 2 ^ 60) (hi : i.toNat < nSupp.toNat) :
    spos.toNat + 2 * i.toNat + 1 < len ∧ (spos + i * 2#64).toNat = spos.toNat + 2 * i.toNat ∧
    (spos + i * 2#64 + 1#64).toNat = spos.toNat + 2 * i.toNat + 1 := by
  have h1 := Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt hi); rw [Nat.mul_succ] at h1
  have h2 := Nat.le_trans (Nat.add_le_add_left h1 spos.toNat) hcert; rw [← Nat.add_assoc] at h2
  have h2i1 := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h2
  have h2i := Nat.lt_trans (Nat.lt_succ_self _) h2i1
  have hf64 : len < 2 ^ 64 := Nat.lt_trans hf (by decide)
  have hm := bv64_mul2_toNat i
    (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_lt h2i)) hf64)
  have ha : (spos + i * 2#64).toNat = spos.toNat + 2 * i.toNat := by
    rw [← hm]; exact bv64_add_toNat spos _ (Nat.lt_of_le_of_lt (hm.symm ▸ Nat.le_of_lt h2i) hf64)
  exact ⟨h2i1, ha, by rw [← ha]; exact s_add1 (ha.symm ▸ h2i) hf64⟩
private theorem s_c1j {cOff j : BitVec 64} {len : Nat} (hc : cOff.toNat < len)
    (hj : cOff.toNat + 1 + j.toNat < len) (hf : len < 2 ^ 60) :
    (cOff + 1#64 + j).toNat = cOff.toNat + 1 + j.toNat := by
  have hf64 : len < 2 ^ 64 := Nat.lt_trans hf (by decide); have h1 := s_add1 hc hf64
  rw [← h1]; exact bv64_add_toNat _ j (Nat.lt_of_le_of_lt (h1.symm ▸ Nat.le_of_lt hj) hf64)
private theorem s_addr4 {b idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    b + idx * 4#64 = b + BitVec.ofNat 64 (i32.bytes * n) :=
  congrArg (b + ·) <| BitVec.eq_of_toNat_eq <| by
    change (idx * 4#64).toNat = (BitVec.ofNat 64 (4 * n)).toNat
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), hn, Nat.mul_comm]
private theorem s_sep3_3 {A B C R : Mem 64 → Prop} : (A ⋆ B ⋆ C ⋆ R) = (C ⋆ (A ⋆ B ⋆ R)) := by
  rw [sep_comm (A ⋆ B) C, sep_assoc C (A ⋆ B) R]

section Sep
variable {P P' S A B C R : Mem 64 → Prop} {a : BitVec 64} {xs : List (BitVec 32)} {i : Nat}
  {v : BitVec 32} {m : Mem 64}

private theorem s_ld_l (hm : (P ⋆ S) m) (hl : ∀ {m1}, P m1 → loadVal m1 i32 a = some v) :
    loadVal m i32 a = some v := let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; loadVal_frame h1 (hl hp1)
private theorem s_st_l (hm : (P ⋆ S) m)
    (hs : ∀ {m1}, P m1 → storeOk m1 i32 a ∧ P' (storeMem m1 i32 a v)) :
    storeOk m i32 a ∧ (P' ⋆ S) (storeMem m i32 a v) :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; let ⟨hok, hp'⟩ := hs hp1
  ⟨storeOk_frame h1 hok, sep_eq_subst hp' (storeMem_frame h1 hok v)⟩
private theorem s_ld1 (hi : i < xs.length) (hm : (array (t := i32) a xs ⋆ S) m) :
    loadVal m i32 (a + BitVec.ofNat 64 (i32.bytes * i)) = some (xs[i]'hi) :=
  loadVal_array (by decide) hi hm
private theorem s_ld2 (hi : i < xs.length) (hm : (P ⋆ array (t := i32) a xs) m) :
    loadVal m i32 (a + BitVec.ofNat 64 (i32.bytes * i)) = some (xs[i]'hi) :=
  loadVal_array (by decide) hi (sep_comm P _ ▸ hm)
private theorem s_st1 (v : BitVec 32) (hi : i < xs.length) (hm : (array (t := i32) a xs ⋆ S) m) :
    storeOk m i32 (a + BitVec.ofNat 64 (i32.bytes * i)) ∧ (array (t := i32) a (xs.set i v) ⋆ S)
      (storeMem m i32 (a + BitVec.ofNat 64 (i32.bytes * i)) v) := store_array v (by decide) hi hm
private theorem s_st2 (v : BitVec 32) (hi : i < xs.length) (hm : (P ⋆ array (t := i32) a xs) m) :
    storeOk m i32 (a + BitVec.ofNat 64 (i32.bytes * i)) ∧ (P ⋆ array (t := i32) a (xs.set i v))
      (storeMem m i32 (a + BitVec.ofNat 64 (i32.bytes * i)) v) :=
  let ⟨h1, h2⟩ := store_array v (by decide) hi (sep_comm P _ ▸ hm); ⟨h1, sep_comm _ P ▸ h2⟩
private theorem s_l31 (hi : i < xs.length) (hm : (array (t := i32) a xs ⋆ B ⋆ C ⋆ R) m) :
    loadVal m i32 (a + BitVec.ofNat 64 (i32.bytes * i)) = some (xs[i]'hi) :=
  s_ld_l hm fun h1 => s_ld_l h1 fun h2 => s_ld1 hi h2
private theorem s_l32 (hi : i < xs.length) (hm : (A ⋆ array (t := i32) a xs ⋆ C ⋆ R) m) :
    loadVal m i32 (a + BitVec.ofNat 64 (i32.bytes * i)) = some (xs[i]'hi) :=
  s_ld_l hm fun h1 => s_ld_l h1 fun h2 => s_ld2 hi h2
end Sep

section Kit
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}

private theorem s_zext32 {x : BitVec 32} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (x.setWidth 64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var x, ())) k) m := head_wp_zext rfl (by decide) h
private theorem s_ld_i32 {base idx : BitVec 64} {n : Nat} {v : BitVec 32}
    {k : Val i32 → Expr Val Cont rs} (hn : idx.toNat = n)
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * n)) = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o => .let_ (Op.mk (.add i64)
      (.var base, .var o.1, ())) fun p => .load i32 (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_load rfl (s_addr4 hn ▸ hl) hk
private theorem s_st_i32 {base idx : BitVec 64} {n : Nat} {v : Arg Val i32} {val : BitVec 32}
    {P R : Mem 64 → Prop} {k : Expr Val Cont rs} (hv : v.val = val) (hn : idx.toNat = n)
    (hs : storeOk m i32 (base + BitVec.ofNat 64 (i32.bytes * n)) ∧ (P ⋆ R) (storeMem m i32
      (base + BitVec.ofNat 64 (i32.bytes * n)) val)) (hk : ∀ m', (P ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o => .let_ (Op.mk (.add i64)
      (.var base, .var o.1, ())) fun p => .store v (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_store hv (s_addr4 hn) hs hk
private theorem s_jnz_uge {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (h₁ : vb.toNat ≤ va.toNat → wp Γ Q X e₁ m) (h₂ : ¬ vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge (.bits n) .bool rfl) (.var va, .var vb, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m := head_wp_cmp_uge rfl rfl <| head_wp_jnz rfl
  (fun h => h₁ (of_decide_eq_true h)) fun h => h₂ (of_decide_eq_false h)
private theorem s_jnz_ne0 {n : Nat} {va : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (h₁ : va ≠ 0 → wp Γ Q X e₁ m) (h₂ : va = 0 → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne (.bits n) .bool rfl) (.var va, .imm 0, ())) fun b =>
      .jnz (.var b.1) e₁ e₂) m := head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl
  (fun h => h₁ (by simpa [bne_iff_ne] using h)) fun h => h₂ (by simpa [bne_eq_false_iff_eq] using h)
private theorem s_for {bound : BitVec 64} (Inv : BitVec 64 → Mem 64 → Prop)
    {body : Tup Cont [[i64]] → Tup Val [i64] → Expr Val Cont rs}
    {exitE : Tup Val [i64] → Expr Val Cont rs} (h0 : Inv 0#64 m)
    (hbody : ∀ (J : Cont [i64]) (i : BitVec 64) (ml : Mem 64), i.toNat < bound.toNat →
      (i + 1#64).toNat = i.toNat + 1 → Inv i ml →
      (∀ m', Inv (i + 1#64) m' → J (i + 1#64, ()) m') → wp Γ Q X (body (J, ()) (i, ())) ml)
    (hexit : ∀ (i : BitVec 64) (ml : Mem 64), i.toNat = bound.toNat → Inv i ml →
      wp Γ Q X (exitE (i, ())) ml) :
    wp Γ Q X (.group (sig := [[i64]]) (fun Js => Blocks.cons (fun st =>
      .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var st.1, .var bound, ())) fun c =>
        .jnz (.var c.1) (body Js st) (exitE st)) Blocks.nil)
      fun Js => .jump Js.1 (.imm 0#64, ())) m :=
  wp_loop_inv (ts := [i64]) (fun st ml => st.1.toNat ≤ bound.toNat ∧ Inv st.1 ml)
    (fun st _ => bound.toNat - st.1.toNat) (fun _ hJ => head_wp_jump rfl rfl (hJ (0#64, ()) m
      ⟨Nat.zero_le _, h0⟩)) fun J ⟨i, ⟨⟩⟩ ml ⟨hle, hi⟩ ih => by
    rw [Blocks.get_here]; exact head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl (fun h =>
      have hlt := of_decide_eq_true h; have hi1 := s_add1 hlt bound.isLt
      hbody J i ml hlt hi1 hi fun m' hi' => ih (i + 1#64, ()) m'
        (hi1 ▸ Nat.sub_lt_sub_left hlt (Nat.lt_succ_self _)) ⟨hi1 ▸ Nat.succ_le_of_lt hlt, hi'⟩)
      fun h => hexit i ml (Nat.le_antisymm hle (Nat.le_of_not_lt (of_decide_eq_false h))) hi
private theorem s_for2 {t : Ty} {x0 : Val t} {bound : BitVec 64}
    (Inv : Val t → BitVec 64 → Mem 64 → Prop)
    {body : Tup Cont [[t, i64]] → Tup Val [t, i64] → Expr Val Cont rs}
    {exitE : Tup Val [t, i64] → Expr Val Cont rs} (h0 : Inv x0 0#64 m)
    (hbody : ∀ (J : Cont [t, i64]) (x : Val t) (i : BitVec 64) (ml : Mem 64),
      i.toNat < bound.toNat → (i + 1#64).toNat = i.toNat + 1 → Inv x i ml →
      (∀ x' m', Inv x' (i + 1#64) m' → J (x', i + 1#64, ()) m') →
      wp Γ Q X (body (J, ()) (x, i, ())) ml)
    (hexit : ∀ (x : Val t) (i : BitVec 64) (ml : Mem 64), i.toNat = bound.toNat → Inv x i ml →
      wp Γ Q X (exitE (x, i, ())) ml) :
    wp Γ Q X (.group (sig := [[t, i64]]) (fun Js => Blocks.cons (fun st => .let_ (Op.mk
      (.cmp .ult i64 .bool rfl) (.var st.2.1, .var bound, ())) fun c =>
      .jnz (.var c.1) (body Js st) (exitE st)) Blocks.nil)
      fun Js => .jump Js.1 (.imm x0, .imm 0#64, ())) m :=
  wp_loop_inv (ts := [t, i64]) (fun st ml => st.2.1.toNat ≤ bound.toNat ∧ Inv st.1 st.2.1 ml)
    (fun st _ => bound.toNat - st.2.1.toNat) (fun _ hJ => head_wp_jump rfl rfl (hJ (x0, 0#64, ()) m
      ⟨Nat.zero_le _, h0⟩)) fun J ⟨x, i, ⟨⟩⟩ ml ⟨hle, hi⟩ ih => by
    rw [Blocks.get_here]; exact head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl (fun h =>
      have hlt := of_decide_eq_true h; have hi1 := s_add1 hlt bound.isLt
      hbody J x i ml hlt hi1 hi fun x' m' hi' => ih (x', i + 1#64, ()) m'
        (hi1 ▸ Nat.sub_lt_sub_left hlt (Nat.lt_succ_self _)) ⟨hi1 ▸ Nat.succ_le_of_lt hlt, hi'⟩)
      fun h => hexit x i ml (Nat.le_antisymm hle (Nat.le_of_not_lt (of_decide_eq_false h))) hi
private theorem s_join {ts : List Ty} (Inv : Tup Val ts → Mem 64 → Prop)
    {body : Tup Val ts → Expr Val Cont rs} {rest : Tup Cont [ts] → Expr Val Cont rs}
    (hb : ∀ xs ml, Inv xs ml → wp Γ Q X (body xs) ml)
    (hr : ∀ (J : Cont ts), (∀ xs ml, Inv xs ml → J xs ml) → wp Γ Q X (rest (J, ())) m) :
    wp Γ Q X (.group (fun _ => Blocks.cons body Blocks.nil) rest) m :=
  wp_join_group Inv (fun _ xs ml h => by rw [Blocks.get_here]; exact hb xs ml h) hr
private theorem s_call_zero3 {A B R : Mem 64 → Prop} {seen nv : BitVec 64} {sn : List (BitVec 32)}
    {k : Tup Val [i64] → Expr Val Cont rs} (hZero : Γ.Has "vsb1_zero_u32" vsb1ZeroSpec)
    (hm : (A ⋆ B ⋆ array (t := i32) seen sn ⋆ R) m) (hnv : nv.toNat ≤ sn.length)
    (hfs : sn.length < 2 ^ 60) (hk : ∀ sn' m', sn'.length = sn.length →
      (∀ j < nv.toNat, sn'.getD j 0#32 = 0#32) → (A ⋆ B ⋆ array (t := i32) seen sn' ⋆ R) m' →
      wp Γ Q X (k (nv, ())) m') : wp Γ Q X (.call (as := [i64, i64]) (bs := [i64])
      "vsb1_zero_u32" (.var seen, .var nv, ()) k) m := head_wp_call rfl (hZero (seen, nv, ()) m _ X
  ⟨sn, A ⋆ B ⋆ R, s_sep3_3 ▸ hm, hnv, hfs, fun sn' m' hl hz hm' =>
    hk sn' m' hl hz (s_sep3_3.symm ▸ hm')⟩)
end Kit

/-! ## 1. `vsb1_copy_u32`, `vsb1_zero_u32`, `vsb1_scan_clauses`, `vsb1_reset_perm` -/

public theorem vsb1_copy_u32_wp (Γ : Env) :
    ∀ xs m Q X, vsb1CopySpec xs m Q X → Func.wp Γ vsb1_copy_u32_body xs m Q X :=
  Common.wasm_cnf_copy_u32_wp Γ
public theorem vsb1_zero_u32_wp (Γ : Env) :
    ∀ xs m Q X, vsb1ZeroSpec xs m Q X → Func.wp Γ vsb1_zero_u32_body xs m Q X :=
  Common.wasm_cnf_zero_u32_wp Γ
public theorem vsb1_scan_clauses_wp (Γ : Env) :
    ∀ xs m Q X, vsb1ScanClausesSpec xs m Q X → Func.wp Γ vsb1_scan_clauses_body xs m Q X :=
  Common.wasm_cnf_scan_clauses_wp Γ

public theorem vsb1_reset_perm_wp (Γ : Env) :
    ∀ xs m Q X, vsb1ResetPermSpec xs m Q X → Func.wp Γ vsb1_reset_perm_body xs m Q X := by
  rintro ⟨supp, permVar, nv, ⟨⟩⟩ mem Q X ⟨ss, ps, R, hm, hnv8192, hns, hnp, _, _, hQ⟩
  show wp Γ Q X (@vsb1_reset_perm_body Val Cont _) mem; dsimp only [vsb1_reset_perm_body]
  refine s_for (fun v ml => ∃ ss' ps' : List (BitVec 32), ss'.length = ss.length ∧
      ps'.length = ps.length ∧ (∀ u < v.toNat, ss'.getD u 0#32 = 0#32 ∧
        (ps'.getD u 0#32).toNat = 2 * u) ∧
      (array (t := i32) supp ss' ⋆ array (t := i32) permVar ps' ⋆ R) ml)
    ⟨ss, ps, rfl, rfl, fun _ hu => absurd hu (Nat.not_lt_zero _), hm⟩
    (fun _ v ml hvLt hv1 ⟨ss', ps', hsl, hpl, hid, hml⟩ ih => ?_)
    fun _ ml hvEq ⟨ss', ps', hsl, hpl, hid, hml⟩ =>
      head_wp_ret rfl (hQ ss' ps' ml hsl hpl (hvEq ▸ hid) hml)
  have hvS : v.toNat < ss'.length := hsl.symm ▸ Nat.lt_of_lt_of_le hvLt hns
  have hvP : v.toNat < ps'.length := hpl.symm ▸ Nat.lt_of_lt_of_le hvLt hnp
  refine s_st_i32 (v := .imm 0#32) rfl rfl (s_st_l hml fun h1 => s_st1 0#32 hvS h1) fun m1 hm1 =>
    head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_mul rfl rfl <|
    head_wp_trunc rfl (by decide) <| head_wp_store rfl (s_addr4 rfl)
      (s_st_l hm1 fun h1 => s_st2 ((v * 2#64).setWidth 32) hvP h1) fun m2 hm2 =>
    head_wp_add rfl rfl <| head_wp_jump rfl rfl <| ih m2
      ⟨ss'.set v.toNat 0#32, ps'.set v.toNat ((v * 2#64).setWidth 32), List.length_set.trans hsl,
        List.length_set.trans hpl, fun u hu => ?_, hm2⟩
  rw [hv1] at hu; by_cases huv : u = v.toNat
  · subst huv; rw [getD_set_self _ _ _ _ hvS, getD_set_self _ _ _ _ hvP]
    have h2v : 2 * v.toNat < 2 ^ 32 := Nat.lt_trans (Nat.mul_lt_mul_of_pos_left
      (Nat.lt_of_lt_of_le hvLt hnv8192) (by decide)) (by decide)
    exact ⟨rfl, by rw [BitVec.toNat_setWidth, bv64_mul2_toNat v (Nat.lt_trans h2v (by decide)),
      Nat.mod_eq_of_lt h2v]⟩
  · rw [getD_set_ne _ _ _ (Ne.symm huv), getD_set_ne _ _ _ (Ne.symm huv)]
    exact hid u (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hu) huv)

/-! ## 2. `vsb1_check_ord`, `vsb1_load_gen_perm`, `vsb1_check_bijective` -/

public theorem vsb1_check_ord_wp (Γ : Env) (hZero : Γ.Has "vsb1_zero_u32" vsb1ZeroSpec) :
    ∀ xs m Q X, vsb1CheckOrdSpec xs m Q X → Func.wp Γ vsb1_check_ord_body xs m Q X := by
  rintro ⟨cert, nOrd, nv, ordArr, seen, ⟨⟩⟩ mem Q X
    ⟨certs, oa, sn, R, hm, hcertLen, hoaLen, hsnLen, hfCert, _, hfSn, hQ⟩
  show wp Γ Q X (@vsb1_check_ord_body Val Cont _) mem; dsimp only [vsb1_check_ord_body]
  refine s_call_zero3 hZero hm hsnLen hfSn fun sn0 m0 hsn0Len _ hm0 =>
    s_for (fun i ml => ∃ oa' sn' : List (BitVec 32), oa'.length = oa.length ∧
        sn'.length = sn.length ∧ (∀ q < i.toNat, (oa'.getD q 0#32).toNat < nv.toNat) ∧
        (array (t := i32) cert certs ⋆ array (t := i32) ordArr oa' ⋆
          array (t := i32) seen sn' ⋆ R) ml)
      ⟨oa, sn0, rfl, hsn0Len, fun _ hq => absurd hq (Nat.not_lt_zero _), hm0⟩
      (fun _ i ml hiLt hi1 ⟨oa', sn', hoal, hsnl, hordBnd, hml⟩ ih => ?_)
      fun _ ml hiEq ⟨oa', sn', hoal, hsnl, hordBnd, hml⟩ =>
        s_call_zero3 hZero hml (hsnl.symm ▸ hsnLen) (hsnl.symm ▸ hfSn) fun snZ mZ hsnZLen _ hmZ =>
          head_wp_ret rfl (hQ 1#64 oa' snZ mZ hoal (hsnZLen.trans hsnl) (Or.inr rfl) hmZ
            fun _ => hiEq ▸ hordBnd)
  have h4i := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hiLt 4) hcertLen
  refine head_wp_add rfl rfl <| s_ld_i32 (bv64_add_toNat 4#64 i (Nat.lt_trans h4i
      (Nat.lt_trans hfCert (by decide)))) (s_l31 h4i hml) <|
    s_join (ts := []) (fun _ mJ => mJ = ml) (fun _ _ hmJ => hmJ ▸
      s_call_zero3 hZero hml (hsnl.symm ▸ hsnLen) (hsnl.symm ▸ hfSn) fun snZ mZ hsnZLen _ hmZ =>
        head_wp_ret rfl (hQ 0#64 oa' snZ mZ hoal (hsnZLen.trans hsnl) (Or.inl rfl) hmZ
          fun h => absurd h (by decide))) fun _ hJ =>
    s_zext32 <| s_jnz_uge (fun _ => head_wp_jump rfl rfl (hJ () ml rfl)) fun hvNot => ?_
  have hvLt : (certs[4 + i.toNat]'h4i).toNat < nv.toNat :=
    Nat.lt_of_not_ge (bv_setWidth64_toNat _ ▸ hvNot)
  have hvSn := hsnl.symm ▸ Nat.lt_of_lt_of_le hvLt hsnLen
  have hiOa := hoal.symm ▸ Nat.lt_of_lt_of_le hiLt hoaLen
  refine s_zext32 <| s_ld_i32 (bv_setWidth64_toNat _) (s_ld_l hml fun h1 => s_ld2 hvSn h1) <|
    s_jnz_ne0 (fun _ => head_wp_jump rfl rfl (hJ () ml rfl)) fun _ => s_zext32 <|
    s_st_i32 (v := .imm 1#32) rfl (bv_setWidth64_toNat _) (s_st_l hml fun h1 => s_st2 1#32 hvSn h1)
      fun m1 hm1 => s_st_i32 rfl rfl (s_st_l hm1 fun h1 => s_st_l h1 fun h2 =>
      s_st2 (certs[4 + i.toNat]'h4i) hiOa h2) fun m2 hm2 => head_wp_add rfl rfl <|
    head_wp_jump rfl rfl <| ih m2 ⟨oa'.set i.toNat (certs[4 + i.toNat]'h4i),
      sn'.set (certs[4 + i.toNat]'h4i).toNat 1#32, List.length_set.trans hoal,
      List.length_set.trans hsnl, fun q hq => by
        rw [hi1] at hq; by_cases hqi : q = i.toNat
        · subst hqi; rw [getD_set_self _ _ _ _ hiOa]; exact hvLt
        · rw [getD_set_ne _ _ _ (Ne.symm hqi)]
          exact hordBnd q (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hq) hqi), hm2⟩

public theorem vsb1_load_gen_perm_wp (Γ : Env) :
    ∀ xs m Q X, vsb1LoadGenPermSpec xs m Q X → Func.wp Γ vsb1_load_gen_perm_body xs m Q X := by
  rintro ⟨cert, spos, nSupp, nv, supp, permVar, ⟨⟩⟩ mem Q X
    ⟨certs, ss, ps, R, hm, hcertLen, hnv8192, hssLen, hpsLen, hfCert, _, _, hid0, hQ⟩
  have h2nv := bv64_mul2_toNat nv (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hnv8192) (by decide))
  show wp Γ Q X (@vsb1_load_gen_perm_body Val Cont _) mem; dsimp only [vsb1_load_gen_perm_body]
  refine head_wp_mul rfl rfl <| s_for2 (fun _ _ ml => ∃ ss' ps' : List (BitVec 32),
      ss'.length = ss.length ∧ ps'.length = ps.length ∧
      (∀ v < nv.toNat, (ps'.getD v 0#32).toNat < 2 * nv.toNat) ∧
      (∀ v < nv.toNat, ss'.getD v 0#32 = 0#32 → (ps'.getD v 0#32).toNat = 2 * v) ∧
      (array (t := i32) cert certs ⋆ array (t := i32) supp ss' ⋆
        array (t := i32) permVar ps' ⋆ R) ml)
    ⟨ss, ps, rfl, rfl, fun v hv => (hid0 v hv).2 ▸ Nat.mul_lt_mul_of_pos_left hv (by decide),
      fun v hv _ => (hid0 v hv).2, hm⟩
    (fun _ _ i ml hiLt _ ⟨ss', ps', hsl, hpl, hpsBnd, hidInv, hml⟩ ih => ?_)
    fun _ _ ml _ ⟨ss', ps', hsl, hpl, hpsBnd, hidInv, hml⟩ =>
      head_wp_ret rfl (hQ 1#64 ss' ps' ml hsl hpl (Or.inr rfl) hml fun _ => ⟨hpsBnd, hidInv⟩)
  obtain ⟨h2iLe, hspos2i, hspos2i1⟩ := s_spos2i hcertLen hfCert hiLt
  have hloadV := Nat.lt_trans (Nat.lt_succ_self _) h2iLe
  have hf := hQ 0#64 ss' ps' ml hsl hpl (Or.inl rfl) hml fun h => absurd h (by decide)
  refine head_wp_mul rfl rfl <| head_wp_add rfl rfl <| s_ld_i32 hspos2i (s_l31 hloadV hml) <|
    head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_add rfl rfl <|
    s_ld_i32 hspos2i1 (s_l31 h2iLe hml) <| s_zext32 <|
    s_jnz_uge (fun _ => head_wp_ret rfl hf) fun hvNot =>
    s_join (ts := []) (fun _ mJ => mJ = ml) (fun _ _ hmJ => hmJ ▸ ?_) fun _ hJ =>
      head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl (fun _ => head_wp_cmp_ule rfl rfl <|
        head_wp_jnz rfl (fun _ => head_wp_ret rfl hf) fun _ => head_wp_jump rfl rfl (hJ () ml rfl))
        fun _ => head_wp_jump rfl rfl (hJ () ml rfl)
  refine s_zext32 <| s_jnz_uge (fun _ => head_wp_ret rfl hf) fun himgNot => ?_
  let v := certs[spos.toNat + 2 * i.toNat]'hloadV
  let img := certs[spos.toNat + 2 * i.toNat + 1]'h2iLe
  have hvLt : v.toNat < nv.toNat := Nat.lt_of_not_ge (bv_setWidth64_toNat _ ▸ hvNot)
  have himgLt : img.toNat < 2 * nv.toNat := Nat.lt_of_not_ge <| by
    change ¬ (nv * 2#64).toNat ≤ (img.setWidth 64).toNat at himgNot
    rwa [bv_setWidth64_toNat, h2nv] at himgNot
  have hvSs : v.toNat < ss'.length := hsl.symm ▸ Nat.lt_of_lt_of_le hvLt hssLen
  have hvPs : v.toNat < ps'.length := hpl.symm ▸ Nat.lt_of_lt_of_le hvLt hpsLen
  refine head_wp_shl_imm rfl rfl <| head_wp_cmp_eq rfl rfl <|
    head_wp_jnz rfl (fun _ => head_wp_ret rfl hf) fun _ => s_zext32 <|
    s_st_i32 (v := .imm 1#32) rfl (bv_setWidth64_toNat _) (s_st_l hml fun h1 => s_st_l h1 fun h2 =>
      s_st2 1#32 hvSs h2) fun m1 hm1 => s_zext32 <| s_st_i32 rfl (bv_setWidth64_toNat _)
      (s_st_l hm1 fun h1 => s_st2 img hvPs h1) fun m2 hm2 => head_wp_add rfl rfl <|
    head_wp_jump rfl rfl <| ih v m2 ⟨ss'.set v.toNat 1#32, ps'.set v.toNat img,
      List.length_set.trans hsl, List.length_set.trans hpl, fun u hu => by
        by_cases huv : u = v.toNat
        · subst huv; rw [getD_set_self _ _ _ _ hvPs]; exact himgLt
        · rw [getD_set_ne _ _ _ (Ne.symm huv)]; exact hpsBnd u hu,
      fun u hu hz => by
        by_cases huv : u = v.toNat
        · subst huv; rw [getD_set_self _ _ _ _ hvSs] at hz; cases hz
        · rw [getD_set_ne _ _ _ (Ne.symm huv)] at hz ⊢; exact hidInv u hu hz, hm2⟩

public theorem vsb1_check_bijective_wp (Γ : Env) (hZero : Γ.Has "vsb1_zero_u32" vsb1ZeroSpec) :
    ∀ xs m Q X, vsb1CheckBijectiveSpec xs m Q X → Func.wp Γ vsb1_check_bijective_body xs m Q X := by
  rintro ⟨cert, spos, nSupp, supp, seen, nv, ⟨⟩⟩ mem Q X
    ⟨certs, ss, sn, R, hm, hcertLen, _, hssLen, hsnLen, hfCert, _, hfSn, hQ⟩
  show wp Γ Q X (@vsb1_check_bijective_body Val Cont _) mem; dsimp only [vsb1_check_bijective_body]
  refine s_call_zero3 hZero hm hsnLen hfSn fun sn0 m0 hsn0Len _ hm0 =>
    s_for2 (fun ok _ ml => (ok = 0#64 ∨ ok = 1#64) ∧ ∃ sn' : List (BitVec 32),
        sn'.length = sn.length ∧ (array (t := i32) cert certs ⋆ array (t := i32) supp ss ⋆
          array (t := i32) seen sn' ⋆ R) ml)
      ⟨Or.inr rfl, sn0, hsn0Len, hm0⟩ (fun _ ok i ml hiLt _ ⟨hok, sn', hsnl, hml⟩ ih => ?_)
      fun ok _ ml _ ⟨hok, sn', hsnl, hml⟩ =>
        s_call_zero3 hZero hml (hsnl.symm ▸ hsnLen) (hsnl.symm ▸ hfSn) fun snZ mZ hsnZLen _ hmZ =>
          head_wp_ret rfl (hQ ok snZ mZ (hsnZLen.trans hsnl) hok hmZ)
  obtain ⟨h2iLe, _, hspos2i1⟩ := s_spos2i hcertLen hfCert hiLt
  refine head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_add rfl rfl <|
    s_ld_i32 hspos2i1 (s_l31 h2iLe hml) <| head_wp_lshr_imm rfl rfl <| s_zext32 <|
    s_join (ts := [i64]) (fun st mJ => (st.1 = 0#64 ∨ st.1 = 1#64) ∧ ∃ sn'' : List (BitVec 32),
        sn''.length = sn.length ∧ (array (t := i32) cert certs ⋆ array (t := i32) supp ss ⋆
          array (t := i32) seen sn'' ⋆ R) mJ)
      (fun ⟨ok', ⟨⟩⟩ mJ hJ => head_wp_add rfl rfl <| head_wp_jump rfl rfl (ih ok' mJ hJ))
      fun J hJ => ?_
  have hfail : wp Γ Q X (.jump J (.imm 0#64, ())) ml :=
    head_wp_jump rfl rfl (hJ (0#64, ()) ml ⟨Or.inl rfl, sn', hsnl, hml⟩)
  refine s_jnz_uge (fun _ => hfail) fun hwNot => ?_
  have hwLt := Nat.lt_of_not_ge hwNot
  have hwSn : (((certs[spos.toNat + 2 * i.toNat + 1]'h2iLe) >>> (1 : Nat)).setWidth 64).toNat <
      sn'.length := hsnl.symm ▸ Nat.lt_of_lt_of_le hwLt hsnLen
  exact s_ld_i32 rfl (s_l32 (Nat.lt_of_lt_of_le hwLt hssLen) hml) <| head_wp_cmp_eq rfl rfl <|
    head_wp_jnz rfl (fun _ => hfail) fun _ => s_ld_i32 rfl (s_ld_l hml fun h1 => s_ld2 hwSn h1) <|
    s_jnz_ne0 (fun _ => hfail) fun _ => s_st_i32 (v := .imm 1#32) rfl rfl
      (s_st_l hml fun h1 => s_st2 1#32 hwSn h1) fun m1 hm1 =>
      head_wp_jump rfl rfl (hJ (ok, ()) m1 ⟨hok, sn'.set _ 1#32, List.length_set.trans hsnl, hm1⟩)

/-! ## 3. `vsb1_check_untouched` & `vsb1_check_subsumed` -/

public theorem vsb1_check_untouched_wp (Γ : Env) :
    ∀ xs m Q X, vsb1CheckUntouchedSpec xs m Q X → Func.wp Γ vsb1_check_untouched_body xs m Q X := by
  rintro ⟨cnf, cOff, supp, ⟨⟩⟩ mem Q X
    ⟨cs, ss, nv, R, hm, hcLt, hcBnd, hlitsLt, hssLen, hfCs, _, hQ⟩
  let clLen := (cs.getD cOff.toNat 0#32).toNat
  have hclEq : ((cs[cOff.toNat]'hcLt).setWidth 64).toNat = clLen := by
    rw [bv_setWidth64_toNat, getElem_eq_getD_u32 cs cOff.toNat hcLt]
  show wp Γ Q X (@vsb1_check_untouched_body Val Cont _) mem; dsimp only [vsb1_check_untouched_body]
  refine s_ld_i32 rfl (s_ld_l hm fun h1 => s_ld1 hcLt h1) <| s_zext32 <|
    s_for (fun j ml => ml = mem ∧
        ∀ l ∈ (slice32 cs (cOff.toNat + 1) j.toNat).map BitVec.toNat, ss.getD (l / 2) 0#32 = 0#32)
      ⟨rfl, fun _ h => nomatch h⟩ (fun _ j ml hjLt0 hj1 ⟨hmEq, hjZero⟩ ih => ?_)
      fun j ml hjEq0 ⟨hmEq, hjZero⟩ => by
        subst hmEq; exact head_wp_ret rfl <| hQ 1#64 (Or.inr rfl) fun _ => by
          have hjEq : j.toNat = clLen := hjEq0.trans hclEq
          unfold decodeClauseAt; dsimp only [clLen] at hjEq; rwa [← hjEq]
  subst hmEq; have hjLt : j.toNat < clLen := hclEq ▸ hjLt0
  have hjIn := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hjLt (cOff.toNat + 1)) hcBnd
  have hdivLt := Nat.lt_of_lt_of_le (Nat.div_lt_of_lt_mul
    (clause_elem_lt_of_decodeClauseAt hcBnd hlitsLt hjLt)) hssLen
  refine head_wp_add rfl rfl <| head_wp_add rfl rfl <|
    s_ld_i32 (s_c1j hcLt hjIn hfCs) (s_ld_l hm fun h1 => s_ld1 hjIn h1) <|
    head_wp_lshr_imm rfl rfl <| s_zext32 <| s_ld_i32 (s_zshr1 _) (s_ld_l hm fun h1 =>
      s_ld2 hdivLt h1) <| s_jnz_ne0 (fun _ => head_wp_ret rfl (hQ 0#64 (Or.inl rfl) fun h =>
      absurd h (by decide))) fun hssZero => head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
      ih ml ⟨rfl, fun l hl => by
        rw [hj1, Common.slice32_snoc_mem_iff cs (cOff.toNat + 1) j.toNat hjIn] at hl
        rcases hl with hl | rfl
        · exact hjZero l hl
        · rw [← getElem_eq_getD_u32 ss _ hdivLt]; exact hssZero⟩

private theorem subsumed_img_step {cs ps : List (BitVec 32)} {cOff : BitVec 64} {j nv lmLen : Nat}
    (hcBnd : cOff.toNat + 1 + (cs.getD cOff.toNat 0#32).toNat ≤ cs.length)
    (hcLits : ∀ l ∈ decodeClauseAt cs cOff.toNat, l < 2 * nv) (hpsLen : nv ≤ ps.length)
    (hlmLen : 2 * nv ≤ lmLen) (hpsBnd : ∀ v < nv, (ps.getD v 0#32).toNat < 2 * nv)
    (hjLt : j < (cs.getD cOff.toNat 0#32).toNat) :
    ∃ (hjIn : cOff.toNat + 1 + j < cs.length)
      (hpsI : (cs[cOff.toNat + 1 + j]'hjIn).toNat / 2 < ps.length),
      (((ps[(cs[cOff.toNat + 1 + j]'hjIn).toNat / 2]'hpsI) ^^^
        ((cs[cOff.toNat + 1 + j]'hjIn) &&& 1#32)).setWidth 64).toNat =
        evalPerm (fun v => (ps.getD v 0#32).toNat) (cs[cOff.toNat + 1 + j]'hjIn).toNat ∧
      evalPerm (fun v => (ps.getD v 0#32).toNat) (cs[cOff.toNat + 1 + j]'hjIn).toNat < lmLen := by
  have hjIn := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hjLt (cOff.toNat + 1)) hcBnd
  let l := cs[cOff.toNat + 1 + j]'hjIn
  have hlt2 : l.toNat < 2 * nv := clause_elem_lt_of_decodeClauseAt hcBnd hcLits hjLt
  have hdiv := Nat.div_lt_of_lt_mul hlt2; have hpsI := Nat.lt_of_lt_of_le hdiv hpsLen
  refine ⟨hjIn, hpsI, ?_, Nat.lt_of_lt_of_le
    (evalPerm_lt hlt2 (Nat.mul_mod_right 2 nv) (hpsBnd _ hdiv)) hlmLen⟩
  rw [bv_setWidth64_toNat, getElem_eq_getD_u32 ps _ hpsI]; unfold evalPerm
  change ((ps.getD (l.toNat / 2) 0#32) ^^^ (l &&& 1#32)).toNat =
    (ps.getD (l.toNat / 2) 0#32).toNat ^^^ (l.toNat % 2)
  rcases Nat.mod_two_eq_zero_or_one l.toNat with h0 | h1
  · rw [show l &&& 1#32 = 0#32 from BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_and]; change l.toNat &&& 1 = 0; rw [Nat.and_one_is_mod, h0]),
      h0, BitVec.xor_zero, Nat.xor_zero]
  · rw [show l &&& 1#32 = 1#32 from BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_and]; change l.toNat &&& 1 = 1; rw [Nat.and_one_is_mod, h1]),
      h1, bv32_xor1_toNat]

public theorem vsb1_check_subsumed_wp (Γ : Env) :
    ∀ xs m Q X, vsb1CheckSubsumedSpec xs m Q X → Func.wp Γ vsb1_check_subsumed_body xs m Q X := by
  rintro ⟨cnf, cOff, wOff, permVar, litMark, ⟨⟩⟩ mem Q X
    ⟨cs, ps, lm, nv, R, hm, hcLt, hcBnd, hwLt, hwBnd, hcLits, hwLits,
      hpsLen, hlmLen, hfCs, _, _, hpsBnd, hlmZero, hQ⟩
  let clLen := (cs.getD cOff.toNat 0#32).toNat; let wlLen := (cs.getD wOff.toNat 0#32).toNat
  let permFn : Nat → Nat := fun v => (ps.getD v 0#32).toNat
  have hclEq : ((cs[cOff.toNat]'hcLt).setWidth 64).toNat = clLen := by
    rw [bv_setWidth64_toNat, getElem_eq_getD_u32 cs cOff.toNat hcLt]
  have hwlEq : ((cs[wOff.toNat]'hwLt).setWidth 64).toNat = wlLen := by
    rw [bv_setWidth64_toNat, getElem_eq_getD_u32 cs wOff.toNat hwLt]
  show wp Γ Q X (@vsb1_check_subsumed_body Val Cont _) mem; dsimp only [vsb1_check_subsumed_body]
  refine s_ld_i32 rfl (s_l31 hcLt hm) <| s_zext32 <| s_ld_i32 rfl (s_l31 hwLt hm) <| s_zext32 <|
    s_for (fun j ml1 => ∃ lm1 : List (BitVec 32), lm1.length = lm.length ∧
        (∀ x < 2 * nv, lm1.getD x 0#32 ≠ 0#32 →
          x ∈ ((slice32 cs (cOff.toNat + 1) j.toNat).map BitVec.toNat).map (evalPerm permFn)) ∧
        (array (t := i32) cnf cs ⋆ array (t := i32) permVar ps ⋆
          array (t := i32) litMark lm1 ⋆ R) ml1)
      ⟨lm, rfl, fun x hx hne => absurd (hlmZero x hx) hne, hm⟩
      (fun _ j ml1 hjLt0 hj1 ⟨lm1, hlm1Len, hmark1, hml1⟩ ih1 => ?_)
      fun j ml1 hjEq0 ⟨lm1, hlm1Len, hmark1, hml1⟩ => ?_
  · obtain ⟨hjIn, hpsI, himgEq, hlmI⟩ := subsumed_img_step hcBnd hcLits hpsLen
      (hlm1Len.symm ▸ hlmLen) hpsBnd (hclEq ▸ hjLt0 : j.toNat < clLen)
    refine head_wp_add rfl rfl <| head_wp_add rfl rfl <| s_ld_i32 (s_c1j hcLt hjIn hfCs)
      (s_l31 hjIn hml1) <| head_wp_lshr_imm rfl rfl <| s_zext32 <| s_ld_i32 (s_zshr1 _)
      (s_l32 hpsI hml1) <| head_wp_and rfl rfl <| head_wp_xor rfl rfl <| s_zext32 <| s_st_i32
      (v := .imm 1#32) rfl himgEq (s_st_l hml1 fun h1 => s_st2 1#32 hlmI h1) fun m1 hm1 =>
      head_wp_add rfl rfl <| head_wp_jump rfl rfl <| ih1 m1
        ⟨lm1.set _ 1#32, List.length_set.trans hlm1Len, fun x hx hne => ?_, hm1⟩
    rw [hj1, slice32_snoc cs (cOff.toNat + 1) j.toNat hjIn,
      List.map_append, List.map_append, List.mem_append]
    by_cases hxi : x = evalPerm permFn (cs[cOff.toNat + 1 + j.toNat]'hjIn).toNat
    · subst hxi; exact Or.inr (List.mem_singleton.mpr rfl)
    · rw [getD_set_ne _ _ _ (Ne.symm hxi)] at hne; exact Or.inl (hmark1 x hx hne)
  · have hmarkFull : ∀ x < 2 * nv, lm1.getD x 0#32 ≠ 0#32 →
        x ∈ (decodeClauseAt cs cOff.toNat).map (evalPerm permFn) := by
      have hjEq : j.toNat = clLen := hjEq0.trans hclEq
      unfold decodeClauseAt; dsimp only [clLen] at hjEq; rwa [← hjEq]
    refine s_for2 (fun ok k ml2 => ml2 = ml1 ∧ (ok = 0#64 ∨ ok = 1#64) ∧
        (ok = 1#64 → ∀ q ∈ (slice32 cs (wOff.toNat + 1) k.toNat).map BitVec.toNat,
          q ∈ (decodeClauseAt cs cOff.toNat).map (evalPerm permFn)))
      ⟨rfl, Or.inr rfl, fun _ _ h => nomatch h⟩
      (fun _ ok k ml2 hkLt0 hk1 ⟨hm2Eq, hok01, hokInv⟩ ih2 => ?_)
      fun ok k ml2 hkEq0 ⟨hm2Eq, hok01, hokInv⟩ => ?_
    · subst hm2Eq; have hkLt : k.toNat < wlLen := hwlEq ▸ hkLt0
      have hkIn := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hkLt (wOff.toNat + 1)) hwBnd
      have hqLt := clause_elem_lt_of_decodeClauseAt hwBnd hwLits hkLt
      have hlmK : (cs[wOff.toNat + 1 + k.toNat]'hkIn).toNat < lm1.length :=
        hlm1Len.symm ▸ Nat.lt_of_lt_of_le hqLt hlmLen
      refine head_wp_add rfl rfl <| head_wp_add rfl rfl <| s_ld_i32 (s_c1j hwLt hkIn hfCs)
        (s_l31 hkIn hml1) <| s_join (ts := [i64]) (fun st mJ => mJ = ml2 ∧
          (st.1 = 0#64 ∨ st.1 = 1#64) ∧ (st.1 = 1#64 →
            ∀ q ∈ (slice32 cs (wOff.toNat + 1) (k.toNat + 1)).map BitVec.toNat,
              q ∈ (decodeClauseAt cs cOff.toNat).map (evalPerm permFn)))
          (fun ⟨ok', ⟨⟩⟩ mJ ⟨hmJ, hok', hinv'⟩ => by
            subst hmJ; exact head_wp_add rfl rfl <|
              head_wp_jump rfl rfl (ih2 ok' mJ ⟨rfl, hok', hk1 ▸ hinv'⟩))
          fun _ hJ => s_zext32 <| s_ld_i32 (bv_setWidth64_toNat _) (s_ld_l hml1 fun h1 =>
            s_ld2 hlmK h1) <| head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl (fun _ => head_wp_jump
            rfl rfl (hJ (0#64, ()) ml2 ⟨rfl, Or.inl rfl, fun h => absurd h (by decide)⟩))
            fun h => head_wp_jump rfl rfl (hJ (ok, ()) ml2 ⟨rfl, hok01, fun hok1 q hq => by
              rw [Common.slice32_snoc_mem_iff cs (wOff.toNat + 1) k.toNat hkIn] at hq
              rcases hq with hq | rfl
              · exact hokInv hok1 q hq
              · exact hmarkFull _ hqLt
                  (getElem_eq_getD_u32 lm1 _ hlmK ▸ beq_eq_false_iff_ne.mp h)⟩)
    · subst hm2Eq
      have hokFull : ok = 1#64 → ∀ q ∈ decodeClauseAt cs wOff.toNat,
          q ∈ (decodeClauseAt cs cOff.toNat).map (evalPerm permFn) := by
        have hkEq : k.toNat = wlLen := hkEq0.trans hwlEq
        unfold decodeClauseAt; dsimp only [wlLen] at hkEq; rwa [← hkEq]
      refine s_for (fun m ml3 => ∃ lm2 : List (BitVec 32), lm2.length = lm.length ∧
          (∀ x < 2 * nv, lm2.getD x 0#32 ≠ 0#32 → ∃ (r : Nat) (hr : r < clLen), m.toNat ≤ r ∧
            x = evalPerm permFn (cs[cOff.toNat + 1 + r]'(Nat.lt_of_lt_of_le
              (Nat.add_lt_add_left hr _) hcBnd)).toNat) ∧ (array (t := i32) cnf cs ⋆
              array (t := i32) permVar ps ⋆ array (t := i32) litMark lm2 ⋆ R) ml3)
        ⟨lm1, hlm1Len, fun x hx hne => by
          rcases List.mem_map.mp (hmarkFull x hx hne) with ⟨_, hl, rfl⟩
          rcases List.mem_map.mp hl with ⟨_, hbv, rfl⟩
          obtain ⟨r, hr, hget⟩ := List.mem_iff_getElem.mp hbv
          simp only [slice32, List.length_take, List.length_drop] at hr
          exact ⟨r, Nat.lt_of_lt_of_le hr (Nat.min_le_left _ _), Nat.zero_le _, by
            rw [← hget]; simp only [slice32, List.getElem_take, List.getElem_drop]⟩, hml1⟩
        (fun _ m ml3 hmLt0 hm1 ⟨lm2, hlm2Len, hrem, hml3⟩ ih3 => ?_)
        fun m ml3 hmEq0 ⟨lm2, hlm2Len, hrem, hml3⟩ => head_wp_ret rfl <|
          hQ ok lm2 ml3 hlm2Len hok01 (fun x hx => Classical.byContradiction fun hne => by
            obtain ⟨r, hrLt, hmr, _⟩ := hrem x hx hne
            exact Nat.not_lt_of_ge (hmEq0.trans hclEq ▸ hmr) hrLt) hml3 hokFull
      obtain ⟨hmIn, hpsI, himgEq, hlmI⟩ := subsumed_img_step hcBnd hcLits hpsLen
        (hlm2Len.symm ▸ hlmLen) hpsBnd (hclEq ▸ hmLt0 : m.toNat < clLen)
      refine head_wp_add rfl rfl <| head_wp_add rfl rfl <| s_ld_i32 (s_c1j hcLt hmIn hfCs)
        (s_l31 hmIn hml3) <| head_wp_lshr_imm rfl rfl <| s_zext32 <| s_ld_i32 (s_zshr1 _)
        (s_l32 hpsI hml3) <| head_wp_and rfl rfl <| head_wp_xor rfl rfl <| s_zext32 <| s_st_i32
        (v := .imm 0#32) rfl himgEq (s_st_l hml3 fun h1 => s_st2 0#32 hlmI h1) fun m3 hm3 =>
        head_wp_add rfl rfl <| head_wp_jump rfl rfl <| ih3 m3
          ⟨lm2.set _ 0#32, List.length_set.trans hlm2Len, fun x hx hne => ?_, hm3⟩
      rw [hm1]; by_cases hxi : x = evalPerm permFn (cs[cOff.toNat + 1 + m.toNat]'hmIn).toNat
      · subst hxi; rw [getD_set_self lm2 _ _ _ hlmI] at hne; exact absurd rfl hne
      · rw [getD_set_ne _ _ _ (Ne.symm hxi)] at hne
        obtain ⟨r, hrLt, hmr, hxEq⟩ := hrem x hx hne
        exact ⟨r, hrLt, Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hmr fun h => hxi (h ▸ hxEq)), hxEq⟩

end LeanQbe.T.Examples.Vibesat.Sym
