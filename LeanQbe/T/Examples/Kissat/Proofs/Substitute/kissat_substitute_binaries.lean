/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Substitute
public import LeanQbe.T.Examples.Kissat.Spec.Substitute
public import LeanQbe.T.Examples.Kissat.Proofs.Substitute.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Substitute.RewriteBinsHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Substitute.RewriteBinsLoops
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-! # Canonical WP Proof for `kissat_substitute_binaries` -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Substitute

open Std.Internal.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Src.Substitute
open LeanQbe.T.Examples.Kissat.Spec LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Substitute LeanQbe.T.Examples.Kissat.Proofs.Dense

/-! ## 0. Pure Bounds, Frame Helpers & Fused `O(1)` Head-Step Kit -/

section Kit
variable {F : SubstExtraFrame} {Γ : Env} {Q : Post [.bool]} {X : XPost} {hp : BitVec 64}
  {ext : List (BitVec 64)} {h h0 h_out h1 : FullHdr} {vs vs0 vs1 vs_out : ArrVals}
  {R : Mem 64 → Prop} {m : Mem 64}

private theorem rb_z64 (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
private theorem rb_add64 {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
private theorem rb_add1 {x y : BitVec 64} (h : x.toNat < y.toNat) :
    (x + 1#64).toNat = x.toNat + 1 := rb_add64 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) y.isLt)
private theorem rb_mul4 (idx : BitVec 64) : idx * 4#64 = BitVec.ofNat 64 (4 * idx.toNat) :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), Nat.mul_comm])
private theorem rb_sub_succ {n k : Nat} (hk : k < n) : n - (k + 1) < n - k :=
  Nat.sub_lt_sub_left hk (Nat.lt_succ_self k)
private theorem rb_2a1_lt {a cv mv : Nat} (ha : a < 2 * cv) (hcv : cv ≤ mv) : 2 * a + 1 < 4 * mv :=
  have h1 := Nat.mul_le_mul_left 2
    (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le ha (Nat.mul_le_mul_left 2 hcv)))
  Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (by rw [Nat.mul_succ, ← Nat.mul_assoc] at h1; exact h1)
private theorem rb_load_l {P Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (h : (P ⋆ Q) m) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  let ⟨_, hp, hm⟩ := sep_extract_eq2 h; loadVal_frame hm (hl hp)
private theorem rb_load_l4 {A B C D E : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E) m) (hl : ∀ {m1}, A m1 → loadVal m1 t a = some v) :
    loadVal m t a = some v :=
  rb_load_l h fun h => rb_load_l h fun h => rb_load_l h fun h => rb_load_l h hl
private theorem rb_store_l {P P' Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (h : (P ⋆ Q) m) (hs : ∀ {m1}, P m1 → storeOk m1 t a ∧ P' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P' ⋆ Q) (storeMem m t a v) :=
  let ⟨_, hp, hm⟩ := sep_extract_eq2 h; let ⟨hok, hp'⟩ := hs hp
  ⟨storeOk_frame hm hok, sep_eq_subst hp' (storeMem_frame hm hok v)⟩
private theorem rb_store_l4 {A A' B C D E : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E) m) (hs : ∀ {m1}, A m1 → storeOk m1 t a ∧ A' (storeMem m1 t a v)) :
    storeOk m t a ∧ (A' ⋆ B ⋆ C ⋆ D ⋆ E) (storeMem m t a v) :=
  rb_store_l h fun h => rb_store_l h fun h => rb_store_l h fun h => rb_store_l h hs
private theorem rb_arr_r {P : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {xs : List (Val t)} {i : Nat}
    (hb : t.bytes ≤ 2 ^ 64) (hi : i < xs.length) (h : (P ⋆ array a xs) m) :
    loadVal m t (a + BitVec.ofNat 64 (t.bytes * i)) = some (xs[i]'hi) :=
  loadVal_array hb hi (sep_comm P (array a xs) ▸ h)
private theorem rb_st_r {P : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {xs : List (Val t)} {i : Nat}
    (v : Val t) (hb : t.bytes ≤ 2 ^ 64) (hi : i < xs.length) (h : (P ⋆ array a xs) m) :
    storeOk m t (a + BitVec.ofNat 64 (t.bytes * i)) ∧
    (P ⋆ array a (xs.set i v)) (storeMem m t (a + BitVec.ofNat 64 (t.bytes * i)) v) :=
  let ⟨h1, h2⟩ := store_array v hb hi (sep_comm P (array a xs) ▸ h)
  ⟨h1, sep_comm (array a (xs.set i v)) P ▸ h2⟩
private theorem rb_scan_rest {A B C D E : Mem 64 → Prop} (heq : B = C) (h : (A ⋆ B ⋆ D ⋆ E) m) :
    (A ⋆ C ⋆ D ⋆ E) m := sep_mono (fun _ => sep_mono (fun _ => sep_mono_r (fun _ => (heq ▸ ·)))) h

private theorem rb_ld_hdr {off : Nat} {val : BitVec 64} {k : Val i64 → Expr Val Cont [.bool]}
    (hoff : off + 8 ≤ 1152) (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (SubstM6Mem hp h ext substBinsArrs vs ⋆ F hp h ⋆ R) m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .load i64 (.var p.1) k) m :=
  head_wp_add rfl rfl ⟨val, rb_load_l4 hm fun hh => by
    have hbl := FullHdr.toBytes_length h
    have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
    rw [hslice] at hsp; have hm1 : bytes hp h.toBytes _ := hh; rw [hsp] at hm1
    exact loadVal_cell64 hm1, hk⟩
private theorem rb_shl1 {x : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [.bool]}
    (hk : wp Γ Q X (k (x <<< (1 : Nat), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sext 32 64) (.imm 1#32, ())) fun s =>
      .let_ (Op.mk (.shl i64) (.var x, .var s.1, ())) k) m :=
  head_wp_sext rfl (by decide) <| head_wp_shl_imm (va := x) rfl rfl hk
private theorem rb_ld32 {base idx : BitVec 64} {val : BitVec 32} {n : Nat}
    {k : BitVec 32 → Expr Val Cont [.bool]} (hn : idx.toNat = n)
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (4 * n)) = some val) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.1, ())) fun p => .load i32 (.var p.1) k) m :=
  head_wp_mul (va := idx) (vb := 4#64) rfl rfl <|
    head_wp_add (va := base) (vb := idx * 4#64) rfl rfl
      ⟨val, (show base + idx * 4#64 = base + BitVec.ofNat 64 (4 * n) by rw [rb_mul4, hn]) ▸ hl, hk⟩
private theorem rb_jnz_ult {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [.bool]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ult ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem rb_jnz_eq {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [.bool]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va = vb → wp Γ Q X e₁ m) (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_eq ha hb <| head_wp_jnz rfl
    (fun ht => hT (beq_iff_eq.mp ht)) (fun hf => hF (beq_eq_false_iff_ne.mp hf))

private theorem rb_prelude
    {k : Tup Val [i64] → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      Expr Val Cont [.bool]}
    (hm : (SubstM6Mem hp h ext substBinsArrs vs ⋆ F hp h ⋆ R) m)
    (hOom : h.oom ≠ 0#64 → Q (true, ()) m)
    (hOk : h.oom = 0#64 → wp Γ Q X (k (h.cur_vars <<< (1 : Nat), ()) h.repr h.watch_vec
      h.watch_stk h.lit_mark h.values h.flags h.level h.cur_vars h.scratch_buf
      h.scratch_cap h.shrink_stk h.max_vars) m) :
    wp Γ Q X (
    .let_ (Op.mk (.add i64) (.var hp, .imm 760#64, ())) fun p => .load i64 (.var p.1) fun ld0 =>
    .let_ (Op.mk (.cmp .ne i64 .bool rfl) (.var ld0, .imm 0#64, ())) fun c0 =>
    .jnz (.var c0.1) (.ret (.imm true, ())) (
    .let_ (Op.mk (.add i64) (.var hp, .imm 776#64, ())) fun p => .load i64 (.var p.1) fun ld1 =>
    .let_ (Op.mk (.sext 32 64) (.imm 1#32, ())) fun s1 =>
    .let_ (Op.mk (.shl i64) (.var ld1, .var s1.1, ())) fun nl =>
    .let_ (Op.mk (.add i64) (.var hp, .imm 816#64, ())) fun p => .load i64 (.var p.1) fun a =>
    .let_ (Op.mk (.add i64) (.var hp, .imm 104#64, ())) fun p => .load i64 (.var p.1) fun b =>
    .let_ (Op.mk (.add i64) (.var hp, .imm 120#64, ())) fun p => .load i64 (.var p.1) fun c =>
    .let_ (Op.mk (.add i64) (.var hp, .imm 808#64, ())) fun p => .load i64 (.var p.1) fun d =>
    .let_ (Op.mk (.add i64) (.var hp, .imm 64#64, ())) fun p => .load i64 (.var p.1) fun e =>
    .let_ (Op.mk (.add i64) (.var hp, .imm 800#64, ())) fun p => .load i64 (.var p.1) fun f =>
    .let_ (Op.mk (.add i64) (.var hp, .imm 80#64, ())) fun p => .load i64 (.var p.1) fun g =>
    .let_ (Op.mk (.add i64) (.var hp, .imm 776#64, ())) fun p => .load i64 (.var p.1) fun i =>
    .let_ (Op.mk (.add i64) (.var hp, .imm 920#64, ())) fun p => .load i64 (.var p.1) fun j =>
    .let_ (Op.mk (.add i64) (.var hp, .imm 928#64, ())) fun p => .load i64 (.var p.1) fun l =>
    .let_ (Op.mk (.add i64) (.var hp, .imm 416#64, ())) fun p => .load i64 (.var p.1) fun n =>
    .let_ (Op.mk (.add i64) (.var hp, .imm 768#64, ())) fun p => .load i64 (.var p.1) fun o =>
    k nl a b c d e f g i j l n o)) m :=
  rb_ld_hdr (by decide) h.slice_oom hm <|
    head_wp_cmp_ne (va := h.oom) (vb := 0#64) rfl rfl <| head_wp_jnz rfl
      (fun ht => head_wp_ret rfl (hOom (bne_iff_ne.mp ht)))
    (fun hf => rb_ld_hdr (by decide) h.slice_cur_vars hm <| rb_shl1 <|
     rb_ld_hdr (by decide) h.slice_repr hm <| rb_ld_hdr (by decide) h.slice_watch_vec hm <|
     rb_ld_hdr (by decide) h.slice_watch_stk hm <| rb_ld_hdr (by decide) h.slice_lit_mark hm <|
     rb_ld_hdr (by decide) h.slice_values hm <| rb_ld_hdr (by decide) h.slice_flags hm <|
     rb_ld_hdr (by decide) h.slice_level hm <| rb_ld_hdr (by decide) h.slice_cur_vars hm <|
     rb_ld_hdr (by decide) h.slice_scratch_buf hm <| rb_ld_hdr (by decide) h.slice_scratch_cap hm <|
     rb_ld_hdr (by decide) h.slice_shrink_stk hm <| rb_ld_hdr (by decide) h.slice_max_vars hm <|
     hOk (bne_eq_false_iff_eq.mp hf))

private theorem rb_ld_off_sz_jnz {l : BitVec 64} {eZ : Expr Val Cont [.bool]}
    {eNZ : Tup Val [i64] → Tup Val [i64] → BitVec 32 → Tup Val [i64] → Expr Val Cont [.bool]}
    (h2l : (l <<< (1 : Nat)).toNat = 2 * l.toNat)
    (h2l1 : ((l <<< (1 : Nat)) + 1#64).toNat = 2 * l.toNat + 1)
    (hlt0 : 2 * l.toNat < vs_out.watch_vec.length)
    (hlt1 : 2 * l.toNat + 1 < vs_out.watch_vec.length) (hrp : l.toNat < vs_out.repr.length)
    (hm : RbScanMem0 F hp ext h0 h_out h_out vs_out R m)
    (hZ : (vs_out.watch_vec[2 * l.toNat + 1]'hlt1).setWidth 64 = 0#64 → wp Γ Q X eZ m)
    (hNZ : (vs_out.watch_vec[2 * l.toNat + 1]'hlt1).setWidth 64 ≠ 0#64 →
      let off := (vs_out.watch_vec[2 * l.toNat]'hlt0).setWidth 64
      let sz := (vs_out.watch_vec[2 * l.toNat + 1]'hlt1).setWidth 64
      wp Γ Q X (eNZ (off, ()) (sz, ()) (vs_out.repr[l.toNat]'hrp) (off + sz, ())) m) :
    wp Γ Q X (
    .let_ (Op.mk (.sext 32 64) (.imm 1#32, ())) fun s0 =>
    .let_ (Op.mk (.shl i64) (.var l, .var s0.1, ())) fun l0 =>
    .let_ (Op.mk (.mul i64) (.var l0.1, .imm 4#64, ())) fun o0 =>
    .let_ (Op.mk (.add i64) (.var h0.watch_vec, .var o0.1, ())) fun a0 =>
    .load i32 (.var a0.1) fun v0 => .let_ (Op.mk (.zext 32 64) (.var v0, ())) fun off =>
    .let_ (Op.mk (.sext 32 64) (.imm 1#32, ())) fun s1 =>
    .let_ (Op.mk (.shl i64) (.var l, .var s1.1, ())) fun l1 =>
    .let_ (Op.mk (.add i64) (.var l1.1, .imm 1#64, ())) fun l1p =>
    .let_ (Op.mk (.mul i64) (.var l1p.1, .imm 4#64, ())) fun o1 =>
    .let_ (Op.mk (.add i64) (.var h0.watch_vec, .var o1.1, ())) fun a1 =>
    .load i32 (.var a1.1) fun v1 => .let_ (Op.mk (.zext 32 64) (.var v1, ())) fun sz =>
    .let_ (Op.mk (.cmp .eq i64 .bool rfl) (.var sz.1, .imm 0#64, ())) fun c =>
    .jnz (.var c.1) eZ (
      .let_ (Op.mk (.mul i64) (.var l, .imm 4#64, ())) fun orp =>
      .let_ (Op.mk (.add i64) (.var h0.repr, .var orp.1, ())) fun arp =>
      .load i32 (.var arp.1) fun rl =>
      .let_ (Op.mk (.add i64) (.var off.1, .var sz.1, ())) fun e => eNZ off sz rl e)) m :=
  let ld : ∀ {i} (hi : i < vs_out.watch_vec.length), loadVal m i32
      (h0.watch_vec + BitVec.ofNat 64 (4 * i)) = some (vs_out.watch_vec[i]'hi) := fun hi =>
    rb_load_l4 hm fun h => rb_load_l4 h fun h => rb_load_l h fun h => rb_load_l h fun h =>
      rb_arr_r (by decide) hi h
  rb_shl1 <| rb_ld32 h2l (ld hlt0) <| head_wp_zext rfl (by decide) <|
    rb_shl1 <| head_wp_add rfl rfl <| rb_ld32 h2l1 (ld hlt1) <| head_wp_zext rfl (by decide) <|
    rb_jnz_eq (va := (vs_out.watch_vec[2 * l.toNat + 1]'hlt1).setWidth 64) (vb := 0#64) rfl rfl
      hZ fun hne => rb_ld32 rfl (rb_load_l4 hm fun h => rb_load_l4 h fun h =>
        rb_load_l h fun h => rb_arr_r (by decide) hrp h) <| head_wp_add rfl rfl (hNZ hne)
private theorem rb_ld_w0_branch {p : BitVec 64} {eNB : Tup Val [i64] → Expr Val Cont [.bool]}
    {eB : Tup Val [i64] → Tup Val [i32] → Expr Val Cont [.bool]}
    (hlt : p.toNat < vs1.watch_stk.length) (hm : RbScanMem0 F hp ext h0 h_out h1 vs1 R m)
    (hNB : ((vs1.watch_stk[p.toNat]'hlt) &&& 0x80000000#32) = 0#32 →
      wp Γ Q X (eNB (p + 1#64, ())) m)
    (hB : ((vs1.watch_stk[p.toNat]'hlt) &&& 0x80000000#32) ≠ 0#32 →
      wp Γ Q X (eB (p + 1#64, ()) ((vs1.watch_stk[p.toNat]'hlt) &&& 0x7FFFFFFF#32, ())) m) :
    wp Γ Q X (
    .let_ (Op.mk (.mul i64) (.var p, .imm 4#64, ())) fun o =>
    .let_ (Op.mk (.add i64) (.var h0.watch_stk, .var o.1, ())) fun a =>
    .load i32 (.var a.1) fun w0 => .let_ (Op.mk (.add i64) (.var p, .imm 1#64, ())) fun p1 =>
    .let_ (Op.mk (.and i32) (.var w0, .imm 0x80000000#32, ())) fun fl =>
    .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var fl.1, .imm 0#32, ())) fun c =>
    .jnz (.var c.1) (eNB p1)
      (.let_ (Op.mk (.and i32) (.var w0, .imm 0x7FFFFFFF#32, ())) fun ot => eB p1 ot)) m :=
  rb_ld32 rfl (rb_load_l4 hm fun h => rb_load_l4 h fun h => rb_arr_r (by decide) hlt h) <|
    head_wp_add rfl rfl <| head_wp_and rfl rfl <|
    rb_jnz_eq (va := (vs1.watch_stk[p.toNat]'hlt) &&& 0x80000000#32) (vb := 0#32) rfl rfl hNB
      (fun hne => head_wp_and rfl rfl (hB hne))

end Kit

/-- Framed `substBinsArrs` + `M6HdrExt` WP proof for `kissat_substitute_binaries`. -/
public theorem kissat_substitute_binaries_wp_framed (F : SubstExtraFrame)
    (hF : SubstExtraFrameOk F) (Γ : Env)
    (hPush : Γ.Has "kissat_push_watch" (substPushWatchSpecWith substBinsArrs F))
    (hDefrag : Γ.Has "kissat_defrag_vectors" (defragVectorsSpecWith substBinsArrs F))
    (hAddUnit : Γ.Has "kissat_assign_unit" (assignUnitSpecWith substBinsArrs F))
    (hProp : Γ.Has "kissat_search_propagate" (propSearchSpecWith substBinsArrs F)) :
    ∀ args m Q X, (substBinsSpecWith F) args m Q X →
      Func.wp Γ kissat_substitute_binaries_body args m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, h0, ext, vs0, R, hm_ext, hb0, hlen0, hinv0, hwat0, hrepr0, hm0, hQ⟩
  have hmx0 := hb0.dense.max_vars_lt; have hcv_le0 := hb0.dense.cur_vars_le
  have h4mv : 4 * h0.max_vars.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hmx0 (by decide)) (by decide)
  dsimp only [Func.wp, kissat_substitute_binaries_body]
  refine rb_prelude hm0 (fun hoom_ne =>
    hQ true h0 ext vs0 m hm_ext (Lib.m6ExtW2aRel_refl ext) (DenseHdrFrame.refl h0) hb0 hlen0 hinv0
      hwat0 (Nat.le_refl _) rfl rfl rfl hrepr0 (fun h => Bool.noConfusion h)
      (fun _ hoom => False.elim (hoom_ne hoom)) rfl hm0) (fun hoom0 => ?_)
  have hnlits := rb_u64_shl1_toNat h0.cur_vars (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hcv_le0)
    (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hmx0 (by decide)) (by decide)))
  refine wp_while_state1 (α := BitVec 64) id (fun zi => 2 * h0.cur_vars.toNat - zi.toNat)
    (fun zi mz => ∃ lmz : List (BitVec 8), lmz.length = 2 * h0.max_vars.toNat ∧
      (∀ x < 2 * h0.max_vars.toNat, lmz[x]?.getD 0#8 = 0#8) ∧ zi.toNat ≤ 2 * h0.cur_vars.toNat ∧
      RbScanMem0 F hp ext h0 h0 h0 (vs0.set .lit_mark lmz) R mz)
    (fun _ hJz => head_wp_jump rfl rfl <| hJz 0#64 m
      ⟨vs0.lit_mark, hlen0 .lit_mark (by decide), hinv0.lit_mark_zero, Nat.zero_le _,
       rb_scan_rest (rb_arrSet_scanRest_lm (vs := vs0) (lm := vs0.lit_mark)).symm
         (rb_open_mem0 hF (DenseHdrFrame.refl h0) (rbHdrEq_refl h0) hm0)⟩) ?_
  rintro _ zi mz ⟨lmz, hlml_z, hlmz, _, hmz⟩ hJz; dsimp only [Blocks.get]
  refine rb_jnz_ult (va := zi) (vb := h0.cur_vars <<< (1 : Nat)) rfl rfl
    (fun hc_zlt => ?_) (fun _ => ?_)
  · have hzi_lt : zi.toNat < 2 * h0.cur_vars.toNat := hnlits ▸ hc_zlt; have hzi1 := rb_add1 hc_zlt
    have hzi_lm : zi.toNat < lmz.length :=
      hlml_z.symm ▸ Nat.lt_of_lt_of_le hzi_lt (Nat.mul_le_mul_left 2 hcv_le0)
    refine head_wp_add rfl rfl ?_; refine head_wp_trunc rfl (by decide) ?_
    obtain ⟨hok, hmz'⟩ := rb_store_l4 hmz fun h => rb_store_l4 h fun h => rb_store_l h fun h =>
      rb_store_l h fun h => rb_store_l h fun h => rb_st_r (t := i8) 0#8 (by decide) hzi_lm h
    have ha : h0.lit_mark + zi = h0.lit_mark + BitVec.ofNat 64 (1 * zi.toNat) :=
      congrArg (h0.lit_mark + ·) (by rw [Nat.one_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq])
    exact ⟨ha.symm ▸ hok, head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
      hJz (zi + 1#64) _ (hzi1 ▸ rb_sub_succ hzi_lt)
        ⟨lmz.set zi.toNat 0#8, List.length_set.trans hlml_z, fun x hx =>
          if hxzi : x = zi.toNat then by rw [hxzi, List.getElem?_set_self hzi_lm]; rfl
          else (List.getElem?_set_ne (Ne.symm hxzi)).symm ▸ hlmz x hx,
         hzi1 ▸ Nat.succ_le_of_lt hzi_lt, rb_scan_rest
           ((rb_arrSet_scanRest_lm (vs := vs0) (lm := lmz)).trans
             (rb_arrSet_scanRest_lm (vs := vs0) (lm := lmz.set zi.toNat 0#8)).symm)
           (ha.symm ▸ hmz')⟩⟩
  · refine wp_while_state (ts := [i64, i64, i64, i64]) (α := BitVec 64 × BitVec 64)
      (fun s => (h0.watch_vec, h0.watch_stk, s.1, s.2, ()))
      (fun s => 2 * h0.cur_vars.toNat - s.2.toNat)
      (fun s ml => ∃ h_out vs_out, RbOuterPure F0 F_cur h0 h_out vs0 vs_out s.2.toNat s.1.toNat ∧
        (SubstM6Mem hp h_out ext substBinsArrs vs_out ⋆ F hp h_out ⋆ R) ml)
      (fun _ hJ => head_wp_jump rfl rfl <| hJ (0#64, 0#64) mz
        ⟨h0, vs0.set .lit_mark lmz,
         ⟨rbHdrEq_refl h0, hb0, Lib.arrLensOk_set hlen0 .lit_mark lmz hlml_z,
          ⟨{ hinv0.core.witness with }, hinv0.core.cur_level_zero, hinv0.core.arena_nodup,
           hinv0.core.dense_zero⟩,
          denseWatchLargeOk_congr hwat0 rfl rfl rfl rfl rfl rfl rfl,
          hoom0, rfl, rfl, rfl, hrepr0, Nat.zero_le _, Nat.zero_le _,
          fun _ hk => False.elim (Nat.not_lt_zero _ hk), fun x hx hnz => absurd (hlmz x hx) hnz,
          fun _ hl' => False.elim (Nat.not_lt_zero _ hl'),
          fun _ _ hnot => Lib.arrVals_get_set_ne_of_not_mem (b := .lit_mark) hnot (by decide) lmz⟩,
         rb_close_mem0 hF (DenseHdrFrame.refl h0) (rbHdrEq_refl h0) hmz⟩) ?_
    rintro J_out ⟨un, l⟩ ml ⟨h_out, vs_out, ho, hml⟩ hJ; dsimp only [Blocks.get]
    refine rb_jnz_ult (va := l) (vb := h0.cur_vars <<< (1 : Nat)) rfl rfl
      (fun hc_lt => ?_) (fun hc_ge => ?_)
    · have hfr0 := rbHdrEq_denseFrame ho.hdr_eq
      have hmv_o : h_out.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hfr0.cfg
      have hl_lt : l.toNat < 2 * h0.cur_vars.toNat := hnlits ▸ hc_lt
      have hl1 := rb_add1 hc_lt; have h2l1_4m := rb_2a1_lt hl_lt hcv_le0
      have h2l1_64 := Nat.lt_trans h2l1_4m h4mv
      have h2l_n : (l <<< (1 : Nat)).toNat = 2 * l.toNat :=
        rb_u64_shl1_toNat l (Nat.lt_of_succ_lt h2l1_64)
      have h2l1_n : (l <<< (1 : Nat) + 1#64).toNat = 2 * l.toNat + 1 :=
        (rb_add64 (h2l_n.symm ▸ h2l1_64)).trans (congrArg (· + 1) h2l_n)
      have h2l1_lt : 2 * l.toNat + 1 < vs_out.watch_vec.length := (hmv_o ▸ ho.len .watch_vec
        (by decide) : vs_out.watch_vec.length = 4 * h0.max_vars.toNat).symm ▸ h2l1_4m
      have h2l_lt := Nat.lt_of_succ_lt h2l1_lt
      let off := watchOff vs_out.watch_vec l.toNat; let sz := watchSize vs_out.watch_vec l.toNat
      have hoff_eq : (vs_out.watch_vec[2 * l.toNat]'h2l_lt).toNat = off :=
        congrArg (BitVec.toNat ∘ (Option.getD · 0#32)) (List.getElem?_eq_getElem h2l_lt).symm
      have hsz_eq : (vs_out.watch_vec[2 * l.toNat + 1]'h2l1_lt).toNat = sz :=
        congrArg (BitVec.toNat ∘ (Option.getD · 0#32)) (List.getElem?_eq_getElem h2l1_lt).symm
      have hl_rp : l.toNat < vs_out.repr.length :=
        (hmv_o ▸ ho.len .repr (by decide) : vs_out.repr.length = 2 * h0.max_vars.toNat).symm ▸
          Nat.lt_of_lt_of_le hl_lt (Nat.mul_le_mul_left 2 hcv_le0)
      have hml_o := rb_open_mem0 hF hfr0 (rbHdrEq_refl h_out) hml
      refine rb_ld_off_sz_jnz h2l_n h2l1_n h2l_lt h2l1_lt hl_rp hml_o
        (fun hsz_z => ?_) (fun _ => ?_)
      · have hsz0 : sz = 0 :=
          hsz_eq.symm.trans <| (rb_z64 _).symm.trans (congrArg BitVec.toNat hsz_z)
        refine rb_shl1 ?_; refine head_wp_mul rfl rfl ?_; refine head_wp_add rfl rfl ?_
        obtain ⟨hok, hml'⟩ := rb_store_l4 hml_o fun h => rb_store_l4 h fun h =>
          rb_store_l h fun h => rb_store_l h fun h => rb_st_r (t := i32) 0#32 (by decide) h2l_lt h
        have ha : h0.watch_vec + (l <<< (1 : Nat)) * 4#64 =
            h0.watch_vec + BitVec.ofNat 64 (4 * (2 * l.toNat)) := by rw [rb_mul4, h2l_n]
        exact ⟨ha.symm ▸ hok, head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
          hJ (un, l + 1#64) _ (hl1 ▸ rb_sub_succ hl_lt)
            ⟨h_out, vs_out.set .watch_vec (vs_out.watch_vec.set (2 * l.toNat) 0#32),
             hl1.symm ▸ rb_sz0_step ho hl_lt hsz0,
             rb_close_mem0 hF hfr0 (rbHdrEq_refl h_out) <| rb_scan_rest (rb_arrSet_scanRest_wv
               (vs := vs_out) (wv := vs_out.watch_vec.set (2 * l.toNat) 0#32)).symm
               (ha.symm ▸ hml')⟩⟩
      · have hend_le : off + sz ≤ h_out.wcap.toNat := Nat.le_trans
          ((rb_outer_watches ho.inv_core).layout.bounds l.toNat (hfr0.cur_vars.symm ▸ hl_lt))
          ho.hb.dense.wlen_le
        let off_bv := (vs_out.watch_vec[2 * l.toNat]'h2l_lt).setWidth 64
        let sz_bv := (vs_out.watch_vec[2 * l.toNat + 1]'h2l1_lt).setWidth 64
        have hoff_bv : off_bv.toNat = off := (rb_z64 _).trans hoff_eq
        have hsz_bv : sz_bv.toNat = sz := (rb_z64 _).trans hsz_eq
        have hend_bv : (off_bv + sz_bv).toNat = off + sz := by
          rw [rb_add64 (hoff_bv.symm ▸ hsz_bv.symm ▸ Nat.lt_trans
            (Nat.lt_of_le_of_lt hend_le ho.hb.dense.wcap_lt) (by decide)), hoff_bv, hsz_bv]
        have hrl_eq : vs_out.repr[l.toNat]?.getD 0#32 = vs_out.repr[l.toNat]'hl_rp :=
          congrArg (Option.getD · 0#32) (List.getElem?_eq_getElem hl_rp)
        refine wp_while_state (ts := [i64, i64, .bool, i64, i64])
          (α := BitVec 64 × BitVec 64 × Bool × BitVec 64 × BitVec 64)
          (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2, ()))
          (fun s => off + sz - s.2.2.2.1.toNat)
          (fun s m1 => ∃ h1 vs1, RbInner1Pure F_cur h_out h1 vs_out vs1 l.toNat off sz
            s.2.1.toNat s.1.toNat s.2.2.2.1.toNat s.2.2.2.2.toNat ∧
            RbScanMem0 F hp ext h0 h_out h1 vs1 R m1)
          (fun _ hJ1 => head_wp_jump rfl rfl <| hJ1 (un, 0#64, false, off_bv, off_bv) ml
            ⟨h_out, vs_out, hoff_bv.symm ▸ (rb_inner1_init ho hl_lt).2, hml_o⟩) ?_
        rintro J1 ⟨un_in, dn, ovf, p, q⟩ m1 ⟨h1, vs1, hin, hm1⟩ hJ1; dsimp only [Blocks.get]
        refine rb_jnz_ult (va := p) (vb := off_bv + sz_bv) rfl rfl
          (fun hc_plt => ?_) (fun hc_pge => ?_)
        · have hp_lt : p.toNat < off + sz := hend_bv ▸ hc_plt; have hp1 := rb_add1 hc_plt
          have hwc1 : h1.wcap = h_out.wcap :=
            congrArg FullHdrCfg.wcap (rbHdrEq_denseFrame hin.hdr_eq).cfg
          have hp_w : p.toNat < vs1.watch_stk.length :=
            (hwc1 ▸ hin.len .watch_stk (by decide) : vs1.watch_stk.length = h_out.wcap.toNat).symm ▸
              Nat.lt_of_lt_of_le hp_lt hend_le
          have hw0_eq : vs_out.watch_stk[p.toNat]? = some (vs1.watch_stk[p.toNat]'hp_w) :=
            (hin.tail_eq p.toNat (Nat.le_refl _)).symm.trans (List.getElem?_eq_getElem hp_w)
          refine rb_ld_w0_branch hp_w hm1 (fun hfl0 => ?_) (fun hfl_ne => ?_)
          · have hdrop := rb_nonbin_drop_step hin hp_lt hw0_eq hfl0
            exact wp_join_group (fun p' m' => J1 (un_in, dn, ovf, p'.fst, q, ()) m')
              (fun _ _ _ h => h) fun _ hJ => rb_jnz_ult (va := p + 1#64) (vb := off_bv + sz_bv)
                rfl rfl
                (fun hc => head_wp_add rfl rfl <| hJ (p + 1#64 + 1#64, ()) m1 <|
                  have hp2 := (rb_add1 hc).trans (congrArg Nat.succ hp1)
                  hJ1 (un_in, dn, ovf, p + 1#64 + 1#64, q) m1
                    (Nat.sub_lt_sub_left hp_lt (hp2.symm ▸ Nat.lt_succ_of_lt (Nat.lt_succ_self _)))
                    ⟨h1, vs1, by rw [hp2]; rwa [ite_eq_left (hp1 ▸ hend_bv ▸ hc)] at hdrop, hm1⟩)
                (fun hc => hJ (p + 1#64, ()) m1 <|
                  hJ1 (un_in, dn, ovf, p + 1#64, q) m1 (hp1 ▸ rb_sub_succ hp_lt) ⟨h1, vs1,
                    by rw [hp1]; rwa [ite_eq_right (Nat.not_lt.mpr (hp1 ▸ hend_bv ▸ hc))] at hdrop,
                    hm1⟩)
          · exact rb_bin_step (ovf := ovf) ho hin hl_lt hp_lt hend_le hrl_eq hw0_eq hfl_ne hm1
              fun u d o q' m2 => hJ1 (u, d, o, p + 1#64, q') m2 (hp1 ▸ rb_sub_succ hp_lt)
        · have hp_eq : p.toNat = off + sz := Nat.le_antisymm hin.p_hi (hend_bv ▸ hc_pge)
          exact rb_post_scan (ovf := ovf) hF hPush ho (hp_eq ▸ hin) hl_lt hrl_eq hoff_bv hend_bv
            hend_le hm_ext hm1 hQ fun h5 vs5 m5 ho5 hm5 =>
              hJ (un_in, l + 1#64) m5 (hl1 ▸ rb_sub_succ hl_lt) ⟨h5, vs5, ho5, hm5⟩
    · obtain ⟨hc0, hcleared⟩ := rb_outer_to_clear ho (hnlits ▸ hc_ge)
      exact rb_final hF hDefrag hAddUnit hProp hc0 ho.oom_z hcleared hm_ext hml hQ

/-- Standalone WP soundness theorem for `kissat_substitute_binaries` against `substBinsSpec`. -/
public theorem kissat_substitute_binaries_wp (Γ : Env)
    (hPush : Γ.Has "kissat_push_watch" (substPushWatchSpecWith substBinsArrs substEmpFrame))
    (hDefrag : Γ.Has "kissat_defrag_vectors" (defragVectorsSpecWith substBinsArrs substEmpFrame))
    (hAddUnit : Γ.Has "kissat_assign_unit" (assignUnitSpecWith substBinsArrs substEmpFrame))
    (hProp : Γ.Has "kissat_search_propagate" (propSearchSpecWith substBinsArrs substEmpFrame)) :
    ∀ args m Q X, substBinsSpec args m Q X →
      Func.wp Γ kissat_substitute_binaries_body args m Q X :=
  fun ⟨hp, ⟨⟩⟩ m Q X ⟨F0, Fc, h0, ext, vs0, R, he, hb, hl, hi, hw, hr, hm, hQ⟩ =>
    kissat_substitute_binaries_wp_framed substEmpFrame substEmpFrame_ok Γ
      hPush hDefrag hAddUnit hProp (hp, ()) m Q X
      ⟨F0, Fc, h0, ext, vs0, R, he, hb, hl, hi, hw, hr,
        sep_mono (fun _ h => (sep_emp (SubstM6Mem hp h0 ext substBinsArrs vs0)).symm ▸ h) hm,
        fun ok h' e' v' m' a b c d e f g i j k l n o p q hm' =>
          hQ ok h' e' v' m' a b c d e f g i j k l n o p q
            (sep_mono (fun _ h => sep_emp (SubstM6Mem hp h' e' substBinsArrs v') ▸ h) hm')⟩

end LeanQbe.T.Examples.Kissat.Proofs.Substitute
