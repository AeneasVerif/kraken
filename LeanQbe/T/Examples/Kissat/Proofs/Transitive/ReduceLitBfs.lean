/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Transitive.ReduceLitInv
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb

/-! # BFS Watch-Scan Proof for `kissat_transitive_reduce_literal` -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Transitive

open Std Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense LeanQbe.T.Examples.Kissat.Spec.Transitive

/-! ## 0. Pure Bounds, Address, Separation & `O(1)` `LitMem` Head-Step Kit -/

section Kit
private theorem bfs_addr8 (base : BitVec 64) (idx : BitVec 32) :
    base + idx.setWidth 64 = base + BitVec.ofNat 64 (i8.bytes * idx.toNat) :=
  congrArg (base + ·) <| BitVec.eq_of_toNat_eq <| by
    rw [tr_bv32_setWidth64, BitVec.toNat_ofNat, show i8.bytes = 1 from rfl, Nat.one_mul,
      Nat.mod_eq_of_lt (Nat.lt_trans idx.isLt (by decide))]
private theorem bfs_addr32 (base idx : BitVec 64) {n : Nat} (hn : idx.toNat = n) :
    base + idx * 4#64 = base + BitVec.ofNat 64 (i32.bytes * n) :=
  congrArg (base + ·) <| BitVec.eq_of_toNat_eq <| by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), Nat.mul_comm, hn]; rfl
private theorem bfs_shl1_u32 (x : BitVec 32) :
    (x.setWidth 64 <<< (1 : Nat)).toNat = 2 * x.toNat := by
  have hx : 2 * (x.setWidth 64).toNat < 2 ^ 64 := by
    rw [tr_bv32_setWidth64]
    exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_left x.isLt Nat.zero_lt_two) (by decide)
  rw [tr_bv64_shl1 hx, tr_bv32_setWidth64]
private theorem bfs_shl1_add1_u32 (x : BitVec 32) :
    (x.setWidth 64 <<< (1 : Nat) + 1#64).toNat = 2 * x.toNat + 1 := by
  have h1 : (x.setWidth 64 <<< (1 : Nat)).toNat + 1 < 2 ^ 64 := by
    rw [bfs_shl1_u32]
    exact Nat.lt_trans
      (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left x.isLt Nat.zero_lt_two) 1) (by decide)
  rw [tr_bv64_add1 h1, bfs_shl1_u32]
private theorem bfs_xor1_lt {l n : Nat} (hl : l < 2 * n) : l ^^^ 1 < 2 * n := by
  have hd : (l ^^^ 1) / 2 < n := tr_xor1_div2 l ▸ Nat.div_lt_of_lt_mul hl
  have h1 : 2 * ((l ^^^ 1) / 2 + 1) ≤ 2 * n := Nat.mul_le_mul_left 2 hd
  have h2 : l ^^^ 1 < 2 * ((l ^^^ 1) / 2) + 2 :=
    @Eq.subst Nat (fun x => x < 2 * ((l ^^^ 1) / 2) + 2) _ _ (Nat.div_add_mod (l ^^^ 1) 2)
      (Nat.add_lt_add_left (Nat.mod_lt (l ^^^ 1) (by decide : 0 < 2)) _)
  exact Nat.lt_of_lt_of_le h2 (Nat.mul_succ 2 _ ▸ h1)
private theorem bfs_2x_add1_lt {a b : Nat} (h : a < 2 * b) : 2 * a + 1 < 4 * b :=
  have h1 := Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt h)
  Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (by rw [Nat.mul_succ, ← Nat.mul_assoc] at h1; exact h1)
private theorem bfs_sub_succ {n k : Nat} (h : k < n) : n - (k + 1) < n - k :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self k)
private theorem bfs_sub_add2 {n k : Nat} (h : k < n) : n - (k + 2) < n - k :=
  Nat.sub_lt_sub_left h (Nat.lt_add_of_pos_right (by decide : 0 < 2))
private theorem bfs_add64_of_lt {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
private theorem bfs_db2_lt_u64 {n : Nat} (h : n < 2 * dimacsBound) : n < 2 ^ 64 :=
  Nat.lt_trans h (by decide)
private theorem bfs_load_l {P Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (h : (P ⋆ Q) m) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  let ⟨_, hp, hm⟩ := sep_extract_eq2 h; loadVal_frame hm (hl hp)
private theorem bfs_load_l3 {A B C D : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    {m : Mem 64} (h : (A ⋆ B ⋆ C ⋆ D) m) (hl : ∀ {m1}, A m1 → loadVal m1 t a = some v) :
    loadVal m t a = some v :=
  bfs_load_l h fun h => bfs_load_l h fun h => bfs_load_l h hl
private theorem bfs_store_l {P P' Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    {m : Mem 64} (h : (P ⋆ Q) m)
    (hs : ∀ {m1}, P m1 → storeOk m1 t a ∧ P' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P' ⋆ Q) (storeMem m t a v) :=
  let ⟨_, hp, hm⟩ := sep_extract_eq2 h; let h1 := hs hp
  ⟨storeOk_frame hm h1.1, sep_eq_subst h1.2 (storeMem_frame hm h1.1 v)⟩
private theorem bfs_store_l3 {A A' B C D : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    {m : Mem 64} (h : (A ⋆ B ⋆ C ⋆ D) m)
    (hs : ∀ {m1}, A m1 → storeOk m1 t a ∧ A' (storeMem m1 t a v)) :
    storeOk m t a ∧ (A' ⋆ B ⋆ C ⋆ D) (storeMem m t a v) :=
  bfs_store_l h fun h => bfs_store_l h fun h => bfs_store_l h hs
private theorem bfs_arr_r {P : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {xs : List (Val t)}
    {i : Nat} {m : Mem 64} (hb : t.bytes ≤ 2 ^ 64) (hi : i < xs.length)
    (h : (P ⋆ array a xs) m) :
    loadVal m t (a + BitVec.ofNat 64 (t.bytes * i)) = some (xs[i]'hi) :=
  loadVal_array hb hi (sep_comm P (array a xs) ▸ h)
private theorem bfs_st_r {P : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {xs : List (Val t)}
    {i : Nat} {m : Mem 64} (v : Val t) (hb : t.bytes ≤ 2 ^ 64) (hi : i < xs.length)
    (h : (P ⋆ array a xs) m) :
    storeOk m t (a + BitVec.ofNat 64 (t.bytes * i)) ∧
      (P ⋆ array a (xs.set i v)) (storeMem m t (a + BitVec.ofNat 64 (t.bytes * i)) v) :=
  let hs := store_array v hb hi (sep_comm P (array a xs) ▸ h)
  ⟨hs.1, sep_comm (array a (xs.set i v)) P ▸ hs.2⟩
private theorem bfs_load_hdr_cell {h : FullHdr} {hp : BitVec 64} {off : Nat} {val : BitVec 64}
    {m1 : Mem 64} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt) (hh : Eq (h.At hp) m1) :
    loadVal m1 i64 (hp + BitVec.ofNat 64 off) = some val := by
  have hsp := bytes_slice hp h.toBytes off 8 ((FullHdr.toBytes_length h).symm ▸ hoff)
    ((FullHdr.toBytes_length h).symm ▸ (by decide))
  rw [hslice] at hsp; have hm1 : bytes hp h.toBytes m1 := hh; rw [hsp] at hm1
  exact loadVal_cell64 hm1
private theorem bfs_store_hdr_cell {h h' : FullHdr} {hp : BitVec 64} {off : Nat} {v0 v : BitVec 64}
    {m1 : Mem 64} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 v.toInt ++ h.toBytes.drop (off + 8) = h'.toBytes)
    (hh : Eq (h.At hp) m1) :
    storeOk m1 i64 (hp + BitVec.ofNat 64 off) ∧
      Eq (h'.At hp) (storeMem m1 i64 (hp + BitVec.ofNat 64 off) v) := by
  have hlen := (FullHdr.toBytes_length h).symm ▸ hoff
  have hfit : h.toBytes.length ≤ 2 ^ 64 := (FullHdr.toBytes_length h).symm ▸ (by decide)
  have hsp := bytes_slice hp h.toBytes off 8 hlen hfit
  rw [hslice] at hsp; have hm1 : bytes hp h.toBytes m1 := hh; rw [hsp] at hm1
  have hs := store_cell64 v hm1
  refine ⟨hs.1, ?_⟩; show bytes hp h'.toBytes _
  rw [← hupd, bytes_slice_replace hp h.toBytes (Int.toBytes 8 v.toInt) off 8 hlen
    (Int.toBytes_length _ _) hfit]; exact hs.2
private theorem bfs_lit_hdr_congr {hp : BitVec 64} {h h' : FullHdr} {vs : ArrVals}
    {R_ctx R : Mem 64 → Prop} (hcfg : h'.CfgEq h) :
    (Eq (h'.At hp) ⋆ array (t := i8) h.values vs.values ⋆ array (t := i32) h.flags vs.flags ⋆
      array (t := i32) h.trail vs.trail ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
      array (t := i32) h.watch_stk vs.watch_stk ⋆ ArrSet h transLitRestArrs vs ⋆ R_ctx ⋆ R) =
      LitMem hp h' vs R_ctx R := by
  unfold LitMem
  rw [show h.values = h'.values from congrArg FullHdrCfg.values hcfg,
    show h.flags = h'.flags from congrArg FullHdrCfg.flags hcfg,
    show h.trail = h'.trail from congrArg FullHdrCfg.trail hcfg,
    show h.watch_vec = h'.watch_vec from congrArg FullHdrCfg.watch_vec hcfg,
    show h.watch_stk = h'.watch_stk from congrArg FullHdrCfg.watch_stk hcfg,
    ArrSet.congr_hdr hcfg]

section HeadKit
variable {Γ : Env} {Q : Post [.bool]} {X : XPost} {hp : BitVec 64} {h h' : FullHdr}
  {vs : ArrVals} {R_ctx R : Mem 64 → Prop} {m : Mem 64}
private theorem bfs_jnz_eq {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [.bool]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va = vb → wp Γ Q X e₁ m) (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_eq ha hb <| head_wp_jnz rfl
    (fun ht => hT (beq_iff_eq.mp ht)) (fun hf => hF (beq_eq_false_iff_ne.mp hf))
private theorem bfs_jnz_ult {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [.bool]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ult ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem bfs_ld_hdr {off : Nat} {val : BitVec 64} {k : Val i64 → Expr Val Cont [.bool]}
    (hoff : off + 8 ≤ 1152) (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : LitMem hp h vs R_ctx R m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .load i64 (.var p.1) k) m :=
  head_wp_add rfl rfl ⟨val, bfs_load_l3 hm fun h1 => bfs_load_l3 h1 fun h2 =>
    bfs_load_l h2 fun h3 => bfs_load_l h3 fun hh => bfs_load_hdr_cell hoff hslice hh, hk⟩
private theorem bfs_st_hdr {off : Nat} {v0 : BitVec 64} {v : Arg Val i64}
    {k : Expr Val Cont [.bool]} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++ h.toBytes.drop (off + 8) =
      h'.toBytes) (hcfg : h'.CfgEq h) (hm : LitMem hp h vs R_ctx R m)
    (hk : ∀ m', LitMem hp h' vs R_ctx R m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .store (t := i64) v (.var p.1) k) m :=
  head_wp_add rfl rfl (
    let hs := bfs_store_l3 (v := v.val) hm fun h1 => bfs_store_l3 h1 fun h2 =>
      bfs_store_l h2 fun h3 => bfs_store_l h3 fun hh => bfs_store_hdr_cell hoff hslice hupd hh
    ⟨hs.1, hk _ (bfs_lit_hdr_congr hcfg ▸ hs.2)⟩)
private theorem bfs_ld32 {base idx : BitVec 64} {val : BitVec 32} {n : Nat}
    {k : BitVec 32 → Expr Val Cont [.bool]} (hn : idx.toNat = n)
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * n)) = some val)
    (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.1, ())) fun p => .load i32 (.var p.1) k) m :=
  head_wp_mul (va := idx) (vb := 4#64) rfl rfl <|
    head_wp_add (va := base) (vb := idx * 4#64) rfl rfl <|
    head_wp_load (addr := base + idx * 4#64) rfl ((bfs_addr32 base idx hn).symm ▸ hl) hk
private theorem bfs_ld_val_s32 {base : BitVec 64} {lit : BitVec 32}
    {k : Tup Val [i32] → Tup Val [i32] → Expr Val Cont [.bool]}
    (hbase : base = h.values) (hlt : lit.toNat < vs.values.length) (hm : LitMem hp h vs R_ctx R m)
    (hk : wp Γ Q X (k ((vs.values[lit.toNat]'hlt).signExtend 32, ()) (0#32, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var lit, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (.var base, .var p1.1, ())) fun p2 =>
      .load i8 (.var p2.1) fun ld =>
      .let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun p3 =>
      .let_ (Op.mk (.sext 8 32) (.var ld, ())) fun p4 =>
      .let_ (Op.mk (.sext 8 32) (.var p3.1, ())) fun p5 => k p4 p5) m := by
  subst hbase
  have hld : loadVal m i8 (h.values + lit.setWidth 64) = some (vs.values[lit.toNat]'hlt) := by
    rw [bfs_addr8]
    exact bfs_load_l3 hm fun h1 => bfs_load_l3 h1 fun h2 => bfs_load_l h2 fun h3 =>
      bfs_arr_r (by decide) hlt h3
  exact head_wp_zext (va := lit) rfl (by decide) <|
    head_wp_add (va := h.values) (vb := lit.setWidth 64) rfl rfl <|
    head_wp_load (addr := h.values + lit.setWidth 64) rfl hld <|
    head_wp_trunc (va := 0#32) rfl (by decide) <|
    head_wp_sext (va := vs.values[lit.toNat]'hlt) rfl (by decide) <|
    head_wp_sext (va := 0#8) rfl (by decide) hk
private theorem bfs_st_vals {base : BitVec 64} {lit : BitVec 32} {v : BitVec 8}
    {k : Expr Val Cont [.bool]} (hbase : base = h.values) (hlt : lit.toNat < vs.values.length)
    (hm : LitMem hp h vs R_ctx R m)
    (hk : ∀ m', LitMem hp h (vs.set .values (vs.values.set lit.toNat v)) R_ctx R m' →
      wp Γ Q X k m') :
    wp Γ Q X (.store (t := i8) (.var v) (.var (base + lit.setWidth 64)) k) m := by
  subst hbase
  have hst := bfs_store_l3 (t := i8) (a := h.values + BitVec.ofNat 64 (i8.bytes * lit.toNat))
    (v := v) hm fun h1 => bfs_store_l3 h1 fun h2 => bfs_store_l h2 fun h3 =>
      bfs_st_r v (by decide) hlt h3
  rw [← bfs_addr8] at hst; refine ⟨hst.1, hk _ ?_⟩; unfold LitMem
  erw [ArrSet.set_of_not_mem (h := h) (as := transLitRestArrs) (vs := vs) (a := .values)
    (by decide) (vs.values.set lit.toNat v)]
  exact hst.2
private theorem bfs_st_trail {base idx : BitVec 64} {n : Nat} {v : Arg Val i32}
    {k : Expr Val Cont [.bool]} (hbase : base = h.trail) (hn : idx.toNat = n)
    (hlt : n < vs.trail.length) (hm : LitMem hp h vs R_ctx R m)
    (hk : ∀ m', LitMem hp h (vs.set .trail (vs.trail.set n v.val)) R_ctx R m' →
      wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.1, ())) fun p => .store (t := i32) v (.var p.1) k)
      m := by
  subst hbase
  refine head_wp_mul (va := idx) (vb := 4#64) rfl rfl <|
    head_wp_add (va := h.trail) (vb := idx * 4#64) rfl rfl ?_
  have hst := bfs_store_l3 (t := i32) (a := h.trail + BitVec.ofNat 64 (i32.bytes * n))
    (v := v.val) hm fun h1 => bfs_store_l h1 fun h2 => bfs_store_l h2 fun h3 =>
      bfs_st_r v.val (by decide) hlt h3
  rw [← bfs_addr32 h.trail idx hn] at hst; refine ⟨hst.1, hk _ ?_⟩; unfold LitMem
  erw [ArrSet.set_of_not_mem (h := h) (as := transLitRestArrs) (vs := vs) (a := .trail)
    (by decide) (vs.trail.set n v.val)]
  exact hst.2
end HeadKit
private theorem tr_lit_bfs_falsified {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_pre h : FullHdr} {vs0 vs_pre vs : ArrVals} {src saved ql ot : Nat}
    (hw0 : CoreWitnessInv F0 F_cur h0 vs0) (hpre_vals : vs_pre.values = vs0.values)
    (hpre_cv : h_pre.cur_vars = h0.cur_vars) (hcl0 : h0.cur_level = 0#64)
    (hu : TransUnrollInv F0 F_cur h0 vs0 h_pre vs_pre src saved h vs)
    (hot : ot < 2 * h_pre.cur_vars.toNat) (hot_len : ot < vs.values.length)
    (hslt : (vs.values[ot]'hot_len |>.signExtend 32).slt 0#32 = true)
    (h_src_ql : (cnfOfClauses F_cur).EntailsClause (cnfClause [src, ql]))
    (h_nql_ot : (cnfOfClauses F_cur).EntailsClause (cnfClause [ql ^^^ 1, ot])) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [src]) := by
  have hdom := hu.vals_domain hw0 hpre_vals hpre_cv hot
  have hget : vs.values[ot]?.getD 0#8 = vs.values[ot]'hot_len := by
    rw [List.getElem?_eq_getElem hot_len]; rfl
  exact hu.entails_src_of_falsified hw0 hcl0 hpre_vals hpre_cv hot
    (hget.trans (tr_vals_ff_of_domain (hget ▸ hdom) rfl hslt))
    (entails_pair_trans h_src_ql h_nql_ot)
private theorem tr_lit_bfs_watch_end {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_pre h : FullHdr} {vs0 vs_pre vs : ArrVals} {src off p end_v red saved nql : Nat}
    (ho : TransOuterInv F0 F_cur h0 vs0 src off p end_v red h_pre vs_pre)
    (hu : TransUnrollInv F0 F_cur h0 vs0 h_pre vs_pre src saved h vs)
    (hnql : nql < 2 * h.cur_vars.toNat) :
    let woff := watchOff vs.watch_vec nql; let wsz := watchSize vs.watch_vec nql
    woff + wsz ≤ h.wlen.toNat ∧
    ∃ (h2n : 2 * nql < vs.watch_vec.length) (h2n1 : 2 * nql + 1 < vs.watch_vec.length),
      (BitVec.setWidth 64 (vs.watch_vec[2 * nql]'h2n)).toNat = woff ∧
      (BitVec.setWidth 64 (vs.watch_vec[2 * nql + 1]'h2n1)).toNat = wsz ∧
      ∃ nt, TombWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk
        nql woff wsz nt := by
  have ⟨hb, nt, hts⟩ := hu.watch_slice ho hnql
  have hvw : vs.watch_vec.length = 4 * h.max_vars.toNat := hu.lens .watch_vec (by decide)
  have h2n1 : 2 * nql + 1 < vs.watch_vec.length :=
    hvw.symm ▸ bfs_2x_add1_lt
      (Nat.lt_of_lt_of_le hnql (Nat.mul_le_mul_left 2 hu.bounds.cur_vars_le))
  have h2n : 2 * nql < vs.watch_vec.length := Nat.lt_trans (Nat.lt_succ_self _) h2n1
  refine ⟨hb, h2n, h2n1, ?_, ?_, nt, hts⟩
  · rw [tr_bv32_setWidth64]; dsimp only [watchOff]; rw [List.getElem?_eq_getElem h2n]; rfl
  · rw [tr_bv32_setWidth64]; dsimp only [watchSize]; rw [List.getElem?_eq_getElem h2n1]; rfl
end Kit

public abbrev trLitBfsBinExpr (V : Ty → Type) (L : List Ty → Type)
    (Js : Tup L [[.bool, .bool, i64]]) (Js_4 : Tup L [[i64]])
    (p : Tup V [i64, i32, .bool]) (ld ld_4 : V i64) (p_15 : Tup V [i64])
    (p_30 : Tup V [.bool, i64, i64]) (p_43 : Tup V [i32])
    (p_65 : Tup V [.bool, i64, i64, .bool]) (p_71 : Tup V [i32])
    (p_91 : Tup V [i64]) (ld_15 : V i32) :
    Expr V L [.bool] :=
  Expr.group (fun (_Js_5 : Tup L [[]]) =>
    Blocks.cons (fun (_p_98 : Tup V []) => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_91.fst, Arg.imm 1, ()) }
    fun p_99 => Expr.let_
    { sig := [i32, i32],
      code := OpCode.and i32,
      args := (Arg.var ld_15, Arg.imm 2147483647, ()) }
    fun p_100 => Expr.let_
    { sig := [i32, i32],
      code := OpCode.cmp CmpOp.eq i32 .bool rfl,
      args := (Arg.var p_100.fst, Arg.var p_43.fst, ()) }
    fun p_101 => Expr.jnz (Arg.var p_101.fst) (Expr.jump Js.fst (Arg.var p_65.fst,
    Arg.imm true, Arg.var p_99.fst, ())) (Expr.group (fun (_Js : Tup L [[.bool]]) =>
    Blocks.cons (fun (_p : Tup V [.bool]) => Expr.jump Js_4.fst (Arg.var p_99.fst, ()))
    Blocks.nil) fun (Js_6 : Tup L [[.bool]]) => Expr.let_
    { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_100.fst, ()) } fun p_102 =>
    Expr.let_
    { sig := [i64, i64],
      code := OpCode.cmp CmpOp.ult i64 .bool rfl,
      args := (Arg.var p_102.fst, Arg.var p_15.fst, ()) }
    fun p_103 => Expr.jnz (Arg.var p_103.fst) (Expr.let_
    { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_100.fst, ()) } fun p_104 =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ld, Arg.var p_104.fst, ()) }
    fun p_105 => Expr.load i8 (Arg.var p_105.fst) fun ld_16 => Expr.let_
    { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) } fun p_106 => Expr.let_
    { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var ld_16, ()) } fun p_107 =>
    Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var p_106.fst, ()) } fun
    p_108 => Expr.let_
    { sig := [i32, i32],
      code := OpCode.cmp CmpOp.slt i32 .bool rfl,
      args := (Arg.var p_107.fst, Arg.var p_108.fst, ()) }
    fun p_109 => Expr.jnz (Arg.var p_109.fst) (Expr.jump Js.fst (Arg.imm true,
    Arg.var p_65.snd.snd.snd.fst, Arg.var p_99.fst, ())) (Expr.group (fun (_Js : Tup L [[]]) =>
    Blocks.cons (fun (_p : Tup V []) => Expr.jump Js_6.fst (Arg.var p_65.fst, ())) Blocks.nil)
    fun (Js : Tup L [[]]) => Expr.let_
    { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_100.fst, ()) } fun p_110 =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ld, Arg.var p_110.fst, ()) }
    fun p_111 => Expr.load i8 (Arg.var p_111.fst) fun ld_17 => Expr.let_
    { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) } fun p_112 => Expr.let_
    { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var ld_17, ()) } fun p_113 =>
    Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var p_112.fst, ()) } fun
    p_114 => Expr.let_
    { sig := [i32, i32],
      code := OpCode.cmp CmpOp.eq i32 .bool rfl,
      args := (Arg.var p_113.fst, Arg.var p_114.fst, ()) }
    fun p_115 => Expr.jnz (Arg.var p_115.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.imm 144, ()) } fun
    p_116 => Expr.load i64 (Arg.var p_116.fst) fun ld_18 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.imm 768, ()) } fun
    p_117 => Expr.load i64 (Arg.var p_117.fst) fun ld_19 => Expr.let_
    { sig := [i64, i64],
      code := OpCode.cmp CmpOp.ult i64 .bool rfl,
      args := (Arg.var ld_18, Arg.var ld_19, ()) }
    fun p_118 => Expr.jnz (Arg.var p_118.fst) (Expr.let_
    { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_100.fst, ()) } fun p_119 =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ld, Arg.var p_119.fst, ()) }
    fun p_120 => Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 1, ()) }
    fun p_121 => Expr.store (Arg.var p_121.fst) (Arg.var p_120.fst) (Expr.let_
    { sig := [i32, i32], code := OpCode.xor i32, args := (Arg.var p_100.fst, Arg.imm 1, ()) } fun
    p_122 => Expr.let_
    { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_122.fst, ()) } fun p_123 =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ld, Arg.var p_123.fst, ()) }
    fun p_124 => Expr.let_ { sig := [i32], code := OpCode.neg i32, args := (Arg.imm 1, ()) } fun
    p_125 => Expr.let_
    { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.var p_125.fst, ()) } fun p_126 =>
    Expr.store (Arg.var p_126.fst) (Arg.var p_124.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.imm 144, ()) } fun
    p_127 => Expr.load i64 (Arg.var p_127.fst) fun ld_20 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var ld_20, Arg.imm 4, ()) } fun
    p_128 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ld_4, Arg.var p_128.fst, ()) }
    fun p_129 => Expr.store (Arg.var p_100.fst) (Arg.var p_129.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.imm 144, ()) } fun
    p_130 => Expr.load i64 (Arg.var p_130.fst) fun ld_21 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ld_21, Arg.imm 1, ()) } fun
    p_131 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.imm 144, ()) } fun
    p => Expr.store (Arg.var p_131.fst) (Arg.var p.fst) (Expr.jump Js.fst ()))))) (Expr.jump
    Js.fst ())) (Expr.jump Js.fst ()))) (Expr.jump Js_6.fst (Arg.var p_65.fst, ()))))
    Blocks.nil) fun (Js : Tup L [[]]) => Expr.let_
    { sig := [i32, i32],
      code := OpCode.cmp CmpOp.eq i32 .bool rfl,
      args := (Arg.var p_71.fst, Arg.var p.snd.fst, ()) }
    fun p => Expr.jnz (Arg.var p.fst) (Expr.let_
    { sig := [i64, i64],
      code := OpCode.cmp CmpOp.eq i64 .bool rfl,
      args := (Arg.var p_91.fst, Arg.var p_30.snd.snd.fst, ()) }
    fun p => Expr.jnz (Arg.var p.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_91.fst, Arg.imm 1, ()) }
    fun p => Expr.jump Js_4.fst (Arg.var p.fst, ())) (Expr.jump Js.fst ()))
    (Expr.jump Js.fst ())

/-- BFS watch-scan step subexpression of `kissat_transitive_reduce_literal_body`. -/
public abbrev trLitBfsExpr (V : Ty → Type) (L : List Ty → Type)
    (Js_3 : Tup L [[.bool, i64, i64, .bool]]) (Js : Tup L [[]])
    (p : Tup V [i64, i32, .bool]) (ld ld_2 ld_3 ld_4 : V i64)
    (p_15 : Tup V [i64]) (p_30 : Tup V [.bool, i64, i64])
    (p_43 : Tup V [i32]) (p_65 : Tup V [.bool, i64, i64, .bool]) :
    Expr V L [.bool] :=
  Expr.jnz (Arg.var p_65.snd.snd.snd.fst) (Expr.jump Js.fst ()) (Expr.jnz (Arg.var p_65.fst)
    (Expr.jump Js.fst ()) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.imm 144, ()) } fun
    p_66 => Expr.load i64 (Arg.var p_66.fst) fun ld_11 => Expr.let_
    { sig := [i64, i64],
      code := OpCode.cmp CmpOp.ult i64 .bool rfl,
      args := (Arg.var p_65.snd.snd.fst, Arg.var ld_11, ()) }
    fun p_67 => Expr.jnz (Arg.var p_67.fst) (Expr.let_
    { sig := [i64, i64],
      code := OpCode.mul i64,
      args := (Arg.var p_65.snd.snd.fst, Arg.imm 4, ()) }
    fun p_68 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ld_4, Arg.var p_68.fst, ()) }
    fun p_69 => Expr.load i32 (Arg.var p_69.fst) fun ld_12 => Expr.let_
    { sig := [i64, i64],
      code := OpCode.add i64,
      args := (Arg.var p_65.snd.snd.fst, Arg.imm 1, ()) }
    fun p_70 => Expr.let_
    { sig := [i32, i32], code := OpCode.xor i32, args := (Arg.var ld_12, Arg.imm 1, ()) } fun
    p_71 => Expr.let_
    { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_71.fst, ()) } fun p_72 =>
    Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun p_73 =>
    Expr.let_
    { sig := [i64, i64],
      code := OpCode.shl i64,
      args := (Arg.var p_72.fst, Arg.var p_73.fst, ()) }
    fun p_74 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_74.fst, Arg.imm 4, ()) } fun
    p_75 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ld_2, Arg.var p_75.fst, ()) }
    fun p_76 => Expr.load i32 (Arg.var p_76.fst) fun ld_13 => Expr.let_
    { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld_13, ()) } fun p_77 =>
    Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_71.fst, ()) } fun
    p_78 => Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun
    p_79 => Expr.let_
    { sig := [i64, i64],
      code := OpCode.shl i64,
      args := (Arg.var p_78.fst, Arg.var p_79.fst, ()) }
    fun p_80 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_80.fst, Arg.imm 1, ()) } fun
    p_81 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_81.fst, Arg.imm 4, ()) } fun
    p_82 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ld_2, Arg.var p_82.fst, ()) }
    fun p_83 => Expr.load i32 (Arg.var p_83.fst) fun ld_14 => Expr.let_
    { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld_14, ()) } fun p_84 =>
    Expr.let_
    { sig := [i64, i64],
      code := OpCode.add i64,
      args := (Arg.var p_77.fst, Arg.var p_84.fst, ()) }
    fun p_85 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_65.snd.fst, Arg.imm 1, ()) }
    fun p_86 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_84.fst, Arg.imm 31, ()) } fun
    p_87 => Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 5, ()) } fun
    p_88 => Expr.let_
    { sig := [i64, i64],
      code := OpCode.lshr i64,
      args := (Arg.var p_87.fst, Arg.var p_88.fst, ()) }
    fun p_89 => Expr.let_
    { sig := [i64, i64],
      code := OpCode.add i64,
      args := (Arg.var p_86.fst, Arg.var p_89.fst, ()) }
    fun p_90 => Expr.group (fun (_Js : Tup L [[.bool, .bool, i64]]) => Blocks.cons
    (fun (p : Tup V [.bool, .bool, i64]) => Expr.jump Js_3.fst (Arg.var p.fst, Arg.var p_90.fst,
    Arg.var p_70.fst, Arg.var p.snd.fst, ())) Blocks.nil) fun (Js : Tup L
    [[.bool, .bool, i64]]) => Expr.group (fun (Js_4 : Tup L [[i64]]) =>
    Blocks.cons (fun (p_91 : Tup V [i64]) => Expr.let_
    { sig := [i64, i64],
      code := OpCode.cmp CmpOp.ult i64 .bool rfl,
      args := (Arg.var p_91.fst, Arg.var p_85.fst, ()) }
    fun p_92 => Expr.jnz (Arg.var p_92.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_91.fst, Arg.imm 4, ()) }
    fun p_93 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ld_3, Arg.var p_93.fst, ()) }
    fun p_94 => Expr.load i32 (Arg.var p_94.fst) fun ld_15 => Expr.let_
    { sig := [i32, i32],
      code := OpCode.cmp CmpOp.eq i32 .bool rfl,
      args := (Arg.var ld_15, Arg.imm 4294967295, ()) }
    fun p_95 => Expr.jnz (Arg.var p_95.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_91.fst, Arg.imm 1, ()) }
    fun p => Expr.jump Js_4.fst (Arg.var p.fst, ())) (Expr.let_
    { sig := [i32, i32],
      code := OpCode.and i32,
      args := (Arg.var ld_15, Arg.imm 2147483648, ()) }
    fun p_96 => Expr.let_
    { sig := [i32, i32],
      code := OpCode.cmp CmpOp.eq i32 .bool rfl,
      args := (Arg.var p_96.fst, Arg.imm 0, ()) }
    fun p_97 => Expr.jnz (Arg.var p_97.fst) (Expr.jnz (Arg.var p.snd.snd.fst) (Expr.jump Js.fst
    (Arg.var p_65.fst, Arg.var p_65.snd.snd.snd.fst, Arg.var p_91.fst, ())) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_91.fst, Arg.imm 2, ()) }
    fun p => Expr.jump Js_4.fst (Arg.var p.fst, ()))) (trLitBfsBinExpr V L Js Js_4 p ld ld_4 p_15
    p_30 p_43 p_65 p_71 p_91 ld_15))) (Expr.jump Js.fst (Arg.var p_65.fst,
    Arg.var p_65.snd.snd.snd.fst, Arg.var p_91.fst, ()))) Blocks.nil) fun (Js : Tup L [[i64]])
    => Expr.jump Js.fst (Arg.var p_77.fst, ())) (Expr.jump Js.fst ())))

/-! ## 1. Binary Watch Entry Step (`tr_lit_bfs_bin_wp`) & Queue Step (`tr_lit_bfs_wp`) -/

private theorem tr_lit_bfs_bin_wp {Γ : Env} {hp : BitVec 64}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h_l h_b h_w : FullHdr}
    {vs0 vs_l vs_b vs_w : ArrVals} {src nql ww : BitVec 32} {stop_early : Bool}
    {off end_v saved woff wend nt_w : Nat}
    {B : Cont [.bool, .bool, i64]} {L : Cont [i64]}
    {p_15_v : Val i64} {p_30 : Tup Val [.bool, i64, i64]} {p_43 : Tup Val [i32]}
    {fail_b hit_b : Bool} {ticks_b qhead_b wp : Val i64}
    {R_ctx R : Mem 64 → Prop} {Q : Post [.bool]} {X : XPost} {mw : Mem 64}
    (hw0 : CoreWitnessInv F0 F_cur h0 vs0) (hcl0 : h0.cur_level = 0#64)
    (hb_l : TransOuterBase F0 F_cur h0 vs0 src.toNat off end_v h_l vs_l)
    (hp15 : p_15_v.toNat = 2 * h0.cur_vars.toNat)
    (hu_b : TransUnrollInv F0 F_cur h0 vs0 h_l vs_l src.toNat saved h_b vs_b)
    (hw_bnd : wend ≤ h_b.wcap.toNat)
    (hfail_b : fail_b = true → (cnfOfClauses F_cur).EntailsClause (cnfClause [src.toNat]))
    (h_src_ql : (cnfOfClauses F_cur).EntailsClause (cnfClause [src.toNat, nql.toNat ^^^ 1]))
    (hwp_ge : woff ≤ wp.toNat) (hwp_lt : wp.toNat < wend)
    (hu_w : TransUnrollInv F0 F_cur h0 vs0 h_l vs_l src.toNat saved h_w vs_w)
    (hte_w : saved < h_w.trail_end.toNat) (hte_mono : h_b.trail_end.toNat ≤ h_w.trail_end.toNat)
    (h_ot_lt : (ww &&& 0x7FFFFFFF#32).toNat < 2 * h_w.cur_vars.toNat)
    (h_nql_ot : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [nql.toNat, (ww &&& 0x7FFFFFFF#32).toNat]))
    (hts_bin : TombWatchSliceOk F_cur h_w.cur_vars.toNat h_w.arena_len.toNat vs_w.arena
      vs_w.watch_stk nql.toNat (wp.toNat + 1) (wend - wp.toNat - 1) nt_w)
    (hm_w : LitMem hp h_w vs_w R_ctx R mw)
    (hB : ∀ (bst : Bool × Bool × BitVec 64 × FullHdr × ArrVals) (m'' : Mem 64),
      (match bst with
        | (fb', _, _, h_w, vs_w) =>
          TransUnrollInv F0 F_cur h0 vs0 h_l vs_l src.toNat saved h_w vs_w ∧
          saved < h_w.trail_end.toNat ∧ h_b.trail_end.toNat ≤ h_w.trail_end.toNat ∧
          (fb' = true → (cnfOfClauses F_cur).EntailsClause (cnfClause [src.toNat])) ∧
          LitMem hp h_w vs_w R_ctx R m'') →
      B (match bst with | (fb', hb', wp', _, _) => (fb', hb', wp', ())) m'')
    (hL : ∀ (st' : BitVec 64 × Nat × FullHdr × ArrVals) (m'' : Mem 64),
      wend - st'.1.toNat < wend - wp.toNat →
      (match st' with
        | (wp, nt_w, h_w, vs_w) =>
          woff ≤ wp.toNat ∧ wp.toNat ≤ wend ∧
          TransUnrollInv F0 F_cur h0 vs0 h_l vs_l src.toNat saved h_w vs_w ∧
          saved < h_w.trail_end.toNat ∧ h_b.trail_end.toNat ≤ h_w.trail_end.toNat ∧
          TombWatchSliceOk F_cur h_w.cur_vars.toNat h_w.arena_len.toNat vs_w.arena
            vs_w.watch_stk nql.toNat wp.toNat (wend - wp.toNat) nt_w ∧
          LitMem hp h_w vs_w R_ctx R m'') →
      L (st'.1, ()) m'') :
    T.wp Γ Q X (trLitBfsBinExpr Val Cont (B, ()) (L, ()) (hp, src, stop_early, ())
      h_l.values h_l.trail (p_15_v, ()) p_30 p_43 (fail_b, ticks_b, qhead_b, hit_b, ())
      (nql, ()) (wp, ()) ww) mw := by
  have hcv_w : h_w.cur_vars = h_l.cur_vars := by rw [hu_w.hdr_eq]; rfl
  have hmv_w : h_w.max_vars = h_l.max_vars := by rw [hu_w.hdr_eq]; rfl
  have hval_b : h_l.values = h_w.values := by rw [hu_w.hdr_eq]; rfl
  have htrl_b : h_l.trail = h_w.trail := by rw [hu_w.hdr_eq]; rfl
  have hwp1 : (wp + 1#64).toNat = wp.toNat + 1 :=
    tr_bv64_add1 (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.succ_le_of_lt hwp_lt) hw_bnd)
      (bfs_db2_lt_u64 hu_b.bounds.wcap_lt))
  have hts_bin' : TombWatchSliceOk F_cur h_w.cur_vars.toNat h_w.arena_len.toNat vs_w.arena
      vs_w.watch_stk nql.toNat (wp.toNat + 1) (wend - (wp.toNat + 1)) nt_w :=
    Nat.sub_sub wend wp.toNat 1 ▸ hts_bin
  have hwp1_ge : woff ≤ (wp + 1#64).toNat := hwp1.symm ▸ Nat.le_trans hwp_ge (Nat.le_succ _)
  have hwp1_le : (wp + 1#64).toNat ≤ wend := hwp1.symm ▸ Nat.succ_le_of_lt hwp_lt
  have hwp1_dec : wend - (wp + 1#64).toNat < wend - wp.toNat := hwp1.symm ▸ bfs_sub_succ hwp_lt
  refine wp_join0 (fun mk => mk = mw) ?_ ?_
  · intro _ mk rfl; rw [Blocks.get_here]
    let other := ww &&& 0x7FFFFFFF#32
    have hot_lt_w : other.toNat < 2 * h_l.cur_vars.toNat := hcv_w ▸ h_ot_lt
    have hvl_w : vs_w.values.length = 2 * h_w.max_vars.toNat := hu_w.lens .values (by decide)
    have hot_vlen : other.toNat < vs_w.values.length :=
      hvl_w.symm ▸ Nat.lt_of_lt_of_le h_ot_lt (Nat.mul_le_mul_left 2 hu_w.bounds.cur_vars_le)
    have hot1_vlen : (other ^^^ 1#32).toNat < vs_w.values.length := by
      rw [tr_bv32_xor1, hvl_w]
      exact Nat.lt_of_lt_of_le (bfs_xor1_lt h_ot_lt)
        (Nat.mul_le_mul_left 2 hu_w.bounds.cur_vars_le)
    have htrl_w : vs_w.trail.length = h_l.max_vars.toNat := hmv_w ▸ hu_w.lens .trail (by decide)
    have h_nql_ql : (cnfOfClauses F_cur).EntailsClause
        (cnfClause [(nql.toNat ^^^ 1) ^^^ 1, other.toNat]) := by
      rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]; exact h_nql_ot
    refine head_wp_add rfl rfl <| head_wp_and rfl rfl <|
      bfs_jnz_eq (va := other) (vb := p_43.1) rfl rfl
        (fun _ => head_wp_jump rfl rfl (hB (fail_b, true, wp + 1#64, h_w, vs_w) mk
          ⟨hu_w, hte_w, hte_mono, hfail_b, hm_w⟩)) (fun _ => ?_)
    refine wp_join_state1 (t := .bool) (α := Bool × FullHdr × ArrVals) (fun (fb'', _, _) => fb'')
      (fun (fb'', h_p, vs_p) mk =>
        TransUnrollInv F0 F_cur h0 vs0 h_l vs_l src.toNat saved h_p vs_p ∧
        saved < h_p.trail_end.toNat ∧ h_b.trail_end.toNat ≤ h_p.trail_end.toNat ∧
        (fb'' = true → (cnfOfClauses F_cur).EntailsClause (cnfClause [src.toNat])) ∧
        TombWatchSliceOk F_cur h_p.cur_vars.toNat h_p.arena_len.toNat vs_p.arena
          vs_p.watch_stk nql.toNat (wp.toNat + 1) (wend - (wp.toNat + 1)) nt_w ∧
        LitMem hp h_p vs_p R_ctx R mk) ?_ ?_
    · intro _ ⟨_, h_p, vs_p⟩ m' ⟨hu_p, hte_p, hte_mp, _, hts_p, hm_p⟩
      rw [Blocks.get_here]
      exact head_wp_jump rfl rfl (hL (wp + 1#64, nt_w, h_p, vs_p) m' hwp1_dec
        ⟨hwp1_ge, hwp1_le, hu_p, hte_p, hte_mp, hwp1.symm ▸ hts_p, hm_p⟩)
    · intro Jbl hJbl
      refine head_wp_zext (va := other) rfl (by decide) <|
        bfs_jnz_ult (va := other.setWidth 64) (vb := p_15_v) rfl rfl (fun _ => ?_) (fun hge =>
          absurd (tr_bv32_setWidth64 other ▸ hp15.symm ▸ hb_l.cur_vars_eq ▸ hot_lt_w)
            (Nat.not_lt.mpr hge))
      refine bfs_ld_val_s32 hval_b hot_vlen hm_w <|
        head_wp_cmp_slt (va := (vs_w.values[other.toNat]'hot_vlen).signExtend 32) (vb := 0#32)
          rfl rfl <| head_wp_jnz rfl
        (fun hslt => head_wp_jump rfl rfl (hB (true, hit_b, wp + 1#64, h_w, vs_w) mk
          ⟨hu_w, hte_w, hte_mono, fun _ =>
            tr_lit_bfs_falsified hw0 hb_l.values_eq hb_l.cur_vars_eq hcl0 hu_w
              hot_lt_w hot_vlen hslt h_src_ql h_nql_ql, hm_w⟩)) (fun _ => ?_)
      refine wp_join_state0 (α := FullHdr × ArrVals) (fun (h_p, vs_p) mp =>
        TransUnrollInv F0 F_cur h0 vs0 h_l vs_l src.toNat saved h_p vs_p ∧
        saved < h_p.trail_end.toNat ∧ h_b.trail_end.toNat ≤ h_p.trail_end.toNat ∧
        TombWatchSliceOk F_cur h_p.cur_vars.toNat h_p.arena_len.toNat vs_p.arena
          vs_p.watch_stk nql.toNat (wp.toNat + 1) (wend - (wp.toNat + 1)) nt_w ∧
        LitMem hp h_p vs_p R_ctx R mp) ?_ ?_
      · intro _ ⟨h_p, vs_p⟩ mp ⟨hu_p, hte_p, hte_mp, hts_p, hm_p⟩
        rw [Blocks.get_here]
        exact head_wp_jump rfl rfl (hJbl (fail_b, h_p, vs_p) mp
          ⟨hu_p, hte_p, hte_mp, hfail_b, hts_p, hm_p⟩)
      · intro Jp hJp
        have hJp_noop : Jp () mk := hJp (h_w, vs_w) mk ⟨hu_w, hte_w, hte_mono, hts_bin', hm_w⟩
        refine bfs_ld_val_s32 hval_b hot_vlen hm_w <|
          bfs_jnz_eq (va := (vs_w.values[other.toNat]'hot_vlen).signExtend 32) (vb := 0#32) rfl rfl
            (fun h_sext => ?_) (fun _ => head_wp_jump rfl rfl hJp_noop)
        refine bfs_ld_hdr (by decide) h_w.slice_trail_end hm_w <|
          bfs_ld_hdr (by decide) h_w.slice_max_vars hm_w <|
          bfs_jnz_ult (va := h_w.trail_end) (vb := h_w.max_vars) rfl rfl (fun _ => ?_)
            (fun _ => head_wp_jump rfl rfl hJp_noop)
        have hdom_o := hu_w.vals_domain hw0 hb_l.values_eq hb_l.cur_vars_eq hot_lt_w
        have hg_o : vs_w.values[other.toNat]?.getD 0#8 = vs_w.values[other.toNat]'hot_vlen := by
          rw [List.getElem?_eq_getElem hot_vlen]; rfl
        have hot_z := hg_o.trans (tr_vals_zero_of_domain (hg_o ▸ hdom_o) rfl h_sext)
        obtain ⟨hte_lt_w, hpush⟩ := hu_w.push hw0 hb_l.values_eq hb_l.trail_end_eq
          hb_l.trail_pref hb_l.cur_vars_eq hot_lt_w hot_z (entails_pair_trans h_src_ql h_nql_ql)
        have hte_trl : h_w.trail_end.toNat < vs_w.trail.length :=
          htrl_w.symm ▸ Nat.lt_of_lt_of_le hte_lt_w hb_l.bounds.cur_vars_le
        have hpush_te : (h_w.trail_end + 1#64).toNat = h_w.trail_end.toNat + 1 :=
          tr_bv64_add1 (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.succ_le_of_lt hte_lt_w)
            hb_l.bounds.cur_vars_le) (bfs_db2_lt_u64 hb_l.bounds.max_vars_lt))
        refine head_wp_zext (va := other) rfl (by decide) <|
          head_wp_add (va := h_l.values) (vb := other.setWidth 64) rfl rfl <|
          head_wp_trunc (va := 1#32) rfl (by decide) <|
          bfs_st_vals hval_b hot_vlen hm_w fun m1 hm1 =>
          head_wp_xor (va := other) (vb := 1#32) rfl rfl <|
          head_wp_zext (va := other ^^^ 1#32) rfl (by decide) <|
          head_wp_add (va := h_l.values) (vb := (other ^^^ 1#32).setWidth 64) rfl rfl <|
          head_wp_neg (va := 1#32) rfl <| head_wp_trunc (va := -1#32) rfl (by decide) <|
          bfs_st_vals hval_b (List.length_set.symm ▸ hot1_vlen) hm1 fun m2 hm2 =>
          bfs_ld_hdr (by decide) h_w.slice_trail_end hm2 <|
          bfs_st_trail htrl_b rfl (by exact hte_trl) hm2 fun m3 hm3 =>
          bfs_ld_hdr (by decide) h_w.slice_trail_end hm3 <|
          head_wp_add (va := h_w.trail_end) (vb := 1#64) rfl rfl <|
          bfs_st_hdr (by decide) h_w.slice_trail_end (h_w.set_trail_end_toBytes _) rfl hm3
            fun m4 hm4 => head_wp_jump rfl rfl ?_
        have hvs_eq :
            ((vs_w.set .values (vs_w.values.set other.toNat 1#8)).set .values
              ((vs_w.values.set other.toNat 1#8).set (other ^^^ 1#32).toNat 0xFF#8)).set .trail
              (vs_w.trail.set h_w.trail_end.toNat other) =
            (vs_w.set .values ((vs_w.values.set other.toNat 1#8).set
              (other.toNat ^^^ 1) 0xFF#8)).set .trail
              (vs_w.trail.set h_w.trail_end.toNat (BitVec.ofNat 32 other.toNat)) := by
          rw [tr_bv32_xor1, tr_bv32_ofNat_toNat]; congr 1
        exact hJp (h_w.set_trail_end (h_w.trail_end + 1#64), _) m4
          ⟨hpush, Nat.lt_trans hte_w (hpush_te.symm ▸ Nat.lt_succ_self _),
            Nat.le_trans hte_mono (hpush_te.symm ▸ Nat.le_succ _), hts_bin', hvs_eq ▸ hm4⟩
  · intro Jsk hJsk
    exact bfs_jnz_eq (va := nql) (vb := src) rfl rfl
      (fun _ => bfs_jnz_eq (va := wp) (vb := p_30.2.2.1) rfl rfl
        (fun _ => head_wp_add rfl rfl <| head_wp_jump rfl rfl (hL (wp + 1#64, nt_w, h_w, vs_w) mw
          hwp1_dec ⟨hwp1_ge, hwp1_le, hu_w, hte_w, hte_mono, hwp1.symm ▸ hts_bin', hm_w⟩))
        (fun _ => head_wp_jump rfl rfl (hJsk mw rfl)))
      (fun _ => head_wp_jump rfl rfl (hJsk mw rfl))

/-- FrameCalc WP lemma for `trLitBfsExpr` (one queue iteration scanning negated binary watches). -/
public theorem tr_lit_bfs_wp {Γ : Env} {hp : BitVec 64}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h_l h_b : FullHdr}
    {vs0 vs_l vs_b : ArrVals} {src : BitVec 32} {stop_early : Bool}
    {off p_v end_v red saved : Nat}
    {Jbfs : Cont [.bool, i64, i64, .bool]} {Jex : Cont []}
    {p_15_v : Val i64} {p_30 : Tup Val [.bool, i64, i64]} {p_43 : Tup Val [i32]}
    {fail_b hit_b : Bool} {ticks_b qhead_b : Val i64}
    {R_ctx R : Mem 64 → Prop} {Q : Post [.bool]} {X : XPost} {m_b : Mem 64}
    (hw0 : CoreWitnessInv F0 F_cur h0 vs0) (hcl0 : h0.cur_level = 0#64)
    (_hsrc_lt : src.toNat < 2 * h0.cur_vars.toNat)
    (hto_l : TransOuterInv F0 F_cur h0 vs0 src.toNat off p_v end_v red h_l vs_l)
    (hp15 : p_15_v.toNat = 2 * h0.cur_vars.toNat)
    (hu_b : TransUnrollInv F0 F_cur h0 vs0 h_l vs_l src.toNat saved h_b vs_b)
    (hqh_ge : saved ≤ qhead_b.toNat) (_hqh_le : qhead_b.toNat ≤ h_b.trail_end.toNat)
    (hte_gt : saved < h_b.trail_end.toNat)
    (hfail_b : fail_b = true → (cnfOfClauses F_cur).EntailsClause (cnfClause [src.toNat]))
    (hm_b : LitMem hp h_b vs_b R_ctx R m_b)
    (hJex : ∀ u m, LitMem hp h_b vs_b R_ctx R m → Jex u m)
    (hJbfs : ∀ fb tb qhb hb m,
      h_l.cur_vars.toNat - qhb.toNat < h_l.cur_vars.toNat - qhead_b.toNat →
      (∃ h' vs', TransUnrollInv F0 F_cur h0 vs0 h_l vs_l src.toNat saved h' vs' ∧
        saved ≤ qhb.toNat ∧ qhb.toNat ≤ h'.trail_end.toNat ∧
        saved < h'.trail_end.toNat ∧
        (fb = true → (cnfOfClauses F_cur).EntailsClause (cnfClause [src.toNat])) ∧
        LitMem hp h' vs' R_ctx R m) →
      Jbfs (fb, tb, qhb, hb, ()) m) :
    wp Γ Q X (trLitBfsExpr Val Cont (Jbfs, ()) (Jex, ()) (hp, src, stop_early, ())
      h_l.values h_l.watch_vec h_l.watch_stk h_l.trail (p_15_v, ()) p_30 p_43
      (fail_b, ticks_b, qhead_b, hit_b, ())) m_b := by
  have hb_l := hto_l.base
  have hcv_b : h_b.cur_vars = h_l.cur_vars := by rw [hu_b.hdr_eq]; rfl
  have htrl_eq : h_l.trail = h_b.trail := by rw [hu_b.hdr_eq]; rfl
  have hwv_eq : h_l.watch_vec = h_b.watch_vec := by rw [hu_b.hdr_eq]; rfl
  refine head_wp_jnz rfl (fun _ => head_wp_jump rfl rfl (hJex () m_b hm_b)) fun _ =>
    head_wp_jnz rfl (fun _ => head_wp_jump rfl rfl (hJex () m_b hm_b)) fun _ =>
    bfs_ld_hdr (by decide) h_b.slice_trail_end hm_b <|
    bfs_jnz_ult (va := qhead_b) (vb := h_b.trail_end) rfl rfl (fun hqh_lt => ?_)
      (fun _ => head_wp_jump rfl rfl (hJex () m_b hm_b))
  have hqh_trl : qhead_b.toNat < vs_b.trail.length :=
    (hu_b.lens .trail (by decide)).symm ▸ Nat.lt_of_lt_of_le hqh_lt
      (Nat.le_trans hu_b.bounds.trail_end_le hu_b.bounds.cur_vars_le)
  obtain ⟨ql, hql_get, hql_lt, _, _, _, h_src_ql⟩ := hu_b.bfs_trl_inv qhead_b.toNat hqh_ge hqh_lt
  have hql_eq : vs_b.trail[qhead_b.toNat]'hqh_trl = ql :=
    Option.some.inj ((List.getElem?_eq_getElem hqh_trl).symm.trans hql_get)
  let nql := ql ^^^ 1#32
  have hnql_lt : nql.toNat < 2 * h_b.cur_vars.toNat := by
    rw [hcv_b, show nql = ql ^^^ 1#32 from rfl, tr_bv32_xor1]; exact bfs_xor1_lt hql_lt
  obtain ⟨hwend_le, h2n_len, h2n1_len, hwoff_nat, hwsz_nat, nt0, hts0⟩ :=
    tr_lit_bfs_watch_end hto_l hu_b hnql_lt
  let woff := watchOff vs_b.watch_vec nql.toNat; let wsz := watchSize vs_b.watch_vec nql.toNat
  let wend := woff + wsz
  have hw_bnd : wend ≤ h_b.wcap.toNat := Nat.le_trans hwend_le hu_b.bounds.wlen_le
  have hw_u64 : wend < 2 ^ 64 := Nat.lt_of_le_of_lt hw_bnd (bfs_db2_lt_u64 hu_b.bounds.wcap_lt)
  have hwend_bv :
      (BitVec.setWidth 64 (vs_b.watch_vec[2 * nql.toNat]'h2n_len) +
        BitVec.setWidth 64 (vs_b.watch_vec[2 * nql.toNat + 1]'h2n1_len)).toNat = wend :=
    (bfs_add64_of_lt (hwoff_nat.symm ▸ hwsz_nat.symm ▸ hw_u64)).trans (by rw [hwoff_nat, hwsz_nat])
  have hqh_cv : qhead_b.toNat < h_l.cur_vars.toNat :=
    hcv_b ▸ Nat.lt_of_lt_of_le hqh_lt hu_b.bounds.trail_end_le
  have hqh1_eq : (qhead_b + 1#64).toNat = qhead_b.toNat + 1 :=
    tr_bv64_add1 (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.succ_le_of_lt hqh_cv)
      hb_l.bounds.cur_vars_le) (bfs_db2_lt_u64 hb_l.bounds.max_vars_lt))
  refine bfs_ld32 rfl (htrl_eq ▸ bfs_load_l3 hm_b fun h1 => bfs_load_l h1 fun h2 =>
      bfs_load_l h2 fun h3 => bfs_arr_r (by decide) hqh_trl h3) <|
    head_wp_add rfl rfl <|
    head_wp_xor (va := vs_b.trail[qhead_b.toNat]'hqh_trl) (vb := 1#32) rfl rfl <| ?_
  rw [hql_eq]; change wp Γ Q X _ m_b
  refine head_wp_zext (va := nql) rfl (by decide) <| head_wp_sext rfl (by decide) <|
    head_wp_shl_imm (va := nql.setWidth 64) rfl rfl <|
    bfs_ld32 (base := h_l.watch_vec) (bfs_shl1_u32 nql) (by
      rw [hwv_eq]; exact bfs_load_l3 hm_b fun h1 => bfs_load_l h1 fun h2 =>
        bfs_arr_r (by decide) h2n_len h2) <| head_wp_zext rfl (by decide) <|
    head_wp_zext (va := nql) rfl (by decide) <| head_wp_sext rfl (by decide) <|
    head_wp_shl_imm (va := nql.setWidth 64) rfl rfl <| head_wp_add rfl rfl <|
    bfs_ld32 (base := h_l.watch_vec) (bfs_shl1_add1_u32 nql) (by
      rw [hwv_eq]; exact bfs_load_l3 hm_b fun h1 => bfs_load_l h1 fun h2 =>
        bfs_arr_r (by decide) h2n1_len h2) <| head_wp_zext rfl (by decide) <|
    head_wp_add rfl rfl <| head_wp_add rfl rfl <| head_wp_add rfl rfl <|
    head_wp_sext rfl (by decide) <| head_wp_lshr_imm rfl rfl <| head_wp_add rfl rfl ?_
  refine wp_while_break_state
    (α := BitVec 64 × Nat × FullHdr × ArrVals) (β := Bool × Bool × BitVec 64 × FullHdr × ArrVals)
    (fun (fb', hb', wp', _, _) => (fb', hb', wp', ()))
    (fun (fb', _, _, h_w, vs_w) mw =>
      TransUnrollInv F0 F_cur h0 vs0 h_l vs_l src.toNat saved h_w vs_w ∧
      saved < h_w.trail_end.toNat ∧ h_b.trail_end.toNat ≤ h_w.trail_end.toNat ∧
      (fb' = true → (cnfOfClauses F_cur).EntailsClause (cnfClause [src.toNat])) ∧
      LitMem hp h_w vs_w R_ctx R mw)
    (fun (wp, _, _, _) => (wp, ())) (fun st => wend - st.1.toNat)
    (fun (wp, nt_w, h_w, vs_w) mw =>
      woff ≤ wp.toNat ∧ wp.toNat ≤ wend ∧
      TransUnrollInv F0 F_cur h0 vs0 h_l vs_l src.toNat saved h_w vs_w ∧
      saved < h_w.trail_end.toNat ∧ h_b.trail_end.toNat ≤ h_w.trail_end.toNat ∧
      TombWatchSliceOk F_cur h_w.cur_vars.toNat h_w.arena_len.toNat vs_w.arena
        vs_w.watch_stk nql.toNat wp.toNat (wend - wp.toNat) nt_w ∧
      LitMem hp h_w vs_w R_ctx R mw) ?_ ?_ ?_
  · rintro _ ⟨fb', hb', _, h_w, vs_w⟩ mw ⟨hu_w, hte_w, hte_mono, hf_w, hm_w⟩
    rw [Blocks.get_here]
    exact head_wp_jump rfl rfl (hJbfs fb' _ (qhead_b + 1#64) hb' mw
      (hqh1_eq.symm ▸ bfs_sub_succ hqh_cv)
      ⟨h_w, vs_w, hu_w, hqh1_eq.symm ▸ Nat.le_trans hqh_ge (Nat.le_succ _),
        hqh1_eq.symm ▸ Nat.le_trans (Nat.succ_le_of_lt hqh_lt) hte_mono, hte_w, hf_w, hm_w⟩)
  · rintro B L ⟨wp, nt_w, h_w, vs_w⟩ mw hB hL
      ⟨hwp_ge, hwp_le, hu_w, hte_w, hte_mono, hts_w, hm_w⟩
    rw [Blocks.get_here]
    have hwstk_eq : h_l.watch_stk = h_w.watch_stk := by rw [hu_w.hdr_eq]; rfl
    refine bfs_jnz_ult (va := wp) rfl rfl (fun hwp_lt' => ?_) (fun _ =>
      head_wp_jump rfl rfl (hB (fail_b, hit_b, wp, h_w, vs_w) mw
        ⟨hu_w, hte_w, hte_mono, hfail_b, hm_w⟩))
    have hwp_lt : wp.toNat < wend := hwend_bv ▸ hwp_lt'
    have hwp_wlen : wp.toNat < vs_w.watch_stk.length := by
      have hwc : h_w.wcap = h_b.wcap := by rw [hu_w.hdr_eq, hu_b.hdr_eq]; rfl
      have hwl : vs_w.watch_stk.length = h_w.wcap.toNat := hu_w.lens .watch_stk (by decide)
      rw [hwl, hwc]; exact Nat.lt_of_lt_of_le hwp_lt hw_bnd
    have hstep_ts := hts_w.inv_step (Nat.sub_pos_of_lt hwp_lt) (List.getElem?_eq_getElem hwp_wlen)
    refine bfs_ld32 rfl (hwstk_eq ▸ bfs_load_l3 hm_w fun h1 =>
        bfs_arr_r (by decide) hwp_wlen h1) <|
      bfs_jnz_eq (va := vs_w.watch_stk[wp.toNat]'hwp_wlen) (vb := 0xFFFFFFFF#32) rfl rfl
        (fun hwt => ?_) (fun hww_ne => ?_)
    · rw [hwt] at hstep_ts; simp only [tr_tomb_bin_flag, ↓reduceIte] at hstep_ts
      have hwp1 : (wp + 1#64).toNat = wp.toNat + 1 :=
        tr_bv64_add1 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hwp_lt) hw_u64)
      exact head_wp_add rfl rfl <| head_wp_jump rfl rfl (hL (wp + 1#64, nt_w - 1, h_w, vs_w) mw
        (hwp1.symm ▸ bfs_sub_succ hwp_lt)
        ⟨hwp1.symm ▸ Nat.le_trans hwp_ge (Nat.le_succ _), hwp1.symm ▸ Nat.succ_le_of_lt hwp_lt,
          hu_w, hte_w, hte_mono,
          hwp1.symm ▸ (Nat.sub_sub wend wp.toNat 1).symm ▸ hstep_ts.2, hm_w⟩)
    · refine head_wp_and (va := vs_w.watch_stk[wp.toNat]'hwp_wlen) (vb := 0x80000000#32) rfl rfl <|
        bfs_jnz_eq (va := (vs_w.watch_stk[wp.toNat]'hwp_wlen) &&& 0x80000000#32) (vb := 0#32)
          rfl rfl (fun hfl0 => head_wp_jnz rfl (fun _ => head_wp_jump rfl rfl
            (hB (fail_b, hit_b, wp, h_w, vs_w) mw ⟨hu_w, hte_w, hte_mono, hfail_b, hm_w⟩))
            fun _ => by
              simp only [hfl0, ↓reduceIte] at hstep_ts
              obtain ⟨h_len2, _, _, _, _, hts2⟩ := hstep_ts
              have hwp2_le : wp.toNat + 2 ≤ wend :=
                Nat.add_comm 2 wp.toNat ▸ Nat.add_le_of_le_sub hwp_le h_len2
              have hwp2 : (wp + 2#64).toNat = wp.toNat + 2 :=
                tr_bv64_add2 (Nat.lt_of_le_of_lt hwp2_le hw_u64)
              exact head_wp_add rfl rfl <| head_wp_jump rfl rfl
                (hL (wp + 2#64, nt_w, h_w, vs_w) mw (hwp2.symm ▸ bfs_sub_add2 hwp_lt)
                  ⟨hwp2.symm ▸ Nat.le_trans hwp_ge (Nat.le_add_right _ _), hwp2.symm ▸ hwp2_le,
                    hu_w, hte_w, hte_mono,
                    hwp2.symm ▸ (Nat.sub_sub wend wp.toNat 2).symm ▸ hts2, hm_w⟩))
          (fun hfl_bw => by
            simp only [hfl_bw, ↓reduceIte, hww_ne] at hstep_ts
            obtain ⟨h_ot_lt, h_nql_ot, hts_bin⟩ := hstep_ts
            have hsrc_ql' : (cnfOfClauses F_cur).EntailsClause
                (cnfClause [src.toNat, nql.toNat ^^^ 1]) := by
              rw [show nql = ql ^^^ 1#32 from rfl, tr_bv32_xor1, Nat.xor_assoc, Nat.xor_self,
                Nat.xor_zero]; exact h_src_ql
            exact tr_lit_bfs_bin_wp (stop_early := stop_early) (ticks_b := ticks_b)
              (qhead_b := qhead_b) hw0 hcl0 hb_l hp15 hu_b hw_bnd hfail_b hsrc_ql'
              hwp_ge hwp_lt hu_w hte_w hte_mono h_ot_lt h_nql_ot hts_bin hm_w hB hL)
  · intro _ L _ hL
    exact head_wp_jump rfl rfl (hL (BitVec.setWidth 64 (vs_b.watch_vec[2 * nql.toNat]'h2n_len),
      nt0, h_b, vs_b) m_b ⟨hwoff_nat.symm ▸ Nat.le_refl _,
      hwoff_nat.symm ▸ Nat.le_add_right woff wsz, hu_b, hte_gt, Nat.le_refl _,
      hwoff_nat.symm ▸ (Nat.add_sub_cancel_left woff wsz).symm ▸ hts0, hm_b⟩)

end LeanQbe.T.Examples.Kissat.Proofs.Transitive
