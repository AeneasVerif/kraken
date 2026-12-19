/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Walk
public import LeanQbe.T.Examples.Kissat.Proofs.Walk.PickHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Walk.PickTailHelpers
public import LeanQbe.T.Examples.Kissat.Src.Walk
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas

/-! # WP Soundness Proof for `kissat_walk_pick_literal` -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Walk

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Spec.Walk LeanQbe.T.Examples.Kissat.Src.Walk

/-! ## 0. Pure Bounds, Address, Separation & Fused `O(1)` Head-Step Kit -/

private theorem pk_z64 (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
private theorem pk_z64_eq (x : BitVec 32) : BitVec.ofNat 64 x.toNat = x.setWidth 64 :=
  BitVec.eq_of_toNat_eq <| by
    rw [BitVec.toNat_ofNat, pk_z64, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
private theorem pk_add64 {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
private theorem pk_shl1 {a : BitVec 64} (h : 2 * a.toNat < 2 ^ 64) :
    (a <<< (1 : Nat)).toNat = 2 * a.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm, Nat.mod_eq_of_lt h]
private theorem pk_u32_shl1 (x : BitVec 32) :
    x.setWidth 64 <<< (1 : Nat) = BitVec.ofNat 64 (2 * x.toNat) :=
  BitVec.eq_of_toNat_eq <| by
    have hlt : 2 * x.toNat < 2 ^ 64 :=
      Nat.lt_trans (Nat.mul_lt_mul_of_pos_left x.isLt (by decide)) (by decide)
    rw [pk_shl1 (pk_z64 x ▸ hlt), pk_z64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
private theorem pk_u32_add3 (x : BitVec 32) : (x.setWidth 64 + 3#64).toNat = x.toNat + 3 := by
  rw [pk_add64 (by rw [pk_z64, show (3#64 : BitVec 64).toNat = 3 from rfl]
                   exact Nat.lt_trans (Nat.add_lt_add_right x.isLt 3) (by decide)), pk_z64]; rfl
private theorem pk_2200_5n {n : BitVec 64} (hn : n.toNat < dimacsBound) :
    (2200#64 + 5#64 * n).toNat = 2200 + 5 * n.toNat := by
  have h5 := Nat.mul_lt_mul_of_pos_left hn (by decide : 0 < 5)
  have h5m : (5#64 * n).toNat = 5 * n.toNat := by
    rw [BitVec.toNat_mul, show (5#64 : BitVec 64).toNat = 5 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_trans h5 (by decide))]
  rw [pk_add64 (by rw [show (2200#64 : BitVec 64).toNat = 2200 from rfl, h5m]
                   exact Nat.lt_trans (Nat.add_lt_add_left h5 2200) (by decide)), h5m]; rfl
private theorem pk_scr_cl_lt {cl ncl cap : Nat} (hcl : cl < ncl) (h5 : 2200 + 5 * ncl ≤ cap) :
    2200 + 2 * cl < cap ∧ 2200 + 2 * cl + 1 < cap := by
  have hle := Nat.le_trans (Nat.mul_le_mul_left 2 hcl)
    (Nat.mul_le_mul_right ncl (by decide : 2 ≤ 5))
  have h2 : 2 * cl + 1 < 5 * ncl := by
    rw [Nat.mul_succ] at hle; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hle
  have h1 : 2200 + 2 * cl + 1 < cap :=
    Nat.lt_of_lt_of_le (by rw [Nat.add_assoc]; exact Nat.add_lt_add_left h2 2200) h5
  exact ⟨Nat.lt_trans (Nat.lt_succ_self _) h1, h1⟩
private theorem pk_addr_mul (b idx : BitVec 64) (s : Nat) (hs : s < 2 ^ 64) :
    b + idx * BitVec.ofNat 64 s = b + BitVec.ofNat 64 (s * idx.toNat) :=
  congrArg (b + ·) <| BitVec.eq_of_toNat_eq <| by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs,
      Nat.mul_comm]
private theorem pk_addr4_n (b : BitVec 64) (n : Nat) :
    b + BitVec.ofNat 64 n * 4#64 = b + BitVec.ofNat 64 (i32.bytes * n) := by
  congr 1; change BitVec.ofNat 64 n * 4#64 = BitVec.ofNat 64 (4 * n)
  rw [BitVec.ofNat_mul, BitVec.mul_comm]
private theorem pk_addr_scr0 (b : BitVec 64) (cl : BitVec 32) :
    b + (2200#64 + (cl.setWidth 64 <<< (1 : Nat))) * 4#64 =
      b + BitVec.ofNat 64 (i32.bytes * (2200 + 2 * cl.toNat)) := by
  rw [pk_u32_shl1, ← BitVec.ofNat_add]; exact pk_addr4_n b _
private theorem pk_addr_scr1 (b : BitVec 64) (cl : BitVec 32) :
    b + (2200#64 + (cl.setWidth 64 <<< (1 : Nat)) + 1#64) * 4#64 =
      b + BitVec.ofNat 64 (i32.bytes * (2200 + 2 * cl.toNat + 1)) := by
  rw [pk_u32_shl1, ← BitVec.ofNat_add, ← BitVec.ofNat_add]; exact pk_addr4_n b _
private theorem pk_addr_ar2 (b : BitVec 64) (w0 : BitVec 32) :
    b + (w0.setWidth 64 + 2#64) * 4#64 = b + BitVec.ofNat 64 (i32.bytes * (w0.toNat + 2)) := by
  rw [← pk_z64_eq, ← BitVec.ofNat_add]; exact pk_addr4_n b _
private theorem pk_addr_ar3j (b : BitVec 64) (w0 j : BitVec 32) :
    b + (w0.setWidth 64 + 3#64 + j.setWidth 64) * 4#64 =
      b + BitVec.ofNat 64 (i32.bytes * (w0.toNat + 3 + j.toNat)) := by
  rw [← pk_z64_eq w0, ← pk_z64_eq j, ← BitVec.ofNat_add, ← BitVec.ofNat_add]; exact pk_addr4_n b _
private theorem pk_arrSet_to_pickMem {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {R : Mem 64 → Prop} {wk2_0 : List (BitVec 64)} {m : Mem 64}
    (hpk : array (t := i32) h.work_stk2 vs.work_stk2 = array64 h.work_stk2 wk2_0)
    (hm : (Eq (h.At hp) ⋆ ArrSet h walkPickArrs vs ⋆ R) m) :
    PickMem h hp vs R vs.work_stk1 wk2_0 vs.scratch_buf m := by
  have h1 : ArrSet h walkPickArrs vs = (array (t := i8) h.values vs.values ⋆
      (array (t := i32) h.arena vs.arena ⋆ (array (t := i32) h.work_stk1 vs.work_stk1 ⋆
      (array (t := i32) h.work_stk2 vs.work_stk2 ⋆ (array (t := i32) h.tarjan_mark vs.tarjan_mark ⋆
      (array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
        array (t := i32) h.scratch_buf vs.scratch_buf)))))) := by
    change _ ⋆ (_ ⋆ (_ ⋆ (_ ⋆ (_ ⋆ (_ ⋆ (_ ⋆ emp)))))) = _; rw [sep_emp]; rfl
  rw [h1, hpk] at hm; unfold PickMem; simpa only [sep_assoc] using hm

private def PickLoopInv (h : FullHdr) (hp : BitVec 64) (vs : ArrVals) (R : Mem 64 → Prop)
    (csz : BitVec 32) (stored : BitVec 64) (tail_i : BitVec 32) (m : Mem 64) : Prop :=
  ∃ wk1 wk2_64 scr, wk1.length = vs.work_stk1.length ∧ wk2_64.length = h.max_vars.toNat ∧
    scr.length = vs.scratch_buf.length ∧ WalkTblExpsOk scr ∧
    stored.toNat ≤ h.max_vars.toNat ∧ tail_i.toNat ≤ csz.toNat ∧
    PickMem h hp vs R wk1 wk2_64 scr m

section Kit
variable {Γ : Env} {Q : Post [i64]} {X : XPost} {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
  {R : Mem 64 → Prop} {wk1 : List (BitVec 32)} {wk2_64 : List (BitVec 64)}
  {scr : List (BitVec 32)} {m : Mem 64}

private theorem pk_ld_l {P S : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (hm : (P ⋆ S) m) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; loadVal_frame h1 (hl hp1)
private theorem pk_ld_l4 {A B C D E : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (hm : (A ⋆ B ⋆ C ⋆ D ⋆ E) m) (hl : ∀ {m1}, A m1 → loadVal m1 t a = some v) :
    loadVal m t a = some v := pk_ld_l hm fun h => pk_ld_l h fun h => pk_ld_l h fun h => pk_ld_l h hl
private theorem pk_st_l {P P' S : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (hm : (P ⋆ S) m) (hs : ∀ {m1}, P m1 → storeOk m1 t a ∧ P' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P' ⋆ S) (storeMem m t a v) :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; let ⟨hok, hp'⟩ := hs hp1
  ⟨storeOk_frame h1 hok, sep_eq_subst hp' (storeMem_frame h1 hok v)⟩
private theorem pk_st_l4 {A A' B C D E : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (hm : (A ⋆ B ⋆ C ⋆ D ⋆ E) m) (hs : ∀ {m1}, A m1 → storeOk m1 t a ∧ A' (storeMem m1 t a v)) :
    storeOk m t a ∧ (A' ⋆ B ⋆ C ⋆ D ⋆ E) (storeMem m t a v) :=
  pk_st_l hm fun h => pk_st_l h fun h => pk_st_l h fun h => pk_st_l h hs
private theorem pk_arr_r {P : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {xs : List (Val t)} {i : Nat}
    (hb : t.bytes ≤ 2 ^ 64) (hi : i < xs.length) (hm : (P ⋆ array a xs) m) :
    loadVal m t (a + BitVec.ofNat 64 (t.bytes * i)) = some (xs[i]'hi) :=
  loadVal_array hb hi (sep_comm P (array a xs) ▸ hm)
private theorem pk_ld_hdr {off : Nat} {val : BitVec 64} {k : Val i64 → Expr Val Cont [i64]}
    (hoff : off + 8 ≤ 1152) (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : PickMem h hp vs R wk1 wk2_64 scr m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .load i64 (.var p.1) k) m :=
  head_wp_add rfl rfl ⟨val, pk_ld_l4 hm fun h1 => pk_ld_l4 h1 fun hh => by
    have hbl := FullHdr.toBytes_length h
    have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
    rw [hslice] at hsp; have hm1 : bytes hp h.toBytes _ := hh; rw [hsp] at hm1
    exact loadVal_cell64 hm1, hk⟩
private theorem pk_ld32 {base idx : BitVec 64} {val : BitVec 32} {n : Nat}
    {k : Val i32 → Expr Val Cont [i64]}
    (ha : base + idx * 4#64 = base + BitVec.ofNat 64 (i32.bytes * n))
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * n)) = some val)
    (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.1, ())) fun p => .load i32 (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl ⟨val, ha ▸ hl, hk⟩
private theorem pk_mem_arena {i : Nat} (hi : i < vs.arena.length)
    (hm : PickMem h hp vs R wk1 wk2_64 scr m) :
    loadVal m i32 (h.arena + BitVec.ofNat 64 (i32.bytes * i)) = some (vs.arena[i]'hi) :=
  pk_ld_l4 hm fun h1 => pk_ld_l h1 fun h2 => pk_ld_l h2 fun h3 => pk_arr_r (by decide) hi h3
private theorem pk_jnz_eq {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [i64]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va = vb → wp Γ Q X e₁ m) (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_eq ha hb <| head_wp_jnz rfl (fun ht => hT (beq_iff_eq.mp ht))
    (fun hf => hF (beq_eq_false_iff_ne.mp hf))
private theorem pk_jnz_ult {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [i64]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ult ha hb <| head_wp_jnz rfl (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem pk_jnz_ugt {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [i64]} (ha : a.val = va) (hb : b.val = vb)
    (hT : vb.toNat < va.toNat → wp Γ Q X e₁ m) (hF : va.toNat ≤ vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ugt ha hb <| head_wp_jnz rfl (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))

private theorem pk_prelude {cl_id : BitVec 32} {ncl : BitVec 64}
    {kBin : Tup Val [i64] → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i32 →
      Tup Val [i32] → Expr Val Cont [i64]}
    {kLarge : Val i64 → Val i64 → Tup Val [i64] → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 →
      Val i64 → Val i64 → Val i64 → Val i32 → Expr Val Cont [i64]}
    (hsc : h.scratch_cap.toNat < dimacsBound) (hscr : vs.scratch_buf.length = h.scratch_cap.toNat)
    (hexps : WalkTblExpsOk vs.scratch_buf)
    (hm : PickMem h hp vs R vs.work_stk1 wk2_64 vs.scratch_buf m)
    (hret0 : Q (4294967295#64, ()) m)
    (hBin : ∀ (exps eps : BitVec 64) (l0 w1 : BitVec 32), 2200 ≤ vs.scratch_buf.length →
      exps.toNat ≤ 1080 → wp Γ Q X (kBin (h.cur_vars <<< (1 : Nat), ()) h.values h.scratch_buf
        exps eps h.tarjan_reach w1 (l0, ())) m)
    (hLarge : ∀ (exps eps : BitVec 64) (w0 : BitVec 32), 2200 ≤ vs.scratch_buf.length →
      exps.toNat ≤ 1080 → wp Γ Q X (kLarge h.max_vars h.arena_len (h.cur_vars <<< (1 : Nat), ())
        h.values h.arena h.scratch_buf exps eps h.tarjan_reach h.work_stk1 h.work_stk2 w0) m) :
    let op {as bs} (c : OpCode as bs) xs k := Expr.let_ (rs := [i64]) (Op.mk c xs) k
    let hd (o : BitVec 64) k := op (.add i64) (.var hp, .imm o, ()) fun p => .load i64 (.var p.1) k
    let cmp (o : CmpOp) {n} (a b : Arg Val (.bits n)) e₁ e₂ :=
      op (.cmp o (.bits n) .bool rfl) (a, b, ()) fun c => .jnz (.var c.1) e₁ e₂
    let ld (t : Ty) (b : Val i64) (idx : Arg Val i64) (s : BitVec 64) k :=
      op (.mul i64) (idx, .imm s, ()) fun o =>
        op (.add i64) (.var b, .var o.1, ()) fun p => .load t (.var p.1) k
    let r0 : Expr Val Cont [i64] := .ret (.imm 4294967295#64, ())
    wp Γ Q X (
      hd 776#64 fun cv => hd 768#64 fun mx => hd 928#64 fun sc => hd 48#64 fun al =>
      cmp .eq (.var cv) (.imm 0#64) r0 <| cmp .ugt (.var cv) (.var mx) r0 <|
      cmp .eq (.var ncl) (.imm 0#64) r0 <| op (.zext 32 64) (.var cl_id, ()) fun cl =>
      cmp .uge (.var cl.1) (.var ncl) r0 <| cmp .ugt (.var ncl) (.var sc) r0 <|
      op (.mul i64) (.imm 5#64, .var ncl, ()) fun m5 =>
      op (.add i64) (.imm 2200#64, .var m5.1, ()) fun s5 =>
      cmp .ugt (.var s5.1) (.var sc) r0 <| op (.sext 32 64) (.imm 1#32, ()) fun s1 =>
      op (.shl i64) (.var cv, .var s1.1, ()) fun tv =>
      hd 64#64 fun vl => hd 112#64 fun ar => hd 920#64 fun sb => hd 920#64 fun tb =>
      ld i64 tb (.imm 1080#64) 8#64 fun ex => ld i64 tb (.imm 1081#64) 8#64 fun ep =>
      hd 872#64 fun tr => hd 848#64 fun w1p => hd 856#64 fun w2p =>
      op (.zext 32 64) (.var cl_id, ()) fun z0 => op (.sext 32 64) (.imm 1#32, ()) fun s0 =>
      op (.shl i64) (.var z0.1, .var s0.1, ()) fun sh0 =>
      op (.add i64) (.imm 2200#64, .var sh0.1, ()) fun i0 => ld i32 sb (.var i0.1) 4#64 fun w0 =>
      op (.zext 32 64) (.var cl_id, ()) fun z1 => op (.sext 32 64) (.imm 1#32, ()) fun s2 =>
      op (.shl i64) (.var z1.1, .var s2.1, ()) fun sh1 =>
      op (.add i64) (.imm 2200#64, .var sh1.1, ()) fun i1a =>
      op (.add i64) (.var i1a.1, .imm 1#64, ()) fun i1 => ld i32 sb (.var i1.1) 4#64 fun w1 =>
      op (.and i32) (.var w0, .imm 2147483648#32, ()) fun fl =>
      cmp .ne (.var fl.1) (.imm 0#32)
        (op (.and i32) (.var w0, .imm 2147483647#32, ()) fun l0 => kBin tv vl tb ex ep tr w1 l0)
        (kLarge mx al tv vl ar tb ex ep tr w1p w2p w0)) m := by
  refine pk_ld_hdr (by decide) h.slice_cur_vars hm <| pk_ld_hdr (by decide) h.slice_max_vars hm <|
    pk_ld_hdr (by decide) h.slice_scratch_cap hm <| pk_ld_hdr (by decide) h.slice_arena_len hm <|
    pk_jnz_eq rfl rfl (fun _ => head_wp_ret rfl hret0) fun _ =>
    pk_jnz_ugt rfl rfl (fun _ => head_wp_ret rfl hret0) fun _ =>
    pk_jnz_eq rfl rfl (fun _ => head_wp_ret rfl hret0) fun _ => head_wp_zext rfl (by decide) <|
    head_wp_cmp_uge rfl rfl <| head_wp_jnz rfl (fun _ => head_wp_ret rfl hret0) fun hcl_f =>
    pk_jnz_ugt rfl rfl (fun _ => head_wp_ret rfl hret0) fun hncl_le =>
    head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    pk_jnz_ugt rfl rfl (fun _ => head_wp_ret rfl hret0) fun h5_bv => ?_
  have h5ncl := pk_2200_5n (Nat.lt_of_le_of_lt hncl_le hsc) ▸ h5_bv
  have hcap : 2200 ≤ vs.scratch_buf.length :=
    hscr.symm ▸ Nat.le_trans (Nat.le_add_right 2200 _) h5ncl
  let tbl0 := packU32ToU64 (vs.scratch_buf.take 2200)
  have htlen : tbl0.length = 1100 := by
    dsimp only [tbl0]; rw [packU32ToU64_length, List.length_take_of_le hcap]
  have h1080 : 1080 < tbl0.length := htlen ▸ (by decide)
  have hexps_eq : (tbl0[1080]'h1080).toNat ≤ 1080 := by
    have ht := walkTblExpsOk_to_tbl1080 hexps hcap
    rwa [List.getElem?_eq_getElem h1080, Option.getD_some] at ht
  have ⟨hs0, hs1⟩ := pk_scr_cl_lt
    (pk_z64 cl_id ▸ Nat.lt_of_not_ge (of_decide_eq_false hcl_f)) (hscr.symm ▸ h5ncl)
  have ldTbl : ∀ (i : Nat) (hi : i < tbl0.length),
      loadVal m i64 (h.scratch_buf + BitVec.ofNat 64 i * 8#64) = some (tbl0[i]'hi) := fun i hi =>
    (show h.scratch_buf + BitVec.ofNat 64 i * 8#64 = h.scratch_buf + BitVec.ofNat 64 (8 * i) by
      congr 1; rw [BitVec.ofNat_mul, BitVec.mul_comm]) ▸
    pk_ld_l (pick_scr_pack hcap hm) fun h1 => pk_ld_l h1 fun h2 =>
      loadVal_array64 hi (sep_comm _ (array64 h.scratch_buf tbl0) ▸ h2)
  exact head_wp_sext rfl (by decide) <| head_wp_shl_imm (va := h.cur_vars) rfl rfl <|
    pk_ld_hdr (by decide) h.slice_values hm <| pk_ld_hdr (by decide) h.slice_arena hm <|
    pk_ld_hdr (by decide) h.slice_scratch_buf hm <| pk_ld_hdr (by decide) h.slice_scratch_buf hm <|
    head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_load rfl (ldTbl 1080 h1080) <|
    head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
      head_wp_load rfl (ldTbl 1081 (htlen ▸ by decide)) <|
    pk_ld_hdr (by decide) h.slice_tarjan_reach hm <| pk_ld_hdr (by decide) h.slice_work_stk1 hm <|
    pk_ld_hdr (by decide) h.slice_work_stk2 hm <| head_wp_zext rfl (by decide) <|
    head_wp_sext rfl (by decide) <| head_wp_shl_imm (va := cl_id.setWidth 64) rfl rfl <|
    head_wp_add rfl rfl <| pk_ld32 (pk_addr_scr0 h.scratch_buf cl_id)
      (pk_ld_l hm fun h1 => pk_arr_r (by decide) hs0 h1) <|
    head_wp_zext rfl (by decide) <| head_wp_sext rfl (by decide) <|
    head_wp_shl_imm (va := cl_id.setWidth 64) rfl rfl <| head_wp_add rfl rfl <|
    head_wp_add rfl rfl <| pk_ld32 (pk_addr_scr1 h.scratch_buf cl_id)
      (pk_ld_l hm fun h1 => pk_arr_r (by decide) hs1 h1) <|
    head_wp_and rfl rfl <| head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl
      (fun _ => head_wp_and rfl rfl (hBin _ _ _ _ hcap hexps_eq))
      (fun _ => hLarge _ _ _ hcap hexps_eq)

private theorem pk_large_guards {w0 : BitVec 32} {k : Val i32 → Expr Val Cont [i64]}
    (hal_vs : h.arena_len.toNat ≤ vs.arena.length) (hm : PickMem h hp vs R wk1 wk2_64 scr m)
    (hret0 : Q (4294967295#64, ()) m)
    (hk : ∀ csz : BitVec 32, w0.toNat + 3 + csz.toNat ≤ h.arena_len.toNat → wp Γ Q X (k csz) m) :
    let op {as bs} (c : OpCode as bs) xs k := Expr.let_ (rs := [i64]) (Op.mk c xs) k
    let cmp (o : CmpOp) {n} (a b : Arg Val (.bits n)) e₁ e₂ :=
      op (.cmp o (.bits n) .bool rfl) (a, b, ()) fun c => .jnz (.var c.1) e₁ e₂
    let r0 : Expr Val Cont [i64] := .ret (.imm 4294967295#64, ())
    wp Γ Q X (op (.zext 32 64) (.var w0, ()) fun z => op (.add i64) (.var z.1, .imm 3#64, ())
      fun a3 => cmp .ugt (.var a3.1) (.var h.arena_len) r0 <| op (.zext 32 64) (.var w0, ())
      fun z2 => op (.add i64) (.var z2.1, .imm 2#64, ()) fun a2 =>
      op (.mul i64) (.var a2.1, .imm 4#64, ()) fun o2 =>
      op (.add i64) (.var h.arena, .var o2.1, ()) fun p2 => .load i32 (.var p2.1) fun csz =>
      cmp .ult (.var csz) (.imm 3#32) r0 <| op (.zext 32 64) (.var w0, ()) fun z3 =>
      op (.add i64) (.var z3.1, .imm 3#64, ()) fun a3b => op (.zext 32 64) (.var csz, ()) fun zc =>
      op (.add i64) (.var a3b.1, .var zc.1, ()) fun ae =>
      cmp .ugt (.var ae.1) (.var h.arena_len) r0 (k csz)) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    pk_jnz_ugt rfl rfl (fun _ => head_wp_ret rfl hret0) fun hw0_3_bv =>
    have hw0_2 := Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) w0.toNat)
      (Nat.le_trans (pk_u32_add3 w0 ▸ hw0_3_bv) hal_vs)
    head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    pk_ld32 (pk_addr_ar2 h.arena w0) (pk_mem_arena hw0_2 hm) <|
    pk_jnz_ult rfl rfl (fun _ => head_wp_ret rfl hret0) fun _ =>
    head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <|
    head_wp_add rfl rfl <| pk_jnz_ugt rfl rfl (fun _ => head_wp_ret rfl hret0) fun har_bv =>
      let csz := vs.arena[w0.toNat + 2]'hw0_2
      hk csz <| by
        change (w0.setWidth 64 + 3#64 + csz.setWidth 64).toNat ≤ _ at har_bv
        rwa [pk_add64 (by rw [pk_u32_add3, pk_z64]
                          exact Nat.lt_trans (Nat.add_lt_add (Nat.add_lt_add_right w0.isLt 3)
                            csz.isLt) (by decide)), pk_u32_add3, pk_z64] at har_bv

private theorem pk_loop_head {w0 csz last_lit j : BitVec 32} {cnt : BitVec 64}
    {kBody : Val i32 → Expr Val Cont [i64]} {kExit : Expr Val Cont [i64]}
    (hal_vs : h.arena_len.toNat ≤ vs.arena.length)
    (hw0_ar : w0.toNat + 3 + csz.toNat ≤ h.arena_len.toNat)
    (hm : PickMem h hp vs R wk1 wk2_64 scr m) (hret : Q (4294967295#64, ()) m)
    (hBody : ∀ (lit : BitVec 32), j.toNat < csz.toNat → wp Γ Q X (kBody lit) m)
    (hExit : wp Γ Q X kExit m) :
    let op {as bs} (c : OpCode as bs) xs k := Expr.let_ (rs := [i64]) (Op.mk c xs) k
    let cmp (o : CmpOp) {n} (a b : Arg Val (.bits n)) e₁ e₂ :=
      op (.cmp o (.bits n) .bool rfl) (a, b, ()) fun c => .jnz (.var c.1) e₁ e₂
    let r0 : Expr Val Cont [i64] := .ret (.imm 4294967295#64, ())
    wp Γ Q X (cmp .ult (.var j) (.var csz)
      (op (.zext 32 64) (.var w0, ()) fun z0 => op (.add i64) (.var z0.1, .imm 3#64, ()) fun a3 =>
       op (.zext 32 64) (.var j, ()) fun zj => op (.add i64) (.var a3.1, .var zj.1, ()) fun aj =>
       op (.mul i64) (.var aj.1, .imm 4#64, ()) fun oj =>
       op (.add i64) (.var h.arena, .var oj.1, ()) fun pj => .load i32 (.var pj.1) kBody)
      (cmp .eq (.var cnt) (.imm 0#64) r0 <| cmp .eq (.var last_lit) (.imm 4294967295#32) r0 kExit))
      m :=
  pk_jnz_ult rfl rfl (fun hj =>
    have har := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj (w0.toNat + 3))
      (Nat.le_trans hw0_ar hal_vs)
    head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <|
      head_wp_add rfl rfl <| pk_ld32 (pk_addr_ar3j h.arena w0 j) (pk_mem_arena har hm) (hBody _ hj))
    fun _ => pk_jnz_eq rfl rfl (fun _ => head_wp_ret rfl hret) fun _ =>
      pk_jnz_eq rfl rfl (fun _ => head_wp_ret rfl hret) fun _ => hExit

end Kit

public theorem kissat_walk_pick_literal_wp (Γ : Env)
    (hAdd : Γ.Has "f64u_add" f64uAddSpec) (hMul : Γ.Has "f64u_mul" f64uMulSpec)
    (hFrom : Γ.Has "f64u_from_u64" f64uFromU64Spec)
    (hBreak : Γ.Has "kissat_walk_break_value" walkBreakValueSpec) :
    ∀ a m Q X, walkPickLiteralSpec a m Q X → Func.wp Γ kissat_walk_pick_literal_body a m Q X := by
  rintro ⟨hp, cl_id, ncl, ⟨⟩⟩ m Q X ⟨h, vs, R, hbd, hlen, hexps, hm, hQ⟩
  have hmx := hbd.dense.max_vars_lt; have hsc := hbd.scratch_cap_lt
  have hcv := hbd.dense.cur_vars_le
  have hvals : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have hwk1 : vs.work_stk1.length = 2 * h.max_vars.toNat := hlen .work_stk1 (by decide)
  have hwk2 : vs.work_stk2.length = 2 * h.max_vars.toNat := hlen .work_stk2 (by decide)
  have htmk : vs.tarjan_mark.length = 2 * h.max_vars.toNat := hlen .tarjan_mark (by decide)
  have htrc : vs.tarjan_reach.length = 2 * h.max_vars.toNat := hlen .tarjan_reach (by decide)
  have hscr : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  have hal_vs : h.arena_len.toNat ≤ vs.arena.length :=
    (hlen .arena (by decide) : vs.arena.length = _).symm ▸ hbd.dense.arena_len_le
  have hret0 : Q (4294967295#64, ()) m :=
    hQ vs.work_stk1 vs.work_stk2 vs.scratch_buf 4294967295#64 m rfl rfl rfl hexps hm
  have h2cv : (h.cur_vars <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat := pk_shl1 <|
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_left (Nat.lt_of_le_of_lt hcv hmx) (by decide)) (by decide)
  let wk2_0 := packU32ToU64 vs.work_stk2
  have hwk2_0_len : wk2_0.length = h.max_vars.toNat := by
    dsimp only [wk2_0]; rw [packU32ToU64_length, hwk2]; exact Nat.mul_div_right _ (by decide)
  have hm0 : PickMem h hp vs R vs.work_stk1 wk2_0 vs.scratch_buf m := pk_arrSet_to_pickMem
    (array_i32_eq_array64_pack _ _ (hwk2 ▸ Nat.mul_mod_right 2 h.max_vars.toNat)) hm
  clear hm
  refine pk_prelude hsc hscr hexps hm0 hret0
    (fun exps eps l0 w1 hcap2200 hexps_eq => ?_) (fun exps eps w0 hcap2200 hexps_eq => ?_)
  · exact pick_ok_grp_wp (lit := l0) (two_v := h.cur_vars <<< (1 : Nat))
      hcv hvals h2cv hm0 fun ⟨ok0, ⟨⟩⟩ hok0 =>
    pick_ok_grp_wp (lit := w1) (two_v := h.cur_vars <<< (1 : Nat))
      hcv hvals h2cv hm0 fun ⟨ok1, ⟨⟩⟩ hok1 =>
    wp_join_group (ts := []) (fun _ m1 => m1 = m ∧ (ok0 = true ∨ ok1 = true))
      (fun _ _ m1 ⟨hm1, hdisj⟩ => hm1 ▸ wp_join_group (ts := []) (fun _ m2 => m2 = m ∧ ok1 = true)
        (fun _ _ m2 ⟨hm2, hok1t⟩ => hm2 ▸
          wp_join_group (ts := []) (fun _ m3 => m3 = m ∧ ok0 = true ∧ ok1 = true)
            (fun _ _ m3 ⟨hm3, hok0t, hok1t'⟩ => hm3 ▸ pick_bin_both_wp hAdd hMul hFrom hBreak hmx
              hsc hcv rfl hwk2 hwk2_0_len htmk htrc hscr rfl hcap2200 hexps hexps_eq
              (hok0 hok0t) (hok1 hok1t') hm0 hQ)
            (fun _ hJ3 => head_wp_jnz rfl
              (fun h0t => head_wp_jump rfl rfl (hJ3 () m ⟨rfl, h0t, hok1t⟩))
              (fun _ => head_wp_jnz rfl (fun _ => pick_one_lit_wp hBreak hmx hsc hcv rfl
                hwk2 hwk2_0_len htmk htrc hscr rfl hcap2200 hexps (hok1 hok1t) hm0 hQ)
                (fun h1f => Bool.noConfusion (hok1t.symm.trans h1f)))))
        (fun _ hJ2 => head_wp_jnz rfl
          (fun h0t => head_wp_jnz rfl (fun h1t => head_wp_jump rfl rfl (hJ2 () m ⟨rfl, h1t⟩))
            (fun _ => pick_one_lit_wp hBreak hmx hsc hcv rfl hwk2 hwk2_0_len
              htmk htrc hscr rfl hcap2200 hexps (hok0 h0t) hm0 hQ))
          (fun h0f => head_wp_jump rfl rfl (hJ2 () m ⟨rfl,
            hdisj.elim (fun h0t => Bool.noConfusion (h0t.symm.trans h0f)) id⟩))))
      (fun _ hJ1 => head_wp_jnz rfl (fun h0t => head_wp_jump rfl rfl (hJ1 () m ⟨rfl, Or.inl h0t⟩))
        (fun _ => head_wp_jnz rfl (fun h1t => head_wp_jump rfl rfl (hJ1 () m ⟨rfl, Or.inr h1t⟩))
          (fun _ => head_wp_ret rfl hret0)))
  · refine pk_large_guards hal_vs hm0 hret0 fun csz hw0_ar =>
      wp_loop_group (ts := [i64, i64, i64, i64, i32, i32, i32])
        (fun n st mL => csz.toNat - st.2.2.2.2.2.2.1.toNat = n ∧
          PickLoopInv h hp vs R csz st.2.1 st.2.2.2.2.1 mL) ?_
        (fun _ hJ => head_wp_jump rfl rfl <|
          hJ _ (0#64, 0#64, 0#64, 0#64, csz, 4294967295#32, 0#32, ()) m
            ⟨rfl, vs.work_stk1, wk2_0, vs.scratch_buf, rfl, hwk2_0_len, rfl, hexps,
              Nat.zero_le _, Nat.le_refl _, hm0⟩)
    rintro _ _ ⟨sum, stored, cnt, psteps, tail_i, last_lit, j, ⟨⟩⟩ mL ihL
      ⟨rfl, wk1, wk2_64, scr, hwk1L, hwk2L, hscrL, hexpsL, hstored, htail, hmL⟩
    dsimp only [Blocks.get]
    refine pk_loop_head hal_vs hw0_ar hmL
      (pick_ret_apply hwk2 hwk1L hwk2L hscrL hexpsL hmL hQ) (fun lit hj_lt => ?_)
      (pick_rng_rnd_wp hFrom hscrL hcap2200 hexpsL hmL fun _rnd scr1 m1 hscr1 hexps1 hm1 =>
        head_wp_call rfl <| hMul (sum, _rnd, ()) m1 _ X fun _thr =>
        pick_large_tail_wp hAdd hBreak hmx hsc hcv hal_vs hvals hwk1L hwk1 hwk2 hwk2L
          htmk htrc hscr hscr1 hcap2200 rfl h2cv hexps1 hexps_eq hw0_ar hstored htail hm1 hQ)
    have hj1 : (j + 1#32).toNat = j.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hj_lt) csz.isLt)]
    have hkeep : PickLoopInv h hp vs R csz stored tail_i mL :=
      ⟨wk1, wk2_64, scr, hwk1L, hwk2L, hscrL, hexpsL, hstored, htail, hmL⟩
    refine wp_join_group (ts := [i64, i64, i64, i64, i32, i32])
      (fun st mC => PickLoopInv h hp vs R csz st.2.1 st.2.2.2.2.1 mC)
      (fun _ ⟨s', st', c', ps', ti', ll', ⟨⟩⟩ mC hinvC =>
        head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
        ihL _ (s', st', c', ps', ti', ll', j + 1#32, ()) mC
          (hj1 ▸ Nat.sub_lt_sub_left hj_lt (Nat.lt_succ_self j.toNat)) ⟨rfl, hinvC⟩)
      fun _ hJ86 => head_wp_zext rfl (by decide) <| pk_jnz_ult rfl rfl (fun hlit_bv => ?_)
        (fun _ => head_wp_jump rfl rfl (hJ86 _ mL hkeep))
    have hlit : lit.toNat < 2 * h.cur_vars.toNat := h2cv ▸ pk_z64 lit ▸ hlit_bv
    have hvi : lit.toNat < vs.values.length :=
      hvals.symm ▸ Nat.lt_of_lt_of_le hlit (Nat.mul_le_mul_left 2 hcv)
    have hlv : loadVal mL i8 (h.values + BitVec.ofNat 64 (i8.bytes * lit.toNat)) =
        some (vs.values[lit.toNat]'hvi) :=
      pk_ld_l4 hmL fun h1 => pk_ld_l h1 fun h2 => pk_ld_l h2 fun h3 => pk_ld_l h3 fun h4 =>
        pk_arr_r (by decide) hvi h4
    refine head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
      head_wp_load (t := i8) rfl
        (congrArg (h.values + ·) (pk_z64_eq lit) ▸ (Nat.one_mul lit.toNat ▸ hlv)) <|
      head_wp_trunc rfl (by decide) <| head_wp_sext rfl (by decide) <|
      head_wp_sext rfl (by decide) <| head_wp_cmp_eq rfl rfl <|
      head_wp_jnz rfl (fun _ => ?_) (fun _ => head_wp_jump rfl rfl (hJ86 _ mL hkeep))
    have htrc_i : (lit ^^^ 1#32).toNat < vs.tarjan_reach.length :=
      htrc.symm ▸ Nat.lt_of_lt_of_le (xor1_lt_twice_bv hlit) (Nat.mul_le_mul_left 2 hcv)
    refine head_wp_xor rfl rfl <|
      pick_call_break_wp hBreak hmx hsc htmk htrc hscr hscrL hmL fun _b m1 hm1 =>
      pick_score_grp_wp (b := _b) hscrL hcap2200 hexps_eq hm1 fun _sc =>
      head_wp_call rfl <| hAdd (sum, _sc.1, ()) m1 _ X fun _sum' =>
      head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <|
      pk_ld32 (pk_z64 (lit ^^^ 1#32) ▸ pk_addr_mul h.tarjan_reach _ 4 (by decide))
        (pk_ld_l hm1 fun h1 => pk_ld_l h1 fun h2 => pk_arr_r (by decide) htrc_i h2) <|
      head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_add rfl rfl <|
      wp_join_group (ts := [i64, i32]) (fun p2 m2 => PickLoopInv h hp vs R csz p2.1 p2.2.1 m2)
        (fun _ ⟨st2, ti2, ⟨⟩⟩ m2 hinv2 =>
          head_wp_jump rfl rfl (hJ86 (_, st2, _, _, ti2, lit, ()) m2 hinv2))
        fun _ hJ109 => pk_jnz_ult (va := stored) (vb := h.max_vars) rfl rfl
          (fun hst_lt =>
            have h1 := hwk1L.symm ▸ hwk1.symm ▸
              Nat.lt_of_lt_of_le hst_lt (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
            let hs1 := pk_st_l4 hm1 fun ha => pk_st_l ha fun hb =>
              let s := store_array (t := i32) lit (by decide) h1
                (sep_comm _ (array (t := i32) h.work_stk1 wk1) ▸ hb)
              ⟨s.1, sep_comm (array (t := i32) h.work_stk1 _) _ ▸ s.2⟩
            have ha1 := pk_addr_mul h.work_stk1 stored 4 (by decide)
            let hs2 := pk_st_l4 (ha1.symm ▸ hs1.2) fun ha =>
              let s := store_array64 _sc.1 (hwk2L.symm ▸ hst_lt)
                (sep_comm _ (array64 h.work_stk2 wk2_64) ▸ ha)
              ⟨s.1, sep_comm (array64 h.work_stk2 _) _ ▸ s.2⟩
            have ha2 := pk_addr_mul h.work_stk2 stored 8 (by decide)
            head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
              ⟨ha1.symm ▸ hs1.1, head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
                ⟨ha2.symm ▸ hs2.1, head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
                  hJ109 (stored + 1#64, tail_i, ()) _
                    ⟨wk1.set stored.toNat lit, wk2_64.set stored.toNat _sc.1, scr,
                      List.length_set.trans hwk1L, List.length_set.trans hwk2L, hscrL, hexpsL,
                      pk_add64 (a := stored) (b := 1#64)
                        (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hst_lt) h.max_vars.isLt) ▸ hst_lt,
                      htail, ha2.symm ▸ hs2.2⟩⟩⟩)
          (fun _ => wp_join_group (ts := [i32]) (fun p3 m3 => m3 = m1 ∧ p3.1.toNat ≤ csz.toNat)
            (fun _ ⟨ti3, ⟨⟩⟩ m3 ⟨hm3, hti3⟩ =>
              head_wp_jump rfl rfl <| hJ109 (stored, ti3, ()) m3
                ⟨wk1, wk2_64, scr, hwk1L, hwk2L, hscrL, hexpsL, hstored, hti3, hm3 ▸ hm1⟩)
            fun _ hJ111 => pk_jnz_eq rfl rfl
              (fun _ => head_wp_jump rfl rfl (hJ111 (j, ()) m1 ⟨rfl, Nat.le_of_lt hj_lt⟩))
              (fun _ => head_wp_jump rfl rfl (hJ111 (tail_i, ()) m1 ⟨rfl, htail⟩)))

end LeanQbe.T.Examples.Kissat.Proofs.Walk
