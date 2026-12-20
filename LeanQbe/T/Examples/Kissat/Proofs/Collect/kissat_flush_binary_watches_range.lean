/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect
public import LeanQbe.T.Examples.Kissat.Proofs.Collect.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Collect.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Collect.FlushBinHelpers
public import LeanQbe.T.Examples.Kissat.Src.Collect
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# WP Soundness Proof for `kissat_flush_binary_watches_range`
(`Proofs.Collect.kissat_flush_binary_watches_range`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Collect

open Std.Internal.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Collect LeanQbe.T.Examples.Kissat.Src.Collect

/-! ## 0. Pure `Nat`, `BitVec`, `FullHdr` & Compact `FbMem` Micro-Kit -/

private theorem fbr_lt29_lt64 {n : Nat} (h : n < 2 * 2 ^ 28) : n < 2 ^ 64 :=
  Nat.lt_trans h (by decide)
private theorem fbr_4mv_lt64 {mv : Nat} (h : mv < 2 * 2 ^ 28) : 4 * mv < 2 ^ 64 :=
  Nat.lt_trans (Nat.mul_lt_mul_of_pos_left h (by decide)) (by decide)
private theorem fbr_2l1_lt_4mv {l cv mv : Nat} (hl : l < 2 * cv) (hcv : cv ≤ mv) :
    2 * l + 1 < 4 * mv := by
  have h1 := Nat.mul_le_mul_left 2
    (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le hl (Nat.mul_le_mul_left 2 hcv)))
  rw [Nat.mul_succ, ← Nat.mul_assoc] at h1
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h1
private theorem fbr_lit_lt_2mv {l cv mv : Nat} (hl : l < 2 * cv) (hcv : cv ≤ mv) : l < 2 * mv :=
  Nat.lt_of_lt_of_le hl (Nat.mul_le_mul_left 2 hcv)
private theorem fbr_lit_div2_lt {l cv mv : Nat} (hl : l < 2 * cv) (hcv : cv ≤ mv) : l / 2 < mv :=
  Nat.lt_of_lt_of_le (Nat.div_lt_of_lt_mul hl) hcv
private theorem fbr_sub_succ {n k : Nat} (hk : k < n) : n - (k + 1) < n - k :=
  Nat.sub_lt_sub_left hk (Nat.lt_succ_self k)
private theorem fbr_sub_add2 {n k : Nat} (hk : k + 2 ≤ n) : n - (k + 2) < n - k :=
  Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hk)
    (Nat.lt_add_of_pos_right (by decide))
private theorem fbr_sub_eq_succ {a b : Nat} (h : b < a) : a - b = (a - (b + 1)) + 1 := by
  rw [Nat.sub_add_eq, Nat.sub_add_cancel (Nat.sub_pos_of_lt h)]
private theorem fbr_sub_eq_add2 {a b : Nat} (h : b + 2 ≤ a) : a - b = (a - (b + 2) + 1) + 1 := by
  rw [Nat.add_assoc, show (1 : Nat) + 1 = 2 from rfl, ← Nat.sub_sub,
    Nat.sub_add_cancel (Nat.le_sub_of_add_le' (Nat.add_comm b 2 ▸ h))]
private theorem fbr_ofNat64_toNat {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n :=
  Nat.mod_eq_of_lt h
private theorem fbr_z64 (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
private theorem fbr_shl1_toNat {x : BitVec 64} (h : 2 * x.toNat < 2 ^ 64) :
    (x <<< (1 : Nat)).toNat = 2 * x.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm, Nat.mod_eq_of_lt h]
private theorem fbr_shr1_64 (x : BitVec 64) : (x >>> (1 : Nat)).toNat = x.toNat / 2 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
private theorem fbr_shr1_32 (x : BitVec 32) : (x >>> (1 : Nat)).toNat = x.toNat / 2 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
private theorem fbr_add_toNat {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
private theorem fbr_add_ofNat (n k : Nat) :
    BitVec.ofNat 64 n + BitVec.ofNat 64 k = BitVec.ofNat 64 (n + k) := (BitVec.ofNat_add n k).symm
private theorem fbr_addr4 {base idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    base + idx * 4#64 = base + BitVec.ofNat 64 (4 * n) :=
  congrArg (base + ·) <| BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), hn, Nat.mul_comm])
private theorem fbr_addr1 {base idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    base + idx = base + BitVec.ofNat 64 (1 * n) :=
  congrArg (base + ·) <| BitVec.eq_of_toNat_eq (by
    rw [Nat.one_mul, BitVec.toNat_ofNat, ← hn, Nat.mod_eq_of_lt idx.isLt])
private theorem fbr_wlp_zero {w : List (BitVec 32)} {p : Nat} :
    Arena.arenaWatchLargePairs w p 0 = [] := rfl
private theorem fbr_bv32_sub_off {q off : Nat} {x : BitVec 32} (hx : x.toNat = off)
    (hq : q < 2 ^ 64) (hoq : off ≤ q) (hs : q - off < 2 ^ 32) :
    (BitVec.ofNat 64 q - x.setWidth 64).setWidth 32 = BitVec.ofNat 32 (q - off) := by
  apply BitVec.eq_of_toNat_eq
  have hsub : (BitVec.ofNat 64 q - x.setWidth 64).toNat = q - off := by
    rw [BitVec.toNat_sub_of_le
        (BitVec.le_def.mpr (by rw [fbr_z64, hx, fbr_ofNat64_toNat hq]; exact hoq)),
      fbr_ofNat64_toNat hq, fbr_z64, hx]
  rw [BitVec.toNat_setWidth, hsub, Nat.mod_eq_of_lt hs, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs]
private theorem fbr_bv64_end_sub {off sz q : Nat} {x y : BitVec 32}
    (hx : x.toNat = off) (hy : y.toNat = sz) (hqp : q ≤ off + sz) (hs : off + sz < 2 ^ 64) :
    x.setWidth 64 + y.setWidth 64 - BitVec.ofNat 64 q = BitVec.ofNat 64 (off + sz - q) := by
  apply BitVec.eq_of_toNat_eq
  have hsum : (x.setWidth 64 + y.setWidth 64).toNat = off + sz := by
    rw [fbr_add_toNat (by rw [fbr_z64, fbr_z64, hx, hy]; exact hs), fbr_z64, fbr_z64, hx, hy]
  have hq64 := fbr_ofNat64_toNat (Nat.lt_of_le_of_lt hqp hs)
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hsum, hq64]; exact hqp)),
    hsum, hq64, fbr_ofNat64_toNat (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hs)]
private theorem modeWatchSliceOk_relocate {dense : Bool} {F_cur : List (List Nat)}
    {cv al : Nat} {ar wstk wstk' : List (BitVec 32)} {lit p p' rem : Nat}
    (h : ModeWatchSliceOk dense F_cur cv al ar wstk lit p rem)
    (hw : ∀ k < rem, wstk'[p' + k]? = wstk[p + k]?) :
    ModeWatchSliceOk dense F_cur cv al ar wstk' lit p' rem :=
  Bool.casesOn (motive := fun d => ModeWatchSliceOk d F_cur cv al ar wstk lit p rem →
    ModeWatchSliceOk d F_cur cv al ar wstk' lit p' rem) dense
    (fb_watchSliceOk_relocate hw) (fb_denseWatchSliceOk_relocate hw) h
private theorem fbr_hdr_wu_comm (h : FullHdr) (wu nb v : BitVec 64) :
    ((h.set_wusable wu).set_num_binary nb).set_wusable v = (h.set_wusable v).set_num_binary nb :=
  rfl
private theorem fbr_hdr_wu_upd (h : FullHdr) (wu nb v : BitVec 64) :
    let h0 := (h.set_wusable wu).set_num_binary nb
    h0.toBytes.take 464 ++ Int.toBytes 8 v.toInt ++ h0.toBytes.drop 472 =
      ((h.set_wusable v).set_num_binary nb).toBytes := by
  intro h0; rw [h0.set_wusable_toBytes v, fbr_hdr_wu_comm]

private def FbMem (hp : BitVec 64) (h : FullHdr) (wu nb : BitVec 64) (vals : List (BitVec 8))
    (lvl fl wvec wstk wsort : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  FlushMem hp h wu nb vals lvl fl wvec wstk wsort R
private theorem fbMem_of_flush {hp wu nb : BitVec 64} {h : FullHdr} {vals : List (BitVec 8)}
    {lvl fl wvec wstk wsort : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : FlushMem hp h wu nb vals lvl fl wvec wstk wsort R m) :
    FbMem hp h wu nb vals lvl fl wvec wstk wsort R m := hm
private theorem fbMem_to_flush {hp wu nb : BitVec 64} {h : FullHdr} {vals : List (BitVec 8)}
    {lvl fl wvec wstk wsort : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : FbMem hp h wu nb vals lvl fl wvec wstk wsort R m) :
    FlushMem hp h wu nb vals lvl fl wvec wstk wsort R m := hm

private theorem fbr_ld_l {P Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (h : (P ⋆ Q) m) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  Exists.elim (sep_extract_eq2 h) fun _ hex => loadVal_frame hex.2 (hl hex.1)
private theorem fbr_ld_l3 {A B C D : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    {m : Mem 64} (h : (A ⋆ B ⋆ C ⋆ D) m) (hl : ∀ {m1}, A m1 → loadVal m1 t a = some v) :
    loadVal m t a = some v := fbr_ld_l h fun a => fbr_ld_l a fun a => fbr_ld_l a hl
private theorem fbr_st_l {P P' Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (h : (P ⋆ Q) m) (hs : ∀ {m1}, P m1 → storeOk m1 t a ∧ P' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P' ⋆ Q) (storeMem m t a v) :=
  Exists.elim (sep_extract_eq2 h) fun _ hex =>
    have hr := hs hex.1; ⟨storeOk_frame hex.2 hr.1, sep_eq_subst hr.2 (storeMem_frame hex.2 hr.1 v)⟩
private theorem fbr_st_l3 {A A' B C D : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    {m : Mem 64} (h : (A ⋆ B ⋆ C ⋆ D) m)
    (hs : ∀ {m1}, A m1 → storeOk m1 t a ∧ A' (storeMem m1 t a v)) :
    storeOk m t a ∧ (A' ⋆ B ⋆ C ⋆ D) (storeMem m t a v) :=
  fbr_st_l h fun a => fbr_st_l a fun a => fbr_st_l a hs
private theorem fbr_ld_r {P : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {xs : List (Val t)} {i : Nat}
    {m : Mem 64} (hb : t.bytes ≤ 2 ^ 64) (hi : i < xs.length) (h : (P ⋆ array a xs) m) :
    loadVal m t (a + BitVec.ofNat 64 (t.bytes * i)) = some (xs[i]'hi) :=
  loadVal_array hb hi (sep_comm P (array a xs) ▸ h)
private theorem fbr_st_r {P : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {xs : List (Val t)} {i : Nat}
    {m : Mem 64} (v : Val t) (hb : t.bytes ≤ 2 ^ 64) (hi : i < xs.length)
    (h : (P ⋆ array a xs) m) :
    storeOk m t (a + BitVec.ofNat 64 (t.bytes * i)) ∧
    (P ⋆ array a (xs.set i v)) (storeMem m t (a + BitVec.ofNat 64 (t.bytes * i)) v) :=
  have hr := store_array v hb hi (sep_comm P (array a xs) ▸ h)
  ⟨hr.1, sep_comm (array a (xs.set i v)) P ▸ hr.2⟩
private theorem fbr_hdr_ld_base {h0 : FullHdr} {hp val : BitVec 64} {off : Nat} {m : Mem 64}
    (hoff : off + 8 ≤ 1152) (hslice : (h0.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hh : h0.At hp = m) : loadVal m i64 (hp + BitVec.ofNat 64 off) = some val := by
  have hbl := FullHdr.toBytes_length h0
  have hsp := bytes_slice hp h0.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hslice] at hsp; have hm1 : bytes hp h0.toBytes m := hh
  rw [hsp] at hm1; exact loadVal_cell64 hm1
private theorem fbr_hdr_st_base {h0 h1 : FullHdr} {hp v0 v : BitVec 64} {off : Nat} {m : Mem 64}
    (hoff : off + 8 ≤ 1152) (hslice : (h0.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h0.toBytes.take off ++ Int.toBytes 8 v.toInt ++ h0.toBytes.drop (off + 8) = h1.toBytes)
    (hh : h0.At hp = m) :
    storeOk m i64 (hp + BitVec.ofNat 64 off) ∧
      Eq (h1.At hp) (storeMem m i64 (hp + BitVec.ofNat 64 off) v) := by
  have hbl := FullHdr.toBytes_length h0
  have hsp := bytes_slice hp h0.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hslice] at hsp; have hm1 : bytes hp h0.toBytes m := hh
  rw [hsp] at hm1; have hr := store_cell64 v hm1
  refine ⟨hr.1, ?_⟩; show bytes hp h1.toBytes _
  rw [← hupd, bytes_slice_replace hp h0.toBytes (Int.toBytes 8 v.toInt) off 8
    (hbl.symm ▸ hoff) (Int.toBytes_length _ _) (hbl.symm ▸ (by decide))]
  exact hr.2

/-! ## 1. Modular Phase AST Definitions -/

private theorem fbr_func_wp_congr {as rs : List Ty} {Γ : Env} {fn : Func as rs} {args : Tup Val as}
    {m : Mem 64} {Q : Post rs} {X : XPost} {e : Expr Val Cont rs}
    (he : @fn Val Cont args = e) (h : wp Γ Q X e m) : Func.wp Γ fn args m Q X :=
  show wp Γ Q X (@fn Val Cont args) m from he.symm ▸ h

private noncomputable abbrev fLd64 (hp : Val i64) (off : BitVec 64)
    (k : Val i64 → Expr Val Cont []) : Expr Val Cont [] :=
  .let_ (fbOp2 (.add i64) (.var hp) (.imm off)) fun p => .load i64 (.var p.1) k
private noncomputable abbrev fIdx (base idx : Arg Val i64)
    (k : Tup Val [i64] → Expr Val Cont []) : Expr Val Cont [] :=
  .let_ (fbOp2 (.mul i64) idx (.imm 4#64)) fun o => .let_ (fbOp2 (.add i64) base (.var o.1)) k
private noncomputable abbrev fShl1 (x : Val i64)
    (k : Tup Val [i64] → Expr Val Cont []) : Expr Val Cont [] :=
  .let_ (fbOp1 (.sext 32 64) (.imm 1#32)) fun s => .let_ (fbOp2 (.shl i64) (.var x) (.var s.1)) k
private noncomputable abbrev fLshr1 (x : Val i64)
    (k : Tup Val [i64] → Expr Val Cont []) : Expr Val Cont [] :=
  .let_ (fbOp1 (.sext 32 64) (.imm 1#32)) fun s => .let_ (fbOp2 (.lshr i64) (.var x) (.var s.1)) k

private noncomputable def fbrValSgnAst (vals idx : Val i64) (o : CmpOp)
    (e₁ e₂ : Expr Val Cont []) : Expr Val Cont [] :=
  .let_ (fbOp2 (.add i64) (.var vals) (.var idx)) fun pa => .load i8 (.var pa.1) fun v =>
  .let_ (fbOp1 (.trunc 32 8) (.imm 0#32)) fun pz =>
  .let_ (fbOp1 (.sext 8 32) (.var v)) fun sv => .let_ (fbOp1 (.sext 8 32) (.var pz.1)) fun sz =>
  .let_ (fbOp2 (.cmp o i32 .bool rfl) (.var sv.1) (.var sz.1)) fun c => .jnz (.var c.1) e₁ e₂

private noncomputable def fbrLfixAst (vals lvl l : Val i64) (prop_done : Bool)
    (J : Cont [.bool]) : Expr Val Cont [] :=
  fLshr1 l fun sh => fIdx (.var lvl) (.var sh.1) fun lp => .load i32 (.var lp.1) fun ld =>
  .let_ (fbOp2 (.cmp .eq i32 .bool rfl) (.var ld) (.imm 0#32)) fun c0 =>
  .jnz (.var c0.1)
    (fbrValSgnAst vals l .sgt (.jump J (.imm true, ()))
      (.jnz (.var prop_done)
        (fbrValSgnAst vals l .slt (.jump J (.imm true, ())) (.jump J (.imm false, ())))
        (.jump J (.imm false, ()))))
    (.jump J (.imm false, ()))

private noncomputable def fbrOfixAst (vals lvl nlits : Val i64) (ot : Val i32) (prop_done : Bool)
    (J : Cont [.bool]) : Expr Val Cont [] :=
  .let_ (fbOp1 (.zext 32 64) (.var ot)) fun oz =>
  .let_ (fbOp2 (.cmp .ult i64 .bool rfl) (.var oz.1) (.var nlits)) fun clt =>
  .jnz (.var clt.1)
    (.let_ (fbOp2 (.lshr i32) (.var ot) (.imm 1#32)) fun os =>
     .let_ (fbOp1 (.zext 32 64) (.var os.1)) fun osz =>
     fIdx (.var lvl) (.var osz.1) fun lp => .load i32 (.var lp.1) fun ld =>
     .let_ (fbOp2 (.cmp .eq i32 .bool rfl) (.var ld) (.imm 0#32)) fun c0 =>
     .jnz (.var c0.1)
       (.let_ (fbOp1 (.zext 32 64) (.var ot)) fun oz1 =>
        fbrValSgnAst vals oz1.1 .sgt (.jump J (.imm true, ()))
          (.jnz (.var prop_done)
            (.let_ (fbOp1 (.zext 32 64) (.var ot)) fun oz2 =>
             fbrValSgnAst vals oz2.1 .slt (.jump J (.imm true, ())) (.jump J (.imm false, ())))
            (.jump J (.imm false, ()))))
       (.jump J (.imm false, ())))
    (.jump J (.imm false, ()))

private noncomputable def fbrBinBodyAst (hp vals lvl fl wstk cv l p q : Val i64)
    (w0 ot : Val i32) (lfix ofix : Bool) (JB : Cont [i64, i64]) : Expr Val Cont [] :=
  .group (sig := [[i64]]) (fun _ => Blocks.cons (fun p2 =>
      .let_ (fbOp2 (.add i64) (.var p) (.imm 1#64)) fun p1 => .jump JB (.var p1.1, .var p2.1, ()))
      Blocks.nil) fun Jq =>
  .group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
      .group (sig := [[]]) (fun _ => Blocks.cons (fun _ => .jump Jq.1 (.var q, ())) Blocks.nil)
        fun Jn => fbDelBinAst hp l ot vals fl lvl cv Jn.1) Blocks.nil) fun Jd =>
  .jnz (.var lfix) (.jump Jd.1 ()) (.jnz (.var ofix) (.jump Jd.1 ())
    (fIdx (.var wstk) (.var q) fun pa => .store (t := i32) (.var w0) (.var pa.1)
      (.let_ (fbOp2 (.add i64) (.var q) (.imm 1#64)) fun q1 => .jump Jq.1 (.var q1.1, ()))))

private noncomputable def fbrSt2Ast (wstk q : Val i64) (w0 cr : Val i32)
    (Js : Cont [i64]) : Expr Val Cont [] :=
  fIdx (.var wstk) (.var q) fun pa0 => .store (t := i32) (.var w0) (.var pa0.1)
    (.let_ (fbOp2 (.add i64) (.var q) (.imm 1#64)) fun q1 =>
     fIdx (.var wstk) (.var q1.1) fun pa1 => .store (t := i32) (.var cr) (.var pa1.1)
       (.let_ (fbOp2 (.add i64) (.var q) (.imm 2#64)) fun q2 => .jump Js (.var q2.1, ())))

private noncomputable def fbrLargeAst (keep_before wstk p q endv : Val i64) (w0 : Val i32)
    (lfix : Bool) (JB : Cont [i64, i64]) : Expr Val Cont [] :=
  .group (sig := [[i64]]) (fun _ => Blocks.cons (fun p2 =>
      .let_ (fbOp2 (.add i64) (.var p) (.imm 2#64)) fun p1 => .jump JB (.var p1.1, .var p2.1, ()))
      Blocks.nil) fun Jq =>
  .let_ (fbOp2 (.add i64) (.var p) (.imm 1#64)) fun pp1 =>
  .let_ (fbOp2 (.cmp .ult i64 .bool rfl) (.var pp1.1) (.var endv)) fun c =>
  .jnz (.var c.1)
    (.let_ (fbOp2 (.add i64) (.var p) (.imm 1#64)) fun pp1' =>
     fIdx (.var wstk) (.var pp1'.1) fun pa => .load i32 (.var pa.1) fun crv =>
     .group (sig := [[i64]]) (fun _ => Blocks.cons (fun p3 => .jump Jq.1 (.var p3.1, ()))
       Blocks.nil) fun Js =>
       .jnz (.var lfix) (.jump Js.1 (.var q, ()))
         (.let_ (fbOp2 (.cmp .ugt i64 .bool rfl) (.var keep_before) (.imm 0#64)) fun ck =>
          .jnz (.var ck.1)
            (.let_ (fbOp1 (.zext 32 64) (.var crv)) fun crz =>
             .let_ (fbOp2 (.cmp .ult i64 .bool rfl) (.var crz.1) (.var keep_before)) fun cc =>
             .jnz (.var cc.1) (fbrSt2Ast wstk q w0 crv Js.1) (.jump Js.1 (.var q, ())))
            (.jump Js.1 (.var q, ()))))
    (.jump Jq.1 (.var q, ()))

private noncomputable def fbrKLoopAst (wstk endv q : Val i64) (cont : Expr Val Cont []) :
    Expr Val Cont [] :=
  .group (sig := [[i64]]) (fun Js => Blocks.cons (fun pk =>
      .let_ (fbOp2 (.cmp .ult i64 .bool rfl) (.var pk.1) (.var endv)) fun c =>
      .jnz (.var c.1)
        (fIdx (.var wstk) (.var pk.1) fun pa => .store (t := i32) (.imm 0xFFFFFFFF#32) (.var pa.1)
          (.let_ (fbOp2 (.add i64) (.var pk.1) (.imm 1#64)) fun k1 => .jump Js.1 (.var k1.1, ())))
        cont) Blocks.nil) fun Js => .jump Js.1 (.var q, ())

private noncomputable def fbrLKeepAst (hp wvec l off endv q : Val i64) (JL : Cont [i64]) :
    Expr Val Cont [] :=
  fShl1 l fun sl => .let_ (fbOp2 (.add i64) (.var sl.1) (.imm 1#64)) fun idx =>
  fIdx (.var wvec) (.var idx.1) fun wp_a =>
  .let_ (fbOp2 (.sub i64) (.var q) (.var off)) fun d =>
  .let_ (fbOp1 (.trunc 64 32) (.var d.1)) fun d32 =>
  .store (t := i32) (.var d32.1) (.var wp_a.1)
    (fLd64 hp 464#64 fun ld => .let_ (fbOp2 (.sub i64) (.var endv) (.var q)) fun rem =>
     .let_ (fbOp2 (.add i64) (.var ld) (.var rem.1)) fun nwu =>
     .let_ (fbOp2 (.add i64) (.var hp) (.imm 464#64)) fun pwu2 =>
     .store (t := i64) (.var nwu.1) (.var pwu2.1)
       (.let_ (fbOp2 (.add i64) (.var l) (.imm 1#64)) fun l1 => .jump JL (.var l1.1, ())))

private noncomputable def fbrDefragAst (hp : Val i64) : Expr Val Cont [] :=
  .group (sig := [[]]) (fun _ => Blocks.cons (fun _ => .ret ()) Blocks.nil) fun Js =>
  .group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
      fLd64 hp 464#64 fun ld1 => .let_ (fbOp2 (.mul i64) (.var ld1) (.imm 4#64)) fun m1 =>
      fLd64 hp 56#64 fun ld2 => .let_ (fbOp2 (.mul i64) (.var ld2) (.imm 3#64)) fun m2 =>
      .let_ (fbOp2 (.cmp .uge i64 .bool rfl) (.var m1.1) (.var m2.1)) fun c =>
      .jnz (.var c.1)
        (.call (as := [i64]) (bs := []) "kissat_defrag_vectors_impl" (.var hp, ())
          fun _ => .jump Js.1 ())
        (.jump Js.1 ())) Blocks.nil) fun Jd =>
  fLd64 hp 56#64 fun ld1 =>
  .let_ (fbOp2 (.cmp .ugt i64 .bool rfl) (.var ld1) (.imm 262144#64)) fun c1 =>
  .jnz (.var c1.1) (.jump Jd.1 ())
    (fLd64 hp 56#64 fun ld2 => .let_ (fbOp2 (.mul i64) (.var ld2) (.imm 4#64)) fun m1 =>
     fLd64 hp 40#64 fun ld3 => .let_ (fbOp2 (.mul i64) (.var ld3) (.imm 3#64)) fun m2 =>
     .let_ (fbOp2 (.cmp .uge i64 .bool rfl) (.var m1.1) (.var m2.1)) fun c2 =>
     .jnz (.var c2.1) (.jump Jd.1 ()) (.jump Js.1 ()))

private noncomputable def fbrPLoopAst
    (hp keep_before cv nlits vals lvl fl wvec wstk l off endv : Val i64)
    (prop_done lfix : Bool) (JL : Cont [i64]) : Expr Val Cont [] :=
  .group (sig := [[i64, i64]]) (fun Jp => Blocks.cons (fun pq =>
      .let_ (fbOp2 (.cmp .ult i64 .bool rfl) (.var pq.1) (.var endv)) fun c =>
      .jnz (.var c.1)
        (fIdx (.var wstk) (.var pq.1) fun a => .load i32 (.var a.1) fun w0 =>
         .group (sig := [[i64, i64]])
           (fun _ => Blocks.cons (fun x => .jump Jp.1 (.var x.1, .var x.2.1, ())) Blocks.nil)
           fun JB =>
           .let_ (fbOp2 (.and i32) (.var w0) (.imm 0x80000000#32)) fun flg =>
           .let_ (fbOp2 (.cmp .ne i32 .bool rfl) (.var flg.1) (.imm 0#32)) fun cb =>
           .jnz (.var cb.1)
             (.let_ (fbOp2 (.and i32) (.var w0) (.imm 0x7FFFFFFF#32)) fun ot =>
              .group (sig := [[.bool]]) (fun _ => Blocks.cons (fun pof =>
                fbrBinBodyAst hp vals lvl fl wstk cv l pq.1 pq.2.1 w0 ot.1 lfix pof.1 JB.1)
                Blocks.nil) fun Jo => fbrOfixAst vals lvl nlits ot.1 prop_done Jo.1)
             (fbrLargeAst keep_before wstk pq.1 pq.2.1 endv w0 lfix JB.1))
        (fbrKLoopAst wstk endv pq.2.1 (fbrLKeepAst hp wvec l off endv pq.2.1 JL))) Blocks.nil)
    fun Jp => .jump Jp.1 (.var off, .var off, ())

private noncomputable def fbrOuterLoopAst
    (hp keep_before cv nlits vals lvl fl wvec wstk : Val i64) (prop_done : Bool) :
    Expr Val Cont [] :=
  .group (sig := [[i64]]) (fun JL => Blocks.cons (fun pl =>
      .let_ (fbOp2 (.cmp .ult i64 .bool rfl) (.var pl.1) (.var nlits)) fun c =>
      .jnz (.var c.1)
        (fShl1 pl.1 fun l0 => fIdx (.var wvec) (.var l0.1) fun a0 => .load i32 (.var a0.1) fun v0 =>
         .let_ (fbOp1 (.zext 32 64) (.var v0)) fun off =>
         fShl1 pl.1 fun l1 => .let_ (fbOp2 (.add i64) (.var l1.1) (.imm 1#64)) fun l1p =>
         fIdx (.var wvec) (.var l1p.1) fun a1 => .load i32 (.var a1.1) fun v1 =>
         .let_ (fbOp1 (.zext 32 64) (.var v1)) fun sz =>
         .let_ (fbOp2 (.cmp .eq i64 .bool rfl) (.var sz.1) (.imm 0#64)) fun cz =>
         .jnz (.var cz.1)
           (.let_ (fbOp2 (.add i64) (.var pl.1) (.imm 1#64)) fun l2 => .jump JL.1 (.var l2.1, ()))
           (.group (sig := [[.bool]]) (fun _ => Blocks.cons (fun plf =>
               .let_ (fbOp2 (.add i64) (.var off.1) (.var sz.1)) fun endv =>
               fbrPLoopAst hp keep_before cv nlits vals lvl fl wvec wstk pl.1 off.1 endv.1
                 prop_done plf.1 JL.1) Blocks.nil)
             fun Jl => fbrLfixAst vals lvl pl.1 prop_done Jl.1))
        (fbrDefragAst hp)) Blocks.nil) fun JL => .jump JL.1 (.imm 0#64, ())

private noncomputable def fbrMainAst (hp keep_before : Val i64) : Expr Val Cont [] :=
  fLd64 hp 776#64 fun cv => fShl1 cv fun nl =>
  fLd64 hp 64#64 fun va => fLd64 hp 80#64 fun lv => fLd64 hp 800#64 fun fp =>
  fLd64 hp 104#64 fun wv => fLd64 hp 120#64 fun ws =>
  fLd64 hp 152#64 fun pr => fLd64 hp 144#64 fun te =>
  .let_ (fbOp2 (.cmp .uge i64 .bool rfl) (.var pr) (.var te)) fun pd =>
  fbrOuterLoopAst hp keep_before cv nl.1 va lv fp wv ws pd.1

/-! ## 2. Fused `O(1)` Head-Step & Phase-AST Combinators -/

section HeadKit
variable {Γ : Env} {Q : Post []} {X : XPost} {hp wu nb : BitVec 64} {h : FullHdr}
  {vals : List (BitVec 8)} {lvl fl wvec wstk wsort : List (BitVec 32)} {R : Mem 64 → Prop}
  {m : Mem 64}

private theorem fbr_ld_hdr {off : Nat} {val : BitVec 64} {k : Val i64 → Expr Val Cont []}
    (hoff : off + 8 ≤ 1152)
    (hslice : (((h.set_wusable wu).set_num_binary nb).toBytes.drop off).take 8 =
      Int.toBytes 8 val.toInt)
    (hm : FbMem hp h wu nb vals lvl fl wvec wstk wsort R m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (fLd64 hp (BitVec.ofNat 64 off) k) m :=
  head_wp_add rfl rfl ⟨val,
    fbr_ld_l3 hm fun a => fbr_ld_l3 a fun a => fbr_ld_l a (fbr_hdr_ld_base hoff hslice), hk⟩
private theorem fbr_ld_vals {idx : BitVec 64} {n : Nat} {k : Val i8 → Expr Val Cont []}
    (hn : idx.toNat = n) (hlt : n < vals.length)
    (hm : FbMem hp h wu nb vals lvl fl wvec wstk wsort R m) (hk : wp Γ Q X (k (vals[n]'hlt)) m) :
    wp Γ Q X (.let_ (fbOp2 (.add i64) (.var h.values) (.var idx)) fun p =>
      .load i8 (.var p.1) k) m :=
  head_wp_add rfl rfl ⟨vals[n]'hlt, (fbr_addr1 hn).symm ▸
    fbr_ld_l3 hm fun a => fbr_ld_l3 a fun a => fbr_ld_r (t := i8) (by decide) hlt a, hk⟩
private theorem fbr_ld_lvl {idx : BitVec 64} {n : Nat} {k : Val i32 → Expr Val Cont []}
    (hn : idx.toNat = n) (hlt : n < lvl.length)
    (hm : FbMem hp h wu nb vals lvl fl wvec wstk wsort R m) (hk : wp Γ Q X (k (lvl[n]'hlt)) m) :
    wp Γ Q X (fIdx (.var h.level) (.var idx) fun p => .load i32 (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl ⟨lvl[n]'hlt, (fbr_addr4 hn).symm ▸
    fbr_ld_l3 hm fun a => fbr_ld_l a fun a => fbr_ld_l a fun a =>
      fbr_ld_r (t := i32) (by decide) hlt a, hk⟩
private theorem fbr_ld_wvec {idx : BitVec 64} {n : Nat} {k : Val i32 → Expr Val Cont []}
    (hn : idx.toNat = n) (hlt : n < wvec.length)
    (hm : FbMem hp h wu nb vals lvl fl wvec wstk wsort R m) (hk : wp Γ Q X (k (wvec[n]'hlt)) m) :
    wp Γ Q X (fIdx (.var h.watch_vec) (.var idx) fun p => .load i32 (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl ⟨wvec[n]'hlt, (fbr_addr4 hn).symm ▸
    fbr_ld_l3 hm fun a => fbr_ld_r (t := i32) (by decide) hlt a, hk⟩
private theorem fbr_ld_wstk {idx : BitVec 64} {n : Nat} {k : Val i32 → Expr Val Cont []}
    (hn : idx.toNat = n) (hlt : n < wstk.length)
    (hm : FbMem hp h wu nb vals lvl fl wvec wstk wsort R m) (hk : wp Γ Q X (k (wstk[n]'hlt)) m) :
    wp Γ Q X (fIdx (.var h.watch_stk) (.var idx) fun p => .load i32 (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl ⟨wstk[n]'hlt, (fbr_addr4 hn).symm ▸
    fbr_ld_l hm fun a => fbr_ld_l a fun a => fbr_ld_r (t := i32) (by decide) hlt a, hk⟩
private theorem fbr_st_wstk {idx : BitVec 64} {n : Nat} {v : Arg Val i32} {k : Expr Val Cont []}
    (hn : idx.toNat = n) (hlt : n < wstk.length)
    (hm : FbMem hp h wu nb vals lvl fl wvec wstk wsort R m)
    (hk : ∀ m', FbMem hp h wu nb vals lvl fl wvec (wstk.set n v.val) wsort R m' → wp Γ Q X k m') :
    wp Γ Q X (fIdx (.var h.watch_stk) (.var idx) fun p => .store (t := i32) v (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    let hs := fbr_st_l hm fun a => fbr_st_l a fun a => fbr_st_r (t := i32) v.val (by decide) hlt a
    ⟨(fbr_addr4 hn).symm ▸ hs.1, hk _ ((fbr_addr4 hn).symm ▸ hs.2)⟩
private theorem fbr_shl1 {x : BitVec 64} {k : Tup Val [i64] → Expr Val Cont []}
    (hk : wp Γ Q X (k (x <<< (1 : Nat), ())) m) : wp Γ Q X (fShl1 x k) m :=
  head_wp_sext rfl (by decide) <| head_wp_shl_imm (va := x) rfl rfl hk
private theorem fbr_lshr1 {x : BitVec 64} {k : Tup Val [i64] → Expr Val Cont []}
    (hk : wp Γ Q X (k (x >>> (1 : Nat), ())) m) : wp Γ Q X (fLshr1 x k) m :=
  head_wp_sext rfl (by decide) <| head_wp_lshr_imm (va := x) rfl rfl hk
private theorem fbr_jump_add {J : Cont [i64]} {n k : Nat}
    (h : J (BitVec.ofNat 64 (n + k), ()) m) :
    wp Γ Q X (.let_ (fbOp2 (.add i64) (.var (BitVec.ofNat 64 n)) (.imm (BitVec.ofNat 64 k)))
      fun p => .jump J (.var p.1, ())) m :=
  head_wp_add rfl rfl <| head_wp_jump rfl (congrArg (·, ()) (fbr_add_ofNat n k)) h
private theorem fbr_jump2_add {J : Cont [i64, i64]} {n k : Nat} {x : BitVec 64}
    (h : J (BitVec.ofNat 64 (n + k), x, ()) m) :
    wp Γ Q X (.let_ (fbOp2 (.add i64) (.var (BitVec.ofNat 64 n)) (.imm (BitVec.ofNat 64 k)))
      fun p => .jump J (.var p.1, .var x, ())) m :=
  head_wp_add rfl rfl <| head_wp_jump rfl (congrArg (fun a => (a, x, ())) (fbr_add_ofNat n k)) h
private theorem fbr_jnz_ult {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont []} (ha : a.val = va) (hb : b.val = vb)
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (fbOp2 (.cmp .ult (.bits n) .bool rfl) a b) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ult ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem fbr_jnz_ugt {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont []} (ha : a.val = va) (hb : b.val = vb)
    (hT : vb.toNat < va.toNat → wp Γ Q X e₁ m) (hF : va.toNat ≤ vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (fbOp2 (.cmp .ugt (.bits n) .bool rfl) a b) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ugt ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem fbr_jnz_eq {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont []} (ha : a.val = va) (hb : b.val = vb)
    (hT : va = vb → wp Γ Q X e₁ m) (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (fbOp2 (.cmp .eq (.bits n) .bool rfl) a b) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_eq ha hb <| head_wp_jnz rfl
    (fun ht => hT (beq_iff_eq.mp ht)) (fun hf => hF (beq_eq_false_iff_ne.mp hf))
private theorem fbr_jnz_and_ne0 {w mask : BitVec 32} {e₁ e₂ : Expr Val Cont []}
    (hT : (w &&& mask) ≠ 0#32 → wp Γ Q X e₁ m) (hF : (w &&& mask) = 0#32 → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (fbOp2 (.and i32) (.var w) (.imm mask)) fun p =>
      .let_ (fbOp2 (.cmp .ne i32 .bool rfl) (.var p.1) (.imm 0#32)) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_and rfl rfl <| head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (bne_iff_ne.mp ht)) (fun hf => hF (bne_eq_false_iff_eq.mp hf))

private theorem fbr_ld_off_sz_jnz {l : Nat} {eZ : Expr Val Cont []}
    {eNZ : Tup Val [i64] → Tup Val [i64] → Expr Val Cont []}
    (h2l : (BitVec.ofNat 64 l <<< (1 : Nat)).toNat = 2 * l)
    (h2l1 : (BitVec.ofNat 64 l <<< (1 : Nat) + 1#64).toNat = 2 * l + 1)
    (h2l_lt : 2 * l < wvec.length) (h2l1_lt : 2 * l + 1 < wvec.length)
    (hm : FbMem hp h wu nb vals lvl fl wvec wstk wsort R m)
    (hZ : (wvec[2 * l + 1]'h2l1_lt).setWidth 64 = 0#64 → wp Γ Q X eZ m)
    (hNZ : (wvec[2 * l + 1]'h2l1_lt).setWidth 64 ≠ 0#64 →
      wp Γ Q X (eNZ ((wvec[2 * l]'h2l_lt).setWidth 64, ())
        ((wvec[2 * l + 1]'h2l1_lt).setWidth 64, ())) m) :
    wp Γ Q X
      (fShl1 (BitVec.ofNat 64 l) fun l0 => fIdx (.var h.watch_vec) (.var l0.1) fun a0 =>
       .load i32 (.var a0.1) fun v0 => .let_ (fbOp1 (.zext 32 64) (.var v0)) fun off =>
       fShl1 (BitVec.ofNat 64 l) fun l1 => .let_ (fbOp2 (.add i64) (.var l1.1) (.imm 1#64)) fun p =>
       fIdx (.var h.watch_vec) (.var p.1) fun a1 => .load i32 (.var a1.1) fun v1 =>
       .let_ (fbOp1 (.zext 32 64) (.var v1)) fun sz =>
       .let_ (fbOp2 (.cmp .eq i64 .bool rfl) (.var sz.1) (.imm 0#64)) fun c =>
       .jnz (.var c.1) eZ (eNZ off sz)) m :=
  fbr_shl1 <| fbr_ld_wvec h2l h2l_lt hm <| head_wp_zext rfl (by decide) <|
    fbr_shl1 <| head_wp_add rfl rfl <| fbr_ld_wvec h2l1 h2l1_lt hm <|
    head_wp_zext rfl (by decide) <| fbr_jnz_eq rfl rfl hZ hNZ

private theorem fbr_ld_w0_branch {p : Nat} {Jp : Cont [i64, i64]}
    {eB : Val i32 → Tup Cont [[i64, i64]] → Tup Val [i32] → Expr Val Cont []}
    {eL : Val i32 → Tup Cont [[i64, i64]] → Expr Val Cont []}
    (hp_n : (BitVec.ofNat 64 p).toNat = p) (hp_w : p < wstk.length)
    (hm : FbMem hp h wu nb vals lvl fl wvec wstk wsort R m)
    (hB : ∀ JB : Cont [i64, i64], (∀ xs m', Jp xs m' → JB xs m') →
      ((wstk[p]'hp_w) &&& 0x80000000#32) ≠ 0#32 →
      wp Γ Q X (eB (wstk[p]'hp_w) (JB, ()) ((wstk[p]'hp_w) &&& 0x7FFFFFFF#32, ())) m)
    (hL : ∀ JB : Cont [i64, i64], (∀ xs m', Jp xs m' → JB xs m') →
      ((wstk[p]'hp_w) &&& 0x80000000#32) = 0#32 →
      wp Γ Q X (eL (wstk[p]'hp_w) (JB, ())) m) :
    wp Γ Q X
      (fIdx (.var h.watch_stk) (.var (BitVec.ofNat 64 p)) fun a => .load i32 (.var a.1) fun w0 =>
       .group (sig := [[i64, i64]])
         (fun _ => Blocks.cons (fun x => .jump Jp (.var x.1, .var x.2.1, ())) Blocks.nil) fun JB =>
         .let_ (fbOp2 (.and i32) (.var w0) (.imm 0x80000000#32)) fun flg =>
         .let_ (fbOp2 (.cmp .ne i32 .bool rfl) (.var flg.1) (.imm 0#32)) fun c =>
         .jnz (.var c.1)
           (.let_ (fbOp2 (.and i32) (.var w0) (.imm 0x7FFFFFFF#32)) fun ot => eB w0 JB ot)
           (eL w0 JB)) m :=
  fbr_ld_wstk hp_n hp_w hm <| wp_join_group (fun xs m' => Jp xs m') (fun _ _ _ h => h)
    fun JB hJB => fbr_jnz_and_ne0 (fun hbin => head_wp_and rfl rfl (hB JB hJB hbin))
      (fun hlg => hL JB hJB hlg)

private theorem fbr_val_sgn_wp {idx : BitVec 64} {n : Nat} {o : CmpOp}
    {e₁ e₂ : Expr Val Cont []} (hn : idx.toNat = n) (hlt : n < vals.length)
    (hm : FbMem hp h wu nb vals lvl fl wvec wstk wsort R m)
    (hT : wp Γ Q X e₁ m) (hF : wp Γ Q X e₂ m) :
    wp Γ Q X (fbrValSgnAst h.values idx o e₁ e₂) m := by
  unfold fbrValSgnAst
  exact fbr_ld_vals hn hlt hm <| head_wp_trunc rfl (by decide) <| head_wp_sext rfl (by decide) <|
    head_wp_sext rfl (by decide) <| head_wp_cmp_bits rfl rfl <|
    head_wp_jnz rfl (fun _ => hT) (fun _ => hF)

private theorem fbr_lfix_wp {l : Nat} {prop_done : Bool} {J : Cont [.bool]}
    (hl64 : l < 2 ^ 64) (hl_v : l < vals.length) (hl_lvl : l / 2 < lvl.length)
    (hm : FbMem hp h wu nb vals lvl fl wvec wstk wsort R m) (hJ : ∀ b : Bool, J (b, ()) m) :
    wp Γ Q X (fbrLfixAst h.values h.level (BitVec.ofNat 64 l) prop_done J) m := by
  unfold fbrLfixAst; have hl_n := fbr_ofNat64_toNat hl64
  have hsh : (BitVec.ofNat 64 l >>> (1 : Nat)).toNat = l / 2 := (fbr_shr1_64 _).trans (by rw [hl_n])
  exact fbr_lshr1 <| fbr_ld_lvl hsh hl_lvl hm <| head_wp_cmp_eq rfl rfl <|
    head_wp_jnz rfl (fun _ => fbr_val_sgn_wp hl_n hl_v hm (head_wp_jump rfl rfl (hJ true))
      (head_wp_jnz rfl (fun _ => fbr_val_sgn_wp hl_n hl_v hm
        (head_wp_jump rfl rfl (hJ true)) (head_wp_jump rfl rfl (hJ false)))
        (fun _ => head_wp_jump rfl rfl (hJ false))))
      (fun _ => head_wp_jump rfl rfl (hJ false))

private theorem fbr_ofix_wp {ot : BitVec 32} {nlits : BitVec 64} {prop_done : Bool}
    {J : Cont [.bool]} (ho_v : ot.toNat < vals.length) (ho_lvl : ot.toNat / 2 < lvl.length)
    (hm : FbMem hp h wu nb vals lvl fl wvec wstk wsort R m) (hJ : ∀ b : Bool, J (b, ()) m) :
    wp Γ Q X (fbrOfixAst h.values h.level nlits ot prop_done J) m := by
  unfold fbrOfixAst
  have hsh : ((ot >>> (1 : Nat)).setWidth 64).toNat = ot.toNat / 2 :=
    (fbr_z64 _).trans (fbr_shr1_32 ot)
  exact head_wp_zext rfl (by decide) <| head_wp_cmp_ult rfl rfl <|
    head_wp_jnz rfl (fun _ => head_wp_lshr_imm (va := ot) rfl rfl <|
      head_wp_zext rfl (by decide) <| fbr_ld_lvl hsh ho_lvl hm <| head_wp_cmp_eq rfl rfl <|
      head_wp_jnz rfl (fun _ => head_wp_zext rfl (by decide) <|
        fbr_val_sgn_wp (fbr_z64 ot) ho_v hm (head_wp_jump rfl rfl (hJ true))
          (head_wp_jnz rfl (fun _ => head_wp_zext rfl (by decide) <|
            fbr_val_sgn_wp (fbr_z64 ot) ho_v hm
              (head_wp_jump rfl rfl (hJ true)) (head_wp_jump rfl rfl (hJ false)))
            (fun _ => head_wp_jump rfl rfl (hJ false))))
        (fun _ => head_wp_jump rfl rfl (hJ false)))
      (fun _ => head_wp_jump rfl rfl (hJ false))

private theorem fbr_bin_step {l p q : Nat} {w0 : BitVec 32} {lfix ofix : Bool}
    {JB : Cont [i64, i64]}
    (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat) (hmx : h.max_vars.toNat < 2 * 2 ^ 28)
    (hval : vals.length = 2 * h.max_vars.toNat) (hlvl : lvl.length = h.max_vars.toNat)
    (hfl : fl.length = h.max_vars.toNat)
    (hq_n : (BitVec.ofNat 64 q).toNat = q) (hq_w : q < wstk.length)
    (hm : FbMem hp h wu nb vals lvl fl wvec wstk wsort R m)
    (hDel : ∀ nb' fl' mN, fl'.length = h.max_vars.toNat →
      FbMem hp h wu nb' vals lvl fl' wvec wstk wsort R mN →
      JB (BitVec.ofNat 64 (p + 1), BitVec.ofNat 64 q, ()) mN)
    (hKeep : ∀ m', FbMem hp h wu nb vals lvl fl wvec (wstk.set q w0) wsort R m' →
      JB (BitVec.ofNat 64 (p + 1), BitVec.ofNat 64 (q + 1), ()) m') :
    wp Γ Q X (fbrBinBodyAst hp h.values h.level h.flags h.watch_stk h.cur_vars
      (BitVec.ofNat 64 l) (BitVec.ofNat 64 p) (BitVec.ofNat 64 q) w0 (w0 &&& 0x7FFFFFFF#32)
      lfix ofix JB) m := by
  unfold fbrBinBodyAst
  exact wp_join_group (fun args mQ => JB (BitVec.ofNat 64 (p + 1), args.1, ()) mQ)
    (fun _ _ _ h => fbr_jump2_add h) fun Jq hJq =>
    wp_join0 (fun mD => m = mD)
      (fun _ _ hmD => hmD ▸ wp_join0 (fun mN => Jq (BitVec.ofNat 64 q, ()) mN)
        (fun _ _ h => h) fun _ hJn =>
        fb_del_bin_wp hcv hmx hval hlvl hfl (fbMem_to_flush hm) fun nb' fl' mN hfl' hmN =>
          hJn mN <| hJq _ mN <| hDel nb' fl' mN hfl' (fbMem_of_flush hmN))
      fun _ hJd => head_wp_jnz rfl (fun _ => head_wp_jump rfl rfl (hJd m rfl)) fun _ =>
        head_wp_jnz rfl (fun _ => head_wp_jump rfl rfl (hJd m rfl)) fun _ =>
        fbr_st_wstk (v := .var w0) hq_n hq_w hm fun m' hm' =>
          fbr_jump_add <| hJq _ m' <| hKeep m' hm'

private theorem fbr_st_wstk2_jump {q : Nat} {w0 cr : BitVec 32} {Js : Cont [i64]}
    (hq_n : (BitVec.ofNat 64 q).toNat = q) (hq1_n : (BitVec.ofNat 64 q + 1#64).toNat = q + 1)
    (hq_w : q < wstk.length) (hq1_w : q + 1 < wstk.length)
    (hm : FbMem hp h wu nb vals lvl fl wvec wstk wsort R m)
    (hk : ∀ m', FbMem hp h wu nb vals lvl fl wvec ((wstk.set q w0).set (q + 1) cr) wsort R m' →
      Js (BitVec.ofNat 64 (q + 2), ()) m') :
    wp Γ Q X (fbrSt2Ast h.watch_stk (BitVec.ofNat 64 q) w0 cr Js) m := by
  unfold fbrSt2Ast
  exact fbr_st_wstk (v := .var w0) hq_n hq_w hm fun _ hm2 => head_wp_add rfl rfl <|
    fbr_st_wstk (v := .var cr) hq1_n (List.length_set.symm ▸ hq1_w) hm2 fun m3 hm3 =>
      fbr_jump_add (hk m3 hm3)

private theorem fbr_large_step {p q : Nat} {keep_before endv : BitVec 64} {w0 cr : BitVec 32}
    {lfix : Bool} {JB : Cont [i64, i64]}
    (hp1_n : (BitVec.ofNat 64 p + 1#64).toNat = p + 1) (hp1_w : p + 1 < wstk.length)
    (hcr_eq : wstk[p + 1]'hp1_w = cr)
    (hq_n : (BitVec.ofNat 64 q).toNat = q) (hq1_n : (BitVec.ofNat 64 q + 1#64).toNat = q + 1)
    (hq_w : q < wstk.length) (hq1_w : q + 1 < wstk.length)
    (hm : FbMem hp h wu nb vals lvl fl wvec wstk wsort R m)
    (hSkip : JB (BitVec.ofNat 64 (p + 2), BitVec.ofNat 64 q, ()) m)
    (hKeep : cr.toNat < keep_before.toNat → ∀ m',
      FbMem hp h wu nb vals lvl fl wvec ((wstk.set q w0).set (q + 1) cr) wsort R m' →
      JB (BitVec.ofNat 64 (p + 2), BitVec.ofNat 64 (q + 2), ()) m') :
    wp Γ Q X (fbrLargeAst keep_before h.watch_stk (BitVec.ofNat 64 p) (BitVec.ofNat 64 q)
      endv w0 lfix JB) m := by
  unfold fbrLargeAst
  refine wp_join_group (fun args mK => JB (BitVec.ofNat 64 (p + 2), args.1, ()) mK)
    (fun _ _ _ h => fbr_jump2_add h) fun Jq hJq => ?_
  have hSk : Jq (BitVec.ofNat 64 q, ()) m := hJq _ m hSkip
  refine head_wp_add rfl rfl <|
    fbr_jnz_ult rfl rfl (fun _ => ?_) (fun _ => head_wp_jump rfl rfl hSk)
  refine head_wp_add rfl rfl <| fbr_ld_wstk hp1_n hp1_w hm ?_
  rw [hcr_eq]
  refine wp_join_group (fun args mK => Jq args mK) (fun _ _ _ h => h) fun Js hJs => ?_
  have hSkS : Js (BitVec.ofNat 64 q, ()) m := hJs _ m hSk
  exact head_wp_jnz rfl (fun _ => head_wp_jump rfl rfl hSkS) fun _ =>
    fbr_jnz_ugt rfl rfl (fun _ => head_wp_zext rfl (by decide) <| fbr_jnz_ult rfl rfl
      (fun hkp => fbr_st_wstk2_jump hq_n hq1_n hq_w hq1_w hm fun m3 hm3 =>
        hJs _ m3 <| hJq _ m3 <| hKeep (fbr_z64 cr ▸ hkp) m3 hm3)
      (fun _ => head_wp_jump rfl rfl hSkS))
      (fun _ => head_wp_jump rfl rfl hSkS)

private theorem fbr_k_loop {off sz q : Nat} {endv : BitVec 64} {cont : Expr Val Cont []}
    (hwc : h.wcap.toNat < 2 * 2 ^ 28) (hlen1 : wstk.length = h.wcap.toNat)
    (hbd_le : off + sz ≤ h.wlen.toNat) (hwle : h.wlen.toNat ≤ h.wcap.toNat)
    (hqp : q ≤ off + sz) (hend : endv.toNat = off + sz)
    (hm : FbMem hp h wu nb vals lvl fl wvec wstk wsort R m)
    (hcont : ∀ wstk2 m2, wstk2.length = h.wcap.toNat →
      (∀ idx, idx < q ∨ off + sz ≤ idx → wstk2[idx]? = wstk[idx]?) →
      FbMem hp h wu nb vals lvl fl wvec wstk2 wsort R m2 → wp Γ Q X cont m2) :
    wp Γ Q X (fbrKLoopAst h.watch_stk endv (BitVec.ofNat 64 q) cont) m := by
  unfold fbrKLoopAst
  have hbd_wc : off + sz ≤ h.wcap.toNat := Nat.le_trans hbd_le hwle
  have hbd64 : off + sz < 2 ^ 64 := fbr_lt29_lt64 (Nat.lt_of_le_of_lt hbd_wc hwc)
  refine wp_while_state1 (t := i64) (α := Nat) (fun k => BitVec.ofNat 64 k) (fun k => off + sz - k)
    (fun k m2 => ∃ wstk2, q ≤ k ∧ k ≤ off + sz ∧ wstk2.length = h.wcap.toNat ∧
      (∀ idx, idx < q ∨ off + sz ≤ idx → wstk2[idx]? = wstk[idx]?) ∧
      FbMem hp h wu nb vals lvl fl wvec wstk2 wsort R m2)
    (fun _ hJ => head_wp_jump rfl rfl <|
      hJ q m ⟨wstk, Nat.le_refl q, hqp, hlen1, fun _ _ => rfl, hm⟩) ?_
  rintro _ k m2 ⟨wstk2, hqk, hke, hlen2, hout2, hm2⟩ ih; dsimp only [Blocks.get]
  have hk_n := fbr_ofNat64_toNat (Nat.lt_of_le_of_lt hke hbd64)
  refine fbr_jnz_ult rfl rfl (fun hlt => ?_) (fun _ => hcont wstk2 m2 hlen2 hout2 hm2)
  have hk_lt : k < off + sz := hk_n ▸ hend ▸ hlt
  have hk_w : k < wstk2.length := hlen2.symm ▸ Nat.lt_of_lt_of_le hk_lt hbd_wc
  refine fbr_st_wstk (v := .imm 0xFFFFFFFF#32) hk_n hk_w hm2 fun m3 hm3 =>
    fbr_jump_add <| ih (k + 1) m3 (fbr_sub_succ hk_lt) ⟨wstk2.set k 0xFFFFFFFF#32,
      Nat.le_succ_of_le hqk, Nat.succ_le_of_lt hk_lt, List.length_set.trans hlen2,
      fun idx hidx => by
        have hne : k ≠ idx := hidx.elim
          (fun hi => Nat.ne_of_gt (Nat.lt_of_lt_of_le hi hqk))
          (fun hi => Nat.ne_of_lt (Nat.lt_of_lt_of_le hk_lt hi))
        rw [List.getElem?_set_ne hne]; exact hout2 idx hidx, hm3⟩

private theorem fbr_l_keep_step {l off sz q : Nat} {JL : Cont [i64]}
    {h2l_lt : 2 * l < wvec.length} {h2l1_lt : 2 * l + 1 < wvec.length}
    (h2l1_n : (BitVec.ofNat 64 l <<< (1 : Nat) + 1#64).toNat = 2 * l + 1)
    (hqbv : (BitVec.ofNat 64 q - (wvec[2 * l]'h2l_lt).setWidth 64).setWidth 32 =
      BitVec.ofNat 32 (q - off))
    (hwu_bv : (wvec[2 * l]'h2l_lt).setWidth 64 + (wvec[2 * l + 1]'h2l1_lt).setWidth 64 -
      BitVec.ofNat 64 q = BitVec.ofNat 64 (off + sz - q))
    (hm : FbMem hp h wu nb vals lvl fl wvec wstk wsort R m)
    (hJL : ∀ m', FbMem hp h (wu + BitVec.ofNat 64 (off + sz - q)) nb vals lvl fl
      (wvec.set (2 * l + 1) (BitVec.ofNat 32 (q - off))) wstk wsort R m' →
      JL (BitVec.ofNat 64 (l + 1), ()) m') :
    wp Γ Q X (fbrLKeepAst hp h.watch_vec (BitVec.ofNat 64 l) ((wvec[2 * l]'h2l_lt).setWidth 64)
      ((wvec[2 * l]'h2l_lt).setWidth 64 + (wvec[2 * l + 1]'h2l1_lt).setWidth 64)
      (BitVec.ofNat 64 q) JL) m := by
  unfold fbrLKeepAst
  refine fbr_shl1 <| head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_sub rfl rfl <| head_wp_trunc rfl (by decide) ?_
  have hs := fbr_st_l3 hm fun a =>
    fbr_st_r (t := i32) (BitVec.ofNat 32 (q - off)) (by decide) h2l1_lt a
  refine ⟨(fbr_addr4 h2l1_n).symm ▸ hs.1, ?_⟩
  have hm3 : FbMem hp h wu nb vals lvl fl (wvec.set (2 * l + 1) (BitVec.ofNat 32 (q - off)))
      wstk wsort R (storeMem m i32
        (h.watch_vec + (BitVec.ofNat 64 l <<< (1 : Nat) + 1#64) * 4#64)
        ((BitVec.ofNat 64 q - (wvec[2 * l]'h2l_lt).setWidth 64).setWidth 32)) := by
    rw [hqbv, fbr_addr4 h2l1_n]; exact hs.2
  let h0 := (h.set_wusable wu).set_num_binary nb
  refine fbr_ld_hdr (by decide) h0.slice_wusable hm3 <|
    head_wp_sub rfl rfl <| head_wp_add rfl rfl <| head_wp_add rfl rfl ?_
  have hs2 := fbr_st_l3 hm3 fun a => fbr_st_l3 a fun a => fbr_st_l a
    (fbr_hdr_st_base (h0 := h0)
      (h1 := (h.set_wusable (wu + BitVec.ofNat 64 (off + sz - q))).set_num_binary nb)
      (by decide) h0.slice_wusable (fbr_hdr_wu_upd h wu nb _))
  refine ⟨hs2.1, fbr_jump_add <| hJL _ ?_⟩
  change FbMem hp h (wu + BitVec.ofNat 64 (off + sz - q)) nb vals lvl fl
    (wvec.set (2 * l + 1) (BitVec.ofNat 32 (q - off))) wstk wsort R
    (storeMem _ i64 (hp + 464#64)
      (wu + ((wvec[2 * l]'h2l_lt).setWidth 64 + (wvec[2 * l + 1]'h2l1_lt).setWidth 64 -
        BitVec.ofNat 64 q)))
  rw [hwu_bv]; exact hs2.2

private theorem fbr_defrag_step (hm : FbMem hp h wu nb vals lvl fl wvec wstk wsort R m)
    (hNoDef : Q () m)
    (hCall : ∀ Q' : Post [], (∀ m', Q () m' → Q' () m') →
      Γ "kissat_defrag_vectors_impl" [i64] [] (hp, ()) m Q' X) :
    wp Γ Q X (fbrDefragAst hp) m := by
  unfold fbrDefragAst; let hM := (h.set_wusable wu).set_num_binary nb
  refine wp_join0 (fun m' => Q () m') (fun _ _ h => h) fun Jret hJret => ?_
  refine wp_join0 (fun m' => m = m') ?_ fun Jd hJd => ?_
  · rintro _ _ rfl; dsimp only [Blocks.get]
    exact fbr_ld_hdr (by decide) hM.slice_wusable hm <| head_wp_mul rfl rfl <|
      fbr_ld_hdr (by decide) hM.slice_wlen hm <| head_wp_mul rfl rfl <|
      head_wp_cmp_uge rfl rfl <| head_wp_jnz rfl
        (fun _ => head_wp_call rfl <| hCall _ fun m' hq => head_wp_jump rfl rfl (hJret m' hq))
        (fun _ => head_wp_jump rfl rfl (hJret m hNoDef))
  · exact fbr_ld_hdr (by decide) hM.slice_wlen hm <| head_wp_cmp_ugt rfl rfl <|
      head_wp_jnz rfl (fun _ => head_wp_jump rfl rfl (hJd m rfl))
        (fun _ => fbr_ld_hdr (by decide) hM.slice_wlen hm <| head_wp_mul rfl rfl <|
          fbr_ld_hdr (by decide) hM.slice_wcap hm <| head_wp_mul rfl rfl <|
          head_wp_cmp_uge rfl rfl <| head_wp_jnz rfl
            (fun _ => head_wp_jump rfl rfl (hJd m rfl))
            (fun _ => head_wp_jump rfl rfl (hJret m hNoDef)))

private theorem fbr_prelude {keep_before : BitVec 64}
    (hm : FbMem hp h wu nb vals lvl fl wvec wstk wsort R m)
    (hk : wp Γ Q X (fbrOuterLoopAst hp keep_before h.cur_vars (h.cur_vars <<< (1 : Nat))
      h.values h.level h.flags h.watch_vec h.watch_stk (h.trail_end.ule h.propagated)) m) :
    wp Γ Q X (fbrMainAst hp keep_before) m := by
  unfold fbrMainAst; let hM := (h.set_wusable wu).set_num_binary nb
  exact fbr_ld_hdr (by decide) hM.slice_cur_vars hm <| fbr_shl1 <|
    fbr_ld_hdr (by decide) hM.slice_values hm <| fbr_ld_hdr (by decide) hM.slice_level hm <|
    fbr_ld_hdr (by decide) hM.slice_flags hm <| fbr_ld_hdr (by decide) hM.slice_watch_vec hm <|
    fbr_ld_hdr (by decide) hM.slice_watch_stk hm <| fbr_ld_hdr (by decide) hM.slice_propagated hm <|
    fbr_ld_hdr (by decide) hM.slice_trail_end hm <| head_wp_cmp_uge rfl rfl hk

end HeadKit

/-! ## 3. Pure Invariant & Postcondition Lemmas -/

private def FbAllLargeOk (cv alen : Nat) (oom : BitVec 64)
    (ar wvec wstk : List (BitVec 32)) : Prop :=
  ∀ l < 2 * cv, Arena.arenaWatchLargePairsOk (arenaClauseRefs ar alen) ar oom cv l
    (Arena.arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l))
private def FbOuterSub (n : Nat) (wvec wstk wvec0 wstk0 : List (BitVec 32)) : Prop :=
  ∀ j < n,
    (Arena.arenaWatchLargePairs wstk (watchOff wvec j) (watchSize wvec j)).Sublist
      (Arena.arenaWatchLargePairs wstk0 (watchOff wvec0 j) (watchSize wvec0 j))
private def FbInnerSub (wstk1 wstk : List (BitVec 32)) (off sz q p : Nat) : Prop :=
  (Arena.arenaWatchLargePairs wstk1 off (q - off) ++
    Arena.arenaWatchLargePairs wstk p (off + sz - p)).Sublist
    (Arena.arenaWatchLargePairs wstk off sz)
private def FbOuterInv (hp keep_before : BitVec 64) (h : FullHdr) (F_cur : List (List Nat))
    (alen : Nat) (ar : List (BitVec 32)) (vs : ArrVals) (R : Mem 64 → Prop)
    (l : Nat) (ml : Mem 64) : Prop :=
  ∃ fl wvec wstk wu nb, l ≤ 2 * h.cur_vars.toNat ∧
    fl.length = h.max_vars.toNat ∧ wvec.length = 4 * h.max_vars.toNat ∧
    wstk.length = h.wcap.toNat ∧
    ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar wvec wstk ∧
    (∀ j < l, WatchSliceLtOk keep_before.toNat F_cur h.cur_vars.toNat alen ar wstk j
      (watchOff wvec j) (watchSize wvec j)) ∧
    FbOuterSub (2 * h.cur_vars.toNat) wvec wstk vs.watch_vec vs.watch_stk ∧
    FbMem hp h wu nb vs.values vs.level fl wvec wstk vs.wsort R ml
private def FbPInv (hp keep_before wu : BitVec 64) (h : FullHdr) (F_cur : List (List Nat))
    (alen : Nat) (ar : List (BitVec 32)) (vs : ArrVals) (wvec wstk : List (BitVec 32))
    (R : Mem 64 → Prop) (l off sz p q : Nat) (m1 : Mem 64) : Prop :=
  ∃ fl1 wstk1 nb1, off ≤ q ∧ q ≤ p ∧ p ≤ off + sz ∧ fl1.length = h.max_vars.toNat ∧
    wstk1.length = h.wcap.toNat ∧
    (∀ idx, idx < off ∨ p ≤ idx → wstk1[idx]? = wstk[idx]?) ∧
    ModeWatchSliceOk (decide (h.dense_mode ≠ 0#64)) F_cur h.cur_vars.toNat alen ar
      wstk1 l p (off + sz - p) ∧
    WatchSliceLtOk keep_before.toNat F_cur h.cur_vars.toNat alen ar wstk1 l off (q - off) ∧
    FbInnerSub wstk1 wstk off sz q p ∧
    FbMem hp h wu nb1 vs.values vs.level fl1 wvec wstk1 vs.wsort R m1

private theorem fbr_l_keep_sub {F_cur : List (List Nat)} {cv al wl : Nat} {dm : BitVec 64}
    {ar wvec wvec0 wstk wstk0 wstk1 wstk2 : List (BitVec 32)} {l off sz q : Nat}
    (hl_lt : l < 2 * cv) (h2l1_lt : 2 * l + 1 < wvec.length)
    (hoff_w : off = watchOff wvec l) (hsz_w : sz = watchSize wvec l)
    (hoq : off ≤ q) (hqp : q ≤ off + sz) (hsz32 : q - off < 2 ^ 32)
    (hwat_l : ModeWatchesInv F_cur cv al wl dm ar wvec wstk)
    (hsub_l : FbOuterSub (2 * cv) wvec wstk wvec0 wstk0)
    (hout1 : ∀ idx, idx < off ∨ off + sz ≤ idx → wstk1[idx]? = wstk[idx]?)
    (hout2 : ∀ idx, idx < q ∨ off + sz ≤ idx → wstk2[idx]? = wstk1[idx]?)
    (hsub1 : (Arena.arenaWatchLargePairs wstk1 off (q - off)).Sublist
      (Arena.arenaWatchLargePairs wstk off sz)) :
    FbOuterSub (2 * cv) (wvec.set (2 * l + 1) (BitVec.ofNat 32 (q - off))) wstk2 wvec0 wstk0 := by
  intro j hj
  by_cases hjl : j = l
  · subst hjl
    rw [fb_watchOff_set_size_self, fb_watchSize_set_size_self h2l1_lt,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz32, ← hoff_w,
      fb_wlp_congr fun k hk => hout2 (off + k) (Or.inl (Nat.lt_sub_iff_add_lt'.mp hk))]
    exact hsub1.trans (hoff_w ▸ hsz_w ▸ hsub_l j hj)
  · rw [fb_watchOff_set_size_other hjl, fb_watchSize_set_size_other hjl]
    by_cases hj0 : watchSize wvec j = 0
    · rw [hj0]; exact List.nil_sublist _
    · by_cases hsz0 : sz = 0
      · rw [hsz0, Nat.add_zero] at hqp hout1 hout2
        have hqoff : q = off := Nat.le_antisymm hqp hoq; rw [hqoff] at hout2
        rw [fb_wlp_congr fun k _ =>
          have ho := Nat.lt_or_ge (watchOff wvec j + k) off
          (hout2 _ ho).trans (hout1 _ ho)]
        exact hsub_l j hj
      · have hd := (fb_modeWatchesInv_layout hwat_l).disjoint j l hj hl_lt hjl
          (Nat.pos_of_ne_zero hj0) (hsz_w ▸ Nat.pos_of_ne_zero hsz0)
        rw [← hoff_w, ← hsz_w] at hd
        rw [fb_wlp_congr fun k hk =>
          have ho1 : watchOff wvec j + k < off ∨ off + sz ≤ watchOff wvec j + k :=
            hd.elim (fun h1 => Or.inl (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) h1))
              (fun h2 => Or.inr (Nat.le_trans h2 (Nat.le_add_right _ _)))
          (hout2 _ (Or.imp (fun h1 => Nat.lt_of_lt_of_le h1 hoq) id ho1)).trans (hout1 _ ho1)]
        exact hsub_l j hj

private theorem fbr_bin_keep_post {keep cv al l off sz p q : Nat} {dense : Bool}
    {F_cur : List (List Nat)} {ar wstk wstk1 : List (BitVec 32)} {w0 : BitVec 32}
    (hoq : off ≤ q) (hqp : q ≤ p) (hq_w : q < wstk1.length)
    (hbin : (w0 &&& 0x80000000#32) ≠ 0#32) (hne : w0 ≠ 0xFFFFFFFF#32)
    (hlt_o : (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv)
    (hent_o : (cnfOfClauses F_cur).EntailsClause (cnfClause [l, (w0 &&& 0x7FFFFFFF#32).toNat]))
    (hwlp_step : Arena.arenaWatchLargePairs wstk p (off + sz - p) =
      Arena.arenaWatchLargePairs wstk (p + 1) (off + sz - (p + 1)))
    (hrem' : ModeWatchSliceOk dense F_cur cv al ar wstk1 l (p + 1) (off + sz - p - 1))
    (hout1 : ∀ idx, idx < off ∨ p ≤ idx → wstk1[idx]? = wstk[idx]?)
    (hpre1 : WatchSliceLtOk keep F_cur cv al ar wstk1 l off (q - off))
    (hsub_in : FbInnerSub wstk1 wstk off sz q p) :
    let wstk2 := wstk1.set q w0
    (∀ idx, idx < off ∨ p + 1 ≤ idx → wstk2[idx]? = wstk[idx]?) ∧
    ModeWatchSliceOk dense F_cur cv al ar wstk2 l (p + 1) (off + sz - (p + 1)) ∧
    WatchSliceLtOk keep F_cur cv al ar wstk2 l off (q + 1 - off) ∧
    FbInnerSub wstk2 wstk off sz (q + 1) (p + 1) := by
  have hq_sub_eq : q + 1 - off = (q - off) + 1 := Nat.sub_add_comm hoq
  have hout' : ∀ idx, idx < off ∨ p + 1 ≤ idx → (wstk1.set q w0)[idx]? = wstk[idx]? :=
    fun idx hidx => by
      have hne_q : q ≠ idx := hidx.elim
        (fun hi => Nat.ne_of_gt (Nat.lt_of_lt_of_le hi hoq))
        (fun hi => Nat.ne_of_lt (Nat.lt_of_le_of_lt hqp (Nat.lt_of_succ_le hi)))
      rw [List.getElem?_set_ne hne_q]
      exact hout1 idx (Or.imp id (Nat.le_trans (Nat.le_succ p)) hidx)
  refine ⟨hout', modeWatchSliceOk_relocate (Nat.sub_sub (off + sz) p 1 ▸ hrem') (fun k _ =>
      (hout' _ (Or.inr (Nat.le_add_right _ _))).trans
        (hout1 _ (Or.inr (Nat.le_trans (Nat.le_succ p) (Nat.le_add_right _ _)))).symm),
    hq_sub_eq.symm ▸ fb_watchSliceLtOk_append_bin
      (fb_watchSliceLtOk_relocate (fun k hk =>
        List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_sub_iff_add_lt'.mp hk))) hpre1)
      (by rw [Nat.add_sub_of_le hoq]; exact List.getElem?_set_self hq_w) hbin hne hlt_o hent_o, ?_⟩
  have hq_sub : Arena.arenaWatchLargePairs (wstk1.set q w0) off (q + 1 - off) =
      Arena.arenaWatchLargePairs wstk1 off (q - off) :=
    hq_sub_eq.symm ▸ fb_wlp_append_bin (fun k hk =>
      List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_sub_iff_add_lt'.mp hk))) hpre1
      (by rw [Nat.add_sub_of_le hoq]; exact List.getElem?_set_self hq_w) hbin
  rw [FbInnerSub, hq_sub, ← hwlp_step]; exact hsub_in

private theorem fbr_large_keep_post {keep cv al l off sz p q : Nat} {dense : Bool}
    {F_cur : List (List Nat)} {ar wstk wstk1 : List (BitVec 32)} {w0 cr : BitVec 32}
    (hoq : off ≤ q) (hqp : q ≤ p) (hq_w : q < wstk1.length) (hq1_w : q + 1 < wstk1.length)
    (hlg : (w0 &&& 0x80000000#32) = 0#32) (hcr_lt : cr.toNat < 0x80000000)
    (hkp : cr.toNat < keep) (hcr_ref : cr.toNat ∈ arenaClauseRefs ar al)
    (hwlp_step : Arena.arenaWatchLargePairs wstk p (off + sz - p) =
      (w0, cr) :: Arena.arenaWatchLargePairs wstk (p + 2) (off + sz - (p + 2)))
    (hrem' : ModeWatchSliceOk dense F_cur cv al ar wstk1 l (p + 2) (off + sz - p - 2))
    (hout1 : ∀ idx, idx < off ∨ p ≤ idx → wstk1[idx]? = wstk[idx]?)
    (hpre1 : WatchSliceLtOk keep F_cur cv al ar wstk1 l off (q - off))
    (hsub_in : FbInnerSub wstk1 wstk off sz q p) :
    let wstk2 := (wstk1.set q w0).set (q + 1) cr
    (∀ idx, idx < off ∨ p + 2 ≤ idx → wstk2[idx]? = wstk[idx]?) ∧
    ModeWatchSliceOk dense F_cur cv al ar wstk2 l (p + 2) (off + sz - (p + 2)) ∧
    WatchSliceLtOk keep F_cur cv al ar wstk2 l off (q + 2 - off) ∧
    FbInnerSub wstk2 wstk off sz (q + 2) (p + 2) := by
  let wstk2 := (wstk1.set q w0).set (q + 1) cr
  have hq2_eq : q + 2 - off = (q - off) + 2 := Nat.sub_add_comm hoq
  have hrel : ∀ k < q - off, wstk2[off + k]? = wstk1[off + k]? := fun k hk =>
    have hlt := Nat.lt_sub_iff_add_lt'.mp hk
    (List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_succ_of_lt hlt))).trans
      (List.getElem?_set_ne (Nat.ne_of_gt hlt))
  have ha0 : wstk2[off + (q - off)]? = some w0 := by
    rw [Nat.add_sub_of_le hoq]
    exact (List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_succ_self q))).trans
      (List.getElem?_set_self hq_w)
  have ha1 : wstk2[off + (q - off) + 1]? = some cr := by
    rw [Nat.add_sub_of_le hoq]; exact List.getElem?_set_self (List.length_set.symm ▸ hq1_w)
  have hout' : ∀ idx, idx < off ∨ p + 2 ≤ idx → wstk2[idx]? = wstk[idx]? := fun idx hidx => by
    have hne1 : q + 1 ≠ idx := hidx.elim
      (fun hi => Nat.ne_of_gt (Nat.lt_of_lt_of_le hi (Nat.le_succ_of_le hoq)))
      (fun hi => Nat.ne_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_right hqp 1)
        (Nat.lt_of_succ_le hi)))
    have hne0 : q ≠ idx := hidx.elim
      (fun hi => Nat.ne_of_gt (Nat.lt_of_lt_of_le hi hoq))
      (fun hi => Nat.ne_of_lt (Nat.lt_of_le_of_lt hqp
        (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hi)))
    exact (List.getElem?_set_ne hne1).trans <| (List.getElem?_set_ne hne0).trans <|
      hout1 idx (Or.imp id (Nat.le_trans (Nat.le_add_right p 2)) hidx)
  refine ⟨hout', modeWatchSliceOk_relocate (Nat.sub_sub (off + sz) p 2 ▸ hrem') (fun k _ =>
      (hout' _ (Or.inr (Nat.le_add_right _ _))).trans
        (hout1 _ (Or.inr (Nat.le_trans (Nat.le_add_right p 2) (Nat.le_add_right _ _)))).symm),
    hq2_eq.symm ▸ fb_watchSliceLtOk_append_large (fb_watchSliceLtOk_relocate hrel hpre1)
      ha0 ha1 hlg hcr_lt hkp hcr_ref, ?_⟩
  have hkeep_eq : Arena.arenaWatchLargePairs wstk2 off (q + 2 - off) =
      Arena.arenaWatchLargePairs wstk1 off (q - off) ++ [(w0, cr)] :=
    hq2_eq.symm ▸ fb_wlp_append_large hrel hpre1 ha0 ha1 hlg
  rw [FbInnerSub, hkeep_eq, List.append_assoc, List.singleton_append, ← hwlp_step]; exact hsub_in

private theorem fbr_defrag_wp {Γ : Env}
    (hDefragF : Γ.Has "kissat_defrag_vectors_impl" defragVectorsImplFlushSpec)
    {hp keep_before : BitVec 64} {h : FullHdr} {F_cur : List (List Nat)} {alen : Nat}
    {ar : List (BitVec 32)} {vs : ArrVals} {R : Mem 64 → Prop} {ml : Mem 64}
    (hb : WatchHdrBounds h) (hlen : ArrLensOk h collectFlushArrs vs)
    (hdkp : 0 < keep_before.toNat → h.dense_mode = 0#64)
    (hok0 : 0 < keep_before.toNat →
      FbAllLargeOk h.cur_vars.toNat alen h.oom ar vs.watch_vec vs.watch_stk)
    (hws_l : vs.wsort.length = 2 * h.max_vars.toNat)
    (hinv : FbOuterInv hp keep_before h F_cur alen ar vs R (2 * h.cur_vars.toNat) ml)
    {Q : Post []} {X : XPost}
    (hQ : ∀ (fl' wvec' wstk' wsort' : List (BitVec 32)) (wlen' wu' nb' : BitVec 64) (m' : Mem 64),
      let h' := collectFlushHdr h wlen' wu' nb'
      let vs' := (((vs.set .flags fl').set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
      WatchHdrBounds h' → ArrLensOk h' collectFlushArrs vs' →
      WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat wvec' wstk' →
      ModeWatchesInv F_cur h'.cur_vars.toNat alen h'.wlen.toNat h'.dense_mode ar wvec' wstk' →
      (∀ l < 2 * h.cur_vars.toNat, WatchSliceLtOk keep_before.toNat F_cur h.cur_vars.toNat alen ar
        wstk' l (watchOff wvec' l) (watchSize wvec' l)) →
      (h'.dense_mode = 0#64 → FbAllLargeOk h'.cur_vars.toNat alen h'.oom ar wvec' wstk') →
      (Eq (h'.At hp) ⋆ ArrSet h' collectFlushArrs vs' ⋆ R) m' → Q () m') :
    wp Γ Q X (fbrDefragAst hp) ml := by
  rcases hinv with ⟨fl, wvec, wstk, wu, nb, _, hfl_l, hwv_l, hwl_l, hwat_l, hlt_l, hsub_l, hml⟩
  have hok_nd : (collectFlushHdr h h.wlen wu nb).dense_mode = 0#64 →
      FbAllLargeOk (collectFlushHdr h h.wlen wu nb).cur_vars.toNat alen
        (collectFlushHdr h h.wlen wu nb).oom ar wvec wstk := fun _ l hl => by
    by_cases hkz : keep_before.toNat = 0
    · rw [fb_wlp_nil_of_zero (hkz ▸ hlt_l l hl)]; exact ⟨List.nodup_nil, fun _ hm => by cases hm⟩
    · exact fb_watchLargePairsOk_sublist (hsub_l l hl) (hok0 (Nat.pos_of_ne_zero hkz) l hl)
  have hpost : Q () ml :=
    hQ fl wvec wstk vs.wsort h.wlen wu nb ml (flush_watchHdrBounds_upd hb hb.wlen_le)
      (flush_arrLensOk_upd hlen hfl_l hwv_l hwl_l hws_l)
      (fb_modeWatchesInv_layout hwat_l) hwat_l hlt_l hok_nd
      (flushMem_to_arrSet_nodefrag (fbMem_to_flush hml))
  refine fbr_defrag_step hml hpost fun _ hQ' => hDefragF (hp, ()) ml _ X
    ⟨(h.set_wusable wu).set_num_binary nb,
     (((vs.set .flags fl).set .watch_vec wvec).set .watch_stk wstk).set .wsort vs.wsort, R,
     { max_vars_lt := hb.max_vars_lt, wcap_lt := hb.wcap_lt,
       cur_vars_le := hb.cur_vars_le, wlen_le := hb.wlen_le },
     flush_arrLensOk_upd hlen hfl_l hwv_l hwl_l hws_l,
     fb_modeWatchesInv_layout hwat_l, flushMem_to_defrag_pre (fbMem_to_flush hml), ?_⟩
  intro wvec' wstk' wsort' wlen' m''; dsimp only; intro hb' hlen' hlay' _ hpres hm''
  rw [defragHdr_flushHdr_eq] at hb' hlen' hm''; rw [flush_defrag_vs_eq] at hlen' hm''
  obtain ⟨hwat', hlt'⟩ := fb_range_defrag_post hdkp hlay' hpres hlt_l
  have hok' : (collectFlushHdr h wlen' 0#64 nb).dense_mode = 0#64 →
      FbAllLargeOk (collectFlushHdr h wlen' 0#64 nb).cur_vars.toNat alen
        (collectFlushHdr h wlen' 0#64 nb).oom ar wvec' wstk' := fun _ l hl => by
    by_cases hkz : keep_before.toNat = 0
    · rw [fb_wlp_nil_of_zero (hkz ▸ hlt' l hl)]; exact ⟨List.nodup_nil, fun _ hm => by cases hm⟩
    · obtain ⟨hsz, hws⟩ := hpres l hl
      exact fb_watchLargePairsOk_sublist
        (by rw [hsz, fb_wlp_congr hws]; exact hsub_l l hl) (hok0 (Nat.pos_of_ne_zero hkz) l hl)
  exact hQ' m'' (hQ fl wvec' wstk' wsort' wlen' 0#64 nb m'' hb' hlen' hlay' hwat' hlt' hok' hm'')

/-! ## 4. Factored Inner `p`-Loop & Public WP Soundness Theorem -/

private theorem fbr_p_loop_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp keep_before wu nb : BitVec 64} {h : FullHdr} {F_cur : List (List Nat)} {alen : Nat}
    {ar : List (BitVec 32)} {vs : ArrVals} {fl wvec wstk : List (BitVec 32)}
    {R : Mem 64 → Prop} {ml : Mem 64} {l : Nat} {prop_done lfix : Bool} {JL : Cont [i64]}
    {h2l_lt : 2 * l < wvec.length} {h2l1_lt : 2 * l + 1 < wvec.length}
    (hdkp : 0 < keep_before.toNat → h.dense_mode = 0#64)
    (hmx : h.max_vars.toNat < 2 * 2 ^ 28) (hwc : h.wcap.toNat < 2 * 2 ^ 28)
    (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat) (hwle : h.wlen.toNat ≤ h.wcap.toNat)
    (hv : vs.values.length = 2 * h.max_vars.toNat) (hlvl : vs.level.length = h.max_vars.toNat)
    (hl_lt : l < 2 * h.cur_vars.toNat) (hfl_l : fl.length = h.max_vars.toNat)
    (hwv_l : wvec.length = 4 * h.max_vars.toNat) (hwl_l : wstk.length = h.wcap.toNat)
    (h2l1_n : (BitVec.ofNat 64 l <<< (1 : Nat) + 1#64).toNat = 2 * l + 1)
    (hwat_l : ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar wvec wstk)
    (hlt_l : ∀ j < l, WatchSliceLtOk keep_before.toNat F_cur h.cur_vars.toNat alen ar wstk j
      (watchOff wvec j) (watchSize wvec j))
    (hsub_l : FbOuterSub (2 * h.cur_vars.toNat) wvec wstk vs.watch_vec vs.watch_stk)
    (hml : FbMem hp h wu nb vs.values vs.level fl wvec wstk vs.wsort R ml)
    (hNext : ∀ m', FbOuterInv hp keep_before h F_cur alen ar vs R (l + 1) m' →
      JL (BitVec.ofNat 64 (l + 1), ()) m') :
    wp Γ Q X (fbrPLoopAst hp keep_before h.cur_vars (h.cur_vars <<< (1 : Nat))
      h.values h.level h.flags h.watch_vec h.watch_stk (BitVec.ofNat 64 l)
      ((wvec[2 * l]'h2l_lt).setWidth 64)
      ((wvec[2 * l]'h2l_lt).setWidth 64 + (wvec[2 * l + 1]'h2l1_lt).setWidth 64)
      prop_done lfix JL) ml := by
  unfold fbrPLoopAst
  let off := watchOff wvec l; let sz := watchSize wvec l
  have hoff_eq : off = (wvec[2 * l]'h2l_lt).toNat := by
    unfold off watchOff; rw [List.getElem?_eq_getElem h2l_lt, Option.getD_some]
  have hsz_eq : sz = (wvec[2 * l + 1]'h2l1_lt).toNat := by
    unfold sz watchSize; rw [List.getElem?_eq_getElem h2l1_lt, Option.getD_some]
  have hbd_le : off + sz ≤ h.wlen.toNat := (fb_modeWatchesInv_layout hwat_l).bounds l hl_lt
  have hbd_wc : off + sz ≤ h.wcap.toNat := Nat.le_trans hbd_le hwle
  have hbd64 : off + sz < 2 ^ 64 := fbr_lt29_lt64 (Nat.lt_of_le_of_lt hbd_wc hwc)
  have hoff_bv : (wvec[2 * l]'h2l_lt).setWidth 64 = BitVec.ofNat 64 off :=
    BitVec.eq_of_toNat_eq ((fbr_z64 _).trans <| hoff_eq.symm.trans
      (fbr_ofNat64_toNat (Nat.lt_of_le_of_lt (Nat.le_add_right off sz) hbd64)).symm)
  have hend_n : ((wvec[2 * l]'h2l_lt).setWidth 64 +
      (wvec[2 * l + 1]'h2l1_lt).setWidth 64).toNat = off + sz := by
    rw [fbr_add_toNat (by rw [fbr_z64, fbr_z64, ← hoff_eq, ← hsz_eq]; exact hbd64),
      fbr_z64, fbr_z64, ← hoff_eq, ← hsz_eq]
  refine wp_while_state (ts := [i64, i64]) (α := Nat × Nat)
    (fun st => (BitVec.ofNat 64 st.1, BitVec.ofNat 64 st.2, ())) (fun st => off + sz - st.1)
    (fun st m1 => FbPInv hp keep_before wu h F_cur alen ar vs wvec wstk R l off sz st.1 st.2 m1)
    (fun _ hJp => head_wp_jump rfl (congrArg (fun a => (a, a, ())) hoff_bv) <|
      hJp (off, off) ml ⟨fl, wstk, nb, Nat.le_refl _, Nat.le_refl _, Nat.le_add_right _ _,
        hfl_l, hwl_l, fun _ _ => rfl,
        by rw [Nat.add_sub_cancel_left]; exact fb_modeWatchesInv_slice hwat_l hl_lt,
        by rw [Nat.sub_self]; exact .empty,
        by rw [FbInnerSub, Nat.sub_self, Nat.add_sub_cancel_left, fbr_wlp_zero, List.nil_append]
           exact List.Sublist.refl _, hml⟩) ?_
  rintro Jp ⟨p, q⟩ m1 ⟨fl1, wstk1, nb1, hoq, hqp, hpe, hfl1, hlen1, hout1, hrem1, hpre1,
    hsub_in, hm1⟩ ihp
  dsimp only [Blocks.get]
  have hp_n : (BitVec.ofNat 64 p).toNat = p := fbr_ofNat64_toNat (Nat.lt_of_le_of_lt hpe hbd64)
  refine fbr_jnz_ult rfl rfl (fun hp_ult => ?_) (fun hp_uge => ?_)
  · have hp_lt : p < off + sz := hp_n ▸ hend_n ▸ hp_ult
    have hp_w : p < wstk1.length := hlen1.symm ▸ Nat.lt_of_lt_of_le hp_lt hbd_wc
    have hq_w : q < wstk1.length := Nat.lt_of_le_of_lt hqp hp_w
    have hq_n : (BitVec.ofNat 64 q).toNat = q :=
      fbr_ofNat64_toNat (Nat.lt_of_le_of_lt (Nat.le_trans hqp hpe) hbd64)
    have hw0_orig : wstk[p]? = some (wstk1[p]'hp_w) :=
      (hout1 p (Or.inr (Nat.le_refl p))).symm.trans (List.getElem?_eq_getElem hp_w)
    have hstep := fb_modeWatchSliceOk_step hrem1 (Nat.sub_pos_of_lt hp_lt)
      (List.getElem?_eq_getElem hp_w)
    refine fbr_ld_w0_branch hp_n hp_w hm1 (fun JB hJB hbin => ?_) (fun JB hJB hlg => ?_)
    · obtain ⟨hne, hlt_o, hent_o, hrem'⟩ := hstep.1 hbin
      have hwlp : Arena.arenaWatchLargePairs wstk p (off + sz - p) =
          Arena.arenaWatchLargePairs wstk (p + 1) (off + sz - (p + 1)) := by
        rw [fbr_sub_eq_succ hp_lt, fb_wlp_step, hw0_orig, Option.getD_some, ite_eq_right hbin]
      refine wp_join_group (fun _ m' => m1 = m')
        (fun _ ofix _ hm' => hm' ▸ fbr_bin_step hcv hmx hv hlvl hfl1 hq_n hq_w hm1
          (fun nb' fl' mN hfl' hmN => hJB _ mN <| ihp (p + 1, q) mN (fbr_sub_succ hp_lt)
            ⟨fl', wstk1, nb', hoq, Nat.le_succ_of_le hqp, Nat.succ_le_of_lt hp_lt, hfl', hlen1,
              fun i hi => hout1 i (Or.imp id (Nat.le_trans (Nat.le_succ p)) hi),
              Nat.sub_sub (off + sz) p 1 ▸ hrem', hpre1,
              by rw [FbInnerSub, ← hwlp]; exact hsub_in, hmN⟩)
          (fun m' hm' =>
            have hk := fbr_bin_keep_post hoq hqp hq_w hbin hne hlt_o hent_o hwlp hrem'
              hout1 hpre1 hsub_in
            hJB _ m' <| ihp (p + 1, q + 1) m' (fbr_sub_succ hp_lt)
              ⟨fl1, wstk1.set q (wstk1[p]'hp_w), nb1, Nat.le_succ_of_le hoq,
                Nat.add_le_add_right hqp 1, Nat.succ_le_of_lt hp_lt, hfl1,
                List.length_set.trans hlen1, hk.1, hk.2.1, hk.2.2.1, hk.2.2.2, hm'⟩))
        (fun _ hJo => fbr_ofix_wp (hv.symm ▸ fbr_lit_lt_2mv hlt_o hcv)
          (hlvl.symm ▸ fbr_lit_div2_lt hlt_o hcv) hm1 (fun b => hJo (b, ()) m1 rfl))
    · obtain ⟨h2rem, cr, hcr_at, _, hcr_lt, hcr_ref, hrem'⟩ := hstep.2 hlg
      have hp2_le : p + 2 ≤ off + sz := Nat.add_comm 2 p ▸ Nat.add_le_of_le_sub hpe h2rem
      have hp1_lt : p + 1 < off + sz := Nat.lt_of_succ_le hp2_le
      have hp1_w : p + 1 < wstk1.length := hlen1.symm ▸ Nat.lt_of_lt_of_le hp1_lt hbd_wc
      have hq1_w : q + 1 < wstk1.length := Nat.lt_of_le_of_lt (Nat.add_le_add_right hqp 1) hp1_w
      have hcr_eq : wstk1[p + 1]'hp1_w = cr :=
        Option.some.inj ((List.getElem?_eq_getElem hp1_w).symm.trans hcr_at)
      have hp1_n : (BitVec.ofNat 64 p + 1#64).toNat = p + 1 := by
        rw [fbr_add_ofNat, fbr_ofNat64_toNat (Nat.lt_trans hp1_lt hbd64)]
      have hq1_n : (BitVec.ofNat 64 q + 1#64).toNat = q + 1 := by
        rw [fbr_add_ofNat, fbr_ofNat64_toNat
          (Nat.lt_of_le_of_lt (Nat.add_le_add_right hqp 1) (Nat.lt_trans hp1_lt hbd64))]
      have hcr_orig : wstk[p + 1]? = some cr :=
        (hout1 (p + 1) (Or.inr (Nat.le_succ p))).symm.trans
          (hcr_eq ▸ List.getElem?_eq_getElem hp1_w)
      have hwlp : Arena.arenaWatchLargePairs wstk p (off + sz - p) =
          (wstk1[p]'hp_w, cr) :: Arena.arenaWatchLargePairs wstk (p + 2) (off + sz - (p + 2)) := by
        rw [fbr_sub_eq_add2 hp2_le, fb_wlp_step, hw0_orig, hcr_orig, Option.getD_some,
          Option.getD_some, ite_eq_left hlg]
      exact fbr_large_step hp1_n hp1_w hcr_eq hq_n hq1_n hq_w hq1_w hm1
        (hJB _ m1 <| ihp (p + 2, q) m1 (fbr_sub_add2 hp2_le)
          ⟨fl1, wstk1, nb1, hoq, Nat.le_trans hqp (Nat.le_add_right p 2), hp2_le, hfl1, hlen1,
            fun i hi => hout1 i (Or.imp id (Nat.le_trans (Nat.le_add_right p 2)) hi),
            Nat.sub_sub (off + sz) p 2 ▸ hrem', hpre1,
            ((List.Sublist.refl _).append (.cons (wstk1[p]'hp_w, cr) (.refl _))).trans
              (by rw [← hwlp]; exact hsub_in), hm1⟩)
        (fun hkp m' hm' =>
          have hk := fbr_large_keep_post hoq hqp hq_w hq1_w hlg hcr_lt hkp hcr_ref hwlp hrem'
            hout1 hpre1 hsub_in
          hJB _ m' <| ihp (p + 2, q + 2) m' (fbr_sub_add2 hp2_le)
            ⟨fl1, (wstk1.set q (wstk1[p]'hp_w)).set (q + 1) cr, nb1,
              Nat.le_trans hoq (Nat.le_add_right q 2), Nat.add_le_add_right hqp 2, hp2_le, hfl1,
              List.length_set.trans (List.length_set.trans hlen1),
              hk.1, hk.2.1, hk.2.2.1, hk.2.2.2, hm'⟩)
  · have hp_eq : p = off + sz := Nat.le_antisymm hpe (hp_n ▸ hend_n ▸ hp_uge)
    subst hp_eq
    refine fbr_k_loop hwc hlen1 hbd_le hwle hqp hend_n hm1 fun wstk2 m2 hlen2 hout2 hm2 => ?_
    have hsz32 : q - off < 2 ^ 32 := Nat.lt_of_le_of_lt
      (Nat.sub_le_of_le_add (Nat.add_comm off sz ▸ hqp)) (hsz_eq ▸ (wvec[2 * l + 1]'h2l1_lt).isLt)
    have hqbv := fbr_bv32_sub_off hoff_eq.symm (Nat.lt_of_le_of_lt hqp hbd64) hoq hsz32
    have hwu_bv := fbr_bv64_end_sub hoff_eq.symm hsz_eq.symm hqp hbd64
    refine fbr_l_keep_step h2l1_n hqbv hwu_bv hm2 fun m' hm' => ?_
    obtain ⟨hwat', hlt'⟩ := fb_range_step_keep_post hdkp hwat_l hlt_l hl_lt h2l1_lt
      rfl rfl hoq hqp hsz32 hout1 hout2 hpre1
    have hsub1 : (Arena.arenaWatchLargePairs wstk1 off (q - off)).Sublist
        (Arena.arenaWatchLargePairs wstk off sz) := by
      rw [FbInnerSub, Nat.sub_self, fbr_wlp_zero, List.append_nil] at hsub_in; exact hsub_in
    exact hNext m' ⟨fl1, wvec.set (2 * l + 1) (BitVec.ofNat 32 (q - off)), wstk2,
      wu + BitVec.ofNat 64 (off + sz - q), nb1, Nat.succ_le_of_lt hl_lt, hfl1,
      List.length_set.trans hwv_l, hlen2, hwat', hlt',
      fbr_l_keep_sub hl_lt h2l1_lt rfl rfl hoq hqp hsz32 hwat_l hsub_l hout1 hout2 hsub1, hm'⟩

public theorem kissat_flush_binary_watches_range_wp (Γ : Env)
    (hDefrag : Γ.Has "kissat_defrag_vectors_impl" defragVectorsImplSpec) :
    ∀ xs m Q X, flushBinaryWatchesRangeSpec xs m Q X →
      Func.wp Γ kissat_flush_binary_watches_range_body xs m Q X := by
  rintro ⟨hp, keep_before, ⟨⟩⟩ m0 Q X
    ⟨h, F_cur, alen, ar, vs, R, hb, hlen, hdkp, hwat, hok0, hm0, hQ⟩
  have hmem0 := fbMem_of_flush (flushMem_of_arrSet hm0); clear hm0
  have hmx : h.max_vars.toNat < 2 * 2 ^ 28 := hb.max_vars_lt
  have hwc : h.wcap.toNat < 2 * 2 ^ 28 := hb.wcap_lt
  have hcv := hb.cur_vars_le; have hwle := hb.wlen_le
  have hv : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have hlvl : vs.level.length = h.max_vars.toNat := hlen .level (by decide)
  have hfl : vs.flags.length = h.max_vars.toNat := hlen .flags (by decide)
  have hwv : vs.watch_vec.length = 4 * h.max_vars.toNat := hlen .watch_vec (by decide)
  have hwl : vs.watch_stk.length = h.wcap.toNat := hlen .watch_stk (by decide)
  have hws : vs.wsort.length = 2 * h.max_vars.toNat := hlen .wsort (by decide)
  have hDefragF := defragVectorsImplFlushSpec_of_spec hDefrag
  have h2cv64 : 2 * h.cur_vars.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_left 2 hcv) (Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_right _ (by decide : 2 ≤ 4)) (fbr_4mv_lt64 hmx))
  have hnlits : (h.cur_vars <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat := fbr_shl1_toNat h2cv64
  refine fbr_func_wp_congr (e := fbrMainAst hp keep_before) rfl <| fbr_prelude hmem0 ?_
  unfold fbrOuterLoopAst
  refine wp_while_state1 (t := i64) (α := Nat) (fun l => BitVec.ofNat 64 l)
    (fun l => 2 * h.cur_vars.toNat - l) (FbOuterInv hp keep_before h F_cur alen ar vs R)
    (fun _ hJL => head_wp_jump rfl rfl <| hJL 0 m0 ⟨vs.flags, vs.watch_vec, vs.watch_stk,
      h.wusable, h.num_binary, Nat.zero_le _, hfl, hwv, hwl, hwat,
      fun _ hj => False.elim (Nat.not_lt_zero _ hj), fun _ _ => List.Sublist.refl _, hmem0⟩) ?_
  rintro _ l ml hinv ihL
  rcases hinv with ⟨fl, wvec, wstk, wu, nb, hl_le, hfl_l, hwv_l, hwl_l, hwat_l, hlt_l, hsub_l, hml⟩
  dsimp only [Blocks.get]
  have hl_n := fbr_ofNat64_toNat (Nat.lt_of_le_of_lt hl_le h2cv64)
  refine fbr_jnz_ult rfl rfl (fun hc_lt => ?_) (fun hc_ge => ?_)
  · have hl_lt : l < 2 * h.cur_vars.toNat := hl_n ▸ hnlits ▸ hc_lt
    have h2l1_4m := fbr_2l1_lt_4mv hl_lt hcv
    have h2l1_64 := Nat.lt_trans h2l1_4m (fbr_4mv_lt64 hmx)
    have h2l1_lt : 2 * l + 1 < wvec.length := hwv_l.symm ▸ h2l1_4m
    have h2l_lt : 2 * l < wvec.length := Nat.lt_of_succ_lt h2l1_lt
    have h2l_n : (BitVec.ofNat 64 l <<< (1 : Nat)).toNat = 2 * l := by
      rw [fbr_shl1_toNat (hl_n.symm ▸ Nat.lt_of_succ_lt h2l1_64), hl_n]
    have h2l1_n : (BitVec.ofNat 64 l <<< (1 : Nat) + 1#64).toNat = 2 * l + 1 := by
      rw [fbr_add_toNat (h2l_n.symm ▸ h2l1_64), h2l_n]; rfl
    refine fbr_ld_off_sz_jnz h2l_n h2l1_n h2l_lt h2l1_lt hml (fun hsz_z => ?_) (fun _ => ?_)
    · have hsz0 : watchSize wvec l = 0 := by
        unfold watchSize; rw [List.getElem?_eq_getElem h2l1_lt, Option.getD_some]
        exact (fbr_z64 _).symm.trans (congrArg BitVec.toNat hsz_z)
      refine fbr_jump_add <| ihL (l + 1) ml (fbr_sub_succ hl_lt)
        ⟨fl, wvec, wstk, wu, nb, Nat.succ_le_of_lt hl_lt,
          hfl_l, hwv_l, hwl_l, hwat_l, fun j hj => ?_, hsub_l, hml⟩
      by_cases hjl : j = l
      · subst hjl; rw [hsz0]; exact .empty
      · exact hlt_l j (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hjl)
    · exact wp_join_group (fun _ m' => ml = m')
        (fun _ lfix _ hm' => hm' ▸ (head_wp_add rfl rfl <|
          fbr_p_loop_wp hdkp hmx hwc hcv hwle hv hlvl hl_lt hfl_l hwv_l hwl_l h2l1_n hwat_l hlt_l
            hsub_l hml fun m' hinv => ihL (l + 1) m' (fbr_sub_succ hl_lt) hinv))
        (fun _ hJl => fbr_lfix_wp (Nat.lt_of_lt_of_le hl_lt (Nat.le_of_lt h2cv64))
          (hv.symm ▸ fbr_lit_lt_2mv hl_lt hcv) (hlvl.symm ▸ fbr_lit_div2_lt hl_lt hcv) hml
          (fun b => hJl (b, ()) ml rfl))
  · have hl_eq : l = 2 * h.cur_vars.toNat := Nat.le_antisymm hl_le (hl_n ▸ hnlits ▸ hc_ge)
    subst hl_eq
    exact fbr_defrag_wp hDefragF hb hlen hdkp hok0 hws
      ⟨fl, wvec, wstk, wu, nb, hl_le, hfl_l, hwv_l, hwl_l, hwat_l, hlt_l, hsub_l, hml⟩ hQ

end LeanQbe.T.Examples.Kissat.Proofs.Collect
