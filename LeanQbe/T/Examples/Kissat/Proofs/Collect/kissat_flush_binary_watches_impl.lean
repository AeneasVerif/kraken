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
# WP Soundness Proof for `kissat_flush_binary_watches_impl`
(`Proofs.Collect.kissat_flush_binary_watches_impl`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Collect

open Std.Internal.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Collect LeanQbe.T.Examples.Kissat.Src.Collect

/-! ## 0. Pure `Nat`, `BitVec`, `FullHdr` & Compact `FbiMem` Micro-Kit -/

private theorem fbi_lt29_lt64 {n : Nat} (h : n < 2 * 2 ^ 28) : n < 2 ^ 64 :=
  Nat.lt_trans h (by decide)
private theorem fbi_4mv_lt64 {mv : Nat} (h : mv < 2 * 2 ^ 28) : 4 * mv < 2 ^ 64 :=
  Nat.lt_trans (Nat.mul_lt_mul_of_pos_left h (by decide)) (by decide)
private theorem fbi_2l1_lt_4mv {l cv mv : Nat} (hl : l < 2 * cv) (hcv : cv ≤ mv) :
    2 * l + 1 < 4 * mv := by
  have h1 := Nat.mul_le_mul_left 2
    (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le hl (Nat.mul_le_mul_left 2 hcv)))
  rw [Nat.mul_succ, ← Nat.mul_assoc] at h1
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h1
private theorem fbi_lit_lt_2mv {l cv mv : Nat} (hl : l < 2 * cv) (hcv : cv ≤ mv) : l < 2 * mv :=
  Nat.lt_of_lt_of_le hl (Nat.mul_le_mul_left 2 hcv)
private theorem fbi_lit_div2_lt {l cv mv : Nat} (hl : l < 2 * cv) (hcv : cv ≤ mv) : l / 2 < mv :=
  Nat.lt_of_lt_of_le (Nat.div_lt_of_lt_mul hl) hcv
private theorem fbi_sub_succ {n k : Nat} (hk : k < n) : n - (k + 1) < n - k :=
  Nat.sub_lt_sub_left hk (Nat.lt_succ_self k)
private theorem fbi_sub_add2 {n k : Nat} (hk : k + 2 ≤ n) : n - (k + 2) < n - k :=
  Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hk)
    (Nat.lt_add_of_pos_right (by decide))
private theorem fbi_ofNat64_toNat {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n :=
  Nat.mod_eq_of_lt h
private theorem fbi_z64 (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
private theorem fbi_shl1_toNat {x : BitVec 64} (h : 2 * x.toNat < 2 ^ 64) :
    (x <<< (1 : Nat)).toNat = 2 * x.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm, Nat.mod_eq_of_lt h]
private theorem fbi_shr1_64 (x : BitVec 64) : (x >>> (1 : Nat)).toNat = x.toNat / 2 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
private theorem fbi_shr1_32 (x : BitVec 32) : (x >>> (1 : Nat)).toNat = x.toNat / 2 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
private theorem fbi_add_toNat {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
private theorem fbi_add_ofNat (n k : Nat) :
    BitVec.ofNat 64 n + BitVec.ofNat 64 k = BitVec.ofNat 64 (n + k) := (BitVec.ofNat_add n k).symm
private theorem fbi_addr4 {base idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    base + idx * 4#64 = base + BitVec.ofNat 64 (4 * n) :=
  congrArg (base + ·) <| BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), hn, Nat.mul_comm])
private theorem fbi_addr1 {base idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    base + idx = base + BitVec.ofNat 64 (1 * n) :=
  congrArg (base + ·) <| BitVec.eq_of_toNat_eq (by
    rw [Nat.one_mul, BitVec.toNat_ofNat, ← hn, Nat.mod_eq_of_lt idx.isLt])
private theorem fbi_bv32_sub_off {q off : Nat} {x : BitVec 32} (hx : x.toNat = off)
    (hq : q < 2 ^ 64) (hoq : off ≤ q) (hs : q - off < 2 ^ 32) :
    (BitVec.ofNat 64 q - x.setWidth 64).setWidth 32 = BitVec.ofNat 32 (q - off) := by
  apply BitVec.eq_of_toNat_eq
  have hsub : (BitVec.ofNat 64 q - x.setWidth 64).toNat = q - off := by
    rw [BitVec.toNat_sub_of_le
        (BitVec.le_def.mpr (by rw [fbi_z64, hx, fbi_ofNat64_toNat hq]; exact hoq)),
      fbi_ofNat64_toNat hq, fbi_z64, hx]
  rw [BitVec.toNat_setWidth, hsub, Nat.mod_eq_of_lt hs, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs]
private theorem fbi_bv64_end_sub {off sz q : Nat} {x y : BitVec 32}
    (hx : x.toNat = off) (hy : y.toNat = sz) (hqp : q ≤ off + sz) (hs : off + sz < 2 ^ 64) :
    x.setWidth 64 + y.setWidth 64 - BitVec.ofNat 64 q = BitVec.ofNat 64 (off + sz - q) := by
  apply BitVec.eq_of_toNat_eq
  have hsum : (x.setWidth 64 + y.setWidth 64).toNat = off + sz := by
    rw [fbi_add_toNat (by rw [fbi_z64, fbi_z64, hx, hy]; exact hs), fbi_z64, fbi_z64, hx, hy]
  have hq64 := fbi_ofNat64_toNat (Nat.lt_of_le_of_lt hqp hs)
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hsum, hq64]; exact hqp)),
    hsum, hq64, fbi_ofNat64_toNat (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hs)]
private theorem modeWatchSliceOk_relocate {dense : Bool} {F_cur : List (List Nat)}
    {cv al : Nat} {ar wstk wstk' : List (BitVec 32)} {lit p p' rem : Nat}
    (h : ModeWatchSliceOk dense F_cur cv al ar wstk lit p rem)
    (hw : ∀ k < rem, wstk'[p' + k]? = wstk[p + k]?) :
    ModeWatchSliceOk dense F_cur cv al ar wstk' lit p' rem :=
  Bool.casesOn (motive := fun d => ModeWatchSliceOk d F_cur cv al ar wstk lit p rem →
    ModeWatchSliceOk d F_cur cv al ar wstk' lit p' rem) dense
    (fb_watchSliceOk_relocate hw) (fb_denseWatchSliceOk_relocate hw) h
private theorem fbi_hdr_wu_comm (h : FullHdr) (wu nb v : BitVec 64) :
    ((h.set_wusable wu).set_num_binary nb).set_wusable v = (h.set_wusable v).set_num_binary nb :=
  rfl
private theorem fbi_hdr_wu_upd (h : FullHdr) (wu nb v : BitVec 64) :
    let h0 := (h.set_wusable wu).set_num_binary nb
    h0.toBytes.take 464 ++ Int.toBytes 8 v.toInt ++ h0.toBytes.drop 472 =
      ((h.set_wusable v).set_num_binary nb).toBytes := by
  intro h0; rw [h0.set_wusable_toBytes v, fbi_hdr_wu_comm]

private def FbiMem (hp : BitVec 64) (h : FullHdr) (wu nb : BitVec 64) (vals : List (BitVec 8))
    (lvl fl wvec wstk wsort : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  FlushMem hp h wu nb vals lvl fl wvec wstk wsort R
private theorem fbiMem_of_flush {hp wu nb : BitVec 64} {h : FullHdr} {vals : List (BitVec 8)}
    {lvl fl wvec wstk wsort : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : FlushMem hp h wu nb vals lvl fl wvec wstk wsort R m) :
    FbiMem hp h wu nb vals lvl fl wvec wstk wsort R m := hm
private theorem fbiMem_to_flush {hp wu nb : BitVec 64} {h : FullHdr} {vals : List (BitVec 8)}
    {lvl fl wvec wstk wsort : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : FbiMem hp h wu nb vals lvl fl wvec wstk wsort R m) :
    FlushMem hp h wu nb vals lvl fl wvec wstk wsort R m := hm

private theorem fbi_ld_l {P Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (h : (P ⋆ Q) m) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  Exists.elim (sep_extract_eq2 h) fun _ hex => loadVal_frame hex.2 (hl hex.1)
private theorem fbi_ld_l3 {A B C D : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    {m : Mem 64} (h : (A ⋆ B ⋆ C ⋆ D) m) (hl : ∀ {m1}, A m1 → loadVal m1 t a = some v) :
    loadVal m t a = some v := fbi_ld_l h fun a => fbi_ld_l a fun a => fbi_ld_l a hl
private theorem fbi_st_l {P P' Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (h : (P ⋆ Q) m) (hs : ∀ {m1}, P m1 → storeOk m1 t a ∧ P' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P' ⋆ Q) (storeMem m t a v) :=
  Exists.elim (sep_extract_eq2 h) fun _ hex =>
    have hr := hs hex.1; ⟨storeOk_frame hex.2 hr.1, sep_eq_subst hr.2 (storeMem_frame hex.2 hr.1 v)⟩
private theorem fbi_st_l3 {A A' B C D : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    {m : Mem 64} (h : (A ⋆ B ⋆ C ⋆ D) m)
    (hs : ∀ {m1}, A m1 → storeOk m1 t a ∧ A' (storeMem m1 t a v)) :
    storeOk m t a ∧ (A' ⋆ B ⋆ C ⋆ D) (storeMem m t a v) :=
  fbi_st_l h fun a => fbi_st_l a fun a => fbi_st_l a hs
private theorem fbi_ld_r {P : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {xs : List (Val t)} {i : Nat}
    {m : Mem 64} (hb : t.bytes ≤ 2 ^ 64) (hi : i < xs.length) (h : (P ⋆ array a xs) m) :
    loadVal m t (a + BitVec.ofNat 64 (t.bytes * i)) = some (xs[i]'hi) :=
  loadVal_array hb hi (sep_comm P (array a xs) ▸ h)
private theorem fbi_st_r {P : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {xs : List (Val t)} {i : Nat}
    {m : Mem 64} (v : Val t) (hb : t.bytes ≤ 2 ^ 64) (hi : i < xs.length)
    (h : (P ⋆ array a xs) m) :
    storeOk m t (a + BitVec.ofNat 64 (t.bytes * i)) ∧
    (P ⋆ array a (xs.set i v)) (storeMem m t (a + BitVec.ofNat 64 (t.bytes * i)) v) :=
  have hr := store_array v hb hi (sep_comm P (array a xs) ▸ h)
  ⟨hr.1, sep_comm (array a (xs.set i v)) P ▸ hr.2⟩
private theorem fbi_hdr_ld_base {h0 : FullHdr} {hp val : BitVec 64} {off : Nat} {m : Mem 64}
    (hoff : off + 8 ≤ 1152) (hslice : (h0.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hh : h0.At hp = m) : loadVal m i64 (hp + BitVec.ofNat 64 off) = some val := by
  have hbl := FullHdr.toBytes_length h0
  have hsp := bytes_slice hp h0.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hslice] at hsp; have hm1 : bytes hp h0.toBytes m := hh
  rw [hsp] at hm1; exact loadVal_cell64 hm1
private theorem fbi_hdr_st_base {h0 h1 : FullHdr} {hp v0 v : BitVec 64} {off : Nat} {m : Mem 64}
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

private theorem fbi_func_wp_congr {as rs : List Ty} {Γ : Env} {fn : Func as rs} {args : Tup Val as}
    {m : Mem 64} {Q : Post rs} {X : XPost} {e : Expr Val Cont rs}
    (he : @fn Val Cont args = e) (h : wp Γ Q X e m) : Func.wp Γ fn args m Q X :=
  show wp Γ Q X (@fn Val Cont args) m from he.symm ▸ h

private noncomputable def fiLd64 (hp : Val i64) (off : BitVec 64)
    (k : Val i64 → Expr Val Cont []) : Expr Val Cont [] :=
  .let_ (fbOp2 (.add i64) (.var hp) (.imm off)) fun p => .load i64 (.var p.1) k
private noncomputable def fiIdx (base idx : Arg Val i64)
    (k : Tup Val [i64] → Expr Val Cont []) : Expr Val Cont [] :=
  .let_ (fbOp2 (.mul i64) idx (.imm 4#64)) fun o => .let_ (fbOp2 (.add i64) base (.var o.1)) k
private noncomputable def fiShl1 (x : Val i64)
    (k : Tup Val [i64] → Expr Val Cont []) : Expr Val Cont [] :=
  .let_ (fbOp1 (.sext 32 64) (.imm 1#32)) fun s => .let_ (fbOp2 (.shl i64) (.var x) (.var s.1)) k
private noncomputable def fiLshr1 (x : Val i64)
    (k : Tup Val [i64] → Expr Val Cont []) : Expr Val Cont [] :=
  .let_ (fbOp1 (.sext 32 64) (.imm 1#32)) fun s => .let_ (fbOp2 (.lshr i64) (.var x) (.var s.1)) k

private noncomputable def fbiValSgnAst (vals idx : Val i64) (o : CmpOp)
    (e₁ e₂ : Expr Val Cont []) : Expr Val Cont [] :=
  .let_ (fbOp2 (.add i64) (.var vals) (.var idx)) fun pa => .load i8 (.var pa.1) fun v =>
  .let_ (fbOp1 (.trunc 32 8) (.imm 0#32)) fun pz =>
  .let_ (fbOp1 (.sext 8 32) (.var v)) fun sv => .let_ (fbOp1 (.sext 8 32) (.var pz.1)) fun sz =>
  .let_ (fbOp2 (.cmp o i32 .bool rfl) (.var sv.1) (.var sz.1)) fun c => .jnz (.var c.1) e₁ e₂

private noncomputable def fbiLCheckAst (vals lvl l : Val i64) (o : CmpOp)
    (J : Cont [.bool]) : Expr Val Cont [] :=
  fiLshr1 l fun sh => fiIdx (.var lvl) (.var sh.1) fun lp => .load i32 (.var lp.1) fun ld =>
  .let_ (fbOp2 (.cmp .eq i32 .bool rfl) (.var ld) (.imm 0#32)) fun c0 =>
  .jnz (.var c0.1)
    (fbiValSgnAst vals l o (.jump J (.imm true, ())) (.jump J (.imm false, ())))
    (.jump J (.imm false, ()))

private noncomputable def fbiOCheckAst (vals lvl nlits : Val i64) (ot : Val i32) (o : CmpOp)
    (J : Cont [.bool]) : Expr Val Cont [] :=
  .let_ (fbOp1 (.zext 32 64) (.var ot)) fun oz =>
  .let_ (fbOp2 (.cmp .ult i64 .bool rfl) (.var oz.1) (.var nlits)) fun clt =>
  .jnz (.var clt.1)
    (.let_ (fbOp2 (.lshr i32) (.var ot) (.imm 1#32)) fun os =>
     .let_ (fbOp1 (.zext 32 64) (.var os.1)) fun osz =>
     fiIdx (.var lvl) (.var osz.1) fun lp => .load i32 (.var lp.1) fun ld =>
     .let_ (fbOp2 (.cmp .eq i32 .bool rfl) (.var ld) (.imm 0#32)) fun c0 =>
     .jnz (.var c0.1)
       (.let_ (fbOp1 (.zext 32 64) (.var ot)) fun oz1 =>
        fbiValSgnAst vals oz1.1 o (.jump J (.imm true, ())) (.jump J (.imm false, ())))
       (.jump J (.imm false, ())))
    (.jump J (.imm false, ()))

private noncomputable def fbiDropAst (nlits seen : Val i64) (ot ltag lneg : Val i32)
    (lfix ofix : Bool) (J : Cont [.bool]) : Expr Val Cont [] :=
  .jnz (.var lfix) (.jump J (.imm true, ()))
    (.jnz (.var ofix) (.jump J (.imm true, ()))
      (.let_ (fbOp2 (.cmp .eq i32 .bool rfl) (.var ot) (.var lneg)) fun ceq =>
       .jnz (.var ceq.1) (.jump J (.imm true, ()))
         (.let_ (fbOp1 (.zext 32 64) (.var ot)) fun oz =>
          .let_ (fbOp2 (.cmp .ult i64 .bool rfl) (.var oz.1) (.var nlits)) fun clt =>
          .jnz (.var clt.1)
            (.let_ (fbOp1 (.zext 32 64) (.var ot)) fun oz1 =>
             fiIdx (.var seen) (.var oz1.1) fun sp => .load i32 (.var sp.1) fun ld =>
             .let_ (fbOp2 (.cmp .eq i32 .bool rfl) (.var ld) (.var ltag)) fun cs =>
             .jnz (.var cs.1) (.jump J (.imm true, ())) (.jump J (.imm false, ())))
            (.jump J (.imm false, ())))))

private noncomputable def fbiBinBodyAst (hp cv nlits vals lvl fl wstk seen l p q : Val i64)
    (w0 ot ltag : Val i32) (drop : Bool) (JB : Cont [i64, i64]) : Expr Val Cont [] :=
  .group (sig := [[i64]]) (fun _ => Blocks.cons (fun p2 =>
      .let_ (fbOp2 (.add i64) (.var p) (.imm 1#64)) fun p1 => .jump JB (.var p1.1, .var p2.1, ()))
      Blocks.nil) fun Jq =>
  .jnz (.var drop)
    (.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => .jump Jq.1 (.var q, ())) Blocks.nil)
      fun Jn => fbDelBinAst hp l ot vals fl lvl cv Jn.1)
    (.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
        fiIdx (.var wstk) (.var q) fun pa => .store (t := i32) (.var w0) (.var pa.1)
          (.let_ (fbOp2 (.add i64) (.var q) (.imm 1#64)) fun q1 => .jump Jq.1 (.var q1.1, ())))
        Blocks.nil) fun Js =>
      .let_ (fbOp1 (.zext 32 64) (.var ot)) fun oz =>
      .let_ (fbOp2 (.cmp .ult i64 .bool rfl) (.var oz.1) (.var nlits)) fun clt =>
      .jnz (.var clt.1)
        (.let_ (fbOp1 (.zext 32 64) (.var ot)) fun oz1 =>
         fiIdx (.var seen) (.var oz1.1) fun sp =>
         .store (t := i32) (.var ltag) (.var sp.1) (.jump Js.1 ()))
        (.jump Js.1 ()))

private noncomputable def fbiBinStepAst (hp cv nlits vals lvl fl wstk seen : Val i64)
    (prop_done : Bool) (l p q : Val i64) (w0 ot : Val i32) (lfix : Bool)
    (ltag lneg : Val i32) (JB : Cont [i64, i64]) : Expr Val Cont [] :=
  .group (sig := [[.bool]]) (fun _ => Blocks.cons (fun pos =>
      .group (sig := [[.bool]]) (fun _ => Blocks.cons (fun pof =>
          .group (sig := [[.bool]]) (fun _ => Blocks.cons (fun pdr =>
              fbiBinBodyAst hp cv nlits vals lvl fl wstk seen l p q w0 ot ltag pdr.1 JB)
            Blocks.nil) fun Jd => fbiDropAst nlits seen ot ltag lneg lfix pof.1 Jd.1)
        Blocks.nil) fun Jof =>
        .jnz (.var pos.1) (.jump Jof.1 (.imm true, ()))
          (.jnz (.var prop_done) (fbiOCheckAst vals lvl nlits ot .slt Jof.1)
            (.jump Jof.1 (.imm false, ()))))
    Blocks.nil) fun Jos => fbiOCheckAst vals lvl nlits ot .sgt Jos.1

private noncomputable def fbiS0LoopAst (seen nlits : Val i64) (cont : Expr Val Cont []) :
    Expr Val Cont [] :=
  .group (sig := [[i64]]) (fun Js => Blocks.cons (fun ps =>
      .let_ (fbOp2 (.cmp .ult i64 .bool rfl) (.var ps.1) (.var nlits)) fun c =>
      .jnz (.var c.1)
        (fiIdx (.var seen) (.var ps.1) fun pa => .store (t := i32) (.imm 0xFFFFFFFF#32) (.var pa.1)
          (.let_ (fbOp2 (.add i64) (.var ps.1) (.imm 1#64)) fun s1 => .jump Js.1 (.var s1.1, ())))
        cont) Blocks.nil) fun Js => .jump Js.1 (.imm 0#64, ())

private noncomputable def fbiKLoopAst (wstk endv q : Val i64) (cont : Expr Val Cont []) :
    Expr Val Cont [] :=
  .group (sig := [[i64]]) (fun Js => Blocks.cons (fun pk =>
      .let_ (fbOp2 (.cmp .ult i64 .bool rfl) (.var pk.1) (.var endv)) fun c =>
      .jnz (.var c.1)
        (fiIdx (.var wstk) (.var pk.1) fun pa => .store (t := i32) (.imm 0xFFFFFFFF#32) (.var pa.1)
          (.let_ (fbOp2 (.add i64) (.var pk.1) (.imm 1#64)) fun k1 => .jump Js.1 (.var k1.1, ())))
        cont) Blocks.nil) fun Js => .jump Js.1 (.var q, ())

private noncomputable def fbiLPostAst (hp wvec l off endv q : Val i64) (JL : Cont [i64]) :
    Expr Val Cont [] :=
  .group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
      fiLd64 hp 464#64 fun ld => .let_ (fbOp2 (.sub i64) (.var endv) (.var q)) fun rem =>
      .let_ (fbOp2 (.add i64) (.var ld) (.var rem.1)) fun nwu =>
      .let_ (fbOp2 (.add i64) (.var hp) (.imm 464#64)) fun pwu =>
      .store (t := i64) (.var nwu.1) (.var pwu.1)
        (.let_ (fbOp2 (.add i64) (.var l) (.imm 1#64)) fun l1 => .jump JL (.var l1.1, ())))
      Blocks.nil) fun Js =>
  .let_ (fbOp2 (.cmp .eq i64 .bool rfl) (.var q) (.var off)) fun ceq =>
  .jnz (.var ceq.1)
    (fiShl1 l fun l0 => fiIdx (.var wvec) (.var l0.1) fun a0 =>
     .store (t := i32) (.imm 0#32) (.var a0.1)
       (fiShl1 l fun l1 => .let_ (fbOp2 (.add i64) (.var l1.1) (.imm 1#64)) fun idx =>
        fiIdx (.var wvec) (.var idx.1) fun a1 =>
        .store (t := i32) (.imm 0#32) (.var a1.1) (.jump Js.1 ())))
    (fiShl1 l fun l1 => .let_ (fbOp2 (.add i64) (.var l1.1) (.imm 1#64)) fun idx =>
     fiIdx (.var wvec) (.var idx.1) fun a1 =>
     .let_ (fbOp2 (.sub i64) (.var q) (.var off)) fun d =>
     .let_ (fbOp1 (.trunc 64 32) (.var d.1)) fun d32 =>
     .store (t := i32) (.var d32.1) (.var a1.1) (.jump Js.1 ()))

private noncomputable def fbiDefragAst (hp : Val i64) : Expr Val Cont [] :=
  .group (sig := [[]]) (fun _ => Blocks.cons (fun _ => .ret ()) Blocks.nil) fun Js =>
  .group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
      fiLd64 hp 464#64 fun ld1 => .let_ (fbOp2 (.mul i64) (.var ld1) (.imm 4#64)) fun m1 =>
      fiLd64 hp 56#64 fun ld2 => .let_ (fbOp2 (.mul i64) (.var ld2) (.imm 3#64)) fun m2 =>
      .let_ (fbOp2 (.cmp .uge i64 .bool rfl) (.var m1.1) (.var m2.1)) fun c =>
      .jnz (.var c.1)
        (.call (as := [i64]) (bs := []) "kissat_defrag_vectors" (.var hp, ())
          fun _ => .jump Js.1 ())
        (.jump Js.1 ())) Blocks.nil) fun Jd =>
  fiLd64 hp 56#64 fun ld1 =>
  .let_ (fbOp2 (.cmp .ugt i64 .bool rfl) (.var ld1) (.imm 262144#64)) fun c1 =>
  .jnz (.var c1.1) (.jump Jd.1 ())
    (fiLd64 hp 56#64 fun ld2 => .let_ (fbOp2 (.mul i64) (.var ld2) (.imm 4#64)) fun m1 =>
     fiLd64 hp 40#64 fun ld3 => .let_ (fbOp2 (.mul i64) (.var ld3) (.imm 3#64)) fun m2 =>
     .let_ (fbOp2 (.cmp .uge i64 .bool rfl) (.var m1.1) (.var m2.1)) fun c2 =>
     .jnz (.var c2.1) (.jump Jd.1 ()) (.jump Js.1 ()))

private noncomputable def fbiPLoopAst (hp cv nlits vals lvl fl wvec wstk seen : Val i64)
    (prop_done : Bool) (l off endv : Val i64) (lfix : Bool) (ltag lneg : Val i32)
    (JL : Cont [i64]) : Expr Val Cont [] :=
  .group (sig := [[i64, i64]]) (fun Jp => Blocks.cons (fun pq =>
      .let_ (fbOp2 (.cmp .ult i64 .bool rfl) (.var pq.1) (.var endv)) fun c =>
      .jnz (.var c.1)
        (fiIdx (.var wstk) (.var pq.1) fun a => .load i32 (.var a.1) fun w0 =>
         .group (sig := [[i64, i64]])
           (fun _ => Blocks.cons (fun x => .jump Jp.1 (.var x.1, .var x.2.1, ())) Blocks.nil)
           fun JB =>
           .let_ (fbOp2 (.and i32) (.var w0) (.imm 0x80000000#32)) fun flg =>
           .let_ (fbOp2 (.cmp .ne i32 .bool rfl) (.var flg.1) (.imm 0#32)) fun cb =>
           .jnz (.var cb.1)
             (.let_ (fbOp2 (.and i32) (.var w0) (.imm 0x7FFFFFFF#32)) fun ot =>
              fbiBinStepAst hp cv nlits vals lvl fl wstk seen prop_done l pq.1 pq.2.1
                w0 ot.1 lfix ltag lneg JB.1)
             (.let_ (fbOp2 (.add i64) (.var pq.1) (.imm 2#64)) fun p2 =>
              .jump JB.1 (.var p2.1, .var pq.2.1, ())))
        (fbiKLoopAst wstk endv pq.2.1 (fbiLPostAst hp wvec l off endv pq.2.1 JL))) Blocks.nil)
    fun Jp => .jump Jp.1 (.var off, .var off, ())

private noncomputable def fbiOuterLoopAst (hp cv nlits vals lvl fl wvec wstk seen : Val i64)
    (prop_done : Bool) : Expr Val Cont [] :=
  .group (sig := [[i64]]) (fun JL => Blocks.cons (fun pl =>
      .let_ (fbOp2 (.cmp .ult i64 .bool rfl) (.var pl.1) (.var nlits)) fun c =>
      .jnz (.var c.1)
        (fiShl1 pl.1 fun l0 => fiIdx (.var wvec) (.var l0.1) fun a0 =>
         .load i32 (.var a0.1) fun v0 =>
         .let_ (fbOp1 (.zext 32 64) (.var v0)) fun off =>
         fiShl1 pl.1 fun l1 => .let_ (fbOp2 (.add i64) (.var l1.1) (.imm 1#64)) fun l1p =>
         fiIdx (.var wvec) (.var l1p.1) fun a1 => .load i32 (.var a1.1) fun v1 =>
         .let_ (fbOp1 (.zext 32 64) (.var v1)) fun sz =>
         .let_ (fbOp2 (.cmp .eq i64 .bool rfl) (.var sz.1) (.imm 0#64)) fun cz =>
         .jnz (.var cz.1)
           (fiShl1 pl.1 fun l2 => fiIdx (.var wvec) (.var l2.1) fun a2 =>
            .store (t := i32) (.imm 0#32) (.var a2.1)
              (.let_ (fbOp2 (.add i64) (.var pl.1) (.imm 1#64)) fun l3 =>
                .jump JL.1 (.var l3.1, ())))
           (.group (sig := [[.bool]]) (fun _ => Blocks.cons (fun pls =>
               .group (sig := [[.bool]]) (fun _ => Blocks.cons (fun plf =>
                   .let_ (fbOp1 (.trunc 64 32) (.var pl.1)) fun ltag =>
                   .let_ (fbOp2 (.xor i32) (.var ltag.1) (.imm 1#32)) fun lneg =>
                   .let_ (fbOp2 (.add i64) (.var off.1) (.var sz.1)) fun endv =>
                   fbiPLoopAst hp cv nlits vals lvl fl wvec wstk seen prop_done pl.1 off.1 endv.1
                     plf.1 ltag.1 lneg.1 JL.1) Blocks.nil) fun Jlf =>
                 .jnz (.var pls.1) (.jump Jlf.1 (.imm true, ()))
                   (.jnz (.var prop_done) (fbiLCheckAst vals lvl pl.1 .slt Jlf.1)
                     (.jump Jlf.1 (.imm false, ())))) Blocks.nil)
             fun Jls => fbiLCheckAst vals lvl pl.1 .sgt Jls.1))
        (fbiDefragAst hp)) Blocks.nil) fun JL => .jump JL.1 (.imm 0#64, ())

private noncomputable def fbiMainAst (hp : Val i64) : Expr Val Cont [] :=
  fiLd64 hp 776#64 fun cv => fiShl1 cv fun nl =>
  fiLd64 hp 64#64 fun va => fiLd64 hp 80#64 fun lv => fiLd64 hp 800#64 fun fp =>
  fiLd64 hp 104#64 fun wv => fiLd64 hp 120#64 fun ws => fiLd64 hp 408#64 fun sn =>
  fiLd64 hp 152#64 fun pr => fiLd64 hp 144#64 fun te =>
  .let_ (fbOp2 (.cmp .uge i64 .bool rfl) (.var pr) (.var te)) fun pd =>
  fbiS0LoopAst sn nl.1 (fbiOuterLoopAst hp cv nl.1 va lv fp wv ws sn pd.1)

/-! ## 2. Fused `O(1)` Head-Step & Phase-AST Combinators -/

section HeadKit
variable {Γ : Env} {Q : Post []} {X : XPost} {hp wu nb : BitVec 64} {h : FullHdr}
  {vals : List (BitVec 8)} {lvl fl wvec wstk wsort : List (BitVec 32)} {R : Mem 64 → Prop}
  {m : Mem 64}

private theorem fbi_ld_hdr {off : Nat} {val : BitVec 64} {k : Val i64 → Expr Val Cont []}
    (hoff : off + 8 ≤ 1152)
    (hslice : (((h.set_wusable wu).set_num_binary nb).toBytes.drop off).take 8 =
      Int.toBytes 8 val.toInt)
    (hm : FbiMem hp h wu nb vals lvl fl wvec wstk wsort R m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (fiLd64 hp (BitVec.ofNat 64 off) k) m := by
  unfold fiLd64
  exact head_wp_add rfl rfl ⟨val,
    fbi_ld_l3 hm fun a => fbi_ld_l3 a fun a => fbi_ld_l a (fbi_hdr_ld_base hoff hslice), hk⟩
private theorem fbi_ld_vals {idx : BitVec 64} {n : Nat} {k : Val i8 → Expr Val Cont []}
    (hn : idx.toNat = n) (hlt : n < vals.length)
    (hm : FbiMem hp h wu nb vals lvl fl wvec wstk wsort R m) (hk : wp Γ Q X (k (vals[n]'hlt)) m) :
    wp Γ Q X (.let_ (fbOp2 (.add i64) (.var h.values) (.var idx)) fun p =>
      .load i8 (.var p.1) k) m :=
  head_wp_add rfl rfl ⟨vals[n]'hlt, (fbi_addr1 hn).symm ▸
    fbi_ld_l3 hm fun a => fbi_ld_l3 a fun a => fbi_ld_r (t := i8) (by decide) hlt a, hk⟩
private theorem fbi_ld_lvl {idx : BitVec 64} {n : Nat} {k : Val i32 → Expr Val Cont []}
    (hn : idx.toNat = n) (hlt : n < lvl.length)
    (hm : FbiMem hp h wu nb vals lvl fl wvec wstk wsort R m) (hk : wp Γ Q X (k (lvl[n]'hlt)) m) :
    wp Γ Q X (fiIdx (.var h.level) (.var idx) fun p => .load i32 (.var p.1) k) m := by
  unfold fiIdx
  exact head_wp_mul rfl rfl <| head_wp_add rfl rfl ⟨lvl[n]'hlt, (fbi_addr4 hn).symm ▸
    fbi_ld_l3 hm fun a => fbi_ld_l a fun a => fbi_ld_l a fun a =>
      fbi_ld_r (t := i32) (by decide) hlt a, hk⟩
private theorem fbi_ld_wvec {idx : BitVec 64} {n : Nat} {k : Val i32 → Expr Val Cont []}
    (hn : idx.toNat = n) (hlt : n < wvec.length)
    (hm : FbiMem hp h wu nb vals lvl fl wvec wstk wsort R m) (hk : wp Γ Q X (k (wvec[n]'hlt)) m) :
    wp Γ Q X (fiIdx (.var h.watch_vec) (.var idx) fun p => .load i32 (.var p.1) k) m := by
  unfold fiIdx
  exact head_wp_mul rfl rfl <| head_wp_add rfl rfl ⟨wvec[n]'hlt, (fbi_addr4 hn).symm ▸
    fbi_ld_l3 hm fun a => fbi_ld_r (t := i32) (by decide) hlt a, hk⟩
private theorem fbi_st_wvec {idx : BitVec 64} {n : Nat} {v : Arg Val i32} {k : Expr Val Cont []}
    (hn : idx.toNat = n) (hlt : n < wvec.length)
    (hm : FbiMem hp h wu nb vals lvl fl wvec wstk wsort R m)
    (hk : ∀ m', FbiMem hp h wu nb vals lvl fl (wvec.set n v.val) wstk wsort R m' → wp Γ Q X k m') :
    wp Γ Q X (fiIdx (.var h.watch_vec) (.var idx) fun p => .store (t := i32) v (.var p.1) k) m := by
  unfold fiIdx
  exact head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    let hs := fbi_st_l3 hm fun a => fbi_st_r (t := i32) v.val (by decide) hlt a
    ⟨(fbi_addr4 hn).symm ▸ hs.1, hk _ ((fbi_addr4 hn).symm ▸ hs.2)⟩
private theorem fbi_ld_wstk {idx : BitVec 64} {n : Nat} {k : Val i32 → Expr Val Cont []}
    (hn : idx.toNat = n) (hlt : n < wstk.length)
    (hm : FbiMem hp h wu nb vals lvl fl wvec wstk wsort R m) (hk : wp Γ Q X (k (wstk[n]'hlt)) m) :
    wp Γ Q X (fiIdx (.var h.watch_stk) (.var idx) fun p => .load i32 (.var p.1) k) m := by
  unfold fiIdx
  exact head_wp_mul rfl rfl <| head_wp_add rfl rfl ⟨wstk[n]'hlt, (fbi_addr4 hn).symm ▸
    fbi_ld_l hm fun a => fbi_ld_l a fun a => fbi_ld_r (t := i32) (by decide) hlt a, hk⟩
private theorem fbi_st_wstk {idx : BitVec 64} {n : Nat} {v : Arg Val i32} {k : Expr Val Cont []}
    (hn : idx.toNat = n) (hlt : n < wstk.length)
    (hm : FbiMem hp h wu nb vals lvl fl wvec wstk wsort R m)
    (hk : ∀ m', FbiMem hp h wu nb vals lvl fl wvec (wstk.set n v.val) wsort R m' → wp Γ Q X k m') :
    wp Γ Q X (fiIdx (.var h.watch_stk) (.var idx) fun p => .store (t := i32) v (.var p.1) k) m := by
  unfold fiIdx
  exact head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    let hs := fbi_st_l hm fun a => fbi_st_l a fun a => fbi_st_r (t := i32) v.val (by decide) hlt a
    ⟨(fbi_addr4 hn).symm ▸ hs.1, hk _ ((fbi_addr4 hn).symm ▸ hs.2)⟩
private theorem fbi_ld_wsort {idx : BitVec 64} {n : Nat} {k : Val i32 → Expr Val Cont []}
    (hn : idx.toNat = n) (hlt : n < wsort.length)
    (hm : FbiMem hp h wu nb vals lvl fl wvec wstk wsort R m) (hk : wp Γ Q X (k (wsort[n]'hlt)) m) :
    wp Γ Q X (fiIdx (.var h.wsort) (.var idx) fun p => .load i32 (.var p.1) k) m := by
  unfold fiIdx
  exact head_wp_mul rfl rfl <| head_wp_add rfl rfl ⟨wsort[n]'hlt, (fbi_addr4 hn).symm ▸
    fbi_ld_l hm fun a => fbi_ld_r (t := i32) (by decide) hlt a, hk⟩
private theorem fbi_st_wsort {idx : BitVec 64} {n : Nat} {v : Arg Val i32} {k : Expr Val Cont []}
    (hn : idx.toNat = n) (hlt : n < wsort.length)
    (hm : FbiMem hp h wu nb vals lvl fl wvec wstk wsort R m)
    (hk : ∀ m', FbiMem hp h wu nb vals lvl fl wvec wstk (wsort.set n v.val) R m' → wp Γ Q X k m') :
    wp Γ Q X (fiIdx (.var h.wsort) (.var idx) fun p => .store (t := i32) v (.var p.1) k) m := by
  unfold fiIdx
  exact head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    let hs := fbi_st_l hm fun a => fbi_st_r (t := i32) v.val (by decide) hlt a
    ⟨(fbi_addr4 hn).symm ▸ hs.1, hk _ ((fbi_addr4 hn).symm ▸ hs.2)⟩
private theorem fbi_shl1 {x : BitVec 64} {k : Tup Val [i64] → Expr Val Cont []}
    (hk : wp Γ Q X (k (x <<< (1 : Nat), ())) m) : wp Γ Q X (fiShl1 x k) m := by
  unfold fiShl1; exact head_wp_sext rfl (by decide) <| head_wp_shl_imm (va := x) rfl rfl hk
private theorem fbi_lshr1 {x : BitVec 64} {k : Tup Val [i64] → Expr Val Cont []}
    (hk : wp Γ Q X (k (x >>> (1 : Nat), ())) m) : wp Γ Q X (fiLshr1 x k) m := by
  unfold fiLshr1; exact head_wp_sext rfl (by decide) <| head_wp_lshr_imm (va := x) rfl rfl hk
private theorem fbi_jump_add {J : Cont [i64]} {n k : Nat}
    (h : J (BitVec.ofNat 64 (n + k), ()) m) :
    wp Γ Q X (.let_ (fbOp2 (.add i64) (.var (BitVec.ofNat 64 n)) (.imm (BitVec.ofNat 64 k)))
      fun p => .jump J (.var p.1, ())) m :=
  head_wp_add rfl rfl <| head_wp_jump rfl (congrArg (·, ()) (fbi_add_ofNat n k)) h
private theorem fbi_jump2_add {J : Cont [i64, i64]} {n k : Nat} {x : BitVec 64}
    (h : J (BitVec.ofNat 64 (n + k), x, ()) m) :
    wp Γ Q X (.let_ (fbOp2 (.add i64) (.var (BitVec.ofNat 64 n)) (.imm (BitVec.ofNat 64 k)))
      fun p => .jump J (.var p.1, .var x, ())) m :=
  head_wp_add rfl rfl <| head_wp_jump rfl (congrArg (fun a => (a, x, ())) (fbi_add_ofNat n k)) h
private theorem fbi_jnz_ult {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont []} (ha : a.val = va) (hb : b.val = vb)
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (fbOp2 (.cmp .ult (.bits n) .bool rfl) a b) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ult ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem fbi_jnz_eq {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont []} (ha : a.val = va) (hb : b.val = vb)
    (hT : va = vb → wp Γ Q X e₁ m) (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (fbOp2 (.cmp .eq (.bits n) .bool rfl) a b) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_eq ha hb <| head_wp_jnz rfl
    (fun ht => hT (beq_iff_eq.mp ht)) (fun hf => hF (beq_eq_false_iff_ne.mp hf))
private theorem fbi_jnz_and_ne0 {w mask : BitVec 32} {e₁ e₂ : Expr Val Cont []}
    (hT : (w &&& mask) ≠ 0#32 → wp Γ Q X e₁ m) (hF : (w &&& mask) = 0#32 → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (fbOp2 (.and i32) (.var w) (.imm mask)) fun p =>
      .let_ (fbOp2 (.cmp .ne i32 .bool rfl) (.var p.1) (.imm 0#32)) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_and rfl rfl <| head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (bne_iff_ne.mp ht)) (fun hf => hF (bne_eq_false_iff_eq.mp hf))

private theorem fbi_ld_off_sz_jnz {l : Nat} {eZ : Expr Val Cont []}
    {eNZ : Tup Val [i64] → Tup Val [i64] → Expr Val Cont []}
    (h2l : (BitVec.ofNat 64 l <<< (1 : Nat)).toNat = 2 * l)
    (h2l1 : (BitVec.ofNat 64 l <<< (1 : Nat) + 1#64).toNat = 2 * l + 1)
    (h2l_lt : 2 * l < wvec.length) (h2l1_lt : 2 * l + 1 < wvec.length)
    (hm : FbiMem hp h wu nb vals lvl fl wvec wstk wsort R m)
    (hZ : (wvec[2 * l + 1]'h2l1_lt).setWidth 64 = 0#64 → wp Γ Q X eZ m)
    (hNZ : (wvec[2 * l + 1]'h2l1_lt).setWidth 64 ≠ 0#64 →
      wp Γ Q X (eNZ ((wvec[2 * l]'h2l_lt).setWidth 64, ())
        ((wvec[2 * l + 1]'h2l1_lt).setWidth 64, ())) m) :
    wp Γ Q X
      (fiShl1 (BitVec.ofNat 64 l) fun l0 => fiIdx (.var h.watch_vec) (.var l0.1) fun a0 =>
       .load i32 (.var a0.1) fun v0 => .let_ (fbOp1 (.zext 32 64) (.var v0)) fun off =>
       fiShl1 (BitVec.ofNat 64 l) fun l1 =>
       .let_ (fbOp2 (.add i64) (.var l1.1) (.imm 1#64)) fun p =>
       fiIdx (.var h.watch_vec) (.var p.1) fun a1 => .load i32 (.var a1.1) fun v1 =>
       .let_ (fbOp1 (.zext 32 64) (.var v1)) fun sz =>
       .let_ (fbOp2 (.cmp .eq i64 .bool rfl) (.var sz.1) (.imm 0#64)) fun c =>
       .jnz (.var c.1) eZ (eNZ off sz)) m :=
  fbi_shl1 <| fbi_ld_wvec h2l h2l_lt hm <| head_wp_zext rfl (by decide) <|
    fbi_shl1 <| head_wp_add rfl rfl <| fbi_ld_wvec h2l1 h2l1_lt hm <|
    head_wp_zext rfl (by decide) <| fbi_jnz_eq rfl rfl hZ hNZ

private theorem fbi_ld_w0_branch {p : Nat} {Jp : Cont [i64, i64]}
    {eB : Val i32 → Tup Cont [[i64, i64]] → Tup Val [i32] → Expr Val Cont []}
    {eL : Val i32 → Tup Cont [[i64, i64]] → Expr Val Cont []}
    (hp_n : (BitVec.ofNat 64 p).toNat = p) (hp_w : p < wstk.length)
    (hm : FbiMem hp h wu nb vals lvl fl wvec wstk wsort R m)
    (hB : ∀ JB : Cont [i64, i64], (∀ xs m', Jp xs m' → JB xs m') →
      ((wstk[p]'hp_w) &&& 0x80000000#32) ≠ 0#32 →
      wp Γ Q X (eB (wstk[p]'hp_w) (JB, ()) ((wstk[p]'hp_w) &&& 0x7FFFFFFF#32, ())) m)
    (hL : ∀ JB : Cont [i64, i64], (∀ xs m', Jp xs m' → JB xs m') →
      ((wstk[p]'hp_w) &&& 0x80000000#32) = 0#32 →
      wp Γ Q X (eL (wstk[p]'hp_w) (JB, ())) m) :
    wp Γ Q X
      (fiIdx (.var h.watch_stk) (.var (BitVec.ofNat 64 p)) fun a => .load i32 (.var a.1) fun w0 =>
       .group (sig := [[i64, i64]])
         (fun _ => Blocks.cons (fun x => .jump Jp (.var x.1, .var x.2.1, ())) Blocks.nil) fun JB =>
         .let_ (fbOp2 (.and i32) (.var w0) (.imm 0x80000000#32)) fun flg =>
         .let_ (fbOp2 (.cmp .ne i32 .bool rfl) (.var flg.1) (.imm 0#32)) fun c =>
         .jnz (.var c.1)
           (.let_ (fbOp2 (.and i32) (.var w0) (.imm 0x7FFFFFFF#32)) fun ot => eB w0 JB ot)
           (eL w0 JB)) m :=
  fbi_ld_wstk hp_n hp_w hm <| wp_join_group (fun xs m' => Jp xs m') (fun _ _ _ h => h)
    fun JB hJB => fbi_jnz_and_ne0 (fun hbin => head_wp_and rfl rfl (hB JB hJB hbin))
      (fun hlg => hL JB hJB hlg)

private theorem fbi_val_sgn_wp {idx : BitVec 64} {n : Nat} {o : CmpOp}
    {e₁ e₂ : Expr Val Cont []} (hn : idx.toNat = n) (hlt : n < vals.length)
    (hm : FbiMem hp h wu nb vals lvl fl wvec wstk wsort R m)
    (hT : wp Γ Q X e₁ m) (hF : wp Γ Q X e₂ m) :
    wp Γ Q X (fbiValSgnAst h.values idx o e₁ e₂) m := by
  unfold fbiValSgnAst
  exact fbi_ld_vals hn hlt hm <| head_wp_trunc rfl (by decide) <| head_wp_sext rfl (by decide) <|
    head_wp_sext rfl (by decide) <| head_wp_cmp_bits rfl rfl <|
    head_wp_jnz rfl (fun _ => hT) (fun _ => hF)

private theorem fbi_lcheck_wp {l : Nat} {o : CmpOp} {J : Cont [.bool]}
    (hl64 : l < 2 ^ 64) (hl_v : l < vals.length) (hl_lvl : l / 2 < lvl.length)
    (hm : FbiMem hp h wu nb vals lvl fl wvec wstk wsort R m) (hJ : ∀ b : Bool, J (b, ()) m) :
    wp Γ Q X (fbiLCheckAst h.values h.level (BitVec.ofNat 64 l) o J) m := by
  unfold fbiLCheckAst; have hl_n := fbi_ofNat64_toNat hl64
  have hsh : (BitVec.ofNat 64 l >>> (1 : Nat)).toNat = l / 2 := (fbi_shr1_64 _).trans (by rw [hl_n])
  exact fbi_lshr1 <| fbi_ld_lvl hsh hl_lvl hm <| head_wp_cmp_eq rfl rfl <|
    head_wp_jnz rfl
      (fun _ => fbi_val_sgn_wp hl_n hl_v hm (head_wp_jump rfl rfl (hJ true))
        (head_wp_jump rfl rfl (hJ false)))
      (fun _ => head_wp_jump rfl rfl (hJ false))

private theorem fbi_ocheck_wp {ot : BitVec 32} {nlits : BitVec 64} {o : CmpOp} {J : Cont [.bool]}
    (ho_v : ot.toNat < vals.length) (ho_lvl : ot.toNat / 2 < lvl.length)
    (hm : FbiMem hp h wu nb vals lvl fl wvec wstk wsort R m) (hJ : ∀ b : Bool, J (b, ()) m) :
    wp Γ Q X (fbiOCheckAst h.values h.level nlits ot o J) m := by
  unfold fbiOCheckAst
  have hsh : ((ot >>> (1 : Nat)).setWidth 64).toNat = ot.toNat / 2 :=
    (fbi_z64 _).trans (fbi_shr1_32 ot)
  exact head_wp_zext rfl (by decide) <| head_wp_cmp_ult rfl rfl <|
    head_wp_jnz rfl (fun _ => head_wp_lshr_imm (va := ot) rfl rfl <|
      head_wp_zext rfl (by decide) <| fbi_ld_lvl hsh ho_lvl hm <| head_wp_cmp_eq rfl rfl <|
      head_wp_jnz rfl (fun _ => head_wp_zext rfl (by decide) <|
        fbi_val_sgn_wp (fbi_z64 ot) ho_v hm (head_wp_jump rfl rfl (hJ true))
          (head_wp_jump rfl rfl (hJ false)))
        (fun _ => head_wp_jump rfl rfl (hJ false)))
      (fun _ => head_wp_jump rfl rfl (hJ false))

private theorem fbi_drop_wp {nlits : BitVec 64} {ot ltag lneg : BitVec 32} {lfix ofix : Bool}
    {J : Cont [.bool]} (ho_ws : ot.toNat < wsort.length)
    (hm : FbiMem hp h wu nb vals lvl fl wvec wstk wsort R m) (hJ : ∀ b : Bool, J (b, ()) m) :
    wp Γ Q X (fbiDropAst nlits h.wsort ot ltag lneg lfix ofix J) m := by
  unfold fbiDropAst
  exact head_wp_jnz rfl (fun _ => head_wp_jump rfl rfl (hJ true)) fun _ =>
    head_wp_jnz rfl (fun _ => head_wp_jump rfl rfl (hJ true)) fun _ =>
    head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl (fun _ => head_wp_jump rfl rfl (hJ true)) fun _ =>
    head_wp_zext rfl (by decide) <| head_wp_cmp_ult rfl rfl <|
    head_wp_jnz rfl
      (fun _ => head_wp_zext rfl (by decide) <| fbi_ld_wsort (fbi_z64 ot) ho_ws hm <|
        head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
          (fun _ => head_wp_jump rfl rfl (hJ true)) (fun _ => head_wp_jump rfl rfl (hJ false)))
      (fun _ => head_wp_jump rfl rfl (hJ false))

private theorem fbi_bin_body_step {l p q : Nat} {nlits : BitVec 64} {w0 ltag : BitVec 32}
    {drop : Bool} {JB : Cont [i64, i64]}
    (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat) (hmx : h.max_vars.toNat < 2 * 2 ^ 28)
    (hval : vals.length = 2 * h.max_vars.toNat) (hlvl : lvl.length = h.max_vars.toNat)
    (hfl : fl.length = h.max_vars.toNat) (hws : wsort.length = 2 * h.max_vars.toNat)
    (ho_ws : (w0 &&& 0x7FFFFFFF#32).toNat < wsort.length)
    (hq_n : (BitVec.ofNat 64 q).toNat = q) (hq_w : q < wstk.length)
    (hm : FbiMem hp h wu nb vals lvl fl wvec wstk wsort R m)
    (hDel : ∀ nb' fl' mN, fl'.length = h.max_vars.toNat →
      FbiMem hp h wu nb' vals lvl fl' wvec wstk wsort R mN →
      JB (BitVec.ofNat 64 (p + 1), BitVec.ofNat 64 q, ()) mN)
    (hKeep : ∀ wsort' m', wsort'.length = 2 * h.max_vars.toNat →
      FbiMem hp h wu nb vals lvl fl wvec (wstk.set q w0) wsort' R m' →
      JB (BitVec.ofNat 64 (p + 1), BitVec.ofNat 64 (q + 1), ()) m') :
    wp Γ Q X (fbiBinBodyAst hp h.cur_vars nlits h.values h.level h.flags h.watch_stk h.wsort
      (BitVec.ofNat 64 l) (BitVec.ofNat 64 p) (BitVec.ofNat 64 q) w0 (w0 &&& 0x7FFFFFFF#32)
      ltag drop JB) m := by
  unfold fbiBinBodyAst
  refine wp_join_group (fun args mQ => JB (BitVec.ofNat 64 (p + 1), args.1, ()) mQ)
    (fun _ _ _ h => fbi_jump2_add h) fun Jq hJq => ?_
  refine head_wp_jnz rfl (fun _ => ?_) (fun _ => ?_)
  · exact wp_join0 (fun mN => Jq (BitVec.ofNat 64 q, ()) mN) (fun _ _ h => h) fun _ hJn =>
      fb_del_bin_wp hcv hmx hval hlvl hfl (fbiMem_to_flush hm) fun nb' fl' mN hfl' hmN =>
        hJn mN <| hJq _ mN <| hDel nb' fl' mN hfl' (fbiMem_of_flush hmN)
  · refine wp_join0 (fun mW => ∃ wsort', wsort'.length = 2 * h.max_vars.toNat ∧
        FbiMem hp h wu nb vals lvl fl wvec wstk wsort' R mW)
      (fun _ mW ⟨wsort', hws', hmW⟩ => by
        dsimp only [Blocks.get]
        exact fbi_st_wstk (v := .var w0) hq_n hq_w hmW fun m' hm' =>
          fbi_jump_add <| hJq _ m' <| hKeep wsort' m' hws' hm')
      (fun _ hJs => head_wp_zext rfl (by decide) <| head_wp_cmp_ult rfl rfl <|
        head_wp_jnz rfl
          (fun _ => head_wp_zext rfl (by decide) <|
            fbi_st_wsort (v := .var ltag) (fbi_z64 _) ho_ws hm fun mW hmW =>
              head_wp_jump rfl rfl <| hJs mW ⟨_, List.length_set.trans hws, hmW⟩)
          (fun _ => head_wp_jump rfl rfl <| hJs m ⟨wsort, hws, hm⟩))

private theorem fbi_bin_step {l p q : Nat} {nlits : BitVec 64} {w0 ltag lneg : BitVec 32}
    {prop_done lfix : Bool} {JB : Cont [i64, i64]}
    (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat) (hmx : h.max_vars.toNat < 2 * 2 ^ 28)
    (hval : vals.length = 2 * h.max_vars.toNat) (hlvl : lvl.length = h.max_vars.toNat)
    (hfl : fl.length = h.max_vars.toNat) (hws : wsort.length = 2 * h.max_vars.toNat)
    (ho_v : (w0 &&& 0x7FFFFFFF#32).toNat < vals.length)
    (ho_lvl : (w0 &&& 0x7FFFFFFF#32).toNat / 2 < lvl.length)
    (ho_ws : (w0 &&& 0x7FFFFFFF#32).toNat < wsort.length)
    (hq_n : (BitVec.ofNat 64 q).toNat = q) (hq_w : q < wstk.length)
    (hm : FbiMem hp h wu nb vals lvl fl wvec wstk wsort R m)
    (hDel : ∀ nb' fl' mN, fl'.length = h.max_vars.toNat →
      FbiMem hp h wu nb' vals lvl fl' wvec wstk wsort R mN →
      JB (BitVec.ofNat 64 (p + 1), BitVec.ofNat 64 q, ()) mN)
    (hKeep : ∀ wsort' m', wsort'.length = 2 * h.max_vars.toNat →
      FbiMem hp h wu nb vals lvl fl wvec (wstk.set q w0) wsort' R m' →
      JB (BitVec.ofNat 64 (p + 1), BitVec.ofNat 64 (q + 1), ()) m') :
    wp Γ Q X (fbiBinStepAst hp h.cur_vars nlits h.values h.level h.flags h.watch_stk h.wsort
      prop_done (BitVec.ofNat 64 l) (BitVec.ofNat 64 p) (BitVec.ofNat 64 q) w0
      (w0 &&& 0x7FFFFFFF#32) lfix ltag lneg JB) m := by
  unfold fbiBinStepAst
  refine wp_join_group (fun _ m' => m = m') (fun _ pos _ hm1 => ?_)
    (fun _ hJos => fbi_ocheck_wp ho_v ho_lvl hm fun b => hJos (b, ()) m rfl)
  subst hm1
  refine wp_join_group (fun _ m' => m = m') (fun _ pof _ hm2 => ?_)
    (fun _ hJof => head_wp_jnz rfl (fun _ => head_wp_jump rfl rfl (hJof (true, ()) m rfl)) fun _ =>
      head_wp_jnz rfl (fun _ => fbi_ocheck_wp ho_v ho_lvl hm fun b => hJof (b, ()) m rfl)
        (fun _ => head_wp_jump rfl rfl (hJof (false, ()) m rfl)))
  subst hm2
  refine wp_join_group (fun _ m' => m = m') (fun _ pdr _ hm3 => hm3 ▸
      fbi_bin_body_step hcv hmx hval hlvl hfl hws ho_ws hq_n hq_w hm hDel hKeep)
    (fun _ hJd => fbi_drop_wp ho_ws hm fun b => hJd (b, ()) m rfl)

private theorem fbi_s0_loop {nlits : BitVec 64} {cont : Expr Val Cont []}
    (hnl : nlits.toNat = 2 * h.cur_vars.toNat) (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (h2cv64 : 2 * h.cur_vars.toNat < 2 ^ 64) (hws : wsort.length = 2 * h.max_vars.toNat)
    (hm : FbiMem hp h wu nb vals lvl fl wvec wstk wsort R m)
    (hcont : ∀ wsort0 m0', wsort0.length = 2 * h.max_vars.toNat →
      FbiMem hp h wu nb vals lvl fl wvec wstk wsort0 R m0' → wp Γ Q X cont m0') :
    wp Γ Q X (fbiS0LoopAst h.wsort nlits cont) m := by
  unfold fbiS0LoopAst
  refine wp_while_state1 (t := i64) (α := Nat) (fun s => BitVec.ofNat 64 s)
    (fun s => 2 * h.cur_vars.toNat - s)
    (fun s m' => ∃ wsort0, s ≤ 2 * h.cur_vars.toNat ∧ wsort0.length = 2 * h.max_vars.toNat ∧
      FbiMem hp h wu nb vals lvl fl wvec wstk wsort0 R m')
    (fun _ hJ => head_wp_jump rfl rfl <| hJ 0 m ⟨wsort, Nat.zero_le _, hws, hm⟩) ?_
  rintro _ s m' ⟨wsort0, hs_le, hws0, hm'⟩ ih; dsimp only [Blocks.get]
  have hs_n := fbi_ofNat64_toNat (Nat.lt_of_le_of_lt hs_le h2cv64)
  refine fbi_jnz_ult rfl rfl (fun hlt => ?_) (fun _ => hcont wsort0 m' hws0 hm')
  have hs_lt : s < 2 * h.cur_vars.toNat := hs_n ▸ hnl ▸ hlt
  have hs_w : s < wsort0.length := hws0.symm ▸ fbi_lit_lt_2mv hs_lt hcv
  exact fbi_st_wsort (v := .imm 0xFFFFFFFF#32) hs_n hs_w hm' fun m'' hm'' =>
    fbi_jump_add <| ih (s + 1) m'' (fbi_sub_succ hs_lt)
      ⟨wsort0.set s 0xFFFFFFFF#32, Nat.succ_le_of_lt hs_lt, List.length_set.trans hws0, hm''⟩

private theorem fbi_k_loop {off sz q : Nat} {endv : BitVec 64} {cont : Expr Val Cont []}
    (hwc : h.wcap.toNat < 2 * 2 ^ 28) (hlen1 : wstk.length = h.wcap.toNat)
    (hbd_le : off + sz ≤ h.wlen.toNat) (hwle : h.wlen.toNat ≤ h.wcap.toNat)
    (hqp : q ≤ off + sz) (hend : endv.toNat = off + sz)
    (hm : FbiMem hp h wu nb vals lvl fl wvec wstk wsort R m)
    (hcont : ∀ wstk2 m2, wstk2.length = h.wcap.toNat →
      (∀ idx, idx < q ∨ off + sz ≤ idx → wstk2[idx]? = wstk[idx]?) →
      FbiMem hp h wu nb vals lvl fl wvec wstk2 wsort R m2 → wp Γ Q X cont m2) :
    wp Γ Q X (fbiKLoopAst h.watch_stk endv (BitVec.ofNat 64 q) cont) m := by
  unfold fbiKLoopAst
  have hbd_wc : off + sz ≤ h.wcap.toNat := Nat.le_trans hbd_le hwle
  have hbd64 : off + sz < 2 ^ 64 := fbi_lt29_lt64 (Nat.lt_of_le_of_lt hbd_wc hwc)
  refine wp_while_state1 (t := i64) (α := Nat) (fun k => BitVec.ofNat 64 k) (fun k => off + sz - k)
    (fun k m2 => ∃ wstk2, q ≤ k ∧ k ≤ off + sz ∧ wstk2.length = h.wcap.toNat ∧
      (∀ idx, idx < q ∨ off + sz ≤ idx → wstk2[idx]? = wstk[idx]?) ∧
      FbiMem hp h wu nb vals lvl fl wvec wstk2 wsort R m2)
    (fun _ hJ => head_wp_jump rfl rfl <|
      hJ q m ⟨wstk, Nat.le_refl q, hqp, hlen1, fun _ _ => rfl, hm⟩) ?_
  rintro _ k m2 ⟨wstk2, hqk, hke, hlen2, hout2, hm2⟩ ih; dsimp only [Blocks.get]
  have hk_n := fbi_ofNat64_toNat (Nat.lt_of_le_of_lt hke hbd64)
  refine fbi_jnz_ult rfl rfl (fun hlt => ?_) (fun _ => hcont wstk2 m2 hlen2 hout2 hm2)
  have hk_lt : k < off + sz := hk_n ▸ hend ▸ hlt
  have hk_w : k < wstk2.length := hlen2.symm ▸ Nat.lt_of_lt_of_le hk_lt hbd_wc
  refine fbi_st_wstk (v := .imm 0xFFFFFFFF#32) hk_n hk_w hm2 fun m3 hm3 =>
    fbi_jump_add <| ih (k + 1) m3 (fbi_sub_succ hk_lt) ⟨wstk2.set k 0xFFFFFFFF#32,
      Nat.le_succ_of_le hqk, Nat.succ_le_of_lt hk_lt, List.length_set.trans hlen2,
      fun idx hidx => by
        have hne : k ≠ idx := hidx.elim
          (fun hi => Nat.ne_of_gt (Nat.lt_of_lt_of_le hi hqk))
          (fun hi => Nat.ne_of_lt (Nat.lt_of_lt_of_le hk_lt hi))
        rw [List.getElem?_set_ne hne]; exact hout2 idx hidx, hm3⟩

private theorem fbi_l_post_step {l off sz q : Nat} {JL : Cont [i64]}
    {h2l_lt : 2 * l < wvec.length} {h2l1_lt : 2 * l + 1 < wvec.length}
    (h2l_n : (BitVec.ofNat 64 l <<< (1 : Nat)).toNat = 2 * l)
    (h2l1_n : (BitVec.ofNat 64 l <<< (1 : Nat) + 1#64).toNat = 2 * l + 1)
    (hq_n : (BitVec.ofNat 64 q).toNat = q) (hoff_eq : off = (wvec[2 * l]'h2l_lt).toNat)
    (hqbv : (BitVec.ofNat 64 q - (wvec[2 * l]'h2l_lt).setWidth 64).setWidth 32 =
      BitVec.ofNat 32 (q - off))
    (hwu_bv : (wvec[2 * l]'h2l_lt).setWidth 64 + (wvec[2 * l + 1]'h2l1_lt).setWidth 64 -
      BitVec.ofNat 64 q = BitVec.ofNat 64 (off + sz - q))
    (hm : FbiMem hp h wu nb vals lvl fl wvec wstk wsort R m)
    (hZero : q = off → ∀ m',
      FbiMem hp h (wu + BitVec.ofNat 64 (off + sz - q)) nb vals lvl fl
        ((wvec.set (2 * l + 1) (BitVec.ofNat 32 (q - off))).set (2 * l) 0#32) wstk wsort R m' →
      JL (BitVec.ofNat 64 (l + 1), ()) m')
    (hKeep : ∀ m',
      FbiMem hp h (wu + BitVec.ofNat 64 (off + sz - q)) nb vals lvl fl
        (wvec.set (2 * l + 1) (BitVec.ofNat 32 (q - off))) wstk wsort R m' →
      JL (BitVec.ofNat 64 (l + 1), ()) m') :
    wp Γ Q X (fbiLPostAst hp h.watch_vec (BitVec.ofNat 64 l) ((wvec[2 * l]'h2l_lt).setWidth 64)
      ((wvec[2 * l]'h2l_lt).setWidth 64 + (wvec[2 * l + 1]'h2l1_lt).setWidth 64)
      (BitVec.ofNat 64 q) JL) m := by
  unfold fbiLPostAst
  let h0 := (h.set_wusable wu).set_num_binary nb
  refine wp_join0 (fun mW => ∃ wvec',
      FbiMem hp h wu nb vals lvl fl wvec' wstk wsort R mW ∧
      ∀ m', FbiMem hp h (wu + BitVec.ofNat 64 (off + sz - q)) nb vals lvl fl
        wvec' wstk wsort R m' → JL (BitVec.ofNat 64 (l + 1), ()) m') ?_ ?_
  · rintro _ mW ⟨wvec', hmW, hfin⟩; rw [Blocks.get_here]
    refine fbi_ld_hdr (by decide) h0.slice_wusable hmW <|
      head_wp_sub rfl rfl <| head_wp_add rfl rfl <| head_wp_add rfl rfl ?_
    have hs2 := fbi_st_l3 hmW fun a => fbi_st_l3 a fun a => fbi_st_l a
      (fbi_hdr_st_base (h0 := h0)
        (h1 := (h.set_wusable (wu + BitVec.ofNat 64 (off + sz - q))).set_num_binary nb)
        (by decide) h0.slice_wusable (fbi_hdr_wu_upd h wu nb _))
    refine ⟨hs2.1, fbi_jump_add <| hfin _ ?_⟩
    change FbiMem hp h (wu + BitVec.ofNat 64 (off + sz - q)) nb vals lvl fl wvec' wstk wsort R
      (storeMem _ i64 (hp + 464#64)
        (wu + ((wvec[2 * l]'h2l_lt).setWidth 64 + (wvec[2 * l + 1]'h2l1_lt).setWidth 64 -
          BitVec.ofNat 64 q)))
    rw [hwu_bv]; exact hs2.2
  · intro _ hJs
    refine fbi_jnz_eq rfl rfl (fun hq_bv => ?_) (fun _ => ?_)
    · have hq_eq : q = off :=
        hq_n.symm.trans <| (congrArg BitVec.toNat hq_bv).trans <| (fbi_z64 _).trans hoff_eq.symm
      refine fbi_shl1 <| fbi_st_wvec (v := .imm 0#32) h2l_n h2l_lt hm fun m1 hm1 =>
        fbi_shl1 <| head_wp_add rfl rfl <|
        fbi_st_wvec (v := .imm 0#32) h2l1_n (List.length_set.symm ▸ h2l1_lt) hm1 fun m2 hm2 =>
        head_wp_jump rfl rfl ?_
      have hcomm : (wvec.set (2 * l) 0#32).set (2 * l + 1) 0#32 =
          (wvec.set (2 * l + 1) (BitVec.ofNat 32 (q - off))).set (2 * l) 0#32 := by
        rw [hq_eq, Nat.sub_self, show BitVec.ofNat 32 0 = 0#32 from rfl]
        exact List.set_comm 0#32 0#32 (Nat.ne_of_lt (Nat.lt_succ_self (2 * l)))
      exact hJs m2 ⟨_, hcomm ▸ hm2, hZero hq_eq⟩
    · refine fbi_shl1 <| head_wp_add rfl rfl <| ?_
      unfold fiIdx
      refine head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
        head_wp_sub rfl rfl <| head_wp_trunc rfl (by decide) ?_
      have hs := fbi_st_l3 hm fun a =>
        fbi_st_r (t := i32) (BitVec.ofNat 32 (q - off)) (by decide) h2l1_lt a
      refine ⟨(fbi_addr4 h2l1_n).symm ▸ hs.1, head_wp_jump rfl rfl <| hJs _ ⟨_, ?_, hKeep⟩⟩
      change FbiMem hp h wu nb vals lvl fl (wvec.set (2 * l + 1) (BitVec.ofNat 32 (q - off)))
        wstk wsort R (storeMem m i32
          (h.watch_vec + (BitVec.ofNat 64 l <<< (1 : Nat) + 1#64) * 4#64)
          ((BitVec.ofNat 64 q - (wvec[2 * l]'h2l_lt).setWidth 64).setWidth 32))
      rw [hqbv, fbi_addr4 h2l1_n]; exact hs.2

private theorem fbi_defrag_step (hm : FbiMem hp h wu nb vals lvl fl wvec wstk wsort R m)
    (hNoDef : Q () m)
    (hCall : ∀ Q' : Post [], (∀ m', Q () m' → Q' () m') →
      Γ "kissat_defrag_vectors" [i64] [] (hp, ()) m Q' X) :
    wp Γ Q X (fbiDefragAst hp) m := by
  unfold fbiDefragAst; let hM := (h.set_wusable wu).set_num_binary nb
  refine wp_join0 (fun m' => Q () m') (fun _ _ h => h) fun Jret hJret => ?_
  refine wp_join0 (fun m' => m = m') ?_ fun Jd hJd => ?_
  · rintro _ _ rfl; dsimp only [Blocks.get]
    exact fbi_ld_hdr (by decide) hM.slice_wusable hm <| head_wp_mul rfl rfl <|
      fbi_ld_hdr (by decide) hM.slice_wlen hm <| head_wp_mul rfl rfl <|
      head_wp_cmp_uge rfl rfl <| head_wp_jnz rfl
        (fun _ => head_wp_call rfl <| hCall _ fun m' hq => head_wp_jump rfl rfl (hJret m' hq))
        (fun _ => head_wp_jump rfl rfl (hJret m hNoDef))
  · exact fbi_ld_hdr (by decide) hM.slice_wlen hm <| head_wp_cmp_ugt rfl rfl <|
      head_wp_jnz rfl (fun _ => head_wp_jump rfl rfl (hJd m rfl))
        (fun _ => fbi_ld_hdr (by decide) hM.slice_wlen hm <| head_wp_mul rfl rfl <|
          fbi_ld_hdr (by decide) hM.slice_wcap hm <| head_wp_mul rfl rfl <|
          head_wp_cmp_uge rfl rfl <| head_wp_jnz rfl
            (fun _ => head_wp_jump rfl rfl (hJd m rfl))
            (fun _ => head_wp_jump rfl rfl (hJret m hNoDef)))

private theorem fbi_prelude
    (hm : FbiMem hp h wu nb vals lvl fl wvec wstk wsort R m)
    (hk : wp Γ Q X (fbiS0LoopAst h.wsort (h.cur_vars <<< (1 : Nat))
      (fbiOuterLoopAst hp h.cur_vars (h.cur_vars <<< (1 : Nat)) h.values h.level h.flags
        h.watch_vec h.watch_stk h.wsort (h.trail_end.ule h.propagated))) m) :
    wp Γ Q X (fbiMainAst hp) m := by
  unfold fbiMainAst; let hM := (h.set_wusable wu).set_num_binary nb
  exact fbi_ld_hdr (by decide) hM.slice_cur_vars hm <| fbi_shl1 <|
    fbi_ld_hdr (by decide) hM.slice_values hm <| fbi_ld_hdr (by decide) hM.slice_level hm <|
    fbi_ld_hdr (by decide) hM.slice_flags hm <| fbi_ld_hdr (by decide) hM.slice_watch_vec hm <|
    fbi_ld_hdr (by decide) hM.slice_watch_stk hm <| fbi_ld_hdr (by decide) hM.slice_wsort hm <|
    fbi_ld_hdr (by decide) hM.slice_propagated hm <| fbi_ld_hdr (by decide) hM.slice_trail_end hm <|
    head_wp_cmp_uge rfl rfl hk

end HeadKit

/-! ## 3. Pure Invariant & Postcondition Lemmas -/

private def FbiOuterInv (hp : BitVec 64) (h : FullHdr) (F_cur : List (List Nat))
    (alen : Nat) (ar : List (BitVec 32)) (vs : ArrVals) (R : Mem 64 → Prop)
    (l : Nat) (ml : Mem 64) : Prop :=
  ∃ fl wvec wstk wu nb wsort, l ≤ 2 * h.cur_vars.toNat ∧
    fl.length = h.max_vars.toNat ∧ wvec.length = 4 * h.max_vars.toNat ∧
    wstk.length = h.wcap.toNat ∧ wsort.length = 2 * h.max_vars.toNat ∧
    ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar wvec wstk ∧
    (∀ j < l, BinOnlyWatchSliceOk F_cur h.cur_vars.toNat wstk j
      (watchOff wvec j) (watchSize wvec j)) ∧
    FbiMem hp h wu nb vs.values vs.level fl wvec wstk wsort R ml

private def FbiPInv (hp wu : BitVec 64) (h : FullHdr) (F_cur : List (List Nat))
    (alen : Nat) (ar : List (BitVec 32)) (vs : ArrVals) (wvec wstk : List (BitVec 32))
    (R : Mem 64 → Prop) (l off sz p q : Nat) (m1 : Mem 64) : Prop :=
  ∃ fl1 wstk1 nb1 wsort1, off ≤ q ∧ q ≤ p ∧ p ≤ off + sz ∧
    fl1.length = h.max_vars.toNat ∧ wstk1.length = h.wcap.toNat ∧
    wsort1.length = 2 * h.max_vars.toNat ∧
    (∀ idx, idx < off ∨ p ≤ idx → wstk1[idx]? = wstk[idx]?) ∧
    ModeWatchSliceOk (decide (h.dense_mode ≠ 0#64)) F_cur h.cur_vars.toNat alen ar
      wstk1 l p (off + sz - p) ∧
    BinOnlyWatchSliceOk F_cur h.cur_vars.toNat wstk1 l off (q - off) ∧
    FbiMem hp h wu nb1 vs.values vs.level fl1 wvec wstk1 wsort1 R m1

private theorem fbi_bin_keep_post {cv al l off sz p q : Nat} {dense : Bool}
    {F_cur : List (List Nat)} {ar wstk wstk1 : List (BitVec 32)} {w0 : BitVec 32}
    (hoq : off ≤ q) (hqp : q ≤ p) (hq_w : q < wstk1.length)
    (hbin : (w0 &&& 0x80000000#32) ≠ 0#32) (hne : w0 ≠ 0xFFFFFFFF#32)
    (hlt_o : (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv)
    (hent_o : (cnfOfClauses F_cur).EntailsClause (cnfClause [l, (w0 &&& 0x7FFFFFFF#32).toNat]))
    (hrem' : ModeWatchSliceOk dense F_cur cv al ar wstk1 l (p + 1) (off + sz - p - 1))
    (hout1 : ∀ idx, idx < off ∨ p ≤ idx → wstk1[idx]? = wstk[idx]?)
    (hpre1 : BinOnlyWatchSliceOk F_cur cv wstk1 l off (q - off)) :
    let wstk2 := wstk1.set q w0
    (∀ idx, idx < off ∨ p + 1 ≤ idx → wstk2[idx]? = wstk[idx]?) ∧
    ModeWatchSliceOk dense F_cur cv al ar wstk2 l (p + 1) (off + sz - (p + 1)) ∧
    BinOnlyWatchSliceOk F_cur cv wstk2 l off (q + 1 - off) := by
  have hq_sub_eq : q + 1 - off = (q - off) + 1 := Nat.sub_add_comm hoq
  have hout' : ∀ idx, idx < off ∨ p + 1 ≤ idx → (wstk1.set q w0)[idx]? = wstk[idx]? :=
    fun idx hidx => by
      have hne_q : q ≠ idx := hidx.elim
        (fun hi => Nat.ne_of_gt (Nat.lt_of_lt_of_le hi hoq))
        (fun hi => Nat.ne_of_lt (Nat.lt_of_le_of_lt hqp (Nat.lt_of_succ_le hi)))
      rw [List.getElem?_set_ne hne_q]
      exact hout1 idx (Or.imp id (Nat.le_trans (Nat.le_succ p)) hidx)
  exact ⟨hout', modeWatchSliceOk_relocate (Nat.sub_sub (off + sz) p 1 ▸ hrem') (fun k _ =>
      (hout' _ (Or.inr (Nat.le_add_right _ _))).trans
        (hout1 _ (Or.inr (Nat.le_trans (Nat.le_succ p) (Nat.le_add_right _ _)))).symm),
    hq_sub_eq.symm ▸ fb_binOnlyWatchSliceOk_append_bin
      (fb_binOnlyWatchSliceOk_relocate (fun k hk =>
        List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_sub_iff_add_lt'.mp hk))) hpre1)
      (by rw [Nat.add_sub_of_le hoq]; exact List.getElem?_set_self hq_w) hbin hne hlt_o hent_o⟩

private theorem fbi_defrag_wp {Γ : Env}
    (hDefragF : Γ.Has "kissat_defrag_vectors" defragVectorsFlushSpec)
    {hp : BitVec 64} {h : FullHdr} {F_cur : List (List Nat)} {alen : Nat}
    {ar : List (BitVec 32)} {vs : ArrVals} {R : Mem 64 → Prop} {ml : Mem 64}
    (hb : WatchHdrBounds h) (hlen : ArrLensOk h collectFlushArrs vs)
    (hinv : FbiOuterInv hp h F_cur alen ar vs R (2 * h.cur_vars.toNat) ml)
    {Q : Post []} {X : XPost}
    (hQ : ∀ (fl' wvec' wstk' wsort' : List (BitVec 32)) (wlen' wu' nb' : BitVec 64) (m' : Mem 64),
      let h' := collectFlushHdr h wlen' wu' nb'
      let vs' := (((vs.set .flags fl').set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
      WatchHdrBounds h' → ArrLensOk h' collectFlushArrs vs' →
      BinOnlyWatchesInv F_cur h'.cur_vars.toNat h'.wlen.toNat wvec' wstk' →
      (Eq (h'.At hp) ⋆ ArrSet h' collectFlushArrs vs' ⋆ R) m' → Q () m') :
    wp Γ Q X (fbiDefragAst hp) ml := by
  rcases hinv with ⟨fl, wvec, wstk, wu, nb, wsort, _, hfl_l, hwv_l, hwl_l, hws_l, hwat_l, hbin_l,
    hml⟩
  have hlay_l := fb_modeWatchesInv_layout hwat_l
  have hpost : Q () ml :=
    hQ fl wvec wstk wsort h.wlen wu nb ml (flush_watchHdrBounds_upd hb hb.wlen_le)
      (flush_arrLensOk_upd hlen hfl_l hwv_l hwl_l hws_l) ⟨hlay_l, hbin_l⟩
      (flushMem_to_arrSet_nodefrag (fbiMem_to_flush hml))
  refine fbi_defrag_step hml hpost fun _ hQ' => hDefragF (hp, ()) ml _ X
    ⟨(h.set_wusable wu).set_num_binary nb,
     (((vs.set .flags fl).set .watch_vec wvec).set .watch_stk wstk).set .wsort wsort, R,
     { max_vars_lt := hb.max_vars_lt, wcap_lt := hb.wcap_lt,
       cur_vars_le := hb.cur_vars_le, wlen_le := hb.wlen_le },
     flush_arrLensOk_upd hlen hfl_l hwv_l hwl_l hws_l, hlay_l,
     flushMem_to_defrag_pre (fbiMem_to_flush hml), ?_⟩
  intro wvec' wstk' wsort' wlen' m''; dsimp only; intro hb' hlen' hlay' _ hpres hm''
  rw [defragHdr_flushHdr_eq] at hb' hlen' hm''; rw [flush_defrag_vs_eq] at hlen' hm''
  exact hQ' m'' (hQ fl wvec' wstk' wsort' wlen' 0#64 nb m'' hb' hlen'
    (fb_impl_defrag_post hlay' hpres hbin_l) hm'')

/-! ## 4. Factored Inner `p`-Loop & Public WP Soundness Theorem -/

private theorem fbi_p_loop_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp wu nb : BitVec 64} {h : FullHdr} {F_cur : List (List Nat)} {alen : Nat}
    {ar : List (BitVec 32)} {vs : ArrVals} {fl wvec wstk wsort : List (BitVec 32)}
    {R : Mem 64 → Prop} {ml : Mem 64} {l : Nat} {prop_done lfix : Bool} {ltag lneg : BitVec 32}
    {JL : Cont [i64]} {h2l_lt : 2 * l < wvec.length} {h2l1_lt : 2 * l + 1 < wvec.length}
    (hmx : h.max_vars.toNat < 2 * 2 ^ 28) (hwc : h.wcap.toNat < 2 * 2 ^ 28)
    (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat) (hwle : h.wlen.toNat ≤ h.wcap.toNat)
    (hv : vs.values.length = 2 * h.max_vars.toNat) (hlvl : vs.level.length = h.max_vars.toNat)
    (hl_lt : l < 2 * h.cur_vars.toNat) (hfl_l : fl.length = h.max_vars.toNat)
    (hwv_l : wvec.length = 4 * h.max_vars.toNat) (hwl_l : wstk.length = h.wcap.toNat)
    (hws_l : wsort.length = 2 * h.max_vars.toNat)
    (h2l_n : (BitVec.ofNat 64 l <<< (1 : Nat)).toNat = 2 * l)
    (h2l1_n : (BitVec.ofNat 64 l <<< (1 : Nat) + 1#64).toNat = 2 * l + 1)
    (hwat_l : ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar wvec wstk)
    (hbin_l : ∀ j < l, BinOnlyWatchSliceOk F_cur h.cur_vars.toNat wstk j
      (watchOff wvec j) (watchSize wvec j))
    (hml : FbiMem hp h wu nb vs.values vs.level fl wvec wstk wsort R ml)
    (hNext : ∀ m', FbiOuterInv hp h F_cur alen ar vs R (l + 1) m' →
      JL (BitVec.ofNat 64 (l + 1), ()) m') :
    wp Γ Q X (fbiPLoopAst hp h.cur_vars (h.cur_vars <<< (1 : Nat))
      h.values h.level h.flags h.watch_vec h.watch_stk h.wsort prop_done (BitVec.ofNat 64 l)
      ((wvec[2 * l]'h2l_lt).setWidth 64)
      ((wvec[2 * l]'h2l_lt).setWidth 64 + (wvec[2 * l + 1]'h2l1_lt).setWidth 64)
      lfix ltag lneg JL) ml := by
  unfold fbiPLoopAst
  let off := watchOff wvec l; let sz := watchSize wvec l
  have hoff_eq : off = (wvec[2 * l]'h2l_lt).toNat := by
    unfold off watchOff; rw [List.getElem?_eq_getElem h2l_lt, Option.getD_some]
  have hsz_eq : sz = (wvec[2 * l + 1]'h2l1_lt).toNat := by
    unfold sz watchSize; rw [List.getElem?_eq_getElem h2l1_lt, Option.getD_some]
  have hbd_le : off + sz ≤ h.wlen.toNat := (fb_modeWatchesInv_layout hwat_l).bounds l hl_lt
  have hbd_wc : off + sz ≤ h.wcap.toNat := Nat.le_trans hbd_le hwle
  have hbd64 : off + sz < 2 ^ 64 := fbi_lt29_lt64 (Nat.lt_of_le_of_lt hbd_wc hwc)
  have hoff_bv : (wvec[2 * l]'h2l_lt).setWidth 64 = BitVec.ofNat 64 off :=
    BitVec.eq_of_toNat_eq ((fbi_z64 _).trans <| hoff_eq.symm.trans
      (fbi_ofNat64_toNat (Nat.lt_of_le_of_lt (Nat.le_add_right off sz) hbd64)).symm)
  have hend_n : ((wvec[2 * l]'h2l_lt).setWidth 64 +
      (wvec[2 * l + 1]'h2l1_lt).setWidth 64).toNat = off + sz := by
    rw [fbi_add_toNat (by rw [fbi_z64, fbi_z64, ← hoff_eq, ← hsz_eq]; exact hbd64),
      fbi_z64, fbi_z64, ← hoff_eq, ← hsz_eq]
  refine wp_while_state (ts := [i64, i64]) (α := Nat × Nat)
    (fun st => (BitVec.ofNat 64 st.1, BitVec.ofNat 64 st.2, ())) (fun st => off + sz - st.1)
    (fun st m1 => FbiPInv hp wu h F_cur alen ar vs wvec wstk R l off sz st.1 st.2 m1)
    (fun _ hJp => head_wp_jump rfl (congrArg (fun a => (a, a, ())) hoff_bv) <|
      hJp (off, off) ml ⟨fl, wstk, nb, wsort, Nat.le_refl _, Nat.le_refl _, Nat.le_add_right _ _,
        hfl_l, hwl_l, hws_l, fun _ _ => rfl,
        by rw [Nat.add_sub_cancel_left]; exact fb_modeWatchesInv_slice hwat_l hl_lt,
        by rw [Nat.sub_self]; exact .empty, hml⟩) ?_
  rintro Jp ⟨p, q⟩ m1 ⟨fl1, wstk1, nb1, wsort1, hoq, hqp, hpe, hfl1, hlen1, hws1, hout1, hrem1,
    hpre1, hm1⟩ ihp
  dsimp only [Blocks.get]
  have hp_n : (BitVec.ofNat 64 p).toNat = p := fbi_ofNat64_toNat (Nat.lt_of_le_of_lt hpe hbd64)
  refine fbi_jnz_ult rfl rfl (fun hp_ult => ?_) (fun hp_uge => ?_)
  · have hp_lt : p < off + sz := hp_n ▸ hend_n ▸ hp_ult
    have hp_w : p < wstk1.length := hlen1.symm ▸ Nat.lt_of_lt_of_le hp_lt hbd_wc
    have hq_w : q < wstk1.length := Nat.lt_of_le_of_lt hqp hp_w
    have hq_n : (BitVec.ofNat 64 q).toNat = q :=
      fbi_ofNat64_toNat (Nat.lt_of_le_of_lt (Nat.le_trans hqp hpe) hbd64)
    have hstep := fb_modeWatchSliceOk_step hrem1 (Nat.sub_pos_of_lt hp_lt)
      (List.getElem?_eq_getElem hp_w)
    refine fbi_ld_w0_branch hp_n hp_w hm1 (fun JB hJB hbin => ?_) (fun JB hJB hlg => ?_)
    · obtain ⟨hne, hlt_o, hent_o, hrem'⟩ := hstep.1 hbin
      exact fbi_bin_step hcv hmx hv hlvl hfl1 hws1
        (hv.symm ▸ fbi_lit_lt_2mv hlt_o hcv) (hlvl.symm ▸ fbi_lit_div2_lt hlt_o hcv)
        (hws1.symm ▸ fbi_lit_lt_2mv hlt_o hcv) hq_n hq_w hm1
        (fun nb' fl' mN hfl' hmN => hJB _ mN <| ihp (p + 1, q) mN (fbi_sub_succ hp_lt)
          ⟨fl', wstk1, nb', wsort1, hoq, Nat.le_succ_of_le hqp, Nat.succ_le_of_lt hp_lt, hfl',
            hlen1, hws1, fun i hi => hout1 i (Or.imp id (Nat.le_trans (Nat.le_succ p)) hi),
            Nat.sub_sub (off + sz) p 1 ▸ hrem', hpre1, hmN⟩)
        (fun wsort' m' hws' hm' =>
          have hk := fbi_bin_keep_post hoq hqp hq_w hbin hne hlt_o hent_o hrem' hout1 hpre1
          hJB _ m' <| ihp (p + 1, q + 1) m' (fbi_sub_succ hp_lt)
            ⟨fl1, wstk1.set q (wstk1[p]'hp_w), nb1, wsort', Nat.le_succ_of_le hoq,
              Nat.add_le_add_right hqp 1, Nat.succ_le_of_lt hp_lt, hfl1,
              List.length_set.trans hlen1, hws', hk.1, hk.2.1, hk.2.2, hm'⟩)
    · obtain ⟨h2rem, _, _, _, _, _, hrem'⟩ := hstep.2 hlg
      have hp2_le : p + 2 ≤ off + sz := Nat.add_comm 2 p ▸ Nat.add_le_of_le_sub hpe h2rem
      exact fbi_jump2_add <| hJB _ m1 <| ihp (p + 2, q) m1 (fbi_sub_add2 hp2_le)
        ⟨fl1, wstk1, nb1, wsort1, hoq, Nat.le_trans hqp (Nat.le_add_right p 2), hp2_le, hfl1, hlen1,
          hws1, fun i hi => hout1 i (Or.imp id (Nat.le_trans (Nat.le_add_right p 2)) hi),
          Nat.sub_sub (off + sz) p 2 ▸ hrem', hpre1, hm1⟩
  · have hp_eq : p = off + sz := Nat.le_antisymm hpe (hp_n ▸ hend_n ▸ hp_uge)
    subst hp_eq
    refine fbi_k_loop hwc hlen1 hbd_le hwle hqp hend_n hm1 fun wstk2 m2 hlen2 hout2 hm2 => ?_
    have hq_n : (BitVec.ofNat 64 q).toNat = q := fbi_ofNat64_toNat (Nat.lt_of_le_of_lt hqp hbd64)
    have hsz32 : q - off < 2 ^ 32 := Nat.lt_of_le_of_lt
      (Nat.sub_le_of_le_add (Nat.add_comm off sz ▸ hqp)) (hsz_eq ▸ (wvec[2 * l + 1]'h2l1_lt).isLt)
    have hqbv := fbi_bv32_sub_off hoff_eq.symm (Nat.lt_of_le_of_lt hqp hbd64) hoq hsz32
    have hwu_bv := fbi_bv64_end_sub hoff_eq.symm hsz_eq.symm hqp hbd64
    obtain ⟨hwat1, hbin1⟩ := fb_impl_step_keep_post hwat_l hbin_l hl_lt h2l1_lt
      rfl rfl hoq hqp hsz32 hout1 hout2 hpre1
    refine fbi_l_post_step h2l_n h2l1_n hq_n hoff_eq hqbv hwu_bv hm2 (fun hq_eq m' hm' => ?_)
      (fun m' hm' => hNext m' ⟨fl1, _, wstk2, wu + BitVec.ofNat 64 (off + sz - q), nb1, wsort1,
        Nat.succ_le_of_lt hl_lt, hfl1, List.length_set.trans hwv_l, hlen2, hws1, hwat1, hbin1, hm'⟩)
    have hsz0 : watchSize (wvec.set (2 * l + 1) (BitVec.ofNat 32 (q - off))) l = 0 := by
      rw [fb_watchSize_set_size_self h2l1_lt, hq_eq, Nat.sub_self]; rfl
    obtain ⟨hwat2, hbin2⟩ := fb_impl_zero_off_post hwat1
      (fun j hj => hbin1 j (Nat.lt_succ_of_lt hj)) hl_lt (List.length_set.symm ▸ h2l_lt) hsz0
    exact hNext m' ⟨fl1, _, wstk2, wu + BitVec.ofNat 64 (off + sz - q), nb1, wsort1,
      Nat.succ_le_of_lt hl_lt, hfl1, List.length_set.trans (List.length_set.trans hwv_l), hlen2,
      hws1, hwat2, hbin2, hm'⟩

public theorem kissat_flush_binary_watches_impl_wp (Γ : Env)
    (hDefrag : Γ.Has "kissat_defrag_vectors" defragVectorsSpec) :
    ∀ xs m Q X, flushBinaryWatchesImplSpec xs m Q X →
      Func.wp Γ kissat_flush_binary_watches_impl_body xs m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m0 Q X ⟨h, F_cur, alen, ar, vs, R, hb, hlen, hwat, hm0, hQ⟩
  have hmem0 := fbiMem_of_flush (flushMem_of_arrSet hm0); clear hm0
  have hmx : h.max_vars.toNat < 2 * 2 ^ 28 := hb.max_vars_lt
  have hwc : h.wcap.toNat < 2 * 2 ^ 28 := hb.wcap_lt
  have hcv := hb.cur_vars_le; have hwle := hb.wlen_le
  have hv : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have hlvl : vs.level.length = h.max_vars.toNat := hlen .level (by decide)
  have hfl : vs.flags.length = h.max_vars.toNat := hlen .flags (by decide)
  have hwv : vs.watch_vec.length = 4 * h.max_vars.toNat := hlen .watch_vec (by decide)
  have hwl : vs.watch_stk.length = h.wcap.toNat := hlen .watch_stk (by decide)
  have hws : vs.wsort.length = 2 * h.max_vars.toNat := hlen .wsort (by decide)
  have hDefragF := defragVectorsFlushSpec_of_spec hDefrag
  have h2cv64 : 2 * h.cur_vars.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_left 2 hcv) (Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_right _ (by decide : 2 ≤ 4)) (fbi_4mv_lt64 hmx))
  have hnlits : (h.cur_vars <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat := fbi_shl1_toNat h2cv64
  refine fbi_func_wp_congr (e := fbiMainAst hp) rfl <| fbi_prelude hmem0 <|
    fbi_s0_loop hnlits hcv h2cv64 hws hmem0 fun wsort0 m0' hws0 hm0' => ?_
  unfold fbiOuterLoopAst
  refine wp_while_state1 (t := i64) (α := Nat) (fun l => BitVec.ofNat 64 l)
    (fun l => 2 * h.cur_vars.toNat - l) (FbiOuterInv hp h F_cur alen ar vs R)
    (fun _ hJL => head_wp_jump rfl rfl <| hJL 0 m0' ⟨vs.flags, vs.watch_vec, vs.watch_stk,
      h.wusable, h.num_binary, wsort0, Nat.zero_le _, hfl, hwv, hwl, hws0, hwat,
      fun _ hj => False.elim (Nat.not_lt_zero _ hj), hm0'⟩) ?_
  rintro _ l ml hinv ihL
  rcases hinv with ⟨fl, wvec, wstk, wu, nb, wsort, hl_le, hfl_l, hwv_l, hwl_l, hws_l, hwat_l,
    hbin_l, hml⟩
  dsimp only [Blocks.get]
  have hl_n := fbi_ofNat64_toNat (Nat.lt_of_le_of_lt hl_le h2cv64)
  refine fbi_jnz_ult rfl rfl (fun hc_lt => ?_) (fun hc_ge => ?_)
  · have hl_lt : l < 2 * h.cur_vars.toNat := hl_n ▸ hnlits ▸ hc_lt
    have h2l1_4m := fbi_2l1_lt_4mv hl_lt hcv
    have h2l1_64 := Nat.lt_trans h2l1_4m (fbi_4mv_lt64 hmx)
    have h2l1_lt : 2 * l + 1 < wvec.length := hwv_l.symm ▸ h2l1_4m
    have h2l_lt : 2 * l < wvec.length := Nat.lt_of_succ_lt h2l1_lt
    have h2l_n : (BitVec.ofNat 64 l <<< (1 : Nat)).toNat = 2 * l := by
      rw [fbi_shl1_toNat (hl_n.symm ▸ Nat.lt_of_succ_lt h2l1_64), hl_n]
    have h2l1_n : (BitVec.ofNat 64 l <<< (1 : Nat) + 1#64).toNat = 2 * l + 1 := by
      rw [fbi_add_toNat (h2l_n.symm ▸ h2l1_64), h2l_n]; rfl
    refine fbi_ld_off_sz_jnz h2l_n h2l1_n h2l_lt h2l1_lt hml (fun hsz_z => ?_) (fun _ => ?_)
    · have hsz0 : watchSize wvec l = 0 := by
        unfold watchSize; rw [List.getElem?_eq_getElem h2l1_lt, Option.getD_some]
        exact (fbi_z64 _).symm.trans (congrArg BitVec.toNat hsz_z)
      obtain ⟨hwat', hbin'⟩ := fb_impl_zero_off_post hwat_l hbin_l hl_lt h2l_lt hsz0
      exact fbi_shl1 <| fbi_st_wvec (v := .imm 0#32) h2l_n h2l_lt hml fun ml' hml' =>
        fbi_jump_add <| ihL (l + 1) ml' (fbi_sub_succ hl_lt)
          ⟨fl, wvec.set (2 * l) 0#32, wstk, wu, nb, wsort, Nat.succ_le_of_lt hl_lt,
            hfl_l, List.length_set.trans hwv_l, hwl_l, hws_l, hwat', hbin', hml'⟩
    · have hl64 := Nat.lt_trans hl_lt h2cv64
      have hl_v : l < vs.values.length := hv.symm ▸ fbi_lit_lt_2mv hl_lt hcv
      have hl_lvl : l / 2 < vs.level.length := hlvl.symm ▸ fbi_lit_div2_lt hl_lt hcv
      refine wp_join_group (fun _ m' => ml = m') (fun _ pls _ hm1 => ?_)
        (fun _ hJls => fbi_lcheck_wp hl64 hl_v hl_lvl hml fun b => hJls (b, ()) ml rfl)
      subst hm1; dsimp only [Blocks.get]
      refine wp_join_group (fun _ m' => ml = m') (fun _ plf _ hm2 => hm2 ▸
          (head_wp_trunc rfl (by decide) <| head_wp_xor rfl rfl <| head_wp_add rfl rfl <|
            fbi_p_loop_wp hmx hwc hcv hwle hv hlvl hl_lt hfl_l hwv_l hwl_l hws_l h2l_n h2l1_n
              hwat_l hbin_l hml fun m' hinv => ihL (l + 1) m' (fbi_sub_succ hl_lt) hinv))
        (fun _ hJlf => head_wp_jnz rfl
          (fun _ => head_wp_jump rfl rfl (hJlf (true, ()) ml rfl)) fun _ =>
          head_wp_jnz rfl (fun _ => fbi_lcheck_wp hl64 hl_v hl_lvl hml fun b =>
            hJlf (b, ()) ml rfl) (fun _ => head_wp_jump rfl rfl (hJlf (false, ()) ml rfl)))
  · have hl_eq : l = 2 * h.cur_vars.toNat := Nat.le_antisymm hl_le (hl_n ▸ hnlits ▸ hc_ge)
    subst hl_eq
    exact fbi_defrag_wp hDefragF hb hlen
      ⟨fl, wvec, wstk, wu, nb, wsort, hl_le, hfl_l, hwv_l, hwl_l, hws_l, hwat_l, hbin_l, hml⟩ hQ

end LeanQbe.T.Examples.Kissat.Proofs.Collect
