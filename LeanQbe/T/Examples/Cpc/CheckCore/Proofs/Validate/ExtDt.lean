/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Header
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.HeaderLemmas
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.ValidateExt
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Core
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Inv
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.ValidateExt
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SpecMeta
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.Base
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.Framing
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.SortSym
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.ExtMeta
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.ExtBase
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.ExtDtWalk
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic

/-!
# Algebraic Datatype (`PROB.DT`) Validator WP Proofs & `DtDeclsWf` Bridge (`Validate.ExtDt`)

Proves `<= std3` (`set_option framecalc.check true`, `0` sorry, `0` `maxHeartbeats` bumps)
FrameCalc WP soundness for:
- `cpc_dt_check_ctor`
- `cpc_dt_ctor_inhab`
- `cpc_validate_dt`

And proves the pure soundness bridge `dtDeclsWfWithTablesB_of_rawDtTableOk` connecting
`RawDtTableOk in0` to SMT-LIB 2.6 §4.2.3 constructive inhabitation (`Wire.dtDeclsWfWithTablesB`,
closing `S4-04`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.RegionBytes
open LeanQbe.T.FC.Index64
open LeanQbe.T.FC.BytesU32
open LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.CheckCore.Src
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Src.ValidateExt
open LeanQbe.T.Examples.Cpc.CheckCore.Spec
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.ValidateExt
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs
open scoped LeanQbe.T.FC

/-! ## 1. Compact `PROB.DT` Framing & Arithmetic Helpers -/

private theorem fit_len_le {p : BitVec 64} {bs : List UInt8} (h : p.toNat + bs.length < 2 ^ 64) :
    bs.length ≤ 2 ^ 64 := Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h)
private theorem mul4_div4 {n : Nat} (h : n % 4 = 0) : 4 * (n / 4) = n := by
  have hdm := Nat.div_add_mod n 4; rw [h, Nat.add_zero] at hdm; exact hdm
private theorem mul4_add_total_le {off n len : Nat} (hmod : off % 4 = 0)
    (hle : off + 4 * n ≤ len) : 4 * (off / 4 + n) ≤ len := by
  rw [Nat.mul_add, mul4_div4 hmod]; exact hle
private theorem dt_word_fit {dtWordOff k nDt len : Nat}
    (hdtLen : 4 * (dtWordOff + nDt) ≤ len) (hk : k < nDt) : 4 * (dtWordOff + k) + 4 ≤ len := by
  rw [Nat.mul_add, Nat.add_assoc, ← Nat.mul_add_one]
  exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hk) _) (by rwa [← Nat.mul_add])
private theorem bv32_lt64 (x : BitVec 32) : x.toNat < 2 ^ 64 := Nat.lt_trans x.isLt (by decide)
private theorem bv32_sw64_eq_ofNat (x : BitVec 32) :
    BitVec.setWidth 64 x = BitVec.ofNat 64 x.toNat :=
  BitVec.eq_of_toNat_eq (by rw [bv32_setWidth64_toNat, bv64_ofNat_toNat_of_lt (bv32_lt64 x)])
private theorem bv32_sw64_add_toNat (a b : BitVec 32) :
    (BitVec.setWidth 64 a + BitVec.setWidth 64 b).toNat = a.toNat + b.toNat := by
  have hlt : a.toNat + b.toNat < 2 ^ 64 := Nat.lt_trans (Nat.add_lt_add a.isLt b.isLt) (by decide)
  rw [bv64_add_toNat (by rw [bv32_setWidth64_toNat, bv32_setWidth64_toNat]; exact hlt),
    bv32_setWidth64_toNat, bv32_setWidth64_toNat]
private theorem bv64_add1_of_le_u32 {p : BitVec 64} {n : BitVec 32} (h : p.toNat + 1 ≤ n.toNat) :
    (p + (1 : Val i64)).toNat = p.toNat + 1 :=
  bv64_add1_val_toNat (Nat.lt_of_le_of_lt h (bv32_lt64 n))
private theorem bv64_add2_of_le_u32 {p : BitVec 64} {n : BitVec 32} (h : p.toNat + 2 ≤ n.toNat) :
    (p + (2 : Val i64)).toNat = p.toNat + 2 :=
  bv64_add2_val_toNat (Nat.lt_of_le_of_lt h (bv32_lt64 n))
private theorem bv64_add2_sw32_toNat {p : BitVec 64} {j n : BitVec 32}
    (h : p.toNat + 2 + j.toNat ≤ n.toNat) :
    (p + (2 : Val i64) + BitVec.setWidth 64 j).toNat = p.toNat + 2 + j.toNat := by
  have hp2 := bv64_add2_of_le_u32 (Nat.le_trans (Nat.le_add_right _ _) h)
  rw [bv64_add_toNat (by rw [hp2, bv32_setWidth64_toNat]; exact Nat.lt_of_le_of_lt h (bv32_lt64 n)),
    hp2, bv32_setWidth64_toNat]
private theorem bv32_succ_of_lt_u32 {j n : BitVec 32} (h : j.toNat < n.toNat) :
    (j + 1#32).toNat = j.toNat + 1 := cpc_bv32_succ_toNat (Nat.lt_of_le_of_lt h n.isLt)
private theorem bv64_succ_of_lt64 {x : BitVec 64} {n : Nat} (hx : x.toNat < n) (hn : n ≤ 64) :
    (x + 1#64).toNat = x.toNat + 1 :=
  cpc_bv64_succ_toNat (Nat.lt_of_le_of_lt (Nat.le_trans hx hn) (by decide : 64 < 2 ^ 64))
private theorem nat_lt_sub_succ {a b : Nat} (h : a < b) : b - (a + 1) < b - a := by
  rw [Nat.sub_add_eq]; exact Nat.sub_lt (Nat.sub_pos_of_lt h) (by decide)
private theorem nat_sub_lt_of_lt {a b n : Nat} (hab : a < b) (hbn : b ≤ n) : n - b < n - a :=
  Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hab hbn) hab
private theorem bv64_and1_eq1_of_ne0 {x : BitVec 64} (hne : (x &&& 1#64) ≠ 0#64) :
    (x &&& 1#64) = 1#64 := by
  have hlt : (x &&& 1#64).toNat < 2 := by
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod _ 1]; exact Nat.mod_lt _ (by decide)
  exact BitVec.eq_of_toNat_eq (Nat.le_antisymm (Nat.le_of_lt_succ hlt)
    (Nat.pos_of_ne_zero fun hz => hne (BitVec.eq_of_toNat_eq hz)))
private theorem prob_pool_end_le {in0 : List UInt8} (hpf : RawProbFramed in0) :
    (probHdrAt in0).toWire.layout.poolOff + 4 * (probHdrAt in0).toWire.nPool.toNat ≤
      in0.length := by
  have hpb := probLayout_bounds hpf; dsimp only at hpb
  exact Nat.le_trans hpb.2.2.2.2.2.1
    (Nat.le_trans (hpb.2.2.2.2.2.2.2.1 ▸ Nat.le_add_right _ _)
      (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) hpb.2.2.2.2.2.2.2.2.2.1)
        (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) hpb.2.2.2.2.2.2.2.2.2.2.2.2.1)
          hpb.2.2.2.2.2.2.2.2.2.2.2.2.2.2)))
private theorem prob_sym_rec_fit {in0 : List UInt8} (hpf : RawProbFramed in0) {symId : Nat}
    (hsym : symId < (probHdrAt in0).toWire.nSyms.toNat) :
    64 + 16 * ((probHdrAt in0).n_sorts.toNat + symId) + 16 ≤ in0.length := by
  rw [Nat.add_assoc, ← Nat.mul_add_one, Nat.add_assoc]
  exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 16
    (Nat.le_trans (Nat.add_le_add_left hsym _) (Nat.le_add_right _ _))) 64)
    ((probLayout_bounds hpf).2.2.2.1 ▸ Nat.le_trans (Nat.le_add_right _ _) (prob_pool_end_le hpf))
private theorem prob_sort_rec_fit {in0 : List UInt8} (hpf : RawProbFramed in0) {sid : Nat}
    (hs : sid < (probHdrAt in0).toWire.nSorts.toNat) : 64 + 16 * sid + 16 ≤ in0.length := by
  rw [Nat.add_assoc, ← Nat.mul_add_one]
  exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 16
    (Nat.le_trans hs (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))) 64)
    ((probLayout_bounds hpf).2.2.2.1 ▸ Nat.le_trans (Nat.le_add_right _ _) (prob_pool_end_le hpf))
private theorem prob_pool_len_fit {in0 : List UInt8} (hpf : RawProbFramed in0) :
    4 * ((probHdrAt in0).toWire.layout.poolOff / 4 + (probHdrAt in0).toWire.nPool.toNat) ≤
      in0.length := mul4_add_total_le (probLayout_bounds hpf).2.2.2.2.1 (prob_pool_end_le hpf)
private theorem prob_dt_base4 (in0Ptr : BitVec 64) {in0 : List UInt8} (hpf : RawProbFramed in0) :
    in0Ptr + BitVec.ofNat 64 (probHdrAt in0).toWire.layout.dtOff =
      in0Ptr + BitVec.ofNat 64 (4 * ((probHdrAt in0).toWire.layout.dtOff / 4)) := by
  rw [mul4_div4 (probLayout_dt_bounds hpf).2.1]
private theorem prob_dt_len_fit {in0 : List UInt8} (hpf : RawProbFramed in0) :
    4 * ((probHdrAt in0).toWire.layout.dtOff / 4 + (probHdrAt in0).n_dt.toNat) ≤ in0.length := by
  have h := probLayout_dt_bounds hpf
  exact mul4_add_total_le h.2.1 (Nat.le_trans h.2.2.2.1 h.2.2.2.2.2)
private theorem rawLocalPoolBase_prob_eq (in0Ptr : BitVec 64) {in0 : List UInt8}
    (hpf : RawProbFramed in0) :
    rawLocalPoolBase false in0Ptr in0Ptr in0 [] =
      in0Ptr + BitVec.ofNat 64 (4 * ((probHdrAt in0).toWire.layout.poolOff / 4)) := by
  unfold rawLocalPoolBase; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [mul4_div4 (probLayout_bounds hpf).2.2.2.2.1]
private theorem sym_rec_eq (in0 : List UInt8) (hpf : RawProbFramed in0) (s : Nat) :
    symRecAt in0 ((probHdrAt in0).toWire.layout.symOff + 16 * s) =
      symRecAt in0 (64 + 16 * ((probHdrAt in0).n_sorts.toNat + s)) := by
  rw [(probLayout_bounds hpf).2.1, Nat.add_assoc, ← Nat.mul_add]; rfl
private theorem sym_rec_addr (in0Ptr : BitVec 64) (ns s : BitVec 32) {sn : Nat}
    (hsn : s.toNat = sn) :
    in0Ptr + 64#64 + (BitVec.setWidth 64 ns <<< (4 : Nat)) +
        (BitVec.setWidth 64 s <<< (4 : Nat)) =
      in0Ptr + BitVec.ofNat 64 (64 + 16 * (ns.toNat + sn)) := by
  rw [bv32_idx_shl4_eq, bv32_idx_shl4_eq, hsn, ptr_add_ofNat_assoc, ptr_add_ofNat_assoc,
    ← Nat.mul_add]
private theorem dt_word_eq_u32 {in0 : List UInt8} {dtWordOff nDt pos : Nat} {u : UInt32}
    (hpos : pos < nDt)
    (hw : (rawDtWords in0 dtWordOff nDt)[pos]'(by rw [rawDtWords_size]; exact hpos) = u) :
    (BitVec.ofNat 32 (u32AtBytes in0 (dtWordOff + pos))).toNat = u.toNat := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32AtBytes_lt _ _),
    ← rawDtWords_get in0 dtWordOff nDt pos hpos, hw]
private theorem dt_nctors_eq {in0 : List UInt8} {dtWordOff : Nat} {nDt : BitVec 32}
    {pos : BitVec 64} {dw : DtDeclWire} {mid : Nat} (hpos2 : pos.toNat + 2 ≤ nDt.toNat)
    (hw1 : (rawDtWords in0 dtWordOff nDt.toNat)[pos.toNat + 1]'(by
      rw [rawDtWords_size]; exact Nat.lt_of_succ_le hpos2) = UInt32.ofNat dw.ctors.size)
    (hctAt : DtCtorsAt (rawDtWords in0 dtWordOff nDt.toNat) (pos.toNat + 2) dw.ctors.toList mid) :
    (BitVec.ofNat 32 (u32AtBytes in0 (dtWordOff + (pos + (1 : Val i64)).toNat))).toNat =
      dw.ctors.size := by
  have hp1Lt : pos.toNat + 1 < nDt.toNat := Nat.lt_of_succ_le hpos2
  have h1 := dtCtorsAt_len_le hctAt; have h2 := (dtCtorsAt_pos_le hctAt).2
  rw [rawDtWords_size] at h2; rw [Array.length_toList] at h1
  have hsz32 : dw.ctors.size < 2 ^ 32 := Nat.lt_of_le_of_lt
    (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide))
      (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans h1 h2))) nDt.isLt
  rw [bv64_add1_of_le_u32 (Nat.le_of_lt hp1Lt), dt_word_eq_u32 hp1Lt hw1]
  exact UInt32.toNat_ofNat_of_lt hsz32
private theorem dt_nsels_eq {in0 : List UInt8} {dtWordOff : Nat} {nDt : BitVec 32}
    {pCur : BitVec 64} {cw : DtCtorWire} (hfit : pCur.toNat + 2 + cw.selSyms.size ≤ nDt.toNat)
    (hw1 : (rawDtWords in0 dtWordOff nDt.toNat)[pCur.toNat + 1]'(by
      rw [rawDtWords_size]; exact Nat.lt_of_succ_le (Nat.le_trans (Nat.le_add_right _ _) hfit)) =
        UInt32.ofNat cw.selSyms.size) :
    (BitVec.ofNat 32 (u32AtBytes in0 (dtWordOff + (pCur + (1 : Val i64)).toNat))).toNat =
      cw.selSyms.size := by
  have hp1Lt : pCur.toNat + 1 < nDt.toNat :=
    Nat.lt_of_succ_le (Nat.le_trans (Nat.le_add_right _ _) hfit)
  rw [bv64_add1_of_le_u32 (Nat.le_of_lt hp1Lt), dt_word_eq_u32 hp1Lt hw1]
  exact UInt32.toNat_ofNat_of_lt
    (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) hfit) nDt.isLt)
private theorem dt_drop_lt_of_pos_lt {ws : Array UInt32} {dts : Array DtDeclWire}
    {pos dIdx nDt : Nat} (hpos : pos < nDt)
    (hrem : DtDeclsAt ws pos (dts.toList.drop dIdx) nDt) : dIdx < dts.size := by
  by_cases hlt : dIdx < dts.size
  · exact hlt
  · rw [List.drop_eq_nil_iff.mpr (by rw [Array.length_toList]; exact Nat.le_of_not_lt hlt)] at hrem
    exact absurd hrem.1 (Nat.ne_of_gt hpos)
private theorem dt_drop_eq_of_pos_eq {ws : Array UInt32} {dts : Array DtDeclWire}
    {dIdx nDt : Nat} (hdLe : dIdx ≤ dts.size) (hws : ws.size = nDt)
    (hrem : DtDeclsAt ws nDt (dts.toList.drop dIdx) nDt) : dIdx = dts.size := by
  by_cases heq : dIdx = dts.size
  · exact heq
  · rw [List.drop_eq_getElem_cons (Array.length_toList.symm ▸ Nat.lt_of_le_of_ne hdLe heq)] at hrem
    have h2 := hrem.1; rw [hws] at h2
    exact absurd h2 (Nat.not_le_of_gt (Nat.lt_add_of_pos_right (Nat.succ_pos 1)))
private theorem dt_pcur_next {nDt : BitVec 32} {pCur : BitVec 64} {nSelsW : BitVec 32} {k : Nat}
    (hfit : pCur.toNat + 2 + k ≤ nDt.toNat) (hns : nSelsW.toNat = k) :
    (pCur + (2 : Val i64) + BitVec.setWidth 64 nSelsW).toNat = pCur.toNat + 2 + k := by
  rw [← hns] at hfit; rw [bv64_add2_sw32_toNat hfit, hns]
private theorem dt_sym_uses_eq1 {in0 : List UInt8} {dtWordOff nDecls sym : Nat}
    {nDt symW : BitVec 32} (hdtFr : RawDtFramed in0 dtWordOff nDt.toNat nDecls)
    (hnat : symW.toNat = sym)
    (heq : BitVec.ofNat 64 (rawDtSymUses in0 dtWordOff nDt.toNat symW.toNat) = 1#64) :
    rawDtSymUses in0 dtWordOff nDt.toNat sym = 1 := by
  have hle : rawDtSymUses in0 dtWordOff nDt.toNat symW.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (rawDtSymUses_le_nDt (wantSym := symW.toNat) hdtFr) (bv32_lt64 nDt)
  have h := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hle, hnat] at h; exact h
private theorem dt_sortpack_eq_dt {in0 : List UInt8} {sid : Nat} {dtId : BitVec 32}
    (heq : rawSortPack in0 in0 (probHdrAt in0).toWire.nSorts.toNat sid =
      ((9#64 <<< (32 : Nat)) ||| BitVec.setWidth 64 dtId)) :
    rawSortPack in0 in0 (probHdrAt in0).toWire.nSorts.toNat sid =
      ((9#64 <<< 32) ||| BitVec.ofNat 64 dtId.toNat) := by
  rwa [← bv32_sw64_eq_ofNat dtId]
private theorem dt_ld_rec16_u32 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {a : Arg Val i64} {off : Nat} {v : BitVec 32} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes base bs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 off)
    (hbs : bs.length = 16) (hoff : off + 4 ≤ 16)
    (hslice : (bs.drop off).take 4 = Int.toBytes 4 v.toInt) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i32 a k) m :=
  wp_load_bytes_off off rfl (by decide) hm ha (hbs ▸ hoff) (hbs ▸ by decide) hslice hk
private theorem dt_ld_sym_ka {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {syr : CpcSymRec} {R : Mem 64 → Prop} {a : Arg Val i64}
    {k : Val i32 → Expr Val Cont rs} (hm : (bytes base syr.toBytes ⋆ R) m)
    (ha : a.val = base + 4#64) (hk : wp Γ Q X (k syr.kind_arity) m) : wp Γ Q X (.load i32 a k) m :=
  dt_ld_rec16_u32 hm ha syr.toBytes_length (by decide) syr.slice_kind_arity hk
private theorem dt_ld_sym_ret {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {syr : CpcSymRec} {R : Mem 64 → Prop} {a : Arg Val i64}
    {k : Val i32 → Expr Val Cont rs} (hm : (bytes base syr.toBytes ⋆ R) m)
    (ha : a.val = base + 8#64) (hk : wp Γ Q X (k syr.ret_sort) m) : wp Γ Q X (.load i32 a k) m :=
  dt_ld_rec16_u32 hm ha syr.toBytes_length (by decide) syr.slice_ret_sort hk
private theorem dt_ld_sym_pool {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {syr : CpcSymRec} {R : Mem 64 → Prop} {a : Arg Val i64}
    {k : Val i32 → Expr Val Cont rs} (hm : (bytes base syr.toBytes ⋆ R) m)
    (ha : a.val = base + 12#64) (hk : wp Γ Q X (k syr.arg_pool_off) m) :
    wp Γ Q X (.load i32 a k) m :=
  dt_ld_rec16_u32 hm ha syr.toBytes_length (by decide) syr.slice_arg_pool_off hk
private theorem dt_ld_sort_b {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {asr : CpcSortRec} {R : Mem 64 → Prop} {a : Arg Val i64}
    {k : Val i32 → Expr Val Cont rs} (hm : (bytes base asr.toBytes ⋆ R) m)
    (ha : a.val = base + 12#64) (hk : wp Γ Q X (k asr.b) m) : wp Γ Q X (.load i32 a k) m :=
  dt_ld_rec16_u32 hm ha asr.toBytes_length (by decide) asr.slice_b hk
private theorem wp_ld_ph_n_sorts {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {ph : CpcProbHdr} {R : Mem 64 → Prop} {a : Arg Val i64}
    {k : Val i32 → Expr Val Cont rs} (hm : (bytes base ph.toBytes ⋆ R) m)
    (ha : a.val = base + 8#64) (hk : wp Γ Q X (k ph.n_sorts) m) : wp Γ Q X (.load i32 a k) m :=
  wp_load_hdr64_u32 8 hm ha ph.toBytes_length (by decide) ph.slice_n_sorts hk
private theorem wp_ld_ph_n_syms {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {ph : CpcProbHdr} {R : Mem 64 → Prop} {a : Arg Val i64}
    {k : Val i32 → Expr Val Cont rs} (hm : (bytes base ph.toBytes ⋆ R) m)
    (ha : a.val = base + 12#64) (hk : wp Γ Q X (k ph.n_syms) m) : wp Γ Q X (.load i32 a k) m :=
  wp_load_hdr64_u32 12 hm ha ph.toBytes_length (by decide) ph.slice_n_syms hk
private theorem wp_ld_ph_n_dt {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {ph : CpcProbHdr} {R : Mem 64 → Prop} {a : Arg Val i64}
    {k : Val i32 → Expr Val Cont rs} (hm : (bytes base ph.toBytes ⋆ R) m)
    (ha : a.val = base + 36#64) (hk : wp Γ Q X (k ph.n_dt) m) : wp Γ Q X (.load i32 a k) m :=
  wp_load_hdr64_u32 36 hm ha ph.toBytes_length (by decide) ph.slice_n_dt hk
private theorem wp_loop1_same {Γ : Env} {rs : List Ty} {t1 : Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bodies : Tup Cont [[t1]] → Blocks Val Cont rs [[t1]]}
    {entry : Tup Cont [[t1]] → Expr Val Cont rs} (Inv : Val t1 → Prop) (μ : Val t1 → Nat)
    (hentry : ∀ J : Cont [t1], (∀ x1, Inv x1 → J (x1, ()) m) → wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont [t1]) (x1 : Val t1), Inv x1 →
      (∀ y1, μ y1 < μ x1 → Inv y1 → J (y1, ()) m) →
      wp Γ Q X ((bodies (J, ())).get Member.here (x1, ())) m) :
    wp Γ Q X (Expr.group (sig := [[t1]]) bodies entry) m :=
  wp_loop_vars1 μ (fun x1 ml => ml = m ∧ Inv x1)
    (fun J x1 _ ih h => h.1 ▸ hbody J x1 h.2 fun y1 hlt hi' => ih y1 m hlt ⟨rfl, hi'⟩)
    (fun J hJ => hentry J fun x1 hi => hJ x1 m ⟨rfl, hi⟩)
private theorem wp_loop2_same {Γ : Env} {rs : List Ty} {t1 t2 : Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bodies : Tup Cont [[t1, t2]] → Blocks Val Cont rs [[t1, t2]]}
    {entry : Tup Cont [[t1, t2]] → Expr Val Cont rs}
    (Inv : Val t1 → Val t2 → Prop) (μ : Val t1 → Val t2 → Nat)
    (hentry : ∀ J : Cont [t1, t2], (∀ x1 x2, Inv x1 x2 → J (x1, x2, ()) m) →
      wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont [t1, t2]) (x1 : Val t1) (x2 : Val t2), Inv x1 x2 →
      (∀ y1 y2, μ y1 y2 < μ x1 x2 → Inv y1 y2 → J (y1, y2, ()) m) →
      wp Γ Q X ((bodies (J, ())).get Member.here (x1, x2, ())) m) :
    wp Γ Q X (Expr.group (sig := [[t1, t2]]) bodies entry) m :=
  wp_loop_vars2 μ (fun x1 x2 ml => ml = m ∧ Inv x1 x2)
    (fun J x1 x2 _ ih h => h.1 ▸ hbody J x1 x2 h.2 fun y1 y2 hlt hi' => ih y1 y2 m hlt ⟨rfl, hi'⟩)
    (fun J hJ => hentry J fun x1 x2 hi => hJ x1 x2 m ⟨rfl, hi⟩)
private theorem wp_loop3_same {Γ : Env} {rs : List Ty} {t1 t2 t3 : Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bodies : Tup Cont [[t1, t2, t3]] → Blocks Val Cont rs [[t1, t2, t3]]}
    {entry : Tup Cont [[t1, t2, t3]] → Expr Val Cont rs}
    (Inv : Val t1 → Val t2 → Val t3 → Prop) (μ : Val t1 → Val t2 → Val t3 → Nat)
    (hentry : ∀ J : Cont [t1, t2, t3], (∀ x1 x2 x3, Inv x1 x2 x3 → J (x1, x2, x3, ()) m) →
      wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont [t1, t2, t3]) (x1 : Val t1) (x2 : Val t2) (x3 : Val t3), Inv x1 x2 x3 →
      (∀ y1 y2 y3, μ y1 y2 y3 < μ x1 x2 x3 → Inv y1 y2 y3 → J (y1, y2, y3, ()) m) →
      wp Γ Q X ((bodies (J, ())).get Member.here (x1, x2, x3, ())) m) :
    wp Γ Q X (Expr.group (sig := [[t1, t2, t3]]) bodies entry) m :=
  wp_loop_vars3 μ (fun x1 x2 x3 ml => ml = m ∧ Inv x1 x2 x3)
    (fun J x1 x2 x3 _ ih h =>
      h.1 ▸ hbody J x1 x2 x3 h.2 fun y1 y2 y3 hlt hi' => ih y1 y2 y3 m hlt ⟨rfl, hi'⟩)
    (fun J hJ => hentry J fun x1 x2 x3 hi => hJ x1 x2 x3 m ⟨rfl, hi⟩)
private theorem wp_join1_same {Γ : Env} {rs : List Ty} {t1 : Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bodies : Tup Cont [[t1]] → Blocks Val Cont rs [[t1]]}
    {entry : Tup Cont [[t1]] → Expr Val Cont rs} (P : Val t1 → Prop)
    (hbody : ∀ (J : Cont [t1]) (x : Val t1), P x →
      wp Γ Q X ((bodies (J, ())).get Member.here (x, ())) m)
    (hentry : ∀ (J : Cont [t1]), (∀ x, P x → J (x, ()) m) → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (Expr.group (sig := [[t1]]) bodies entry) m :=
  wp_join_same (fun xs => P xs.1) (fun J xs hp => hbody J xs.1 hp)
    (fun J hJ => hentry J fun x hp => hJ (x, ()) hp)
private theorem wp_call_rd32 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {v0 v1 : Val i64} {k : Tup Val [i32] → Expr Val Cont rs} {hint : InlineHint}
    {in0Ptr : BitVec 64} {in0 : List UInt8} {wordOff : Nat} {R : Mem 64 → Prop}
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hbase : v0 = in0Ptr + BitVec.ofNat 64 (4 * wordOff))
    (hfit : in0Ptr.toNat + in0.length < 2 ^ 64)
    (hlen : 4 * (wordOff + v1.toNat) + 4 ≤ in0.length) (hm : (bytes in0Ptr in0 ⋆ R) m)
    (hk : wp Γ Q X (k (BitVec.ofNat 32 (u32AtBytes in0 (wordOff + v1.toNat)), ())) m) :
    wp Γ Q X (@Expr.call Val Cont rs "cpc_rd_u32" [i64, i64] [i32] (.var v0, .var v1, ()) k hint)
      m := by
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd32
  exact ⟨in0Ptr, in0, wordOff, R, hbase, hfit, hlen, hm, hk⟩
private theorem wp_call_poolBase_prob {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} {in0Ptr : Val i64} {k : Tup Val [i64] → Expr Val Cont rs} {hint : InlineHint}
    {in0 : List UInt8} {R : Mem 64 → Prop}
    (hPoolBase : Γ.Has "cpc_local_pool_base" cpcLocalPoolBaseSpec)
    (hpf : RawProbFramed in0) (hfit : in0Ptr.toNat + in0.length < 2 ^ 64)
    (hm : (bytes in0Ptr in0 ⋆ R) m)
    (hk : wp Γ Q X (k (in0Ptr + BitVec.ofNat 64 (4 * ((probHdrAt in0).toWire.layout.poolOff / 4)),
      ())) m) :
    wp Γ Q X (@Expr.call Val Cont rs "cpc_local_pool_base" [i64, i64, i32] [i64]
      (.var in0Ptr, .var in0Ptr, .imm 0#32, ()) k hint) m := by
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hPoolBase
  refine ⟨false, in0, [], R, ⟨hpf, hfit, rfl, rfl⟩, fun h => absurd rfl h,
    by simp only [cpcBufs]; exact hm, ?_⟩
  change wp Γ Q X (k (rawLocalPoolBase false in0Ptr in0Ptr in0 [], ())) m
  rwa [rawLocalPoolBase_prob_eq in0Ptr hpf]
private theorem wp_call_sortPack_prob {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} {in0Ptr : Val i64} {nSorts sid : Val i32}
    {k : Tup Val [i64] → Expr Val Cont rs} {hint : InlineHint} {in0 : List UInt8}
    {R : Mem 64 → Prop} {s : Nat} (hSortPack : Γ.Has "cpc_sort_pack" cpcSortPackSpec)
    (hpf : RawProbFramed in0) (hfit : in0Ptr.toNat + in0.length < 2 ^ 64)
    (hnS : nSorts.toNat = (probHdrAt in0).toWire.nSorts.toNat) (hsid : sid.toNat = s)
    (hlt : s < (probHdrAt in0).toWire.nSorts.toNat) (hm : (bytes in0Ptr in0 ⋆ R) m)
    (hk : wp Γ Q X (k (rawSortPack in0 in0 (probHdrAt in0).toWire.nSorts.toNat s, ())) m) :
    wp Γ Q X (@Expr.call Val Cont rs "cpc_sort_pack" [i64, i64, i32, i32] [i64]
      (.var in0Ptr, .var in0Ptr, .var nSorts, .var sid, ()) k hint) m := by
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSortPack
  refine ⟨false, in0, [], R, ⟨hpf, hfit, rfl, rfl⟩, hnS, hsid.symm ▸ hlt,
    by simp only [cpcBufs]; exact hm, ?_⟩
  dsimp only; rw [hnS, hsid, rawDtSortPack_in0 in0 [] hlt]; exact hk
private theorem wp_call_symUses {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {dtBase : Val i64} {nDt wantSym : Val i32} {k : Tup Val [i64] → Expr Val Cont rs}
    {hint : InlineHint} {in0Ptr : BitVec 64} {in0 : List UInt8} {dtWordOff nDecls : Nat}
    {R : Mem 64 → Prop} (hSymUses : Γ.Has "cpc_dt_sym_uses" cpcDtSymUsesSpec)
    (hbase : dtBase = in0Ptr + BitVec.ofNat 64 (4 * dtWordOff))
    (hfit : in0Ptr.toNat + in0.length < 2 ^ 64) (hlen : 4 * (dtWordOff + nDt.toNat) ≤ in0.length)
    (hdtFr : RawDtFramed in0 dtWordOff nDt.toNat nDecls) (hm : (bytes in0Ptr in0 ⋆ R) m)
    (hk : wp Γ Q X (k (BitVec.ofNat 64 (rawDtSymUses in0 dtWordOff nDt.toNat wantSym.toNat),
      ())) m) :
    wp Γ Q X (@Expr.call Val Cont rs "cpc_dt_sym_uses" [i64, i32, i32] [i64]
      (.var dtBase, .var nDt, .var wantSym, ()) k hint) m := by
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSymUses
  exact ⟨in0Ptr, in0, dtWordOff, nDecls, R, hbase, hfit, hlen, hdtFr, hm, hk⟩
private theorem wp_call_findIdx {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {in0Ptr dtBase : Val i64} {nDt wantDtId : Val i32} {k : Tup Val [i64] → Expr Val Cont rs}
    {hint : InlineHint} {mode : BitVec 64} {in0 : List UInt8} {nDecls : Nat} {R : Mem 64 → Prop}
    (hFindIdx : Γ.Has "cpc_dt_find_decl_idx" cpcDtFindDeclIdxSpec)
    (hpfm : RawProbFramedMode mode in0) (hfit : in0Ptr.toNat + in0.length < 2 ^ 64)
    (hdtBase : dtBase = in0Ptr + BitVec.ofNat 64 (probHdrAt in0).toWire.layout.dtOff)
    (hnDtEq : nDt.toNat = (probHdrAt in0).toWire.nDt.toNat)
    (hdtFr : RawDtFramed in0 ((probHdrAt in0).toWire.layout.dtOff / 4) nDt.toNat nDecls)
    (hm : (bytes in0Ptr in0 ⋆ R) m)
    (hk : wp Γ Q X (k (rawDtFindDeclIdx in0 ((probHdrAt in0).toWire.layout.dtOff / 4) nDt.toNat
      wantDtId.toNat, ())) m) :
    wp Γ Q X (@Expr.call Val Cont rs "cpc_dt_find_decl_idx" [i64, i64, i32, i32] [i64]
      (.var in0Ptr, .var dtBase, .var nDt, .var wantDtId, ()) k hint) m := by
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hFindIdx
  exact ⟨mode, in0, nDecls, R, hpfm, hfit, hdtBase, hnDtEq, hdtFr, hm, hk⟩
private theorem wp_call_dtOff {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {in0Ptr : Val i64} {k : Tup Val [i64] → Expr Val Cont rs} {hint : InlineHint}
    {mode : BitVec 64} {in0 : List UInt8} {R : Mem 64 → Prop}
    (hDtOff : Γ.Has "cpc_prob_dt_off" cpcProbDtOffSpec) (hpfm : RawProbFramedMode mode in0)
    (hfit : in0Ptr.toNat + in0.length < 2 ^ 64) (hm : (bytes in0Ptr in0 ⋆ R) m)
    (hk : wp Γ Q X (k (BitVec.ofNat 64 (probHdrAt in0).toWire.layout.dtOff, ())) m) :
    wp Γ Q X (@Expr.call Val Cont rs "cpc_prob_dt_off" [i64] [i64] (.var in0Ptr, ()) k hint) m := by
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hDtOff
  exact ⟨mode, in0, R, hpfm, hfit, hm, hk⟩
private theorem wp_call_declCnt {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {dtBase : Val i64} {nDt : Val i32} {k : Tup Val [i64] → Expr Val Cont rs} {hint : InlineHint}
    {in0Ptr : BitVec 64} {in0 : List UInt8} {dtWordOff : Nat} {R : Mem 64 → Prop}
    (hDeclCnt : Γ.Has "cpc_dt_decl_count" cpcDtDeclCountSpec)
    (hdtBase : dtBase = in0Ptr + BitVec.ofNat 64 (4 * dtWordOff))
    (hfit : in0Ptr.toNat + in0.length < 2 ^ 64) (hlen : 4 * (dtWordOff + nDt.toNat) ≤ in0.length)
    (hm : (bytes in0Ptr in0 ⋆ R) m)
    (hk : ∀ r : BitVec 64,
      (r ≠ 0xFFFFFFFFFFFFFFFF#64 → RawDtFramed in0 dtWordOff nDt.toNat r.toNat) →
      wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (@Expr.call Val Cont rs "cpc_dt_decl_count" [i64, i32] [i64]
      (.var dtBase, .var nDt, ()) k hint) m := by
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hDeclCnt
  exact ⟨in0Ptr, in0, dtWordOff, R, hdtBase, hfit, hlen, hm, hk⟩
private theorem wp_call_checkCtor {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {in0Ptr dtBase cpos : Val i64} {nDt dtId : Val i32} {k : Tup Val [i64] → Expr Val Cont rs}
    {hint : InlineHint} {mode : BitVec 64} {in0 : List UInt8} {nDecls : Nat} {cw : DtCtorWire}
    {R : Mem 64 → Prop} (hCheckCtor : Γ.Has "cpc_dt_check_ctor" cpcDtCheckCtorSpec)
    (hpfm : RawProbFramedMode mode in0) (hfit : in0Ptr.toNat + in0.length < 2 ^ 64)
    (hsymOk : RawSymTableOkMode mode in0 (probHdrAt in0).toWire.layout.symOff
      (probHdrAt in0).toWire.nSyms.toNat 0 (probHdrAt in0).toWire.nSorts.toNat
      ((probHdrAt in0).toWire.layout.poolOff / 4) (probHdrAt in0).toWire.nPool.toNat)
    (hdtBase : dtBase = in0Ptr + BitVec.ofNat 64 (probHdrAt in0).toWire.layout.dtOff)
    (hnDtEq : nDt.toNat = (probHdrAt in0).toWire.nDt.toNat)
    (hdtFr : RawDtFramed in0 ((probHdrAt in0).toWire.layout.dtOff / 4) nDt.toNat nDecls)
    (hcposFit : cpos.toNat + 2 + cw.selSyms.size ≤ nDt.toNat)
    (hw0 : u32AtBytes in0 ((probHdrAt in0).toWire.layout.dtOff / 4 + cpos.toNat) = cw.ctorSym.toNat)
    (hw1 : u32AtBytes in0 ((probHdrAt in0).toWire.layout.dtOff / 4 + cpos.toNat + 1) =
      cw.selSyms.size)
    (hws : ∀ j (hj : j < cw.selSyms.size),
      u32AtBytes in0 ((probHdrAt in0).toWire.layout.dtOff / 4 + cpos.toNat + 2 + j) =
        (cw.selSyms[j]'hj).toNat)
    (hm : (bytes in0Ptr in0 ⋆ R) m)
    (hk : ∀ r : BitVec 64, (r = 0#64 ∨ r = 1#64) →
      (r = 1#64 → RawDtCtorOk in0 ((probHdrAt in0).toWire.layout.dtOff / 4) nDt.toNat
        dtId.toNat cw) → wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (@Expr.call Val Cont rs "cpc_dt_check_ctor" [i64, i64, i32, i32, i64] [i64]
      (.var in0Ptr, .var dtBase, .var nDt, .var dtId, .var cpos, ()) k hint) m := by
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hCheckCtor
  exact ⟨mode, in0, nDecls, cw, R, hpfm, hfit, hsymOk, hdtBase, hnDtEq, hdtFr, hcposFit,
    hw0, hw1, hws, hm, hk⟩
private theorem wp_call_ctorInhab {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {in0Ptr dtBase inhabMask : Val i64} {nDt ctorSym : Val i32}
    {k : Tup Val [i64] → Expr Val Cont rs} {hint : InlineHint} {mode : BitVec 64}
    {in0 : List UInt8} {nDecls : Nat} {R : Mem 64 → Prop}
    (hCtorInhab : Γ.Has "cpc_dt_ctor_inhab" cpcDtCtorInhabSpec)
    (hpfm : RawProbFramedMode mode in0) (hfit : in0Ptr.toNat + in0.length < 2 ^ 64)
    (hsymOk : RawSymTableOkMode mode in0 (probHdrAt in0).toWire.layout.symOff
      (probHdrAt in0).toWire.nSyms.toNat 0 (probHdrAt in0).toWire.nSorts.toNat
      ((probHdrAt in0).toWire.layout.poolOff / 4) (probHdrAt in0).toWire.nPool.toNat)
    (hdtBase : dtBase = in0Ptr + BitVec.ofNat 64 (probHdrAt in0).toWire.layout.dtOff)
    (hnDtEq : nDt.toNat = (probHdrAt in0).toWire.nDt.toNat)
    (hdtFr : RawDtFramed in0 ((probHdrAt in0).toWire.layout.dtOff / 4) nDt.toNat nDecls)
    (hcsLt : ctorSym.toNat < (probHdrAt in0).toWire.nSyms.toNat) (hm : (bytes in0Ptr in0 ⋆ R) m)
    (hk : ∀ r : BitVec 64, (r = 0#64 ∨ r = 1#64) →
      (r = 1#64 → RawDtCtorInhab in0 ((probHdrAt in0).toWire.layout.dtOff / 4) nDt.toNat
        ctorSym.toNat inhabMask) → wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (@Expr.call Val Cont rs "cpc_dt_ctor_inhab" [i64, i64, i32, i32, i64] [i64]
      (.var in0Ptr, .var dtBase, .var nDt, .var ctorSym, .var inhabMask, ()) k hint) m := by
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hCtorInhab
  exact ⟨mode, in0, nDecls, R, hpfm, hfit, hsymOk, hdtBase, hnDtEq, hdtFr, hcsLt, hm, hk⟩

/-! ## 2. `cpc_dt_check_ctor` & `cpc_dt_ctor_inhab` WP Proofs -/

public theorem cpc_dt_check_ctor_wp (Γ : Env)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hPoolBase : Γ.Has "cpc_local_pool_base" cpcLocalPoolBaseSpec)
    (hSortPack : Γ.Has "cpc_sort_pack" cpcSortPackSpec)
    (hSymUses : Γ.Has "cpc_dt_sym_uses" cpcDtSymUsesSpec) :
    ∀ xs m Q X, cpcDtCheckCtorSpec xs m Q X →
      Func.wp Γ cpc_dt_check_ctor_body xs m Q X := by
  rintro ⟨in0Ptr, dtBase, nDt, dtId, cpos, ⟨⟩⟩ m Q X ⟨mode, in0, nDecls, cw, R, hsp⟩
  have hpfm := hsp.1; have hfit := hsp.2.1; have hsymOk := hsp.2.2.1
  have hdtBase := hsp.2.2.2.1; have hnDtEq := hsp.2.2.2.2.1; have hdtFr := hsp.2.2.2.2.2.1
  have hcposFit := hsp.2.2.2.2.2.2.1; have hctorW := hsp.2.2.2.2.2.2.2.1
  have hnselW := hsp.2.2.2.2.2.2.2.2.1; have hselWs := hsp.2.2.2.2.2.2.2.2.2.1
  have hm := hsp.2.2.2.2.2.2.2.2.2.2.1; have hQ := hsp.2.2.2.2.2.2.2.2.2.2.2
  clear hsp
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  let ph := probHdrAt in0; let dtWordOff := ph.toWire.layout.dtOff / 4
  have hdtBase4 : dtBase = in0Ptr + BitVec.ofNat 64 (4 * dtWordOff) :=
    hdtBase.trans (prob_dt_base4 in0Ptr hpfm.1)
  have hdtLen : 4 * (dtWordOff + nDt.toNat) ≤ in0.length := by
    rw [hnDtEq]; exact prob_dt_len_fit hpfm.1
  have hlenLe := fit_len_le hfit
  have hmPh := bytes_focus_probHdr hpfm.1.1 hlenLe hm
  have hpoolLen := prob_pool_len_fit hpfm.1
  have hhm : CtxBox ((bytes in0Ptr in0 ⋆ R) m) := hm
  clear hm; dsimp only [Func.wp, cpc_dt_check_ctor_body]
  fsteps_straight; refine wp_ld_ph_n_sorts hmPh rfl ?_
  fsteps_straight; refine wp_call_poolBase_prob hPoolBase hpfm.1 hfit hhm.elim ?_
  have hcpos2Le : cpos.toNat + 2 ≤ nDt.toNat := Nat.le_trans (Nat.le_add_right _ _) hcposFit
  have hcpos1Lt : cpos.toNat + 1 < nDt.toNat := Nat.lt_of_succ_le hcpos2Le
  have hcpos0Lt : cpos.toNat < nDt.toNat := Nat.lt_of_succ_le (Nat.le_of_lt hcpos1Lt)
  fsteps_straight; refine wp_call_rd32 hRd32 hdtBase4 hfit (dt_word_fit hdtLen hcpos0Lt) hhm.elim ?_
  have hcposAdd1 := bv64_add1_of_le_u32 (Nat.le_of_lt hcpos1Lt)
  fsteps_straight
  refine wp_call_rd32 hRd32 hdtBase4 hfit (by rw [hcposAdd1]; exact dt_word_fit hdtLen hcpos1Lt)
    hhm.elim ?_
  fsteps_straight; refine wp_ld_ph_n_syms hmPh rfl ?_
  let ctorW : BitVec 32 := BitVec.ofNat 32 (u32AtBytes in0 (dtWordOff + cpos.toNat))
  let nSelsW : BitVec 32 :=
    BitVec.ofNat 32 (u32AtBytes in0 (dtWordOff + (cpos + (1 : Val i64)).toNat))
  have hctorNat : ctorW.toNat = cw.ctorSym.toNat := by
    dsimp only [ctorW]; rw [hctorW, BitVec.toNat_ofNat, Nat.mod_eq_of_lt cw.ctorSym.toNat_lt]
  have hnsNat : nSelsW.toNat = cw.selSyms.size := by
    have hsz32 : cw.selSyms.size < 2 ^ 32 :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) hcposFit) nDt.isLt
    dsimp only [nSelsW, dtWordOff, ph]
    rw [hcposAdd1, ← Nat.add_assoc, hnselW, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz32]
  fguard_ok herr0 => hcsLtB
  have hcsLt : cw.ctorSym.toNat < ph.toWire.nSyms.toNat := by
    change ctorW.toNat < ph.n_syms.toNat at hcsLtB; rwa [hctorNat] at hcsLtB
  fsteps_straight; refine wp_call_symUses hSymUses hdtBase4 hfit hdtLen hdtFr hhm.elim ?_
  fguard_ok herr0 => huse1Eq
  have huseCtor := dt_sym_uses_eq1 hdtFr hctorNat huse1Eq
  have hcyrOk := hsymOk cw.ctorSym.toNat hcsLt
  let cyr := symRecAt in0 (64 + 16 * (ph.n_sorts.toNat + cw.ctorSym.toNat))
  have hmCyr := bytes_focus_symRec (off := 64 + 16 * (ph.n_sorts.toNat + cw.ctorSym.toNat))
    (prob_sym_rec_fit hpfm.1 hcsLt) hlenLe hhm.elim
  have hcyrRecEq := sym_rec_eq in0 hpfm.1 cw.ctorSym.toNat
  have hcyrAddr := sym_rec_addr in0Ptr ph.n_sorts ctorW hctorNat
  fsteps_straight; refine dt_ld_sym_ka hmCyr (congrArg (· + 4#64) hcyrAddr) ?_
  fguard_ok herr0 => hckind
  fsteps_straight; refine dt_ld_sym_ka hmCyr (congrArg (· + 4#64) hcyrAddr) ?_
  fguard_ok herr0 => hcarEq
  have hcar : (cyr.kind_arity >>> 8).toNat = cw.selSyms.size := by
    change (cyr.kind_arity >>> 8) = nSelsW at hcarEq; rw [hcarEq, hnsNat]
  fsteps_straight; refine wp_ld_ph_n_sorts hmPh rfl ?_
  fsteps_straight; refine dt_ld_sym_ret hmCyr (congrArg (· + 8#64) hcyrAddr) ?_
  fsteps_straight
  have hcyrRetLt : cyr.ret_sort.toNat < ph.toWire.nSorts.toNat := by
    have h1 := hcyrOk.2.2.1; rwa [hcyrRecEq] at h1
  refine wp_call_sortPack_prob hSortPack hpfm.1 hfit rfl rfl hcyrRetLt hhm.elim ?_
  fguard_ok herr0 => hretSpEq
  have hdtSpEq := dt_sortpack_eq_dt hretSpEq
  have hcyrArgBnd : cyr.arg_pool_off.toNat + cw.selSyms.size ≤ ph.toWire.nPool.toNat := by
    have h1 := hcyrOk.2.2.2.1; rw [hcyrRecEq, hcar] at h1; exact h1
  have hcyrPoolLt : RawPoolLt in0 (ph.toWire.layout.poolOff / 4 + cyr.arg_pool_off.toNat)
      cw.selSyms.size ph.toWire.nSorts.toNat := by
    have h1 := hcyrOk.2.2.2.2; rw [hcyrRecEq, hcar] at h1; exact h1
  fsteps_straight
  refine wp_loop1_same (t1 := i32)
    (fun j => j.toNat ≤ cw.selSyms.size ∧
      ∀ k (hk : k < cw.selSyms.size), k < j.toNat →
        let selSym := (cw.selSyms[k]'hk).toNat
        selSym < ph.toWire.nSyms.toNat ∧
        rawDtSymUses in0 dtWordOff nDt.toNat selSym = 1 ∧
        let syr := symRecAt in0 (64 + 16 * (ph.toWire.nSorts.toNat + selSym))
        (syr.kind_arity &&& 0xFF#32) = 3#32 ∧ (syr.kind_arity >>> 8).toNat = 1 ∧
        rawSortPack in0 in0 ph.toWire.nSorts.toNat
          (u32AtBytes in0 (ph.toWire.layout.poolOff / 4 + syr.arg_pool_off.toNat)) =
          ((9#64 <<< 32) ||| BitVec.ofNat 64 dtId.toNat) ∧
        RawSortMatchExact in0 in0 ph.toWire.nSorts.toNat syr.ret_sort.toNat
          (u32AtBytes in0 (ph.toWire.layout.poolOff / 4 + cyr.arg_pool_off.toNat + k)))
    (fun j => cw.selSyms.size - j.toNat)
    (fun J hJ => by
      fsteps_straight
      exact hJ 0#32 ⟨Nat.zero_le _, fun _ _ hk => absurd hk (Nat.not_lt_zero _)⟩)
    (fun J j hinv ih => ?_)
  fguard_split hjltB hjgeB
  · have hjLt : j.toNat < cw.selSyms.size := by
      change j.toNat < nSelsW.toNat at hjltB; rwa [hnsNat] at hjltB
    have hidxLt : cpos.toNat + 2 + j.toNat < nDt.toNat :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hjLt _) hcposFit
    have hidxSel := bv64_add2_sw32_toNat (Nat.le_of_lt hidxLt)
    fsteps_straight
    refine wp_call_rd32 hRd32 hdtBase4 hfit (by rw [hidxSel]; exact dt_word_fit hdtLen hidxLt)
      hhm.elim ?_
    fsteps_straight; refine wp_ld_ph_n_syms hmPh rfl ?_
    let selW : BitVec 32 := BitVec.ofNat 32 (u32AtBytes in0
      (dtWordOff + (cpos + (2 : Val i64) + BitVec.setWidth 64 j).toNat))
    have hselNat : selW.toNat = (cw.selSyms[j.toNat]'hjLt).toNat := by
      dsimp only [selW, dtWordOff, ph]
      rw [hidxSel, ← Nat.add_assoc, ← Nat.add_assoc, hselWs j.toNat hjLt, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (cw.selSyms[j.toNat]'hjLt).toNat_lt]
    fguard_ok herr0 => hssLtB
    have hssLt : (cw.selSyms[j.toNat]'hjLt).toNat < ph.toWire.nSyms.toNat := by
      change selW.toNat < ph.n_syms.toNat at hssLtB; rwa [hselNat] at hssLtB
    fsteps_straight; refine wp_call_symUses hSymUses hdtBase4 hfit hdtLen hdtFr hhm.elim ?_
    fguard_ok herr0 => huseSelEq
    have huseSel := dt_sym_uses_eq1 hdtFr hselNat huseSelEq
    let selSym := (cw.selSyms[j.toNat]'hjLt).toNat
    have hsyrOk := hsymOk selSym hssLt
    let syr := symRecAt in0 (64 + 16 * (ph.n_sorts.toNat + selSym))
    have hmSyr := bytes_focus_symRec (off := 64 + 16 * (ph.n_sorts.toNat + selSym))
      (prob_sym_rec_fit hpfm.1 hssLt) hlenLe hhm.elim
    have hsyrRecEq := sym_rec_eq in0 hpfm.1 selSym
    have hsyrAddr := sym_rec_addr in0Ptr ph.n_sorts selW hselNat
    fsteps_straight; refine dt_ld_sym_ka hmSyr (congrArg (· + 4#64) hsyrAddr) ?_
    fguard_ok herr0 => hskind
    fsteps_straight; refine dt_ld_sym_ka hmSyr (congrArg (· + 4#64) hsyrAddr) ?_
    fguard_ok herr0 => hsarEq
    have hsar : (syr.kind_arity >>> 8).toNat = 1 := by rw [hsarEq]; rfl
    have hsyrArgBnd : syr.arg_pool_off.toNat + 1 ≤ ph.toWire.nPool.toNat := by
      have h1 := hsyrOk.2.2.2.1; rw [hsyrRecEq, hsar] at h1; exact h1
    have hsyrArgSidLt :
        u32AtBytes in0 (ph.toWire.layout.poolOff / 4 + syr.arg_pool_off.toNat) <
          ph.toWire.nSorts.toNat := by
      have h1 := hsyrOk.2.2.2.2; rw [hsyrRecEq, hsar] at h1
      exact Nat.add_zero _ ▸ h1 0 (Nat.succ_pos 0)
    have hsyrRetLt : syr.ret_sort.toNat < ph.toWire.nSorts.toNat := by
      have h1 := hsyrOk.2.2.1; rwa [hsyrRecEq] at h1
    fsteps_straight; refine dt_ld_sym_pool hmSyr (congrArg (· + 12#64) hsyrAddr) ?_
    fsteps_straight
    refine wp_call_rd32 hRd32 rfl hfit
      (by rw [bv32_setWidth64_toNat]; exact dt_word_fit hpoolLen (Nat.lt_of_succ_le hsyrArgBnd))
      hhm.elim ?_
    fsteps_straight; refine wp_ld_ph_n_sorts hmPh rfl ?_
    fsteps_straight
    have hselArgW :
        (BitVec.ofNat 32 (u32AtBytes in0 (ph.toWire.layout.poolOff / 4 +
          (BitVec.setWidth 64 syr.arg_pool_off).toNat))).toNat =
        u32AtBytes in0 (ph.toWire.layout.poolOff / 4 + syr.arg_pool_off.toNat) := by
      rw [bv32_setWidth64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]
    refine wp_call_sortPack_prob hSortPack hpfm.1 hfit rfl hselArgW hsyrArgSidLt hhm.elim ?_
    fguard_ok herr0 => hselArgSpEq
    have hselArgSp := dt_sortpack_eq_dt hselArgSpEq
    fsteps_straight; refine dt_ld_sym_pool hmCyr (congrArg (· + 12#64) hcyrAddr) ?_
    fsteps_straight
    have hcaIdx := bv32_sw64_add_toNat cyr.arg_pool_off j
    have hcaLt : cyr.arg_pool_off.toNat + j.toNat < ph.toWire.nPool.toNat :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hjLt _) hcyrArgBnd
    refine wp_call_rd32 hRd32 rfl hfit (by rw [hcaIdx]; exact dt_word_fit hpoolLen hcaLt)
      hhm.elim ?_
    fsteps_straight; refine wp_ld_ph_n_sorts hmPh rfl ?_
    fsteps_straight; refine dt_ld_sym_ret hmSyr (congrArg (· + 8#64) hsyrAddr) ?_
    fsteps_straight
    refine wp_call_sortPack_prob hSortPack hpfm.1 hfit rfl rfl hsyrRetLt hhm.elim ?_
    fsteps_straight; refine wp_ld_ph_n_sorts hmPh rfl ?_
    fsteps_straight
    have hctorArgW :
        (BitVec.ofNat 32 (u32AtBytes in0 (ph.toWire.layout.poolOff / 4 +
          (BitVec.setWidth 64 cyr.arg_pool_off + BitVec.setWidth 64 j).toNat))).toNat =
        u32AtBytes in0 (ph.toWire.layout.poolOff / 4 + cyr.arg_pool_off.toNat + j.toNat) := by
      rw [hcaIdx, ← Nat.add_assoc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]
    have hctorArgSidLt :
        u32AtBytes in0 (ph.toWire.layout.poolOff / 4 + cyr.arg_pool_off.toNat + j.toNat) <
          ph.toWire.nSorts.toNat := hcyrPoolLt j.toNat hjLt
    refine wp_call_sortPack_prob hSortPack hpfm.1 hfit rfl hctorArgW hctorArgSidLt hhm.elim ?_
    fguard_ok herr0 => hselRetSp
    fsteps_straight
    refine wp_join0_same
      ((rawSortPack in0 in0 ph.toWire.nSorts.toNat syr.ret_sort.toNat >>> 32) = 4#64 →
        syr.ret_sort.toNat =
          u32AtBytes in0 (ph.toWire.layout.poolOff / 4 + cyr.arg_pool_off.toNat + j.toNat))
      (fun _ harrEq => by
        have hjSucc := bv32_succ_of_lt_u32 (hnsNat ▸ hjLt)
        fsteps_straight
        refine ih (j + 1#32) (by rw [hjSucc]; exact nat_lt_sub_succ hjLt)
          ⟨by rw [hjSucc]; exact hjLt, fun k hk hkj' => ?_⟩
        rw [hjSucc] at hkj'
        exact (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hkj')).elim (hinv.2 k hk) (fun heq => by
          subst heq; exact ⟨hssLt, huseSel, hskind, hsar, hselArgSp, ⟨hselRetSp, harrEq⟩⟩))
      (fun _ hJArr => by
        fguard_split _ hne4
        · fsteps_straight; refine dt_ld_sym_ret hmSyr (congrArg (· + 8#64) hsyrAddr) ?_
          fguard_ok herr0 => hsidEqBv
          fsteps_straight
          exact hJArr (fun _ => (congrArg BitVec.toNat hsidEqBv).trans hctorArgW)
        · fsteps_straight; exact hJArr (fun h4 => absurd h4 hne4))
  · have hjGe : cw.selSyms.size ≤ j.toNat := by
      change nSelsW.toNat ≤ j.toNat at hjgeB; rwa [hnsNat] at hjgeB
    fsteps_straight
    exact hQ 1#64 (Or.inr rfl) (fun _ =>
      ⟨hcsLt, huseCtor, hckind, hcar, hdtSpEq,
        fun k hk => hinv.2 k hk (Nat.lt_of_lt_of_le hk hjGe)⟩)

public theorem cpc_dt_ctor_inhab_wp (Γ : Env)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hPoolBase : Γ.Has "cpc_local_pool_base" cpcLocalPoolBaseSpec)
    (hSortPack : Γ.Has "cpc_sort_pack" cpcSortPackSpec)
    (hFindIdx : Γ.Has "cpc_dt_find_decl_idx" cpcDtFindDeclIdxSpec) :
    ∀ xs m Q X, cpcDtCtorInhabSpec xs m Q X →
      Func.wp Γ cpc_dt_ctor_inhab_body xs m Q X := by
  rintro ⟨in0Ptr, dtBase, nDt, ctorSym, inhabMask, ⟨⟩⟩ m Q X ⟨mode, in0, nDecls, R, hsp⟩
  have hpfm := hsp.1; have hfit := hsp.2.1; have hsymOk := hsp.2.2.1
  have hdtBase := hsp.2.2.2.1; have hnDtEq := hsp.2.2.2.2.1; have hdtFr := hsp.2.2.2.2.2.1
  have hcsLt := hsp.2.2.2.2.2.2.1; have hm := hsp.2.2.2.2.2.2.2.1; have hQ := hsp.2.2.2.2.2.2.2.2
  clear hsp
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  let ph := probHdrAt in0; let dtWordOff := ph.toWire.layout.dtOff / 4
  have hlenLe := fit_len_le hfit
  have hmPh := bytes_focus_probHdr hpfm.1.1 hlenLe hm
  have hpoolLen := prob_pool_len_fit hpfm.1
  let cyr := symRecAt in0 (64 + 16 * (ph.n_sorts.toNat + ctorSym.toNat))
  have hmCyr := bytes_focus_symRec (off := 64 + 16 * (ph.n_sorts.toNat + ctorSym.toNat))
    (prob_sym_rec_fit hpfm.1 hcsLt) hlenLe hm
  have hcyrOk := hsymOk ctorSym.toNat hcsLt
  have hcyrRecEq := sym_rec_eq in0 hpfm.1 ctorSym.toNat
  have hcyrArgBnd : cyr.arg_pool_off.toNat + (cyr.kind_arity >>> 8).toNat ≤
      ph.toWire.nPool.toNat := by have h1 := hcyrOk.2.2.2.1; rwa [hcyrRecEq] at h1
  have hcyrPoolLt : RawPoolLt in0 (ph.toWire.layout.poolOff / 4 + cyr.arg_pool_off.toNat)
      (cyr.kind_arity >>> 8).toNat ph.toWire.nSorts.toNat := by
    have h1 := hcyrOk.2.2.2.2; rwa [hcyrRecEq] at h1
  have hcyrAddr := sym_rec_addr in0Ptr ph.n_sorts ctorSym rfl
  have hhm : CtxBox ((bytes in0Ptr in0 ⋆ R) m) := hm
  clear hm; dsimp only [Func.wp, cpc_dt_ctor_inhab_body]
  fsteps_straight; refine wp_ld_ph_n_sorts hmPh rfl ?_
  fsteps_straight; refine wp_call_poolBase_prob hPoolBase hpfm.1 hfit hhm.elim ?_
  fsteps_straight; refine dt_ld_sym_ka hmCyr (congrArg (· + 4#64) hcyrAddr) ?_
  fsteps_straight
  let arW : BitVec 32 := cyr.kind_arity >>> 8
  refine wp_loop1_same (t1 := i32)
    (fun j => j.toNat ≤ arW.toNat ∧
      ∀ k < j.toNat,
        let argSid := u32AtBytes in0 (ph.toWire.layout.poolOff / 4 + cyr.arg_pool_off.toNat + k)
        ∃ leafSid : Nat,
          rawUnwrapArraySort in0 ph.toWire.nSorts.toNat argSid = some leafSid ∧
          let sp := rawSortPack in0 in0 ph.toWire.nSorts.toNat leafSid
          ((sp >>> 32) = 9#64 →
            let idx := rawDtFindDeclIdx in0 dtWordOff nDt.toNat (BitVec.setWidth 32 sp).toNat
            idx.toNat < 64 ∧ ((inhabMask >>> idx.toNat) &&& 1#64) = 1#64))
    (fun j => arW.toNat - j.toNat)
    (fun J hJ => by
      fsteps_straight
      exact hJ 0#32 ⟨Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩)
    (fun J j hinv ih => ?_)
  fguard_split hjLt hjGe
  · have hjLt : j.toNat < arW.toNat := hjLt
    fsteps_straight; refine dt_ld_sym_pool hmCyr (congrArg (· + 12#64) hcyrAddr) ?_
    fsteps_straight
    have hcaIdx := bv32_sw64_add_toNat cyr.arg_pool_off j
    have hcaLt : cyr.arg_pool_off.toNat + j.toNat < ph.toWire.nPool.toNat :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hjLt _) hcyrArgBnd
    refine wp_call_rd32 hRd32 rfl hfit (by rw [hcaIdx]; exact dt_word_fit hpoolLen hcaLt)
      hhm.elim ?_
    fsteps_straight; refine wp_ld_ph_n_sorts hmPh rfl ?_
    fsteps_straight
    have hargW :
        (BitVec.ofNat 32 (u32AtBytes in0 (ph.toWire.layout.poolOff / 4 +
          (BitVec.setWidth 64 cyr.arg_pool_off + BitVec.setWidth 64 j).toNat))).toNat =
        u32AtBytes in0 (ph.toWire.layout.poolOff / 4 + cyr.arg_pool_off.toNat + j.toNat) := by
      rw [hcaIdx, ← Nat.add_assoc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]
    have hargSidLt :
        u32AtBytes in0 (ph.toWire.layout.poolOff / 4 + cyr.arg_pool_off.toNat + j.toNat) <
          ph.toWire.nSorts.toNat := hcyrPoolLt j.toNat hjLt
    refine wp_call_sortPack_prob hSortPack hpfm.1 hfit rfl hargW hargSidLt hhm.elim ?_
    let argSid := u32AtBytes in0 (ph.toWire.layout.poolOff / 4 + cyr.arg_pool_off.toNat + j.toNat)
    fsteps_straight
    refine wp_loop2_same (t1 := i32) (t2 := i64)
      (fun curSid curSp =>
        curSid.toNat < ph.toWire.nSorts.toNat ∧
        curSp = rawSortPack in0 in0 ph.toWire.nSorts.toNat curSid.toNat ∧
        rawUnwrapArraySort in0 ph.toWire.nSorts.toNat argSid =
          rawUnwrapArraySort in0 ph.toWire.nSorts.toNat curSid.toNat)
      (fun curSid _ => curSid.toNat)
      (fun JW hJW => by
        fsteps_straight
        exact hJW _ _ ⟨by rw [hargW]; exact hargSidLt, by rw [hargW], by rw [hargW]⟩)
      (fun JW curSid curSp hinvW ihW => ?_)
    rcases hinvW with ⟨hcurLt, rfl, hunwEq⟩
    fguard_split harr hnarr
    · let asr := sortRecAt in0 (64 + 16 * curSid.toNat)
      have hmAsr := bytes_focus_sortRec (off := 64 + 16 * curSid.toNat)
        (prob_sort_rec_fit hpfm.1 hcurLt) hlenLe hhm.elim
      have hasrAddr :
          in0Ptr + 64#64 + (BitVec.setWidth 64 curSid <<< (4 : Nat)) =
            in0Ptr + BitVec.ofNat 64 (64 + 16 * curSid.toNat) := by
        rw [bv32_idx_shl4_eq, ptr_add_ofNat_assoc]
      fsteps_straight; refine dt_ld_sort_b hmAsr (congrArg (· + 12#64) hasrAddr) ?_
      fguard_ok herr0 => hbLt
      fsteps_straight; refine dt_ld_sort_b hmAsr (congrArg (· + 12#64) hasrAddr) ?_
      fsteps_straight; refine wp_ld_ph_n_sorts hmPh rfl ?_
      fsteps_straight
      have hbLtSorts : asr.b.toNat < ph.toWire.nSorts.toNat := Nat.lt_trans hbLt hcurLt
      refine wp_call_sortPack_prob hSortPack hpfm.1 hfit rfl rfl hbLtSorts hhm.elim ?_
      have hunwStep : rawUnwrapArraySort in0 ph.toWire.nSorts.toNat curSid.toNat =
          rawUnwrapArraySort in0 ph.toWire.nSorts.toNat asr.b.toNat := by
        conv => lhs; unfold rawUnwrapArraySort
        dsimp only [asr] at hbLt ⊢; simp only [harr, ↓reduceIte, hbLt, ↓reduceDIte]
      fsteps_straight
      exact ihW asr.b (rawSortPack in0 in0 ph.toWire.nSorts.toNat asr.b.toNat)
        hbLt ⟨hbLtSorts, rfl, hunwEq.trans hunwStep⟩
    · have hunwDone : rawUnwrapArraySort in0 ph.toWire.nSorts.toNat argSid =
          some curSid.toNat := by
        rw [hunwEq]; unfold rawUnwrapArraySort; simp only [hnarr, ↓reduceIte]
      let spLeaf := rawSortPack in0 in0 ph.toWire.nSorts.toNat curSid.toNat
      fsteps_straight
      refine wp_join0_same
        ((spLeaf >>> 32) = 9#64 →
          let idx := rawDtFindDeclIdx in0 dtWordOff nDt.toNat (BitVec.setWidth 32 spLeaf).toNat
          idx.toNat < 64 ∧ ((inhabMask >>> idx.toNat) &&& 1#64) = 1#64)
        (fun _ hjOk => by
          have hjSucc := bv32_succ_of_lt_u32 hjLt
          fsteps_straight
          refine ih (j + 1#32) (by rw [hjSucc]; exact nat_lt_sub_succ hjLt)
            ⟨by rw [hjSucc]; exact hjLt, fun k hk => ?_⟩
          rw [hjSucc] at hk
          exact (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk)).elim (hinv.2 k) (fun heq => by
            subst heq; exact ⟨curSid.toNat, hunwDone, hjOk⟩))
        (fun _ hJ1 => by
          fguard_split _ hndt
          · fsteps_straight
            refine wp_call_findIdx hFindIdx hpfm hfit hdtBase hnDtEq hdtFr hhm.elim ?_
            fguard_ok herr0 => hidxLt
            fguard_ok herr0 => hbitNe
            have hbit1 : ((inhabMask >>> (rawDtFindDeclIdx in0 dtWordOff nDt.toNat
                (BitVec.setWidth 32 spLeaf).toNat).toNat) &&& 1#64) = 1#64 := by
              rw [Nat.mod_eq_of_lt hidxLt] at hbitNe; exact bv64_and1_eq1_of_ne0 hbitNe
            fsteps_straight; exact hJ1 fun _ => ⟨hidxLt, hbit1⟩
          · fsteps_straight; exact hJ1 fun h => absurd h hndt)
  · have hjGe : arW.toNat ≤ j.toNat := hjGe
    fsteps_straight
    exact hQ 1#64 (Or.inr rfl) (fun _ k hk => hinv.2 k (Nat.lt_of_lt_of_le hk hjGe))

/-! ## 3. `cpc_validate_dt` WP Proof -/

private theorem dt_ctor_words_at {in0 : List UInt8} {dtWordOff nDt pCur : Nat} {cw : DtCtorWire}
    (hnd32 : nDt < 2 ^ 32) (hfit : pCur + 2 + cw.selSyms.size ≤ nDt)
    (hw0 : (rawDtWords in0 dtWordOff nDt)[pCur]'(by
      rw [rawDtWords_size]
      exact Nat.lt_of_succ_le (Nat.le_of_lt (Nat.lt_of_succ_le
        (Nat.le_trans (Nat.le_add_right _ _) hfit)))) = cw.ctorSym)
    (hw1 : (rawDtWords in0 dtWordOff nDt)[pCur + 1]'(by
      rw [rawDtWords_size]
      exact Nat.lt_of_succ_le (Nat.le_trans (Nat.le_add_right _ _) hfit)) =
      UInt32.ofNat cw.selSyms.size)
    (hws : ∀ j (hj : j < cw.selSyms.size),
      (rawDtWords in0 dtWordOff nDt)[pCur + 2 + j]'(by
        rw [rawDtWords_size]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) hfit) =
        cw.selSyms[j]'hj) :
    u32AtBytes in0 (dtWordOff + pCur) = cw.ctorSym.toNat ∧
    u32AtBytes in0 (dtWordOff + pCur + 1) = cw.selSyms.size ∧
    (∀ j (hj : j < cw.selSyms.size),
      u32AtBytes in0 (dtWordOff + pCur + 2 + j) = (cw.selSyms[j]'hj).toNat) := by
  have hp1 : pCur + 1 < nDt := Nat.lt_of_succ_le (Nat.le_trans (Nat.le_add_right _ _) hfit)
  have hp0 : pCur < nDt := Nat.lt_of_succ_le (Nat.le_of_lt hp1)
  have hsz32 : cw.selSyms.size < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) hfit) hnd32
  refine ⟨?_, ?_, fun j hj => ?_⟩
  · rw [← rawDtWords_get in0 dtWordOff nDt pCur hp0]; exact congrArg UInt32.toNat hw0
  · rw [Nat.add_assoc, ← rawDtWords_get in0 dtWordOff nDt (pCur + 1) hp1,
      congrArg UInt32.toNat hw1]
    exact UInt32.toNat_ofNat_of_lt hsz32
  · have hpj : pCur + 2 + j < nDt := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) hfit
    rw [Nat.add_assoc, Nat.add_assoc, ← Nat.add_assoc pCur 2 j,
      ← rawDtWords_get in0 dtWordOff nDt (pCur + 2 + j) hpj]
    exact congrArg UInt32.toNat (hws j hj)

private theorem dt_masks_step {in0 : List UInt8} {dtWordOff nDt r0 : Nat}
    {dts : Array DtDeclWire} {masks : Nat → BitVec 64} {inhabMask nextMask : BitVec 64}
    (hmaskR : masks r0 = inhabMask)
    (hmasksOk : ∀ r < r0, ∀ i (hi : i < dts.size),
      ((masks (r + 1) >>> i) &&& 1#64) = 1#64 → ((masks r >>> i) &&& 1#64) = 1#64 ∨
        ∃ cw ∈ (dts[i]'hi).ctors.toList,
          RawDtCtorInhab in0 dtWordOff nDt cw.ctorSym.toNat (masks r))
    (hnextOk : ∀ i (hi : i < dts.size),
      ((nextMask >>> i) &&& 1#64) = 1#64 → ((inhabMask >>> i) &&& 1#64) = 1#64 ∨
        ∃ cw ∈ (dts[i]'hi).ctors.toList,
          RawDtCtorInhab in0 dtWordOff nDt cw.ctorSym.toNat inhabMask) :
    let masks' := fun r => if r = r0 + 1 then nextMask else masks r
    masks' 0 = masks 0 ∧ masks' (r0 + 1) = nextMask ∧
    ∀ r < r0 + 1, ∀ i (hi : i < dts.size),
      ((masks' (r + 1) >>> i) &&& 1#64) = 1#64 → ((masks' r >>> i) &&& 1#64) = 1#64 ∨
        ∃ cw ∈ (dts[i]'hi).ctors.toList,
          RawDtCtorInhab in0 dtWordOff nDt cw.ctorSym.toNat (masks' r) := by
  refine ⟨by simp only [Nat.ne_of_lt (Nat.succ_pos r0), ↓reduceIte], by simp only [↓reduceIte],
    fun r hr i hi hbit => ?_⟩
  by_cases hrr : r < r0
  · have hne1 : r + 1 ≠ r0 + 1 := Nat.ne_of_lt (Nat.succ_lt_succ hrr)
    have hne2 : r ≠ r0 + 1 := Nat.ne_of_lt (Nat.lt_succ_of_lt hrr)
    simp only [hne1, hne2, ↓reduceIte] at hbit ⊢; exact hmasksOk r hrr i hi hbit
  · have heq : r = r0 := (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hr)).resolve_left hrr
    rw [heq] at hbit ⊢
    have hne2 : r0 ≠ r0 + 1 := Nat.ne_of_lt (Nat.lt_succ_self r0)
    simp only [↓reduceIte, hne2] at hbit ⊢
    rw [hmaskR]; exact hnextOk i hi hbit

private def DtDeclOkAt (in0 : List UInt8) (dtWordOff nDt i : Nat) (dw : DtDeclWire) : Prop :=
  let ph := probHdrAt in0
  0 < dw.ctors.size ∧ dw.sortId.toNat < ph.toWire.nSorts.toNat ∧
  let sp := rawSortPack in0 in0 ph.toWire.nSorts.toNat dw.sortId.toNat
  (sp >>> 32) = 9#64 ∧
  let dtId := (BitVec.setWidth 32 sp).toNat
  rawDtFindDeclIdx in0 dtWordOff nDt dtId = BitVec.ofNat 64 i ∧
  ∀ cw ∈ dw.ctors.toList, RawDtCtorOk in0 dtWordOff nDt dtId cw

private def DtNextMaskOk (in0 : List UInt8) (dtWordOff nDt : Nat) (dts : Array DtDeclWire)
    (inhabMask nm : BitVec 64) : Prop :=
  ∀ i (hi : i < dts.size), ((nm >>> i) &&& 1#64) = 1#64 →
    ((inhabMask >>> i) &&& 1#64) = 1#64 ∨
      ∃ cw ∈ (dts[i]'hi).ctors.toList,
        RawDtCtorInhab in0 dtWordOff nDt cw.ctorSym.toNat inhabMask

private theorem dt_prefix_push {n : Nat} {P : Nat → Prop} (hpre : ∀ k < n, P k) (hcur : P n) :
    ∀ k < n + 1, P k := fun k hk =>
  (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk)).elim (hpre k) (fun heq => heq ▸ hcur)

public theorem cpc_validate_dt_wp (Γ : Env)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hSortPack : Γ.Has "cpc_sort_pack" cpcSortPackSpec)
    (hDtOff : Γ.Has "cpc_prob_dt_off" cpcProbDtOffSpec)
    (hDeclCnt : Γ.Has "cpc_dt_decl_count" cpcDtDeclCountSpec)
    (hFindIdx : Γ.Has "cpc_dt_find_decl_idx" cpcDtFindDeclIdxSpec)
    (hCheckCtor : Γ.Has "cpc_dt_check_ctor" cpcDtCheckCtorSpec)
    (hCtorInhab : Γ.Has "cpc_dt_ctor_inhab" cpcDtCtorInhabSpec) :
    ∀ xs m Q X, cpcValidateDtSpec xs m Q X →
      Func.wp Γ cpc_validate_dt_body xs m Q X := by
  rintro ⟨in0Ptr, ⟨⟩⟩ m Q X ⟨mode, in0, R, hsp⟩
  have hpfm := hsp.1; have hfit := hsp.2.1; have hsymOk := hsp.2.2.2.1
  have hm := hsp.2.2.2.2.1; have hQ := hsp.2.2.2.2.2; clear hsp
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  let ph := probHdrAt in0; let dtWordOff := ph.toWire.layout.dtOff / 4
  have hdtBase4 := prob_dt_base4 in0Ptr hpfm.1
  have hdtLen := prob_dt_len_fit hpfm.1
  have hmPh := bytes_focus_probHdr hpfm.1.1 (fit_len_le hfit) hm
  have hhm : CtxBox ((bytes in0Ptr in0 ⋆ R) m) := hm
  have hhQ : CtxBox (∀ r : BitVec 64, (r = 0#64 ∨ r = 1#64) →
    (r = 1#64 → RawDtTableOk in0) → Q (r, ()) m) := hQ
  clear hm hQ; dsimp only [Func.wp, cpc_validate_dt_body]
  -- Phase A
  fsteps_straight; refine wp_call_dtOff hDtOff hpfm hfit hhm.elim ?_
  fsteps_straight; refine wp_ld_ph_n_dt hmPh rfl ?_
  fsteps_straight
  refine wp_call_declCnt hDeclCnt hdtBase4 hfit hdtLen hhm.elim fun nDeclsW hdtFrW => ?_
  fguard_ok herr0 => hndNe
  rcases hdtFrW hndNe with ⟨dts, hdt⟩
  have hdec := hdt.1; have hdtsSz := hdt.2.1; have hndLe64 := hdt.2.2.1; have hctorsPos := hdt.2.2.2
  have hdtsLe64 : dts.size ≤ 64 := hdtsSz ▸ hndLe64
  let ws := rawDtWords in0 dtWordOff ph.n_dt.toNat
  have hwsSz : ws.size = ph.n_dt.toNat := rawDtWords_size in0 dtWordOff ph.n_dt.toNat
  have hdtAt0 := dtDeclsAt_of_decodeDtTable ws dts hdec; fsteps_straight
  refine wp_loop1_same (t1 := i32)
    (fun s => s.toNat ≤ ph.n_sorts.toNat ∧
      ∀ k < s.toNat, let sp := rawSortPack in0 in0 ph.toWire.nSorts.toNat k
        (sp >>> 32) = 9#64 → rawDtFindDeclIdx in0 dtWordOff ph.n_dt.toNat
          (BitVec.setWidth 32 sp).toNat ≠ 0xFFFFFFFFFFFFFFFF#64)
    (fun s => ph.n_sorts.toNat - s.toNat)
    (fun JB hJB => by
      fsteps_straight; exact hJB 0#32 ⟨Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩)
    (fun JB s hinvB ihB => ?_)
  fsteps_straight; refine wp_ld_ph_n_sorts hmPh rfl ?_
  fguard_split hsLt hsGe
  · fsteps_straight; refine wp_ld_ph_n_sorts hmPh rfl ?_
    fsteps_straight; refine wp_call_sortPack_prob hSortPack hpfm.1 hfit rfl rfl hsLt hhm.elim ?_
    let sp := rawSortPack in0 in0 ph.toWire.nSorts.toNat s.toNat
    fsteps_straight
    refine wp_join0_same ((sp >>> 32) = 9#64 → rawDtFindDeclIdx in0 dtWordOff ph.n_dt.toNat
        (BitVec.setWidth 32 sp).toNat ≠ 0xFFFFFFFFFFFFFFFF#64)
      (fun _ hsOk => by
        have hsSucc := bv32_succ_of_lt_u32 hsLt; fsteps_straight
        exact ihB (s + 1#32) (by rw [hsSucc]; exact nat_lt_sub_succ hsLt)
          ⟨by rw [hsSucc]; exact hsLt, by rw [hsSucc]; exact dt_prefix_push hinvB.2 hsOk⟩)
      (fun _ hJ1 => by
        fguard_split _ hndt
        · fsteps_straight
          refine wp_call_findIdx hFindIdx hpfm hfit rfl rfl ⟨dts, hdt⟩ hhm.elim ?_
          fguard_ok herr0 => hne; fsteps_straight; exact hJ1 fun _ => hne
        · fsteps_straight; exact hJ1 fun h => absurd h hndt)
  · have hallSortsDecl : ∀ k < ph.toWire.nSorts.toNat,
        let sp := rawSortPack in0 in0 ph.toWire.nSorts.toNat k
        (sp >>> 32) = 9#64 → rawDtFindDeclIdx in0 dtWordOff ph.n_dt.toNat
          (BitVec.setWidth 32 sp).toNat ≠ 0xFFFFFFFFFFFFFFFF#64 :=
      fun k hk => hinvB.2 k (Nat.lt_of_lt_of_le hk hsGe)
    -- Phase C: validate every declaration & constructor
    fsteps_straight
    refine wp_loop2_same (t1 := i64) (t2 := i64)
      (fun pos dIdx => pos.toNat ≤ ph.n_dt.toNat ∧ dIdx.toNat ≤ dts.size ∧
        DtDeclsAt ws pos.toNat (dts.toList.drop dIdx.toNat) ph.n_dt.toNat ∧
        ∀ i (hi : i < dts.size), i < dIdx.toNat →
          DtDeclOkAt in0 dtWordOff ph.n_dt.toNat i (dts[i]'hi))
      (fun pos _ => ph.n_dt.toNat - pos.toNat)
      (fun JC hJC => by
        fsteps_straight
        exact hJC 0#64 0#64 ⟨Nat.zero_le _, Nat.zero_le _,
          by rw [← hwsSz]; exact hdtAt0, fun _ _ hi => absurd hi (Nat.not_lt_zero _)⟩)
      (fun JC pos dIdx hinvC ihC => ?_)
    have hposLe := hinvC.1; have hdLe := hinvC.2.1; have hremAt := hinvC.2.2.1
    have hpreD := hinvC.2.2.2
    fguard_split hltB hgeB
    · have hposLt : pos.toNat < ph.n_dt.toNat := by rwa [bv32_setWidth64_toNat] at hltB
      have hdLt := dt_drop_lt_of_pos_lt hposLt hremAt
      rw [List.drop_eq_getElem_cons (Array.length_toList.symm ▸ hdLt)] at hremAt
      let dw := dts[dIdx.toNat]'hdLt
      rcases hremAt with ⟨h2ws, hr1⟩; rcases hr1.2.2 with ⟨mid, hr2⟩
      have hws0 := hr1.1; have hws1 := hr1.2.1; have hctAt := hr2.1; have hrestAt := hr2.2
      rw [hwsSz] at h2ws
      have hp1Lt : pos.toNat + 1 < ph.n_dt.toNat := Nat.lt_of_succ_le h2ws
      have hposAdd1 := bv64_add1_of_le_u32 (Nat.le_of_lt hp1Lt)
      have hposAdd2 := bv64_add2_of_le_u32 h2ws
      fsteps_straight
      refine wp_call_rd32 hRd32 hdtBase4 hfit (dt_word_fit hdtLen hposLt) hhm.elim ?_
      fsteps_straight
      refine wp_call_rd32 hRd32 hdtBase4 hfit
        (by rw [hposAdd1]; exact dt_word_fit hdtLen hp1Lt) hhm.elim ?_
      fsteps_straight; refine wp_ld_ph_n_sorts hmPh rfl ?_
      let sidW : BitVec 32 := BitVec.ofNat 32 (u32AtBytes in0 (dtWordOff + pos.toNat))
      let nCtorsW : BitVec 32 :=
        BitVec.ofNat 32 (u32AtBytes in0 (dtWordOff + (pos + (1 : Val i64)).toNat))
      have hsidNat : sidW.toNat = dw.sortId.toNat := dt_word_eq_u32 hposLt hws0
      have hncNat : nCtorsW.toNat = dw.ctors.size := dt_nctors_eq h2ws hws1 hctAt
      fguard_ok herr0 => hsidLtB
      have hsidLt : dw.sortId.toNat < ph.toWire.nSorts.toNat := by
        change sidW.toNat < ph.n_sorts.toNat at hsidLtB; rwa [hsidNat] at hsidLtB
      fsteps_straight; refine wp_ld_ph_n_sorts hmPh rfl ?_
      fsteps_straight
      refine wp_call_sortPack_prob hSortPack hpfm.1 hfit rfl hsidNat hsidLt hhm.elim ?_
      let sp := rawSortPack in0 in0 ph.toWire.nSorts.toNat dw.sortId.toNat
      fguard_ok herr0 => htag
      fsteps_straight; refine wp_call_findIdx hFindIdx hpfm hfit rfl rfl ⟨dts, hdt⟩ hhm.elim ?_
      fguard_ok herr0 => hfindEqBv
      have hfindEq : rawDtFindDeclIdx in0 dtWordOff ph.n_dt.toNat (BitVec.setWidth 32 sp).toNat =
          BitVec.ofNat 64 dIdx.toNat := by rw [hfindEqBv, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      fsteps_straight
      refine wp_loop2_same (t1 := i64) (t2 := i32)
        (fun pCur c => pCur.toNat ≤ mid ∧ c.toNat ≤ dw.ctors.size ∧
          DtCtorsAt ws pCur.toNat (dw.ctors.toList.drop c.toNat) mid ∧
          ∀ k (hk : k < dw.ctors.size), k < c.toNat → RawDtCtorOk in0 dtWordOff ph.n_dt.toNat
            (BitVec.setWidth 32 sp).toNat (dw.ctors[k]'hk))
        (fun _ c => dw.ctors.size - c.toNat)
        (fun JI hJI => by
          fsteps_straight
          exact hJI (pos + (2 : Val i64)) 0#32
            ⟨by rw [hposAdd2]; exact (dtCtorsAt_pos_le hctAt).1, Nat.zero_le _,
              by rw [hposAdd2]; exact hctAt, fun _ _ hk => absurd hk (Nat.not_lt_zero _)⟩)
        (fun JI pCur c hinvI ihI => ?_)
      have hcremAt := hinvI.2.2.1; have hpreC := hinvI.2.2.2
      fguard_split hcltB hcgeB
      · have hcLt : c.toNat < dw.ctors.size := by
          change c.toNat < nCtorsW.toNat at hcltB; rwa [hncNat] at hcltB
        rw [List.drop_eq_getElem_cons (Array.length_toList.symm ▸ hcLt)] at hcremAt
        let cw := dw.ctors[c.toNat]'hcLt
        rcases hcremAt with ⟨m2, hcr⟩; rcases hcr.1 with ⟨hcwFit, hcw⟩
        have hcrestAt : DtCtorsAt ws (pCur.toNat + 2 + cw.selSyms.size)
          (dw.ctors.toList.drop (c.toNat + 1)) mid := hcw.2.2.2 ▸ hcr.2
        rw [hwsSz] at hcwFit
        have hcw1Lt : pCur.toNat + 1 < ph.n_dt.toNat :=
          Nat.lt_of_succ_le (Nat.le_trans (Nat.le_add_right _ _) hcwFit)
        have hpAdd1 := bv64_add1_of_le_u32 (Nat.le_of_lt hcw1Lt)
        have hcwWords := dt_ctor_words_at ph.n_dt.isLt hcwFit hcw.1 hcw.2.1 hcw.2.2.1
        fsteps_straight
        refine wp_call_checkCtor hCheckCtor hpfm hfit hsymOk rfl rfl ⟨dts, hdt⟩ hcwFit
          hcwWords.1 hcwWords.2.1 hcwWords.2.2 hhm.elim fun rC hrC01 hrCOk => ?_
        fguard_ok herr0 => hrCNe
        have hcwOk := hrCOk (hrC01.resolve_left hrCNe)
        fsteps_straight
        refine wp_call_rd32 hRd32 hdtBase4 hfit
          (by rw [hpAdd1]; exact dt_word_fit hdtLen hcw1Lt) hhm.elim ?_
        let nSelsW : BitVec 32 :=
          BitVec.ofNat 32 (u32AtBytes in0 (dtWordOff + (pCur + (1 : Val i64)).toNat))
        have hnsEq : nSelsW.toNat = cw.selSyms.size := dt_nsels_eq hcwFit hcw.2.1
        have hpNext := dt_pcur_next (nDt := ph.n_dt) (pCur := pCur) (nSelsW := nSelsW) hcwFit hnsEq
        have hcSucc := bv32_succ_of_lt_u32 (hncNat ▸ hcLt)
        fsteps_straight
        exact ihI (pCur + (2 : Val i64) + BitVec.setWidth 64 nSelsW) (c + 1#32)
          (by rw [hcSucc]; exact nat_lt_sub_succ hcLt)
          ⟨by rw [hpNext]; exact (dtCtorsAt_pos_le hcrestAt).1, by rw [hcSucc]; exact hcLt,
            by rw [hpNext, hcSucc]; exact hcrestAt, fun k hk hkc' =>
              dt_prefix_push (P :=
                fun j => ∀ hj : j < dw.ctors.size, RawDtCtorOk in0 dtWordOff ph.n_dt.toNat
                (BitVec.setWidth 32 sp).toNat (dw.ctors[j]'hj)) (fun j hj hjl => hpreC j hjl hj)
                (fun _ => hcwOk) k (by rw [hcSucc] at hkc'; exact hkc') hk⟩
      · have hcGe : dw.ctors.size ≤ c.toNat := by
          change nCtorsW.toNat ≤ c.toNat at hcgeB; rwa [hncNat] at hcgeB
        have hdropNil : dw.ctors.toList.drop c.toNat = [] :=
          List.drop_eq_nil_iff.mpr (by rw [Array.length_toList]; exact hcGe)
        rw [hdropNil] at hcremAt
        have hpMid : pCur.toNat = mid := hcremAt.1.symm
        have hposLtMid : pos.toNat < mid :=
          Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos 1)) (dtCtorsAt_pos_le hctAt).1
        have hmidLe : mid ≤ ph.n_dt.toNat := (dtDeclsAt_pos_le hrestAt).1
        have hdSucc := bv64_succ_of_lt64 hdLt hdtsLe64
        have hallCtors : ∀ cw ∈ dw.ctors.toList,
            RawDtCtorOk in0 dtWordOff ph.n_dt.toNat (BitVec.setWidth 32 sp).toNat cw :=
              fun cw hmem => by
          rcases List.getElem_of_mem hmem with ⟨k, hk, rfl⟩
          have hk' : k < dw.ctors.size := Array.length_toList ▸ hk
          exact hpreC k hk' (Nat.lt_of_lt_of_le hk' hcGe)
        fsteps_straight
        exact ihC pCur (dIdx + 1#64) (by rw [hpMid]; exact nat_sub_lt_of_lt hposLtMid hmidLe)
          ⟨by rw [hpMid]; exact hmidLe, by rw [hdSucc]; exact hdLt,
            by rw [hpMid, hdSucc]; exact hrestAt, fun i hi hid' =>
              dt_prefix_push (P := fun j => ∀ hj : j < dts.size,
                  DtDeclOkAt in0 dtWordOff ph.n_dt.toNat j (dts[j]'hj))
                (fun j hj hjl => hpreD j hjl hj)
                (fun _ => ⟨hctorsPos dw (Array.mem_toList_iff.mpr (Array.getElem_mem hdLt)),
                  hsidLt, htag, hfindEq, hallCtors⟩)
                i (by rw [hdSucc] at hid'; exact hid') hi⟩
    · -- Phase C ends; Phase D: constructive inhabitation fixed-point
      have hposGe : ph.n_dt.toNat ≤ pos.toNat := by rwa [bv32_setWidth64_toNat] at hgeB
      have hposEq : pos.toNat = ph.n_dt.toNat := Nat.le_antisymm hposLe hposGe
      have hdEqSz := dt_drop_eq_of_pos_eq hdLe hwsSz (hposEq ▸ hremAt)
      have hallDeclsOk : ∀ i (hi : i < dts.size),
          DtDeclOkAt in0 dtWordOff ph.n_dt.toNat i (dts[i]'hi) :=
        fun i hi => hpreD i hi (hdEqSz ▸ hi)
      fsteps_straight
      refine wp_loop2_same (t1 := i64) (t2 := i64)
        (fun inhabMask round => round.toNat ≤ dts.size ∧
          ∃ masks : Nat → BitVec 64, masks 0 = 0#64 ∧ masks round.toNat = inhabMask ∧
            ∀ r < round.toNat,
              DtNextMaskOk in0 dtWordOff ph.n_dt.toNat dts (masks r) (masks (r + 1)))
        (fun _ round => dts.size - round.toNat)
        (fun JD hJD => by
          fsteps_straight
          exact hJD 0#64 0#64 ⟨Nat.zero_le _, fun _ => 0#64, rfl, rfl,
            fun _ hr => absurd hr (Nat.not_lt_zero _)⟩)
        (fun JD inhabMask round hinvD ihD => ?_)
      have hrLe := hinvD.1; rcases hinvD.2 with ⟨masks, hm012⟩
      have hmask0 := hm012.1; have hmaskR := hm012.2.1; have hmasksOk := hm012.2.2
      fguard_split hrltB hrgeB
      · have hrLt : round.toNat < dts.size := by rwa [hdtsSz]
        fsteps_straight
        refine wp_loop3_same (t1 := i64) (t2 := i64) (t3 := i64)
          (fun nextMask rpos rd => rpos.toNat ≤ ph.n_dt.toNat ∧ rd.toNat ≤ dts.size ∧
            DtDeclsAt ws rpos.toNat (dts.toList.drop rd.toNat) ph.n_dt.toNat ∧
            DtNextMaskOk in0 dtWordOff ph.n_dt.toNat dts inhabMask nextMask)
          (fun _ rpos _ => ph.n_dt.toNat - rpos.toNat)
          (fun JR hJR => by
            fsteps_straight
            exact hJR inhabMask 0#64 0#64 ⟨Nat.zero_le _, Nat.zero_le _,
              by rw [← hwsSz]; exact hdtAt0, fun _ _ h => Or.inl h⟩)
          (fun JR nextMask rpos rd hinvR ihR => ?_)
        have hrremAt := hinvR.2.2.1; have hnextOk := hinvR.2.2.2
        fguard_split hrpltB hrpgeB
        · have hrpLt : rpos.toNat < ph.n_dt.toNat := by rwa [bv32_setWidth64_toNat] at hrpltB
          have hrdLt := dt_drop_lt_of_pos_lt hrpLt hrremAt
          rw [List.drop_eq_getElem_cons (Array.length_toList.symm ▸ hrdLt)] at hrremAt
          let dw := dts[rd.toNat]'hrdLt
          rcases hrremAt with ⟨h2ws, hr1⟩; rcases hr1.2.2 with ⟨mid, hr2⟩
          have hws1 := hr1.2.1; have hctAt := hr2.1; have hrestAt := hr2.2
          rw [hwsSz] at h2ws
          have hrp1Lt : rpos.toNat + 1 < ph.n_dt.toNat := Nat.lt_of_succ_le h2ws
          have hrpAdd1 := bv64_add1_of_le_u32 (Nat.le_of_lt hrp1Lt)
          have hrpAdd2 := bv64_add2_of_le_u32 h2ws
          fsteps_straight
          refine wp_call_rd32 hRd32 hdtBase4 hfit
            (by rw [hrpAdd1]; exact dt_word_fit hdtLen hrp1Lt) hhm.elim ?_
          let nCtorsW : BitVec 32 :=
            BitVec.ofNat 32 (u32AtBytes in0 (dtWordOff + (rpos + (1 : Val i64)).toNat))
          have hncNat : nCtorsW.toNat = dw.ctors.size := dt_nctors_eq h2ws hws1 hctAt
          fsteps_straight
          refine wp_loop3_same (t1 := i64) (t2 := i64) (t3 := i32)
            (fun nm pCur c => pCur.toNat ≤ mid ∧ c.toNat ≤ dw.ctors.size ∧
              DtCtorsAt ws pCur.toNat (dw.ctors.toList.drop c.toNat) mid ∧
              DtNextMaskOk in0 dtWordOff ph.n_dt.toNat dts inhabMask nm)
            (fun _ _ c => dw.ctors.size - c.toNat)
            (fun JI hJI => by
              fsteps_straight
              exact hJI nextMask (rpos + (2 : Val i64)) 0#32
                ⟨by rw [hrpAdd2]; exact (dtCtorsAt_pos_le hctAt).1, Nat.zero_le _,
                  by rw [hrpAdd2]; exact hctAt, hnextOk⟩)
            (fun JI nm pCur c hinvI ihI => ?_)
          have hcremAt := hinvI.2.2.1; have hnmOk := hinvI.2.2.2
          fguard_split hcltB hcgeB
          · have hcLt : c.toNat < dw.ctors.size := by
              change c.toNat < nCtorsW.toNat at hcltB; rwa [hncNat] at hcltB
            rw [List.drop_eq_getElem_cons (Array.length_toList.symm ▸ hcLt)] at hcremAt
            let cw := dw.ctors[c.toNat]'hcLt
            rcases hcremAt with ⟨m2, hcr⟩; rcases hcr.1 with ⟨hcwFit, hcw⟩
            have hcrestAt : DtCtorsAt ws (pCur.toNat + 2 + cw.selSyms.size)
              (dw.ctors.toList.drop (c.toNat + 1)) mid := hcw.2.2.2 ▸ hcr.2
            rw [hwsSz] at hcwFit
            have hcw1Lt : pCur.toNat + 1 < ph.n_dt.toNat :=
              Nat.lt_of_succ_le (Nat.le_trans (Nat.le_add_right _ _) hcwFit)
            have hcw0Lt : pCur.toNat < ph.n_dt.toNat := Nat.lt_of_succ_le (Nat.le_of_lt hcw1Lt)
            have hpAdd1 := bv64_add1_of_le_u32 (Nat.le_of_lt hcw1Lt)
            fsteps_straight
            refine wp_call_rd32 hRd32 hdtBase4 hfit (dt_word_fit hdtLen hcw0Lt) hhm.elim ?_
            fsteps_straight
            refine wp_call_rd32 hRd32 hdtBase4 hfit
              (by rw [hpAdd1]; exact dt_word_fit hdtLen hcw1Lt) hhm.elim ?_
            let ctorW : BitVec 32 := BitVec.ofNat 32 (u32AtBytes in0 (dtWordOff + pCur.toNat))
            let nSelsW : BitVec 32 :=
              BitVec.ofNat 32 (u32AtBytes in0 (dtWordOff + (pCur + (1 : Val i64)).toNat))
            have hctorNat : ctorW.toNat = cw.ctorSym.toNat := dt_word_eq_u32 hcw0Lt hcw.1
            have hnsEq : nSelsW.toNat = cw.selSyms.size := dt_nsels_eq hcwFit hcw.2.1
            have hcsLt : ctorW.toNat < ph.toWire.nSyms.toNat := by
              rw [hctorNat]
              exact ((hallDeclsOk rd.toNat hrdLt).2.2.2.2 cw
                (Array.mem_toList_iff.mpr (Array.getElem_mem hcLt))).1
            fsteps_straight
            refine wp_join1_same (t1 := i64)
              (fun nm' => DtNextMaskOk in0 dtWordOff ph.n_dt.toNat dts inhabMask nm')
              (fun _ nm' hnm'Ok => by
                dsimp only [Blocks.get]
                have hpNext := dt_pcur_next (nDt := ph.n_dt) (pCur := pCur) (nSelsW := nSelsW)
                  hcwFit hnsEq
                have hcSucc := bv32_succ_of_lt_u32 (hncNat ▸ hcLt)
                fsteps_straight
                exact ihI nm' (pCur + (2 : Val i64) + BitVec.setWidth 64 nSelsW) (c + 1#32)
                  (by rw [hcSucc]; exact nat_lt_sub_succ hcLt)
                  ⟨by rw [hpNext]; exact (dtCtorsAt_pos_le hcrestAt).1,
                    by rw [hcSucc]; exact hcLt, by rw [hpNext, hcSucc]; exact hcrestAt, hnm'Ok⟩)
              (fun J1 hJ1 => by
                fguard_split _ _
                · refine wp_join1_same (t1 := i64)
                    (fun nm' => DtNextMaskOk in0 dtWordOff ph.n_dt.toNat dts inhabMask nm')
                    (fun _ nm' h => by fsteps_straight; exact hJ1 nm' h)
                    (fun J2 hJ2 => by
                      fsteps_straight
                      refine wp_call_ctorInhab hCtorInhab hpfm hfit hsymOk rfl rfl ⟨dts, hdt⟩
                        hcsLt hhm.elim fun rIn hrIn01 hrInOk => ?_
                      fguard_split hrInNe _
                      · have hcwInhab : RawDtCtorInhab in0 dtWordOff ph.n_dt.toNat cw.ctorSym.toNat
                          inhabMask := hctorNat ▸ hrInOk (hrIn01.resolve_left hrInNe)
                        fsteps_straight
                        refine hJ2 (nm ||| (1#64 <<< (rd.toNat % 64))) fun i hi hbit => ?_
                        rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hrdLt hdtsLe64)] at hbit
                        rcases (bv64_bit_or_shl nm (Nat.lt_of_lt_of_le hi hdtsLe64)).mp hbit with
                          hprev | heq
                        · exact hnmOk i hi hprev
                        · right; subst heq
                          exact ⟨cw, Array.mem_toList_iff.mpr (Array.getElem_mem hcLt), hcwInhab⟩
                      · fsteps_straight; exact hJ2 nm hnmOk)
                · fsteps_straight; exact hJ1 nm hnmOk)
          · have hcGe : dw.ctors.size ≤ c.toNat := by
              change nCtorsW.toNat ≤ c.toNat at hcgeB; rwa [hncNat] at hcgeB
            have hdropNil : dw.ctors.toList.drop c.toNat = [] :=
              List.drop_eq_nil_iff.mpr (by rw [Array.length_toList]; exact hcGe)
            rw [hdropNil] at hcremAt
            have hpMid : pCur.toNat = mid := hcremAt.1.symm
            have hrpLtMid : rpos.toNat < mid :=
              Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos 1))
                (dtCtorsAt_pos_le hctAt).1
            have hmidLe : mid ≤ ph.n_dt.toNat := (dtDeclsAt_pos_le hrestAt).1
            have hrdSucc := bv64_succ_of_lt64 hrdLt hdtsLe64
            fsteps_straight
            exact ihR nm pCur (rd + 1#64) (by rw [hpMid]; exact nat_sub_lt_of_lt hrpLtMid hmidLe)
              ⟨by rw [hpMid]; exact hmidLe, by rw [hrdSucc]; exact hrdLt,
                by rw [hpMid, hrdSucc]; exact hrestAt, hnmOk⟩
        · have hrSucc := bv64_succ_of_lt64 hrLt hdtsLe64
          have hms := dt_masks_step hmaskR hmasksOk hnextOk
          fsteps_straight
          exact ihD nextMask (round + 1#64) (by rw [hrSucc]; exact nat_lt_sub_succ hrLt)
            ⟨by rw [hrSucc]; exact hrLt,
              (fun r => if r = round.toNat + 1 then nextMask else masks r),
              by rw [hms.1, hmask0], by rw [hrSucc]; exact hms.2.1,
              by rw [hrSucc]; exact hms.2.2⟩
      · have hrGe : dts.size ≤ round.toNat := by rwa [hdtsSz]
        have hrEq : round.toNat = dts.size := Nat.le_antisymm hrLe hrGe
        have hmaskEnd : masks dts.size = inhabMask := hrEq ▸ hmaskR
        have mkFinal : (∀ i < dts.size, ((inhabMask >>> i) &&& 1#64) = 1#64) → Q (1#64, ()) m :=
          fun hall => hhQ.elim 1#64 (Or.inr rfl) fun _ =>
            ⟨dts, hdec, hdtsLe64, hallSortsDecl, hallDeclsOk, masks, hmask0,
              fun r hr => hmasksOk r (hrEq.symm ▸ hr), fun i hi => hmaskEnd ▸ hall i hi⟩
        fguard_split hzeroEq _
        · have hnd0 : dts.size = 0 := by rw [hdtsSz, hzeroEq]; rfl
          fsteps_straight; exact mkFinal fun i hi => absurd (hnd0 ▸ hi) (Nat.not_lt_zero _)
        · fguard_split h64Eq hne64Bv
          · have hnd64 : dts.size = 64 := by rw [hdtsSz, h64Eq]; rfl
            refine wp_join1_same (t1 := i64) (fun r => Q (r, ()) m)
              (fun _ _ hq => by fsteps_straight; exact hq)
              (fun JT hJT => by
                fguard_split hall _
                · fsteps_straight
                  exact hJT 1#64
                    (mkFinal fun i hi => by rw [hall]; exact bv64_bit_allOnes (hnd64 ▸ hi))
                · fsteps_straight; exact hJT 0#64 herr0)
          · have hne64 : dts.size ≠ 64 := fun h =>
              hne64Bv (BitVec.eq_of_toNat_eq (by rw [← hdtsSz, h]; rfl))
            have hlt64 : dts.size < 64 := Nat.lt_of_le_of_ne hdtsLe64 hne64
            refine wp_join1_same (t1 := i64) (fun r => Q (r, ()) m)
              (fun _ _ hq => by fsteps_straight; exact hq)
              (fun JT hJT => by
                fguard_split hmaskB _
                · have hmaskEq : inhabMask = (1#64 <<< dts.size) - 1#64 := by
                    rw [Nat.mod_eq_of_lt (hdtsSz ▸ hlt64), ← hdtsSz] at hmaskB; exact hmaskB
                  fsteps_straight
                  exact hJT 1#64
                    (mkFinal fun i hi => by rw [hmaskEq]; exact bv64_bit_mask_lt hlt64 hi)
                · fsteps_straight; exact hJT 0#64 herr0)

/-! ## 4. Pure Soundness Bridge: `RawDtTableOk → dtDeclsWfWithTablesB = true` (`S4-04`) -/

/-- Extended `SmtSort` packing matching `cpc_sort_pack` (includes `Real` and `DT`). -/
@[expose] public def extSortPack : SmtSort → BitVec 64
  | .bool => 0#64
  | .int => 0x0000000100000000#64
  | .real => 0x0000000200000000#64
  | .bv w => (3#64 <<< 32) ||| BitVec.ofNat 64 w
  | .usort u => (5#64 <<< 32) ||| BitVec.ofNat 64 u
  | .dt d => (9#64 <<< 32) ||| BitVec.ofNat 64 d
  | _ => 0xFFFFFFFFFFFFFFFF#64

/-- Predicate that a decoded `SmtSort` lies in the extended Pass-1 sort fragment (`Bool`, `Int`,
`Real`, `BV`, `USort`, `DT` with 32-bit parameters). -/
@[expose] public def ExtSortOk : SmtSort → Prop
  | .bool | .int | .real => True
  | .bv w => w < 2 ^ 32
  | .usort u => u < 2 ^ 32
  | .dt d => d < 2 ^ 32
  | _ => False

/-- Pure byte-to-decoded-table match premise for `dtDeclsWfWithTablesB_of_rawDtTableOk`. -/
@[expose] public def DtTablesMatch (in0 : List UInt8) (sorts : Array SmtSort)
    (syms : Array (SymKind × FunSig)) : Prop :=
  let ph := (probHdrAt in0).toWire
  sorts.size = ph.nSorts.toNat ∧
  syms.size = ph.nSyms.toNat ∧
  (∀ s (hs : s < sorts.size),
    let sp := rawSortPack in0 in0 ph.nSorts.toNat s
    let sr := sortRecAt in0 (64 + 16 * s)
    ((sp >>> 32) = 4#64 ∧
      ∃ (ha : sr.a.toNat < s) (hb : sr.b.toNat < s),
        sorts[s]'hs =
          .array (sorts[sr.a.toNat]'(Nat.lt_trans ha hs))
            (sorts[sr.b.toNat]'(Nat.lt_trans hb hs))) ∨
    ((sp >>> 32) ≠ 4#64 ∧
      sp = extSortPack (sorts[s]'hs) ∧ ExtSortOk (sorts[s]'hs))) ∧
  (∀ y (hy : y < syms.size),
    let yr := symRecAt in0 (64 + 16 * (ph.nSorts.toNat + y))
    let (sk, fsig) := syms[y]'hy
    ((yr.kind_arity &&& 0xFF#32) = 2#32 → sk = .ctorSym) ∧
    ((yr.kind_arity &&& 0xFF#32) = 3#32 → sk = .selSym) ∧
    fsig.args.length = (yr.kind_arity >>> 8).toNat ∧
    (∃ hrs : yr.ret_sort.toNat < sorts.size, fsig.ret = sorts[yr.ret_sort.toNat]'hrs) ∧
    (∀ j (hj : j < fsig.args.length),
      ∃ has : u32AtBytes in0 (ph.layout.poolOff / 4 + yr.arg_pool_off.toNat + j) < sorts.size,
        fsig.args[j]'hj =
          sorts[u32AtBytes in0 (ph.layout.poolOff / 4 + yr.arg_pool_off.toNat + j)]'has))

private theorem bv64_tag_or_hi {t : BitVec 64} {a : Nat} (ht : t.toNat < 2 ^ 32) (ha : a < 2 ^ 32) :
    (((t <<< 32) ||| BitVec.ofNat 64 a) >>> 32) = t := by
  apply BitVec.eq_of_getElem_eq
  intro b hb64
  rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem]
  by_cases hb : b < 32
  · rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    have ha0 : (BitVec.ofNat 64 a).getLsbD (32 + b) = false := by
      rw [BitVec.getLsbD_ofNat,
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (Nat.succ_pos 1)
          (Nat.le_add_right 32 b))), Bool.and_false]
    simp only [Nat.add_lt_add_left hb 32, Nat.not_lt_of_ge (Nat.le_add_right 32 b),
      Nat.add_sub_cancel_left, ha0, decide_true, decide_false, Bool.not_false, Bool.true_and,
      Bool.or_false]
  · have ht0 : t.getLsbD b = false := by
      rw [BitVec.getLsbD]
      exact Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le ht (Nat.pow_le_pow_right (Nat.succ_pos 1) (Nat.le_of_not_lt hb)))
    rw [ht0, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_of_ge _ _ (Nat.add_le_add_left (Nat.le_of_not_lt hb) 32)]

private theorem bv64_tag_or_lo {t : BitVec 64} {a : Nat} (ha : a < 2 ^ 32) :
    (BitVec.setWidth 32 ((t <<< 32) ||| BitVec.ofNat 64 a)).toNat = a := by
  have heq : BitVec.setWidth 32 ((t <<< 32) ||| BitVec.ofNat 64 a) = BitVec.ofNat 32 a := by
    apply BitVec.eq_of_getElem_eq
    intro b hb
    rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
    simp only [hb, Nat.lt_trans hb (by decide : 32 < 64), decide_true, Bool.true_and,
      Bool.not_true, Bool.false_and, Bool.false_or]
  rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]

private def extSortUnpack (v : BitVec 64) : SmtSort :=
  let hi := v >>> 32
  let lo := (BitVec.setWidth 32 v).toNat
  if hi = 0#64 then .bool else if hi = 1#64 then .int else if hi = 2#64 then .real
  else if hi = 3#64 then .bv lo else if hi = 5#64 then .usort lo else .dt lo

private theorem extSortUnpack_pack {s : SmtSort} (hs : ExtSortOk s) :
    extSortUnpack (extSortPack s) = s := by
  cases s with
  | bool | int | real => rfl
  | bv w =>
    change extSortUnpack ((3#64 <<< 32) ||| BitVec.ofNat 64 w) = .bv w
    dsimp only [extSortUnpack]; rw [bv64_tag_or_hi (by decide) hs, bv64_tag_or_lo hs]; rfl
  | usort u =>
    change extSortUnpack ((5#64 <<< 32) ||| BitVec.ofNat 64 u) = .usort u
    dsimp only [extSortUnpack]; rw [bv64_tag_or_hi (by decide) hs, bv64_tag_or_lo hs]; rfl
  | dt d =>
    change extSortUnpack ((9#64 <<< 32) ||| BitVec.ofNat 64 d) = .dt d
    dsimp only [extSortUnpack]; rw [bv64_tag_or_hi (by decide) hs, bv64_tag_or_lo hs]; rfl
  | _ => exact False.elim hs

public theorem extSortPack_inj {s1 s2 : SmtSort}
    (h1 : ExtSortOk s1) (h2 : ExtSortOk s2) (heq : extSortPack s1 = extSortPack s2) : s1 = s2 := by
  rw [← extSortUnpack_pack h1, ← extSortUnpack_pack h2, heq]

private theorem extSortPack_dt_of_hi {s : SmtSort} (hs : ExtSortOk s)
    (hhi : (extSortPack s >>> 32) = 9#64) :
    s = .dt (BitVec.setWidth 32 (extSortPack s)).toNat := by
  conv => lhs; rw [← extSortUnpack_pack hs]; dsimp only [extSortUnpack]; rw [hhi]
  rfl
private theorem smtSort_beq_self (s : SmtSort) : (s == s) = true := beq_iff_eq.mpr rfl
private theorem nodup_of_getElem_inj {α : Type} {xs : List α}
    (hinj : ∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length),
      xs[i]'hi = xs[j]'hj → i = j) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    rw [List.nodup_cons]
    refine ⟨fun hmem => ?_, ih fun i j hi hj heq => ?_⟩
    · rcases List.getElem_of_mem hmem with ⟨k, hk, hget⟩
      exact Nat.noConfusion
        (hinj 0 (k + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hk) hget.symm)
    · exact Nat.succ.inj (hinj (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) heq)
private theorem natListNodupB_of_nodup {xs : List Nat} (h : xs.Nodup) :
    natListNodupB xs = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.nodup_cons] at h; dsimp only [natListNodupB]
    rw [Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨Bool.eq_false_iff.mpr fun hc => h.1 (List.contains_iff_mem.mp hc), ih h.2⟩
private theorem nodup_of_count_eq_one {xs : List Nat}
    (h : ∀ x ∈ xs, xs.count x = 1) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    rw [List.nodup_cons]
    have ha : (a :: rest).count a = 1 := h a (List.mem_cons_self ..)
    rw [List.count_cons_self] at ha; have ha0 : rest.count a = 0 := Nat.succ.inj ha
    refine ⟨fun hmem => Nat.ne_of_gt (List.count_pos_iff.mpr hmem) ha0, ih fun x hx => ?_⟩
    have hx1 : (a :: rest).count x = 1 := h x (List.mem_cons_of_mem a hx)
    have hne : x ≠ a := fun heq => Nat.ne_of_gt (List.count_pos_iff.mpr (heq ▸ hx)) ha0
    have hbeq : (a == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm hne)
    rw [List.count_cons, hbeq] at hx1
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hx1; exact hx1
private theorem rawDtFindDeclIdx_go_sound {in0 : List UInt8} {wantDtId : Nat}
    {ph : ProbHeader} {i : Nat} {ds : List DtDeclWire} {res : BitVec 64}
    (hgo : rawDtFindDeclIdx.go in0 wantDtId ph i ds = res)
    (hne : res ≠ 0xFFFFFFFFFFFFFFFF#64) (hi : i + ds.length < 2 ^ 64) :
    ∃ (k : Nat) (hk : k < ds.length),
      res = BitVec.ofNat 64 (i + k) ∧ (ds[k]'hk).sortId.toNat < ph.nSorts.toNat ∧
      let sp := rawSortPack in0 in0 ph.nSorts.toNat (ds[k]'hk).sortId.toNat
      (sp >>> 32) = 9#64 ∧ (BitVec.setWidth 32 sp).toNat = wantDtId := by
  induction ds generalizing i with
  | nil => exact absurd hgo.symm hne
  | cons dw rest ih =>
    have hi' : i + 1 + rest.length < 2 ^ 64 := by
      rw [List.length_cons, Nat.add_comm rest.length 1, ← Nat.add_assoc] at hi; exact hi
    rw [rawDtFindDeclIdx_go_cons] at hgo
    by_cases hsid : dw.sortId.toNat < ph.nSorts.toNat
    · simp only [hsid, ↓reduceIte] at hgo
      by_cases hmatch : (rawSortPack in0 in0 ph.nSorts.toNat dw.sortId.toNat >>> 32) = 9#64 ∧
          (BitVec.setWidth 32 (rawSortPack in0 in0 ph.nSorts.toNat dw.sortId.toNat)).toNat =
            wantDtId
      · simp only [hmatch.1, hmatch.2, and_self, ↓reduceIte] at hgo
        exact ⟨0, Nat.zero_lt_succ _, hgo.symm, hsid, hmatch.1, hmatch.2⟩
      · simp only [hmatch, ↓reduceIte] at hgo
        rcases ih hgo hi' with ⟨k, hk, hres, hs, htag, hid⟩
        exact ⟨k + 1, Nat.succ_lt_succ hk, by rw [hres, Nat.add_assoc, Nat.add_comm 1 k],
          hs, htag, hid⟩
    · simp only [hsid, ↓reduceIte] at hgo
      rcases ih hgo hi' with ⟨k, hk, hres, hs, htag, hid⟩
      exact ⟨k + 1, Nat.succ_lt_succ hk, by rw [hres, Nat.add_assoc, Nat.add_comm 1 k],
        hs, htag, hid⟩

private theorem nat_sub_succ_lt {r n : Nat} (h : r + 1 ≤ n) : n - (r + 1) < n :=
  Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.succ_pos r) h) (Nat.succ_pos r)
private theorem nat_sub_eq_succ {r n : Nat} (h : r + 1 ≤ n) : n - r = (n - (r + 1)) + 1 := by
  rw [Nat.sub_add_eq, Nat.sub_add_cancel (Nat.sub_pos_of_lt h)]
private theorem nat_sub_add_succ {r n j : Nat} (h : r + 1 ≤ n) :
    n - r + j = n - (r + 1) + (j + 1) := by
  rw [nat_sub_eq_succ h, Nat.add_right_comm, Nat.add_assoc]
private theorem nat_add_sub_lt {rem j n : Nat} (hrem : rem ≤ n) (hj : j < rem) :
    n - rem + j < n :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) (Nat.le_of_eq (Nat.sub_add_cancel hrem))

private def DtCtorArgsOk (in0 : List UInt8) (sorts : Array SmtSort)
    (cw : DtCtorWire) (args : List SmtSort) : Prop :=
  let ph := (probHdrAt in0).toWire
  let yr := symRecAt in0 (64 + 16 * (ph.nSorts.toNat + cw.ctorSym.toNat))
  args.length = cw.selSyms.size ∧
  ∀ a (ha : a < args.length),
    ∃ has : u32AtBytes in0 (ph.layout.poolOff / 4 + yr.arg_pool_off.toNat + a) < sorts.size,
      args[a]'ha =
        sorts[u32AtBytes in0 (ph.layout.poolOff / 4 + yr.arg_pool_off.toNat + a)]'has

private def DtSpecEntryOk (in0 : List UInt8) (sorts : Array SmtSort)
    (dw : DtDeclWire) (sp : Nat × List (List SmtSort)) : Prop :=
  sp.1 = (BitVec.setWidth 32 (rawSortPack in0 in0 (probHdrAt in0).toWire.nSorts.toNat
    dw.sortId.toNat)).toNat ∧
  ∃ hclen : sp.2.length = dw.ctors.size,
  ∀ c (hc : c < dw.ctors.size),
    DtCtorArgsOk in0 sorts (dw.ctors[c]'hc) (sp.2[c]'(hclen.symm ▸ hc))

private theorem validateDtCtorWire_of_rawDtCtorOk {in0 : List UInt8}
    {sorts : Array SmtSort} {syms : Array (SymKind × FunSig)}
    {dw : DtDeclWire} {dtId : Nat} {cw : DtCtorWire}
    (hmatch : DtTablesMatch in0 sorts syms)
    (hdwSid : dw.sortId.toNat < sorts.size)
    (hdwSort : sorts[dw.sortId.toNat]'hdwSid = .dt dtId)
    (hcw : RawDtCtorOk in0 ((probHdrAt in0).toWire.layout.dtOff / 4)
      (probHdrAt in0).toWire.nDt.toNat dtId cw) :
    ∃ args : List SmtSort,
      validateDtCtorWire? sorts syms dw.sortId dtId cw = some args ∧
      DtCtorArgsOk in0 sorts cw args := by
  rcases hmatch with ⟨hssz, hysz, hsM, hyM⟩
  rcases hcw with ⟨hcsLt, _, hck, hcar, hcretSp, hsels⟩
  have hcsLt' : cw.ctorSym.toNat < syms.size := hysz.symm ▸ hcsLt
  have hy := hyM cw.ctorSym.toNat hcsLt'; dsimp only at hy
  rcases hcsPair : syms[cw.ctorSym.toNat]'hcsLt' with ⟨kind, fsig⟩; rw [hcsPair] at hy
  rcases hy with ⟨hctorK, _, hargsLen, ⟨hretLt, hretEq⟩, hargsAt⟩
  have hkindEq : kind = .ctorSym := hctorK hck
  have hnonArr : ∀ s (hs : s < sorts.size),
      (rawSortPack in0 in0 (probHdrAt in0).toWire.nSorts.toNat s >>> 32) ≠ 4#64 →
      rawSortPack in0 in0 (probHdrAt in0).toWire.nSorts.toNat s = extSortPack (sorts[s]'hs) ∧
        ExtSortOk (sorts[s]'hs) := fun s hs hne =>
    (hsM s hs).elim (fun h => absurd h.1 hne) (fun h => h.2)
  have hdtIdLt : dtId < 2 ^ 32 := by
    rcases hsM dw.sortId.toNat hdwSid with ⟨_, _, _, harr⟩ | ⟨_, _, h2⟩
    · rw [hdwSort] at harr; cases harr
    · rw [hdwSort] at h2; exact h2
  have hdtSpHi : (((9#64 <<< 32) ||| BitVec.ofNat 64 dtId) >>> 32) = 9#64 :=
    bv64_tag_or_hi (by decide) hdtIdLt
  have hretDt : fsig.ret = .dt dtId := by
    rcases hnonArr _ hretLt (by rw [hcretSp, hdtSpHi]; decide) with ⟨h1, h2⟩
    rw [hcretSp] at h1; rw [hretEq]; exact extSortPack_inj h2 hdtIdLt h1.symm
  have hlenEq : fsig.args.length = cw.selSyms.size := hargsLen.trans hcar
  have hcheckSels : ∀ (k : Nat) (hk : k ≤ cw.selSyms.size),
      validateDtCtorWire?.checkSels syms dtId (cw.selSyms.toList.drop k) (fsig.args.drop k) =
        true := by
    intro k hk; induction hrem : cw.selSyms.size - k generalizing k with
    | zero =>
      have heq : cw.selSyms.size = k := Nat.le_antisymm (Nat.sub_eq_zero_iff_le.mp hrem) hk
      rw [List.drop_eq_nil_iff.mpr (by rw [Array.length_toList, heq]; exact Nat.le_refl _),
        List.drop_eq_nil_iff.mpr (by rw [hlenEq, heq]; exact Nat.le_refl _)]; rfl
    | succ r ih =>
      have hkLt : k < cw.selSyms.size := Nat.sub_pos_iff_lt.mp (hrem ▸ Nat.succ_pos r)
      have hkLtA : k < fsig.args.length := hlenEq.symm ▸ hkLt
      rw [List.drop_eq_getElem_cons (Array.length_toList.symm ▸ hkLt),
        List.drop_eq_getElem_cons hkLtA]
      dsimp only [validateDtCtorWire?.checkSels]
      rcases hsels k hkLt with ⟨hssLt, _, hsk, hsar, hsargSp, hsretSp⟩
      have hssLt' : (cw.selSyms[k]'hkLt).toNat < syms.size := hysz.symm ▸ hssLt
      have hys := hyM _ hssLt'; dsimp only at hys
      rcases hselPair : syms[(cw.selSyms[k]'hkLt).toNat]'hssLt' with ⟨selKind, selSig⟩
      rw [hselPair] at hys
      rcases hys with ⟨_, hselK, hsargsLen, ⟨hsretLt, hsretEq⟩, hsargsAt⟩
      have hsKindEq : selKind = .selSym := hselK hsk
      have hsLen1 : selSig.args.length = 1 := hsargsLen.trans hsar
      have h0Lt : 0 < selSig.args.length := hsLen1.symm ▸ Nat.zero_lt_one
      rcases hsargsAt 0 h0Lt with ⟨hsargLt, hsargEq⟩
      have hsargDt : selSig.args[0]'h0Lt = .dt dtId := by
        simp only [Nat.add_zero] at hsargSp hsargEq hsargLt
        rcases hnonArr _ hsargLt (by rw [hsargSp, hdtSpHi]; decide) with ⟨h1, h2⟩
        rw [hsargSp] at h1; rw [hsargEq]; exact extSortPack_inj h2 hdtIdLt h1.symm
      have hsargsList : selSig.args = [.dt dtId] := by
        cases hxs : selSig.args with
        | nil => rw [hxs] at hsLen1; cases hsLen1
        | cons a rest =>
          cases rest with
          | nil =>
            have h0 : selSig.args[0]'h0Lt = a := by simp only [hxs, List.getElem_cons_zero]
            rw [← h0, hsargDt]
          | cons _ _ => rw [hxs] at hsLen1; exact Nat.noConfusion (Nat.succ.inj hsLen1)
      rcases hargsAt k hkLtA with ⟨hcaLt, hcaEq⟩
      have hsretEqArg : selSig.ret = fsig.args[k]'hkLtA := by
        rw [hsretEq, hcaEq]
        by_cases h4 :
            (rawSortPack in0 in0 (probHdrAt in0).toWire.nSorts.toNat
              (symRecAt in0 (64 + 16 * ((probHdrAt in0).toWire.nSorts.toNat +
                (cw.selSyms[k]'hkLt).toNat))).ret_sort.toNat >>> 32) = 4#64
        · have hsidEq := hsretSp.2 h4; simp only [hsidEq]
        · rcases hnonArr _ hsretLt h4 with ⟨h1, h2⟩
          rcases hnonArr _ hcaLt (by rwa [← hsretSp.1]) with ⟨h3, h4'⟩
          rw [hsretSp.1, h3] at h1; exact extSortPack_inj h2 h4' h1.symm
      have hgetSel : syms[(cw.selSyms.toList[k]'(Array.length_toList.symm ▸ hkLt)).toNat]? =
          some (selKind, selSig) := by
        change syms[(cw.selSyms[k]'hkLt).toNat]? = _
        rw [Array.getElem?_eq_getElem hssLt']; exact congrArg some hselPair
      rw [hgetSel]; dsimp only
      have htail := ih (k + 1) hkLt (by rw [Nat.sub_add_eq, hrem]; rfl)
      have hb1 : (selKind == .selSym) = true := by rw [hsKindEq]; rfl
      have hb2 : (selSig.args == [.dt dtId]) = true := by
        rw [hsargsList]; change ((SmtSort.dt dtId == SmtSort.dt dtId) && true) = true
        rw [smtSort_beq_self]; rfl
      have hb3 : (selSig.ret == fsig.args[k]'hkLtA) = true := by
        rw [hsretEqArg]; exact smtSort_beq_self _
      rw [hb1, hb2, hb3, htail]; rfl
  refine ⟨fsig.args, ?_, hlenEq, hargsAt⟩
  dsimp only [validateDtCtorWire?]
  rw [Array.getElem?_eq_getElem hcsLt', hcsPair, Array.getElem?_eq_getElem hdwSid, hdwSort]
  dsimp only [bind, Option.bind]
  have hchk0 := hcheckSels 0 (Nat.zero_le _); simp only [List.drop_zero] at hchk0
  have hb1 : (kind != .ctorSym) = false := by rw [hkindEq]; rfl
  have hb2 : (SmtSort.dt dtId != SmtSort.dt dtId) = false := by
    change (!(SmtSort.dt dtId == SmtSort.dt dtId)) = false; rw [smtSort_beq_self]; rfl
  have hb3 : (fsig.ret != SmtSort.dt dtId) = false := by rw [hretDt]; exact hb2
  have hb4 : (fsig.args.length != cw.selSyms.size) = false := by
    rw [hlenEq]; exact bne_self_eq_false _
  rw [hb1, hb2, hb3, hb4]; simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, hchk0]

private theorem extractValidatedDtWires_of_rawDt {in0 : List UInt8}
    {sorts : Array SmtSort} {syms : Array (SymKind × FunSig)} {dts : Array DtDeclWire}
    (hmatch : DtTablesMatch in0 sorts syms)
    (hallDecls : ∀ i (hi : i < dts.size),
      DtDeclOkAt in0 ((probHdrAt in0).toWire.layout.dtOff / 4)
        (probHdrAt in0).toWire.nDt.toNat i (dts[i]'hi)) :
    ∃ specs : List (Nat × List (List SmtSort)),
      extractValidatedDtWires? sorts syms dts.toList = some specs ∧
      ∃ hlen : specs.length = dts.size,
      ∀ i (hi : i < dts.size), DtSpecEntryOk in0 sorts (dts[i]'hi) (specs[i]'(hlen.symm ▸ hi)) := by
  have hssz := hmatch.1; have hsM := hmatch.2.2.1
  let declDtId (i : Nat) (hi : i < dts.size) : Nat :=
    (BitVec.setWidth 32 (rawSortPack in0 in0 (probHdrAt in0).toWire.nSorts.toNat
      (dts[i]'hi).sortId.toNat)).toNat
  have hdeclSort : ∀ i (hi : i < dts.size),
      ∃ hsid : (dts[i]'hi).sortId.toNat < sorts.size,
        sorts[(dts[i]'hi).sortId.toNat]'hsid = .dt (declDtId i hi) := by
    intro i hi; rcases hallDecls i hi with ⟨_, hsid, htag, _, _⟩
    have hsid' : (dts[i]'hi).sortId.toNat < sorts.size := hssz.symm ▸ hsid
    refine ⟨hsid', ?_⟩
    have hm : rawSortPack in0 in0 (probHdrAt in0).toWire.nSorts.toNat (dts[i]'hi).sortId.toNat =
        extSortPack (sorts[(dts[i]'hi).sortId.toNat]'hsid') ∧
        ExtSortOk (sorts[(dts[i]'hi).sortId.toNat]'hsid') := by
      rcases hsM _ hsid' with ⟨h4, _⟩ | ⟨_, h1, h2⟩
      · rw [htag] at h4; exact absurd h4 (by decide)
      · exact ⟨h1, h2⟩
    have hdt := extSortPack_dt_of_hi hm.2 (by rw [← hm.1]; exact htag)
    rwa [← hm.1] at hdt
  have hextract : ∀ (rem : Nat) (hrem : rem ≤ dts.size),
      let k := dts.size - rem
      ∃ specs : List (Nat × List (List SmtSort)),
        extractValidatedDtWires? sorts syms (dts.toList.drop k) = some specs ∧
        ∃ hlen : specs.length = rem,
        ∀ j (hj : j < rem),
          DtSpecEntryOk in0 sorts (dts[k + j]'(nat_add_sub_lt hrem hj))
            (specs[j]'(hlen.symm ▸ hj)) := by
    intro rem; induction rem with
    | zero =>
      intro _; dsimp only
      rw [List.drop_eq_nil_iff.mpr (by rw [Nat.sub_zero, Array.length_toList]; exact Nat.le_refl _)]
      exact ⟨[], rfl, rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ r ih =>
      intro hrem; dsimp only
      let k := dts.size - (r + 1)
      have hkLt : k < dts.size := nat_sub_succ_lt hrem
      have hkNext : dts.size - r = k + 1 := nat_sub_eq_succ hrem
      have hdrop : dts.toList.drop (dts.size - (r + 1)) =
          (dts[k]'hkLt) :: dts.toList.drop (k + 1) :=
        List.drop_eq_getElem_cons (Array.length_toList.symm ▸ hkLt)
      rw [hdrop]
      let dw := dts[k]'hkLt
      rcases hallDecls k hkLt with ⟨hposC, hsid, htag, hfind, hctorsOk⟩
      rcases hdeclSort k hkLt with ⟨hsid', hsortEq⟩
      have hmapC : ∀ (rc : Nat) (hrc : rc ≤ dw.ctors.size),
          let c := dw.ctors.size - rc
          ∃ argLists : List (List SmtSort),
            (dw.ctors.toList.drop c).mapM (validateDtCtorWire? sorts syms dw.sortId (declDtId k
              hkLt)) = some argLists ∧
            ∃ hlen : argLists.length = rc,
            ∀ j (hj : j < rc),
              DtCtorArgsOk in0 sorts (dw.ctors[c + j]'(nat_add_sub_lt hrc hj))
                (argLists[j]'(hlen.symm ▸ hj)) := by
        intro rc; induction rc with
        | zero =>
          intro _; dsimp only
          rw [List.drop_eq_nil_iff.mpr
            (by rw [Nat.sub_zero, Array.length_toList]; exact Nat.le_refl _)]
          exact ⟨[], rfl, rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
        | succ rc' ihc =>
          intro hrc; dsimp only
          let c := dw.ctors.size - (rc' + 1)
          have hcLt : c < dw.ctors.size := nat_sub_succ_lt hrc
          have hcNext : dw.ctors.size - rc' = c + 1 := nat_sub_eq_succ hrc
          have hdropC : dw.ctors.toList.drop (dw.ctors.size - (rc' + 1)) =
              (dw.ctors[c]'hcLt) :: dw.ctors.toList.drop (c + 1) :=
            List.drop_eq_getElem_cons (Array.length_toList.symm ▸ hcLt)
          rw [hdropC, List.mapM_cons]
          rcases validateDtCtorWire_of_rawDtCtorOk hmatch hsid' hsortEq
            (hctorsOk (dw.ctors[c]'hcLt) (Array.mem_toList_iff.mpr (Array.getElem_mem hcLt)))
            with ⟨args, hval, hargsOk⟩
          rcases ihc (Nat.le_of_succ_le hrc) with ⟨restA, hmapRest, hrestLen, hrestAt⟩
          have hmapRest' : (dw.ctors.toList.drop (c + 1)).mapM
              (validateDtCtorWire? sorts syms dw.sortId (declDtId k hkLt)) = some restA :=
            hcNext ▸ hmapRest
          refine ⟨args :: restA, by dsimp only [dw] at hval hmapRest' ⊢; rw [hval, hmapRest']; rfl,
            congrArg Nat.succ hrestLen, fun j hj => ?_⟩
          cases j with
          | zero => simp only [Nat.add_zero, List.getElem_cons_zero]; exact hargsOk
          | succ j' =>
            have h1 := hrestAt j' (Nat.lt_of_succ_lt_succ hj)
            simp only [nat_sub_add_succ hrc] at h1; simp only [List.getElem_cons_succ]; exact h1
      rcases hmapC dw.ctors.size (Nat.le_refl _) with ⟨ctorArgLists, hmapAll, hcalLen, hcalAt⟩
      simp only [Nat.sub_self, List.drop_zero, Nat.zero_add] at hmapAll hcalAt
      rcases ih (Nat.le_of_succ_le hrem) with ⟨tailSpecs, htailDec, htailLen, htailAt⟩
      have htailDec' : extractValidatedDtWires? sorts syms (dts.toList.drop (k + 1)) =
        some tailSpecs := hkNext ▸ htailDec
      have hneEmpty : (dts[k]'hkLt).ctors.isEmpty = false := by
        simp only [Array.isEmpty, Nat.ne_of_gt hposC]; rfl
      refine ⟨(declDtId k hkLt, ctorArgLists) :: tailSpecs, ?_, congrArg Nat.succ htailLen,
        fun j hj => ?_⟩
      · dsimp only [extractValidatedDtWires?]
        rw [ite_eq_right (by rw [hneEmpty]; decide), Array.getElem?_eq_getElem hsid', hsortEq]
        dsimp only [bind, Bind.bind, Option.bind]
        rw [hmapAll]; dsimp only [bind, Bind.bind, Option.bind]; rw [htailDec']
      · cases j with
        | zero =>
          simp only [Nat.add_zero, List.getElem_cons_zero]
          exact ⟨rfl, hcalLen, fun c hc => hcalAt c hc⟩
        | succ j' =>
          have h1 := htailAt j' (Nat.lt_of_succ_lt_succ hj)
          simp only [nat_sub_add_succ hrem] at h1
          simp only [List.getElem_cons_succ]; exact h1
  rcases hextract dts.size (Nat.le_refl _) with ⟨specs, hspecsDec, hspecsLen, hspecsAt⟩
  simp only [Nat.sub_self, List.drop_zero, Nat.zero_add] at hspecsDec hspecsAt
  exact ⟨specs, hspecsDec, hspecsLen, hspecsAt⟩

/-- Pure soundness bridge: `RawDtTableOk in0` + `DtTablesMatch in0 sorts syms` implies
`Wire.dtDeclsWfWithTablesB sorts syms (rawDtWords ...) = true` (SMT-LIB 2.6 §4.2.3, `S4-04`). -/
public theorem dtDeclsWfWithTablesB_of_rawDtTableOk {in0 : List UInt8}
    {sorts : Array SmtSort} {syms : Array (SymKind × FunSig)}
    (hmatch : DtTablesMatch in0 sorts syms)
    (hdtOk : RawDtTableOk in0) :
    dtDeclsWfWithTablesB sorts syms
      (rawDtWords in0 ((probHdrAt in0).toWire.layout.dtOff / 4)
        (probHdrAt in0).toWire.nDt.toNat) = true := by
  rcases hdtOk with ⟨dts, hdec, hdtsLe64, hallSorts, hallDecls, masks, hmask0, hmasksStep,
    hmasksEnd⟩
  have hssz := hmatch.1; have hsM := hmatch.2.2.1
  let dtWordOff := (probHdrAt in0).toWire.layout.dtOff / 4
  let nDt := (probHdrAt in0).toWire.nDt.toNat
  let declDtId (i : Nat) (hi : i < dts.size) : Nat :=
    (BitVec.setWidth 32 (rawSortPack in0 in0 (probHdrAt in0).toWire.nSorts.toNat
      (dts[i]'hi).sortId.toNat)).toNat
  have hdtsLt64 : dts.size < 2 ^ 64 := Nat.lt_of_le_of_lt hdtsLe64 (by decide)
  rcases extractValidatedDtWires_of_rawDt hmatch hallDecls with ⟨specs, hspecsDec, hspecsLen,
    hspecsAt⟩
  dsimp only [dtDeclsWfWithTablesB]; rw [hdec]; dsimp only; rw [hspecsDec]; dsimp only
  let declaredDts := specs.map Prod.fst
  have hdeclLen : declaredDts.length = dts.size := (List.length_map _).trans hspecsLen
  have hdeclGet : ∀ i (hi : i < dts.size), declaredDts[i]'(hdeclLen.symm ▸ hi) = declDtId i hi :=
    fun i hi => by simp only [declaredDts, List.getElem_map]; exact (hspecsAt i hi).1
  -- (1) `allDtSortsDeclared = true`
  have hallDtDeclared :
      (sorts.toList.all fun s => match s with | .dt d => declaredDts.contains d | _ => true) =
        true := by
    rw [List.all_eq_true]; intro s hsMem
    rcases List.getElem_of_mem hsMem with ⟨idx, hidx, rfl⟩
    have hidx' : idx < sorts.size := Array.length_toList ▸ hidx
    change (match sorts[idx]'hidx' with | .dt d => declaredDts.contains d | _ => true) = true
    cases hst : sorts[idx]'hidx' with
    | dt d =>
      have hm : rawSortPack in0 in0 (probHdrAt in0).toWire.nSorts.toNat idx =
          extSortPack (SmtSort.dt d) ∧ ExtSortOk (SmtSort.dt d) := by
        rcases hsM idx hidx' with ⟨_, _, _, harr⟩ | ⟨_, h1, h2⟩
        · rw [hst] at harr; cases harr
        · rw [hst] at h1 h2; exact ⟨h1, h2⟩
      have hspHi : (rawSortPack in0 in0 (probHdrAt in0).toWire.nSorts.toNat idx >>> 32) = 9#64 := by
        rw [hm.1]; exact bv64_tag_or_hi (by decide) hm.2
      have hspLo : (BitVec.setWidth 32 (rawSortPack in0 in0 (probHdrAt in0).toWire.nSorts.toNat
        idx)).toNat = d := by rw [hm.1]; exact bv64_tag_or_lo hm.2
      have hne := hallSorts idx (hssz ▸ hidx') hspHi
      rw [hspLo, rawDtFindDeclIdx_eq_go in0 dtWordOff nDt d dts hdec] at hne
      rcases rawDtFindDeclIdx_go_sound rfl hne (by
        rw [Nat.zero_add, Array.length_toList]; exact hdtsLt64) with ⟨k, hk, _, _, _, hkd⟩
      have hk' : k < dts.size := Array.length_toList ▸ hk
      have hget : declaredDts[k]'(hdeclLen.symm ▸ hk') = d := (hdeclGet k hk').trans hkd
      exact List.contains_iff_mem.mpr (hget ▸ List.getElem_mem (hdeclLen.symm ▸ hk'))
    | _ => rfl
  -- (2) `natListNodupB declaredDts = true`
  have hdeclNodup : natListNodupB declaredDts = true := by
    apply natListNodupB_of_nodup; apply nodup_of_getElem_inj
    intro i j hi hj heq
    have hi' : i < dts.size := hdeclLen ▸ hi; have hj' : j < dts.size := hdeclLen ▸ hj
    rw [hdeclGet i hi', hdeclGet j hj'] at heq
    have hfi : rawDtFindDeclIdx in0 dtWordOff nDt (declDtId i hi') = BitVec.ofNat 64 i :=
      (hallDecls i hi').2.2.2.1
    have hfj : rawDtFindDeclIdx in0 dtWordOff nDt (declDtId j hj') = BitVec.ofNat 64 j :=
      (hallDecls j hj').2.2.2.1
    rw [heq] at hfi
    have hn := congrArg BitVec.toNat (hfi.symm.trans hfj)
    rw [bv64_ofNat_toNat_of_lt (Nat.lt_trans hi' hdtsLt64),
      bv64_ofNat_toNat_of_lt (Nat.lt_trans hj' hdtsLt64)] at hn; exact hn
  -- (3) `natListNodupB (allCtorSyms ++ allSelSyms) = true`
  have hsymsNodup : natListNodupB
      ((dts.toList.flatMap fun dw => dw.ctors.toList.map fun cw => cw.ctorSym.toNat) ++
       (dts.toList.flatMap fun dw => dw.ctors.toList.flatMap fun cw =>
         cw.selSyms.toList.map UInt32.toNat)) = true := by
    let allFlat := dts.toList.flatMap fun dw =>
      dw.ctors.toList.flatMap fun cw => cw.ctorSym.toNat :: cw.selSyms.toList.map UInt32.toNat
    have hcountEq : ∀ x,
      ((dts.toList.flatMap fun dw => dw.ctors.toList.map fun cw => cw.ctorSym.toNat) ++
        (dts.toList.flatMap fun dw => dw.ctors.toList.flatMap fun cw =>
          cw.selSyms.toList.map UInt32.toNat)).count x = allFlat.count x := by
      intro x; rw [List.count_append]; dsimp only [allFlat]
      induction dts.toList with
      | nil => rfl
      | cons dw dr ih =>
        simp only [List.flatMap_cons, List.count_append]
        have hdw : (dw.ctors.toList.map fun cw => cw.ctorSym.toNat).count x +
            (dw.ctors.toList.flatMap fun cw => cw.selSyms.toList.map UInt32.toNat).count x =
            (dw.ctors.toList.flatMap fun cw =>
              cw.ctorSym.toNat :: cw.selSyms.toList.map UInt32.toNat).count x := by
          induction dw.ctors.toList with
          | nil => rfl
          | cons cw cr ihc =>
            simp only [List.map_cons, List.flatMap_cons, List.count_cons, List.count_append]
            rw [← ihc]
            generalize (if (cw.ctorSym.toNat == x) = true then 1 else 0) = a
            rw [Nat.add_comm _ a, Nat.add_add_add_comm, Nat.add_comm a]
        rw [Nat.add_add_add_comm, hdw, ih]
    apply natListNodupB_of_nodup; apply nodup_of_count_eq_one
    intro x hx; rw [hcountEq x]
    have hmemFlat : x ∈ allFlat := List.count_pos_iff.mp
      (by rw [← hcountEq x]; exact List.count_pos_iff.mpr hx)
    rw [← rawDtSymUses_eq_count in0 dtWordOff nDt x dts hdec]
    dsimp only [allFlat] at hmemFlat; rw [List.mem_flatMap] at hmemFlat
    rcases hmemFlat with ⟨dw, hdwMem, hcwMem⟩
    rcases List.getElem_of_mem hdwMem with ⟨di, hdi, rfl⟩
    rw [List.mem_flatMap] at hcwMem; rcases hcwMem with ⟨cw, hcwIn, hxIn⟩
    have hcwOk := (hallDecls di (Array.length_toList ▸ hdi)).2.2.2.2 cw hcwIn
    simp only [List.mem_cons, List.mem_map] at hxIn
    rcases hxIn with rfl | ⟨sel, hselMem, rfl⟩
    · exact hcwOk.2.1
    · rcases List.getElem_of_mem hselMem with ⟨sj, hsj, rfl⟩
      exact (hcwOk.2.2.2.2.2 sj (Array.length_toList ▸ hsj)).2.1
  -- (4) `declaredDts.all (computeInhabitedDtIds declaredDts specs specs.length []).contains = true`
  have hallInhab : declaredDts.all (computeInhabitedDtIds declaredDts specs specs.length
    []).contains = true := by
    have hstepInhab : ∀ (r : Nat) (inhab : List Nat), r < dts.size →
        (∀ i (hi : i < dts.size), ((masks r >>> i) &&& 1#64) = 1#64 →
          inhab.contains (declDtId i hi) = true) →
        ∀ i (hi : i < dts.size),
          (∃ cw ∈ (dts[i]'hi).ctors.toList,
            RawDtCtorInhab in0 dtWordOff nDt cw.ctorSym.toNat (masks r)) →
          (specs[i]'(hspecsLen.symm ▸ hi)).2.any (fun args =>
            args.all (sortInhabitedWith declaredDts inhab)) = true := by
      intro r inhab hr hcov i hi ⟨cw, hcwMem, hcwInhab⟩
      rcases List.getElem_of_mem hcwMem with ⟨ci, hci, rfl⟩
      have hci' : ci < (dts[i]'hi).ctors.size := Array.length_toList ▸ hci
      rcases hspecsAt i hi with ⟨_, hspIlen, hspIctors⟩
      have hargsInfo := hspIctors ci hci'
      have hcwOk := (hallDecls i hi).2.2.2.2 ((dts[i]'hi).ctors[ci]'hci')
        (Array.mem_toList_iff.mpr (Array.getElem_mem hci'))
      rw [List.any_eq_true]
      refine ⟨(specs[i]'(hspecsLen.symm ▸ hi)).2[ci]'(hspIlen.symm ▸ hci'),
        List.getElem_mem (hspIlen.symm ▸ hci'), ?_⟩
      rw [List.all_eq_true]; intro argS hargMem
      rcases List.getElem_of_mem hargMem with ⟨aj, haj, rfl⟩
      rcases hargsInfo.2 aj haj with ⟨has, hargEq⟩
      let argSid := u32AtBytes in0 ((probHdrAt in0).toWire.layout.poolOff / 4 +
        (symRecAt in0 (64 + 16 * ((probHdrAt in0).toWire.nSorts.toNat +
          ((dts[i]'hi).ctors[ci]'hci').ctorSym.toNat))).arg_pool_off.toNat + aj)
      suffices hS : sortInhabitedWith declaredDts inhab (sorts[argSid]'has) = true from
        hargEq.symm ▸ hS
      have hajLtAr : aj < ((symRecAt in0 (64 + 16 * ((probHdrAt in0).toWire.nSorts.toNat +
          ((dts[i]'hi).ctors[ci]'hci').ctorSym.toNat))).kind_arity >>> 8).toNat := by
        rw [hcwOk.2.2.2.1, ← hargsInfo.1]; exact haj
      rcases hcwInhab aj hajLtAr with ⟨leafSid, hunw, hleafOk⟩
      have hrecInhab : ∀ (sid : Nat) (hsid : sid < sorts.size),
          rawUnwrapArraySort in0 (probHdrAt in0).toWire.nSorts.toNat sid = some leafSid →
          sortInhabitedWith declaredDts inhab (sorts[sid]'hsid) = true := by
        intro sid; induction sid using Nat.strongRecOn with
        | ind sid ihS =>
          intro hsid hunwS
          rcases hsM sid hsid with ⟨h4, _, hb, harrEq⟩ | ⟨hne4, h1, h2⟩
          · rw [harrEq]; dsimp only [sortInhabitedWith]; unfold rawUnwrapArraySort at hunwS
            simp only [h4, ↓reduceIte, hb, ↓reduceDIte] at hunwS
            exact ihS _ hb (Nat.lt_trans hb hsid) hunwS
          · unfold rawUnwrapArraySort at hunwS
            simp only [hne4, ↓reduceIte, Option.some.injEq] at hunwS; subst hunwS
            cases hst : sorts[sid]'hsid with
            | dt d =>
              rw [hst] at h1 h2
              have hspHi : (rawSortPack in0 in0 (probHdrAt in0).toWire.nSorts.toNat sid >>> 32) =
                  9#64 := by rw [h1]; exact bv64_tag_or_hi (by decide) h2
              have hspLo : (BitVec.setWidth 32 (rawSortPack in0 in0
                  (probHdrAt in0).toWire.nSorts.toNat sid)).toNat = d := by
                rw [h1]; exact bv64_tag_or_lo h2
              have hciIn := hleafOk hspHi
              have hciIn' : (rawDtFindDeclIdx in0 dtWordOff nDt d).toNat < 64 ∧
                  ((masks r >>> (rawDtFindDeclIdx in0 dtWordOff nDt d).toNat) &&& 1#64) = 1#64 := by
                dsimp only at hciIn; rwa [hspLo] at hciIn
              have hneBad : rawDtFindDeclIdx in0 dtWordOff nDt d ≠ 0xFFFFFFFFFFFFFFFF#64 := by
                intro hbad; rw [hbad] at hciIn'; exact absurd hciIn'.1 (by decide)
              rw [rawDtFindDeclIdx_eq_go in0 dtWordOff nDt d dts hdec] at hneBad
              rcases rawDtFindDeclIdx_go_sound rfl hneBad (by
                rw [Nat.zero_add, Array.length_toList]; exact hdtsLt64) with
                ⟨dk, hdk, hidxEq, _, _, hdkd⟩
              have hdk' : dk < dts.size := Array.length_toList ▸ hdk
              have hidxNat : (rawDtFindDeclIdx in0 dtWordOff nDt d).toNat = dk := by
                rw [rawDtFindDeclIdx_eq_go in0 dtWordOff nDt d dts hdec, hidxEq,
                  Nat.zero_add, bv64_ofNat_toNat_of_lt (Nat.lt_trans hdk' hdtsLt64)]
              rw [hidxNat] at hciIn'
              have hinInhab : inhab.contains d = true := by
                have hc1 := hcov dk hdk' hciIn'.2
                rwa [show declDtId dk hdk' = d from hdkd] at hc1
              have hget : declaredDts[dk]'(hdeclLen.symm ▸ hdk') = d :=
                (hdeclGet dk hdk').trans hdkd
              dsimp only [sortInhabitedWith]
              rw [List.contains_iff_mem.mpr (hget ▸ List.getElem_mem (hdeclLen.symm ▸ hdk')),
                hinInhab]; rfl
            | array _ _ => rw [hst] at h2; exact False.elim h2
            | _ => rfl
      exact hrecInhab argSid has hunw
    have hfix : ∀ (k r : Nat) (inhab : List Nat), r + k = dts.size →
        (∀ i (hi : i < dts.size), ((masks r >>> i) &&& 1#64) = 1#64 →
          inhab.contains (declDtId i hi) = true) →
        ∀ i (hi : i < dts.size), ((masks (r + k) >>> i) &&& 1#64) = 1#64 →
          (computeInhabitedDtIds declaredDts specs k inhab).contains (declDtId i hi) = true := by
      intro k; induction k with
      | zero => intro r inhab _ hcov i hi hm; exact hcov i hi hm
      | succ k' ih =>
        intro r inhab hrk hcov; dsimp only [computeInhabitedDtIds]
        let newly := specs.filterMap fun p =>
          if inhab.contains p.1 then none
          else if p.2.any (fun args => args.all (sortInhabitedWith declaredDts inhab)) then
            some p.1 else none
        have hmemNew : ∀ (r' : Nat), r' < dts.size →
            (∀ i (hi : i < dts.size), ((masks r' >>> i) &&& 1#64) = 1#64 →
              inhab.contains (declDtId i hi) = true) →
            ∀ i (hi : i < dts.size),
              (∃ cw ∈ (dts[i]'hi).ctors.toList,
                RawDtCtorInhab in0 dtWordOff nDt cw.ctorSym.toNat (masks r')) →
              inhab.contains (declDtId i hi) ≠ true → declDtId i hi ∈ newly := by
          intro r' hr' hcov' i hi hnew hmem; dsimp only [newly]; rw [List.mem_filterMap]
          refine ⟨specs[i]'(hspecsLen.symm ▸ hi), List.getElem_mem (hspecsLen.symm ▸ hi), ?_⟩
          rw [(hspecsAt i hi).1, Bool.eq_false_iff.mpr hmem,
            hstepInhab r' inhab hr' hcov' i hi hnew]; rfl
        change ∀ i (hi : i < dts.size), ((masks (r + (k' + 1)) >>> i) &&& 1#64) = 1#64 →
          (if newly.isEmpty = true then inhab
            else computeInhabitedDtIds declaredDts specs k' (inhab ++ newly)).contains
            (declDtId i hi) = true
        by_cases hemp : newly.isEmpty = true
        · simp only [hemp, ↓reduceIte]
          have hstay : ∀ t (ht : r + t ≤ dts.size), ∀ i (hi : i < dts.size),
              ((masks (r + t) >>> i) &&& 1#64) = 1#64 → inhab.contains (declDtId i hi) = true := by
            intro t; induction t with
            | zero => intro _ i hi hm; exact hcov i hi hm
            | succ t' iht =>
              intro ht i hi hm
              have hrtLt : r + t' < dts.size := by rw [← Nat.add_assoc] at ht; exact ht
              rcases hmasksStep (r + t') hrtLt i hi hm with hprev | hnew
              · exact iht (Nat.le_of_lt hrtLt) i hi hprev
              · by_cases hmem : inhab.contains (declDtId i hi) = true
                · exact hmem
                · exfalso
                  have hinNew := hmemNew (r + t') hrtLt (iht (Nat.le_of_lt hrtLt)) i hi hnew hmem
                  rw [List.isEmpty_iff.mp hemp] at hinNew; cases hinNew
          exact hstay (k' + 1) (Nat.le_of_eq hrk)
        · simp only [hemp]
          have hrLt : r < dts.size :=
            Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos k')) (Nat.le_of_eq hrk)
          have hcovNext : ∀ i (hi : i < dts.size), ((masks (r + 1) >>> i) &&& 1#64) = 1#64 →
              (inhab ++ newly).contains (declDtId i hi) = true := fun i hi hm => by
            rw [List.contains_iff_mem, List.mem_append]
            rcases hmasksStep r hrLt i hi hm with hprev | hnew
            · exact Or.inl (List.contains_iff_mem.mp (hcov i hi hprev))
            · by_cases hmem : inhab.contains (declDtId i hi) = true
              · exact Or.inl (List.contains_iff_mem.mp hmem)
              · exact Or.inr (hmemNew r hrLt hcov i hi hnew hmem)
          intro i hi hm
          exact ih (r + 1) (inhab ++ newly)
            (by rw [Nat.add_right_comm, Nat.add_assoc]; exact hrk) hcovNext i hi
            (by rwa [Nat.add_assoc, Nat.add_comm 1 k'])
    rw [List.all_eq_true]; intro d hdMem
    rcases List.getElem_of_mem hdMem with ⟨i, hi, rfl⟩
    have hi' : i < dts.size := hdeclLen ▸ hi
    rw [hdeclGet i hi', hspecsLen]
    refine hfix dts.size 0 [] (Nat.zero_add _) (fun j hj hm => ?_) i hi'
      (by rw [Nat.zero_add]; exact hmasksEnd i hi')
    rw [hmask0] at hm
    simp only [BitVec.zero_ushiftRight, BitVec.zero_and] at hm; exact absurd hm (by decide)
  simp only [Bool.and_eq_true]; exact ⟨⟨⟨hallDtDeclared, hdeclNodup⟩, hsymsNodup⟩, hallInhab⟩

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
