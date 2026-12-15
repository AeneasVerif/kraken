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
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.FrameCalcExt.StateLens
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.StateLens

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
  · rw [List.drop_eq_getElem_cons (by simpa using Nat.lt_of_le_of_ne hdLe heq)] at hrem
    have h2 := hrem.1; rw [hws] at h2
    exact absurd h2 (Nat.not_le_of_gt (Nat.lt_add_of_pos_right (by decide : 0 < 2)))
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
    (hsid : sid < (probHdrAt in0).toWire.nSorts.toNat)
    (heq : rawSortPack in0 [] (probHdrAt in0).toWire.nSorts.toNat sid =
      ((9#64 <<< (32 : Nat)) ||| BitVec.setWidth 64 dtId)) :
    rawSortPack in0 in0 (probHdrAt in0).toWire.nSorts.toNat sid =
      ((9#64 <<< 32) ||| BitVec.ofNat 64 dtId.toNat) := by
  rw [← bv32_sw64_eq_ofNat dtId, ← heq, rawDtSortPack_in0 in0 [] hsid]
private theorem dt_ld_rec16_u32 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {a : Arg Val i64} {off : Nat} {v : BitVec 32} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes base bs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 off)
    (hbs : bs.length = 16) (hoff : off + 4 ≤ 16)
    (hslice : (bs.drop off).take 4 = Int.toBytes 4 v.toInt) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i32 a k) m :=
  wp_load_bytes_off off rfl (by decide) hm ha (hbs ▸ hoff) (hbs ▸ by decide) hslice hk
private theorem dt_ld_sym_u32 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {syr : CpcSymRec} {R : Mem 64 → Prop} {m : Mem 64}
    {a : Arg Val i64} {off : Nat} {v : BitVec 32} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes base syr.toBytes ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 off)
    (hoff : off + 4 ≤ 16) (hslice : (syr.toBytes.drop off).take 4 = Int.toBytes 4 v.toInt)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load i32 a k) m :=
  dt_ld_rec16_u32 hm ha syr.toBytes_length hoff hslice hk
private theorem dt_ld_sort_u32 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {asr : CpcSortRec} {R : Mem 64 → Prop} {m : Mem 64}
    {a : Arg Val i64} {off : Nat} {v : BitVec 32} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes base asr.toBytes ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 off)
    (hoff : off + 4 ≤ 16) (hslice : (asr.toBytes.drop off).take 4 = Int.toBytes 4 v.toInt)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load i32 a k) m :=
  dt_ld_rec16_u32 hm ha asr.toBytes_length hoff hslice hk

/-! ## 2. `cpc_dt_check_ctor` & `cpc_dt_ctor_inhab` WP Proofs -/

public theorem cpc_dt_check_ctor_wp (Γ : Env)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hPoolBase : Γ.Has "cpc_local_pool_base" cpcLocalPoolBaseSpec)
    (hSortPack : Γ.Has "cpc_sort_pack" cpcSortPackSpec)
    (hSymUses : Γ.Has "cpc_dt_sym_uses" cpcDtSymUsesSpec) :
    ∀ xs m Q X, cpcDtCheckCtorSpec xs m Q X →
      Func.wp Γ cpc_dt_check_ctor_body xs m Q X := by
  rintro ⟨in0Ptr, dtBase, nDt, dtId, cpos, ⟨⟩⟩ m Q X
    ⟨mode, in0, nDecls, cw, R, hpfm, hfit, hsymOk, hdtBase, hnDtEq, hdtFr, hcposFit,
      hctorW, hnselW, hselWs, hm, hQ⟩
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  let ph := probHdrAt in0
  let dtWordOff := ph.toWire.layout.dtOff / 4
  have hdtBase4 : dtBase = in0Ptr + BitVec.ofNat 64 (4 * dtWordOff) :=
    hdtBase.trans (prob_dt_base4 in0Ptr hpfm.1)
  have hdtLen : 4 * (dtWordOff + nDt.toNat) ≤ in0.length := by
    rw [hnDtEq]; exact prob_dt_len_fit hpfm.1
  have hlenLe := fit_len_le hfit
  have hmPh := bytes_focus_probHdr hpfm.1.1 hlenLe hm
  have hpoolBaseEq := rawLocalPoolBase_prob_eq in0Ptr hpfm.1
  have hpoolLen := prob_pool_len_fit hpfm.1
  have hhm : CtxBox ((bytes in0Ptr in0 ⋆ R) m) := hm
  clear hm
  unfold Func.wp cpc_dt_check_ctor_body
  fsteps_straight
  refine wp_load_hdr64_u32 8 hmPh (congrArg (_ + ·) rfl) (CpcProbHdr.toBytes_length ph)
    (by decide) (CpcProbHdr.slice_n_sorts ph) ?_
  fsteps_straight
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hPoolBase
  refine ⟨false, in0, [], R, ⟨hpfm.1, hfit, by simp⟩, fun h => absurd rfl h,
    by simpa [cpcBufs] using hhm.elim, ?_⟩
  have hcpos2Le : cpos.toNat + 2 ≤ nDt.toNat := Nat.le_trans (Nat.le_add_right _ _) hcposFit
  have hcpos1Lt : cpos.toNat + 1 < nDt.toNat := Nat.lt_of_succ_le hcpos2Le
  have hcpos0Lt : cpos.toNat < nDt.toNat := Nat.lt_of_succ_le (Nat.le_of_lt hcpos1Lt)
  fsteps_straight
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd32
  refine ⟨in0Ptr, in0, dtWordOff, R, hdtBase4, hfit, dt_word_fit hdtLen hcpos0Lt, hhm.elim, ?_⟩
  have hcposAdd1 : (cpos + (1 : Val i64)).toNat = cpos.toNat + 1 :=
    bv64_add1_of_le_u32 (Nat.le_of_lt hcpos1Lt)
  fsteps_straight
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd32
  refine ⟨in0Ptr, in0, dtWordOff, R, hdtBase4, hfit,
    by rw [hcposAdd1]; exact dt_word_fit hdtLen hcpos1Lt, hhm.elim, ?_⟩
  fsteps_straight
  refine wp_load_hdr64_u32 12 hmPh (congrArg (_ + ·) rfl) (CpcProbHdr.toBytes_length ph)
    (by decide) (CpcProbHdr.slice_n_syms ph) ?_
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
  fsteps_straight
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSymUses
  refine ⟨in0Ptr, in0, dtWordOff, nDecls, R, hdtBase4, hfit, hdtLen, hdtFr, hhm.elim, ?_⟩
  fguard_ok herr0 => huse1Eq
  have huseCtor : rawDtSymUses in0 dtWordOff nDt.toNat cw.ctorSym.toNat = 1 :=
    dt_sym_uses_eq1 hdtFr hctorNat huse1Eq
  have hcyrOk := hsymOk cw.ctorSym.toNat hcsLt
  let cyr := symRecAt in0 (64 + 16 * (ph.n_sorts.toNat + cw.ctorSym.toNat))
  have hmCyr := bytes_focus_symRec (off := 64 + 16 * (ph.n_sorts.toNat + cw.ctorSym.toNat))
    (prob_sym_rec_fit hpfm.1 hcsLt) hlenLe hhm.elim
  have hcyrRecEq : symRecAt in0 (ph.toWire.layout.symOff + 16 * cw.ctorSym.toNat) = cyr :=
    sym_rec_eq in0 hpfm.1 cw.ctorSym.toNat
  have hcyrAddr := sym_rec_addr in0Ptr ph.n_sorts ctorW hctorNat
  fsteps_straight
  refine dt_ld_sym_u32 hmCyr (congrArg (· + 4#64) hcyrAddr) (by decide) cyr.slice_kind_arity ?_
  fguard_ok herr0 => hckind
  fsteps_straight
  refine dt_ld_sym_u32 hmCyr (congrArg (· + 4#64) hcyrAddr) (by decide) cyr.slice_kind_arity ?_
  fguard_ok herr0 => hcarEq
  have hcar : (cyr.kind_arity >>> 8).toNat = cw.selSyms.size := by
    change (cyr.kind_arity >>> 8) = nSelsW at hcarEq; rw [hcarEq, hnsNat]
  fsteps_straight
  refine wp_load_hdr64_u32 8 hmPh (congrArg (_ + ·) rfl) (CpcProbHdr.toBytes_length ph)
    (by decide) (CpcProbHdr.slice_n_sorts ph) ?_
  fsteps_straight
  refine dt_ld_sym_u32 hmCyr (congrArg (· + 8#64) hcyrAddr) (by decide) cyr.slice_ret_sort ?_
  fsteps_straight
  have hcyrRetLt : cyr.ret_sort.toNat < ph.toWire.nSorts.toNat := by
    have h1 := hcyrOk.2.2.1; rwa [hcyrRecEq] at h1
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSortPack
  refine ⟨false, in0, [], R, ⟨hpfm.1, hfit, by simp⟩, rfl,
    by simp only [rawSortBound, Bool.false_eq_true, ↓reduceIte]; exact hcyrRetLt,
    by simpa [cpcBufs] using hhm.elim, ?_⟩
  fguard_ok herr0 => hretSpEq
  have hdtSpEq := dt_sortpack_eq_dt hcyrRetLt hretSpEq
  have hcyrArgBnd : cyr.arg_pool_off.toNat + cw.selSyms.size ≤ ph.toWire.nPool.toNat := by
    have h1 := hcyrOk.2.2.2.1; rw [hcyrRecEq, hcar] at h1; exact h1
  have hcyrPoolLt : RawPoolLt in0 (ph.toWire.layout.poolOff / 4 + cyr.arg_pool_off.toNat)
      cw.selSyms.size ph.toWire.nSorts.toNat := by
    have h1 := hcyrOk.2.2.2.2; rw [hcyrRecEq, hcar] at h1; exact h1
  fsteps_straight
  refine wp_loop_inv (ts := [i32])
    (fun x mL =>
      mL = m ∧ x.1.toNat ≤ cw.selSyms.size ∧
      ∀ k (hk : k < cw.selSyms.size), k < x.1.toNat →
        let selSym := (cw.selSyms[k]'hk).toNat
        selSym < ph.toWire.nSyms.toNat ∧
        rawDtSymUses in0 dtWordOff nDt.toNat selSym = 1 ∧
        let syr := symRecAt in0 (64 + 16 * (ph.toWire.nSorts.toNat + selSym))
        (syr.kind_arity &&& 0xFF#32) = 3#32 ∧
        (syr.kind_arity >>> 8).toNat = 1 ∧
        rawSortPack in0 in0 ph.toWire.nSorts.toNat
          (u32AtBytes in0 (ph.toWire.layout.poolOff / 4 + syr.arg_pool_off.toNat)) =
          ((9#64 <<< 32) ||| BitVec.ofNat 64 dtId.toNat) ∧
        RawSortMatchExact in0 in0 ph.toWire.nSorts.toNat syr.ret_sort.toNat
          (u32AtBytes in0 (ph.toWire.layout.poolOff / 4 + cyr.arg_pool_off.toNat + k)))
    (fun x _ => cw.selSyms.size - x.1.toNat)
    (fun J hJ => by
      fsteps_straight
      exact hJ (0#32, ()) m ⟨rfl, Nat.zero_le _, fun _ _ hk => absurd hk (Nat.not_lt_zero _)⟩)
    (fun J x mL hinv ih => ?_)
  rcases x with ⟨j, ⟨⟩⟩; rcases hinv with ⟨hmEq, hjLe, hpre⟩
  subst hmEq
  fguard_split hjltB hjgeB
  · have hjLt : j.toNat < cw.selSyms.size := by
      change j.toNat < nSelsW.toNat at hjltB; rwa [hnsNat] at hjltB
    have hidxLt : cpos.toNat + 2 + j.toNat < nDt.toNat :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hjLt _) hcposFit
    have hidxSel : (cpos + (2 : Val i64) + BitVec.setWidth 64 j).toNat =
        cpos.toNat + 2 + j.toNat := bv64_add2_sw32_toNat (Nat.le_of_lt hidxLt)
    fsteps_straight
    apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd32
    refine ⟨in0Ptr, in0, dtWordOff, R, hdtBase4, hfit,
      by rw [hidxSel]; exact dt_word_fit hdtLen hidxLt, hhm.elim, ?_⟩
    fsteps_straight
    refine wp_load_hdr64_u32 12 hmPh (congrArg (_ + ·) rfl) (CpcProbHdr.toBytes_length ph)
      (by decide) (CpcProbHdr.slice_n_syms ph) ?_
    let selW : BitVec 32 := BitVec.ofNat 32 (u32AtBytes in0
      (dtWordOff + (cpos + (2 : Val i64) + BitVec.setWidth 64 j).toNat))
    have hselNat : selW.toNat = (cw.selSyms[j.toNat]'hjLt).toNat := by
      dsimp only [selW, dtWordOff, ph]
      rw [hidxSel, ← Nat.add_assoc, ← Nat.add_assoc, hselWs j.toNat hjLt, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (cw.selSyms[j.toNat]'hjLt).toNat_lt]
    fguard_ok herr0 => hssLtB
    have hssLt : (cw.selSyms[j.toNat]'hjLt).toNat < ph.toWire.nSyms.toNat := by
      change selW.toNat < ph.n_syms.toNat at hssLtB; rwa [hselNat] at hssLtB
    fsteps_straight
    apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSymUses
    refine ⟨in0Ptr, in0, dtWordOff, nDecls, R, hdtBase4, hfit, hdtLen, hdtFr, hhm.elim, ?_⟩
    fguard_ok herr0 => huseSelEq
    have huseSel : rawDtSymUses in0 dtWordOff nDt.toNat (cw.selSyms[j.toNat]'hjLt).toNat = 1 :=
      dt_sym_uses_eq1 hdtFr hselNat huseSelEq
    let selSym := (cw.selSyms[j.toNat]'hjLt).toNat
    have hsyrOk := hsymOk selSym hssLt
    let syr := symRecAt in0 (64 + 16 * (ph.n_sorts.toNat + selSym))
    have hmSyr := bytes_focus_symRec (off := 64 + 16 * (ph.n_sorts.toNat + selSym))
      (prob_sym_rec_fit hpfm.1 hssLt) hlenLe hhm.elim
    have hsyrRecEq : symRecAt in0 (ph.toWire.layout.symOff + 16 * selSym) = syr :=
      sym_rec_eq in0 hpfm.1 selSym
    have hsyrAddr := sym_rec_addr in0Ptr ph.n_sorts selW hselNat
    fsteps_straight
    refine dt_ld_sym_u32 hmSyr (congrArg (· + 4#64) hsyrAddr) (by decide) syr.slice_kind_arity ?_
    fguard_ok herr0 => hskind
    fsteps_straight
    refine dt_ld_sym_u32 hmSyr (congrArg (· + 4#64) hsyrAddr) (by decide) syr.slice_kind_arity ?_
    fguard_ok herr0 => hsarEq
    have hsar : (syr.kind_arity >>> 8).toNat = 1 := by rw [hsarEq]; rfl
    have hsyrArgBnd : syr.arg_pool_off.toNat + 1 ≤ ph.toWire.nPool.toNat := by
      have h1 := hsyrOk.2.2.2.1; rw [hsyrRecEq, hsar] at h1; exact h1
    have hsyrArgSidLt :
        u32AtBytes in0 (ph.toWire.layout.poolOff / 4 + syr.arg_pool_off.toNat) <
          ph.toWire.nSorts.toNat := by
      have h1 := hsyrOk.2.2.2.2; rw [hsyrRecEq, hsar] at h1; simpa using h1 0 (by decide)
    have hsyrRetLt : syr.ret_sort.toNat < ph.toWire.nSorts.toNat := by
      have h1 := hsyrOk.2.2.1; rwa [hsyrRecEq] at h1
    fsteps_straight
    refine dt_ld_sym_u32 hmSyr (congrArg (· + 12#64) hsyrAddr) (by decide)
      syr.slice_arg_pool_off ?_
    fsteps_straight
    apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd32
    refine ⟨in0Ptr, in0, ph.toWire.layout.poolOff / 4, R, hpoolBaseEq, hfit,
      by rw [bv32_setWidth64_toNat]; exact dt_word_fit hpoolLen (Nat.lt_of_succ_le hsyrArgBnd),
      hhm.elim, ?_⟩
    fsteps_straight
    refine wp_load_hdr64_u32 8 hmPh (congrArg (_ + ·) rfl) (CpcProbHdr.toBytes_length ph)
      (by decide) (CpcProbHdr.slice_n_sorts ph) ?_
    fsteps_straight
    have hselArgW :
        (BitVec.ofNat 32 (u32AtBytes in0 (ph.toWire.layout.poolOff / 4 +
          (BitVec.setWidth 64 syr.arg_pool_off).toNat))).toNat =
        u32AtBytes in0 (ph.toWire.layout.poolOff / 4 + syr.arg_pool_off.toNat) := by
      rw [bv32_setWidth64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]
    apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSortPack
    refine ⟨false, in0, [], R, ⟨hpfm.1, hfit, by simp⟩, rfl,
      by simp only [rawSortBound, Bool.false_eq_true, ↓reduceIte]
         rw [hselArgW]; exact hsyrArgSidLt,
      by simpa [cpcBufs] using hhm.elim, ?_⟩
    fguard_ok herr0 => hselArgSpEq
    have hselArgSp :
        rawSortPack in0 in0 ph.toWire.nSorts.toNat
          (u32AtBytes in0 (ph.toWire.layout.poolOff / 4 + syr.arg_pool_off.toNat)) =
        ((9#64 <<< 32) ||| BitVec.ofNat 64 dtId.toNat) := by
      change rawSortPack in0 [] ph.toWire.nSorts.toNat
          (BitVec.ofNat 32 (u32AtBytes in0 (ph.toWire.layout.poolOff / 4 +
            (BitVec.setWidth 64 syr.arg_pool_off).toNat))).toNat =
        ((9#64 <<< (32 : Nat)) ||| BitVec.setWidth 64 dtId) at hselArgSpEq
      rw [hselArgW] at hselArgSpEq; exact dt_sortpack_eq_dt hsyrArgSidLt hselArgSpEq
    fsteps_straight
    refine dt_ld_sym_u32 hmCyr (congrArg (· + 12#64) hcyrAddr) (by decide)
      cyr.slice_arg_pool_off ?_
    fsteps_straight
    have hcaIdx := bv32_sw64_add_toNat cyr.arg_pool_off j
    have hcaLt : cyr.arg_pool_off.toNat + j.toNat < ph.toWire.nPool.toNat :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hjLt _) hcyrArgBnd
    apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd32
    refine ⟨in0Ptr, in0, ph.toWire.layout.poolOff / 4, R, hpoolBaseEq, hfit,
      by rw [hcaIdx]; exact dt_word_fit hpoolLen hcaLt, hhm.elim, ?_⟩
    fsteps_straight
    refine wp_load_hdr64_u32 8 hmPh (congrArg (_ + ·) rfl) (CpcProbHdr.toBytes_length ph)
      (by decide) (CpcProbHdr.slice_n_sorts ph) ?_
    fsteps_straight
    refine dt_ld_sym_u32 hmSyr (congrArg (· + 8#64) hsyrAddr) (by decide) syr.slice_ret_sort ?_
    fsteps_straight
    apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSortPack
    refine ⟨false, in0, [], R, ⟨hpfm.1, hfit, by simp⟩, rfl,
      by simp only [rawSortBound, Bool.false_eq_true, ↓reduceIte]; exact hsyrRetLt,
      by simpa [cpcBufs] using hhm.elim, ?_⟩
    fsteps_straight
    refine wp_load_hdr64_u32 8 hmPh (congrArg (_ + ·) rfl) (CpcProbHdr.toBytes_length ph)
      (by decide) (CpcProbHdr.slice_n_sorts ph) ?_
    fsteps_straight
    have hctorArgW :
        (BitVec.ofNat 32 (u32AtBytes in0 (ph.toWire.layout.poolOff / 4 +
          (BitVec.setWidth 64 cyr.arg_pool_off + BitVec.setWidth 64 j).toNat))).toNat =
        u32AtBytes in0 (ph.toWire.layout.poolOff / 4 + cyr.arg_pool_off.toNat + j.toNat) := by
      rw [hcaIdx, ← Nat.add_assoc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]
    have hctorArgSidLt :
        u32AtBytes in0 (ph.toWire.layout.poolOff / 4 + cyr.arg_pool_off.toNat + j.toNat) <
          ph.toWire.nSorts.toNat := hcyrPoolLt j.toNat hjLt
    apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSortPack
    refine ⟨false, in0, [], R, ⟨hpfm.1, hfit, by simp⟩, rfl,
      by simp only [rawSortBound, Bool.false_eq_true, ↓reduceIte]
         rw [hctorArgW]; exact hctorArgSidLt,
      by simpa [cpcBufs] using hhm.elim, ?_⟩
    fguard_ok herr0 => hretEq
    have hselRetSp :
        rawSortPack in0 in0 ph.toWire.nSorts.toNat syr.ret_sort.toNat =
        rawSortPack in0 in0 ph.toWire.nSorts.toNat
          (u32AtBytes in0 (ph.toWire.layout.poolOff / 4 + cyr.arg_pool_off.toNat + j.toNat)) := by
      change rawSortPack in0 [] ph.toWire.nSorts.toNat syr.ret_sort.toNat =
        rawSortPack in0 [] ph.toWire.nSorts.toNat
          (BitVec.ofNat 32 (u32AtBytes in0 (ph.toWire.layout.poolOff / 4 +
            (BitVec.setWidth 64 cyr.arg_pool_off + BitVec.setWidth 64 j).toNat))).toNat at hretEq
      rw [hctorArgW, rawDtSortPack_in0 in0 [] hsyrRetLt,
        rawDtSortPack_in0 in0 [] hctorArgSidLt] at hretEq
      exact hretEq
    fsteps_straight
    refine wp_join0_same
      ((rawSortPack in0 in0 ph.toWire.nSorts.toNat syr.ret_sort.toNat >>> 32) = 4#64 →
        syr.ret_sort.toNat =
          u32AtBytes in0 (ph.toWire.layout.poolOff / 4 + cyr.arg_pool_off.toNat + j.toNat))
      (fun _ harrEq => by
        have hjSucc : (j + 1#32).toNat = j.toNat + 1 :=
          bv32_succ_of_lt_u32 (hnsNat ▸ hjLt)
        fsteps_straight
        refine ih (j + 1#32, ()) mL (by dsimp only; rw [hjSucc]; exact nat_lt_sub_succ hjLt)
          ⟨rfl, by rw [hjSucc]; exact hjLt, fun k hk hkj' => ?_⟩
        rw [hjSucc] at hkj'
        exact (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hkj')).elim (hpre k hk) (fun heq => by
          subst heq; exact ⟨hssLt, huseSel, hskind, hsar, hselArgSp, ⟨hselRetSp, harrEq⟩⟩))
      (fun _ hJArr => by
        fguard_split _ hne4B
        · fsteps_straight
          refine dt_ld_sym_u32 hmSyr (congrArg (· + 8#64) hsyrAddr) (by decide)
            syr.slice_ret_sort ?_
          fguard_ok herr0 => hsidEqBv
          fsteps_straight
          exact hJArr (fun _ => (congrArg BitVec.toNat hsidEqBv).trans hctorArgW)
        · have hne4 :
              (rawSortPack in0 in0 ph.toWire.nSorts.toNat syr.ret_sort.toNat >>> 32) ≠ 4#64 := by
            change (rawSortPack in0 [] ph.toWire.nSorts.toNat syr.ret_sort.toNat >>> 32) ≠ 4#64
              at hne4B
            rwa [rawDtSortPack_in0 in0 [] hsyrRetLt] at hne4B
          fsteps_straight; exact hJArr (fun h4 => absurd h4 hne4))
  · have hjGe : cw.selSyms.size ≤ j.toNat := by
      change nSelsW.toNat ≤ j.toNat at hjgeB; rwa [hnsNat] at hjgeB
    fsteps_straight
    exact hQ 1#64 (Or.inr rfl) (fun _ =>
      ⟨hcsLt, huseCtor, hckind, hcar, hdtSpEq,
        fun k hk => hpre k hk (Nat.lt_of_lt_of_le hk hjGe)⟩)

public theorem cpc_dt_ctor_inhab_wp (Γ : Env)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hPoolBase : Γ.Has "cpc_local_pool_base" cpcLocalPoolBaseSpec)
    (hSortPack : Γ.Has "cpc_sort_pack" cpcSortPackSpec)
    (hFindIdx : Γ.Has "cpc_dt_find_decl_idx" cpcDtFindDeclIdxSpec) :
    ∀ xs m Q X, cpcDtCtorInhabSpec xs m Q X →
      Func.wp Γ cpc_dt_ctor_inhab_body xs m Q X := by
  rintro ⟨in0Ptr, dtBase, nDt, ctorSym, inhabMask, ⟨⟩⟩ m Q X
    ⟨mode, in0, nDecls, R, hpfm, hfit, hsymOk, hdtBase, hnDtEq, hdtFr, hcsLt, hm, hQ⟩
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  let ph := probHdrAt in0
  let dtWordOff := ph.toWire.layout.dtOff / 4
  have hlenLe := fit_len_le hfit
  have hmPh := bytes_focus_probHdr hpfm.1.1 hlenLe hm
  have hpoolBaseEq := rawLocalPoolBase_prob_eq in0Ptr hpfm.1
  have hpoolLen := prob_pool_len_fit hpfm.1
  let cyr := symRecAt in0 (64 + 16 * (ph.n_sorts.toNat + ctorSym.toNat))
  have hmCyr := bytes_focus_symRec (off := 64 + 16 * (ph.n_sorts.toNat + ctorSym.toNat))
    (prob_sym_rec_fit hpfm.1 hcsLt) hlenLe hm
  have hcyrOk := hsymOk ctorSym.toNat hcsLt
  have hcyrRecEq : symRecAt in0 (ph.toWire.layout.symOff + 16 * ctorSym.toNat) = cyr :=
    sym_rec_eq in0 hpfm.1 ctorSym.toNat
  have hcyrArgBnd : cyr.arg_pool_off.toNat + (cyr.kind_arity >>> 8).toNat ≤
      ph.toWire.nPool.toNat := by
    have h1 := hcyrOk.2.2.2.1; rwa [hcyrRecEq] at h1
  have hcyrPoolLt : RawPoolLt in0 (ph.toWire.layout.poolOff / 4 + cyr.arg_pool_off.toNat)
      (cyr.kind_arity >>> 8).toNat ph.toWire.nSorts.toNat := by
    have h1 := hcyrOk.2.2.2.2; rwa [hcyrRecEq] at h1
  have hcyrAddr := sym_rec_addr in0Ptr ph.n_sorts ctorSym rfl
  have hhm : CtxBox ((bytes in0Ptr in0 ⋆ R) m) := hm
  clear hm
  unfold Func.wp cpc_dt_ctor_inhab_body
  fsteps_straight
  refine wp_load_hdr64_u32 8 hmPh (congrArg (_ + ·) rfl) (CpcProbHdr.toBytes_length ph)
    (by decide) (CpcProbHdr.slice_n_sorts ph) ?_
  fsteps_straight
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hPoolBase
  refine ⟨false, in0, [], R, ⟨hpfm.1, hfit, by simp⟩, fun h => absurd rfl h,
    by simpa [cpcBufs] using hhm.elim, ?_⟩
  fsteps_straight
  refine dt_ld_sym_u32 hmCyr (congrArg (· + 4#64) hcyrAddr) (by decide) cyr.slice_kind_arity ?_
  fsteps_straight
  let arW : BitVec 32 := cyr.kind_arity >>> 8
  refine wp_loop_inv (ts := [i32])
    (fun x mL =>
      mL = m ∧ x.1.toNat ≤ arW.toNat ∧
      ∀ k < x.1.toNat,
        let argSid := u32AtBytes in0 (ph.toWire.layout.poolOff / 4 + cyr.arg_pool_off.toNat + k)
        ∃ leafSid : Nat,
          rawUnwrapArraySort in0 ph.toWire.nSorts.toNat argSid = some leafSid ∧
          let sp := rawSortPack in0 in0 ph.toWire.nSorts.toNat leafSid
          ((sp >>> 32) = 9#64 →
            let idx := rawDtFindDeclIdx in0 dtWordOff nDt.toNat (BitVec.setWidth 32 sp).toNat
            idx.toNat < 64 ∧ ((inhabMask >>> idx.toNat) &&& 1#64) = 1#64))
    (fun x _ => arW.toNat - x.1.toNat)
    (fun J hJ => by
      fsteps_straight
      exact hJ (0#32, ()) m ⟨rfl, Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩)
    (fun J x mL hinv ih => ?_)
  rcases x with ⟨j, ⟨⟩⟩; rcases hinv with ⟨hmEq, hjLe, hpre⟩
  subst hmEq
  fguard_split hjLt hjGe
  · have hjLt : j.toNat < arW.toNat := hjLt
    fsteps_straight
    refine dt_ld_sym_u32 hmCyr (congrArg (· + 12#64) hcyrAddr) (by decide)
      cyr.slice_arg_pool_off ?_
    fsteps_straight
    have hcaIdx := bv32_sw64_add_toNat cyr.arg_pool_off j
    have hcaLt : cyr.arg_pool_off.toNat + j.toNat < ph.toWire.nPool.toNat :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hjLt _) hcyrArgBnd
    apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd32
    refine ⟨in0Ptr, in0, ph.toWire.layout.poolOff / 4, R, hpoolBaseEq, hfit,
      by rw [hcaIdx]; exact dt_word_fit hpoolLen hcaLt, hhm.elim, ?_⟩
    fsteps_straight
    refine wp_load_hdr64_u32 8 hmPh (congrArg (_ + ·) rfl) (CpcProbHdr.toBytes_length ph)
      (by decide) (CpcProbHdr.slice_n_sorts ph) ?_
    fsteps_straight
    have hargW :
        (BitVec.ofNat 32 (u32AtBytes in0 (ph.toWire.layout.poolOff / 4 +
          (BitVec.setWidth 64 cyr.arg_pool_off + BitVec.setWidth 64 j).toNat))).toNat =
        u32AtBytes in0 (ph.toWire.layout.poolOff / 4 + cyr.arg_pool_off.toNat + j.toNat) := by
      rw [hcaIdx, ← Nat.add_assoc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]
    have hargSidLt :
        u32AtBytes in0 (ph.toWire.layout.poolOff / 4 + cyr.arg_pool_off.toNat + j.toNat) <
          ph.toWire.nSorts.toNat := hcyrPoolLt j.toNat hjLt
    apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSortPack
    refine ⟨false, in0, [], R, ⟨hpfm.1, hfit, by simp⟩, rfl,
      by simp only [rawSortBound, Bool.false_eq_true, ↓reduceIte]; rw [hargW]; exact hargSidLt,
      by simpa [cpcBufs] using hhm.elim, ?_⟩
    let argSid := u32AtBytes in0 (ph.toWire.layout.poolOff / 4 + cyr.arg_pool_off.toNat + j.toNat)
    let sp := rawSortPack in0 in0 ph.toWire.nSorts.toNat argSid
    have hspEq : rawSortPack in0 [] ph.n_sorts.toNat
        (BitVec.ofNat 32 (u32AtBytes in0 (ph.toWire.layout.poolOff / 4 +
          (BitVec.setWidth 64 cyr.arg_pool_off + BitVec.setWidth 64 j).toNat))).toNat = sp := by
      rw [hargW]; exact rawDtSortPack_in0 in0 [] hargSidLt
    rw [hspEq]
    fsteps_straight
    refine wp_loop_inv (ts := [i32, i64])
      (fun x mW =>
        mW = mL ∧
        x.1.toNat < ph.toWire.nSorts.toNat ∧
        x.2.1 = rawSortPack in0 in0 ph.toWire.nSorts.toNat x.1.toNat ∧
        rawUnwrapArraySort in0 ph.toWire.nSorts.toNat argSid =
          rawUnwrapArraySort in0 ph.toWire.nSorts.toNat x.1.toNat)
      (fun x _ => x.1.toNat)
      (fun JW hJW => by
        fsteps_straight
        exact hJW (_, sp, ()) mL ⟨rfl, by rw [hargW]; exact hargSidLt,
          by rw [hargW], by rw [hargW]⟩)
      (fun JW x mW hinvW ihW => ?_)
    rcases x with ⟨curSid, curSp, ⟨⟩⟩
    dsimp only at hinvW
    rcases hinvW with ⟨hmWEq, hcurLt, hcurSp, hunwEq⟩
    subst hmWEq; subst hcurSp
    fguard_split harr hnarr
    · let asr := sortRecAt in0 (64 + 16 * curSid.toNat)
      have hmAsr := bytes_focus_sortRec (off := 64 + 16 * curSid.toNat)
        (prob_sort_rec_fit hpfm.1 hcurLt) hlenLe hhm.elim
      have hasrAddr :
          in0Ptr + 64#64 + (BitVec.setWidth 64 curSid <<< (4 : Nat)) =
            in0Ptr + BitVec.ofNat 64 (64 + 16 * curSid.toNat) := by
        rw [bv32_idx_shl4_eq, ptr_add_ofNat_assoc]
      fsteps_straight
      refine dt_ld_sort_u32 hmAsr (congrArg (· + 12#64) hasrAddr) (by decide) asr.slice_b ?_
      fguard_ok herr0 => hbLt
      fsteps_straight
      refine dt_ld_sort_u32 hmAsr (congrArg (· + 12#64) hasrAddr) (by decide) asr.slice_b ?_
      fsteps_straight
      refine wp_load_hdr64_u32 8 hmPh (congrArg (_ + ·) rfl) (CpcProbHdr.toBytes_length ph)
        (by decide) (CpcProbHdr.slice_n_sorts ph) ?_
      fsteps_straight
      have hbLtSorts : asr.b.toNat < ph.toWire.nSorts.toNat := Nat.lt_trans hbLt hcurLt
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSortPack
      refine ⟨false, in0, [], R, ⟨hpfm.1, hfit, by simp⟩, rfl,
        by simp only [rawSortBound, Bool.false_eq_true, ↓reduceIte]; exact hbLtSorts,
        by simpa [cpcBufs] using hhm.elim, ?_⟩
      rw [show rawSortPack in0 [] ph.n_sorts.toNat asr.b.toNat =
        rawSortPack in0 in0 ph.toWire.nSorts.toNat asr.b.toNat from
        rawDtSortPack_in0 in0 [] hbLtSorts]
      have hunwStep : rawUnwrapArraySort in0 ph.toWire.nSorts.toNat curSid.toNat =
          rawUnwrapArraySort in0 ph.toWire.nSorts.toNat asr.b.toNat := by
        conv => lhs; unfold rawUnwrapArraySort
        dsimp only [asr] at hbLt ⊢; simp only [harr, ↓reduceIte, hbLt, ↓reduceDIte]
      fsteps_straight
      exact ihW (asr.b, rawSortPack in0 in0 ph.toWire.nSorts.toNat asr.b.toNat, ()) mW
        hbLt ⟨rfl, hbLtSorts, rfl, hunwEq.trans hunwStep⟩
    · have hunwDone : rawUnwrapArraySort in0 ph.toWire.nSorts.toNat argSid =
          some curSid.toNat := by
        rw [hunwEq]; unfold rawUnwrapArraySort; simp [hnarr]
      let spLeaf := rawSortPack in0 in0 ph.toWire.nSorts.toNat curSid.toNat
      fsteps_straight
      refine wp_join0_same
        ((spLeaf >>> 32) = 9#64 →
          let idx := rawDtFindDeclIdx in0 dtWordOff nDt.toNat (BitVec.setWidth 32 spLeaf).toNat
          idx.toNat < 64 ∧ ((inhabMask >>> idx.toNat) &&& 1#64) = 1#64)
        (fun _ hjOk => by
          have hjSucc : (j + 1#32).toNat = j.toNat + 1 := bv32_succ_of_lt_u32 hjLt
          fsteps_straight
          refine ih (j + 1#32, ()) mW (by dsimp only; rw [hjSucc]; exact nat_lt_sub_succ hjLt)
            ⟨rfl, by rw [hjSucc]; exact hjLt, fun k hk => ?_⟩
          rw [hjSucc] at hk
          exact (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk)).elim (hpre k) (fun heq => by
            subst heq; exact ⟨curSid.toNat, hunwDone, hjOk⟩))
        (fun _ hJ1 => by
          fguard_split _ hndt
          · fsteps_straight
            apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hFindIdx
            refine ⟨mode, in0, nDecls, R, hpfm, hfit, hdtBase, hnDtEq, hdtFr, hhm.elim, ?_⟩
            fguard_ok herr0 => hidxLt
            fguard_ok herr0 => hbitNe
            have hbit1 : ((inhabMask >>> (rawDtFindDeclIdx in0 dtWordOff nDt.toNat
                (BitVec.setWidth 32 spLeaf).toNat).toNat) &&& 1#64) = 1#64 := by
              rw [Nat.mod_eq_of_lt hidxLt] at hbitNe
              exact bv64_and1_eq1_of_ne0 hbitNe
            fsteps_straight
            exact hJ1 fun _ => ⟨hidxLt, hbit1⟩
          · fsteps_straight
            exact hJ1 fun h => absurd h hndt)
  · have hjGe : arW.toNat ≤ j.toNat := hjGe
    fsteps_straight
    exact hQ 1#64 (Or.inr rfl) (fun _ k hk => hpre k (Nat.lt_of_lt_of_le hk hjGe))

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
  refine ⟨by simp, by simp, fun r hr i hi hbit => ?_⟩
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
  rintro ⟨in0Ptr, ⟨⟩⟩ m Q X ⟨mode, in0, R, hpfm, hfit, hsortOk, hsymOk, hm, hQ⟩
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  let ph := probHdrAt in0; let dtWordOff := ph.toWire.layout.dtOff / 4
  have hdtBase4 := prob_dt_base4 in0Ptr hpfm.1
  have hdtLen := prob_dt_len_fit hpfm.1
  have hmPh := bytes_focus_probHdr hpfm.1.1 (fit_len_le hfit) hm
  have hhm : CtxBox ((bytes in0Ptr in0 ⋆ R) m) := hm
  have hhQ : CtxBox (∀ r : BitVec 64, (r = 0#64 ∨ r = 1#64) →
    (r = 1#64 → RawDtTableOk in0) → Q (r, ()) m) := hQ
  clear hm hQ; unfold Func.wp cpc_validate_dt_body
  -- Phase A
  fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hDtOff
  refine ⟨mode, in0, R, hpfm, hfit, hhm.elim, ?_⟩; fsteps_straight
  refine wp_load_hdr64_u32 36 hmPh (congrArg (_ + ·) rfl) (CpcProbHdr.toBytes_length ph)
    (by decide) (CpcProbHdr.slice_n_dt ph) ?_
  fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hDeclCnt
  refine ⟨in0Ptr, in0, dtWordOff, R, hdtBase4, hfit, hdtLen, hhm.elim, fun nDeclsW hdtFrW => ?_⟩
  fguard_ok herr0 => hndNe
  rcases hdtFrW hndNe with ⟨dts, hdec, hdtsSz, hndLe64, hctorsPos⟩
  have hdtsLe64 : dts.size ≤ 64 := hdtsSz ▸ hndLe64
  let ws := rawDtWords in0 dtWordOff ph.n_dt.toNat
  have hwsSz : ws.size = ph.n_dt.toNat := rawDtWords_size in0 dtWordOff ph.n_dt.toNat
  have hdtAt0 := dtDeclsAt_of_decodeDtTable ws dts hdec; fsteps_straight
  refine wp_loop_inv (ts := [i32])
    (fun x mB => mB = m ∧ x.1.toNat ≤ ph.n_sorts.toNat ∧
      ∀ k < x.1.toNat, let sp := rawSortPack in0 in0 ph.toWire.nSorts.toNat k
        (sp >>> 32) = 9#64 → rawDtFindDeclIdx in0 dtWordOff ph.n_dt.toNat
          (BitVec.setWidth 32 sp).toNat ≠ 0xFFFFFFFFFFFFFFFF#64)
    (fun x _ => ph.n_sorts.toNat - x.1.toNat)
    (fun JB hJB => by
      fsteps_straight
      exact hJB (0#32, ()) m ⟨rfl, Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩)
    (fun JB x mB hinvB ihB => ?_)
  rcases x with ⟨s, ⟨⟩⟩; rcases hinvB with ⟨hmB, hsLe, hpreS⟩
  subst hmB; fsteps_straight
  refine wp_load_hdr64_u32 8 hmPh (congrArg (_ + ·) rfl) (CpcProbHdr.toBytes_length ph)
    (by decide) (CpcProbHdr.slice_n_sorts ph) ?_
  fguard_split hsLt hsGe
  · fsteps_straight
    refine wp_load_hdr64_u32 8 hmPh (congrArg (_ + ·) rfl) (CpcProbHdr.toBytes_length ph)
      (by decide) (CpcProbHdr.slice_n_sorts ph) ?_
    fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSortPack
    refine ⟨false, in0, [], R, ⟨hpfm.1, hfit, by simp⟩, rfl,
      by simp only [rawSortBound, Bool.false_eq_true, ↓reduceIte]; exact hsLt,
      by simpa [cpcBufs] using hhm.elim, ?_⟩
    let sp := rawSortPack in0 in0 ph.toWire.nSorts.toNat s.toNat
    rw [show rawSortPack in0 [] ph.n_sorts.toNat s.toNat = sp from rawDtSortPack_in0 in0 [] hsLt]
    fsteps_straight
    refine wp_join0_same ((sp >>> 32) = 9#64 → rawDtFindDeclIdx in0 dtWordOff ph.n_dt.toNat
        (BitVec.setWidth 32 sp).toNat ≠ 0xFFFFFFFFFFFFFFFF#64)
      (fun _ hsOk => by
        have hsSucc : (s + 1#32).toNat = s.toNat + 1 := bv32_succ_of_lt_u32 hsLt
        fsteps_straight
        exact ihB (s + 1#32, ()) mB (by dsimp only; rw [hsSucc]; exact nat_lt_sub_succ hsLt)
          ⟨rfl, by rw [hsSucc]; exact hsLt, by rw [hsSucc]; exact dt_prefix_push hpreS hsOk⟩)
      (fun _ hJ1 => by
        fguard_split _ hndt
        · fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hFindIdx
          refine ⟨mode, in0, nDeclsW.toNat, R, hpfm, hfit, rfl, rfl,
            ⟨dts, hdec, hdtsSz, hndLe64, hctorsPos⟩, hhm.elim, ?_⟩
          fguard_ok herr0 => hne; fsteps_straight; exact hJ1 fun _ => hne
        · fsteps_straight; exact hJ1 fun h => absurd h hndt)
  · have hallSortsDecl : ∀ k < ph.toWire.nSorts.toNat,
        let sp := rawSortPack in0 in0 ph.toWire.nSorts.toNat k
        (sp >>> 32) = 9#64 → rawDtFindDeclIdx in0 dtWordOff ph.n_dt.toNat
          (BitVec.setWidth 32 sp).toNat ≠ 0xFFFFFFFFFFFFFFFF#64 :=
      fun k hk => hpreS k (Nat.lt_of_lt_of_le hk hsGe)
    -- Phase C: validate every declaration & constructor
    fsteps_straight
    refine wp_loop_inv (ts := [i64, i64])
      (fun x mC => mC = mB ∧ x.1.toNat ≤ ph.n_dt.toNat ∧ x.2.1.toNat ≤ dts.size ∧
        DtDeclsAt ws x.1.toNat (dts.toList.drop x.2.1.toNat) ph.n_dt.toNat ∧
        ∀ i (hi : i < dts.size), i < x.2.1.toNat →
          DtDeclOkAt in0 dtWordOff ph.n_dt.toNat i (dts[i]'hi))
      (fun x _ => ph.n_dt.toNat - x.1.toNat)
      (fun JC hJC => by
        fsteps_straight
        exact hJC (0#64, 0#64, ()) mB ⟨rfl, Nat.zero_le _, Nat.zero_le _,
          by simp [← hwsSz]; exact hdtAt0, fun _ _ hi => absurd hi (Nat.not_lt_zero _)⟩)
      (fun JC x mC hinvC ihC => ?_)
    rcases x with ⟨pos, dIdx, ⟨⟩⟩; rcases hinvC with ⟨hmC, hposLe, hdLe, hremAt, hpreD⟩
    subst hmC
    fguard_split hltB hgeB
    · have hposLt : pos.toNat < ph.n_dt.toNat := by rwa [bv32_setWidth64_toNat] at hltB
      have hdLt := dt_drop_lt_of_pos_lt hposLt hremAt
      rw [List.drop_eq_getElem_cons (by simpa using hdLt)] at hremAt
      let dw := dts[dIdx.toNat]'hdLt
      rcases hremAt with ⟨h2ws, hws0, hws1, mid, hctAt, hrestAt⟩
      rw [hwsSz] at h2ws
      have h2dt : pos.toNat + 2 ≤ ph.n_dt.toNat := h2ws
      have hp1Lt : pos.toNat + 1 < ph.n_dt.toNat := Nat.lt_of_succ_le h2dt
      have hposAdd1 := bv64_add1_of_le_u32 (Nat.le_of_lt hp1Lt)
      have hposAdd2 := bv64_add2_of_le_u32 h2dt
      fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd32
      refine ⟨in0Ptr, in0, dtWordOff, R, hdtBase4, hfit, dt_word_fit hdtLen hposLt, hhm.elim, ?_⟩
      fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd32
      refine ⟨in0Ptr, in0, dtWordOff, R, hdtBase4, hfit,
        by rw [hposAdd1]; exact dt_word_fit hdtLen hp1Lt, hhm.elim, ?_⟩
      fsteps_straight
      refine wp_load_hdr64_u32 8 hmPh (congrArg (_ + ·) rfl) (CpcProbHdr.toBytes_length ph)
        (by decide) (CpcProbHdr.slice_n_sorts ph) ?_
      let sidW : BitVec 32 := BitVec.ofNat 32 (u32AtBytes in0 (dtWordOff + pos.toNat))
      let nCtorsW : BitVec 32 :=
        BitVec.ofNat 32 (u32AtBytes in0 (dtWordOff + (pos + (1 : Val i64)).toNat))
      have hsidNat : sidW.toNat = dw.sortId.toNat := dt_word_eq_u32 hposLt hws0
      have hncNat : nCtorsW.toNat = dw.ctors.size := dt_nctors_eq h2dt hws1 hctAt
      fguard_ok herr0 => hsidLtB
      have hsidLt : dw.sortId.toNat < ph.toWire.nSorts.toNat := by
        change sidW.toNat < ph.n_sorts.toNat at hsidLtB; rwa [hsidNat] at hsidLtB
      fsteps_straight
      refine wp_load_hdr64_u32 8 hmPh (congrArg (_ + ·) rfl) (CpcProbHdr.toBytes_length ph)
        (by decide) (CpcProbHdr.slice_n_sorts ph) ?_
      fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSortPack
      refine ⟨false, in0, [], R, ⟨hpfm.1, hfit, by simp⟩, rfl,
        by simp only [rawSortBound, Bool.false_eq_true, ↓reduceIte]
           change sidW.toNat < _; rw [hsidNat]; exact hsidLt,
        by simpa [cpcBufs] using hhm.elim, ?_⟩
      let sp := rawSortPack in0 in0 ph.toWire.nSorts.toNat dw.sortId.toNat
      rw [show rawSortPack in0 [] ph.n_sorts.toNat sidW.toNat = sp by
        rw [hsidNat]; exact rawDtSortPack_in0 in0 [] hsidLt]
      fguard_ok herr0 => htag
      fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hFindIdx
      refine ⟨mode, in0, nDeclsW.toNat, R, hpfm, hfit, rfl, rfl,
        ⟨dts, hdec, hdtsSz, hndLe64, hctorsPos⟩, hhm.elim, ?_⟩
      fguard_ok herr0 => hfindEqBv
      have hfindEq : rawDtFindDeclIdx in0 dtWordOff ph.n_dt.toNat (BitVec.setWidth 32 sp).toNat =
          BitVec.ofNat 64 dIdx.toNat := by
        rw [hfindEqBv, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      fsteps_straight
      refine wp_loop_inv (ts := [i64, i32])
        (fun x mI => mI = mC ∧ x.1.toNat ≤ mid ∧ x.2.1.toNat ≤ dw.ctors.size ∧
          DtCtorsAt ws x.1.toNat (dw.ctors.toList.drop x.2.1.toNat) mid ∧
          ∀ k (hk : k < dw.ctors.size), k < x.2.1.toNat → RawDtCtorOk in0 dtWordOff ph.n_dt.toNat
            (BitVec.setWidth 32 sp).toNat (dw.ctors[k]'hk))
        (fun x _ => dw.ctors.size - x.2.1.toNat)
        (fun JI hJI => by
          fsteps_straight
          exact hJI (pos + (2 : Val i64), 0#32, ()) mC
            ⟨rfl, by rw [hposAdd2]; exact (dtCtorsAt_pos_le hctAt).1, Nat.zero_le _,
              by rw [hposAdd2]; simp only [BitVec.toNat_ofNat, Nat.zero_mod,
                List.drop_zero]; exact hctAt,
              fun _ _ hk => absurd hk (Nat.not_lt_zero _)⟩)
        (fun JI x mI hinvI ihI => ?_)
      rcases x with ⟨pCur, c, ⟨⟩⟩; rcases hinvI with ⟨hmI, hpLeM, hcLe, hcremAt, hpreC⟩
      subst hmI
      fguard_split hcltB hcgeB
      · have hcLt : c.toNat < dw.ctors.size := by
          change c.toNat < nCtorsW.toNat at hcltB; rwa [hncNat] at hcltB
        rw [List.drop_eq_getElem_cons (by simpa using hcLt)] at hcremAt
        let cw := dw.ctors[c.toNat]'hcLt
        rcases hcremAt with ⟨m2, ⟨hcwFit, hcw0, hcw1, hcwsel, rfl⟩, hcrestAt⟩
        rw [hwsSz] at hcwFit
        have hcwFitDt : pCur.toNat + 2 + cw.selSyms.size ≤ ph.n_dt.toNat := hcwFit
        have hcw1Lt : pCur.toNat + 1 < ph.n_dt.toNat :=
          Nat.lt_of_succ_le (Nat.le_trans (Nat.le_add_right _ _) hcwFitDt)
        have hpAdd1 := bv64_add1_of_le_u32 (Nat.le_of_lt hcw1Lt)
        have hcwWords := dt_ctor_words_at ph.n_dt.isLt hcwFitDt hcw0 hcw1 hcwsel
        fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hCheckCtor
        refine ⟨mode, in0, nDeclsW.toNat, cw, R, hpfm, hfit, hsymOk, rfl, rfl,
          ⟨dts, hdec, hdtsSz, hndLe64, hctorsPos⟩, hcwFitDt,
          hcwWords.1, hcwWords.2.1, hcwWords.2.2, hhm.elim, fun rC hrC01 hrCOk => ?_⟩
        fguard_ok herr0 => hrCNe
        have hcwOk := hrCOk (hrC01.resolve_left hrCNe)
        fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd32
        refine ⟨in0Ptr, in0, dtWordOff, R, hdtBase4, hfit,
          by rw [hpAdd1]; exact dt_word_fit hdtLen hcw1Lt, hhm.elim, ?_⟩
        let nSelsW : BitVec 32 :=
          BitVec.ofNat 32 (u32AtBytes in0 (dtWordOff + (pCur + (1 : Val i64)).toNat))
        have hnsEq : nSelsW.toNat = cw.selSyms.size := dt_nsels_eq hcwFitDt hcw1
        have hpNext := dt_pcur_next (nDt := ph.n_dt) (pCur := pCur) (nSelsW := nSelsW)
          hcwFitDt hnsEq
        have hcSucc : (c + 1#32).toNat = c.toNat + 1 := bv32_succ_of_lt_u32 (hncNat ▸ hcLt)
        fsteps_straight
        exact ihI (pCur + (2 : Val i64) + BitVec.setWidth 64 nSelsW, c + 1#32, ()) mI
          (by dsimp only; rw [hcSucc]; exact nat_lt_sub_succ hcLt)
          ⟨rfl, by rw [hpNext]; exact (dtCtorsAt_pos_le hcrestAt).1, by rw [hcSucc]; exact hcLt,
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
          Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2))
            (dtCtorsAt_pos_le hctAt).1
        have hmidLe : mid ≤ ph.n_dt.toNat := (dtDeclsAt_pos_le hrestAt).1
        have hdSucc := bv64_succ_of_lt64 hdLt hdtsLe64
        have hallCtors : ∀ cw ∈ dw.ctors.toList,
            RawDtCtorOk in0 dtWordOff ph.n_dt.toNat (BitVec.setWidth 32 sp).toNat cw :=
              fun cw hmem => by
          rcases List.getElem_of_mem hmem with ⟨k, hk, rfl⟩
          exact hpreC k (by simpa using hk) (Nat.lt_of_lt_of_le (by simpa using hk) hcGe)
        fsteps_straight
        exact ihC (pCur, dIdx + 1#64, ()) mI
          (by dsimp only; rw [hpMid]; exact nat_sub_lt_of_lt hposLtMid hmidLe)
          ⟨rfl, by rw [hpMid]; exact hmidLe, by rw [hdSucc]; exact hdLt,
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
      have hremEnd : DtDeclsAt ws ph.n_dt.toNat (dts.toList.drop dIdx.toNat) ph.n_dt.toNat := by
        simpa [hposEq] using hremAt
      have hdEqSz := dt_drop_eq_of_pos_eq hdLe hwsSz hremEnd
      have hallDeclsOk : ∀ i (hi : i < dts.size),
          DtDeclOkAt in0 dtWordOff ph.n_dt.toNat i (dts[i]'hi) :=
        fun i hi => hpreD i hi (hdEqSz ▸ hi)
      fsteps_straight
      refine wp_loop_inv (ts := [i64, i64])
        (fun x mD => mD = mC ∧ x.2.1.toNat ≤ dts.size ∧
          ∃ masks : Nat → BitVec 64, masks 0 = 0#64 ∧ masks x.2.1.toNat = x.1 ∧
            ∀ r < x.2.1.toNat,
              DtNextMaskOk in0 dtWordOff ph.n_dt.toNat dts (masks r) (masks (r + 1)))
        (fun x _ => dts.size - x.2.1.toNat)
        (fun JD hJD => by
          fsteps_straight
          exact hJD (0#64, 0#64, ()) mC ⟨rfl, Nat.zero_le _, fun _ => 0#64, rfl, rfl,
            fun _ hr => absurd hr (Nat.not_lt_zero _)⟩)
        (fun JD x mD hinvD ihD => ?_)
      rcases x with ⟨inhabMask, round, ⟨⟩⟩
      rcases hinvD with ⟨hmD, hrLe, masks, hmask0, hmaskR, hmasksOk⟩
      subst hmD
      fguard_split hrltB hrgeB
      · have hrLt : round.toNat < dts.size := by rwa [hdtsSz]
        fsteps_straight
        refine wp_loop_inv (ts := [i64, i64, i64])
          (fun x mR => mR = mD ∧ x.2.1.toNat ≤ ph.n_dt.toNat ∧
            x.2.2.1.toNat ≤ dts.size ∧
            DtDeclsAt ws x.2.1.toNat (dts.toList.drop x.2.2.1.toNat) ph.n_dt.toNat ∧
            DtNextMaskOk in0 dtWordOff ph.n_dt.toNat dts inhabMask x.1)
          (fun x _ => ph.n_dt.toNat - x.2.1.toNat)
          (fun JR hJR => by
            fsteps_straight
            exact hJR (inhabMask, 0#64, 0#64, ()) mD ⟨rfl, Nat.zero_le _, Nat.zero_le _,
              by simp [← hwsSz]; exact hdtAt0, fun _ _ h => Or.inl h⟩)
          (fun JR x mR hinvR ihR => ?_)
        rcases x with ⟨nextMask, rpos, rd, ⟨⟩⟩
        rcases hinvR with ⟨hmR, hrpLe, hrdLe, hrremAt, hnextOk⟩
        subst hmR
        fguard_split hrpltB hrpgeB
        · have hrpLt : rpos.toNat < ph.n_dt.toNat := by rwa [bv32_setWidth64_toNat] at hrpltB
          have hrdLt := dt_drop_lt_of_pos_lt hrpLt hrremAt
          rw [List.drop_eq_getElem_cons (by simpa using hrdLt)] at hrremAt
          let dw := dts[rd.toNat]'hrdLt
          rcases hrremAt with ⟨h2ws, _, hws1, mid, hctAt, hrestAt⟩
          rw [hwsSz] at h2ws
          have hrp1Lt : rpos.toNat + 1 < ph.n_dt.toNat := Nat.lt_of_succ_le h2ws
          have hrpAdd1 := bv64_add1_of_le_u32 (Nat.le_of_lt hrp1Lt)
          have hrpAdd2 := bv64_add2_of_le_u32 h2ws
          fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd32
          refine ⟨in0Ptr, in0, dtWordOff, R, hdtBase4, hfit,
            by rw [hrpAdd1]; exact dt_word_fit hdtLen hrp1Lt, hhm.elim, ?_⟩
          let nCtorsW : BitVec 32 :=
            BitVec.ofNat 32 (u32AtBytes in0 (dtWordOff + (rpos + (1 : Val i64)).toNat))
          have hncNat : nCtorsW.toNat = dw.ctors.size := dt_nctors_eq h2ws hws1 hctAt
          fsteps_straight
          refine wp_loop_inv (ts := [i64, i64, i32])
            (fun x mI => mI = mR ∧ x.2.1.toNat ≤ mid ∧ x.2.2.1.toNat ≤ dw.ctors.size ∧
              DtCtorsAt ws x.2.1.toNat (dw.ctors.toList.drop x.2.2.1.toNat) mid ∧
              DtNextMaskOk in0 dtWordOff ph.n_dt.toNat dts inhabMask x.1)
            (fun x _ => dw.ctors.size - x.2.2.1.toNat)
            (fun JI hJI => by
              fsteps_straight
              exact hJI (nextMask, rpos + (2 : Val i64), 0#32, ()) mR
                ⟨rfl, by rw [hrpAdd2]; exact (dtCtorsAt_pos_le hctAt).1, Nat.zero_le _,
                  by rw [hrpAdd2]; simp only [BitVec.toNat_ofNat, Nat.zero_mod,
                    List.drop_zero]; exact hctAt,
                  hnextOk⟩)
            (fun JI x mI hinvI ihI => ?_)
          rcases x with ⟨nm, pCur, c, ⟨⟩⟩
          rcases hinvI with ⟨hmI, hpLeM, hcLe, hcremAt, hnmOk⟩
          subst hmI
          fguard_split hcltB hcgeB
          · have hcLt : c.toNat < dw.ctors.size := by
              change c.toNat < nCtorsW.toNat at hcltB; rwa [hncNat] at hcltB
            rw [List.drop_eq_getElem_cons (by simpa using hcLt)] at hcremAt
            let cw := dw.ctors[c.toNat]'hcLt
            rcases hcremAt with ⟨m2, ⟨hcwFit, hcw0, hcw1, _, rfl⟩, hcrestAt⟩
            rw [hwsSz] at hcwFit
            have hcwFitDt : pCur.toNat + 2 + cw.selSyms.size ≤ ph.n_dt.toNat := hcwFit
            have hcw1Lt : pCur.toNat + 1 < ph.n_dt.toNat :=
              Nat.lt_of_succ_le (Nat.le_trans (Nat.le_add_right _ _) hcwFitDt)
            have hcw0Lt : pCur.toNat < ph.n_dt.toNat := Nat.lt_of_succ_le (Nat.le_of_lt hcw1Lt)
            have hpAdd1 := bv64_add1_of_le_u32 (Nat.le_of_lt hcw1Lt)
            fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd32
            refine ⟨in0Ptr, in0, dtWordOff, R, hdtBase4, hfit, dt_word_fit hdtLen hcw0Lt,
              hhm.elim, ?_⟩
            fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd32
            refine ⟨in0Ptr, in0, dtWordOff, R, hdtBase4, hfit,
              by rw [hpAdd1]; exact dt_word_fit hdtLen hcw1Lt, hhm.elim, ?_⟩
            let ctorW : BitVec 32 := BitVec.ofNat 32 (u32AtBytes in0 (dtWordOff + pCur.toNat))
            let nSelsW : BitVec 32 :=
              BitVec.ofNat 32 (u32AtBytes in0 (dtWordOff + (pCur + (1 : Val i64)).toNat))
            have hctorNat : ctorW.toNat = cw.ctorSym.toNat := dt_word_eq_u32 hcw0Lt hcw0
            have hnsEq : nSelsW.toNat = cw.selSyms.size := dt_nsels_eq hcwFitDt hcw1
            have hcsLt : ctorW.toNat < ph.toWire.nSyms.toNat := by
              rw [hctorNat]
              rcases hallDeclsOk rd.toNat hrdLt with ⟨_, _, _, _, hctors⟩
              exact (hctors cw (Array.mem_toList_iff.mpr (Array.getElem_mem hcLt))).1
            fsteps_straight
            refine wp_join_state (ts := [i64]) (fun nm' : BitVec 64 => (nm', ()))
              (fun nm' m' => m' = mI ∧ DtNextMaskOk in0 dtWordOff ph.n_dt.toNat dts inhabMask nm')
              (fun _ nm' m' h => by
                rcases h with ⟨hmEq1, hnm'Ok⟩; subst hmEq1; dsimp only [Blocks.get]
                have hpNext := dt_pcur_next (nDt := ph.n_dt) (pCur := pCur) (nSelsW := nSelsW)
                  hcwFitDt hnsEq
                have hcSucc : (c + 1#32).toNat = c.toNat + 1 :=
                  bv32_succ_of_lt_u32 (hncNat ▸ hcLt)
                fsteps_straight
                exact ihI (nm', pCur + (2 : Val i64) + BitVec.setWidth 64 nSelsW, c + 1#32, ()) m'
                  (by dsimp only; rw [hcSucc]; exact nat_lt_sub_succ hcLt)
                  ⟨rfl, by rw [hpNext]; exact (dtCtorsAt_pos_le hcrestAt).1,
                    by rw [hcSucc]; exact hcLt, by rw [hpNext, hcSucc]; exact hcrestAt, hnm'Ok⟩)
              (fun J1 hJ1 => by
                fguard_split _ _
                · refine wp_join_state (ts := [i64]) (fun nm' : BitVec 64 => (nm', ()))
                    (fun nm' m' => m' = mI ∧
                      DtNextMaskOk in0 dtWordOff ph.n_dt.toNat dts inhabMask nm')
                    (fun _ nm' m' h => by fsteps_straight; exact hJ1 nm' m' h)
                    (fun J2 hJ2 => by
                      fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val]
                      apply hCtorInhab
                      refine ⟨mode, in0, nDeclsW.toNat, R, hpfm, hfit, hsymOk, rfl, rfl,
                        ⟨dts, hdec, hdtsSz, hndLe64, hctorsPos⟩, hcsLt, hhm.elim,
                          fun rIn hrIn01 hrInOk => ?_⟩
                      fguard_split hrInNe _
                      · have hcwInhab : RawDtCtorInhab in0 dtWordOff ph.n_dt.toNat cw.ctorSym.toNat
                          inhabMask := hctorNat ▸ hrInOk (hrIn01.resolve_left hrInNe)
                        fsteps_straight
                        refine hJ2 (nm ||| (1#64 <<< (rd.toNat % 64))) mI ⟨rfl, fun i hi hbit => ?_⟩
                        rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hrdLt hdtsLe64)] at hbit
                        rcases (bv64_bit_or_shl nm (Nat.lt_of_lt_of_le hi hdtsLe64)).mp hbit with
                          hprev | heq
                        · exact hnmOk i hi hprev
                        · right; subst heq
                          exact ⟨cw, Array.mem_toList_iff.mpr (Array.getElem_mem hcLt), hcwInhab⟩
                      · fsteps_straight; exact hJ2 nm mI ⟨rfl, hnmOk⟩)
                · fsteps_straight; exact hJ1 nm mI ⟨rfl, hnmOk⟩)
          · have hcGe : dw.ctors.size ≤ c.toNat := by
              change nCtorsW.toNat ≤ c.toNat at hcgeB; rwa [hncNat] at hcgeB
            have hdropNil : dw.ctors.toList.drop c.toNat = [] :=
              List.drop_eq_nil_iff.mpr (by rw [Array.length_toList]; exact hcGe)
            rw [hdropNil] at hcremAt
            have hpMid : pCur.toNat = mid := hcremAt.1.symm
            have hrpLtMid : rpos.toNat < mid :=
              Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2))
                (dtCtorsAt_pos_le hctAt).1
            have hmidLe : mid ≤ ph.n_dt.toNat := (dtDeclsAt_pos_le hrestAt).1
            have hrdSucc := bv64_succ_of_lt64 hrdLt hdtsLe64
            fsteps_straight
            exact ihR (nm, pCur, rd + 1#64, ()) mI
              (by dsimp only; rw [hpMid]; exact nat_sub_lt_of_lt hrpLtMid hmidLe)
              ⟨rfl, by rw [hpMid]; exact hmidLe, by rw [hrdSucc]; exact hrdLt,
                by rw [hpMid, hrdSucc]; exact hrestAt, hnmOk⟩
        · have hrSucc := bv64_succ_of_lt64 hrLt hdtsLe64
          have hms := dt_masks_step hmaskR hmasksOk hnextOk
          fsteps_straight
          exact ihD (nextMask, round + 1#64, ()) mR
            (by dsimp only; rw [hrSucc]; exact nat_lt_sub_succ hrLt)
            ⟨rfl, by rw [hrSucc]; exact hrLt,
              (fun r => if r = round.toNat + 1 then nextMask else masks r),
              by rw [hms.1, hmask0], by rw [hrSucc]; exact hms.2.1,
              by rw [hrSucc]; exact hms.2.2⟩
      · have hrGe : dts.size ≤ round.toNat := by rwa [hdtsSz]
        have hrEq : round.toNat = dts.size := Nat.le_antisymm hrLe hrGe
        have hmaskEnd : masks dts.size = inhabMask := hrEq ▸ hmaskR
        have mkFinal : (∀ i < dts.size, ((inhabMask >>> i) &&& 1#64) = 1#64) → Q (1#64, ()) mD :=
          fun hall => hhQ.elim 1#64 (Or.inr rfl) fun _ =>
            ⟨dts, hdec, hdtsLe64, hallSortsDecl, hallDeclsOk, masks, hmask0,
              fun r hr => hmasksOk r (hrEq.symm ▸ hr), fun i hi => hmaskEnd ▸ hall i hi⟩
        fguard_split hzeroEq _
        · have hnd0 : dts.size = 0 := by rw [hdtsSz, hzeroEq]; rfl
          fsteps_straight; exact mkFinal fun i hi => absurd (hnd0 ▸ hi) (Nat.not_lt_zero _)
        · fguard_split h64Eq hne64Bv
          · have hnd64 : dts.size = 64 := by rw [hdtsSz, h64Eq]; rfl
            refine wp_join_state (ts := [i64]) (fun r : BitVec 64 => (r, ()))
              (fun r m' => m' = mD ∧ Q (r, ()) mD)
              (fun _ r m' h => by rcases h with ⟨hm', hq⟩; subst hm'; fsteps_straight; exact hq)
              (fun JT hJT => by
                fguard_split hall _
                · fsteps_straight
                  exact hJT 1#64 mD ⟨rfl,
                    mkFinal fun i hi => by rw [hall]; exact bv64_bit_allOnes (hnd64 ▸ hi)⟩
                · fsteps_straight; exact hJT 0#64 mD ⟨rfl, herr0⟩)
          · have hne64 : dts.size ≠ 64 := fun h =>
              hne64Bv (BitVec.eq_of_toNat_eq (by rw [← hdtsSz, h]; rfl))
            have hlt64 : dts.size < 64 := Nat.lt_of_le_of_ne hdtsLe64 hne64
            refine wp_join_state (ts := [i64]) (fun r : BitVec 64 => (r, ()))
              (fun r m' => m' = mD ∧ Q (r, ()) mD)
              (fun _ r m' h => by rcases h with ⟨hm', hq⟩; subst hm'; fsteps_straight; exact hq)
              (fun JT hJT => by
                fguard_split hmaskB _
                · have hmaskEq : inhabMask = (1#64 <<< dts.size) - 1#64 := by
                    rw [Nat.mod_eq_of_lt (hdtsSz ▸ hlt64), ← hdtsSz] at hmaskB; exact hmaskB
                  fsteps_straight
                  exact hJT 1#64 mD ⟨rfl,
                    mkFinal fun i hi => by rw [hmaskEq]; exact bv64_bit_mask_lt hlt64 hi⟩
                · fsteps_straight; exact hJT 0#64 mD ⟨rfl, herr0⟩)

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
      rw [BitVec.getLsbD_ofNat]
      have hpow : 2 ^ 32 ≤ 2 ^ (32 + b) := Nat.pow_le_pow_right (by decide) (Nat.le_add_right 32 b)
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow,
        Nat.div_eq_of_lt (Nat.lt_of_lt_of_le ha hpow)]
    have hlt64 : 32 + b < 64 := Nat.add_lt_add_left hb 32
    have hge32 : ¬ (32 + b < 32) := Nat.not_lt_of_ge (Nat.le_add_right 32 b)
    have hsub : 32 + b - 32 = b := Nat.add_sub_cancel_left 32 b
    simp only [hlt64, hge32, hsub, ha0, decide_true, decide_false, Bool.not_false,
      Bool.true_and, Bool.or_false]
  · have ht0 : t.getLsbD b = false := by
      rw [BitVec.getLsbD]
      have hpow : 2 ^ 32 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hb)
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow,
        Nat.div_eq_of_lt (Nat.lt_of_lt_of_le ht hpow)]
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
    simp [hb, Nat.lt_trans hb (by decide : 32 < 64)]
  rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]

public theorem extSortPack_inj {s1 s2 : SmtSort}
    (h1 : ExtSortOk s1) (h2 : ExtSortOk s2) (heq : extSortPack s1 = extSortPack s2) : s1 = s2 := by
  have hlo (tag : BitVec 64) {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
      (h : ((tag <<< 32) ||| BitVec.ofNat 64 a) = ((tag <<< 32) ||| BitVec.ofNat 64 b)) : a = b :=
        by
    have h1 := congrArg (fun v : BitVec 64 => (BitVec.setWidth 32 v).toNat) h
    rw [bv64_tag_or_lo ha, bv64_tag_or_lo hb] at h1; exact h1
  cases s1 <;> cases s2 <;> simp only [ExtSortOk] at h1 h2 <;> dsimp only [extSortPack] at heq
  all_goals first
    | rfl | exact False.elim h1 | exact False.elim h2 | exact absurd heq (by decide)
    | exact congrArg _ (hlo _ h1 h2 heq)
    | (exfalso; have hhi := congrArg (fun v : BitVec 64 => v >>> 32) heq;
       try rw [bv64_tag_or_hi (by decide) h1] at hhi
       try rw [bv64_tag_or_hi (by decide) h2] at hhi
       exact absurd hhi (by decide))

private theorem extSortPack_dt_of_hi {s : SmtSort} (hs : ExtSortOk s)
    (hhi : (extSortPack s >>> 32) = 9#64) :
    s = .dt (BitVec.setWidth 32 (extSortPack s)).toNat := by
  cases s <;> simp only [ExtSortOk] at hs <;> dsimp only [extSortPack] at hhi ⊢
  all_goals first
    | exact False.elim hs
    | (try rw [bv64_tag_or_hi (by decide) hs] at hhi
       exact absurd hhi (by decide))
    | (rw [bv64_tag_or_lo hs])

private theorem smtSort_beq_self (s : SmtSort) : (s == s) = true :=
  beq_iff_eq.mpr rfl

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

private theorem natListNodupB_of_nodup : ∀ {xs : List Nat}, xs.Nodup → natListNodupB xs = true
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.nodup_cons] at h
    unfold natListNodupB
    simp [h.1, natListNodupB_of_nodup h.2]

private theorem nodup_of_count_eq_one {xs : List Nat}
    (h : ∀ x ∈ xs, xs.count x = 1) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    rw [List.nodup_cons]
    have ha : (a :: rest).count a = 1 := h a (List.mem_cons_self ..)
    rw [List.count_cons_self] at ha
    have ha0 : rest.count a = 0 := Nat.succ.inj ha
    refine ⟨fun hmem => Nat.ne_of_gt (List.count_pos_iff.mpr hmem) ha0, ih fun x hx => ?_⟩
    have hx1 : (a :: rest).count x = 1 := h x (List.mem_cons_of_mem a hx)
    have hne : x ≠ a := fun heq => Nat.ne_of_gt (List.count_pos_iff.mpr (heq ▸ hx)) ha0
    have hbeq : (a == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm hne)
    rw [List.count_cons, hbeq] at hx1; simpa using hx1

private theorem rawDtFindDeclIdx_go_sound {in0 : List UInt8} {wantDtId : Nat}
    {ph : ProbHeader} {i : Nat} {ds : List DtDeclWire} {res : BitVec 64}
    (hgo : rawDtFindDeclIdx.go in0 wantDtId ph i ds = res)
    (hne : res ≠ 0xFFFFFFFFFFFFFFFF#64) (hi : i + ds.length < 2 ^ 64) :
    ∃ (k : Nat) (hk : k < ds.length),
      res = BitVec.ofNat 64 (i + k) ∧
      (ds[k]'hk).sortId.toNat < ph.nSorts.toNat ∧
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
  have hy := hyM cw.ctorSym.toNat hcsLt'
  dsimp only at hy
  rcases hcsPair : syms[cw.ctorSym.toNat]'hcsLt' with ⟨kind, fsig⟩
  rw [hcsPair] at hy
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
    intro k hk
    induction hrem : cw.selSyms.size - k generalizing k with
    | zero =>
      have heq : cw.selSyms.size = k := Nat.le_antisymm (Nat.sub_eq_zero_iff_le.mp hrem) hk
      have h1 : cw.selSyms.toList.drop k = [] :=
        List.drop_eq_nil_iff.mpr (by rw [Array.length_toList, heq]; exact Nat.le_refl _)
      have h2 : fsig.args.drop k = [] :=
        List.drop_eq_nil_iff.mpr (by rw [hlenEq, heq]; exact Nat.le_refl _)
      rw [h1, h2]; rfl
    | succ r ih =>
      have hkLt : k < cw.selSyms.size := Nat.sub_pos_iff_lt.mp (hrem ▸ Nat.succ_pos r)
      have hkLtA : k < fsig.args.length := hlenEq.symm ▸ hkLt
      rw [List.drop_eq_getElem_cons (by simpa using hkLt), List.drop_eq_getElem_cons hkLtA]
      dsimp only [validateDtCtorWire?.checkSels]
      rcases hsels k hkLt with ⟨hssLt, _, hsk, hsar, hsargSp, hsretSp⟩
      have hssLt' : (cw.selSyms[k]'hkLt).toNat < syms.size := hysz.symm ▸ hssLt
      have hys := hyM _ hssLt'
      dsimp only at hys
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
            have h0 : selSig.args[0]'h0Lt = a := by simp [hxs]
            rw [← h0, hsargDt]
          | cons _ _ => rw [hxs] at hsLen1; simp at hsLen1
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
      have hgetSel : syms[(cw.selSyms.toList[k]'(by simpa using hkLt)).toNat]? =
          some (selKind, selSig) := by
        have hidxEq : (cw.selSyms.toList[k]'(by simpa using hkLt)).toNat =
          (cw.selSyms[k]'hkLt).toNat := rfl
        rw [hidxEq, Array.getElem?_eq_getElem hssLt']; exact congrArg some hselPair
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
  have hchk0 := hcheckSels 0 (Nat.zero_le _)
  simp only [List.drop_zero] at hchk0
  have hb1 : (kind != .ctorSym) = false := by rw [hkindEq]; rfl
  have hb2 : (SmtSort.dt dtId != SmtSort.dt dtId) = false := by
    change (!(SmtSort.dt dtId == SmtSort.dt dtId)) = false; rw [smtSort_beq_self]; rfl
  have hb3 : (fsig.ret != SmtSort.dt dtId) = false := by rw [hretDt]; exact hb2
  have hb4 : (fsig.args.length != cw.selSyms.size) = false := by rw [hlenEq]; simp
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
    intro i hi
    rcases hallDecls i hi with ⟨_, hsid, htag, _, _⟩
    have hsid' : (dts[i]'hi).sortId.toNat < sorts.size := hssz.symm ▸ hsid
    refine ⟨hsid', ?_⟩
    have hm : rawSortPack in0 in0 (probHdrAt in0).toWire.nSorts.toNat (dts[i]'hi).sortId.toNat =
        extSortPack (sorts[(dts[i]'hi).sortId.toNat]'hsid') ∧
        ExtSortOk (sorts[(dts[i]'hi).sortId.toNat]'hsid') := by
      rcases hsM _ hsid' with ⟨h4, _⟩ | ⟨_, h1, h2⟩
      · rw [htag] at h4; exact absurd h4 (by decide)
      · exact ⟨h1, h2⟩
    have hhi : (extSortPack (sorts[(dts[i]'hi).sortId.toNat]'hsid') >>> 32) = 9#64 := by
      rw [← hm.1]; exact htag
    have hdt := extSortPack_dt_of_hi hm.2 hhi
    rwa [← hm.1] at hdt
  have hextract : ∀ (rem : Nat) (hrem : rem ≤ dts.size),
      let k := dts.size - rem
      ∃ specs : List (Nat × List (List SmtSort)),
        extractValidatedDtWires? sorts syms (dts.toList.drop k) = some specs ∧
        ∃ hlen : specs.length = rem,
        ∀ j (hj : j < rem),
          DtSpecEntryOk in0 sorts (dts[k + j]'(nat_add_sub_lt hrem hj))
            (specs[j]'(hlen.symm ▸ hj)) := by
    intro rem
    induction rem with
    | zero =>
      intro _
      have hnil : dts.toList.drop (dts.size - 0) = [] := by rw [List.drop_eq_nil_iff]; simp
      dsimp only; rw [hnil]; exact ⟨[], rfl, rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ r ih =>
      intro hrem
      dsimp only
      let k := dts.size - (r + 1)
      have hkLt : k < dts.size := nat_sub_succ_lt hrem
      have hkNext : dts.size - r = k + 1 := nat_sub_eq_succ hrem
      have hdrop : dts.toList.drop (dts.size - (r + 1)) =
          (dts[k]'hkLt) :: dts.toList.drop (k + 1) :=
        List.drop_eq_getElem_cons (by simpa using hkLt)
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
        intro rc
        induction rc with
        | zero =>
          intro _
          have hnil : dw.ctors.toList.drop (dw.ctors.size - 0) = [] :=
            by rw [List.drop_eq_nil_iff]; simp
          dsimp only; rw [hnil]; exact ⟨[], rfl, rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
        | succ rc' ihc =>
          intro hrc
          dsimp only
          let c := dw.ctors.size - (rc' + 1)
          have hcLt : c < dw.ctors.size := nat_sub_succ_lt hrc
          have hcNext : dw.ctors.size - rc' = c + 1 := nat_sub_eq_succ hrc
          have hdropC : dw.ctors.toList.drop (dw.ctors.size - (rc' + 1)) =
              (dw.ctors[c]'hcLt) :: dw.ctors.toList.drop (c + 1) :=
            List.drop_eq_getElem_cons (by simpa using hcLt)
          rw [hdropC, List.mapM_cons]
          rcases validateDtCtorWire_of_rawDtCtorOk hmatch hsid' hsortEq
            (hctorsOk (dw.ctors[c]'hcLt) (Array.mem_toList_iff.mpr (Array.getElem_mem hcLt)))
            with ⟨args, hval, hargsOk⟩
          rcases ihc (Nat.le_of_succ_le hrc) with ⟨restA, hmapRest, hrestLen, hrestAt⟩
          have hmapRest' : (dw.ctors.toList.drop (c + 1)).mapM
              (validateDtCtorWire? sorts syms dw.sortId (declDtId k hkLt)) = some restA := by
            simpa [hcNext] using hmapRest
          refine ⟨args :: restA, by
            dsimp only [dw] at hval hmapRest' ⊢
            rw [hval, hmapRest']; rfl, by simp [hrestLen], fun j hj => ?_⟩
          cases j with
          | zero => simpa using hargsOk
          | succ j' =>
            have h1 := hrestAt j' (Nat.lt_of_succ_lt_succ hj)
            have hidx : dw.ctors.size - rc' + j' = c + (j' + 1) := nat_sub_add_succ hrc
            simpa [hidx] using h1
      rcases hmapC dw.ctors.size (Nat.le_refl _) with ⟨ctorArgLists, hmapAll, hcalLen, hcalAt⟩
      simp only [Nat.sub_self, List.drop_zero, Nat.zero_add] at hmapAll hcalAt
      rcases ih (Nat.le_of_succ_le hrem) with ⟨tailSpecs, htailDec, htailLen, htailAt⟩
      have htailDec' : extractValidatedDtWires? sorts syms (dts.toList.drop (k + 1)) =
        some tailSpecs := by simpa [hkNext] using htailDec
      have hneEmpty : (dts[k]'hkLt).ctors.isEmpty = false := by
        simp [Array.isEmpty, Nat.ne_of_gt hposC]
      refine ⟨(declDtId k hkLt, ctorArgLists) :: tailSpecs, ?_, by simp [htailLen], fun j hj => ?_⟩
      · dsimp only [extractValidatedDtWires?]
        rw [ite_eq_right (by rw [hneEmpty]; decide), Array.getElem?_eq_getElem hsid', hsortEq]
        dsimp only [bind, Bind.bind, Option.bind]
        rw [hmapAll]; dsimp only [bind, Bind.bind, Option.bind]
        rw [htailDec']
      · cases j with
        | zero =>
          refine ⟨rfl, by simpa using hcalLen, fun c hc => ?_⟩
          have h1 := hcalAt c hc; simpa using h1
        | succ j' =>
          have h1 := htailAt j' (Nat.lt_of_succ_lt_succ hj)
          have hidx : dts.size - r + j' = k + (j' + 1) := nat_sub_add_succ hrem
          simpa [hidx] using h1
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
  have hdeclLen : declaredDts.length = dts.size := by simp [declaredDts, hspecsLen]
  have hdeclGet : ∀ i (hi : i < dts.size), declaredDts[i]'(hdeclLen.symm ▸ hi) = declDtId i hi :=
    fun i hi => by simp only [declaredDts, List.getElem_map]; exact (hspecsAt i hi).1
  -- (1) `allDtSortsDeclared = true`
  have hallDtDeclared :
      (sorts.toList.all fun s =>
        match s with
        | .dt d => declaredDts.contains d
        | _ => true) = true := by
    rw [List.all_eq_true]
    intro s hsMem
    rcases List.getElem_of_mem hsMem with ⟨idx, hidx, rfl⟩
    have hidx' : idx < sorts.size := by simpa using hidx
    have hgetL : sorts.toList[idx]'hidx = sorts[idx]'hidx' := rfl
    rw [hgetL]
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
      have hk' : k < dts.size := by simpa using hk
      have hmem : d ∈ declaredDts := by
        have hget : declaredDts[k]'(hdeclLen.symm ▸ hk') = d := by rw [hdeclGet k hk']; exact hkd
        rw [← hget]; exact List.getElem_mem (hdeclLen.symm ▸ hk')
      exact List.contains_iff_mem.mpr hmem
    | _ => rfl
  -- (2) `natListNodupB declaredDts = true`
  have hdeclNodup : natListNodupB declaredDts = true := by
    apply natListNodupB_of_nodup; apply nodup_of_getElem_inj
    intro i j hi hj heq
    have hi' : i < dts.size := hdeclLen ▸ hi
    have hj' : j < dts.size := hdeclLen ▸ hj
    rw [hdeclGet i hi', hdeclGet j hj'] at heq
    have hfi : rawDtFindDeclIdx in0 dtWordOff nDt (declDtId i hi') = BitVec.ofNat 64 i :=
      (hallDecls i hi').2.2.2.1
    have hfj : rawDtFindDeclIdx in0 dtWordOff nDt (declDtId j hj') = BitVec.ofNat 64 j :=
      (hallDecls j hj').2.2.2.1
    rw [heq] at hfi
    have hn := congrArg BitVec.toNat (hfi.symm.trans hfj)
    rw [bv64_ofNat_toNat_of_lt (Nat.lt_trans hi' hdtsLt64),
      bv64_ofNat_toNat_of_lt (Nat.lt_trans hj' hdtsLt64)] at hn
    exact hn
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
          cw.selSyms.toList.map UInt32.toNat)).count x =
        allFlat.count x := by
      intro x
      rw [List.count_append]; dsimp only [allFlat]
      induction dts.toList with
      | nil => simp
      | cons dw dr ih =>
        simp only [List.flatMap_cons, List.count_append]
        have hdw : (dw.ctors.toList.map fun cw => cw.ctorSym.toNat).count x +
            (dw.ctors.toList.flatMap fun cw => cw.selSyms.toList.map UInt32.toNat).count x =
            (dw.ctors.toList.flatMap fun cw =>
              cw.ctorSym.toNat :: cw.selSyms.toList.map UInt32.toNat).count x := by
          induction dw.ctors.toList with
          | nil => simp
          | cons cw cr ihc =>
            simp only [List.map_cons, List.flatMap_cons, List.count_cons, List.count_append]
            rw [← ihc]
            generalize (if (cw.ctorSym.toNat == x) = true then 1 else 0) = a
            rw [Nat.add_comm _ a, Nat.add_add_add_comm, Nat.add_comm a]
        rw [Nat.add_add_add_comm, hdw, ih]
    apply natListNodupB_of_nodup; apply nodup_of_count_eq_one
    intro x hx
    rw [hcountEq x]
    have hmemFlat : x ∈ allFlat := List.count_pos_iff.mp
      (by rw [← hcountEq x]; exact List.count_pos_iff.mpr hx)
    rw [← rawDtSymUses_eq_count in0 dtWordOff nDt x dts hdec]
    dsimp only [allFlat] at hmemFlat; rw [List.mem_flatMap] at hmemFlat
    rcases hmemFlat with ⟨dw, hdwMem, hcwMem⟩
    rcases List.getElem_of_mem hdwMem with ⟨di, hdi, rfl⟩
    have hdi' : di < dts.size := by simpa using hdi
    rw [List.mem_flatMap] at hcwMem
    rcases hcwMem with ⟨cw, hcwIn, hxIn⟩
    have hcwOk := (hallDecls di hdi').2.2.2.2 cw hcwIn
    simp only [List.mem_cons, List.mem_map] at hxIn
    rcases hxIn with rfl | ⟨sel, hselMem, rfl⟩
    · exact hcwOk.2.1
    · rcases List.getElem_of_mem hselMem with ⟨sj, hsj, rfl⟩
      exact (hcwOk.2.2.2.2.2 sj (by simpa using hsj)).2.1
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
      have hci' : ci < (dts[i]'hi).ctors.size := by simpa using hci
      rcases hspecsAt i hi with ⟨_, hspIlen, hspIctors⟩
      have hargsInfo := hspIctors ci hci'
      have hcwOk := (hallDecls i hi).2.2.2.2 ((dts[i]'hi).ctors[ci]'hci')
        (Array.mem_toList_iff.mpr (Array.getElem_mem hci'))
      rw [List.any_eq_true]
      refine ⟨(specs[i]'(hspecsLen.symm ▸ hi)).2[ci]'(hspIlen.symm ▸ hci'),
        List.getElem_mem (hspIlen.symm ▸ hci'), ?_⟩
      rw [List.all_eq_true]
      intro argS hargMem
      rcases List.getElem_of_mem hargMem with ⟨aj, haj, rfl⟩
      rcases hargsInfo.2 aj haj with ⟨has, hargEq⟩
      let argSid := u32AtBytes in0 ((probHdrAt in0).toWire.layout.poolOff / 4 +
        (symRecAt in0 (64 + 16 * ((probHdrAt in0).toWire.nSorts.toNat +
          ((dts[i]'hi).ctors[ci]'hci').ctorSym.toNat))).arg_pool_off.toNat + aj)
      have has' : argSid < sorts.size := has
      suffices hS : sortInhabitedWith declaredDts inhab (sorts[argSid]'has') = true by
        simpa [hargEq] using hS
      have hajLtAr : aj < ((symRecAt in0 (64 + 16 * ((probHdrAt in0).toWire.nSorts.toNat +
          ((dts[i]'hi).ctors[ci]'hci').ctorSym.toNat))).kind_arity >>> 8).toNat := by
        rw [hcwOk.2.2.2.1, ← hargsInfo.1]; exact haj
      rcases hcwInhab aj hajLtAr with ⟨leafSid, hunw, hleafOk⟩
      have hrecInhab : ∀ (sid : Nat) (hsid : sid < sorts.size),
          rawUnwrapArraySort in0 (probHdrAt in0).toWire.nSorts.toNat sid = some leafSid →
          sortInhabitedWith declaredDts inhab (sorts[sid]'hsid) = true := by
        intro sid
        induction sid using Nat.strongRecOn with
        | ind sid ihS =>
          intro hsid hunwS
          rcases hsM sid hsid with ⟨h4, _, hb, harrEq⟩ | ⟨hne4, h1, h2⟩
          · rw [harrEq]; dsimp only [sortInhabitedWith]
            unfold rawUnwrapArraySort at hunwS
            simp only [h4, ↓reduceIte, hb, ↓reduceDIte] at hunwS
            exact ihS _ hb (Nat.lt_trans hb hsid) hunwS
          · unfold rawUnwrapArraySort at hunwS
            simp only [hne4, ↓reduceIte, Option.some.injEq] at hunwS
            subst hunwS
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
              have hdk' : dk < dts.size := by simpa using hdk
              have hidxNat : (rawDtFindDeclIdx in0 dtWordOff nDt d).toNat = dk := by
                rw [rawDtFindDeclIdx_eq_go in0 dtWordOff nDt d dts hdec, hidxEq,
                  Nat.zero_add, bv64_ofNat_toNat_of_lt (Nat.lt_trans hdk' hdtsLt64)]
              rw [hidxNat] at hciIn'
              have hinInhab : inhab.contains d = true := by
                have hc1 := hcov dk hdk' hciIn'.2
                rwa [show declDtId dk hdk' = d from hdkd] at hc1
              have hmemDecl : d ∈ declaredDts := by
                have hget : declaredDts[dk]'(hdeclLen.symm ▸ hdk') = d := by
                  rw [hdeclGet dk hdk']; exact hdkd
                rw [← hget]; exact List.getElem_mem (hdeclLen.symm ▸ hdk')
              dsimp only [sortInhabitedWith]
              rw [List.contains_iff_mem.mpr hmemDecl, hinInhab]; rfl
            | array _ _ => rw [hst] at h2; exact absurd h2 (by simp [ExtSortOk])
            | _ => rfl
      exact hrecInhab argSid has' hunw
    have hfix : ∀ (k r : Nat) (inhab : List Nat), r + k = dts.size →
        (∀ i (hi : i < dts.size), ((masks r >>> i) &&& 1#64) = 1#64 →
          inhab.contains (declDtId i hi) = true) →
        ∀ i (hi : i < dts.size), ((masks (r + k) >>> i) &&& 1#64) = 1#64 →
          (computeInhabitedDtIds declaredDts specs k inhab).contains (declDtId i hi) = true := by
      intro k
      induction k with
      | zero => intro r inhab _ hcov i hi hm; exact hcov i hi hm
      | succ k' ih =>
        intro r inhab hrk hcov
        dsimp only [computeInhabitedDtIds]
        let newly := specs.filterMap fun p =>
          if inhab.contains p.1 then none
          else if p.2.any (fun args => args.all (sortInhabitedWith declaredDts inhab)) then
            some p.1
          else none
        have hmemNew : ∀ (r' : Nat), r' < dts.size →
            (∀ i (hi : i < dts.size), ((masks r' >>> i) &&& 1#64) = 1#64 →
              inhab.contains (declDtId i hi) = true) →
            ∀ i (hi : i < dts.size),
              (∃ cw ∈ (dts[i]'hi).ctors.toList,
                RawDtCtorInhab in0 dtWordOff nDt cw.ctorSym.toNat (masks r')) →
              inhab.contains (declDtId i hi) ≠ true → declDtId i hi ∈ newly := by
          intro r' hr' hcov' i hi hnew hmem
          dsimp only [newly]; rw [List.mem_filterMap]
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
            intro t
            induction t with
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
    rw [List.all_eq_true]
    intro d hdMem
    rcases List.getElem_of_mem hdMem with ⟨i, hi, rfl⟩
    have hi' : i < dts.size := hdeclLen ▸ hi
    rw [hdeclGet i hi', hspecsLen]
    refine hfix dts.size 0 [] (Nat.zero_add _) (fun j hj hm => ?_) i hi'
      (by simpa using hmasksEnd i hi')
    rw [hmask0] at hm; simp at hm
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨hallDtDeclared, hdeclNodup⟩, hsymsNodup⟩, hallInhab⟩

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
