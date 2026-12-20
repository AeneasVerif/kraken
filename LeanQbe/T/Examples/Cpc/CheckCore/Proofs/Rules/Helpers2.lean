/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Rules
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.ValidateExt
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.CpcWpKit
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.ExtDtWalk
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalcExt.SubExpr

/-!
# FrameCalc WP Proofs: Algebraic Datatype Rules (`Cpc.CheckCore.Proofs.Rules.Helpers2`)

Proves `<= std3` (`set_option framecalc.check true`, `0` warnings)
FrameCalc WP soundness for the 6 datatype rule checkers of `Cpc.CheckCore.Src.Rules`:
`cpc_dt_find_ctor_wp`, `cpc_dt_find_pair_wp`, `cpc_dt_term_ctor_wp`,
`cpc_check_dt_split_wp`, `cpc_check_dt_core_wp`, and `cpc_check_dt_cycle_wp`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Rules

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head LeanQbe.T.FC.RegionBytes
open LeanQbe.T.FC.Index64 LeanQbe.T.FC.BytesU32 LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Cpc.SmtLib2 LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.Cpc.CheckCore.Src LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Src.ValidateExt LeanQbe.T.Examples.Cpc.CheckCore.Src.Rules
open LeanQbe.T.Examples.Cpc.CheckCore.Spec LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.ValidateExt LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
open scoped LeanQbe.T.FC

private theorem sep_l2r {A B C : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ B ⋆ C) m) :
    (A ⋆ (B ⋆ C)) m := by rw [sep_assoc] at h; exact h
private theorem sep_swap_l2r {A B C : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ B ⋆ C) m) :
    (B ⋆ (A ⋆ C)) m := by rw [sep_comm A B, sep_assoc] at h; exact h
private theorem sep_un_work {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : ((A ⋆ B ⋆ C) ⋆ D) m) : (A ⋆ B ⋆ (C ⋆ D)) m := by rw [sep_assoc] at h; exact h
private theorem sep_un_work_b {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : ((A ⋆ B ⋆ C) ⋆ D) m) : (B ⋆ (A ⋆ (C ⋆ D))) m := sep_swap_l2r (sep_un_work h)

private theorem symKind_toUInt8_of_ofUInt8? {b : UInt8} {sk : SymKind}
    (h : SymKind.ofUInt8? b = some sk) : sk.toUInt8 = b := by
  rcases b with ⟨⟨n, _⟩⟩
  match n with
  | 0 | 1 | 2 | 3 => cases h; rfl
  | _ + 4 => cases h

/-! ## 1. Pure `Nat`, `PROB.DT`, `RawDagCtx`, `BitVec`, & Call/Load Helpers -/
private theorem nat_lt_of_add_le {a b c : Nat} (h : a + b ≤ c) (hb : 0 < b) : a < c :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hb) h
private theorem nat_add_lt_of_add_le {a b k c : Nat} (hk : k < b) (h : a + b ≤ c) : a + k < c :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk a) h
private theorem nat_sub_lt_succ {n a : Nat} (h : a < n) : n - (a + 1) < n - a :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self a)
private theorem nat_eq_of_lt_succ {i j : Nat} (h1 : i < j + 1) (h2 : ¬ i < j) : i = j :=
  Nat.le_antisymm (Nat.le_of_lt_succ h1) (Nat.le_of_not_lt h2)
private theorem nat_succ_add_pred {a b n : Nat} (h : a + (b + 1) = n) : a + 1 + b = n := by
  rw [Nat.add_right_comm]; exact h
private theorem nat_len_le_pow64 {p : BitVec 64} {n : Nat} (h : p.toNat + n < 2 ^ 64) :
    n ≤ 2 ^ 64 := Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left n p.toNat) h)
private theorem nat_lt_pow64_of_lt32 {a : Nat} (h : a < 2 ^ 32) : a < 2 ^ 64 :=
  Nat.lt_trans h (by decide)
private theorem nat_add_lt_pow64_of_lt32 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    a + b < 2 ^ 64 := Nat.lt_trans (Nat.add_lt_add ha hb) (by decide)
private theorem nat_mul4_add_lt {d n m : Nat} (hb : 4 * (d + m) ≤ n) {i : Nat} (hi : i < m) :
    4 * (d + i) + 4 ≤ n := by
  have h1 : d + i + 1 ≤ d + m :=
    Nat.add_assoc d i 1 ▸ Nat.add_le_add_left (Nat.succ_le_of_lt hi) d
  exact (Nat.mul_add 4 (d + i) 1).symm ▸ Nat.le_trans (Nat.mul_le_mul_left 4 h1) hb
private theorem crem_nil_absurd {c n : Nat} (hlt : c < n)
    (hlen : c + ([] : List DtCtorWire).length = n) : False := by
  rw [List.length_nil, Nat.add_zero] at hlen; exact Nat.lt_irrefl _ (hlen ▸ hlt)
private theorem crem_cons_absurd {c n : Nat} {cw : DtCtorWire} {crest : List DtCtorWire}
    (hge : n ≤ c) (hlen : c + (cw :: crest).length = n) : False :=
  Nat.lt_irrefl _ (hlen ▸ Nat.lt_of_le_of_lt hge (Nat.lt_add_of_pos_right (Nat.succ_pos _)))
private theorem rawProbFramedMode2_of_rawProbFramed {in0 : List UInt8}
    (hpf : RawProbFramed in0) : RawProbFramedMode 2#64 in0 :=
  ⟨hpf, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
private theorem decodeDtTable_of_dtDeclsWf {p : Prob} (hwf : Wire.DtDeclsWf p) :
    ∃ dts : Array DtDeclWire,
      decodeDtTable? p.dt = some dts ∧ DtDeclsAt p.dt 0 dts.toList p.dt.size := by
  rcases hwf with ⟨_, _, _, _, hdtB⟩; unfold dtDeclsWfWithTablesB at hdtB
  cases hdec : decodeDtTable? p.dt with
  | none => simp [hdec] at hdtB
  | some dts => exact ⟨dts, rfl, dtDeclsAt_of_decodeDtTable p.dt dts hdec⟩
private theorem prob_dt_setup {in0Ptr : BitVec 64} {in0 : List UInt8} {p : Prob}
    {rom : List UInt8} (hsp : splitIn0 in0 = some (p, rom)) :
    64 ≤ in0.length ∧ p.dt.size = (probHdrAt in0).n_dt.toNat ∧ p.dt.size < 2 ^ 32 ∧
    in0Ptr + BitVec.ofNat 64 (probHdrAt in0).toWire.layout.dtOff =
      in0Ptr + BitVec.ofNat 64 (4 * (p.header.layout.dtOff / 4)) ∧
    4 * (p.header.layout.dtOff / 4 + p.dt.size) ≤ in0.length ∧
    ∀ i (hi : i < p.dt.size),
      BitVec.ofNat 32 (u32AtBytes in0 (p.header.layout.dtOff / 4 + i)) = (p.dt[i]'hi).toBitVec := by
  rcases probHeader_of_splitIn0 hsp with ⟨hpHdr, h64⟩
  rcases eq_append_of_splitIn0 hsp with ⟨hpWf, _, _⟩
  rcases prob_dt_eq_u32AtBytes hsp with ⟨hmod4, hbnd, hget⟩
  have hdtSz : p.dt.size = (probHdrAt in0).n_dt.toNat := by
    unfold Prob.WellFramed Prob.wellFramedB at hpWf
    simp only [Bool.and_eq_true, beq_iff_eq] at hpWf
    have h1 := hpWf.1.1.2; rw [hpHdr] at h1; exact h1
  have hdtOff4 : p.header.layout.dtOff = 4 * (p.header.layout.dtOff / 4) := by
    have h := (Nat.div_add_mod p.header.layout.dtOff 4).symm; rw [hmod4, Nat.add_zero] at h; exact h
  refine ⟨h64, hdtSz, hdtSz ▸ (probHdrAt in0).n_dt.isLt,
    by rw [← hpHdr]; exact congrArg (in0Ptr + BitVec.ofNat 64 ·) hdtOff4,
    by rw [Nat.mul_add, ← hdtOff4]; exact hbnd, fun i hi => by
      rw [hget i hi]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, UInt32.toNat_toBitVec, UInt32.toNat_ofNat']⟩
private theorem rawDtCtorFound_sel_props {P : Prop} {in0Ptr : BitVec 64} {in0 : List UInt8}
    {p : Prob} {rom : List UInt8} {sortId csym : UInt32} {selPos1 : BitVec 64} {cw : DtCtorWire}
    (hsp : splitIn0 in0 = some (p, rom)) (hge1 : 1 ≤ selPos1.toNat)
    (hfound : RawDtCtorFound p sortId csym (selPos1.toNat - 1) cw)
    (hk : ∀ (hfit : selPos1.toNat - 1 + cw.selSyms.size ≤ p.dt.size)
      (hltM1 : selPos1.toNat - 1 - 1 < p.dt.size), cw.selSyms.size < 2 ^ 32 - 1 →
      ((selPos1 - (1 : Val i64)) - (1 : Val i64)).toNat = selPos1.toNat - 1 - 1 →
      (p.dt[selPos1.toNat - 1 - 1]'hltM1).toBitVec.toNat = cw.selSyms.size →
      (∀ j (hj : j < cw.selSyms.size),
        ((selPos1 - (1 : Val i64)) + BitVec.setWidth 64 (BitVec.ofNat 32 j)).toNat =
          selPos1.toNat - 1 + j ∧
        (p.dt[selPos1.toNat - 1 + j]'(nat_add_lt_of_add_le hj hfit)) = (cw.selSyms[j]'hj)) → P) :
    P := by
  have hnDt32 : p.dt.size < 2 ^ 32 := (prob_dt_setup (in0Ptr := in0Ptr) hsp).2.2.1
  rcases hfound with ⟨_, _, _, _, _, _, _, hge2, hfit, hnsAt, hselsAt⟩
  have hsub1 : (selPos1 - (1 : Val i64)).toNat = selPos1.toNat - 1 :=
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr hge1)
  have hsub2 : ((selPos1 - (1 : Val i64)) - (1 : Val i64)).toNat = selPos1.toNat - 1 - 1 := by
    have h1 : (1 : Val i64).toNat ≤ (selPos1 - (1 : Val i64)).toNat := by
      rw [hsub1]; exact Nat.le_trans (by decide) hge2
    rw [show ((selPos1 - (1 : Val i64)) - (1 : Val i64)).toNat =
      (selPos1 - (1 : Val i64)).toNat - 1 from BitVec.toNat_sub_of_le (BitVec.le_def.mpr h1), hsub1]
  have hltM1 : selPos1.toNat - 1 - 1 < p.dt.size :=
    Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hge2) (by decide))
      (Nat.le_trans (Nat.le_add_right _ _) hfit)
  have hnsLtMax : cw.selSyms.size < 2 ^ 32 - 1 := Nat.lt_sub_of_add_lt (Nat.lt_trans
    (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 2) _)
      (Nat.le_trans (Nat.add_comm _ 2 ▸ Nat.add_le_add_right hge2 _) hfit)) hnDt32)
  have hnsLt32 : cw.selSyms.size < 2 ^ 32 := Nat.lt_trans hnsLtMax (by decide)
  rw [Array.getElem?_eq_getElem hltM1, Option.some.injEq] at hnsAt
  refine hk hfit hltM1 hnsLtMax hsub2
    (by rw [hnsAt, UInt32.toNat_toBitVec, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hnsLt32])
    fun j hj => ?_
  have hjSw : (BitVec.setWidth 64 (BitVec.ofNat 32 j)).toNat = j := by
    rw [bv32_setWidth64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hj hnsLt32)]
  have hfitJ : selPos1.toNat - 1 + j < p.dt.size := nat_add_lt_of_add_le hj hfit
  have hgj := hselsAt j hj
  rw [Array.getElem?_eq_getElem hfitJ, Array.getElem?_eq_getElem hj, Option.some.injEq] at hgj
  have haddJ : ((selPos1 - (1 : Val i64)) + BitVec.setWidth 64 (BitVec.ofNat 32 j)).toNat =
      selPos1.toNat - 1 + j := by
    rw [bv64_add_toNat (by
      rw [hsub1, hjSw]; exact nat_lt_pow64_of_lt32 (Nat.lt_trans hfitJ hnDt32)), hsub1, hjSw]
  exact ⟨haddJ, hgj⟩
private theorem dtCtorWire_step_props {P : Prop} {dt : Array UInt32} {pCur : BitVec 64} {mid : Nat}
    {cw : DtCtorWire} {crest : List DtCtorWire}
    (_hmidLe : mid ≤ dt.size) (hnDt32 : dt.size < 2 ^ 32)
    (hcremAt : DtCtorsAt dt pCur.toNat (cw :: crest) mid)
    (hk : ∀ (mid2 : Nat) (hpLt : pCur.toNat < dt.size) (hp1Lt : pCur.toNat + 1 < dt.size),
      pCur.toNat + 2 + cw.selSyms.size ≤ dt.size → pCur.toNat + 2 + cw.selSyms.size = mid2 →
      mid2 ≤ mid → (pCur + (1 : Val i64)).toNat = pCur.toNat + 1 →
      dt[pCur.toNat]'hpLt = cw.ctorSym → dt[pCur.toNat + 1]'hp1Lt = UInt32.ofNat cw.selSyms.size →
      (∀ j (hj : j < cw.selSyms.size), dt[pCur.toNat + 2 + j]? = some (cw.selSyms[j]'hj)) →
      (pCur + (2 : Val i64) + BitVec.setWidth 64 (dt[pCur.toNat + 1]'hp1Lt).toBitVec).toNat =
        mid2 → DtCtorsAt dt mid2 crest mid → P) : P := by
  rcases hcremAt with ⟨mid2, ⟨hfitC, hcw0, hcw1, hcwSels, hmid2Eq⟩, hcrestAt⟩
  have hp2Le : pCur.toNat + 2 ≤ dt.size := Nat.le_trans (Nat.le_add_right _ _) hfitC
  have hpLt : pCur.toNat < dt.size := nat_lt_of_add_le hp2Le (by decide)
  have hp1Lt : pCur.toNat + 1 < dt.size :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 2) _) hp2Le
  have hpAdd2 : (pCur + (2 : Val i64)).toNat = pCur.toNat + 2 :=
    bv64_add2_val_toNat (nat_lt_pow64_of_lt32 (Nat.lt_of_le_of_lt hp2Le hnDt32))
  have hnsNat : (dt[pCur.toNat + 1]'hp1Lt).toBitVec.toNat = cw.selSyms.size := by
    rw [hcw1, UInt32.toNat_toBitVec, UInt32.toNat_ofNat',
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) hfitC) hnDt32)]
  exact hk mid2 hpLt hp1Lt hfitC hmid2Eq.symm (dtCtorsAt_pos_le hcrestAt).1
    (bv64_add1_val_toNat (nat_lt_pow64_of_lt32 (Nat.lt_trans hp1Lt hnDt32))) hcw0 hcw1
    (fun j hj => by rw [Array.getElem?_eq_getElem (nat_add_lt_of_add_le hj hfitC), hcwSels j hj])
    (by rw [bv64_add_toNat (by
              rw [hpAdd2, bv32_setWidth64_toNat, hnsNat]
              exact nat_lt_pow64_of_lt32 (Nat.lt_of_le_of_lt hfitC hnDt32)),
          hpAdd2, bv32_setWidth64_toNat, hnsNat, hmid2Eq]) hcrestAt
private theorem dtDeclWire_step_props {P : Prop} {dt : Array UInt32} {pos : BitVec 64}
    {dw : DtDeclWire} {rest : List DtDeclWire} (hnDt32 : dt.size < 2 ^ 32)
    (hremAt : DtDeclsAt dt pos.toNat (dw :: rest) dt.size)
    (hk : ∀ (mid : Nat) (hposLt : pos.toNat < dt.size) (hpos1Lt : pos.toNat + 1 < dt.size),
      (pos + (1 : Val i64)).toNat = pos.toNat + 1 → (pos + (2 : Val i64)).toNat = pos.toNat + 2 →
      pos.toNat + 2 ≤ mid → mid ≤ dt.size → dt[pos.toNat]'hposLt = dw.sortId →
      (dt[pos.toNat + 1]'hpos1Lt).toBitVec.toNat = dw.ctors.size → dw.ctors.size < 2 ^ 32 →
      DtCtorsAt dt (pos.toNat + 2) dw.ctors.toList mid → DtDeclsAt dt mid rest dt.size → P) :
    P := by
  rcases hremAt with ⟨h2ws, hws0, hws1, mid, hctAt, hrestAt⟩
  have hmid := dtCtorsAt_pos_le hctAt
  have hposLt : pos.toNat < dt.size := nat_lt_of_add_le h2ws (by decide)
  have hpos1Lt : pos.toNat + 1 < dt.size :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 2) _) h2ws
  have hctSz32 : dw.ctors.size < 2 ^ 32 := by
    have h1 := dtCtorsAt_len_le hctAt; rw [Array.length_toList] at h1
    exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _)
      (Nat.le_trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by decide)) _) h1))
      hmid.2) hnDt32
  exact hk mid hposLt hpos1Lt
    (bv64_add1_val_toNat (nat_lt_pow64_of_lt32 (Nat.lt_trans hpos1Lt hnDt32)))
    (bv64_add2_val_toNat (nat_lt_pow64_of_lt32 (Nat.lt_of_le_of_lt h2ws hnDt32))) hmid.1 hmid.2
    hws0 (by rw [hws1, UInt32.toNat_toBitVec, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hctSz32])
    hctSz32 hctAt hrestAt

section WpLoadCmpHelpers
variable {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
  {addr workPtr : BitVec 64} {nr : CpcNodeRec} {st : CpcState} {R : Mem 64 → Prop}
private theorem wp_ld_nr_sort_id {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes addr nr.toBytes ⋆ R) m) (ha : a.val = addr + 12#64)
    (hk : wp Γ Q X (k nr.sort_id) m) : wp Γ Q X (.load i32 a k) m :=
  wp_load_bytes_off 12 rfl (by decide) hm ha (by rw [nr.toBytes_length]; decide)
    (by rw [nr.toBytes_length]; decide) nr.slice_sort_id hk
private theorem wp_nr_ld_a1 {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes addr nr.toBytes ⋆ R) m) (hk : wp Γ Q X (k nr.a1) m) :
    wp Γ Q X (.let_ ⟨.add i64, (.var addr, .imm 4, ())⟩ fun p => .load i32 (.var p.1) k) m :=
  head_wp_add rfl rfl (wp_ld_nr_a1 hm rfl hk)
private theorem wp_nr_ld_opar {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes addr nr.toBytes ⋆ R) m) (hk : wp Γ Q X (k nr.op_ar) m) :
    wp Γ Q X (.let_ ⟨.add i64, (.var addr, .imm 8, ())⟩ fun p => .load i32 (.var p.1) k) m :=
  head_wp_add rfl rfl (wp_ld_nr_opar hm rfl hk)
private theorem wp_nr_ld_sort_id {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes addr nr.toBytes ⋆ R) m) (hk : wp Γ Q X (k nr.sort_id) m) :
    wp Γ Q X (.let_ ⟨.add i64, (.var addr, .imm 12, ())⟩ fun p => .load i32 (.var p.1) k) m :=
  head_wp_add rfl rfl (wp_ld_nr_sort_id hm rfl hk)
private theorem wp_hdr64_ld_u32 (off : Nat) {base : BitVec 64} {bs : List UInt8} {v : BitVec 32}
    {k : Val i32 → Expr Val Cont rs} (hm : (bytes base bs ⋆ R) m) (hlen : bs.length = 64)
    (hoff : off + 4 ≤ 64) (hslice : (bs.drop off).take 4 = Int.toBytes 4 v.toInt)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ ⟨.add i64, (.var base, .imm (BitVec.ofNat 64 off), ())⟩ fun p =>
      .load i32 (.var p.1) k) m :=
  head_wp_add rfl rfl (wp_load_hdr64_u32 off hm rfl hlen hoff hslice hk)
private theorem wp_st_ld_cert {k : Val i64 → Expr Val Cont rs}
    (hm : (bytes workPtr st.toBytes ⋆ R) m) (hk : wp Γ Q X (k st.cert_ptr) m) :
    wp Γ Q X (.let_ ⟨.add i64, (.var workPtr, .imm 16, ())⟩ fun p => .load i64 (.var p.1) k) m :=
  head_wp_add rfl rfl (wp_load_state_u64 16 hm rfl (by decide) st.slice_cert_ptr hk)
private theorem wp_st_ld_totn {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes workPtr st.toBytes ⋆ R) m) (hk : wp Γ Q X (k st.total_nodes) m) :
    wp Γ Q X (.let_ ⟨.add i64, (.var workPtr, .imm 108, ())⟩ fun p => .load i32 (.var p.1) k) m :=
  head_wp_add rfl rfl (wp_load_state_u32 108 hm rfl (by decide) st.slice_total_nodes hk)
private theorem wp_st_ld_in0_cert {k : Val i64 → Val i64 → Expr Val Cont rs}
    (hm : (bytes workPtr st.toBytes ⋆ R) m) (hk : wp Γ Q X (k st.in0_ptr st.cert_ptr) m) :
    wp Γ Q X (.load i64 (.var workPtr) fun p0 => .let_ ⟨.add i64, (.var workPtr, .imm 16, ())⟩
      fun a => .load i64 (.var a.1) fun p1 => k p0 p1) m :=
  wp_load_state_0 hm rfl (wp_st_ld_cert hm hk)
private theorem wp_ld_stepHdr_u32 (off : Nat) {sh : CpcStepHdr} {a : Arg Val i64} {v : BitVec 32}
    {k : Val i32 → Expr Val Cont rs} (hm : (bytes addr sh.toBytes ⋆ R) m)
    (ha : a.val = addr + BitVec.ofNat 64 off) (hoff : off + 4 ≤ 16)
    (hslice : (sh.toBytes.drop off).take 4 = Int.toBytes 4 v.toInt) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i32 a k) m :=
  wp_load_bytes_off off rfl (by decide) hm ha (by rw [sh.toBytes_length]; exact hoff)
    (by rw [sh.toBytes_length]; decide) hslice hk
private theorem wp_nr_ld_a0_a1 {k : Val i32 → Val i32 → Expr Val Cont rs}
    (hm : (bytes addr nr.toBytes ⋆ R) m) (hk : wp Γ Q X (k nr.a0 nr.a1) m) :
    wp Γ Q X (.load i32 (.var addr) fun p0 => .let_ ⟨.add i64, (.var addr, .imm 4, ())⟩ fun a =>
      .load i32 (.var a.1) fun p1 => k p0 p1) m :=
  wp_ld_nr_a0 hm rfl (wp_nr_ld_a1 hm hk)
private theorem wp_cmp_eq_jnz {n : Nat} {a b : Arg Val (.bits n)} {eT eF : Expr Val Cont rs}
    (hT : a.val = b.val → wp Γ Q X eT m) (hF : a.val ≠ b.val → wp Γ Q X eF m) :
    wp Γ Q X (.let_ ⟨.cmp .eq (.bits n) .bool rfl, (a, b, ())⟩ fun c => .jnz (.var c.1) eT eF) m :=
  head_wp_cmp_eq rfl rfl (head_wp_jnz rfl (fun h => hT (beq_iff_eq.mp h))
    (fun h => hF (beq_eq_false_iff_ne.mp h)))
private theorem wp_cmp_ne_jnz {n : Nat} {a b : Arg Val (.bits n)} {eT eF : Expr Val Cont rs}
    (hT : a.val ≠ b.val → wp Γ Q X eT m) (hF : a.val = b.val → wp Γ Q X eF m) :
    wp Γ Q X (.let_ ⟨.cmp .ne (.bits n) .bool rfl, (a, b, ())⟩ fun c => .jnz (.var c.1) eT eF) m :=
  head_wp_cmp_ne rfl rfl (head_wp_jnz rfl (fun h => hT (bne_iff_ne.mp h))
    (fun h => hF (bne_eq_false_iff_eq.mp h)))
private theorem wp_cmp_ult_jnz {n : Nat} {a b : Arg Val (.bits n)} {eT eF : Expr Val Cont rs}
    (hT : a.val.toNat < b.val.toNat → wp Γ Q X eT m)
    (hF : b.val.toNat ≤ a.val.toNat → wp Γ Q X eF m) :
    wp Γ Q X (.let_ ⟨.cmp .ult (.bits n) .bool rfl, (a, b, ())⟩ fun c =>
      .jnz (.var c.1) eT eF) m :=
  head_wp_cmp_ult rfl rfl (head_wp_jnz rfl
    (fun h => hT (by dsimp only [Arg.val, BitVec.ult] at h; exact of_decide_eq_true h))
    (fun h => hF (by dsimp only [Arg.val, BitVec.ult] at h
                     exact Nat.le_of_not_lt (of_decide_eq_false h))))
private theorem wp_cmp_uge_jnz {n : Nat} {a b : Arg Val (.bits n)} {eT eF : Expr Val Cont rs}
    (hT : b.val.toNat ≤ a.val.toNat → wp Γ Q X eT m)
    (hF : a.val.toNat < b.val.toNat → wp Γ Q X eF m) :
    wp Γ Q X (.let_ ⟨.cmp .uge (.bits n) .bool rfl, (a, b, ())⟩ fun c =>
      .jnz (.var c.1) eT eF) m :=
  head_wp_cmp_uge rfl rfl (head_wp_jnz rfl
    (fun h => hT (by dsimp only [Arg.val, BitVec.ule] at h; exact of_decide_eq_true h))
    (fun h => hF (by dsimp only [Arg.val, BitVec.ule] at h
                     exact Nat.lt_of_not_le (of_decide_eq_false h))))
private theorem wp_cmp_eq_jump_r {n : Nat} {ts : List Ty} {J : Cont ts}
    {a b : Arg Val (.bits n)} {jargs : Tup (Arg Val) ts} {eT : Expr Val Cont rs}
    (hJ : J (vals jargs) m) (hT : a.val = b.val → wp Γ Q X eT m) :
    wp Γ Q X (.let_ ⟨.cmp .eq (.bits n) .bool rfl, (a, b, ())⟩ fun c =>
      .jnz (.var c.1) eT (.jump J jargs)) m := wp_cmp_eq_jnz hT (fun _ => head_wp_jump rfl rfl hJ)
private theorem wp_call_dt_off (hDtOff : Γ.Has "cpc_prob_dt_off" cpcProbDtOffSpec)
    {in0Ptr : BitVec 64} {in0 : List UInt8} {aIn0 : Arg Val i64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hpf : RawProbFramed in0) (hfit : in0Ptr.toNat + in0.length < 2 ^ 64)
    (hm : (bytes in0Ptr in0 ⋆ R) m) (haIn0 : aIn0.val = in0Ptr)
    (hk : wp Γ Q X (k (BitVec.ofNat 64 (probHdrAt in0).toWire.layout.dtOff, ())) m) :
    wp Γ Q X (.call (as := [i64]) (bs := [i64]) "cpc_prob_dt_off" (aIn0, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; rw [haIn0]; apply hDtOff
  exact ⟨2#64, in0, R, rawProbFramedMode2_of_rawProbFramed hpf, hfit, hm, hk⟩
private theorem wp_call_rd_dt_at (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    {in0Ptr : BitVec 64} {in0 : List UInt8} {p : Prob} {rom : List UInt8} {idx : Nat}
    {aBase aWord : Arg Val i64} {k : Tup Val [i32] → Expr Val Cont rs}
    (hsp : splitIn0 in0 = some (p, rom)) (hfit : in0Ptr.toNat + in0.length < 2 ^ 64)
    (hm : (bytes in0Ptr in0 ⋆ R) m)
    (hbase : aBase.val = in0Ptr + BitVec.ofNat 64 (probHdrAt in0).toWire.layout.dtOff)
    (hword : aWord.val.toNat = idx) (hidx : idx < p.dt.size)
    (hk : wp Γ Q X (k ((p.dt[idx]'hidx).toBitVec, ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32" (aBase, aWord, ()) k) m := by
  rcases prob_dt_setup (in0Ptr := in0Ptr) hsp with ⟨_, _, _, hdtBaseEq, hdtBnd, hdtGet⟩
  apply wp_call_of_spec; dsimp only [vals]; apply hRd32
  exact ⟨in0Ptr, in0, p.header.layout.dtOff / 4, R, hbase.trans hdtBaseEq, hfit,
    hword ▸ nat_mul4_add_lt hdtBnd hidx, hm, by rw [hword, hdtGet idx hidx]; exact hk⟩
private theorem wp_dt_rd2 (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    {in0Ptr : BitVec 64} {in0 : List UInt8} {p : Prob} {rom : List UInt8} {idx : Nat}
    {aBase : Arg Val i64} {posV : BitVec 64} {k : Tup Val [i32] → Tup Val [i32] → Expr Val Cont rs}
    (hsp : splitIn0 in0 = some (p, rom)) (hfit : in0Ptr.toNat + in0.length < 2 ^ 64)
    (hm : (bytes in0Ptr in0 ⋆ R) m)
    (hbase : aBase.val = in0Ptr + BitVec.ofNat 64 (probHdrAt in0).toWire.layout.dtOff)
    (hpos : posV.toNat = idx) (hpos1 : (posV + (1 : Val i64)).toNat = idx + 1)
    (h0 : idx < p.dt.size) (h1 : idx + 1 < p.dt.size)
    (hk : wp Γ Q X (k ((p.dt[idx]'h0).toBitVec, ()) ((p.dt[idx + 1]'h1).toBitVec, ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32" (aBase, .var posV, ()) fun r0 =>
      .let_ ⟨.add i64, (.var posV, .imm 1, ())⟩ fun p1 =>
      .call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32" (aBase, .var p1.1, ()) fun r1 =>
        k r0 r1) m :=
  wp_call_rd_dt_at hRd32 hsp hfit hm hbase hpos h0
    (head_wp_add rfl rfl (wp_call_rd_dt_at hRd32 hsp hfit hm hbase hpos1 h1 hk))
end WpLoadCmpHelpers

section Ret0CmpHelpers
variable {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
  {addr workPtr : BitVec 64} {nr : CpcNodeRec} {st : CpcState} {R : Mem 64 → Prop}
private theorem wp_cmp_eq_ret0 {n : Nat} {a b : Arg Val (.bits n)} {eF : Expr Val Cont [i64]}
    (herr0 : Q (0#64, ()) m) (hF : a.val ≠ b.val → wp Γ Q X eF m) :
    wp Γ Q X (.let_ ⟨.cmp .eq (.bits n) .bool rfl, (a, b, ())⟩ fun c =>
      .jnz (.var c.1) (.ret (.imm 0, ())) eF) m := wp_cmp_eq_jnz (fun _ => head_wp_ret rfl herr0) hF
private theorem wp_cmp_ne_ret0 {n : Nat} {a b : Arg Val (.bits n)} {eF : Expr Val Cont [i64]}
    (herr0 : Q (0#64, ()) m) (hF : a.val = b.val → wp Γ Q X eF m) :
    wp Γ Q X (.let_ ⟨.cmp .ne (.bits n) .bool rfl, (a, b, ())⟩ fun c =>
      .jnz (.var c.1) (.ret (.imm 0, ())) eF) m := wp_cmp_ne_jnz (fun _ => head_wp_ret rfl herr0) hF
private theorem wp_cmp_ult32_ret0 {a b : Arg Val i32} {eF : Expr Val Cont [i64]}
    (herr0 : Q (0#64, ()) m) (hF : b.val.toNat ≤ a.val.toNat → wp Γ Q X eF m) :
    wp Γ Q X (.let_ ⟨.cmp .ult i32 .bool rfl, (a, b, ())⟩ fun c =>
      .jnz (.var c.1) (.ret (.imm 0, ())) eF) m :=
  wp_cmp_ult_jnz (fun _ => head_wp_ret rfl herr0) hF
private theorem wp_cmp_eq_ret0_r {n : Nat} {a b : Arg Val (.bits n)} {eT : Expr Val Cont [i64]}
    (herr0 : Q (0#64, ()) m) (hT : a.val = b.val → wp Γ Q X eT m) :
    wp Γ Q X (.let_ ⟨.cmp .eq (.bits n) .bool rfl, (a, b, ())⟩ fun c =>
      .jnz (.var c.1) eT (.ret (.imm 0, ()))) m := wp_cmp_eq_jnz hT (fun _ => head_wp_ret rfl herr0)
private theorem wp_cmp_ult_ret0_r {n : Nat} {a b : Arg Val (.bits n)} {eT : Expr Val Cont [i64]}
    (herr0 : Q (0#64, ()) m) (hT : a.val.toNat < b.val.toNat → wp Γ Q X eT m) :
    wp Γ Q X (.let_ ⟨.cmp .ult (.bits n) .bool rfl, (a, b, ())⟩ fun c =>
      .jnz (.var c.1) eT (.ret (.imm 0, ()))) m :=
  wp_cmp_ult_jnz hT (fun _ => head_wp_ret rfl herr0)
private theorem wp_cmp_uge_ret0_r {n : Nat} {a b : Arg Val (.bits n)} {eT : Expr Val Cont [i64]}
    (herr0 : Q (0#64, ()) m) (hT : b.val.toNat ≤ a.val.toNat → wp Γ Q X eT m) :
    wp Γ Q X (.let_ ⟨.cmp .uge (.bits n) .bool rfl, (a, b, ())⟩ fun c =>
      .jnz (.var c.1) eT (.ret (.imm 0, ()))) m :=
  wp_cmp_uge_jnz hT (fun _ => head_wp_ret rfl herr0)
private theorem wp_nr_opar_ne_ret0 {b : Arg Val i32} {eF : Expr Val Cont [i64]}
    (hm : (bytes addr nr.toBytes ⋆ R) m) (herr0 : Q (0#64, ()) m)
    (hEq : nr.op_ar = b.val → wp Γ Q X eF m) :
    wp Γ Q X (.let_ ⟨.add i64, (.var addr, .imm 8, ())⟩ fun p =>
      .load i32 (.var p.1) fun ld => .let_ ⟨.cmp .ne i32 .bool rfl, (.var ld, b, ())⟩ fun c =>
      .jnz (.var c.1) (.ret (.imm 0, ())) eF) m :=
  wp_nr_ld_opar hm (wp_cmp_ne_ret0 herr0 hEq)
private theorem wp_nr_a1_ne_ret0 {b : Arg Val i32} {eF : Expr Val Cont [i64]}
    (hm : (bytes addr nr.toBytes ⋆ R) m) (herr0 : Q (0#64, ()) m)
    (hEq : nr.a1 = b.val → wp Γ Q X eF m) :
    wp Γ Q X (.let_ ⟨.add i64, (.var addr, .imm 4, ())⟩ fun p =>
      .load i32 (.var p.1) fun ld => .let_ ⟨.cmp .ne i32 .bool rfl, (.var ld, b, ())⟩ fun c =>
      .jnz (.var c.1) (.ret (.imm 0, ())) eF) m :=
  wp_nr_ld_a1 hm (wp_cmp_ne_ret0 herr0 hEq)
private theorem wp_nr_a1_ult_ret0 {b : Arg Val i32} {eF : Expr Val Cont [i64]}
    (hm : (bytes addr nr.toBytes ⋆ R) m) (herr0 : Q (0#64, ()) m)
    (hGe : b.val.toNat ≤ nr.a1.toNat → wp Γ Q X eF m) :
    wp Γ Q X (.let_ ⟨.add i64, (.var addr, .imm 4, ())⟩ fun p =>
      .load i32 (.var p.1) fun ld => .let_ ⟨.cmp .ult i32 .bool rfl, (.var ld, b, ())⟩ fun c =>
      .jnz (.var c.1) (.ret (.imm 0, ())) eF) m :=
  wp_nr_ld_a1 hm (wp_cmp_ult32_ret0 herr0 hGe)
private theorem wp_st_totn_uge_ret0 {a : Arg Val i32} {eF : Expr Val Cont [i64]}
    (hm : (bytes workPtr st.toBytes ⋆ R) m) (herr0 : Q (0#64, ()) m)
    (hLt : a.val.toNat < st.total_nodes.toNat → wp Γ Q X eF m) :
    wp Γ Q X (.let_ ⟨.add i64, (.var workPtr, .imm 108, ())⟩ fun p =>
      .load i32 (.var p.1) fun ld => .let_ ⟨.cmp .uge i32 .bool rfl, (a, .var ld, ())⟩ fun c =>
      .jnz (.var c.1) (.ret (.imm 0, ())) eF) m :=
  wp_st_ld_totn hm (wp_cmp_uge_jnz (fun _ => head_wp_ret rfl herr0) hLt)
end Ret0CmpHelpers

section DagCtxSteppers
variable {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
  {wfMode : WfMode} {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8}
  {p : Prob} {rom : List UInt8} {c : Cert}
  {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
  {allNodes : Array ValidNodeInfo} {R : Mem 64 → Prop}
private theorem nr_sort_eq
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    {nid : Nat} {nr : NodeRec} (hlt : nid < p.nodes.size + c.nodesX.size)
    (hnr : (⟨p, c⟩ : DagView).nodeRec? nid = some nr) :
    (rawNodeRec in0 cert nid).sort_id = nr.sortId.toBitVec :=
  (nodeRec_bounds_of_rawDagCtx hctx hlt hnr).2.2.2.2.2.2.1
private theorem nr_eq_info {P : Prop}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    {nid : Nat} {nr : NodeRec} (hlt : nid < p.nodes.size + c.nodesX.size)
    (hnr : (⟨p, c⟩ : DagView).nodeRec? nid = some nr)
    (hraw : (rawNodeRec in0 cert nid).op_ar =
      BitVec.ofNat 32 (NodeOp.eq.toUInt16.toNat + ArityCode.inline2.toUInt16.toNat * 65536))
    (hk : (rawNodeRec in0 cert nid).a0 = nr.a0.toBitVec →
      (rawNodeRec in0 cert nid).a1 = nr.a1.toBitVec →
      nr.ar = .inline2 → nr.op = NodeOp.eq.toUInt16 →
      nr.a0.toNat < p.nodes.size + c.nodesX.size → nr.a1.toNat < p.nodes.size + c.nodesX.size →
      P) : P := by
  have hb := nodeRec_bounds_of_rawDagCtx hctx hlt hnr; dsimp only at hb
  have ⟨har, hop⟩ := ((cpc_raw_op_ar_decode hb.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.1).1
    NodeOp.eq.toUInt16 .inline2).mp hraw
  have ⟨ha0, ha1⟩ : nr.a0.toNat < p.nodes.size + c.nodesX.size ∧
      nr.a1.toNat < p.nodes.size + c.nodesX.size := by
    rcases hb.2.2.2.2.2.2.2.2.2.2.2.2.1 har with ⟨hT, _⟩ | ⟨_, h0, h1⟩
    · rw [hop] at hT; cases hT
    · exact ⟨Nat.lt_trans h0 hlt, Nat.lt_trans h1 hlt⟩
  exact hk hb.2.2.2.2.1 hb.2.2.2.2.2.1 har hop ha0 ha1
private theorem nr_tester_info {P : Prop}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    {nid : Nat} {nr : NodeRec} (hlt : nid < p.nodes.size + c.nodesX.size)
    (hnr : (⟨p, c⟩ : DagView).nodeRec? nid = some nr)
    (hraw : (rawNodeRec in0 cert nid).op_ar =
      BitVec.ofNat 32 (NodeOp.dtTester.toUInt16.toNat + ArityCode.inline2.toUInt16.toNat * 65536))
    (hk : (rawNodeRec in0 cert nid).a0 = nr.a0.toBitVec →
      (rawNodeRec in0 cert nid).a1 = nr.a1.toBitVec →
      nr.ar = .inline2 → nr.op = NodeOp.dtTester.toUInt16 →
      nr.a1.toNat < p.nodes.size + c.nodesX.size → P) : P := by
  have hb := nodeRec_bounds_of_rawDagCtx hctx hlt hnr; dsimp only at hb
  have ⟨har, hop⟩ := ((cpc_raw_op_ar_decode hb.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.1).1
    NodeOp.dtTester.toUInt16 .inline2).mp hraw
  have ha1 : nr.a1.toNat < p.nodes.size + c.nodesX.size := by
    rcases hb.2.2.2.2.2.2.2.2.2.2.2.2.1 har with ⟨_, _, _, h1⟩ | ⟨hne, _⟩
    · exact Nat.lt_trans h1 hlt
    · exact absurd hop hne
  exact hk hb.2.2.2.2.1 hb.2.2.2.2.2.1 har hop ha1
private theorem nr_symApp_info {P : Prop}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    {nid : Nat} {nr : NodeRec} (hlt : nid < p.nodes.size + c.nodesX.size)
    (hnr : (⟨p, c⟩ : DagView).nodeRec? nid = some nr)
    (hraw : (rawNodeRec in0 cert nid).op_ar =
      BitVec.ofNat 32 (NodeOp.symApp.toUInt16.toNat + ArityCode.symApp.toUInt16.toNat * 65536))
    (hk : (rawNodeRec in0 cert nid).a0 = nr.a0.toBitVec →
      (rawNodeRec in0 cert nid).a1 = nr.a1.toBitVec →
      (rawNodeRec in0 cert nid).sort_id = nr.sortId.toBitVec →
      nr.ar = .symApp → nr.op = NodeOp.symApp.toUInt16 → 2 ≤ nr.a1.toNat →
      nr.a0.toNat + nr.a1.toNat ≤ ((⟨p, c⟩ : DagView).poolForNode nid).size →
      (∀ j (_hj : j + 1 < nr.a1.toNat)
          (h0 : nr.a0.toNat + 1 + j < ((⟨p, c⟩ : DagView).poolForNode nid).size),
        (((⟨p, c⟩ : DagView).poolForNode nid)[nr.a0.toNat + 1 + j]'h0).toNat <
          p.nodes.size + c.nodesX.size) → P) : P := by
  have hb := nodeRec_bounds_of_rawDagCtx hctx hlt hnr; dsimp only at hb
  have ⟨har, hop⟩ := ((cpc_raw_op_ar_decode hb.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.1).1
    NodeOp.symApp.toUInt16 .symApp).mp hraw
  rcases hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 har with ⟨_, hge2, hple, hch⟩
  have hch0 := hch (nat_lt_of_add_le hple (Nat.lt_of_lt_of_le (by decide : 0 < 2) hge2))
  exact hk hb.2.2.2.2.1 hb.2.2.2.2.2.1 hb.2.2.2.2.2.2.1 har hop hge2 hple
    fun j hj h0 => Nat.lt_trans (hch0.2 j (Nat.lt_sub_of_add_lt hj) h0) hlt
private theorem nr_opar_info {P : Prop}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    {nid : Nat} {nr : NodeRec} (hlt : nid < p.nodes.size + c.nodesX.size)
    (hnr : (⟨p, c⟩ : DagView).nodeRec? nid = some nr)
    (hk : (rawNodeRec in0 cert nid).a0 = nr.a0.toBitVec →
      (rawNodeRec in0 cert nid).a1 = nr.a1.toBitVec →
      (∀ (op : NodeOp) (ar : ArityCode), (rawNodeRec in0 cert nid).op_ar =
        BitVec.ofNat 32 (op.toUInt16.toNat + ar.toUInt16.toNat * 65536) ↔
        nr.ar = ar ∧ nr.op = op.toUInt16) →
      (∀ op : UInt16, ((rawNodeRec in0 cert nid).op_ar &&& 0xFFFF#32) =
        BitVec.ofNat 32 op.toNat ↔ nr.op = op) →
      (∀ ar : ArityCode, ((rawNodeRec in0 cert nid).op_ar >>> 16) =
        BitVec.ofNat 32 ar.toUInt16.toNat ↔ nr.ar = ar) →
      (nr.ar = .symRef → nr.op = NodeOp.symRef.toUInt16 ∧ nr.a1 = 0) →
      (nr.ar = .symApp → nr.op = NodeOp.symApp.toUInt16 ∧ 2 ≤ nr.a1.toNat ∧
        nr.a0.toNat + nr.a1.toNat ≤ ((⟨p, c⟩ : DagView).poolForNode nid).size) →
      (nr.ar = .inline2 → nr.op = NodeOp.or.toUInt16 →
        nr.a0.toNat < p.nodes.size + c.nodesX.size ∧ nr.a1.toNat < p.nodes.size + c.nodesX.size) →
      (nr.ar = .pooled → nr.op = NodeOp.or.toUInt16 →
        nr.a0.toNat + nr.a1.toNat ≤ ((⟨p, c⟩ : DagView).poolForNode nid).size ∧ 2 ≤ nr.a1.toNat ∧
        ∀ j (_hj : j < nr.a1.toNat)
            (h0 : nr.a0.toNat + j < ((⟨p, c⟩ : DagView).poolForNode nid).size),
          (((⟨p, c⟩ : DagView).poolForNode nid)[nr.a0.toNat + j]'h0).toNat <
            p.nodes.size + c.nodesX.size) → P) : P := by
  have hb := nodeRec_bounds_of_rawDagCtx hctx hlt hnr; dsimp only at hb
  rcases cpc_raw_op_ar_decode hb.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.1 with ⟨hEx, hOp, hAr⟩
  exact hk hb.2.2.2.2.1 hb.2.2.2.2.2.1 (fun op ar => hEx op.toUInt16 ar) hOp hAr
    (fun h => by rcases hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h with ⟨h1, h2, _⟩; exact ⟨h1, h2⟩)
    (fun h => by
      rcases hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h with ⟨h1, h2, h3, _⟩; exact ⟨h1, h2, h3⟩)
    (fun har hop => by
      rcases hb.2.2.2.2.2.2.2.2.2.2.2.2.1 har with ⟨hT, _⟩ | ⟨_, h0, h1⟩
      · rw [hop] at hT; cases hT
      · exact ⟨Nat.lt_trans h0 hlt, Nat.lt_trans h1 hlt⟩)
    (fun har hop => by
      rcases hb.2.2.2.2.2.2.2.2.2.2.2.2.2.1 har with ⟨hple, ⟨hU, _⟩ | ⟨_, hge2, hch⟩⟩
      · rw [hop] at hU; cases hU
      · exact ⟨hple, hge2, fun j hj h0 => Nat.lt_trans (hch j hj h0) hlt⟩)
private theorem wp_ld_nr_a0_rd_pool (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    {addr : BitVec 64} {Rnr : Mem 64 → Prop} {nr : CpcNodeRec} {nid : Nat} {nrA0 : UInt32}
    {aBase : Arg Val i64} {k : Tup Val [i32] → Expr Val Cont rs}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m) (hmNr : (bytes addr nr.toBytes ⋆ Rnr) m)
    (hbase : aBase.val = rawLocalPoolBase (decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid))
      in0Ptr certPtr in0 cert)
    (hidxEq : nr.a0 = nrA0.toBitVec) (hidx : nrA0.toNat < ((⟨p, c⟩ : DagView).poolForNode nid).size)
    (hk : wp Γ Q X (k ((((⟨p, c⟩ : DagView).poolForNode nid)[nrA0.toNat]'hidx).toBitVec, ())) m) :
    wp Γ Q X (.load i32 (.var addr) fun ld => .let_ ⟨.zext 32 64, (.var ld, ())⟩ fun z =>
      .call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32" (aBase, .var z.1, ()) k) m :=
  wp_ld_nr_a0 hmNr rfl (head_wp_zext rfl (by decide) (wp_call_rd_pool_at hRd32 hctx hm hbase
    (by dsimp [Arg.val]; rw [bv32_setWidth64_toNat, hidxEq]; rfl) hidx hk))
private theorem wp_ld_nr_a0_add_rd_pool (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    {addr : BitVec 64} {Rnr : Mem 64 → Prop} {nr : CpcNodeRec} {nid off : Nat} {nrA0 : UInt32}
    {aBase aAdd : Arg Val i64} {k : Tup Val [i32] → Expr Val Cont rs}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m) (hmNr : (bytes addr nr.toBytes ⋆ Rnr) m)
    (hbase : aBase.val = rawLocalPoolBase (decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid))
      in0Ptr certPtr in0 cert)
    (haddEq : aAdd.val.toNat = off) (hoffFit : nrA0.toNat + off < 2 ^ 64)
    (hidxEq : nr.a0 = nrA0.toBitVec)
    (hidx : nrA0.toNat + off < ((⟨p, c⟩ : DagView).poolForNode nid).size)
    (hk : wp Γ Q X
      (k ((((⟨p, c⟩ : DagView).poolForNode nid)[nrA0.toNat + off]'hidx).toBitVec, ())) m) :
    wp Γ Q X (.load i32 (.var addr) fun ld => .let_ ⟨.zext 32 64, (.var ld, ())⟩ fun z =>
      .let_ ⟨.add i64, (.var z.1, aAdd, ())⟩ fun s =>
      .call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32" (aBase, .var s.1, ()) k) m :=
  wp_ld_nr_a0 hmNr rfl (head_wp_zext rfl (by decide) (head_wp_add rfl rfl
    (wp_call_rd_pool_at hRd32 hctx hm hbase (by
      cases aAdd <;> (dsimp [Arg.val] at haddEq ⊢; rw [bv32_setWidth64_toNat, hidxEq, haddEq]
                      exact Nat.mod_eq_of_lt hoffFit)) hidx hk)))
private theorem wp_ld_nr_a0_add_idx_rd_pool (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    {addr : BitVec 64} {Rnr : Mem 64 → Prop} {nr : CpcNodeRec} {nid : Nat} {nrA0 : UInt32}
    {idxW : BitVec 32} {aBase : Arg Val i64} {k : Tup Val [i32] → Expr Val Cont rs}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m) (hmNr : (bytes addr nr.toBytes ⋆ Rnr) m)
    (hbase : aBase.val = rawLocalPoolBase (decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid))
      in0Ptr certPtr in0 cert) (hidxEq : nr.a0 = nrA0.toBitVec)
    (hidx : nrA0.toNat + idxW.toNat < ((⟨p, c⟩ : DagView).poolForNode nid).size)
    (hk : wp Γ Q X
      (k ((((⟨p, c⟩ : DagView).poolForNode nid)[nrA0.toNat + idxW.toNat]'hidx).toBitVec, ())) m) :
    wp Γ Q X (.load i32 (.var addr) fun ld => .let_ ⟨.zext 32 64, (.var ld, ())⟩ fun z0 =>
      .let_ ⟨.zext 32 64, (.var idxW, ())⟩ fun z1 =>
      .let_ ⟨.add i64, (.var z0.1, .var z1.1, ())⟩ fun s =>
      .call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32" (aBase, .var s.1, ()) k) m :=
  wp_ld_nr_a0 hmNr rfl (head_wp_zext rfl (by decide) (head_wp_zext rfl (by decide)
    (head_wp_add rfl rfl (wp_call_rd_pool_at hRd32 hctx hm hbase
      (by dsimp [Arg.val]
          exact (cpc_bv64_sw_add_toNat _ _).trans (by rw [hidxEq, UInt32.toNat_toBitVec]))
      hidx hk))))
private theorem wp_ld_nr_a0_add1_idx_rd_pool (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    {addr : BitVec 64} {Rnr : Mem 64 → Prop} {nr : CpcNodeRec} {nid : Nat} {nrA0 : UInt32}
    {idxW : BitVec 32} {aBase : Arg Val i64} {k : Tup Val [i32] → Expr Val Cont rs}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m) (hmNr : (bytes addr nr.toBytes ⋆ Rnr) m)
    (hbase : aBase.val = rawLocalPoolBase (decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid))
      in0Ptr certPtr in0 cert) (hidxEq : nr.a0 = nrA0.toBitVec)
    (hidx : nrA0.toNat + 1 + idxW.toNat < ((⟨p, c⟩ : DagView).poolForNode nid).size)
    (hk : wp Γ Q X
      (k ((((⟨p, c⟩ : DagView).poolForNode nid)[nrA0.toNat + 1 + idxW.toNat]'hidx).toBitVec,
        ())) m) :
    wp Γ Q X (.load i32 (.var addr) fun ld => .let_ ⟨.zext 32 64, (.var ld, ())⟩ fun z0 =>
      .let_ ⟨.add i64, (.var z0.1, .imm 1, ())⟩ fun s0 =>
      .let_ ⟨.zext 32 64, (.var idxW, ())⟩ fun z1 =>
      .let_ ⟨.add i64, (.var s0.1, .var z1.1, ())⟩ fun s1 =>
      .call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32" (aBase, .var s1.1, ()) k) m :=
  wp_ld_nr_a0 hmNr rfl (head_wp_zext rfl (by decide) (head_wp_add rfl rfl
    (head_wp_zext rfl (by decide) (head_wp_add rfl rfl (wp_call_rd_pool_at hRd32 hctx hm hbase
      (by dsimp [Arg.val]
          exact (cpc_bv64_sw_add1_add_toNat _ _).trans (by rw [hidxEq, UInt32.toNat_toBitVec]))
      hidx hk)))))
private theorem wp_call_spack_dt_ctx (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    {nid : Nat} {aIn0 aCert : Arg Val i64} {aNid : Arg Val i32}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (haIn0 : aIn0.val = in0Ptr) (haCert : aCert.val = certPtr)
    (hnid : nid < p.nodes.size + c.nodesX.size) (haNid : aNid.val.toNat = nid)
    (hk : (((rawNodeSpack in0 cert nid) >>> (32 : Val i64)) = 9#64 →
            ∃ dtId, (⟨p, c⟩ : DagView).nodeSortExt nid = .dt dtId) →
          wp Γ Q X (k (rawNodeSpack in0 cert nid, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i32]) (bs := [i64]) "cpc_node_spack"
      (aIn0, aCert, aNid, ()) k) m :=
  wp_call_spack_ctx hSpack hctx hm haIn0 haCert hnid haNid fun hspMatch =>
    hk fun h9 => by
      have h9' : (rawNodeSpack in0 cert nid >>> 32) = 9#64 := by
        change (rawNodeSpack in0 cert nid >>> 32#64) = 9#64 at h9
        rwa [BitVec.ushiftRight_eq'] at h9
      rcases hspMatch.2.2.2.2.2.2.mp h9' with ⟨dtId, _, hsDt, _⟩; exact ⟨dtId, hsDt⟩
private theorem wp_call_term_ctor_ctx (hTermCtor : Γ.Has "cpc_dt_term_ctor" cpcDtTermCtorSpec)
    {nid : Nat} {aIn0 aCert : Arg Val i64} {aNid : Arg Val i32}
    {k : Tup Val [i32] → Expr Val Cont rs}
    (hctx : RawDagCtx .fullDtQuant in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (haIn0 : aIn0.val = in0Ptr) (haCert : aCert.val = certPtr)
    (hnid : nid < p.nodes.size + c.nodesX.size) (haNid : aNid.val.toNat = nid)
    (hk : ∀ r : BitVec 32,
      (r ≠ 0xFFFFFFFF#32 → ∃ csym : UInt32,
        dagDtTermCtor? ⟨p, c⟩ nid = some csym ∧ r = csym.toBitVec) →
      wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i32]) (bs := [i32]) "cpc_dt_term_ctor"
      (aIn0, aCert, aNid, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; rw [haIn0, haCert]; apply hTermCtor
  refine ⟨in0, cert, p, rom, c, allSorts, allSyms, allNodes, R, hctx, by rwa [haNid], hm, ?_⟩
  rw [haNid]
  cases htc : dagDtTermCtor? ⟨p, c⟩ nid with
  | none => exact hk 0xFFFFFFFF#32 (fun h => absurd rfl h)
  | some csym => exact hk csym.toBitVec (fun _ => ⟨csym, htc, rfl⟩)
private theorem wp_call_find_pair_ctx (hFindPair : Γ.Has "cpc_dt_find_pair" cpcDtFindPairSpec)
    {aIn0 : Arg Val i64} {aSid aC1 aC2 : Arg Val i32} {k : Tup Val [i64] → Expr Val Cont rs}
    (hctx : RawDagCtx .fullDtQuant in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m) (haIn0 : aIn0.val = in0Ptr)
    (hk : ∀ r : BitVec 64, (r = 0#64 ∨ r = 1#64) →
      (r = 1#64 → RawDtPairFound p (UInt32.ofBitVec aSid.val)
        (UInt32.ofBitVec aC1.val) (UInt32.ofBitVec aC2.val)) →
      wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.call (as := [i64, i32, i32, i32]) (bs := [i64]) "cpc_dt_find_pair"
      (aIn0, aSid, aC1, aC2, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; rw [haIn0]; apply hFindPair
  exact ⟨in0, p, rom, bytes certPtr cert ⋆ R, hctx.1.1, hctx.1.2.1, hctx.2.1,
    (hctx.2.2.2.2.2 rfl).1, sep_l2r hm, hk⟩
private theorem wp_call_find_ctor_ctx (hFindCtor : Γ.Has "cpc_dt_find_ctor" cpcDtFindCtorSpec)
    {aIn0 : Arg Val i64} {aSid aCsym : Arg Val i32} {k : Tup Val [i64] → Expr Val Cont rs}
    (hctx : RawDagCtx .fullDtQuant in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m) (haIn0 : aIn0.val = in0Ptr)
    (hk : ∀ r : BitVec 64, (r ≠ 0#64 → 1 ≤ r.toNat ∧ ∃ cw : DtCtorWire,
        RawDtCtorFound p (UInt32.ofBitVec aSid.val) (UInt32.ofBitVec aCsym.val)
          (r.toNat - 1) cw) →
      wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.call (as := [i64, i32, i32]) (bs := [i64]) "cpc_dt_find_ctor"
      (aIn0, aSid, aCsym, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; rw [haIn0]; apply hFindCtor
  exact ⟨in0, p, rom, bytes certPtr cert ⋆ R, hctx.1.1, hctx.1.2.1, hctx.2.1,
    (hctx.2.2.2.2.2 rfl).1, sep_l2r hm, hk⟩
private theorem wp_call_unwrap_not_ret0 {Q : Post [i64]}
    (hUnwrap : Γ.Has "cpc_unwrap_not" cpcUnwrapNotSpec)
    {nid : Nat} {aIn0 aCert : Arg Val i64} {aNid : Arg Val i32}
    {eF : Tup Val [i32] → Expr Val Cont [i64]}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (haIn0 : aIn0.val = in0Ptr) (haCert : aCert.val = certPtr)
    (hnid : nid < p.nodes.size + c.nodesX.size) (haNid : aNid.val.toNat = nid)
    (herr0 : Q (0#64, ()) m)
    (hk : ∀ a : UInt32, dagUnwrapNot? ⟨p, c⟩ nid = some a → a ≠ noneId →
      a.toNat < p.nodes.size + c.nodesX.size → wp Γ Q X (eF (a.toBitVec, ())) m) :
    wp Γ Q X
      (.call (as := [i64, i64, i32]) (bs := [i32]) "cpc_unwrap_not" (aIn0, aCert, aNid, ()) fun r =>
        .let_ ⟨.cmp .eq i32 .bool rfl, (.var r.1, .imm 4294967295, ())⟩ fun cmp =>
        .jnz (.var cmp.1) (.ret (.imm 0, ())) (eF r)) m :=
  wp_call_unwrap_not_ctx hUnwrap hctx hm haIn0 haCert hnid haNid fun _ _ hSome =>
    wp_cmp_eq_ret0 herr0 fun hc => by
      rcases hSome hc with ⟨a, hu, hne, rfl, hlt⟩; exact hk a hu hne hlt
private theorem wp_call_bin_or_ret0 {Q : Post [i64]}
    (hBin : Γ.Has "cpc_bin_children" cpcBinChildrenSpec)
    {nid : Nat} {aIn0 aCert : Arg Val i64} {aNid aOp : Arg Val i32}
    {eF : Tup Val [i64] → Expr Val Cont [i64]}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (haIn0 : aIn0.val = in0Ptr) (haCert : aCert.val = certPtr)
    (hnid : nid < p.nodes.size + c.nodesX.size) (haNid : aNid.val.toNat = nid)
    (haOp : aOp.val = 0x000A#32) (herr0 : Q (0#64, ()) m)
    (hk : ∀ pq : BitVec 64, ∀ l0 l1 : UInt32,
      dagBinChildren? ⟨p, c⟩ nid NodeOp.or.toUInt16 = some (l0, l1) →
      BitVec.setWidth 32 pq = l0.toBitVec →
      BitVec.setWidth 32 (pq >>> (32 : BitVec 64)) = l1.toBitVec →
      l0.toNat < p.nodes.size + c.nodesX.size → l1.toNat < p.nodes.size + c.nodesX.size →
      wp Γ Q X (eF (pq, ())) m) :
    wp Γ Q X
      (.call (as := [i64, i64, i32, i32]) (bs := [i64]) "cpc_bin_children"
        (aIn0, aCert, aNid, aOp, ()) fun r =>
        .let_ ⟨.cmp .eq i64 .bool rfl, (.var r.1, .imm 18446744073709551615, ())⟩ fun cmp =>
        .jnz (.var cmp.1) (.ret (.imm 0, ())) (eF r)) m :=
  wp_call_bin_children_or_ctx hBin hctx hm haIn0 haCert hnid haNid haOp fun pq hOk =>
    wp_cmp_eq_ret0 herr0 fun hc => by
      rcases hOk hc with ⟨l0, l1, hb, hlo, hhi, hl0, hl1⟩; exact hk pq l0 l1 hb hlo hhi hl0 hl1
private theorem wp_call_spack_dt_ret0 {Q : Post [i64]}
    (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    {nid : Nat} {aIn0 aCert : Arg Val i64} {aNid : Arg Val i32}
    {eF : Expr Val Cont [i64]}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (haIn0 : aIn0.val = in0Ptr) (haCert : aCert.val = certPtr)
    (hnid : nid < p.nodes.size + c.nodesX.size) (haNid : aNid.val.toNat = nid)
    (herr0 : Q (0#64, ()) m)
    (hk : (∃ dtId, (⟨p, c⟩ : DagView).nodeSortExt nid = .dt dtId) → wp Γ Q X eF m) :
    wp Γ Q X
      (.call (as := [i64, i64, i32]) (bs := [i64]) "cpc_node_spack" (aIn0, aCert, aNid, ()) fun r =>
        .let_ ⟨.lshr i64, (.var r.1, .imm 32, ())⟩ fun sh =>
        .let_ ⟨.cmp .ne i64 .bool rfl, (.var sh.1, .imm 9, ())⟩ fun cmp =>
        .jnz (.var cmp.1) (.ret (.imm 0, ())) eF) m :=
  wp_call_spack_dt_ctx hSpack hctx hm haIn0 haCert hnid haNid fun hsp =>
    head_wp_lshr_imm rfl rfl (wp_cmp_ne_ret0 herr0 fun hc => hk (hsp hc))
private theorem wp_ld_sort_find_ctor_ret0 {Q : Post [i64]}
    (hFindCtor : Γ.Has "cpc_dt_find_ctor" cpcDtFindCtorSpec)
    {addr : BitVec 64} {Rnr : Mem 64 → Prop} {nr : CpcNodeRec}
    {aIn0 : Arg Val i64} {aCsym : Arg Val i32}
    {eF : Tup Val [i64] → Expr Val Cont [i64]}
    (hctx : RawDagCtx .fullDtQuant in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (hmNr : (bytes addr nr.toBytes ⋆ Rnr) m) (haIn0 : aIn0.val = in0Ptr)
    (herr0 : Q (0#64, ()) m)
    (hk : ∀ fcR : BitVec 64, 1 ≤ fcR.toNat → ∀ cw : DtCtorWire,
      RawDtCtorFound p (UInt32.ofBitVec nr.sort_id) (UInt32.ofBitVec aCsym.val)
        (fcR.toNat - 1) cw →
      wp Γ Q X (eF (fcR, ())) m) :
    wp Γ Q X
      (.let_ ⟨.add i64, (.var addr, .imm 12, ())⟩ fun p =>
       .load i32 (.var p.1) fun ld =>
       .call (as := [i64, i32, i32]) (bs := [i64]) "cpc_dt_find_ctor"
         (aIn0, .var ld, aCsym, ()) fun r =>
       .let_ ⟨.cmp .eq i64 .bool rfl, (.var r.1, .imm 0, ())⟩ fun cmp =>
       .jnz (.var cmp.1) (.ret (.imm 0, ())) (eF r)) m :=
  wp_nr_ld_sort_id hmNr (wp_call_find_ctor_ctx hFindCtor hctx hm haIn0 fun fcR hOk =>
    wp_cmp_eq_ret0 herr0 fun hc => by
      rcases hOk hc with ⟨hge1, cw, hfound⟩; exact hk fcR hge1 cw hfound)
end DagCtxSteppers

private theorem wp_dt_hdr_open {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hDtOff : Γ.Has "cpc_prob_dt_off" cpcProbDtOffSpec)
    {in0Ptr : BitVec 64} {in0 : List UInt8} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Tup Val [i64] → Expr Val Cont rs}
    (hpf : RawProbFramed in0) (hfit : in0Ptr.toNat + in0.length < 2 ^ 64)
    (h64 : 64 ≤ in0.length) (hm : (bytes in0Ptr in0 ⋆ R) m)
    (hk : wp Γ Q X (k (in0Ptr + BitVec.ofNat 64 (probHdrAt in0).toWire.layout.dtOff, ())
      (BitVec.setWidth 64 (probHdrAt in0).n_dt, ())) m) :
    wp Γ Q X (.call (as := [i64]) (bs := [i64]) "cpc_prob_dt_off" (.var in0Ptr, ()) fun r =>
      .let_ ⟨.add i64, (.var in0Ptr, .var r.1, ())⟩ fun b =>
      .let_ ⟨.add i64, (.var in0Ptr, .imm 36, ())⟩ fun p =>
      .load i32 (.var p.1) fun ld =>
      .let_ ⟨.zext 32 64, (.var ld, ())⟩ fun z => k b z) m :=
  wp_call_dt_off hDtOff hpf hfit hm rfl (head_wp_add rfl rfl
    (wp_hdr64_ld_u32 36 (bytes_focus_probHdr h64 (nat_len_le_pow64 hfit) hm)
      (CpcProbHdr.toBytes_length _) (by decide) (CpcProbHdr.slice_n_dt _)
      (head_wp_zext rfl (by decide) hk)))

private theorem wp_dt_ctor_step2 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {JI : Cont [i64, i32]} {pCur : BitVec 64} {nSel c : BitVec 32}
    (h : JI (pCur + (2 : Val i64) + BitVec.setWidth 64 nSel, c + (1 : Val i32), ()) m) :
    wp Γ Q X (.let_ ⟨.add i64, (.var pCur, .imm 2, ())⟩ fun p2 =>
      .let_ ⟨.zext 32 64, (.var nSel, ())⟩ fun z =>
      .let_ ⟨.add i64, (.var p2.1, .var z.1, ())⟩ fun pn =>
      .let_ ⟨.add i32, (.var c, .imm 1, ())⟩ fun cn =>
      .jump JI (.var pn.1, .var cn.1, ())) m :=
  head_wp_add rfl rfl (head_wp_zext rfl (by decide) (head_wp_add rfl rfl
    (head_wp_add rfl rfl (head_wp_jump rfl rfl h))))
private theorem wp_dt_ctor_step3 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {JI : Cont [i64, i32, i32]} {pCur : BitVec 64} {nSel ok c : BitVec 32}
    (h : JI (pCur + (2 : Val i64) + BitVec.setWidth 64 nSel, ok, c + (1 : Val i32), ()) m) :
    wp Γ Q X (.let_ ⟨.add i64, (.var pCur, .imm 2, ())⟩ fun p2 =>
      .let_ ⟨.zext 32 64, (.var nSel, ())⟩ fun z =>
      .let_ ⟨.add i64, (.var p2.1, .var z.1, ())⟩ fun pn =>
      .let_ ⟨.add i32, (.var c, .imm 1, ())⟩ fun cn =>
      .jump JI (.var pn.1, .var ok, .var cn.1, ())) m :=
  head_wp_add rfl rfl (head_wp_zext rfl (by decide) (head_wp_add rfl rfl
    (head_wp_add rfl rfl (head_wp_jump rfl rfl h))))
private theorem wp_dt_ctor_step4 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {JI : Cont [i64, i32, i32, i32]} {pCur : BitVec 64} {nSel f1 f2 c : BitVec 32}
    (h : JI (pCur + (2 : Val i64) + BitVec.setWidth 64 nSel, f1, f2, c + (1 : Val i32), ()) m) :
    wp Γ Q X (.let_ ⟨.add i64, (.var pCur, .imm 2, ())⟩ fun p2 =>
      .let_ ⟨.zext 32 64, (.var nSel, ())⟩ fun z =>
      .let_ ⟨.add i64, (.var p2.1, .var z.1, ())⟩ fun pn =>
      .let_ ⟨.add i32, (.var c, .imm 1, ())⟩ fun cn =>
      .jump JI (.var pn.1, .var f1, .var f2, .var cn.1, ())) m :=
  head_wp_add rfl rfl (head_wp_zext rfl (by decide) (head_wp_add rfl rfl
    (head_wp_add rfl rfl (head_wp_jump rfl rfl h))))

/-! ## 2. `cpc_dt_find_ctor`, `cpc_dt_find_pair`, and `cpc_dt_term_ctor` WP Proofs -/

public theorem cpc_dt_find_ctor_wp (Γ : Env)
    (hDtOff : Γ.Has "cpc_prob_dt_off" cpcProbDtOffSpec)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) :
    ∀ xs m Q X, cpcDtFindCtorSpec xs m Q X → Func.wp Γ cpc_dt_find_ctor_body xs m Q X := by
  rintro ⟨in0Ptr, sortId, ctorSym, ⟨⟩⟩ m Q X ⟨in0, p, rom, R, hpf, hfit, hsp, hdtWf, hm, hQ⟩
  rcases decodeDtTable_of_dtDeclsWf hdtWf with ⟨dts, hdec, hdtAt0⟩
  rcases prob_dt_setup (in0Ptr := in0Ptr) hsp with ⟨h64, hdtSz, hdt32, _, _, _⟩
  dsimp only [Func.wp, cpc_dt_find_ctor_body]
  refine wp_dt_hdr_open hDtOff hpf hfit h64 hm ?_
  refine wp_loop_inv_same (ts := [i64])
    (fun x => x.1.toNat ≤ p.dt.size ∧ ∃ rem : List DtDeclWire,
      (∀ d ∈ rem, d ∈ dts.toList) ∧ DtDeclsAt p.dt x.1.toNat rem p.dt.size)
    (fun x => p.dt.size - x.1.toNat)
    (fun J hJ => head_wp_jump rfl rfl
      (hJ (0#64, ()) ⟨Nat.zero_le _, dts.toList, fun _ h => h, hdtAt0⟩))
    (fun J x hInv ih => ?_)
  rcases x with ⟨pos, ⟨⟩⟩; rcases hInv with ⟨_, rem, hremSub, hremAt⟩
  refine wp_cmp_ult_jnz (fun hc => ?_) (fun _ => head_wp_ret rfl (hQ 0#64 (fun h => absurd rfl h)))
  have hposLt : pos.toNat < p.dt.size := by
    dsimp [Arg.val] at hc; rw [bv32_setWidth64_toNat, ← hdtSz] at hc; exact hc
  cases rem with
  | nil => exact absurd (hremAt.1 ▸ hposLt) (Nat.lt_irrefl _)
  | cons dw rest =>
    have hdwMem : dw ∈ dts.toList := hremSub dw (List.mem_cons_self ..)
    refine dtDeclWire_step_props hdt32 hremAt fun mid hposLt' hpos1Lt hposAdd1 hposAdd2 hmidGe
      hmidLe hws0 hncNat hctSz32 hctAt hrestAt => ?_
    refine wp_dt_rd2 hRd32 hsp hfit hm rfl rfl hposAdd1 hposLt' hpos1Lt (head_wp_add rfl rfl ?_)
    refine wp_loop_inv_same (ts := [i64, i32])
      (fun y => pos.toNat + 2 ≤ y.1.toNat ∧ y.1.toNat ≤ mid ∧
        y.2.1.toNat ≤ dw.ctors.size ∧ ∃ crem : List DtCtorWire,
          (∀ cw ∈ crem, cw ∈ dw.ctors.toList) ∧
          DtCtorsAt p.dt y.1.toNat crem mid ∧ y.2.1.toNat + crem.length = dw.ctors.size)
      (fun y => dw.ctors.size - y.2.1.toNat)
      (fun JI hJI => head_wp_jump rfl rfl (hJI (pos + (2 : Val i64), 0#32, ())
        ⟨hposAdd2.symm ▸ Nat.le_refl _, hposAdd2.symm ▸ hmidGe,
         Nat.zero_le _, dw.ctors.toList, fun _ h => h, hposAdd2.symm ▸ hctAt, by simp⟩))
      (fun JI y hInvI ihI => ?_)
    rcases y with ⟨pCur, c, ⟨⟩⟩
    rcases hInvI with ⟨hpGe2, hpLeMid, hcLe, crem, hcremSub, hcremAt, hcLen⟩
    refine wp_cmp_ult_jnz (fun hc => ?_) (fun hcGe => ?_)
    · have hcLt : c.toNat < dw.ctors.size := hncNat ▸ hc
      cases crem with
      | nil => exact absurd hcLen (fun h => crem_nil_absurd hcLt h)
      | cons cw crest =>
        have hcwMem : cw ∈ dw.ctors.toList := hcremSub cw (List.mem_cons_self ..)
        refine dtCtorWire_step_props hmidLe hdt32 hcremAt fun mid2 hpLt hp1Lt hfitC hmid2Eq
          hmid2Le hpAdd1 hcw0 hcw1 hcwSels hpNext hcrestAt => ?_
        refine wp_dt_rd2 hRd32 hsp hfit hm rfl rfl hpAdd1 hpLt hp1Lt ?_
        have hcSucc : (c + (1 : Val i32)).toNat = c.toNat + 1 :=
          cpc_bv32_succ_val_toNat (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hcLt) hctSz32)
        have hpAdd3 : (pCur + (3 : Val i64)).toNat = pCur.toNat + 3 :=
          bv64_add_const_toNat (c := 3)
            (nat_add_lt_pow64_of_lt32 (Nat.lt_trans hpLt hdt32) (by decide))
        refine wp_join0_same_unit
          (fun _ => wp_dt_ctor_step2 (ihI (_, c + (1 : Val i32), ())
            (by dsimp only; rw [hcSucc]; exact nat_sub_lt_succ hcLt)
            ⟨by rw [hpNext, ← hmid2Eq]
                exact Nat.le_trans hpGe2
                  (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)),
             hpNext ▸ hmid2Le, hcSucc.symm ▸ Nat.succ_le_of_lt hcLt, crest,
             fun x hx => hcremSub x (List.mem_cons_of_mem _ hx), hpNext ▸ hcrestAt,
             by rw [hcSucc]; exact nat_succ_add_pred hcLen⟩))
          (fun _ hJskip => ?_)
        refine wp_cmp_eq_jump_r hJskip fun hdsEq => wp_cmp_eq_jump_r hJskip fun hcsEq => ?_
        have hdsMatch : dw.sortId = UInt32.ofBitVec sortId := by
          dsimp [Arg.val] at hdsEq; rw [hws0] at hdsEq; exact UInt32.toBitVec_inj.mp hdsEq
        have hcsMatch : cw.ctorSym = UInt32.ofBitVec ctorSym := by
          dsimp [Arg.val] at hcsEq; rw [hcw0] at hcsEq; exact UInt32.toBitVec_inj.mp hcsEq
        refine head_wp_add rfl rfl (head_wp_ret rfl ?_)
        apply hQ (pCur + (3 : Val i64)); intro _; rw [hpAdd3]
        refine ⟨Nat.le_add_left 1 _, cw, dts, hdec, dw, hdwMem, hdsMatch, hcwMem, hcsMatch,
          Nat.le_add_left 2 _, hfitC, ?_, fun j hj => ?_⟩
        · change p.dt[pCur.toNat + 1]? = _; rw [Array.getElem?_eq_getElem hp1Lt, hcw1]
        · change p.dt[pCur.toNat + 2 + j]? = _; rw [hcwSels j hj, Array.getElem?_eq_getElem hj]
    · cases crem with
      | cons _ _ => exact absurd hcLen (fun h => crem_cons_absurd (hncNat ▸ hcGe) h)
      | nil =>
        have hpEqMid : pCur.toNat = mid := hcremAt.1.symm
        have hltM : pos.toNat < mid :=
          Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hmidGe
        exact head_wp_jump rfl rfl (ih (pCur, ())
          (by dsimp only; rw [hpEqMid]; exact Nat.sub_lt_sub_left hposLt hltM)
          ⟨hpEqMid ▸ hmidLe, rest, fun d hdM => hremSub d (List.mem_cons_of_mem _ hdM),
           hpEqMid.symm ▸ hrestAt⟩)

private theorem wp_let_tail {α : Type} {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {f : α → Expr Val Cont [i64]} {a : α} (h : ∀ k, a = k → wp Γ Q X (f k) m) :
    wp Γ Q X (f a) m := h a rfl
private theorem wp_let_tail2 {rs : List Ty} {α β : Type} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} {f : α → β → Expr Val Cont rs} {a : α} {b : β}
    (h : ∀ k1 k2, a = k1 → b = k2 → wp Γ Q X (f k1 k2) m) : wp Γ Q X (f a b) m := h a b rfl rfl
private theorem wp_let_tail3 {α β γ : Type} {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {f : α → β → γ → Expr Val Cont [i64]} {a : α} {b : β} {c : γ}
    (h : ∀ k1 k2 k3, a = k1 → b = k2 → c = k3 → wp Γ Q X (f k1 k2 k3) m) :
    wp Γ Q X (f a b c) m := h a b c rfl rfl rfl
private theorem wp_let_tail5 {α1 α2 α3 α4 α5 : Type} {Γ : Env} {Q : Post [i64]} {X : XPost}
    {m : Mem 64} {f : α1 → α2 → α3 → α4 → α5 → Expr Val Cont [i64]} {a1 : α1} {a2 : α2} {a3 : α3}
    {a4 : α4} {a5 : α5} (h : ∀ k1 k2 k3 k4 k5, a1 = k1 → a2 = k2 → a3 = k3 → a4 = k4 → a5 = k5 →
      wp Γ Q X (f k1 k2 k3 k4 k5) m) : wp Γ Q X (f a1 a2 a3 a4 a5) m :=
  h a1 a2 a3 a4 a5 rfl rfl rfl rfl rfl
private c0_subexpr_slice! dtFindPairSlice from cpc_dt_find_pair_body at []
  cut [kPairInner at [after_call "cpc_prob_dt_off", to_loop, body 0, to_jnz, jnzT,
         after_call "cpc_rd_u32", after_call "cpc_rd_u32", to_loop]]
public theorem cpc_dt_find_pair_wp (Γ : Env)
    (hDtOff : Γ.Has "cpc_prob_dt_off" cpcProbDtOffSpec)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) :
    ∀ xs m Q X, cpcDtFindPairSpec xs m Q X → Func.wp Γ cpc_dt_find_pair_body xs m Q X := by
  rintro ⟨in0Ptr, sortId, c1, c2, ⟨⟩⟩ m Q X ⟨in0, p, rom, R, hpf, hfit, hsp, hdtWf, hm, hQ⟩
  rcases decodeDtTable_of_dtDeclsWf hdtWf with ⟨dts, hdec, hdtAt0⟩
  rcases prob_dt_setup (in0Ptr := in0Ptr) hsp with ⟨h64, hdtSz, hdt32, _, _, _⟩
  fsplit_wp dtFindPairSlice_eq
  refine wp_let_tail fun kPairInner hkPairInner => ?_
  unfold dtFindPairSlice
  refine wp_dt_hdr_open hDtOff hpf hfit h64 hm ?_
  refine wp_loop_inv_same (ts := [i64])
    (fun x => x.1.toNat ≤ p.dt.size ∧ ∃ rem : List DtDeclWire,
      (∀ d ∈ rem, d ∈ dts.toList) ∧ DtDeclsAt p.dt x.1.toNat rem p.dt.size)
    (fun x => p.dt.size - x.1.toNat)
    (fun J hJ => head_wp_jump rfl rfl
      (hJ (0#64, ()) ⟨Nat.zero_le _, dts.toList, fun _ h => h, hdtAt0⟩))
    (fun J x hInv ih => ?_)
  rcases x with ⟨pos, ⟨⟩⟩; rcases hInv with ⟨_, rem, hremSub, hremAt⟩
  refine wp_cmp_ult_jnz (fun hc => ?_)
    (fun _ => head_wp_ret rfl (hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))))
  have hposLt : pos.toNat < p.dt.size := by
    dsimp [Arg.val] at hc; rw [bv32_setWidth64_toNat, ← hdtSz] at hc; exact hc
  cases rem with
  | nil => exact absurd (hremAt.1 ▸ hposLt) (Nat.lt_irrefl _)
  | cons dw rest =>
    have hdwMem : dw ∈ dts.toList := hremSub dw (List.mem_cons_self ..)
    refine dtDeclWire_step_props hdt32 hremAt fun mid hposLt' hpos1Lt hposAdd1 hposAdd2 hmidGe
      hmidLe hws0 hncNat hctSz32 hctAt hrestAt => ?_
    refine wp_dt_rd2 hRd32 hsp hfit hm rfl rfl hposAdd1 hposLt' hpos1Lt (head_wp_add rfl rfl ?_)
    rw [← hkPairInner]
    refine wp_loop_inv_same (ts := [i64, i32, i32, i32])
      (fun y =>
        pos.toNat + 2 ≤ y.1.toNat ∧ y.1.toNat ≤ mid ∧ y.2.2.2.1.toNat ≤ dw.ctors.size ∧
        (y.2.1 = 1#32 → dw.sortId = UInt32.ofBitVec sortId ∧
          ∃ cw1 ∈ dw.ctors.toList, cw1.ctorSym = UInt32.ofBitVec c1) ∧
        (y.2.2.1 = 1#32 → dw.sortId = UInt32.ofBitVec sortId ∧
          ∃ cw2 ∈ dw.ctors.toList, cw2.ctorSym = UInt32.ofBitVec c2) ∧
        ∃ crem : List DtCtorWire, (∀ cw ∈ crem, cw ∈ dw.ctors.toList) ∧
          DtCtorsAt p.dt y.1.toNat crem mid ∧ y.2.2.2.1.toNat + crem.length = dw.ctors.size)
      (fun y => dw.ctors.size - y.2.2.2.1.toNat)
      (fun JI hJI => head_wp_jump rfl rfl (hJI (pos + (2 : Val i64), 0#32, 0#32, 0#32, ())
        ⟨hposAdd2.symm ▸ Nat.le_refl _, hposAdd2.symm ▸ hmidGe, Nat.zero_le _,
         fun h => absurd (by exact h : 0#32 = 1#32) (by decide),
         fun h => absurd (by exact h : 0#32 = 1#32) (by decide),
         dw.ctors.toList, fun _ h => h, hposAdd2.symm ▸ hctAt, by simp⟩))
      (fun JI y hInvI ihI => ?_)
    rcases y with ⟨pCur, f1, f2, c, ⟨⟩⟩
    rcases hInvI with ⟨hpGe2, hpLeMid, hcLe, hf1, hf2, crem, hcremSub, hcremAt, hcLen⟩
    refine wp_cmp_ult_jnz (fun hc => ?_) (fun hcGe => ?_)
    · have hcLt : c.toNat < dw.ctors.size := hncNat ▸ hc
      cases crem with
      | nil => exact absurd hcLen (fun h => crem_nil_absurd hcLt h)
      | cons cw crest =>
        have hcwMem : cw ∈ dw.ctors.toList := hcremSub cw (List.mem_cons_self ..)
        refine dtCtorWire_step_props hmidLe hdt32 hcremAt fun mid2 hpLt hp1Lt _ hmid2Eq hmid2Le
          hpAdd1 hcw0 _ _ hpNext hcrestAt => ?_
        refine wp_dt_rd2 hRd32 hsp hfit hm rfl rfl hpAdd1 hpLt hp1Lt ?_
        have hcSucc : (c + (1 : Val i32)).toNat = c.toNat + 1 :=
          cpc_bv32_succ_val_toNat (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hcLt) hctSz32)
        refine wp_join_same (ts := [i32, i32])
          (fun z =>
            (z.1 = 1#32 → dw.sortId = UInt32.ofBitVec sortId ∧
              ∃ cw1 ∈ dw.ctors.toList, cw1.ctorSym = UInt32.ofBitVec c1) ∧
            (z.2.1 = 1#32 → dw.sortId = UInt32.ofBitVec sortId ∧
              ∃ cw2 ∈ dw.ctors.toList, cw2.ctorSym = UInt32.ofBitVec c2))
          (fun _ z hz => wp_dt_ctor_step4 (ihI (_, z.1, z.2.1, c + (1 : Val i32), ())
            (by dsimp only; rw [hcSucc]; exact nat_sub_lt_succ hcLt)
            ⟨by rw [hpNext, ← hmid2Eq]
                exact Nat.le_trans hpGe2
                  (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)),
             hpNext ▸ hmid2Le, hcSucc.symm ▸ Nat.succ_le_of_lt hcLt, hz.1, hz.2, crest,
             fun x hx => hcremSub x (List.mem_cons_of_mem _ hx), hpNext ▸ hcrestAt,
             by rw [hcSucc]; exact nat_succ_add_pred hcLen⟩))
          (fun _ hJf => ?_)
        refine wp_cmp_eq_jump_r (hJf (f1, f2, ()) ⟨hf1, hf2⟩) fun hc => ?_
        have hdsMatch : dw.sortId = UInt32.ofBitVec sortId := by
          dsimp [Arg.val] at hc; rw [hws0] at hc; exact UInt32.toBitVec_inj.mp hc
        refine wp_join_same (ts := [i32])
          (fun z => z.1 = 1#32 → dw.sortId = UInt32.ofBitVec sortId ∧
            ∃ cw1 ∈ dw.ctors.toList, cw1.ctorSym = UInt32.ofBitVec c1)
          (fun _ z hf1' => by
            rcases z with ⟨f1', ⟨⟩⟩
            refine wp_join_same (ts := [i32])
              (fun w => w.1 = 1#32 → dw.sortId = UInt32.ofBitVec sortId ∧
                ∃ cw2 ∈ dw.ctors.toList, cw2.ctorSym = UInt32.ofBitVec c2)
              (fun _ w hf2' => head_wp_jump rfl rfl (hJf (f1', w.1, ()) ⟨hf1', hf2'⟩))
              (fun _ hJf2 => wp_cmp_eq_jnz
                (fun hc => head_wp_jump rfl rfl (hJf2 (1#32, ()) fun _ => by
                  dsimp [Arg.val] at hc; rw [hcw0] at hc
                  exact ⟨hdsMatch, cw, hcwMem, UInt32.toBitVec_inj.mp hc⟩))
                (fun _ => head_wp_jump rfl rfl (hJf2 (f2, ()) hf2))))
          (fun _ hJf1 => wp_cmp_eq_jnz
            (fun hc => head_wp_jump rfl rfl (hJf1 (1#32, ()) fun _ => by
              dsimp [Arg.val] at hc; rw [hcw0] at hc
              exact ⟨hdsMatch, cw, hcwMem, UInt32.toBitVec_inj.mp hc⟩))
            (fun _ => head_wp_jump rfl rfl (hJf1 (f1, ()) hf1)))
    · cases crem with
      | cons _ _ => exact absurd hcLen (fun h => crem_cons_absurd (hncNat ▸ hcGe) h)
      | nil =>
        have hpEqMid : pCur.toNat = mid := hcremAt.1.symm
        have hltM : pos.toNat < mid :=
          Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hmidGe
        have hih : wp Γ Q X (.jump J (.var pCur, ())) m :=
          head_wp_jump rfl rfl (ih (pCur, ())
            (by dsimp only; rw [hpEqMid]; exact Nat.sub_lt_sub_left hposLt hltM)
            ⟨hpEqMid ▸ hmidLe, rest, fun d hdM => hremSub d (List.mem_cons_of_mem _ hdM),
             hpEqMid.symm ▸ hrestAt⟩)
        refine wp_cmp_eq_jnz (fun hf1Eq => wp_cmp_eq_jnz (fun hf2Eq => head_wp_ret rfl
          (hQ 1#64 (Or.inr rfl) fun _ => by
            rcases hf1 hf1Eq with ⟨hdsM, cw1, hcw1M, hc1E⟩
            rcases hf2 hf2Eq with ⟨_, cw2, hcw2M, hc2E⟩
            exact ⟨dts, hdec, dw, hdwMem, hdsM, ⟨cw1, hcw1M, hc1E⟩, ⟨cw2, hcw2M, hc2E⟩⟩))
          (fun _ => hih)) (fun _ => hih)

private c0_subexpr_slice! dtTermCtorSlice from cpc_dt_term_ctor_body at []
  cut [kTermBody at [after_call "cpc_node_addr", to_group, body 0],
       kTermEntry at [after_call "cpc_node_addr", to_group, entry]]
public theorem cpc_dt_term_ctor_wp (Γ : Env)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) :
    ∀ xs m Q X, cpcDtTermCtorSpec xs m Q X → Func.wp Γ cpc_dt_term_ctor_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, tid, ⟨⟩⟩ m Q X
    ⟨in0, cert, p, rom, c, allSorts, allSyms, allNodes, R, hctx, htid, hm, hQ⟩
  have hinv := rawDagCtx_inv hctx; have hpHdr := hinv.2.2.1; have hsyP := hinv.2.2.2.2.2.1
  let ph := probHdrAt in0; have hin0Le : in0.length ≤ 2 ^ 64 := nat_len_le_pow64 hctx.1.2.1
  have hmIn0 : (bytes in0Ptr in0 ⋆ (bytes certPtr cert ⋆ R)) m := sep_l2r hm
  have hmPh := bytes_focus_probHdr hctx.1.1.1 hin0Le hmIn0
  fsplit_wp dtTermCtorSlice_eq
  refine wp_let_tail2 fun kTermBody kTermEntry hkTermBody hkTermEntry => ?_
  unfold dtTermCtorSlice
  refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl htid rfl fun wnr _ hwnr hmNode => ?_
  refine nr_opar_info hctx htid hwnr fun ha0Eq ha1Eq _ hopIff harIff hsymRefB hsymAppB _ _ => ?_
  have hopRefIff := hopIff NodeOp.symRef.toUInt16; have hopAppIff := hopIff NodeOp.symApp.toUInt16
  have harRefIff := harIff .symRef; have harAppIff := harIff .symApp
  refine wp_nr_ld_opar hmNode (head_wp_and rfl rfl (wp_nr_ld_opar hmNode
    (head_wp_lshr_imm rfl rfl ?_)))
  refine wp_join_same (ts := [i32])
    (fun z => ∃ csym : UInt32, z.1 = csym.toBitVec ∧
      (if wnr.ar == .symRef && wnr.op == NodeOp.symRef.toUInt16 && wnr.a1 == 0 then some wnr.a0
       else if wnr.ar == .symApp && wnr.op == NodeOp.symApp.toUInt16 && 2 ≤ wnr.a1.toNat then
         ((⟨p, c⟩ : DagView).poolForNode tid.toNat)[wnr.a0.toNat]?
       else none) = some csym)
    (fun _ z hz => ?_) (fun _ hJcs => ?_)
  · rcases z with ⟨csymW, ⟨⟩⟩; rcases hz with ⟨csym, hcsymBv, hcsymOpt⟩
    rw [← hkTermBody]; subst hcsymBv
    refine wp_hdr64_ld_u32 12 hmPh (CpcProbHdr.toBytes_length ph) (by decide)
      (CpcProbHdr.slice_n_syms ph) ?_
    have hnSymsEq : ph.n_syms.toNat = p.syms.size := by rw [hsyP, hpHdr]; rfl
    refine wp_cmp_uge_jnz (fun hgeB => ?_) (fun hltB => ?_)
    · have hge : p.syms.size ≤ csym.toNat := hnSymsEq ▸ hgeB
      refine head_wp_ret rfl ?_
      have hnone : dagDtTermCtor? ⟨p, c⟩ tid.toNat = none := by
        unfold dagDtTermCtor?; simp only [hwnr, hcsymOpt]; simp [Nat.not_lt.mpr hge]
      simpa [hnone] using hQ
    · have hltSyms : csym.toNat < p.syms.size := hnSymsEq ▸ hltB
      refine head_wp_add rfl rfl (wp_hdr64_ld_u32 8 hmPh (CpcProbHdr.toBytes_length ph) (by decide)
        (CpcProbHdr.slice_n_sorts ph) (head_wp_zext rfl (by decide)
          (head_wp_zext rfl (by decide) (head_wp_add rfl rfl (head_wp_shl_imm rfl rfl
            (head_wp_add rfl rfl (head_wp_add rfl rfl ?_)))))))
      have hsymLtRaw : csym.toNat < ph.n_syms.toNat := hnSymsEq.symm ▸ hltSyms
      have hyOff : 64 + 16 * (ph.n_sorts.toNat + csym.toNat) + 16 ≤ in0.length := by
        have hpb := probLayout_bounds hctx.1.1; dsimp only at hpb
        have h1 : 64 + 16 * (ph.n_sorts.toNat + csym.toNat) + 16 =
            64 + 16 * (ph.n_sorts.toNat + (csym.toNat + 1)) := by
          rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.add_assoc, Nat.add_assoc]
        have hle1 : 64 + 16 * (ph.n_sorts.toNat + csym.toNat) + 16 ≤
            (probHdrAt in0).toWire.layout.poolOff := by
          rw [h1, hpb.2.2.2.1]; exact Nat.add_le_add_left (Nat.mul_le_mul_left 16
            (Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_of_lt hsymLtRaw) _)
              (Nat.le_add_right _ _))) 64
        exact Nat.le_trans hle1 (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) hpb.2.2.2.2.2.1)
          (Nat.le_trans (hpb.2.2.2.2.2.2.2.1.symm ▸ Nat.le_add_right _ _)
            (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) hpb.2.2.2.2.2.2.2.2.2.1)
              (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) hpb.2.2.2.2.2.2.2.2.2.2.2.2.1)
                hpb.2.2.2.2.2.2.2.2.2.2.2.2.2.2))))
      have hmYr := bytes_focus_symRec hyOff hin0Le hmIn0
      let yr := symRecAt in0 (64 + 16 * (ph.n_sorts.toNat + csym.toNat))
      refine wp_load_bytes_off 4 rfl (by decide) hmYr (by
          dsimp only [Arg.val]; congr 1; rw [BitVec.add_assoc]; congr 1
          simpa [Nat.add_zero] using bv64_hdr_off3_eq ph.n_sorts csym.toBitVec 0#32)
        (by rw [yr.toBytes_length]; decide) (by rw [yr.toBytes_length]; decide)
        yr.slice_kind_arity ?_
      have hyrWire : yr.toWire? = some (p.syms[csym.toNat]'hltSyms) := by
        have hw := rawSymRec_toWire?_of_decode hctx.2.1 hctx.2.2.1 (sid := csym.toNat)
          (Nat.lt_of_lt_of_le hltSyms (Nat.le_add_right _ _))
        unfold rawSymRec DagView.symRec? at hw
        simp only [show csym.toNat < (probHdrAt in0).toWire.nSyms.toNat from hsymLtRaw, hltSyms,
          ↓reduceIte, ↓reduceDIte] at hw; exact hw
      have hctorIff : (yr.kind_arity &&& 0xFF#32) = 2#32 ↔
          (p.syms[csym.toNat]'hltSyms).kind = .ctorSym := by
        unfold CpcSymRec.toWire? SymRec.ofRaw? at hyrWire
        dsimp only [Bind.bind, Option.bind] at hyrWire
        cases hsk : SymKind.ofUInt8? (UInt32.ofBitVec yr.kind_arity).toUInt8 with
        | none => rw [hsk] at hyrWire; cases hyrWire
        | some sk =>
          rw [hsk] at hyrWire; rw [← Option.some.inj hyrWire]; dsimp only
          have hlo8 : (yr.kind_arity &&& 0xFF#32).toNat =
              (UInt32.ofBitVec yr.kind_arity).toUInt8.toNat := by
            rw [BitVec.toNat_and, show (0xFF#32 : BitVec 32).toNat = 2 ^ 8 - 1 from rfl,
              Nat.and_two_pow_sub_one_eq_mod]; rfl
          have hcode := symKind_toUInt8_of_ofUInt8? hsk
          refine ⟨fun h2 => by
              have hb2 : (UInt32.ofBitVec yr.kind_arity).toUInt8 = 2 :=
                UInt8.toNat_inj.mp (by rw [← hlo8, h2]; rfl)
              rw [hb2] at hsk; exact (Option.some.inj hsk).symm,
            fun hkc => by
              rw [hkc] at hcode
              exact BitVec.eq_of_toNat_eq (hlo8.trans (congrArg UInt8.toNat hcode.symm))⟩
      refine head_wp_and rfl rfl (wp_cmp_ne_jnz (fun hne2 => head_wp_ret rfl ?_)
        (fun heq2 => head_wp_ret rfl ?_))
      · have hkcF : ((p.syms[csym.toNat]'hltSyms).kind == .ctorSym) = false :=
          Bool.eq_false_iff.mpr fun h => hne2 (hctorIff.mpr ((symKind_beq_iff _ _).mp h))
        simpa [show dagDtTermCtor? ⟨p, c⟩ tid.toNat = none by
          unfold dagDtTermCtor?; rw [hwnr]; dsimp only; rw [hcsymOpt]; dsimp only
          simp [hltSyms, hkcF]] using hQ
      · have hkcT : ((p.syms[csym.toNat]'hltSyms).kind == .ctorSym) = true :=
          (symKind_beq_iff _ _).mpr (hctorIff.mp heq2)
        simpa [show dagDtTermCtor? ⟨p, c⟩ tid.toNat = some csym by
          unfold dagDtTermCtor?; rw [hwnr]; dsimp only; rw [hcsymOpt]; dsimp only
          simp [hltSyms, hkcT]] using hQ
  · rw [← hkTermEntry]
    have hretNone (hnone :
        (if wnr.ar == .symRef && wnr.op == NodeOp.symRef.toUInt16 && wnr.a1 == 0 then some wnr.a0
         else if wnr.ar == .symApp && wnr.op == NodeOp.symApp.toUInt16 && 2 ≤ wnr.a1.toNat then
           ((⟨p, c⟩ : DagView).poolForNode tid.toNat)[wnr.a0.toNat]?
         else none) = none) : Q (0xFFFFFFFF#32, ()) m := by
      have hd : dagDtTermCtor? ⟨p, c⟩ tid.toNat = none := by
        unfold dagDtTermCtor?; rw [hwnr]; dsimp only; rw [hnone]
      simpa [hd] using hQ
    refine wp_join0_same (¬ (wnr.ar = .symRef ∧ wnr.op = NodeOp.symRef.toUInt16 ∧ wnr.a1 = 0))
      (fun _ hnotRef => ?_) (fun _ hJelse => ?_)
    · have hrefB : (wnr.ar == .symRef && wnr.op == NodeOp.symRef.toUInt16 && wnr.a1 == 0) =
          false := Bool.eq_false_iff.mpr fun ht => by
        simp only [Bool.and_eq_true, arityCode_beq_iff, beq_iff_eq] at ht
        exact hnotRef ⟨ht.1.1, ht.1.2, ht.2⟩
      refine wp_cmp_eq_jnz (fun harAB => ?_) (fun harNe => head_wp_ret rfl (hretNone ?_))
      · have harA : wnr.ar = .symApp := harAppIff.mp harAB
        rcases hsymAppB harA with ⟨hopA, ha1Ge2, hpoolLe⟩
        refine wp_cmp_eq_jnz (fun _ => wp_nr_ld_a1 hmNode (wp_cmp_uge_jnz (fun _ => ?_)
            (fun hlt2 => False.elim (by
              dsimp [Arg.val] at hlt2; rw [ha1Eq] at hlt2; exact Nat.not_le.mpr hlt2 ha1Ge2))))
          (fun hopNe => False.elim (hopNe (hopAppIff.mpr hopA)))
        refine wp_call_pool_base_ctx hPoolBase tid.toNat hctx hm rfl rfl rfl ?_
        have ha0LtPool : wnr.a0.toNat < ((⟨p, c⟩ : DagView).poolForNode tid.toNat).size :=
          nat_lt_of_add_le hpoolLe (Nat.lt_of_lt_of_le (by decide : 0 < 2) ha1Ge2)
        refine wp_ld_nr_a0_rd_pool hRd32 hctx hm hmNode rfl ha0Eq ha0LtPool
          (head_wp_jump rfl rfl (hJcs (_, ()) ⟨_, rfl, ?_⟩))
        have happB : (wnr.ar == .symApp && wnr.op == NodeOp.symApp.toUInt16 &&
            decide (2 ≤ wnr.a1.toNat)) = true := by simp [harA, hopA, ha1Ge2, arityCode_beq_iff]
        simp only [hrefB, Bool.false_eq_true, ↓reduceIte, happB,
          Array.getElem?_eq_getElem ha0LtPool]; rfl
      · have haF : (wnr.ar == .symApp) = false :=
          Bool.eq_false_iff.mpr fun h => harNe (harAppIff.mpr ((arityCode_beq_iff _ _).mp h))
        simp [hrefB, haF]
    · refine wp_cmp_eq_jnz (fun harRB => ?_)
        (fun hneR => head_wp_jump rfl rfl (hJelse fun ⟨harR, _, _⟩ => hneR (harRefIff.mpr harR)))
      have harR : wnr.ar = .symRef := harRefIff.mp harRB
      rcases hsymRefB harR with ⟨hopR, ha1R⟩
      refine wp_cmp_eq_jnz (fun _ => wp_nr_ld_a1 hmNode (wp_cmp_eq_jnz (fun _ =>
          wp_ld_nr_a0 hmNode rfl (head_wp_jump rfl rfl (by
            rw [ha0Eq]; refine hJcs (wnr.a0.toBitVec, ()) ⟨wnr.a0, rfl, ?_⟩
            simp [harR, hopR, ha1R, arityCode_beq_iff])))
        (fun ha1Ne => False.elim (ha1Ne (by rw [ha1Eq, ha1R]; rfl)))))
        (fun hopNe => False.elim (hopNe (hopRefIff.mpr hopR)))

/-! ## 3. `cpc_check_dt_split` WP Proof -/

private theorem filterMap_range_pool_eq {pool : Array UInt32} {off cnt : Nat}
    (hbnd : off + cnt ≤ pool.size) :
    let lits := (List.range cnt).filterMap fun k => pool[off + k]?
    lits.length = cnt ∧
      ∀ k (hk : k < cnt), lits[k]? = some (pool[off + k]'(nat_add_lt_of_add_le hk hbnd)) := by
  dsimp only
  have heq : ((List.range cnt).filterMap fun k => pool[off + k]?) =
      (List.range cnt).map fun k => pool[off + k]?.getD 0 := by
    induction cnt with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.filterMap_append, List.map_append,
        ih (Nat.le_trans (Nat.add_le_add_left (Nat.le_succ n) off) hbnd)]
      simp [Array.getElem?_eq_getElem (nat_add_lt_of_add_le (Nat.lt_succ_self n) hbnd)]
  rw [heq]; refine ⟨by simp, fun k hk => by
    rw [List.getElem?_map, List.getElem?_range hk]
    simp [Array.getElem?_eq_getElem (nat_add_lt_of_add_le hk hbnd)]⟩
private theorem dtCtors_getElem_of_at {ws : Array UInt32} :
    ∀ (crem : List DtCtorWire) (pCur mid : Nat), DtCtorsAt ws pCur crem mid →
      ∀ (ctors : Array DtCtorWire) (c : Nat), ctors.toList.drop c = crem →
        ∀ cw crest, crem = cw :: crest → ∃ hc : c < ctors.size, ctors[c]'hc = cw := by
  intro crem _ _ _ ctors c hdrop cw crest hcons; rw [hcons] at hdrop
  have hltL : c < ctors.toList.length := Classical.byContradiction fun hge => by
    rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt hge)] at hdrop; cases hdrop
  have h1 := List.drop_eq_getElem_cons hltL; rw [hdrop] at h1
  exact ⟨by simpa using hltL, by simpa [Array.getElem_toList] using (List.cons.inj h1).1.symm⟩

private def DtSplitShape (in0Ptr certPtr : BitVec 64) (in0 cert : List UInt8)
    (p : Prob) (c : Cert) (concl carVal : BitVec 32) (wcnr : NodeRec) :
    Tup Val [i32, i32, i64] → Prop :=
  fun x =>
    let clen := x.1; let t0 := x.2.1; let cpbase := x.2.2.1
    t0.toNat < p.nodes.size + c.nodesX.size ∧
    ∃ lits : List UInt32, lits.length = clen.toNat ∧
      ((clen = 1#32 ∧ lits = [UInt32.ofNat concl.toNat]) ∨
       (clen = 2#32 ∧ carVal = 2#32 ∧ wcnr.ar = .inline2 ∧ wcnr.op = NodeOp.or.toUInt16 ∧
         wcnr.a0.toNat < p.nodes.size + c.nodesX.size ∧
         wcnr.a1.toNat < p.nodes.size + c.nodesX.size ∧ lits = [wcnr.a0, wcnr.a1]) ∨
       (2 ≤ clen.toNat ∧ carVal ≠ 2#32 ∧ clen = wcnr.a1.toBitVec ∧
         wcnr.ar = .pooled ∧ wcnr.op = NodeOp.or.toUInt16 ∧
         cpbase = rawLocalPoolBase (decide ((probHdrAt in0).toWire.nNodes.toNat ≤ concl.toNat))
           in0Ptr certPtr in0 cert ∧
         wcnr.a0.toNat + wcnr.a1.toNat ≤ ((⟨p, c⟩ : DagView).poolForNode concl.toNat).size ∧
         (∀ j (_hj : j < wcnr.a1.toNat)
           (h0 : wcnr.a0.toNat + j < ((⟨p, c⟩ : DagView).poolForNode concl.toNat).size),
           (((⟨p, c⟩ : DagView).poolForNode concl.toNat)[wcnr.a0.toNat + j]'h0).toNat <
             p.nodes.size + c.nodesX.size) ∧
         lits = ((List.range wcnr.a1.toNat).filterMap fun k =>
           ((⟨p, c⟩ : DagView).poolForNode concl.toNat)[wcnr.a0.toNat + k]?)))

private c0_subexpr_slice! dtSplitSlice from cpc_check_dt_split_body at []
  cut [kSplitShape at [after_call "cpc_prob_dt_off", after_call "cpc_node_addr", to_group, entry],
       kSplitSkip at [after_call "cpc_prob_dt_off", after_call "cpc_node_addr", to_group, body 0,
         after_call "cpc_node_addr", to_jnz, jnzF, after_call "cpc_node_addr", to_loop, body 0,
         to_jnz, jnzT, after_call "cpc_rd_u32", after_call "cpc_rd_u32", to_group, entry, to_group,
         body 0],
       kSplitMatch at [after_call "cpc_prob_dt_off", after_call "cpc_node_addr", to_group, body 0,
         after_call "cpc_node_addr", to_jnz, jnzF, after_call "cpc_node_addr", to_loop, body 0,
         to_jnz, jnzT, after_call "cpc_rd_u32", after_call "cpc_rd_u32", to_group, entry, to_group,
         entry, to_jnz, jnzT, to_jnz, jnzT, to_loop]]
public theorem cpc_check_dt_split_wp (Γ : Env)
    (hDtOff : Γ.Has "cpc_prob_dt_off" cpcProbDtOffSpec)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) :
    ∀ xs m Q X, cpcCheckDtSplitSpec xs m Q X → Func.wp Γ cpc_check_dt_split_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, concl, ⟨⟩⟩ m Q X
    ⟨in0, cert, p, rom, c, allSorts, allSyms, allNodes, R, hctx, hconcl, hm, hQ⟩
  have hret0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  rcases decodeDtTable_of_dtDeclsWf (hctx.2.2.2.2.2 rfl).1 with ⟨dts, hdec, hdtAt0⟩
  rcases prob_dt_setup (in0Ptr := in0Ptr) hctx.2.1 with ⟨h64, hdtSz, hdt32, _, _, _⟩
  have hin0Fit : in0Ptr.toNat + in0.length < 2 ^ 64 := hctx.1.2.1
  have hmIn0 : (bytes in0Ptr in0 ⋆ (bytes certPtr cert ⋆ R)) m := sep_l2r hm
  fsplit_wp dtSplitSlice_eq
  refine wp_let_tail3 fun kSplitShape kSplitSkip kSplitMatch
    hkSplitShape hkSplitSkip hkSplitMatch => ?_
  unfold dtSplitSlice
  refine wp_dt_hdr_open hDtOff hctx.1.1 hin0Fit h64 hmIn0 ?_
  refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl hconcl rfl fun wcnr _ hwcnr hmCnr => ?_
  let cnr := rawNodeRec in0 cert concl.toNat
  refine nr_opar_info hctx hconcl hwcnr
    fun hca0Eq hca1Eq _ hcopIff hcarIff _ _ hcInl2Or hcPoolOr => ?_
  have hcopOrIff := hcopIff NodeOp.or.toUInt16
  refine wp_nr_ld_opar hmCnr (head_wp_and rfl rfl (wp_nr_ld_opar hmCnr
    (head_wp_lshr_imm rfl rfl ?_)))
  let carVal : BitVec 32 := cnr.op_ar >>> (16 : Val i32)
  have hcarValInl2Iff : carVal = 2#32 ↔ wcnr.ar = .inline2 := by
    change (cnr.op_ar >>> 16#32) = 2#32 ↔ wcnr.ar = .inline2
    rw [BitVec.ushiftRight_eq']; exact hcarIff .inline2
  have hcarValPoolIff : carVal = 3#32 ↔ wcnr.ar = .pooled := by
    change (cnr.op_ar >>> 16#32) = 3#32 ↔ wcnr.ar = .pooled
    rw [BitVec.ushiftRight_eq']; exact hcarIff .pooled
  let Pshape := DtSplitShape in0Ptr certPtr in0 cert p c concl carVal wcnr
  refine wp_join_same (ts := [i32, i32, i64]) Pshape (fun _ x hx => ?_) (fun _ hJshape => ?_)
  · rcases x with ⟨clen, t0, cpbase, ⟨⟩⟩; dsimp only [Pshape, DtSplitShape] at hx
    rcases hx with ⟨ht0Lt, lits, hlitsLen, hshape⟩
    refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl ht0Lt rfl fun wt0nr _ hwt0nr hmT0 => ?_
    refine wp_nr_opar_ne_ret0 hmT0 hret0 fun hc => ?_
    refine nr_tester_info hctx ht0Lt hwt0nr hc fun _ ht0a1Eq _ _ hxTidLt => ?_
    refine wp_nr_ld_a1 hmT0 ?_
    have hxBvLt : (rawNodeRec in0 cert t0.toNat).a1.toNat < p.nodes.size + c.nodesX.size := by
      rw [ht0a1Eq]; exact hxTidLt
    refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl hxBvLt rfl fun wxnr _ hwxnr hmX => ?_
    have hxSortEq := nr_sort_eq hctx hxBvLt hwxnr
    refine wp_nr_ld_sort_id hmX ?_
    refine wp_loop_inv_same (ts := [i64])
      (fun y => y.1.toNat ≤ p.dt.size ∧ ∃ rem : List DtDeclWire,
        (∀ d ∈ rem, d ∈ dts.toList) ∧ DtDeclsAt p.dt y.1.toNat rem p.dt.size)
      (fun y => p.dt.size - y.1.toNat)
      (fun J hJ => head_wp_jump rfl rfl (hJ (0#64, ())
        ⟨Nat.zero_le _, dts.toList, fun _ h => h, hdtAt0⟩))
      (fun J y hInv ih => ?_)
    rcases y with ⟨pos, ⟨⟩⟩; rcases hInv with ⟨_, rem, hremSub, hremAt⟩
    refine wp_cmp_ult_ret0_r hret0 fun hc => ?_
    have hposLt : pos.toNat < p.dt.size := by
      dsimp [Arg.val] at hc; rw [bv32_setWidth64_toNat, ← hdtSz] at hc; exact hc
    cases rem with
    | nil => exact absurd (hremAt.1 ▸ hposLt) (Nat.lt_irrefl _)
    | cons dw rest =>
      have hdwMem : dw ∈ dts.toList := hremSub dw (List.mem_cons_self ..)
      refine dtDeclWire_step_props hdt32 hremAt fun mid hposLt' hpos1Lt hposAdd1 hposAdd2 hmidGe
        hmidLe hws0 hncNat hctSz32 hctAt hrestAt => ?_
      refine wp_dt_rd2 hRd32 hctx.2.1 hin0Fit hmIn0 rfl rfl hposAdd1 hposLt' hpos1Lt ?_
      have hdsidW : (p.dt[pos.toNat]'hposLt').toBitVec = dw.sortId.toBitVec := by rw [hws0]
      have hposLtMid : pos.toNat < mid :=
        Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) hmidGe
      refine wp_join_same (ts := [i64]) (fun z => z.1.toNat = mid)
        (fun _ z hpEqMid => head_wp_jump rfl rfl (ih (z.1, ())
          (by dsimp only; rw [hpEqMid]; exact Nat.sub_lt_sub_left hposLt hposLtMid)
          ⟨hpEqMid ▸ hmidLe, rest, fun d hdM => hremSub d (List.mem_cons_of_mem _ hdM),
           hpEqMid.symm ▸ hrestAt⟩))
        (fun _ hJnext => ?_)
      refine wp_join0_same_unit
        (fun _ => by
          apply wp_blocks_get_here; rw [← hkSplitSkip]
          refine wp_loop_inv_same (ts := [i64, i32])
            (fun w => w.1.toNat ≤ mid ∧ w.2.1.toNat ≤ dw.ctors.size ∧
              ∃ crem : List DtCtorWire,
                DtCtorsAt p.dt w.1.toNat crem mid ∧ w.2.1.toNat + crem.length = dw.ctors.size)
            (fun w => dw.ctors.size - w.2.1.toNat)
            (fun JI hJI => head_wp_jump rfl rfl (hJI (pos + (2 : Val i64), 0#32, ())
              ⟨hposAdd2.symm ▸ hmidGe, Nat.zero_le _, dw.ctors.toList,
               hposAdd2.symm ▸ hctAt, by simp⟩))
            (fun JI w hInvI ihI => ?_)
          rcases w with ⟨pCur, cIdx, ⟨⟩⟩; rcases hInvI with ⟨hpLeMid, hcLe, crem, hcremAt, hcLen⟩
          refine wp_cmp_ult_jnz (fun hc => ?_) (fun hcGe => ?_)
          · have hcLt : cIdx.toNat < dw.ctors.size := hncNat ▸ hc
            cases crem with
            | nil => exact absurd hcLen (fun h => crem_nil_absurd hcLt h)
            | cons cw crest =>
              refine dtCtorWire_step_props hmidLe hdt32 hcremAt fun mid2 _ hp1Lt _ _ hmid2Le hpAdd1
                _ _ _ hpNext hcrestAt => ?_
              refine head_wp_add rfl rfl (wp_call_rd_dt_at hRd32 hctx.2.1 hin0Fit hmIn0 rfl
                (idx := pCur.toNat + 1) (by dsimp [Arg.val]; exact hpAdd1) hp1Lt ?_)
              have hcSucc : (cIdx + (1 : Val i32)).toNat = cIdx.toNat + 1 :=
                cpc_bv32_succ_val_toNat (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hcLt) hctSz32)
              exact wp_dt_ctor_step2 (ihI (_, cIdx + (1 : Val i32), ())
                (by dsimp only; rw [hcSucc]; exact nat_sub_lt_succ hcLt)
                ⟨hpNext ▸ hmid2Le, hcSucc.symm ▸ Nat.succ_le_of_lt hcLt, crest,
                 hpNext ▸ hcrestAt, by rw [hcSucc]; exact nat_succ_add_pred hcLen⟩)
          · cases crem with
            | cons _ _ => exact absurd hcLen (fun h => crem_cons_absurd (hncNat ▸ hcGe) h)
            | nil => exact head_wp_jump rfl rfl (hJnext (pCur, ()) hcremAt.1.symm))
        (fun _ hJelse => ?_)
      refine wp_cmp_eq_jump_r hJelse fun hdsEq => wp_cmp_eq_jump_r hJelse fun hncEq => ?_
      have hdsMatch : dw.sortId = wxnr.sortId := by
        dsimp [Arg.val] at hdsEq; rw [hdsidW, hxSortEq] at hdsEq
        exact UInt32.toBitVec_inj.mp hdsEq
      have hncMatch : dw.ctors.size = clen.toNat := by
        dsimp [Arg.val] at hncEq; rw [← hncNat, hncEq]
      rw [← hkSplitMatch]; refine wp_loop_inv_same (ts := [i64, i32, i32])
        (fun w =>
          w.1.toNat ≤ mid ∧ w.2.2.1.toNat ≤ dw.ctors.size ∧
          (w.2.1 = 1#32 → ∀ j (_hj : j < w.2.2.1.toNat) (hjSz : j < dw.ctors.size),
            ∃ (lc : UInt32) (lnr : NodeRec), lits[j]? = some lc ∧
              (⟨p, c⟩ : DagView).nodeRec? lc.toNat = some lnr ∧
              lnr.ar = .inline2 ∧ lnr.op = NodeOp.dtTester.toUInt16 ∧
              lnr.a0 = (dw.ctors[j]'hjSz).ctorSym ∧ lnr.a1 = wt0nr.a1) ∧
          ∃ crem : List DtCtorWire, dw.ctors.toList.drop w.2.2.1.toNat = crem ∧
            DtCtorsAt p.dt w.1.toNat crem mid ∧ w.2.2.1.toNat + crem.length = dw.ctors.size)
        (fun w => dw.ctors.size - w.2.2.1.toNat)
        (fun JI hJI => head_wp_jump rfl rfl (hJI (pos + (2 : Val i64), 1#32, 0#32, ())
          ⟨hposAdd2.symm ▸ hmidGe, Nat.zero_le _,
           fun _ _ hj _ => absurd hj (Nat.not_lt_zero _),
           dw.ctors.toList, List.drop_zero, hposAdd2.symm ▸ hctAt, by simp⟩))
        (fun JI w hInvI ihI => ?_)
      rcases w with ⟨pCur, ok, cIdx, ⟨⟩⟩
      rcases hInvI with ⟨hpLeMid, hcLe, hokInv, crem, hdropC, hcremAt, hcLen⟩
      refine wp_cmp_ult_jnz (fun hc => ?_) (fun hcGe => ?_)
      · have hcLt : cIdx.toNat < dw.ctors.size := hncNat ▸ hc
        cases crem with
        | nil => exact absurd hcLen (fun h => crem_nil_absurd hcLt h)
        | cons cw crest =>
          obtain ⟨_, hctorEq⟩ := dtCtors_getElem_of_at (cw :: crest) pCur.toNat mid hcremAt
            dw.ctors cIdx.toNat hdropC cw crest rfl
          refine dtCtorWire_step_props hmidLe hdt32 hcremAt fun mid2 hpLt hp1Lt _ _ hmid2Le hpAdd1
            hcw0 _ _ hpNext hcrestAt => ?_
          refine wp_dt_rd2 hRd32 hctx.2.1 hin0Fit hmIn0 rfl rfl hpAdd1 hpLt hp1Lt ?_
          have hcsymW : (p.dt[pCur.toNat]'hpLt).toBitVec = cw.ctorSym.toBitVec := by rw [hcw0]
          have hcSucc : (cIdx + (1 : Val i32)).toNat = cIdx.toNat + 1 :=
            cpc_bv32_succ_val_toNat (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hcLt) hctSz32)
          let Plc : Tup Val [i32] → Prop := fun z =>
            z.1.toNat < p.nodes.size + c.nodesX.size ∧
            lits[cIdx.toNat]? = some (UInt32.ofBitVec z.1)
          refine wp_join_same (ts := [i32]) Plc (fun _ z hz => ?_) (fun _ hJlc => ?_)
          · rcases z with ⟨lcW, ⟨⟩⟩; rcases hz with ⟨hlcLt, hlcAt⟩
            refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl hlcLt rfl
              fun wlnr _ hwlnr hmLnr => ?_
            refine wp_join_same (ts := [i32])
              (fun u => u.1 = 1#32 → ok = 1#32 ∧ wlnr.ar = .inline2 ∧
                wlnr.op = NodeOp.dtTester.toUInt16 ∧ wlnr.a0 = cw.ctorSym ∧ wlnr.a1 = wt0nr.a1)
              (fun _ u hok' => wp_dt_ctor_step3 (ihI (_, u.1, cIdx + (1 : Val i32), ())
                (by dsimp only; rw [hcSucc]; exact nat_sub_lt_succ hcLt)
                ⟨hpNext ▸ hmid2Le, hcSucc.symm ▸ Nat.succ_le_of_lt hcLt, fun h1 j hj hjSz => by
                  rw [hcSucc] at hj; rcases hok' h1 with ⟨hok1, hlAr, hlOp, hlA0, hlA1⟩
                  by_cases hjlt : j < cIdx.toNat
                  · exact hokInv hok1 j hjlt hjSz
                  · have hjEq : j = cIdx.toNat := nat_eq_of_lt_succ hj hjlt; subst hjEq
                    exact ⟨UInt32.ofBitVec lcW, wlnr, hlcAt, hwlnr, hlAr, hlOp,
                      by rw [hctorEq]; exact hlA0, hlA1⟩,
                 crest, by
                  have hltL : cIdx.toNat < dw.ctors.toList.length := by simpa using hcLt
                  have h1 := List.drop_eq_getElem_cons hltL; rw [hdropC] at h1
                  rw [hcSucc]; exact (List.cons.inj h1).2.symm,
                 hpNext ▸ hcrestAt, by rw [hcSucc]; exact nat_succ_add_pred hcLen⟩))
              (fun Jok hJok => ?_)
            have hbadOk : wp Γ Q X (.jump Jok (Arg.imm 0, ())) m :=
              head_wp_jump rfl rfl (hJok (0#32, ()) (fun h => absurd h (by decide)))
            refine wp_nr_ld_opar hmLnr (wp_cmp_ne_jnz (fun _ => hbadOk) fun hTraw => ?_)
            refine nr_tester_info hctx hlcLt hwlnr hTraw fun hla0Eq hla1Eq hlAr hlOp _ => ?_
            refine wp_ld_nr_a0 hmLnr rfl (wp_cmp_ne_jnz (fun _ => hbadOk) fun hA0raw => ?_)
            have hlA0 : wlnr.a0 = cw.ctorSym := by
              dsimp [Arg.val] at hA0raw; rw [hla0Eq, hcsymW] at hA0raw
              exact UInt32.toBitVec_inj.mp hA0raw
            refine wp_nr_ld_a1 hmLnr (wp_cmp_ne_jnz (fun _ => hbadOk) fun hA1raw => ?_)
            have hlA1 : wlnr.a1 = wt0nr.a1 := by
              dsimp [Arg.val] at hA1raw; rw [hla1Eq, ht0a1Eq] at hA1raw
              exact UInt32.toBitVec_inj.mp hA1raw
            exact head_wp_jump rfl rfl (hJok (ok, ()) (fun h1 => ⟨h1, hlAr, hlOp, hlA0, hlA1⟩))
          · refine wp_join0_same (¬ (clen = 2#32 ∧ carVal = 2#32))
              (fun _ hnotInl2 => ?_) (fun _ hJnotInl2 => ?_)
            · refine wp_join_same (ts := [i32]) Plc
                (fun _ z hlc => head_wp_jump rfl rfl (hJlc (z.1, ()) hlc))
                (fun _ hJlc2 => ?_)
              refine wp_cmp_uge_jnz (fun hge2 => ?_) (fun hlt2 => ?_)
              · rcases hshape with ⟨hcl1, _⟩ | ⟨hcl2, hcar2, _⟩ |
                  ⟨_, _, hclEqA1, _, _, hcpbEq, hpoolLe, hchildLt, hlitsPool⟩
                · dsimp [Arg.val] at hge2; rw [hcl1] at hge2; exact absurd hge2 (by decide)
                · exact absurd ⟨hcl2, hcar2⟩ hnotInl2
                · have hcLtA1 : cIdx.toNat < wcnr.a1.toNat := by
                    have h1 : clen.toNat = wcnr.a1.toNat := by rw [hclEqA1]; rfl
                    exact h1 ▸ hncMatch ▸ hcLt
                  have hpoolIdxLt : wcnr.a0.toNat + cIdx.toNat <
                      ((⟨p, c⟩ : DagView).poolForNode concl.toNat).size :=
                    nat_add_lt_of_add_le hcLtA1 hpoolLe
                  refine wp_ld_nr_a0_add_idx_rd_pool hRd32 hctx hm hmCnr hcpbEq hca0Eq hpoolIdxLt
                    (head_wp_jump rfl rfl ?_)
                  rcases filterMap_range_pool_eq hpoolLe with ⟨_, hfmGet⟩
                  have hlitsAt :=
                    (congrArg (fun xs : List UInt32 => xs[cIdx.toNat]?) hlitsPool).trans
                      (hfmGet cIdx.toNat hcLtA1)
                  exact hJlc2 (_, ())
                    ⟨hchildLt cIdx.toNat hcLtA1 hpoolIdxLt, by simpa using hlitsAt⟩
              · rcases hshape with ⟨hcl1, hlits1⟩ | ⟨hcl2, hcar2, _⟩ | ⟨hge2', _⟩
                · have hc0 : cIdx.toNat = 0 := by
                    have h1 : cIdx.toNat < 1 := by rw [hncMatch, hcl1] at hcLt; exact hcLt
                    exact Nat.lt_one_iff.mp h1
                  refine head_wp_jump rfl rfl (hJlc2 (concl, ()) ⟨hconcl, ?_⟩)
                  rw [hlits1, hc0]; simp; try rfl
                · exact absurd ⟨hcl2, hcar2⟩ hnotInl2
                · exact absurd hge2' (Nat.not_le.mpr hlt2)
            · refine wp_cmp_eq_jnz (fun hcl2 => wp_cmp_eq_jnz (fun hcar2 => ?_)
                (fun hcarNe2 => head_wp_jump rfl rfl (hJnotInl2 fun ⟨_, h2⟩ => hcarNe2 h2)))
                (fun hclNe2 => head_wp_jump rfl rfl (hJnotInl2 fun ⟨h1, _⟩ => hclNe2 h1))
              rcases hshape with ⟨hcl1, _⟩ | ⟨_, _, _, _, ha0LtN, ha1LtN, hlits2⟩ |
                ⟨_, hcarNe2', _⟩
              · rw [hcl1] at hcl2; cases hcl2
              · refine wp_join_same (ts := [i32]) Plc
                  (fun _ z hlc => head_wp_jump rfl rfl (hJlc (z.1, ()) hlc))
                  (fun _ hJlcT => wp_cmp_eq_jnz
                    (fun hc0B => wp_ld_nr_a0 hmCnr rfl (head_wp_jump rfl rfl (by
                      dsimp [Arg.val] at hc0B; rw [hca0Eq]
                      exact hJlcT (wcnr.a0.toBitVec, ()) ⟨ha0LtN, by rw [hlits2, hc0B]; simp⟩)))
                    (fun hcNe0 => wp_nr_ld_a1 hmCnr (head_wp_jump rfl rfl (by
                      have hc1 : cIdx.toNat = 1 := by
                        dsimp [Arg.val] at hcNe0 hcl2
                        have hnz : cIdx.toNat ≠ 0 := fun hz => hcNe0 (BitVec.eq_of_toNat_eq hz)
                        have hlt2 : cIdx.toNat < 2 := by rw [hncMatch, hcl2] at hcLt; exact hcLt
                        exact nat_eq_of_lt_succ hlt2 (fun h => hnz (Nat.lt_one_iff.mp h))
                      rw [hca1Eq]
                      exact hJlcT (wcnr.a1.toBitVec, ()) ⟨ha1LtN, by rw [hlits2, hc1]; simp⟩))))
              · exact absurd hcar2 hcarNe2'
      · cases crem with
        | cons _ _ => exact absurd hcLen (fun h => crem_cons_absurd (hncNat ▸ hcGe) h)
        | nil =>
          have hcGe' : dw.ctors.size ≤ cIdx.toNat := hncNat ▸ hcGe
          refine wp_cmp_eq_jump_r (hJnext (pCur, ()) hcremAt.1.symm) fun hc => head_wp_ret rfl ?_
          refine hQ 1#64 (Or.inr rfl) fun _ => ?_
          refine ⟨dts, dw, wt0nr.a1, wxnr, lits, hdec, hdwMem,
            by rwa [ht0a1Eq] at hwxnr, hdsMatch, hlitsLen.trans hncMatch.symm, ?_,
            fun j hj => hokInv hc j (Nat.lt_of_lt_of_le hj hcGe') hj⟩
          rcases hshape with ⟨hcl1, hlits1⟩ | ⟨hcl2, _, har2, hopO, _, _, hlits2⟩ |
            ⟨hge2, _, hclA1, harP, hopO, _, _, _, hlitsP⟩
          · exact Or.inl ⟨by rw [hncMatch, hcl1]; rfl, hlits1⟩
          · exact Or.inr ⟨wcnr, hwcnr, hopO, Or.inl ⟨har2, by rw [hncMatch, hcl2]; rfl, hlits2⟩⟩
          · have ha1Sz : clen.toNat = wcnr.a1.toNat := by rw [hclA1]; rfl
            exact Or.inr ⟨wcnr, hwcnr, hopO,
              Or.inr ⟨harP, ha1Sz ▸ hge2, hncMatch.trans ha1Sz, hlitsP⟩⟩
  · rw [← hkSplitShape]
    refine wp_nr_ld_opar hmCnr (wp_cmp_eq_jnz
      (fun _ => head_wp_jump rfl rfl (hJshape (1#32, concl, 0#64, ())
        ⟨hconcl, [UInt32.ofNat concl.toNat], rfl, Or.inl ⟨rfl, rfl⟩⟩))
      (fun _ => ?_))
    refine wp_join_same (ts := [i32, i32, i64]) Pshape
      (fun _ z hxs => head_wp_jump rfl rfl (hJshape (z.1, z.2.1, z.2.2.1, ()) hxs))
      (fun _ hJshape2 => ?_)
    refine wp_join0_same (¬ (wcnr.op = NodeOp.or.toUInt16 ∧ wcnr.ar = .inline2))
      (fun _ hnotOrInl2 => ?_) (fun _ hJorPool => ?_)
    · refine wp_cmp_eq_ret0_r hret0 fun hcopEq' => wp_cmp_eq_ret0_r hret0 fun hcarEq' => ?_
      have hopO : wcnr.op = NodeOp.or.toUInt16 := hcopOrIff.mp hcopEq'
      have harP : wcnr.ar = .pooled := hcarValPoolIff.mp hcarEq'
      have hcarNe2 : carVal ≠ 2#32 := fun h2 => by
        have := hcarValInl2Iff.mp h2; rw [harP] at this; cases this
      refine wp_nr_ld_a1 hmCnr (wp_cmp_uge_ret0_r hret0 fun _ => ?_)
      rcases hcPoolOr harP hopO with ⟨hpoolLe, ha1Ge2, hchildLt⟩
      refine wp_nr_ld_a1 hmCnr (wp_call_pool_base_ctx hPoolBase concl.toNat hctx hm rfl rfl rfl ?_)
      have ha0PoolLt : wcnr.a0.toNat < ((⟨p, c⟩ : DagView).poolForNode concl.toNat).size :=
        nat_lt_of_add_le hpoolLe (Nat.lt_of_lt_of_le (by decide : 0 < 2) ha1Ge2)
      refine wp_ld_nr_a0_rd_pool hRd32 hctx hm hmCnr rfl hca0Eq ha0PoolLt
        (head_wp_jump rfl rfl ?_)
      rcases filterMap_range_pool_eq hpoolLe with ⟨hfmLen, _⟩
      rw [hca1Eq]
      exact hJshape2 (wcnr.a1.toBitVec, _, _, ())
        ⟨hchildLt 0 (Nat.lt_of_lt_of_le (by decide : 0 < 2) ha1Ge2) ha0PoolLt, _, hfmLen,
         Or.inr (Or.inr ⟨ha1Ge2, hcarNe2, rfl, harP, hopO, rfl, hpoolLe, hchildLt, rfl⟩)⟩
    · refine wp_cmp_eq_jnz (fun hopB => wp_cmp_eq_jnz (fun harB => ?_)
        (fun harNe => head_wp_jump rfl rfl (hJorPool fun ⟨_, h2⟩ => harNe (hcarValInl2Iff.mpr h2))))
        (fun hopNe => head_wp_jump rfl rfl (hJorPool fun ⟨h1, _⟩ => hopNe (hcopOrIff.mpr h1)))
      have hopO : wcnr.op = NodeOp.or.toUInt16 := hcopOrIff.mp hopB
      have har2 : wcnr.ar = .inline2 := hcarValInl2Iff.mp harB
      rcases hcInl2Or har2 hopO with ⟨ha0Lt, ha1Lt⟩
      refine wp_ld_nr_a0 hmCnr rfl (head_wp_jump rfl rfl (by
        rw [hca0Eq]
        exact hJshape2 (2#32, wcnr.a0.toBitVec, 0#64, ())
          ⟨ha0Lt, [wcnr.a0, wcnr.a1], rfl,
           Or.inr (Or.inl ⟨rfl, hcarValInl2Iff.mpr har2, har2, hopO, ha0Lt, ha1Lt, rfl⟩)⟩))

/-! ## 4. `cpc_check_dt_core` WP Proof (`dtClash`, `dtInjective`, `dtCollapse*`, `dtConsEq`) -/

private c0_subexpr! dtCoreSelBody from cpc_check_dt_core_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzT]
private c0_subexpr! dtCoreConsEqBody from cpc_check_dt_core_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzT]

section DtCore

variable {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
  (hDtOff : Γ.Has "cpc_prob_dt_off" cpcProbDtOffSpec)
  (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
  (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
  (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
  (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
  (hUnwrap : Γ.Has "cpc_unwrap_not" cpcUnwrapNotSpec)
  (hBin : Γ.Has "cpc_bin_children" cpcBinChildrenSpec)
  (hFindCtor : Γ.Has "cpc_dt_find_ctor" cpcDtFindCtorSpec)
  (hFindPair : Γ.Has "cpc_dt_find_pair" cpcDtFindPairSpec)
  (hTermCtor : Γ.Has "cpc_dt_term_ctor" cpcDtTermCtorSpec)
  {in0Ptr certPtr : BitVec 64} {opc concl : BitVec 32}
  {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
  {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
  {allNodes : Array ValidNodeInfo} {R : Mem 64 → Prop}
  (hctx : RawDagCtx .fullDtQuant in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
  (hconcl : concl.toNat < p.nodes.size + c.nodesX.size)
  (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
  (hQ : ∀ r : BitVec 64, (r = 0#64 ∨ r = 1#64) →
    (r = 1#64 → DagDtCoreOk ⟨p, c⟩ (UInt16.ofNat opc.toNat) concl.toNat) → Q (r, ()) m)

include hDtOff hAddr hSpack hRd32 hPoolBase hFindCtor hctx hconcl hm hQ in
private theorem cpc_check_dt_core_sel (hopc : opc = 0x00D3#32) :
    wp Γ Q X (dtCoreSelBody in0Ptr certPtr concl
      (BitVec.ofNat 32 (NodeOp.eq.toUInt16.toNat + ArityCode.inline2.toUInt16.toNat * 65536))
      (BitVec.ofNat 32 (NodeOp.symApp.toUInt16.toNat + ArityCode.symApp.toUInt16.toNat * 65536)))
      m := by
  subst hopc; have hret0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hmIn0 : (bytes in0Ptr in0 ⋆ (bytes certPtr cert ⋆ R)) m := sep_l2r hm
  unfold dtCoreSelBody
  refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl hconcl rfl fun wenr _ hwenr hmEnr => ?_
  refine wp_nr_opar_ne_ret0 hmEnr hret0 fun heEqRaw => ?_
  refine nr_eq_info hctx hconcl hwenr heEqRaw fun hea0Eq hea1Eq heAr heOp hlhsLt _ => ?_
  refine wp_ld_nr_a0 hmEnr rfl ?_
  refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl hlhsLt
    (by dsimp [Arg.val]; rw [hea0Eq]; rfl) fun wlnr _ hwlnr hmLnr => ?_
  refine wp_nr_opar_ne_ret0 hmLnr hret0 fun hlAppRaw =>
    wp_nr_a1_ne_ret0 hmLnr hret0 fun hlA1Raw => ?_
  refine nr_symApp_info hctx hlhsLt hwlnr hlAppRaw
    fun hla0Eq hla1Eq _ hlAr hlOp _ hlpLe hlChildLt => ?_
  have hlA1Eq2 : wlnr.a1 = 2 := by rw [hla1Eq] at hlA1Raw; exact UInt32.toBitVec_inj.mp hlA1Raw
  have hlp2 : wlnr.a0.toNat + 2 ≤ ((⟨p, c⟩ : DagView).poolForNode wenr.a0.toNat).size := by
    rw [hlA1Eq2] at hlpLe; exact hlpLe
  have hlp0 : wlnr.a0.toNat < ((⟨p, c⟩ : DagView).poolForNode wenr.a0.toNat).size :=
    nat_lt_of_add_le hlp2 (by decide)
  have hlp1 : wlnr.a0.toNat + 1 < ((⟨p, c⟩ : DagView).poolForNode wenr.a0.toNat).size :=
    nat_add_lt_of_add_le (by decide : 1 < 2) hlp2
  refine wp_ld_nr_a0 hmEnr rfl ?_
  refine wp_call_pool_base_ctx hPoolBase wenr.a0.toNat hctx hm rfl rfl
    (by dsimp [Arg.val]; rw [hea0Eq, UInt32.toNat_toBitVec]) ?_
  refine wp_ld_nr_a0_rd_pool hRd32 hctx hm hmLnr rfl hla0Eq hlp0 ?_
  refine wp_ld_nr_a0_add_rd_pool hRd32 hctx hm hmLnr rfl (off := 1) rfl
    (nat_add_lt_pow64_of_lt32 wlnr.a0.toNat_lt (by decide)) hla0Eq hlp1 ?_
  let selSym := ((⟨p, c⟩ : DagView).poolForNode wenr.a0.toNat)[wlnr.a0.toNat]'hlp0
  let appTid := ((⟨p, c⟩ : DagView).poolForNode wenr.a0.toNat)[wlnr.a0.toNat + 1]'hlp1
  have happLt : appTid.toNat < p.nodes.size + c.nodesX.size :=
    hlChildLt 0 (by rw [hlA1Eq2]; decide) hlp1
  refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl happLt rfl fun wanr _ hwanr hmAnr => ?_
  refine wp_nr_opar_ne_ret0 hmAnr hret0 fun haAppRaw =>
    wp_nr_a1_ult_ret0 hmAnr hret0 fun _ => ?_
  refine nr_symApp_info hctx happLt hwanr haAppRaw
    fun haa0Eq haa1Eq hasEq haAr haOp haGe2 hapLe _ => ?_
  have hap0 : wanr.a0.toNat < ((⟨p, c⟩ : DagView).poolForNode appTid.toNat).size :=
    nat_lt_of_add_le hapLe (Nat.lt_of_lt_of_le (by decide : 0 < 2) haGe2)
  refine wp_call_spack_dt_ret0 hSpack hctx hm rfl rfl happLt rfl hret0 fun ⟨dtId, hdtSort⟩ => ?_
  refine wp_call_pool_base_ctx hPoolBase appTid.toNat hctx hm rfl rfl
    (UInt32.toNat_toBitVec appTid) ?_
  refine wp_ld_nr_a0_rd_pool hRd32 hctx hm hmAnr rfl haa0Eq hap0 ?_
  let csym := ((⟨p, c⟩ : DagView).poolForNode appTid.toNat)[wanr.a0.toNat]'hap0
  refine wp_ld_sort_find_ctor_ret0 hFindCtor hctx hm hmAnr rfl hret0
    fun selPos1 hspGe1 cw hfound => ?_
  rw [hasEq] at hfound
  refine rawDtCtorFound_sel_props (in0Ptr := in0Ptr) hctx.2.1 hspGe1 hfound
    fun hfit hltM1 hnsLtMax hsub2 hnsVal hselsGet => ?_
  refine head_wp_sub rfl rfl (wp_call_dt_off hDtOff hctx.1.1 hctx.1.2.1 hmIn0 rfl
    (head_wp_add rfl rfl (head_wp_sub rfl rfl ?_)))
  refine wp_call_rd_dt_at hRd32 hctx.2.1 hctx.1.2.1 hmIn0 rfl
    (idx := selPos1.toNat - 1 - 1) (by dsimp [Arg.val]; exact hsub2) hltM1 ?_
  refine wp_loop_inv_same (ts := [i32])
    (fun z => z.1.toNat ≤ cw.selSyms.size) (fun z => cw.selSyms.size - z.1.toNat)
    (fun J hJ => head_wp_jump rfl rfl (hJ (0#32, ()) (Nat.zero_le _)))
    (fun J z _ ih => ?_)
  rcases z with ⟨jW, ⟨⟩⟩; refine wp_cmp_ult_ret0_r hret0 fun hc => ?_
  have hjLtNs : jW.toNat < cw.selSyms.size := by dsimp [Arg.val] at hc; rwa [hnsVal] at hc
  have hjSucc : (jW + 1#32).toNat = jW.toNat + 1 :=
    cpc_bv32_succ_toNat (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hjLtNs)
      (Nat.lt_trans hnsLtMax (by decide)))
  have hjSuccV : (jW + (1 : Val i32)).toNat = jW.toNat + 1 := hjSucc
  refine head_wp_add rfl rfl (wp_nr_ld_a1 hmAnr (wp_cmp_ult_ret0_r hret0 fun hc => ?_))
  have hj1LtA1 : jW.toNat + 1 < wanr.a1.toNat := by
    dsimp only [Arg.val] at hc; rw [hjSuccV, haa1Eq, UInt32.toNat_toBitVec] at hc; exact hc
  rcases hselsGet jW.toNat hjLtNs with ⟨hselAddJ, hdtSelJ⟩
  have hjBvEq : BitVec.ofNat 32 jW.toNat = jW :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt jW.isLt])
  rw [hjBvEq] at hselAddJ
  refine wp_join0_same_unit
    (fun _ => head_wp_add rfl rfl (head_wp_jump rfl rfl (ih (jW + (1 : Val i32), ())
      (by dsimp only; rw [hjSuccV]; exact nat_sub_lt_succ hjLtNs)
      (hjSuccV.symm ▸ Nat.succ_le_of_lt hjLtNs))))
    (fun _ hJstep => ?_)
  refine head_wp_zext rfl (by decide) (head_wp_add rfl rfl
    (wp_call_rd_dt_at hRd32 hctx.2.1 hctx.1.2.1 hmIn0 rfl
      (idx := selPos1.toNat - 1 + jW.toNat) (by dsimp [Arg.val]; exact hselAddJ)
      (nat_add_lt_of_add_le hjLtNs hfit) ?_))
  refine wp_cmp_eq_jump_r hJstep fun hselRaw => ?_
  have hap1j : wanr.a0.toNat + 1 + jW.toNat <
      ((⟨p, c⟩ : DagView).poolForNode appTid.toNat).size := by
    rw [Nat.add_assoc, Nat.add_comm 1 jW.toNat]; exact nat_add_lt_of_add_le hj1LtA1 hapLe
  refine wp_ld_nr_a0_add1_idx_rd_pool hRd32 hctx hm hmAnr rfl haa0Eq hap1j ?_
  refine wp_nr_ld_a1 hmEnr (wp_cmp_eq_jump_r hJstep fun hrhsRaw => head_wp_ret rfl ?_)
  have hselEq : cw.selSyms[jW.toNat]'hjLtNs = selSym := by
    dsimp [Arg.val] at hselRaw; rw [hdtSelJ] at hselRaw; exact UInt32.toBitVec_inj.mp hselRaw
  have hrhsEq : ((⟨p, c⟩ : DagView).poolForNode appTid.toNat)[wanr.a0.toNat + 1 + jW.toNat]'hap1j =
      wenr.a1 := by
    dsimp [Arg.val] at hrhsRaw; rw [hea1Eq] at hrhsRaw; exact UInt32.toBitVec_inj.mp hrhsRaw
  refine hQ 1#64 (Or.inr rfl) fun _ => ?_
  unfold DagDtCoreOk
  rw [show StepOp.ofUInt16? (UInt16.ofNat (0x00D3#32 : BitVec 32).toNat) =
    some .dtCollapseSelector from rfl]
  exact ⟨wenr, wlnr, wanr, selSym, appTid, csym, dtId, selPos1.toNat - 1, jW.toNat, cw,
    hwenr, heAr, heOp, hwlnr, hlAr, hlOp, hlA1Eq2,
    Array.getElem?_eq_getElem hlp0, Array.getElem?_eq_getElem hlp1,
    hwanr, haAr, haOp, haGe2, hdtSort, Array.getElem?_eq_getElem hap0,
    hfound, hjLtNs, hj1LtA1,
    (Array.getElem?_eq_getElem hjLtNs).trans (congrArg some hselEq),
    (Array.getElem?_eq_getElem hap1j).trans (congrArg some hrhsEq)⟩

include hDtOff hAddr hRd32 hPoolBase hUnwrap hBin hFindCtor hctx hconcl hm hQ in
private theorem cpc_check_dt_core_cons_eq (hopc : opc = 0x00D8#32) :
    wp Γ Q X (dtCoreConsEqBody in0Ptr certPtr concl
      (BitVec.ofNat 32 (NodeOp.eq.toUInt16.toNat + ArityCode.inline2.toUInt16.toNat * 65536))
      (BitVec.ofNat 32 (NodeOp.symApp.toUInt16.toNat + ArityCode.symApp.toUInt16.toNat * 65536))
      (BitVec.ofNat 32 (NodeOp.dtTester.toUInt16.toNat + ArityCode.inline2.toUInt16.toNat * 65536)))
      m := by
  subst hopc; have hret0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hmIn0 : (bytes in0Ptr in0 ⋆ (bytes certPtr cert ⋆ R)) m := sep_l2r hm
  unfold dtCoreConsEqBody
  refine wp_call_bin_or_ret0 hBin hctx hm rfl rfl hconcl rfl rfl hret0
    fun l01W l0 l1 hbinOr hlo0 hhi1 hl0Lt hl1Lt => head_wp_trunc rfl (by decide) ?_
  refine wp_call_unwrap_not_ret0 hUnwrap hctx hm rfl rfl hl0Lt
    (by dsimp [Arg.val]; rw [hlo0]; rfl) hret0 fun testTid htestUnw htestNe htestLt => ?_
  refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl htestLt rfl fun wtnr _ hwtnr hmTnr => ?_
  refine wp_nr_opar_ne_ret0 hmTnr hret0 fun htOkRaw => ?_
  refine nr_tester_info hctx htestLt hwtnr htOkRaw fun hta0Eq hta1Eq htAr htOp hxLt => ?_
  refine wp_nr_ld_a0_a1 hmTnr (head_wp_lshr_imm rfl rfl (head_wp_trunc rfl (by decide) ?_))
  refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl hl1Lt
    (by dsimp [Arg.val]; exact (congrArg BitVec.toNat hhi1).trans (UInt32.toNat_toBitVec l1))
    fun wenr _ hwenr hmEnr => ?_
  refine wp_nr_opar_ne_ret0 hmEnr hret0 fun heEqRaw =>
    wp_ld_nr_a0 hmEnr rfl (wp_cmp_ne_ret0 hret0 fun heA0Raw => ?_)
  refine nr_eq_info hctx hl1Lt hwenr heEqRaw fun hea0Eq hea1Eq heAr heOp _ hrhsLt => ?_
  have heA0Eq : wenr.a0 = wtnr.a1 := by
    dsimp [Arg.val] at heA0Raw; rw [hea0Eq, hta1Eq] at heA0Raw; exact UInt32.toBitVec_inj.mp heA0Raw
  refine wp_nr_ld_a1 hmEnr ?_
  refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl hxLt
    (by dsimp [Arg.val]; rw [hta1Eq]; rfl) fun wxnr _ hwxnr hmXnr => ?_
  have hxSortEq := nr_sort_eq hctx hxLt hwxnr
  refine wp_ld_sort_find_ctor_ret0 hFindCtor hctx hm hmXnr rfl hret0
    fun selPos1 hspGe1 cw hfound => ?_
  dsimp only [Arg.val] at hfound; rw [hxSortEq, hta0Eq] at hfound
  refine rawDtCtorFound_sel_props (in0Ptr := in0Ptr) hctx.2.1 hspGe1 hfound
    fun hfit hltM1 hnsLtMax hsub2 hnsVal hselsGet => ?_
  refine head_wp_sub rfl rfl (wp_call_dt_off hDtOff hctx.1.1 hctx.1.2.1 hmIn0 rfl
    (head_wp_add rfl rfl (head_wp_sub rfl rfl ?_)))
  refine wp_call_rd_dt_at hRd32 hctx.2.1 hctx.1.2.1 hmIn0 rfl
    (idx := selPos1.toNat - 1 - 1) (by dsimp [Arg.val]; exact hsub2) hltM1 ?_
  refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl hrhsLt
    (by dsimp [Arg.val]; rw [hea1Eq]; rfl) fun wrnr _ hwrnr hmRnr => ?_
  refine wp_cmp_eq_jnz (fun hnsEq0 => ?_) (fun hnsNe0 => ?_)
  · have hns0 : cw.selSyms.size = 0 := by dsimp only [Arg.val] at hnsEq0; rw [← hnsVal, hnsEq0]; rfl
    refine nr_opar_info hctx hrhsLt hwrnr fun hra0Eq hra1Eq hrEx _ _ _ _ _ _ => ?_
    refine wp_join_same (ts := [i64])
      (fun u => (u.1 = 0#64 ∨ u.1 = 1#64) ∧
        (u.1 = 1#64 → wrnr.ar = .symRef ∧ wrnr.op = NodeOp.symRef.toUInt16 ∧
          wrnr.a0 = wtnr.a0 ∧ wrnr.a1 = 0))
      (fun _ u hu => head_wp_ret rfl (by
        rcases u with ⟨rc, ⟨⟩⟩; rcases hu with ⟨hrc01, hrcOk⟩
        refine hQ rc hrc01 fun h1 => ?_
        rcases hrcOk h1 with ⟨hrAr, hrOp, hrA0, hrA1⟩; unfold DagDtCoreOk
        rw [show StepOp.ofUInt16? (UInt16.ofNat (0x00D8#32 : BitVec 32).toNat) =
          some .dtConsEq from rfl]
        exact ⟨l0, l1, testTid, wtnr, wenr, wxnr, wrnr, selPos1.toNat - 1, cw,
          hbinOr, htestUnw, htestNe, hwtnr, htAr, htOp, hwenr, heAr, heOp, heA0Eq,
          hwxnr, hfound, hwrnr, Or.inl ⟨hns0, hrAr, hrOp, hrA0, hrA1⟩⟩))
      (fun Jrc hJrc => ?_)
    have hfail0 : wp Γ Q X (.jump Jrc (Arg.imm 0, ())) m :=
      head_wp_jump rfl rfl (hJrc (0#64, ()) ⟨Or.inl rfl, fun h => absurd h (by decide)⟩)
    refine wp_nr_ld_opar hmRnr (head_wp_shl_imm rfl rfl (head_wp_or rfl rfl
      (wp_cmp_eq_jnz (fun hrRefRaw => ?_) (fun _ => hfail0))))
    have hrRef := (hrEx .symRef .symRef).mp hrRefRaw
    refine wp_ld_nr_a0 hmRnr rfl (wp_cmp_eq_jnz (fun hrA0Raw => ?_) (fun _ => hfail0))
    have hrA0 : wrnr.a0 = wtnr.a0 := by
      dsimp [Arg.val] at hrA0Raw; rw [hra0Eq, hta0Eq] at hrA0Raw
      exact UInt32.toBitVec_inj.mp hrA0Raw
    refine wp_nr_ld_a1 hmRnr (wp_cmp_eq_jnz (fun hrA1Raw => head_wp_jump rfl rfl (by
      have hrA1 : wrnr.a1 = 0 := by rw [hra1Eq] at hrA1Raw; exact UInt32.toBitVec_inj.mp hrA1Raw
      exact hJrc (1#64, ()) ⟨Or.inr rfl, fun _ => ⟨hrRef.1, hrRef.2, hrA0, hrA1⟩⟩))
      (fun _ => hfail0))
  · have hnsPos : 0 < cw.selSyms.size := by
      dsimp only [Arg.val] at hnsNe0
      exact Nat.pos_of_ne_zero fun hz => hnsNe0 (BitVec.eq_of_toNat_eq (by rw [hnsVal, hz]; rfl))
    refine wp_nr_opar_ne_ret0 hmRnr hret0 fun hrAppRaw => ?_
    refine nr_symApp_info hctx hrhsLt hwrnr hrAppRaw
      fun hra0Eq hra1Eq _ hrAr hrOp hrGe2 hrpLe hrChildLt => ?_
    refine wp_nr_ld_a1 hmRnr (head_wp_zext rfl (by decide) (head_wp_zext rfl (by decide)
      (head_wp_add rfl rfl (wp_cmp_ne_ret0 hret0 fun hrA1Raw => ?_))))
    have hrA1Sz : wrnr.a1.toNat = cw.selSyms.size + 1 := by
      have h1 := congrArg BitVec.toNat hrA1Raw
      dsimp [Arg.val] at h1
      rw [bv32_setWidth64_toNat, hra1Eq, UInt32.toNat_toBitVec] at h1
      change wrnr.a1.toNat = (BitVec.setWidth 64 _ + 1#64).toNat at h1
      rw [Index64.bv64_add1_toNat (by
        rw [bv32_setWidth64_toNat, hnsVal]
        exact nat_add_lt_pow64_of_lt32 (Nat.lt_trans hnsLtMax (by decide)) (by decide)),
        bv32_setWidth64_toNat, hnsVal] at h1; exact h1
    have hrPool0 : wrnr.a0.toNat < ((⟨p, c⟩ : DagView).poolForNode wenr.a1.toNat).size :=
      nat_lt_of_add_le hrpLe (Nat.lt_of_lt_of_le (by decide : 0 < 2) hrGe2)
    refine wp_call_pool_base_ctx hPoolBase wenr.a1.toNat hctx hm rfl rfl
      (by dsimp [Arg.val]; rw [hea1Eq, UInt32.toNat_toBitVec]) ?_
    refine wp_ld_nr_a0_rd_pool hRd32 hctx hm hmRnr rfl hra0Eq hrPool0 ?_
    refine wp_cmp_ne_ret0 hret0 fun hrCsRaw => ?_
    have hrCsym :
        ((⟨p, c⟩ : DagView).poolForNode wenr.a1.toNat)[wrnr.a0.toNat]'hrPool0 = wtnr.a0 := by
      dsimp [Arg.val] at hrCsRaw; rw [hta0Eq] at hrCsRaw; exact UInt32.toBitVec_inj.mp hrCsRaw
    refine wp_loop_inv_same (ts := [i32])
      (fun z => z.1.toNat ≤ cw.selSyms.size ∧ ∀ i < z.1.toNat,
        ∃ (argI : UInt32) (inr : NodeRec),
          ((⟨p, c⟩ : DagView).poolForNode wenr.a1.toNat)[wrnr.a0.toNat + 1 + i]? = some argI ∧
          (⟨p, c⟩ : DagView).nodeRec? argI.toNat = some inr ∧
          inr.ar = .symApp ∧ inr.op = NodeOp.symApp.toUInt16 ∧ inr.a1 = 2 ∧
          ((⟨p, c⟩ : DagView).poolForNode argI.toNat)[inr.a0.toNat]? = cw.selSyms[i]? ∧
          ((⟨p, c⟩ : DagView).poolForNode argI.toNat)[inr.a0.toNat + 1]? = some wtnr.a1)
      (fun z => cw.selSyms.size - z.1.toNat)
      (fun J hJ => head_wp_jump rfl rfl
        (hJ (0#32, ()) ⟨Nat.zero_le _, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩))
      (fun J z hz ih => ?_)
    rcases z with ⟨jW, ⟨⟩⟩; rcases hz with ⟨hjLe, hjInv⟩
    refine wp_cmp_ult_jnz (fun hc => ?_) (fun hcGe => head_wp_ret rfl ?_)
    · have hjLtNs : jW.toNat < cw.selSyms.size := by dsimp [Arg.val] at hc; rwa [hnsVal] at hc
      have hjSucc : (jW + (1 : Val i32)).toNat = jW.toNat + 1 :=
        cpc_bv32_succ_val_toNat (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hjLtNs)
          (Nat.lt_trans hnsLtMax (by decide)))
      have hj1LtA1 : jW.toNat + 1 < wrnr.a1.toNat := hrA1Sz ▸ Nat.succ_lt_succ hjLtNs
      have hrPoolJ : wrnr.a0.toNat + 1 + jW.toNat <
          ((⟨p, c⟩ : DagView).poolForNode wenr.a1.toNat).size := by
        rw [Nat.add_assoc, Nat.add_comm 1 jW.toNat]; exact nat_add_lt_of_add_le hj1LtA1 hrpLe
      refine wp_ld_nr_a0_add1_idx_rd_pool hRd32 hctx hm hmRnr rfl hra0Eq hrPoolJ ?_
      let argJ :=
        ((⟨p, c⟩ : DagView).poolForNode wenr.a1.toNat)[wrnr.a0.toNat + 1 + jW.toNat]'hrPoolJ
      have hargJLt : argJ.toNat < p.nodes.size + c.nodesX.size := hrChildLt jW.toNat hj1LtA1 hrPoolJ
      refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl hargJLt rfl fun wjnr _ hwjnr hmJnr => ?_
      refine wp_nr_opar_ne_ret0 hmJnr hret0 fun hjAppRaw =>
        wp_nr_a1_ne_ret0 hmJnr hret0 fun hjA1Raw => ?_
      refine nr_symApp_info hctx hargJLt hwjnr hjAppRaw
        fun hja0Eq hja1Eq _ hjAr hjOp _ hjpLe _ => ?_
      have hjA1Eq2 : wjnr.a1 = 2 := by rw [hja1Eq] at hjA1Raw; exact UInt32.toBitVec_inj.mp hjA1Raw
      have hjp2 : wjnr.a0.toNat + 2 ≤ ((⟨p, c⟩ : DagView).poolForNode argJ.toNat).size := by
        rw [hjA1Eq2] at hjpLe; exact hjpLe
      have hjp0 : wjnr.a0.toNat < ((⟨p, c⟩ : DagView).poolForNode argJ.toNat).size :=
        nat_lt_of_add_le hjp2 (by decide)
      have hjp1 : wjnr.a0.toNat + 1 < ((⟨p, c⟩ : DagView).poolForNode argJ.toNat).size :=
        nat_add_lt_of_add_le (by decide : 1 < 2) hjp2
      refine wp_call_pool_base_ctx hPoolBase argJ.toNat hctx hm rfl rfl
        (UInt32.toNat_toBitVec argJ) ?_
      refine wp_ld_nr_a0_rd_pool hRd32 hctx hm hmJnr rfl hja0Eq hjp0 ?_
      rcases hselsGet jW.toNat hjLtNs with ⟨hselAddJ, hdtSelJ⟩
      have hjBvEq : BitVec.ofNat 32 jW.toNat = jW :=
        BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt jW.isLt])
      rw [hjBvEq] at hselAddJ
      refine head_wp_zext rfl (by decide) (head_wp_add rfl rfl
        (wp_call_rd_dt_at hRd32 hctx.2.1 hctx.1.2.1 hmIn0 rfl
          (idx := selPos1.toNat - 1 + jW.toNat) (by dsimp [Arg.val]; exact hselAddJ)
          (nat_add_lt_of_add_le hjLtNs hfit) ?_))
      refine wp_cmp_ne_ret0 hret0 fun hjselRaw => ?_
      refine wp_ld_nr_a0_add_rd_pool hRd32 hctx hm hmJnr rfl (off := 1) rfl
        (nat_add_lt_pow64_of_lt32 wjnr.a0.toNat_lt (by decide)) hja0Eq hjp1 ?_
      refine wp_cmp_ne_ret0 hret0 fun hjxRaw => ?_
      have hjselEq : ((⟨p, c⟩ : DagView).poolForNode argJ.toNat)[wjnr.a0.toNat]'hjp0 =
          (cw.selSyms[jW.toNat]'hjLtNs) := by
        dsimp [Arg.val] at hjselRaw; rw [hdtSelJ] at hjselRaw; exact UInt32.toBitVec_inj.mp hjselRaw
      have hjxEq :
          ((⟨p, c⟩ : DagView).poolForNode argJ.toNat)[wjnr.a0.toNat + 1]'hjp1 = wtnr.a1 := by
        dsimp [Arg.val] at hjxRaw; rw [hta1Eq] at hjxRaw; exact UInt32.toBitVec_inj.mp hjxRaw
      refine head_wp_add rfl rfl (head_wp_jump rfl rfl (ih (jW + (1 : Val i32), ())
        (by dsimp only; rw [hjSucc]; exact nat_sub_lt_succ hjLtNs)
        ⟨hjSucc.symm ▸ Nat.succ_le_of_lt hjLtNs, fun i hi => ?_⟩))
      rw [hjSucc] at hi
      by_cases hilt : i < jW.toNat
      · exact hjInv i hilt
      · have hiEq : i = jW.toNat := nat_eq_of_lt_succ hi hilt; subst hiEq
        exact ⟨argJ, wjnr, Array.getElem?_eq_getElem hrPoolJ, hwjnr, hjAr, hjOp, hjA1Eq2,
          (Array.getElem?_eq_getElem hjp0).trans
            ((congrArg some hjselEq).trans (Array.getElem?_eq_getElem hjLtNs).symm),
          (Array.getElem?_eq_getElem hjp1).trans (congrArg some hjxEq)⟩
    · have hjGe : cw.selSyms.size ≤ jW.toNat := hnsVal ▸ hcGe
      refine hQ 1#64 (Or.inr rfl) fun _ => ?_
      unfold DagDtCoreOk
      rw [show StepOp.ofUInt16? (UInt16.ofNat (0x00D8#32 : BitVec 32).toNat) =
        some .dtConsEq from rfl]
      exact ⟨l0, l1, testTid, wtnr, wenr, wxnr, wrnr, selPos1.toNat - 1, cw,
        hbinOr, htestUnw, htestNe, hwtnr, htAr, htOp, hwenr, heAr, heOp, heA0Eq,
        hwxnr, hfound, hwrnr, Or.inr ⟨hnsPos, hrAr, hrOp, hrA1Sz,
          (Array.getElem?_eq_getElem hrPool0).trans (congrArg some hrCsym),
          fun j hj => hjInv j (Nat.lt_of_lt_of_le hj hjGe)⟩⟩

end DtCore

private c0_subexpr_slice! dtCoreSlice from cpc_check_dt_core_body at []
  cut [kClash at [to_jnz, jnzT],
       kInj at [to_jnz, jnzF, to_jnz, jnzT],
       kSel at [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzT],
       kTest at [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzT],
       kConsEq at [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzT]]
public theorem cpc_check_dt_core_wp (Γ : Env)
    (hDtOff : Γ.Has "cpc_prob_dt_off" cpcProbDtOffSpec)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
    (hUnwrap : Γ.Has "cpc_unwrap_not" cpcUnwrapNotSpec)
    (hBin : Γ.Has "cpc_bin_children" cpcBinChildrenSpec)
    (hFindCtor : Γ.Has "cpc_dt_find_ctor" cpcDtFindCtorSpec)
    (hFindPair : Γ.Has "cpc_dt_find_pair" cpcDtFindPairSpec)
    (hTermCtor : Γ.Has "cpc_dt_term_ctor" cpcDtTermCtorSpec) :
    ∀ xs m Q X, cpcCheckDtCoreSpec xs m Q X → Func.wp Γ cpc_check_dt_core_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, opc, concl, ⟨⟩⟩ m Q X
    ⟨in0, cert, p, rom, c, allSorts, allSyms, allNodes, R, hctx, hconcl, _hopc16, hm, hQ⟩
  have hret0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  fsplit_wp dtCoreSlice_eq
  refine wp_let_tail5 fun kClash kInj kSel kTest kConsEq hk1 hk2 hk3 hk4 hk5 => ?_
  unfold dtCoreSlice
  refine head_wp_shl_imm rfl rfl (head_wp_or rfl rfl (head_wp_shl_imm rfl rfl
    (head_wp_or rfl rfl (head_wp_shl_imm rfl rfl (head_wp_or rfl rfl ?_)))))
  refine wp_cmp_eq_jnz ?_ ?_
  · intro hc; dsimp only [Arg.val] at hc; subst hc; rw [← hk1]
    refine wp_call_unwrap_not_ret0 hUnwrap hctx hm rfl rfl hconcl rfl hret0
      fun eqTid heqUnw heqNe heqLt => ?_
    refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl heqLt rfl fun wenr _ hwenr hmEnr => ?_
    refine wp_nr_opar_ne_ret0 hmEnr hret0 fun heEqRaw => ?_
    refine nr_eq_info hctx heqLt hwenr heEqRaw fun hea0Eq hea1Eq heAr heOp ht1Lt ht2Lt => ?_
    refine wp_nr_ld_a0_a1 hmEnr ?_
    refine wp_call_spack_dt_ret0 hSpack hctx hm rfl rfl ht1Lt
      (by dsimp [Arg.val]; rw [hea0Eq]; rfl) hret0 fun ⟨dtId, hdtSort⟩ => ?_
    refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl ht1Lt
      (by dsimp [Arg.val]; rw [hea0Eq]; rfl) fun wnr1 _ hwnr1 hmNr1 => ?_
    have hn1SortEq := nr_sort_eq hctx ht1Lt hwnr1
    refine wp_call_term_ctor_ctx hTermCtor hctx hm rfl rfl ht1Lt
      (by dsimp [Arg.val]; rw [hea0Eq]; rfl) fun c1W hc1Ok => ?_
    refine wp_call_term_ctor_ctx hTermCtor hctx hm rfl rfl ht2Lt
      (by dsimp [Arg.val]; rw [hea1Eq]; rfl) fun c2W hc2Ok => ?_
    refine wp_cmp_eq_ret0 hret0 fun hc1Nz => wp_cmp_eq_ret0 hret0 fun hc2Nz =>
      wp_cmp_eq_ret0 hret0 fun hcNe => ?_
    rcases hc1Ok hc1Nz with ⟨c1, hc1At, hc1Bv⟩; rcases hc2Ok hc2Nz with ⟨c2, hc2At, hc2Bv⟩
    have hc12Ne : c1 ≠ c2 := fun hEq => hcNe (by dsimp [Arg.val]; rw [hc1Bv, hc2Bv, hEq])
    refine wp_nr_ld_sort_id hmNr1 (wp_call_find_pair_ctx hFindPair hctx hm rfl fun r hr01 hrOk =>
      head_wp_ret rfl (hQ r hr01 fun h1 => ?_))
    have hrP := hrOk h1; dsimp only [Arg.val] at hrP; rw [hn1SortEq, hc1Bv, hc2Bv] at hrP
    unfold DagDtCoreOk
    rw [show StepOp.ofUInt16? (UInt16.ofNat (210 : BitVec 32).toNat) = some .dtClash from rfl]
    exact ⟨eqTid, c1, c2, wenr, wnr1, dtId, heqUnw, heqNe, hwenr, heAr, heOp, hdtSort, hwnr1,
      hc1At, hc2At, hc12Ne, hrP⟩
  · intro _; refine wp_cmp_eq_jnz ?_ ?_
    · intro hc; dsimp only [Arg.val] at hc; subst hc; rw [← hk2]
      refine wp_call_bin_or_ret0 hBin hctx hm rfl rfl hconcl rfl rfl hret0
        fun l01W l0 l1 hbinOr hlo0 hhi1 hl0Lt hl1Lt => head_wp_trunc rfl (by decide)
          (wp_call_unwrap_not_ctx hUnwrap hctx hm rfl rfl hl0Lt
            (by dsimp [Arg.val]; rw [hlo0]; rfl) fun eqTopW _ heqTopOk =>
              head_wp_lshr_imm rfl rfl (head_wp_trunc rfl (by decide)
                (wp_cmp_eq_ret0 hret0 fun hc => ?_)))
      rcases heqTopOk hc with ⟨eqTop, heqTopUnw, heqTopNe, heqTopBv, heqTopLt⟩; subst heqTopBv
      refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl heqTopLt rfl fun wtnr _ hwtnr hmTnr => ?_
      refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl hl1Lt
        (by dsimp [Arg.val]; exact (congrArg BitVec.toNat hhi1).trans (UInt32.toNat_toBitVec l1))
        fun wanr _ hwanr hmAnr => ?_
      refine wp_nr_opar_ne_ret0 hmTnr hret0 fun htEqRaw =>
        wp_nr_opar_ne_ret0 hmAnr hret0 fun haEqRaw => ?_
      refine nr_eq_info hctx heqTopLt hwtnr htEqRaw fun hta0Eq hta1Eq htAr htOp ht1Lt ht2Lt =>
        nr_eq_info hctx hl1Lt hwanr haEqRaw fun haa0Eq haa1Eq haAr haOp _ _ => ?_
      refine wp_nr_ld_a0_a1 hmTnr ?_
      refine wp_call_spack_dt_ret0 hSpack hctx hm rfl rfl ht1Lt
        (by dsimp [Arg.val]; rw [hta0Eq]; rfl) hret0 fun ⟨dtId, hdtSort⟩ => ?_
      refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl ht1Lt
        (by dsimp [Arg.val]; rw [hta0Eq]; rfl) fun wr1 _ hwr1 hmR1 => ?_
      refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl ht2Lt
        (by dsimp [Arg.val]; rw [hta1Eq]; rfl) fun wr2 _ hwr2 hmR2 => ?_
      refine wp_nr_opar_ne_ret0 hmR1 hret0 fun hr1AppRaw =>
        wp_nr_opar_ne_ret0 hmR2 hret0 fun hr2AppRaw =>
        wp_nr_ld_a1 hmR1 (wp_nr_ld_a1 hmR2 (wp_cmp_ne_ret0 hret0 fun ha1Same =>
        wp_nr_a1_ult_ret0 hmR1 hret0 fun _ => ?_))
      refine nr_symApp_info hctx ht1Lt hwr1 hr1AppRaw
          fun hr1a0Eq hr1a1Eq hr1sEq hr1Ar hr1Op ha1Ge2 hp1Le _ =>
        nr_symApp_info hctx ht2Lt hwr2 hr2AppRaw
          fun hr2a0Eq hr2a1Eq _ hr2Ar hr2Op hr2Ge2 hp2Le _ => ?_
      have hr12A1 : wr1.a1 = wr2.a1 := by
        dsimp [Arg.val] at ha1Same; rw [hr1a1Eq, hr2a1Eq] at ha1Same
        exact UInt32.toBitVec_inj.mp ha1Same
      have hr1Pool0 : wr1.a0.toNat < ((⟨p, c⟩ : DagView).poolForNode wtnr.a0.toNat).size :=
        nat_lt_of_add_le hp1Le (Nat.lt_of_lt_of_le (by decide : 0 < 2) ha1Ge2)
      have hr2Pool0 : wr2.a0.toNat < ((⟨p, c⟩ : DagView).poolForNode wtnr.a1.toNat).size :=
        nat_lt_of_add_le hp2Le (Nat.lt_of_lt_of_le (by decide : 0 < 2) hr2Ge2)
      refine wp_call_pool_base_ctx hPoolBase wtnr.a0.toNat hctx hm rfl rfl
        (by dsimp [Arg.val]; rw [hta0Eq, UInt32.toNat_toBitVec]) ?_
      refine wp_call_pool_base_ctx hPoolBase wtnr.a1.toNat hctx hm rfl rfl
        (by dsimp [Arg.val]; rw [hta1Eq, UInt32.toNat_toBitVec]) ?_
      refine wp_ld_nr_a0_rd_pool hRd32 hctx hm hmR1 rfl hr1a0Eq hr1Pool0 ?_
      refine wp_ld_nr_a0_rd_pool hRd32 hctx hm hmR2 rfl hr2a0Eq hr2Pool0 ?_
      refine wp_cmp_ne_ret0 hret0 fun hcsSame => ?_
      let csym := ((⟨p, c⟩ : DagView).poolForNode wtnr.a0.toNat)[wr1.a0.toNat]'hr1Pool0
      have hcsEq2 : ((⟨p, c⟩ : DagView).poolForNode wtnr.a1.toNat)[wr2.a0.toNat]'hr2Pool0 = csym :=
        (UInt32.toBitVec_inj.mp hcsSame).symm
      refine wp_ld_sort_find_ctor_ret0 hFindCtor hctx hm hmR1 rfl hret0 fun fcR _ cw hfcFound => ?_
      dsimp only [Arg.val] at hfcFound; rw [hr1sEq] at hfcFound
      refine wp_loop_inv_same (ts := [i32])
        (fun z => 1 ≤ z.1.toNat ∧ z.1.toNat ≤ wr1.a1.toNat) (fun z => wr1.a1.toNat - z.1.toNat)
        (fun J hJ => head_wp_jump rfl rfl
          (hJ (1#32, ()) ⟨by decide, Nat.le_trans (by decide) ha1Ge2⟩))
        (fun J z hz ih => ?_)
      rcases z with ⟨kW, ⟨⟩⟩; rcases hz with ⟨hk1, hkLe⟩
      refine wp_nr_ld_a1 hmR1 (wp_cmp_ult_ret0_r hret0 fun hc => ?_)
      have hkLt : kW.toNat < wr1.a1.toNat := by dsimp [Arg.val] at hc; rwa [hr1a1Eq] at hc
      have hkSucc : (kW + (1 : Val i32)).toNat = kW.toNat + 1 :=
        cpc_bv32_succ_val_toNat (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hkLt) wr1.a1.toBitVec.isLt)
      refine wp_join0_same_unit
        (fun _ => head_wp_add rfl rfl (head_wp_jump rfl rfl (ih (kW + (1 : Val i32), ())
          (by dsimp only; rw [hkSucc]; exact nat_sub_lt_succ hkLt)
          ⟨hkSucc.symm ▸ Nat.le_add_left 1 _, hkSucc.symm ▸ Nat.succ_le_of_lt hkLt⟩)))
        (fun _ hJstep => ?_)
      have hp1kLt : wr1.a0.toNat + kW.toNat <
          ((⟨p, c⟩ : DagView).poolForNode wtnr.a0.toNat).size := nat_add_lt_of_add_le hkLt hp1Le
      have hp2kLt : wr2.a0.toNat + kW.toNat <
          ((⟨p, c⟩ : DagView).poolForNode wtnr.a1.toNat).size :=
        nat_add_lt_of_add_le (hr12A1 ▸ hkLt) hp2Le
      refine wp_ld_nr_a0_add_idx_rd_pool hRd32 hctx hm hmR1 rfl hr1a0Eq hp1kLt ?_
      refine wp_ld_nr_a0 hmAnr rfl (wp_cmp_eq_jump_r hJstep fun hm1Raw => ?_)
      refine wp_ld_nr_a0_add_idx_rd_pool hRd32 hctx hm hmR2 rfl hr2a0Eq hp2kLt ?_
      refine wp_nr_ld_a1 hmAnr (wp_cmp_eq_jump_r hJstep fun hm2Raw => head_wp_ret rfl ?_)
      have hm1Eq : ((⟨p, c⟩ : DagView).poolForNode wtnr.a0.toNat)[wr1.a0.toNat + kW.toNat]'hp1kLt =
          wanr.a0 := by
        dsimp [Arg.val] at hm1Raw; rw [haa0Eq] at hm1Raw; exact UInt32.toBitVec_inj.mp hm1Raw
      have hm2Eq : ((⟨p, c⟩ : DagView).poolForNode wtnr.a1.toNat)[wr2.a0.toNat + kW.toNat]'hp2kLt =
          wanr.a1 := by
        dsimp [Arg.val] at hm2Raw; rw [haa1Eq] at hm2Raw; exact UInt32.toBitVec_inj.mp hm2Raw
      refine hQ 1#64 (Or.inr rfl) fun _ => ?_
      unfold DagDtCoreOk
      rw [show StepOp.ofUInt16? (UInt16.ofNat (209 : BitVec 32).toNat) =
        some .dtInjective from rfl]
      exact ⟨l0, l1, eqTop, csym, wtnr, wanr, wr1, wr2, dtId, fcR.toNat - 1, kW.toNat, cw,
        hbinOr, heqTopUnw, heqTopNe, hwtnr, hwanr, htAr, htOp, haAr, haOp,
        hdtSort, hwr1, hwr2, hr1Ar, hr1Op, hr2Ar, hr2Op, hr12A1, ha1Ge2,
        Array.getElem?_eq_getElem hr1Pool0,
        (Array.getElem?_eq_getElem hr2Pool0).trans (congrArg some hcsEq2),
        hfcFound, hk1, hkLt,
        (Array.getElem?_eq_getElem hp1kLt).trans (congrArg some hm1Eq),
        (Array.getElem?_eq_getElem hp2kLt).trans (congrArg some hm2Eq)⟩
    · intro _; refine wp_cmp_eq_jnz ?_ ?_
      · intro hc; rw [← hk3]
        exact cpc_check_dt_core_sel hDtOff hAddr hSpack hRd32 hPoolBase hFindCtor
          hctx hconcl hm hQ hc
      · intro _; refine wp_cmp_eq_jnz ?_ ?_
        · intro hc; dsimp only [Arg.val] at hc; subst hc; rw [← hk4]
          refine wp_call_unwrap_not_ctx hUnwrap hctx hm rfl rfl hconcl rfl fun innerW _ hSome => ?_
          refine wp_join_same (ts := [i32])
            (fun z => (z.1 = 0#32 ∧ innerW = 0xFFFFFFFF#32) ∨
              (z.1 = 1#32 ∧ ∃ inner : UInt32,
                dagUnwrapNot? ⟨p, c⟩ concl.toNat = some inner ∧ inner ≠ noneId ∧
                innerW = inner.toBitVec ∧ inner.toNat < p.nodes.size + c.nodesX.size))
            (fun _ z hisNeg => ?_)
            (fun _ hJneg => wp_cmp_ne_jnz
              (fun hne => head_wp_jump rfl rfl (hJneg (1#32, ()) (Or.inr ⟨rfl, hSome hne⟩)))
              (fun heq => head_wp_jump rfl rfl (hJneg (0#32, ()) (Or.inl ⟨rfl, heq⟩))))
          rcases z with ⟨isNegW, ⟨⟩⟩; dsimp only at hisNeg
          refine wp_join_same (ts := [i32])
            (fun z => z.1.toNat < p.nodes.size + c.nodesX.size ∧
              ((isNegW = 0#32 ∧ z.1 = concl) ∨ (isNegW = 1#32 ∧ ∃ inner : UInt32,
                dagUnwrapNot? ⟨p, c⟩ concl.toNat = some inner ∧ inner ≠ noneId ∧
                z.1 = inner.toBitVec)))
            (fun _ z hz => ?_)
            (fun _ hJtest => wp_cmp_eq_jnz
              (fun h1B => by
                rcases hisNeg with ⟨h0, _⟩ | ⟨_, inner, hu, hne, hbv, hlt⟩
                · rw [h0] at h1B; cases h1B
                · exact head_wp_jump rfl rfl
                    (hJtest (innerW, ()) ⟨by rwa [hbv], Or.inr ⟨h1B, inner, hu, hne, hbv⟩⟩))
              (fun h0B => by
                rcases hisNeg with ⟨h0, _⟩ | ⟨h1, _⟩
                · exact head_wp_jump rfl rfl (hJtest (concl, ()) ⟨hconcl, Or.inl ⟨h0, rfl⟩⟩)
                · exact absurd h1 h0B))
          rcases z with ⟨testW, ⟨⟩⟩; rcases hz with ⟨htestLt, htestCases⟩
          refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl htestLt rfl
            fun wtnr _ hwtnr hmTnr => ?_
          refine wp_nr_opar_ne_ret0 hmTnr hret0 fun htOkRaw => ?_
          refine nr_tester_info hctx htestLt hwtnr htOkRaw fun hta0Eq hta1Eq htAr htOp hargLt => ?_
          refine wp_nr_ld_a0_a1 hmTnr ?_
          refine wp_call_spack_dt_ret0 hSpack hctx hm rfl rfl hargLt
            (by dsimp [Arg.val]; rw [hta1Eq]; rfl) hret0 fun ⟨dtId, hdtSort⟩ => ?_
          refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl hargLt
            (by dsimp [Arg.val]; rw [hta1Eq]; rfl) fun wanr _ hwanr hmAnr => ?_
          have haSortEq := nr_sort_eq hctx hargLt hwanr
          refine wp_call_term_ctor_ctx hTermCtor hctx hm rfl rfl hargLt
            (by dsimp [Arg.val]; rw [hta1Eq]; rfl) fun gotW hgotOk => ?_
          refine wp_cmp_eq_ret0 hret0 fun hgotNz => ?_
          rcases hgotOk hgotNz with ⟨gotC, hgotAt, hgotBv⟩
          refine wp_cmp_eq_jnz (fun hneg0 => ?_) (fun hnegNe0 => ?_)
          · have htestConcl : testW = concl := by
              dsimp only [Arg.val] at hneg0
              rcases htestCases with ⟨_, he⟩ | ⟨h1, _⟩
              · exact he
              · rw [hneg0] at h1; cases h1
            refine wp_cmp_ne_ret0 hret0 fun hwcEqRaw => ?_
            have hwcEq : wtnr.a0 = gotC := by
              dsimp [Arg.val] at hwcEqRaw; rw [hta0Eq, hgotBv] at hwcEqRaw
              exact UInt32.toBitVec_inj.mp hwcEqRaw
            refine wp_join_same (ts := [i64])
              (fun u => (u.1 = 0#64 ∨ u.1 = 1#64) ∧
                (u.1 = 1#64 → ∃ off cw, RawDtCtorFound p wanr.sortId wtnr.a0 off cw))
              (fun _ u hu => head_wp_ret rfl (by
                rcases u with ⟨rc, ⟨⟩⟩; rcases hu with ⟨hrc01, hrcOk⟩
                refine hQ rc hrc01 fun h1 => ?_
                rcases hrcOk h1 with ⟨off, cw, hfound⟩; unfold DagDtCoreOk
                rw [show StepOp.ofUInt16? (UInt16.ofNat (212 : BitVec 32).toNat) =
                  some .dtCollapseTester from rfl]
                refine ⟨false, UInt32.ofNat concl.toNat, gotC, wtnr, wanr, dtId,
                  Or.inl ⟨rfl, rfl⟩, ?_, htAr, htOp, hdtSort, hwanr, hgotAt,
                  by simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨hwcEq, off, cw, hfound⟩⟩
                have huEq : (UInt32.ofNat concl.toNat).toNat = testW.toNat := by
                  rw [htestConcl, UInt32.toNat_ofNat', Nat.mod_eq_of_lt concl.isLt]
                rwa [huEq]))
              (fun _ hJrc => wp_nr_ld_sort_id hmAnr (wp_call_find_ctor_ctx hFindCtor hctx hm rfl
                fun fcR hfcOk => wp_cmp_ne_jnz
                  (fun hfcNz => head_wp_jump rfl rfl (by
                    rcases hfcOk hfcNz with ⟨_, cw, hfound⟩
                    dsimp only [Arg.val] at hfound; rw [haSortEq, hta0Eq] at hfound
                    exact hJrc (1#64, ()) ⟨Or.inr rfl, fun _ => ⟨fcR.toNat - 1, cw, hfound⟩⟩))
                  (fun _ => head_wp_jump rfl rfl
                    (hJrc (0#64, ()) ⟨Or.inl rfl, fun h => absurd h (by decide)⟩))))
          · rcases htestCases with ⟨h0, _⟩ | ⟨_, inner, hUnw, hNe, htestBv⟩
            · exact absurd h0 hnegNe0
            · refine wp_cmp_eq_ret0 hret0 fun hwcNeRaw => ?_
              have hwcNe : wtnr.a0 ≠ gotC := fun he =>
                hwcNeRaw (by dsimp [Arg.val]; rw [hta0Eq, hgotBv, he])
              refine wp_nr_ld_sort_id hmAnr (wp_call_find_pair_ctx hFindPair hctx hm rfl
                fun r hr01 hrOk => head_wp_ret rfl (hQ r hr01 fun h1 => ?_))
              have hrP := hrOk h1; dsimp only [Arg.val] at hrP
              rw [haSortEq, hta0Eq, hgotBv] at hrP
              unfold DagDtCoreOk
              rw [show StepOp.ofUInt16? (UInt16.ofNat (212 : BitVec 32).toNat) =
                some .dtCollapseTester from rfl]
              exact ⟨true, inner, gotC, wtnr, wanr, dtId, Or.inr ⟨rfl, hUnw, hNe⟩,
                by rwa [htestBv] at hwtnr, htAr, htOp, hdtSort, hwanr, hgotAt,
                by simp only [↓reduceIte]; exact ⟨hwcNe, hrP⟩⟩
        · intro _; refine wp_cmp_eq_jnz ?_ ?_
          · intro hc; rw [← hk5]
            exact cpc_check_dt_core_cons_eq hDtOff hAddr hRd32 hPoolBase hUnwrap hBin hFindCtor
              hctx hconcl hm hQ hc
          · intro _; exact head_wp_ret rfl hret0

/-! ## 5. `cpc_check_dt_cycle` WP Proof -/

private theorem dt_cycle_ctx_of {P : Prop}
    {in0Ptr in0Len certPtr certLen workPtr workLen stepBase pos : BitVec 64}
    {concl : BitVec 32} {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {stepIdx : Nat} {ws : CpcWork} {s : StepRec}
    {premTerms : List TermId}
    (hstepBase : stepBase = certPtr + BitVec.ofNat 64 c.header.layout.stepOff)
    (hconclEq : concl = s.header.concl.toBitVec)
    (hact : RawStepRuleActiveCtx .fullDtQuant in0Ptr in0Len certPtr certLen workPtr workLen
      in0 cert p rom c allSorts allSyms allNodes stepIdx pos.toNat ws s premTerms)
    (hk : certPtr.toNat + cert.length < 2 ^ 64 → concl.toNat < p.nodes.size + c.nodesX.size →
      ws.state.in0_ptr = in0Ptr → ws.state.cert_ptr = certPtr →
      ws.state.total_nodes.toNat = p.nodes.size + c.nodesX.size →
      c.header.layout.stepOff + 4 * pos.toNat + 16 ≤ cert.length →
      stepBase = certPtr + BitVec.ofNat 64 (4 * (c.header.layout.stepOff / 4)) →
      stepBase + (pos <<< (2 : BitVec 64)) =
        certPtr + BitVec.ofNat 64 (c.header.layout.stepOff + 4 * pos.toNat) →
      (stepHdrAt cert (c.header.layout.stepOff + 4 * pos.toNat)).n_arg.toNat = s.args.size →
      ((pos + (4 : Val i64)) + BitVec.setWidth 64
        (stepHdrAt cert (c.header.layout.stepOff + 4 * pos.toNat)).n_prem).toNat =
        pos.toNat + 4 + s.header.nPrem.toNat →
      pos.toNat + 4 + s.header.nPrem.toNat + s.args.size < 2 ^ 64 →
      (∀ j (hj : j < s.args.size),
        BitVec.ofNat 32 (u32AtBytes cert (c.header.layout.stepOff / 4 +
          (pos.toNat + 4 + s.header.nPrem.toNat + j))) = (s.args[j]'hj).toBitVec) →
      (∀ j, j < s.args.size →
        4 * (c.header.layout.stepOff / 4 + (pos.toNat + 4 + s.header.nPrem.toNat + j)) + 4 ≤
          cert.length) → P) : P := by
  have hu := rawStepRuleActiveCtx_unpack hact; dsimp only at hu
  have hcertFit := hu.2.1; have hstIn0 := hu.2.2.2.2.2.2.2.1
  have hstCert := hu.2.2.2.2.2.2.2.2.1; have hstTotN := hu.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hstepMod4 := hu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hshEnd := hu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnextEnd := hu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hhdrMatch := hu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hargSz := hu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hargAt0 := hu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hconclLt : concl.toNat < p.nodes.size + c.nodesX.size := by
    have hinv := rawDagCtx_inv hact.1; have hcH := hact.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hconclEq]; change s.header.concl.toNat < _
    rw [← hinv.2.2.2.2.2.2.1, ← hinv.2.2.2.2.2.2.2.2.2.2.2.2.1] at hcH; exact hcH
  have hstepOff4 : c.header.layout.stepOff = 4 * (c.header.layout.stepOff / 4) := by
    have h := (Nat.div_add_mod c.header.layout.stepOff 4).symm
    rw [hstepMod4, Nat.add_zero] at h; exact h
  have hshFields := stepHdr_fields_of_toWire hhdrMatch
  have hnpEq : (stepHdrAt cert (c.header.layout.stepOff + 4 * pos.toNat)).n_prem =
      s.header.nPrem.toBitVec := (congrArg UInt32.toBitVec hshFields.2.2.2.2.1).symm
  have hcertLt64 : cert.length < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hcertFit
  have hposSumLt : pos.toNat + 4 + s.header.nPrem.toNat + s.args.size < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)) (by
      rw [hargSz]; exact Nat.le_trans (Nat.mul_le_mul_left 4
        (Nat.add_le_add_right (Nat.add_le_add_right
          (Nat.add_le_add_right (Nat.le_add_left _ _) 4) _) _)) hnextEnd)) hcertLt64
  have hp4 : (pos + (4 : Val i64)).toNat = pos.toNat + 4 := bv64_add_const_toNat (c := 4)
    (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hposSumLt)
  refine hk hcertFit hconclLt hstIn0 hstCert hstTotN hshEnd (hstepOff4 ▸ hstepBase)
    (by rw [hstepBase, show pos <<< (2 : BitVec 64) = pos <<< 2#64 from rfl,
          bv64_shl2_eq (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _)
            (Nat.le_add_right _ _)) hshEnd) hcertLt64), ptr_add_ofNat_assoc])
    (by rw [hargSz, hshFields.2.2.2.2.2]; rfl)
    (by rw [bv64_add_toNat (by
              rw [hp4, bv32_setWidth64_toNat, hnpEq]
              exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hposSumLt),
          hp4, bv32_setWidth64_toNat, hnpEq]; rfl) hposSumLt
    (fun j hj => by
      have heq : c.header.layout.stepOff / 4 + (pos.toNat + 4 + s.header.nPrem.toNat + j) =
          c.header.layout.stepOff / 4 + pos.toNat + 4 + s.header.nPrem.toNat + j := by
        simp only [Nat.add_assoc]
      rw [heq, hargAt0 j hj]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, UInt32.toNat_toBitVec, UInt32.toNat_ofNat'])
    (fun j hj => by
      have hassoc : c.header.layout.stepOff / 4 + (pos.toNat + 4 + s.header.nPrem.toNat + j) =
          (c.header.layout.stepOff / 4 + pos.toNat + 4 + s.header.nPrem.toNat) + j := by
        simp only [Nat.add_assoc]
      rw [hassoc]; exact nat_mul4_add_lt (hargSz ▸ hnextEnd) hj)

private c0_subexpr_slice! dtCycleSlice from cpc_check_dt_cycle_body at []
  cut [kCycleLoop at [after_call "cpc_unwrap_not", to_jnz, jnzF, after_call "cpc_node_addr",
         to_jnz, jnzF, to_jnz, jnzF, after_call "cpc_rd_u32", to_jnz, jnzF,
         after_call "cpc_rd_u32", to_jnz, jnzF, to_loop]]
public theorem cpc_check_dt_cycle_wp (Γ : Env)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
    (hUnwrap : Γ.Has "cpc_unwrap_not" cpcUnwrapNotSpec)
    (hFindCtor : Γ.Has "cpc_dt_find_ctor" cpcDtFindCtorSpec) :
    ∀ xs m Q X, cpcCheckDtCycleSpec xs m Q X → Func.wp Γ cpc_check_dt_cycle_body xs m Q X := by
  rintro ⟨workPtr, stepBase, pos, concl, ⟨⟩⟩ m Q X
    ⟨in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
     allSorts, allSyms, allNodes, stepIdx, ws, s, premTerms, F, hstepBase, hconclEq, hact, hm, hQ⟩
  have hret0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  refine dt_cycle_ctx_of hstepBase hconclEq hact fun hcertFit hconclLt hstIn0 hstCert hstTotN hshEnd
    hstepBase4 hshAddr hnaSz hargsIdxNat hposSumLt hargAt hargFit => ?_
  have hctx := hact.1
  let stepOff := c.header.layout.stepOff; let stepWordOff := stepOff / 4
  let sh := stepHdrAt cert (stepOff + 4 * pos.toNat)
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let Rbuf : Mem 64 → Prop := CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F
  have hmBuf : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ Rbuf) m := sep_un_work hm
  have hmCert : (bytes certPtr cert ⋆ (bytes in0Ptr in0 ⋆ Rbuf)) m := sep_un_work_b hm
  have hmSh := bytes_focus_stepHdr (off := stepOff + 4 * pos.toNat) hshEnd
    (nat_len_le_pow64 hcertFit) hmCert
  rcases cpcWork_focus_state hm with ⟨_, hmSt⟩
  have wpRdStepArg {rs : List Ty} {Q' : Post rs} {aWord : Arg Val i64} {j : Nat}
      {k : Tup Val [i32] → Expr Val Cont rs} (hj : j < s.args.size)
      (hword : aWord.val.toNat = pos.toNat + 4 + s.header.nPrem.toNat + j)
      (hk : wp Γ Q' X (k ((s.args[j]'hj).toBitVec, ())) m) :
      wp Γ Q' X (.call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32"
        (Arg.var stepBase, aWord, ()) k) m := by
    apply wp_call_of_spec; dsimp only [vals]; apply hRd32
    refine ⟨certPtr, cert, stepWordOff, bytes in0Ptr in0 ⋆ Rbuf, hstepBase4, hcertFit,
      hword ▸ hargFit j hj, hmCert, by rw [hword, hargAt j hj]; exact hk⟩
  fsplit_wp dtCycleSlice_eq
  refine wp_let_tail fun kCycleLoop hkCycleLoop => ?_
  unfold dtCycleSlice
  refine wp_st_ld_in0_cert hmSt ?_; rw [hstIn0, hstCert]
  refine wp_call_unwrap_not_ret0 hUnwrap hctx hmBuf rfl rfl hconclLt rfl hret0
    fun eqTid heqUnw heqNe heqLt => ?_
  refine wp_call_node_addr_ctx hAddr hctx hmBuf rfl rfl heqLt rfl fun wenr _ hwenr hmEnr => ?_
  refine wp_nr_ld_opar hmEnr (head_wp_shl_imm rfl rfl (head_wp_or rfl rfl
    (wp_cmp_ne_ret0 hret0 fun hc => ?_)))
  refine nr_eq_info hctx heqLt hwenr hc fun hea0Eq hea1Eq heAr heOp _ _ => ?_
  refine head_wp_shl_imm rfl rfl (head_wp_add rfl rfl (head_wp_add rfl rfl
    (wp_ld_stepHdr_u32 8 hmSh (by dsimp [Arg.val]; exact congrArg (· + 8#64) hshAddr)
      (by decide) sh.slice_n_prem (head_wp_add rfl rfl
        (wp_ld_stepHdr_u32 12 hmSh (by dsimp [Arg.val]; exact congrArg (· + 12#64) hshAddr)
          (by decide) sh.slice_n_arg ?_)))))
  refine wp_cmp_ult32_ret0 hret0 fun hnaGe2Raw => ?_
  have hnaGe2 : 2 ≤ s.args.size := by dsimp [Arg.val] at hnaGe2Raw; rwa [hnaSz] at hnaGe2Raw
  have hsArg0 : 0 < s.args.size := Nat.lt_of_lt_of_le (by decide : 0 < 2) hnaGe2
  have hsArgL : s.args.size - 1 < s.args.size := Nat.sub_lt hsArg0 (by decide)
  refine head_wp_add rfl rfl (head_wp_zext rfl (by decide) (head_wp_add rfl rfl
    (wpRdStepArg (j := 0) hsArg0 (by dsimp [Arg.val]; exact hargsIdxNat) ?_)))
  refine wp_ld_nr_a0 hmEnr rfl (wp_cmp_ne_ret0 hret0 fun harg0Raw => ?_)
  have harg0Eq : s.args[0]'hsArg0 = wenr.a0 := by
    dsimp [Arg.val] at harg0Raw; rw [hea0Eq] at harg0Raw; exact UInt32.toBitVec_inj.mp harg0Raw
  have hlastIdxNat : ((((pos + (4 : Val i64)) + BitVec.setWidth 64 sh.n_prem) +
      BitVec.setWidth 64 sh.n_arg) - (1 : Val i64)).toNat =
      pos.toNat + 4 + s.header.nPrem.toNat + (s.args.size - 1) := by
    have hsum : (((pos + (4 : Val i64)) + BitVec.setWidth 64 sh.n_prem) +
        BitVec.setWidth 64 sh.n_arg).toNat =
        pos.toNat + 4 + s.header.nPrem.toNat + s.args.size := by
      rw [bv64_add_toNat (by rw [hargsIdxNat, bv32_setWidth64_toNat, hnaSz]; exact hposSumLt),
        hargsIdxNat, bv32_setWidth64_toNat, hnaSz]
    have hge1 : 1#64 ≤ ((pos + (4 : Val i64)) + BitVec.setWidth 64 sh.n_prem) +
        BitVec.setWidth 64 sh.n_arg := BitVec.le_def.mpr (hsum ▸ Nat.le_trans
      (Nat.le_trans (by decide : 1 ≤ 2) hnaGe2) (Nat.le_add_left _ _))
    exact (BitVec.toNat_sub_of_le hge1).trans (by
      rw [hsum, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.add_sub_assoc (Nat.le_trans (by decide) hnaGe2)])
  refine head_wp_zext rfl (by decide) (head_wp_add rfl rfl (head_wp_sub rfl rfl
    (wpRdStepArg (j := s.args.size - 1) hsArgL (by dsimp [Arg.val]; exact hlastIdxNat) ?_)))
  refine wp_nr_ld_a1 hmEnr (wp_cmp_ne_ret0 hret0 fun hargLRaw => ?_)
  have hargLEq : s.args[s.args.size - 1]'hsArgL = wenr.a1 := by
    dsimp [Arg.val] at hargLRaw; rw [hea1Eq] at hargLRaw; exact UInt32.toBitVec_inj.mp hargLRaw
  rw [← hkCycleLoop]; refine wp_loop_inv_same (ts := [i32])
    (fun z => z.1.toNat + 1 ≤ s.args.size ∧ ∀ i, i < z.1.toNat →
      ∃ subTid parTid, s.args[i]? = some subTid ∧ s.args[i + 1]? = some parTid ∧
        DagDtDirectSub ⟨p, c⟩ subTid parTid)
    (fun z => s.args.size - z.1.toNat)
    (fun J hJ => head_wp_jump rfl rfl (hJ (0#32, ()) ⟨Nat.le_trans (by decide) hnaGe2,
      fun _ hi => absurd hi (Nat.not_lt_zero _)⟩))
    (fun J z hz ih => ?_)
  rcases z with ⟨rW, ⟨⟩⟩; rcases hz with ⟨hr1Le, hrInv⟩
  have hrSucc : (rW + 1#32).toNat = rW.toNat + 1 :=
    cpc_bv32_succ_toNat (Nat.lt_of_le_of_lt hr1Le (hnaSz ▸ sh.n_arg.isLt))
  have hrSuccV : (rW + (1 : Val i32)).toNat = rW.toNat + 1 := hrSucc
  refine head_wp_add rfl rfl (wp_cmp_ult_jnz (fun hc => ?_) (fun hcGe => head_wp_ret rfl ?_))
  · have hr1Lt : rW.toNat + 1 < s.args.size := by
      dsimp only [Arg.val] at hc; rw [hrSuccV, hnaSz] at hc; exact hc
    have hrLt : rW.toNat < s.args.size := Nat.lt_of_succ_lt hr1Lt
    have haddR : (((pos + (4 : Val i64)) + BitVec.setWidth 64 sh.n_prem) +
        BitVec.setWidth 64 rW).toNat = pos.toNat + 4 + s.header.nPrem.toNat + rW.toNat := by
      rw [bv64_add_toNat (by
        rw [hargsIdxNat, bv32_setWidth64_toNat]
        exact Nat.lt_trans (Nat.add_lt_add_left hrLt _) hposSumLt),
        hargsIdxNat, bv32_setWidth64_toNat]
    have haddR1 : ((((pos + (4 : Val i64)) + BitVec.setWidth 64 sh.n_prem) +
        BitVec.setWidth 64 rW) + (1 : Val i64)).toNat =
        pos.toNat + 4 + s.header.nPrem.toNat + (rW.toNat + 1) := by
      rw [bv64_add1_val_toNat (by
        rw [haddR, Nat.add_assoc]; exact Nat.lt_trans (Nat.add_lt_add_left hr1Lt _) hposSumLt),
        haddR, Nat.add_assoc]
    refine head_wp_zext rfl (by decide) (head_wp_add rfl rfl
      (wpRdStepArg (j := rW.toNat) hrLt (by dsimp [Arg.val]; exact haddR)
        (head_wp_zext rfl (by decide) (head_wp_add rfl rfl (head_wp_add rfl rfl
          (wpRdStepArg (j := rW.toNat + 1) hr1Lt (by dsimp [Arg.val]; exact haddR1) ?_))))))
    let subTid := s.args[rW.toNat]'hrLt; let parTid := s.args[rW.toNat + 1]'hr1Lt
    refine wp_st_totn_uge_ret0 hmSt hret0 fun hsubLtRaw =>
      wp_st_totn_uge_ret0 hmSt hret0 fun hparLtRaw => ?_
    have hsubLt : subTid.toNat < p.nodes.size + c.nodesX.size := by
      dsimp [Arg.val] at hsubLtRaw; rwa [hstTotN] at hsubLtRaw
    have hparLt : parTid.toNat < p.nodes.size + c.nodesX.size := by
      dsimp [Arg.val] at hparLtRaw; rwa [hstTotN] at hparLtRaw
    refine wp_call_spack_dt_ret0 hSpack hctx hmBuf rfl rfl hsubLt rfl hret0
      fun ⟨dtSub, hdtSubSort⟩ =>
      wp_call_spack_dt_ret0 hSpack hctx hmBuf rfl rfl hparLt rfl hret0
      fun ⟨dtPar, hdtParSort⟩ => ?_
    refine wp_call_node_addr_ctx hAddr hctx hmBuf rfl rfl hparLt rfl fun wpnr _ hwpnr hmPnr => ?_
    refine wp_nr_opar_ne_ret0 hmPnr hret0 fun hpAppRaw =>
      wp_nr_a1_ult_ret0 hmPnr hret0 fun _ => ?_
    refine nr_symApp_info hctx hparLt hwpnr hpAppRaw
      fun hpa0Eq hpa1Eq hpsEq hpAr hpOp hpGe2 hppLe _ => ?_
    have hpp0 : wpnr.a0.toNat < ((⟨p, c⟩ : DagView).poolForNode parTid.toNat).size :=
      nat_lt_of_add_le hppLe (Nat.lt_of_lt_of_le (by decide : 0 < 2) hpGe2)
    refine wp_call_pool_base_ctx hPoolBase parTid.toNat hctx hmBuf rfl rfl
      (UInt32.toNat_toBitVec parTid) ?_
    refine wp_ld_nr_a0_rd_pool hRd32 hctx hmBuf hmPnr rfl hpa0Eq hpp0 ?_
    let csym := ((⟨p, c⟩ : DagView).poolForNode parTid.toNat)[wpnr.a0.toNat]'hpp0
    refine wp_ld_sort_find_ctor_ret0 hFindCtor hctx hmBuf hmPnr rfl hret0
      fun fcR _ cw hfoundC => ?_
    dsimp only [Arg.val] at hfoundC; rw [hpsEq] at hfoundC
    refine wp_loop_inv_same (ts := [i32, i32])
      (fun y => 1 ≤ y.2.1.toNat ∧ y.2.1.toNat ≤ wpnr.a1.toNat ∧
        (y.1 ≠ 0#32 → ∃ k, 1 ≤ k ∧ k < wpnr.a1.toNat ∧
          ((⟨p, c⟩ : DagView).poolForNode parTid.toNat)[wpnr.a0.toNat + k]? = some subTid))
      (fun y => wpnr.a1.toNat - y.2.1.toNat)
      (fun JI hJI => head_wp_jump rfl rfl (hJI (0#32, 1#32, ())
        ⟨by decide, Nat.le_trans (by decide) hpGe2, fun h => absurd rfl h⟩))
      (fun JI y hy ihI => ?_)
    rcases y with ⟨foundW, kW, ⟨⟩⟩; rcases hy with ⟨hk1, hkLe, hfoundInv⟩
    refine wp_nr_ld_a1 hmPnr (wp_cmp_ult_jnz (fun hc => ?_) (fun _ => ?_))
    · have hkLt : kW.toNat < wpnr.a1.toNat := by dsimp [Arg.val] at hc; rwa [hpa1Eq] at hc
      have hkSucc : (kW + (1 : Val i32)).toNat = kW.toNat + 1 :=
        cpc_bv32_succ_val_toNat (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hkLt) wpnr.a1.toBitVec.isLt)
      refine wp_join_same (ts := [i32])
        (fun u => u.1 ≠ 0#32 → ∃ k, 1 ≤ k ∧ k < wpnr.a1.toNat ∧
          ((⟨p, c⟩ : DagView).poolForNode parTid.toNat)[wpnr.a0.toNat + k]? = some subTid)
        (fun _ u hfNext => head_wp_add rfl rfl (head_wp_jump rfl rfl
          (ihI (u.1, kW + (1 : Val i32), ())
            (by dsimp only; rw [hkSucc]; exact nat_sub_lt_succ hkLt)
            ⟨hkSucc.symm ▸ Nat.le_add_left 1 _, hkSucc.symm ▸ Nat.succ_le_of_lt hkLt, hfNext⟩)))
        (fun _ hJf => ?_)
      have hppK : wpnr.a0.toNat + kW.toNat < ((⟨p, c⟩ : DagView).poolForNode parTid.toNat).size :=
        nat_add_lt_of_add_le hkLt hppLe
      refine wp_ld_nr_a0_add_idx_rd_pool hRd32 hctx hmBuf hmPnr rfl hpa0Eq hppK ?_
      refine wp_cmp_eq_jnz
        (fun hsubEq => head_wp_jump rfl rfl (hJf (1#32, ()) fun _ => ⟨kW.toNat, hk1, hkLt,
          (Array.getElem?_eq_getElem hppK).trans (congrArg some (UInt32.toBitVec_inj.mp hsubEq))⟩))
        (fun _ => head_wp_jump rfl rfl (hJf (foundW, ()) hfoundInv))
    · refine wp_cmp_eq_ret0 hret0 fun hfNz => ?_
      rcases hfoundInv hfNz with ⟨k, hk1', hkLt', hkAt⟩
      refine head_wp_add rfl rfl (head_wp_jump rfl rfl (ih (rW + (1 : Val i32), ())
        (by dsimp only; rw [hrSuccV]; exact nat_sub_lt_succ hrLt)
        ⟨hrSuccV.symm ▸ Nat.succ_le_of_lt hr1Lt, fun i hi => ?_⟩))
      rw [hrSuccV] at hi
      by_cases hilt : i < rW.toNat
      · exact hrInv i hilt
      · have hiEq : i = rW.toNat := nat_eq_of_lt_succ hi hilt; subst hiEq
        exact ⟨subTid, parTid, Array.getElem?_eq_getElem hrLt, Array.getElem?_eq_getElem hr1Lt,
          ⟨wpnr, dtSub, dtPar, fcR.toNat - 1, k, csym, cw, hsubLt, hparLt, hdtSubSort, hdtParSort,
           hwpnr, hpAr, hpOp, hpGe2, Array.getElem?_eq_getElem hpp0, hfoundC, hk1', hkLt', hkAt⟩⟩
  · have hrGe : s.args.size ≤ rW.toNat + 1 := by
      dsimp only [Arg.val] at hcGe; rw [hrSuccV, hnaSz] at hcGe; exact hcGe
    have hrEq : s.args.size - 1 = rW.toNat := by
      have h1 := Nat.le_antisymm hr1Le hrGe; rw [← h1, Nat.add_sub_cancel]
    refine hQ 1#64 (Or.inr rfl) fun _ => ?_
    exact ⟨eqTid, wenr, heqUnw, heqNe, hwenr, heAr, heOp, hnaGe2,
      (Array.getElem?_eq_getElem hsArg0).trans (congrArg some harg0Eq),
      (Array.getElem?_eq_getElem hsArgL).trans (congrArg some hargLEq),
      fun r hr => hrInv r (hrEq ▸ Nat.lt_sub_of_add_lt hr)⟩

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Rules
