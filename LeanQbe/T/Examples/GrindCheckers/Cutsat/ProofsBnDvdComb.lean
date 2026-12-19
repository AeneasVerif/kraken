/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsBnFarkas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude

/-!
# Mode 1 (`LcnfC0BigNum`) WP Proof for `lia_dvdcomb_bn` (`GrindCheckers.Cutsat.ProofsBnDvdComb`)

Complete FrameCalc WP soundness proof (`<= std3`, `set_option framecalc.check true`)
for `lia_dvdcomb_bn`, satisfying `liaStepBnAccSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.GrindCheckers.Cutsat

open Std.ExtHashMap
open Int.Internal.Linear (Context)
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open LeanQbe.T.LeanLCNF.Runtime.Ref LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC

/-! ## 1. Compact Arithmetic, Separation & Head-Only WP Helpers -/

private theorem lt0_of_ge2 {n : Nat} (h : 2 ≤ n) : 0 < n := Nat.lt_of_lt_of_le (by decide) h
private theorem lt1_of_ge2 {n : Nat} (h : 2 ≤ n) : 1 < n := Nat.lt_of_lt_of_le (by decide) h
private theorem lt_of_eq16 {i n : Nat} (h : n = 16) (hi : i < 16) : i < n := h ▸ hi

private theorem sbnSlotWf_ge2 {xs : List (BitVec 64)} {ml : Nat} (h : sbnSlotWf xs 0 ml) :
    2 ≤ xs.length :=
  Nat.le_trans (Nat.le_add_right 2 ml) (Nat.zero_add 2 ▸ h.1)

private theorem sbnSlotWf_len_le_drop2 {xs : List (BitVec 64)} {ml : Nat}
    (h : sbnSlotWf xs 0 ml) : (xs.getD 1 0#64).toNat ≤ (xs.drop 2).length := by
  rw [List.length_drop]
  exact Nat.le_trans (Nat.zero_add 1 ▸ h.2.2.1) (Nat.le_sub_of_add_le' (Nat.zero_add 2 ▸ h.1))

private theorem ml_le_cap {ml cap : Nat} (hcap : cap = 2 * ml + 2) : ml ≤ cap :=
  hcap ▸ Nat.le_trans (Nat.le_mul_of_pos_left ml (by decide)) (Nat.le_add_right _ 2)

private theorem cfg_cap2_lt58 (cfg : BnStepCfg) : cfg.cap + 2 < 2 ^ 58 :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_right cfg.capLe 2) (by decide)

private theorem cfg_ml2_le_cap2 (cfg : BnStepCfg) : cfg.maxLimbs + 2 ≤ cfg.cap + 2 :=
  Nat.add_le_add_right (ml_le_cap cfg.capEq) 2

private theorem cfg_1_add_ss_le_fstr (cfg : BnStepCfg) : 1 + cfg.ss ≤ cfg.fstr :=
  cfg.fstrEq ▸ Nat.add_le_add_left
    (Nat.le_mul_of_pos_left cfg.ss
      (Nat.lt_of_lt_of_le (by decide : 0 < 2) (Nat.le_add_left 2 cfg.nVars))) 1

private theorem addr_add1_0 (p : BitVec 64) :
    p + 1#64 * 8#64 + 0#64 * 8#64 = p + BitVec.ofNat 64 (8 * 1) := by rw [BitVec.add_assoc]; rfl

private theorem addr_add1_1 (p : BitVec 64) :
    p + 1#64 * 8#64 + 1#64 * 8#64 = p + BitVec.ofNat 64 (8 * 2) := by rw [BitVec.add_assoc]; rfl

private theorem bv64_toNat_of_le_cap2 {n cap : Nat} (hcap : cap ≤ 130) (hn : n ≤ cap + 2) :
    (BitVec.ofNat 64 n).toNat = n :=
  toNat_ofNat_lt64 (Nat.lt_of_le_of_lt (Nat.le_trans hn (Nat.add_le_add_right hcap 2)) (by decide))

private theorem getD_eq_of_getElem {xs : List (BitVec 64)} {k : Nat} {hk : k < xs.length}
    {v : BitVec 64} (h : xs[k]'hk = v) : xs.getD k 0#64 = v :=
  (getD0_eq_getElem xs k hk).trans h

private theorem wp_ePtrAdd {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {idx : Arg Val i64} {k : BitVec 64 → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (base + idx.val * 8#64)) m) :
    wp Γ Q X (ePtrAdd base idx k) m :=
  wp_step_mul_i64 (wp_step_add_i64 hk)

private theorem wp_load_getD {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {xs : List (BitVec 64)} {i : Nat} {a : Arg Val i64}
    {R : Mem 64 → Prop} {m : Mem 64} {k : BitVec 64 → Expr Val Cont rs}
    (ha : a.val = base + BitVec.ofNat 64 (8 * i)) (hi : i < xs.length)
    (hm : (array64 base xs ⋆ R) m) (hk : wp Γ Q X (k (xs.getD i 0#64)) m) :
    wp Γ Q X (.load i64 a k) m :=
  wp_load_array64 ha hi hm (getD0_eq_getElem xs i hi ▸ hk)

private theorem wp_eLoad_imm {Γ : Env} {Q : Post [i64]} {X : XPost}
    {base : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (i : Nat) (hi : i < xs.length) (hm : (array64 base xs ⋆ R) m)
    {k : BitVec 64 → Expr Val Cont [i64]} (hk : wp Γ Q X (k (xs.getD i 0#64)) m) :
    wp Γ Q X (eLoad base (Arg.imm (BitVec.ofNat 64 i)) k) m :=
  wp_step_mul_i64 (wp_step_add_i64 (wp_load_getD (addr_mul8_imm base i) hi hm hk))

private theorem wp_eLoad_var {Γ : Env} {Q : Post [i64]} {X : XPost}
    {base : BitVec 64} {xs : List (BitVec 64)} {idx : BitVec 64} {i : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (ha : idx.toNat = i) (hi : i < xs.length) (hm : (array64 base xs ⋆ R) m)
    {k : BitVec 64 → Expr Val Cont [i64]} (hk : wp Γ Q X (k (xs[i]'hi)) m) :
    wp Γ Q X (eLoad base (Arg.var idx) k) m :=
  wp_step_mul_i64 (wp_step_add_i64 (wp_load_array64 (addr_mul8 base idx i ha) hi hm hk))

private theorem wp_eLoad_var_getD {Γ : Env} {Q : Post [i64]} {X : XPost}
    {base : BitVec 64} {xs : List (BitVec 64)} {idx : BitVec 64} {i : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (ha : idx.toNat = i) (hi : i < xs.length) (hm : (array64 base xs ⋆ R) m)
    {k : BitVec 64 → Expr Val Cont [i64]} (hk : wp Γ Q X (k (xs.getD i 0#64)) m) :
    wp Γ Q X (eLoad base (Arg.var idx) k) m :=
  wp_eLoad_var ha hi hm (getD0_eq_getElem xs i hi ▸ hk)

private theorem sep_dwq_to_wqd {P D W Q T : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ D ⋆ W ⋆ Q ⋆ T) m) : (P ⋆ W ⋆ Q ⋆ (D ⋆ T)) m := by fperm h
private theorem sep_wqd_to_dwq {P D W Q T : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ W ⋆ Q ⋆ (D ⋆ T)) m) : (P ⋆ D ⋆ W ⋆ Q ⋆ T) m := by fperm h
private theorem sep_wqd_to_d_wqt {P D W Q T : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ W ⋆ Q ⋆ (D ⋆ T)) m) : (P ⋆ D ⋆ (W ⋆ Q ⋆ T)) m := by fperm h
private theorem sep_d_wqt_to_dwq {P D W Q T : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ D ⋆ (W ⋆ Q ⋆ T)) m) : (P ⋆ D ⋆ W ⋆ Q ⋆ T) m := by fperm h
private theorem sep_j_from_mulacc {C M F A T0 T1 D W Q R : Mem 64 → Prop} {m : Mem 64}
    (h : (F ⋆ A ⋆ W ⋆ T0 ⋆ T1 ⋆ (C ⋆ M ⋆ D ⋆ Q ⋆ R)) m) :
    (C ⋆ M ⋆ F ⋆ A ⋆ T0 ⋆ T1 ⋆ D ⋆ W ⋆ Q ⋆ R) m := by fperm h
private theorem sep_j_from_chk {C M F A T0 T1 D W Q R : Mem 64 → Prop} {m : Mem 64}
    (h : (F ⋆ T0 ⋆ T1 ⋆ D ⋆ W ⋆ Q ⋆ (C ⋆ M ⋆ A ⋆ R)) m) :
    (C ⋆ M ⋆ F ⋆ A ⋆ T0 ⋆ T1 ⋆ D ⋆ W ⋆ Q ⋆ R) m := by fperm h
private theorem sep_chk_pull_q {F T0 T1 D W Q R : Mem 64 → Prop} {m : Mem 64}
    (h : (W ⋆ F ⋆ T0 ⋆ (T1 ⋆ D ⋆ Q ⋆ R)) m) :
    (Q ⋆ (W ⋆ F ⋆ T0 ⋆ T1 ⋆ D ⋆ R)) m := by fperm h

/-! ## 2. Continuation-Abstracted Straight-Line Prefix Helpers -/

private theorem wp_load_meta8_guard {Γ : Env} {Q : Post [i64]} {X : XPost}
    {mPtr tmp : BitVec 64} {ms : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      Tup Val [i64] → Tup Val [i64] → Tup Val [i64] → Tup Val [i64] → Expr Val Cont [i64]}
    (hcfg : BnMetaCfg ms) (hm : (array64 mPtr ms ⋆ R) m) (hFail : Q (0#64, ()) m)
    (hCont : ∀ (cfg : BnStepCfg),
      cfg.nVars = (ms.getD 0 0#64).toNat → cfg.nFacts = (ms.getD 1 0#64).toNat →
      cfg.maxFacts = (ms.getD 2 0#64).toNat → cfg.maxLimbs = (ms.getD 5 0#64).toNat →
      cfg.ss = (ms.getD 6 0#64).toNat → cfg.fstr = (ms.getD 7 0#64).toNat →
      cfg.cap = (ms.getD 8 0#64).toNat → cfg.astr = (ms.getD 9 0#64).toNat →
      ms.getD 1 0#64 = cfg.nfBv → ms.getD 0 0#64 + 1#64 = cfg.nslotsBv →
      (ms.getD 1 0#64).toNat < (ms.getD 2 0#64).toNat →
      wp Γ Q X (k (ms.getD 0 0#64) cfg.nfBv cfg.mlBv cfg.ssBv cfg.fstrBv cfg.capBv cfg.astrBv
        (tmp + (cfg.capBv + 2#64) * 8#64, ()) (tmp + (2#64 * (cfg.capBv + 2#64)) * 8#64, ())
        (tmp + (3#64 * (cfg.capBv + 2#64)) * 8#64, ())
        (tmp + (4#64 * (cfg.capBv + 2#64)) * 8#64, ())) m) :
    wp Γ Q X
      (eLoad mPtr (Arg.imm 0) fun nv => eLoad mPtr (Arg.imm 1) fun nf =>
      eLoad mPtr (Arg.imm 2) fun mf => eLoad mPtr (Arg.imm 5) fun ml =>
      eLoad mPtr (Arg.imm 6) fun ss => eLoad mPtr (Arg.imm 7) fun fs =>
      eLoad mPtr (Arg.imm 8) fun cap => eLoad mPtr (Arg.imm 9) fun astr =>
      eCmp .uge (Arg.var nf) (Arg.var mf) fun ge =>
      Expr.jnz (Arg.var ge) eRet0
        (eOp (.add i64) (Arg.var cap) (Arg.imm 2) fun ts =>
        eOp (.mul i64) (Arg.var ts) (Arg.imm 8) fun o1 =>
        Expr.let_ (Op.mk (.add i64) (Arg.var tmp, Arg.var o1, ())) fun t1 =>
        eOp (.mul i64) (Arg.imm 2) (Arg.var ts) fun p2 =>
        eOp (.mul i64) (Arg.var p2) (Arg.imm 8) fun o2 =>
        Expr.let_ (Op.mk (.add i64) (Arg.var tmp, Arg.var o2, ())) fun dSl =>
        eOp (.mul i64) (Arg.imm 3) (Arg.var ts) fun p3 =>
        eOp (.mul i64) (Arg.var p3) (Arg.imm 8) fun o3 =>
        Expr.let_ (Op.mk (.add i64) (Arg.var tmp, Arg.var o3, ())) fun wSl =>
        eOp (.mul i64) (Arg.imm 4) (Arg.var ts) fun p4 =>
        eOp (.mul i64) (Arg.var p4) (Arg.imm 8) fun o4 =>
        Expr.let_ (Op.mk (.add i64) (Arg.var tmp, Arg.var o4, ())) fun qSl =>
        k nv nf ml ss fs cap astr t1 dSl wSl qSl)) m := by
  have hmsLen : ms.length = 16 := hcfg.1
  refine wp_eLoad_imm 0 (lt_of_eq16 hmsLen (by decide)) hm <|
    wp_eLoad_imm 1 (lt_of_eq16 hmsLen (by decide)) hm <|
    wp_eLoad_imm 2 (lt_of_eq16 hmsLen (by decide)) hm <|
    wp_eLoad_imm 5 (lt_of_eq16 hmsLen (by decide)) hm <|
    wp_eLoad_imm 6 (lt_of_eq16 hmsLen (by decide)) hm <|
    wp_eLoad_imm 7 (lt_of_eq16 hmsLen (by decide)) hm <|
    wp_eLoad_imm 8 (lt_of_eq16 hmsLen (by decide)) hm <|
    wp_eLoad_imm 9 (lt_of_eq16 hmsLen (by decide)) hm <|
    wp_jnz_uge (fun _ => hFail) fun hnfLt => ?_
  obtain ⟨cfg, hnvC, hnfC, hmfC, hmlC, hssC, hfstrC, hcapC, hastrC,
      hnfBvC, hmlBvC, hssBvC, hfstrBvC, hcapBvC, hastrBvC, hnslotsBvC⟩ :=
    BnStepCfg.exists_ofMeta ms hcfg hnfLt
  have hnfG := getD_eq_of_getElem hnfBvC
  have hmlG := getD_eq_of_getElem hmlBvC
  have hssG := getD_eq_of_getElem hssBvC
  have hfstrG := getD_eq_of_getElem hfstrBvC
  have hcapG := getD_eq_of_getElem hcapBvC
  have hastrG := getD_eq_of_getElem hastrBvC
  have hnslotsG : ms.getD 0 0#64 + 1#64 = cfg.nslotsBv :=
    (congrArg (· + 1#64) (getD0_eq_getElem ms 0 (lt_of_eq16 hmsLen (by decide)))).trans hnslotsBvC
  refine wp_step_add_i64 <| wp_step_mul_i64 <| wp_step_add_i64 <|
    wp_step_mul_i64 <| wp_step_mul_i64 <| wp_step_add_i64 <|
    wp_step_mul_i64 <| wp_step_mul_i64 <| wp_step_add_i64 <|
    wp_step_mul_i64 <| wp_step_mul_i64 <| wp_step_add_i64 ?_
  dsimp only [Arg.val]; rw [hnfG, hmlG, hssG, hfstrG, hcapG, hastrG]
  exact hCont cfg hnvC hnfC hmfC hmlC hssC hfstrC hcapC hastrC hnfG hnslotsG hnfLt

private theorem wp_read_dvd_hdr {Γ : Env} {Q : Post [i64]} {X : XPost}
    {cert cwords mPtr dSlot nvBv nslotsBv : BitVec 64}
    {cs ms ms1 dXs : List (BitVec 64)} {R : Mem 64 → Prop} {m1 : Mem 64}
    {off0 maxLimbs : Nat}
    {kCont : BitVec 64 → BitVec 64 → BitVec 64 → Tup Val [i64] → Expr Val Cont [i64]}
    (hcw : cwords.toNat = cs.length) (hcsLt : cs.length < 2 ^ 58)
    (hms1Len : ms1.length = 16)
    (hms1Pres : ∀ idx, idx < 16 → idx ≠ 10 → ms1.getD idx 0#64 = ms.getD idx 0#64)
    (hoff1Gt : off0 < (ms1.getD 10 0#64).toNat) (hoff1Le : (ms1.getD 10 0#64).toNat ≤ cs.length)
    (hdWf : sbnSlotWf dXs 0 maxLimbs) (hnslotsEq : nvBv + 1#64 = nslotsBv)
    (hm1 : (array64 cert cs ⋆ array64 mPtr ms1 ⋆ array64 dSlot dXs ⋆ R) m1)
    (hFail : ∀ (ms' : List (BitVec 64)) (m' : Mem 64), ms'.length = 16 →
      (array64 cert cs ⋆ array64 mPtr ms' ⋆ array64 dSlot dXs ⋆ R) m' → Q (0#64, ()) m')
    (hCont : ∀ (ms2 : List (BitVec 64)) (rflag kBv : BitVec 64) (m2 : Mem 64),
      ms2.length = 16 →
      (∀ idx, idx < 16 → idx ≠ 10 → ms2.getD idx 0#64 = ms.getD idx 0#64) →
      off0 ≤ (ms2.getD 10 0#64).toNat → (ms2.getD 10 0#64).toNat ≤ cs.length →
      dXs.getD 0 0#64 = 0#64 → dXs.getD 1 0#64 ≠ 0#64 →
      (array64 cert cs ⋆ array64 mPtr ms2 ⋆ array64 dSlot dXs ⋆ R) m2 →
      wp Γ Q X (kCont (dXs.getD 1 0#64) rflag kBv (nslotsBv, ())) m2) :
    wp Γ Q X
      (eLoad dSlot (Arg.imm 1) fun dn => eLoad mPtr (Arg.imm 10) fun off =>
      eLoad dSlot (Arg.imm 0) fun d0 =>
      eCmp .ne (Arg.var d0) (Arg.imm 0) fun c0 => Expr.jnz (Arg.var c0) eRet0
      (eCmp .eq (Arg.var dn) (Arg.imm 0) fun c1 => Expr.jnz (Arg.var c1) eRet0
      (eOp (.add i64) (Arg.var off) (Arg.imm 2) fun off2 =>
      eCmp .ugt (Arg.var off2) (Arg.var cwords) fun c2 => Expr.jnz (Arg.var c2) eRet0
      (eLoad cert (Arg.var off) fun rflag =>
      eOp (.add i64) (Arg.var off) (Arg.imm 1) fun off1 =>
      eLoad cert (Arg.var off1) fun kBv =>
      ePtrAdd mPtr (Arg.imm 10) fun pm =>
      eOp (.add i64) (Arg.var off) (Arg.imm 2) fun off2' =>
      Expr.store (t := i64) (Arg.var off2') (Arg.var pm)
      (eCmp .eq (Arg.var kBv) (Arg.imm 0) fun c3 => Expr.jnz (Arg.var c3) eRet0
      (eCmp .ugt (Arg.var kBv) (Arg.imm 0x0fffffff) fun c4 => Expr.jnz (Arg.var c4) eRet0
      (Expr.let_ (Op.mk (.add i64) (Arg.var nvBv, Arg.imm 1, ())) fun nslots =>
        kCont dn rflag kBv nslots))))))) m1 := by
  have hd2 := sbnSlotWf_ge2 hdWf
  have hFail1 := hFail ms1 m1 hms1Len hm1
  have hm1C := sep3_1 hm1; have hm1M := sep3_2 hm1; have hm1D := sep3_3 hm1
  refine wp_eLoad_imm 1 (lt1_of_ge2 hd2) hm1D <|
    wp_eLoad_imm 10 (lt_of_eq16 hms1Len (by decide)) hm1M <|
    wp_eLoad_imm 0 (lt0_of_ge2 hd2) hm1D <|
    wp_jnz_ne (fun _ => hFail1) fun hd0 =>
    wp_jnz_eq (fun _ => hFail1) fun hd1Ne =>
    wp_step_add_i64 <| wp_jnz_ugt (fun _ => hFail1) fun hoff2Le0 => ?_
  let off1 := (ms1.getD 10 0#64).toNat
  have hoff1Lt58 : off1 < 2 ^ 58 := Nat.lt_of_le_of_lt hoff1Le hcsLt
  have hoff2Add : (ms1.getD 10 0#64 + 2#64).toNat = off1 + 2 :=
    bv64_add_k_toNat _ 2 (Nat.lt_trans (Nat.add_lt_add_right hoff1Lt58 2) (by decide))
  have hoff1_2 : off1 + 2 ≤ cs.length := hcw ▸ hoff2Add ▸ hoff2Le0
  have hoff1Lt : off1 < cs.length :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_self off1)) hoff1_2
  have hoff1p1Lt : off1 + 1 < cs.length := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hoff1_2
  have hoff1p1Eq : (ms1.getD 10 0#64 + 1#64).toNat = off1 + 1 :=
    bv64_add1_toNat _ (Nat.lt_trans (Nat.add_lt_add_right hoff1Lt58 1) (by decide))
  refine wp_eLoad_var rfl hoff1Lt hm1C <| wp_step_add_i64 <|
    wp_eLoad_var hoff1p1Eq hoff1p1Lt hm1C <| wp_ePtrAdd <| wp_step_add_i64 <|
    wp_store_array64 (i := 10) (addr_mul8_imm mPtr 10) (lt_of_eq16 hms1Len (by decide)) hm1M
      fun m2 hm2 => ?_
  have hm2Re := sep3_2_back hm2
  let ms2 := ms1.set 10 (ms1.getD 10 0#64 + 2#64)
  obtain ⟨hms2Len, hms2Pres1, hms2_10⟩ := meta_pres_set10 ms1 (ms1.getD 10 0#64 + 2#64) hms1Len
  have hFail2 := hFail ms2 m2 hms2Len hm2Re
  refine wp_jnz_eq (fun _ => hFail2) fun _ => wp_jnz_ugt (fun _ => hFail2) fun _ =>
    wp_step_add_i64 ?_
  have hoff2Eq : (ms2.getD 10 0#64).toNat = off1 + 2 := hms2_10.symm ▸ hoff2Add
  have hns : nvBv + (1 : BitVec 64) = nslotsBv := hnslotsEq
  dsimp only [Arg.val]; rw [hns]
  exact hCont ms2 _ _ m2 hms2Len
    (fun idx hi h10 => (hms2Pres1 idx hi h10).trans (hms1Pres idx hi h10))
    (hoff2Eq.symm ▸ Nat.le_of_lt (Nat.lt_trans hoff1Gt (Nat.lt_succ_of_lt (Nat.lt_succ_self off1))))
    (hoff2Eq.symm ▸ hoff1_2) hd0 hd1Ne hm2Re

private theorem wp_write_dvd_hdr {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    {facts dSlot : BitVec 64} {fs dXs : List (BitVec 64)} {R : Mem 64 → Prop} {mJ : Mem 64}
    (cfg : BnStepCfg) {dnBv : BitVec 64} {kCont : Tup Val [i64] → Expr Val Cont [i64]}
    (hfsLen : fs.length = cfg.maxFacts * cfg.fstr)
    (hdWf : sbnSlotWf dXs 0 cfg.maxLimbs) (hd0 : dXs.getD 0 0#64 = 0#64)
    (hd1Ne : dXs.getD 1 0#64 ≠ 0#64) (hdnEq : dnBv = dXs.getD 1 0#64)
    (hfWfAll : ∀ i, i < cfg.nFacts → bnFactSlotsWf fs cfg.nVars cfg.maxLimbs cfg.ss cfg.fstr i)
    (hmJ : (array64 facts fs ⋆ array64 dSlot dXs ⋆ R) mJ)
    (hCont : ∀ (fs4 : List (BitVec 64)) (m4 : Mem 64),
      fs4.length = cfg.maxFacts * cfg.fstr →
      (cfg.nfBv * cfg.fstrBv).toNat = cfg.nFacts * cfg.fstr →
      0 < decodeSbnAt dXs 0 →
      (∀ i, i < cfg.nFacts →
        decodeBnFact fs4 cfg.nVars cfg.ss cfg.fstr i =
          decodeBnFact fs cfg.nVars cfg.ss cfg.fstr i ∧
        bnFactSlotsWf fs4 cfg.nVars cfg.maxLimbs cfg.ss cfg.fstr i) →
      fs4.getD (cfg.nFacts * cfg.fstr) 0#64 = 2#64 →
      sbnSlotWf fs4 (cfg.nFacts * cfg.fstr + 1) cfg.maxLimbs →
      decodeSbnAt fs4 (cfg.nFacts * cfg.fstr + 1) = decodeSbnAt dXs 0 →
      (array64 facts fs4 ⋆ array64 dSlot dXs ⋆ R) m4 →
      wp Γ Q X (kCont (cfg.nfBv * cfg.fstrBv, ())) m4) :
    wp Γ Q X
      (Expr.let_ (Op.mk (.mul i64) (Arg.var cfg.nfBv, Arg.var cfg.fstrBv, ())) fun dst =>
      eStore facts (Arg.var dst.fst) (Arg.imm 2)
      (ePtrAdd facts (Arg.var dst.fst) fun pd => ePtrAdd pd (Arg.imm 1) fun odiv =>
      eStore odiv (Arg.imm 0) (Arg.imm 0)
      (eStore odiv (Arg.imm 1) (Arg.var dnBv)
      (ePtrAdd odiv (Arg.imm 2) fun od2 => ePtrAdd dSlot (Arg.imm 2) fun ds2 =>
      Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
        (Arg.var od2, Arg.var ds2, Arg.var dnBv, ()) fun _ => kCont dst)))) mJ := by
  obtain ⟨hdstBnd, _, h1ss, hdstEq, _, _, _, hdstAddr⟩ := bn_dst_facts cfg facts fs hfsLen
  have hhdrBnd : cfg.nFacts * cfg.fstr + (1 + cfg.ss) ≤ fs.length :=
    Nat.le_trans (Nat.add_le_add_left h1ss _) hdstBnd
  have hsliceHdr := array64_slice_out facts fs (cfg.nFacts * cfg.fstr) (1 + cfg.ss) hhdrBnd
  generalize hhdrSlEq : (fs.drop (cfg.nFacts * cfg.fstr)).take (1 + cfg.ss) = hdrSl
  have hhdrLen : hdrSl.length = 1 + cfg.ss := hhdrSlEq ▸ take_drop_len hhdrBnd
  have hhdrGe3 : 3 ≤ hdrSl.length :=
    hhdrLen.symm ▸ cfg.ssEq ▸ Nat.le_trans (by decide : 3 ≤ 1 + 2)
      (Nat.add_le_add_left (Nat.le_add_left 2 cfg.maxLimbs) 1)
  have hhdrDrop3 : (hdrSl.drop 3).length = cfg.maxLimbs := by
    rw [List.length_drop, hhdrLen, cfg.ssEq, Nat.add_comm 1, Nat.add_assoc, Nat.add_sub_cancel]
  let Fpre : Mem 64 → Prop := array64 facts (fs.take (cfg.nFacts * cfg.fstr)) ⋆
    array64 (facts + BitVec.ofNat 64 (8 * (cfg.nFacts * cfg.fstr + (1 + cfg.ss))))
      (fs.drop (cfg.nFacts * cfg.fstr + (1 + cfg.ss)))
  let Rhdr : Mem 64 → Prop := Fpre ⋆ array64 dSlot dXs ⋆ R
  let pDst := facts + (cfg.nfBv * cfg.fstrBv) * 8#64
  have hmHdr : (array64 pDst hdrSl ⋆ Rhdr) mJ := by
    dsimp only [pDst, Rhdr, Fpre]; rw [hdstAddr, ← hhdrSlEq]; rw [hsliceHdr] at hmJ; fperm hmJ
  obtain ⟨_, _, hdTrim, hdDecEq, hdPos⟩ :=
    sbnSlotWf_pos_of_neg0_lenPos dXs cfg.maxLimbs hdWf hd0 hd1Ne
  have hdnLe : dnBv.toNat ≤ cfg.maxLimbs := hdnEq ▸ Nat.zero_add 1 ▸ hdWf.2.2.1
  have hdnD : dnBv.toNat ≤ (dXs.drop 2).length := hdnEq ▸ sbnSlotWf_len_le_drop2 hdWf
  have hd2 : 2 ≤ dXs.length := sbnSlotWf_ge2 hdWf
  clear hmJ
  refine wp_step_mul_i64 <| wp_ePtrAdd <|
    wp_store_array64 (i := 0) (BitVec.add_zero pDst).symm
      (Nat.lt_of_lt_of_le (by decide) hhdrGe3) hmHdr fun m1 hm1 =>
    wp_ePtrAdd <| wp_ePtrAdd <| wp_ePtrAdd <|
    wp_store_array64 (i := 1) (addr_add1_0 pDst)
      (set_lt (Nat.lt_of_lt_of_le (by decide) hhdrGe3)) hm1 fun m2 hm2 =>
    wp_ePtrAdd <|
    wp_store_array64 (i := 2) (addr_add1_1 pDst)
      (set_lt (set_lt (Nat.lt_of_lt_of_le (by decide) hhdrGe3))) hm2 fun m3 hm3 =>
    wp_ePtrAdd <| wp_ePtrAdd ?_
  have hsplit3 : ∀ bs : List (BitVec 64), array64 pDst (2#64 :: 0#64 :: dnBv :: bs) =
      (array64 pDst [2#64, 0#64, dnBv] ⋆ array64 (pDst + 24#64) bs) := fun bs => by
    simpa only [List.cons_append, List.nil_append, List.length_cons, List.length_nil,
      show BitVec.ofNat 64 (8 * 3) = 24#64 from rfl] using
      array64_append pDst [2#64, 0#64, dnBv] bs
  have h24 : pDst + 1#64 * 8#64 + 2#64 * 8#64 = pDst + 24#64 := by rw [BitVec.add_assoc]; rfl
  have h16 : (2#64 : BitVec 64) * 8#64 = 16#64 := rfl
  have hmCopy : (array64 (pDst + 1#64 * 8#64 + 2#64 * 8#64) (hdrSl.drop 3) ⋆
      array64 (dSlot + 2#64 * 8#64) (dXs.drop 2) ⋆
      (array64 pDst [2#64, 0#64, dnBv] ⋆ array64 dSlot (dXs.take 2) ⋆ Fpre ⋆ R)) m3 := by
    have hm3' : (array64 pDst (2#64 :: 0#64 :: dnBv :: hdrSl.drop 3) ⋆ Rhdr) m3 :=
      list_set012_eq hdrSl 2 0 dnBv hhdrGe3 ▸ hm3
    rw [hsplit3] at hm3'; dsimp only [Rhdr] at hm3'
    rw [sbnSlot_split2 dSlot dXs hd2] at hm3'; rw [h24, h16]; fperm hm3'
  clear hm1 hm2 hm3; refine call_step hCopy ?_
  dsimp only [vals, Tup.map, arg_val_var, bnCopySpec]
  refine ⟨hdrSl.drop 3, dXs.drop 2, _, hhdrDrop3.symm ▸ hdnLe, hdnD, hmCopy, ?_⟩
  intro m4 hm4
  let body' := (dXs.drop 2).take dnBv.toNat ++ (hdrSl.drop 3).drop dnBv.toNat
  let odiv' := 0#64 :: dnBv :: body'
  let fs4 := fs.take (cfg.nFacts * cfg.fstr) ++ (2#64 :: odiv') ++
    fs.drop (cfg.nFacts * cfg.fstr + (1 + cfg.ss))
  have hbody'Len : body'.length = cfg.maxLimbs := by
    rw [List.length_append, List.length_take_of_le hdnD, List.length_drop, hhdrDrop3,
      Nat.add_sub_of_le hdnLe]
  have hodiv'Len : odiv'.length = cfg.ss := by
    rw [List.length_cons, List.length_cons, hbody'Len, cfg.ssEq]
  have hconsLen : (2#64 :: odiv').length = 1 + cfg.ss := by
    rw [List.length_cons, hodiv'Len, Nat.add_comm]
  have hm4Re : (array64 facts fs4 ⋆ array64 dSlot dXs ⋆ R) m4 := by
    change (array64 (pDst + 1#64 * 8#64 + 2#64 * 8#64) body' ⋆
      array64 (dSlot + 2#64 * 8#64) (dXs.drop 2) ⋆ _) m4 at hm4
    rw [h24, h16] at hm4
    rw [← array64_slice_in facts fs (2#64 :: odiv') (cfg.nFacts * cfg.fstr) (1 + cfg.ss)
      hhdrBnd hconsLen, ← hdstAddr, hsplit3 body', sbnSlot_split2 dSlot dXs hd2]
    dsimp only [Fpre, pDst] at hm4 ⊢; fperm hm4
  have hdnBvEq : dnBv = BitVec.ofNat 64 dnBv.toNat := (bv64_ofNat_toNat dnBv).symm
  obtain ⟨hodivWf0, hodivDec0⟩ := sbnSlotWf_of_trimmed_copy 0#64 (dXs.drop 2) (hdrSl.drop 3)
    cfg.maxLimbs dnBv.toNat cfg.mlLe hdnLe hdnD (hhdrDrop3.symm ▸ Nat.le_refl _)
    (Or.inl rfl) (fun _ => rfl) (hdnEq ▸ hdTrim)
  have hodivWf : sbnSlotWf odiv' 0 cfg.maxLimbs := by
    dsimp only [odiv', body']; rwa [← hdnBvEq] at hodivWf0
  have hodivDec : decodeSbnAt odiv' 0 = decodeSbnAt dXs 0 := by
    have h1 : decodeSbnAt odiv' 0 = Int.ofNat (limbsVal ((dXs.drop 2).take dnBv.toNat)) := by
      dsimp only [odiv', body']; rw [← hdnBvEq] at hodivDec0; simpa using hodivDec0
    rw [h1, hdnEq, ← hdDecEq]
  obtain ⟨hfs4Len, hfs4Kind, hfs4Slot0, hfs4Div⟩ := sbnSlotWf_splice_cons fs odiv' 2#64
    (cfg.nFacts * cfg.fstr) cfg.maxLimbs cfg.ss cfg.ssEq hhdrBnd hodiv'Len hodivWf
  rw [hodivDec] at hfs4Div
  have hfs4Pres := bnFact_splice_preserves_lt fs (2#64 :: odiv') cfg.nVars cfg.maxLimbs
    cfg.ss cfg.fstr cfg.nFacts (cfg.nFacts * cfg.fstr) (1 + cfg.ss) cfg.ssEq cfg.fstrEq hhdrBnd
    hconsLen (Nat.le_refl _) hfWfAll
  exact hCont fs4 m4 (hfs4Len.trans hfsLen) hdstEq hdPos hfs4Pres hfs4Kind hfs4Slot0 hfs4Div hm4Re

/-! ## 3. `lia_dvdcomb_bn` Call, Divisibility Check, Loop Step & Finish Helpers -/

private theorem bn_mul_sbn_pair_call {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hMul : Γ.Has "bn_mul" bnMulSpec)
    {pA pB out : BitVec 64} {aXs bXs tXs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {maxLimbs cap : Nat} {na nb : BitVec 64} {k : BitVec 64 × PUnit → Expr Val Cont [i64]}
    (hmlLe : maxLimbs ≤ 64) (hcapEq : cap = 2 * maxLimbs + 2)
    (haWf : sbnSlotWf aXs 0 maxLimbs) (hbWf : sbnSlotWf bXs 0 maxLimbs)
    (htLen : tXs.length = cap + 2) (hna : na = aXs.getD 1 0#64) (hnb : nb = bXs.getD 1 0#64)
    (hm : (array64 pA aXs ⋆ array64 pB bXs ⋆ array64 out tXs ⋆ R) m)
    (hCont : ∀ (tXs' : List (BitVec 64)) (m' : Mem 64),
      tXs'.length = cap + 2 →
      limbLenNat (limbsVal ((aXs.drop 2).take (aXs.getD 1 0#64).toNat) *
        limbsVal ((bXs.drop 2).take (bXs.getD 1 0#64).toNat)) ≤ cap + 2 →
      limbsVal (tXs'.take (limbLenNat (limbsVal ((aXs.drop 2).take (aXs.getD 1 0#64).toNat) *
        limbsVal ((bXs.drop 2).take (bXs.getD 1 0#64).toNat)))) =
        limbsVal ((aXs.drop 2).take (aXs.getD 1 0#64).toNat) *
          limbsVal ((bXs.drop 2).take (bXs.getD 1 0#64).toNat) →
      (array64 pA aXs ⋆ array64 pB bXs ⋆ array64 out tXs' ⋆ R) m' →
      wp Γ Q X (k (BitVec.ofNat 64 (limbLenNat (limbsVal ((aXs.drop 2).take
        (aXs.getD 1 0#64).toNat) *
        limbsVal ((bXs.drop 2).take (bXs.getD 1 0#64).toNat))), ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "bn_mul"
      (Arg.var (pA + 2#64 * 8#64), Arg.var na, Arg.var (pB + 2#64 * 8#64), Arg.var nb,
       Arg.var out, ()) k) m := by
  have h16 : (2#64 : BitVec 64) * 8#64 = 16#64 := rfl
  have ha2 := sbnSlotWf_ge2 haWf; have hb2 := sbnSlotWf_ge2 hbWf
  have haLe : (aXs.getD 1 0#64).toNat ≤ maxLimbs := Nat.zero_add 1 ▸ haWf.2.2.1
  have hbLe : (bXs.getD 1 0#64).toNat ≤ maxLimbs := Nat.zero_add 1 ▸ hbWf.2.2.1
  have hsumMl : (aXs.getD 1 0#64).toNat + (bXs.getD 1 0#64).toNat ≤ 2 * maxLimbs :=
    Nat.two_mul maxLimbs ▸ Nat.add_le_add haLe hbLe
  have hsumT : (aXs.getD 1 0#64).toNat + (bXs.getD 1 0#64).toNat ≤ tXs.length :=
    htLen.symm ▸ hcapEq.symm ▸
      Nat.le_trans hsumMl (Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_add_right _ 2))
  have hmSplit : (array64 (pA + 2#64 * 8#64) (aXs.drop 2) ⋆
      array64 (pB + 2#64 * 8#64) (bXs.drop 2) ⋆ array64 out tXs ⋆
      (array64 pA (aXs.take 2) ⋆ array64 pB (bXs.take 2) ⋆ R)) m := by
    rw [sbnSlot_split2 pA aXs ha2, sbnSlot_split2 pB bXs hb2] at hm
    rw [h16]; fperm hm
  clear hm; refine call_step hMul ?_
  dsimp only [vals, Tup.map, arg_val_var, bnMulSpec]; rw [hna, hnb]
  refine ⟨aXs.drop 2, bXs.drop 2, tXs, _, sbnSlotWf_len_le_drop2 haWf, sbnSlotWf_len_le_drop2 hbWf,
    hsumT, Nat.lt_of_le_of_lt (Nat.le_trans hsumMl (Nat.mul_le_mul_left 2 hmlLe)) (by decide),
    hmSplit, ?_⟩
  intro tXs' m' ht' hlnLe hprod hm'
  have hmRe : (array64 pA aXs ⋆ array64 pB bXs ⋆ array64 out tXs' ⋆ R) m' := by
    rw [h16] at hm'; rw [sbnSlot_split2 pA aXs ha2, sbnSlot_split2 pB bXs hb2]; fperm hm'
  exact hCont tXs' m' (ht'.trans htLen) (htLen ▸ hlnLe) hprod hmRe

private theorem lia_dvdcomb_bn_check_dvd {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCmp : Γ.Has "bn_cmp" bnCmpSpec) (hMul : Γ.Has "bn_mul" bnMulSpec)
    {facts tmp0 tmp1 dSlot wSlot qSlot : BitVec 64}
    {fs t0 t1 dXs wXs qXs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (cfg : BnStepCfg) {fid : Nat} {fbaseBv dnBv : BitVec 64} {Jchk : Cont []}
    (hfbaseEq : fbaseBv.toNat = fid * cfg.fstr)
    (hfbaseBnd : fid * cfg.fstr + cfg.fstr ≤ fs.length)
    (ht0Len : t0.length = cfg.cap + 2) (ht1Len : t1.length = cfg.cap + 2)
    (hdWf : sbnSlotWf dXs 0 cfg.maxLimbs) (hd0 : dXs.getD 0 0#64 = 0#64)
    (hdnEq : dnBv = dXs.getD 1 0#64)
    (hwWf : sbnSlotWf wXs 0 cfg.maxLimbs) (hqWf : sbnSlotWf qXs 0 cfg.maxLimbs)
    (hfWf : bnFactSlotsWf fs cfg.nVars cfg.maxLimbs cfg.ss cfg.fstr fid)
    (hm : (array64 facts fs ⋆ array64 tmp0 t0 ⋆ array64 tmp1 t1 ⋆
      array64 dSlot dXs ⋆ array64 wSlot wXs ⋆ array64 qSlot qXs ⋆ R) m)
    (hFail : ∀ (t0' t1' : List (BitVec 64)) (m' : Mem 64),
      t0'.length = cfg.cap + 2 → t1'.length = cfg.cap + 2 →
      (array64 facts fs ⋆ array64 tmp0 t0' ⋆ array64 tmp1 t1' ⋆
        array64 dSlot dXs ⋆ array64 wSlot wXs ⋆ array64 qSlot qXs ⋆ R) m' → Q (0#64, ()) m')
    (hNext : ∀ (t0' t1' : List (BitVec 64)) (m' : Mem 64),
      t0'.length = cfg.cap + 2 → t1'.length = cfg.cap + 2 →
      (array64 facts fs ⋆ array64 tmp0 t0' ⋆ array64 tmp1 t1' ⋆
        array64 dSlot dXs ⋆ array64 wSlot wXs ⋆ array64 qSlot qXs ⋆ R) m' →
      decodeSbnAt dXs 0 ∣ decodeSbnAt wXs 0 * decodeSbnAt fs (fid * cfg.fstr + 1) → Jchk () m') :
    wp Γ Q X (dvdCheckE facts tmp0 tmp1 dSlot wSlot qSlot fbaseBv dnBv Jchk) m := by
  let fdOff := fid * cfg.fstr + 1
  have hfdBnd : fdOff + cfg.ss ≤ fs.length :=
    Nat.le_trans (Nat.add_assoc _ 1 cfg.ss ▸ Nat.add_le_add_left (cfg_1_add_ss_le_fstr cfg) _)
      hfbaseBnd
  have hfWf0 : sbnSlotWf fs fdOff cfg.maxLimbs := by
    have h := hfWf 0 (Nat.lt_of_lt_of_le (by decide : 0 < 2) (Nat.le_add_left 2 cfg.nVars))
    rwa [Nat.zero_mul, Nat.add_zero] at h
  let fdSl := (fs.drop fdOff).take cfg.ss
  have hfdSlWf : sbnSlotWf fdSl 0 cfg.maxLimbs :=
    sbnSlotWf_slice_of fs fdOff cfg.maxLimbs cfg.ss cfg.ssEq hfdBnd hfWf0
  have hfdAddr : facts + fbaseBv * 8#64 + 1#64 * 8#64 = facts + BitVec.ofNat 64 (8 * fdOff) :=
    ptr_off_add2_eq facts fbaseBv 1#64 (fid * cfg.fstr) 1 hfbaseEq rfl
  have hsliceFd := array64_slice_out facts fs fdOff cfg.ss hfdBnd
  let pFd := facts + fbaseBv * 8#64 + 1#64 * 8#64
  let Rf : Mem 64 → Prop := array64 facts (fs.take fdOff) ⋆
    array64 (facts + BitVec.ofNat 64 (8 * (fdOff + cfg.ss))) (fs.drop (fdOff + cfg.ss)) ⋆ R
  have hmFd : (array64 pFd fdSl ⋆ (array64 tmp0 t0 ⋆ array64 tmp1 t1 ⋆
      array64 dSlot dXs ⋆ array64 wSlot wXs ⋆ array64 qSlot qXs ⋆ Rf)) m := by
    dsimp only [pFd, Rf]; rw [hfdAddr]; rw [hsliceFd] at hm; fperm hm
  have hRejoin : ∀ (t0' t1' : List (BitVec 64)) (m' : Mem 64),
      (array64 pFd fdSl ⋆ array64 tmp0 t0' ⋆ array64 tmp1 t1' ⋆ array64 dSlot dXs ⋆
        array64 wSlot wXs ⋆ array64 qSlot qXs ⋆ Rf) m' →
      (array64 facts fs ⋆ array64 tmp0 t0' ⋆ array64 tmp1 t1' ⋆ array64 dSlot dXs ⋆
        array64 wSlot wXs ⋆ array64 qSlot qXs ⋆ R) m' := fun t0' t1' m' hm' => by
    dsimp only [pFd, Rf] at hm'; rw [hfdAddr] at hm'; rw [hsliceFd]; fperm hm'
  have hFail0 := hFail t0 t1 m ht0Len ht1Len hm
  have hfd2 := sbnSlotWf_ge2 hfdSlWf; have hq2 := sbnSlotWf_ge2 hqWf; have hw2 := sbnSlotWf_ge2 hwWf
  have hmMul0 : (array64 wSlot wXs ⋆ array64 pFd fdSl ⋆ array64 tmp0 t0 ⋆
      (array64 tmp1 t1 ⋆ array64 dSlot dXs ⋆ array64 qSlot qXs ⋆ Rf)) m := by fperm hmFd
  have hmQ := sep_chk_pull_q hmMul0
  have hmW := sep3_1 hmMul0
  clear hm; dsimp only [dvdCheckE, dvdCheckInnerE]
  refine wp_ePtrAdd <| wp_ePtrAdd <|
    wp_eLoad_imm 0 (lt0_of_ge2 hfd2) hmFd <| wp_jnz_ne (fun _ => hFail0) fun hfd0Eq =>
    wp_eLoad_imm 1 (lt1_of_ge2 hfd2) hmFd <| wp_jnz_eq (fun _ => hFail0) fun _ =>
    wp_eLoad_imm 0 (lt0_of_ge2 hq2) hmQ <| wp_jnz_ne (fun _ => hFail0) fun _ =>
    wp_ePtrAdd <| wp_eLoad_imm 1 (lt1_of_ge2 hw2) hmW <|
    wp_ePtrAdd <| wp_eLoad_imm 1 (lt1_of_ge2 hfd2) hmFd ?_
  refine bn_mul_sbn_pair_call hMul cfg.mlLe cfg.capEq hwWf hfdSlWf ht0Len rfl rfl hmMul0 ?_
  intro t0' m1 ht0' hlnLe hprod0 hm1
  refine wp_ePtrAdd <| wp_eLoad_imm 1 (lt1_of_ge2 hq2) (sep_chk_pull_q hm1) <| wp_ePtrAdd ?_
  refine bn_mul_sbn_pair_call hMul (m := m1) cfg.mlLe cfg.capEq hqWf hdWf ht1Len rfl hdnEq
    (by fperm hm1) ?_
  intro t1' m2 ht1' hrnLe hprod1 hm2
  let prod0 := limbsVal ((wXs.drop 2).take (wXs.getD 1 0#64).toNat) *
    limbsVal ((fdSl.drop 2).take (fdSl.getD 1 0#64).toNat)
  let prod1 := limbsVal ((qXs.drop 2).take (qXs.getD 1 0#64).toNat) *
    limbsVal ((dXs.drop 2).take (dXs.getD 1 0#64).toNat)
  have hlnNat := bv64_toNat_of_le_cap2 cfg.capLe hlnLe
  have hrnNat := bv64_toNat_of_le_cap2 cfg.capLe hrnLe
  refine call_step hCmp ?_
  dsimp only [vals, Tup.map, arg_val_var, bnCmpSpec]
  refine ⟨t0', t1', array64 pFd fdSl ⋆ array64 dSlot dXs ⋆ array64 wSlot wXs ⋆
    array64 qSlot qXs ⋆ Rf, hlnNat.symm ▸ ht0'.symm ▸ hlnLe, hrnNat.symm ▸ ht1'.symm ▸ hrnLe,
    by fperm hm2, ?_⟩
  have hm2Re := hRejoin t0' t1' m2 (by fperm hm2)
  refine wp_step_sext32_64 <| wp_jnz_ne (fun _ => hFail t0' t1' m2 ht0' ht1' hm2Re) fun hcmp0 => ?_
  have heqProd : prod0 = prod1 := by
    have h1 := cmpResult64_eq0 _ _ hcmp0
    rw [hlnNat, hrnNat, hprod0, hprod1] at h1; exact h1
  have hdvdSl := dvd_of_mul_mag_eq wXs qXs dXs fdSl hd0 hfd0Eq heqProd
  rw [decodeSbnAt_slice fs fdOff cfg.maxLimbs cfg.ss cfg.ssEq hfdBnd hfWf0.2.2.1] at hdvdSl
  exact hNext t0' t1' m2 ht0' ht1' hm2Re hdvdSl

private theorem lia_dvdcomb_bn_finish_tail {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "bn_copy" bnCopySpec) (hFin : Γ.Has "sbn_finish" sbnFinishSpec)
    (hFinMod : Γ.Has "sbn_finish_mod" sbnFinishModSpec)
    {cert mPtr facts acc tmp0 tmp1 dSlot : BitVec 64}
    {cs msJ fs asJ t0J t1J dXs : List (BitVec 64)} {R : Mem 64 → Prop} {mJ : Mem 64}
    (cfg : BnStepCfg) {dnBv rflag : BitVec 64}
    (hmsJLen : msJ.length = 16) (hfsLen : fs.length = cfg.maxFacts * cfg.fstr)
    (hasJLen : asJ.length = (cfg.nVars + 1) * cfg.astr) (ht0JLen : t0J.length = cfg.cap + 2)
    (ht1JLen : t1J.length = cfg.cap + 2) (hdLen : dXs.length = cfg.cap + 2)
    (hdWf : sbnSlotWf dXs 0 cfg.maxLimbs) (hd0 : dXs.getD 0 0#64 = 0#64)
    (hd1Ne : dXs.getD 1 0#64 ≠ 0#64) (hdnEq : dnBv = dXs.getD 1 0#64)
    (hfWfAll : ∀ i, i < cfg.nFacts → bnFactSlotsWf fs cfg.nVars cfg.maxLimbs cfg.ss cfg.fstr i)
    (hAccWfJ : ∀ u, u < cfg.nVars + 1 → accBnWf asJ (u * cfg.astr) cfg.cap)
    (hInv : ∀ ctx,
      (∀ idx, idx < cfg.nFacts → (decodeBnFact fs cfg.nVars cfg.ss cfg.fstr idx).holds ctx) →
      decodeSbnAt dXs 0 ∣ accBnEval ctx asJ cfg.nVars cfg.cap cfg.astr)
    (hmJ : (array64 cert cs ⋆ array64 mPtr msJ ⋆ array64 facts fs ⋆ array64 acc asJ ⋆
      array64 tmp0 t0J ⋆ array64 tmp1 t1J ⋆ array64 dSlot dXs ⋆ R) mJ)
    (hFail : ∀ (fs' t0' t1' : List (BitVec 64)) (m' : Mem 64),
      fs'.length = fs.length → t0'.length = cfg.cap + 2 → t1'.length = cfg.cap + 2 →
      (array64 cert cs ⋆ array64 mPtr msJ ⋆ array64 facts fs' ⋆ array64 acc asJ ⋆
        array64 tmp0 t0' ⋆ array64 tmp1 t1' ⋆ array64 dSlot dXs ⋆ R) m' → Q (0#64, ()) m')
    (hOk : ∀ (ms' fs' t0' t1' : List (BitVec 64)) (m' : Mem 64),
      ms'.length = 16 → fs'.length = fs.length →
      t0'.length = cfg.cap + 2 → t1'.length = cfg.cap + 2 →
      (array64 cert cs ⋆ array64 mPtr ms' ⋆ array64 facts fs' ⋆ array64 acc asJ ⋆
        array64 tmp0 t0' ⋆ array64 tmp1 t1' ⋆ array64 dSlot dXs ⋆ R) m' →
      ms' = msJ.set 1 (cfg.nfBv + 1#64) →
      (∀ i, i < cfg.nFacts →
        decodeBnFact fs' cfg.nVars cfg.ss cfg.fstr i =
          decodeBnFact fs cfg.nVars cfg.ss cfg.fstr i) →
      (∀ i, i < cfg.nFacts + 1 → bnFactSlotsWf fs' cfg.nVars cfg.maxLimbs cfg.ss cfg.fstr i) →
      (∀ ctx,
        (∀ i, i < cfg.nFacts → (decodeBnFact fs cfg.nVars cfg.ss cfg.fstr i).holds ctx) →
        (decodeBnFact fs' cfg.nVars cfg.ss cfg.fstr cfg.nFacts).holds ctx) → Q (1#64, ()) m') :
    wp Γ Q X
      (eOp (.mul i64) (Arg.var cfg.nfBv) (Arg.var cfg.fstrBv) fun dst =>
      eStore facts (Arg.var dst) (Arg.imm 2)
      (ePtrAdd facts (Arg.var dst) fun pd => ePtrAdd pd (Arg.imm 1) fun odiv =>
      eStore odiv (Arg.imm 0) (Arg.imm 0)
      (eStore odiv (Arg.imm 1) (Arg.var dnBv)
      (ePtrAdd odiv (Arg.imm 2) fun od2 => ePtrAdd dSlot (Arg.imm 2) fun ds2 =>
      Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
        (Arg.var od2, Arg.var ds2, Arg.var dnBv, ()) fun _ =>
      Expr.group (sig := [[i64]])
        (fun Js => Blocks.cons (fun ps =>
          eCmp .ult (Arg.var ps.fst) (Arg.var cfg.nslotsBv) fun c =>
          Expr.jnz (Arg.var c)
            (factSlotAddrE facts dst ps.fst cfg.ssBv fun pOslot =>
              Expr.group (sig := [[i64]])
                (fun _ => Blocks.cons (fun pOk =>
                  eCmp .eq (Arg.var pOk.fst) (Arg.imm 0) fun ok0 =>
                  Expr.jnz (Arg.var ok0) eRet0
                    (eOp (.add i64) (Arg.var ps.fst) (Arg.imm 1) fun s1 =>
                      Expr.jump Js.fst (Arg.var s1, ()))) Blocks.nil)
                fun Jok =>
                  eCmp .ne (Arg.var rflag) (Arg.imm 0) fun rf =>
                  Expr.jnz (Arg.var rf)
                    (accSlotAddrE acc ps.fst cfg.astrBv fun pAcc =>
                      Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
                        "sbn_finish_mod"
                        (Arg.var pAcc, Arg.var dSlot, Arg.var pOslot, Arg.var tmp0, Arg.var tmp1,
                         Arg.var cfg.capBv, ()) fun r => Expr.jump Jok.fst (Arg.var r.fst, ()))
                    (accSlotAddrE acc ps.fst cfg.astrBv fun pAcc =>
                      Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "sbn_finish"
                        (Arg.var pAcc, Arg.var pOslot, Arg.var tmp0, Arg.var cfg.capBv,
                         Arg.var cfg.mlBv, ()) fun r => Expr.jump Jok.fst (Arg.var r.fst, ())))
            (metaWriteNf1Ret1E mPtr cfg.nfBv)) Blocks.nil)
        fun Js => Expr.jump Js.fst (Arg.imm 0, ()))))) mJ := by
  refine wp_write_dvd_hdr hCopy cfg hfsLen hdWf hd0 hd1Ne hdnEq hfWfAll
    (R := array64 cert cs ⋆ array64 mPtr msJ ⋆ array64 acc asJ ⋆ array64 tmp0 t0J ⋆
      array64 tmp1 t1J ⋆ R) (by fperm hmJ) ?_
  intro fs4 m4 hfs4Len hdstEq hdPos hfs4Pres hfs4Kind hfs4Slot0 hfs4Div hm4
  let valFn : Nat → Int := fun u =>
    if rflag ≠ 0#64 then (accBnVal asJ (u * cfg.astr) cfg.cap).emod (decodeSbnAt dXs 0)
    else accBnVal asJ (u * cfg.astr) cfg.cap
  refine bn_finish_s_loop
    (cert := cert) (mPtr := mPtr) (facts := facts) (acc := acc) (tmp0 := tmp0) (tmp1 := tmp1)
    (cs := cs) (msJ := msJ) (fs := fs4) (fs0 := fs) (asJ := asJ) (t0J := t0J) (t1J := t1J)
    (m4 := m4) cfg (kW := 2#64) valFn (R := array64 dSlot dXs ⋆ R)
    hmsJLen hfs4Len hfsLen ht0JLen ht1JLen hfs4Pres hfs4Kind hfs4Slot0 (by fperm hm4) ?_ ?_
  · intro Js s fsF t0F t1F mF hsLt hfsFLen ht0FLen ht1FLen hfoBnd hmF hStepNext
    have hoAddr := bn_fact_slot_ptr_eq facts (cfg.nfBv * cfg.fstrBv) s cfg.ssBv cfg.nVars
      cfg.ss (cfg.nFacts * cfg.fstr) cfg.nvLe cfg.ssLe cfg.ssBvEq hdstEq hsLt
    refine gc_wp_join_tup _ _ (fun p mOk =>
      ∃ oSl' t01 t11 : List (BitVec 64), (p.fst = 0#64 ∨ p.fst = 1#64) ∧
        oSl'.length = cfg.ss ∧ t01.length = cfg.cap + 2 ∧ t11.length = cfg.cap + 2 ∧
        let oOff := cfg.nFacts * cfg.fstr + 1 + (1 + s.toNat) * cfg.ss
        (array64 cert cs ⋆ array64 mPtr msJ ⋆
          array64 facts (fsF.take oOff ++ oSl' ++ fsF.drop (oOff + cfg.ss)) ⋆
          array64 acc asJ ⋆ array64 tmp0 t01 ⋆ array64 tmp1 t11 ⋆
          array64 dSlot dXs ⋆ R) mOk ∧
        (p.fst = 1#64 → sbnSlotWf oSl' 0 cfg.maxLimbs ∧ decodeSbnAt oSl' 0 = valFn s.toNat))
      ?_ ?_
    · rintro p mOk ⟨oSl', t01, t11, hok01, ho'L, ht01, ht11, hmOk, hOkPost⟩
      let oOff := cfg.nFacts * cfg.fstr + 1 + (1 + s.toNat) * cfg.ss
      refine wp_eq0_jnz hok01 (fun _ => hFail _ t01 t11 mOk
        ((list_splice_length fsF oSl' oOff cfg.ss hfoBnd ho'L).trans hfsFLen) ht01 ht11 hmOk)
        fun hok1 => ?_
      obtain ⟨hwf', hval'⟩ := hOkPost hok1
      refine wp_step_add_i64 ?_
      exact hStepNext oSl' t01 t11 mOk ho'L ht01 ht11 (by rw [← sep_assoc]; exact hmOk) hwf' hval'
    · intro Jok hJok
      refine wp_jnz_ne (fun hrfNe => ?_) (fun hrfEq => ?_)
      · have hsaBnd : s.toNat * cfg.astr + cfg.astr ≤ asJ.length :=
          hasJLen.symm ▸ mul_step_le hsLt
        have haccAddr := bn_acc_ptr_eq acc s cfg.astrBv cfg.nVars cfg.astr cfg.nvLe
          cfg.astrLe cfg.astrBvEq hsLt
        let accOff := s.toNat * cfg.astr
        let oOff := cfg.nFacts * cfg.fstr + 1 + (1 + s.toNat) * cfg.ss
        let accSl := (asJ.drop accOff).take cfg.astr
        let oSl := (fsF.drop oOff).take cfg.ss
        have haccSlLen : accSl.length = cfg.astr := take_drop_len hsaBnd
        have hoSlLen : oSl.length = cfg.ss := take_drop_len hfoBnd
        refine wp_step_mul_i64 <| wp_ePtrAdd <| call_step hFinMod ?_
        dsimp only [vals, Tup.map, arg_val_var, sbnFinishModSpec]
        have hmSplit := bn_slice_acc_fact (m := mF) (R := array64 cert cs ⋆
          array64 mPtr msJ ⋆ array64 dSlot dXs ⋆ array64 tmp0 t0F ⋆ array64 tmp1 t1F ⋆ R)
          hsaBnd hfoBnd haccAddr hoAddr (by fperm hmF)
        clear hmF
        have hAccSlWf : accBnWf accSl 0 cfg.capBv.toNat :=
          cfg.capBvEq.symm ▸ accBnWf_slice_of asJ accOff cfg.cap cfg.astr cfg.astrEq hsaBnd
            (hAccWfJ s.toNat hsLt)
        refine ⟨accSl, dXs, oSl, t0F, t1F, cfg.maxLimbs, _, cfg.mlPos, cfg.mlLe,
          cfg.capBvEq.trans cfg.capEq, hAccSlWf, hdWf,
          hoSlLen.symm ▸ cfg.ssEq ▸ Nat.le_refl _,
          cfg.capBvEq.symm ▸ ht0FLen.symm ▸ Nat.le_refl _,
          cfg.capBvEq.symm ▸ ht1FLen.symm ▸ Nat.le_refl _,
          haccSlLen.symm ▸ Nat.lt_of_le_of_lt cfg.astrLe (by decide),
          hdLen.symm ▸ cfg_cap2_lt58 cfg,
          hoSlLen.symm ▸ Nat.lt_of_le_of_lt cfg.ssLe (by decide),
          ht0FLen.symm ▸ cfg_cap2_lt58 cfg, ht1FLen.symm ▸ cfg_cap2_lt58 cfg,
          fperm!% hmSplit, ?_⟩
        intro ret oSl' t0' t1' m' hret ho'L ht0' ht1' hm' hok
        have ho'L' : oSl'.length = cfg.ss := ho'L.trans hoSlLen
        have hmRe := bn_splice_fact_rejoin_acc (m := m') (fSl' := oSl')
          (R := array64 cert cs ⋆ array64 mPtr msJ ⋆ array64 dSlot dXs ⋆
            array64 tmp0 t0' ⋆ array64 tmp1 t1' ⋆ R)
          hsaBnd hfoBnd ho'L' haccAddr hoAddr (by fperm hm')
        clear hm'
        refine hJok (ret, ()) m' ⟨oSl', t0', t1', hret, ho'L', ht0'.trans ht0FLen,
          ht1'.trans ht1FLen, by fperm hmRe, fun h1 => ?_⟩
        obtain ⟨_, hwf', hval'⟩ := hok h1
        rw [cfg.capBvEq, accBnVal_slice asJ accOff cfg.cap cfg.astr cfg.astrEq hsaBnd
          (hAccWfJ s.toNat hsLt)] at hval'
        have hrfNe' : rflag ≠ 0#64 := hrfNe
        exact ⟨hwf', by
          dsimp only [valFn]; rw [ite_eq_left_of_eq_true _ _ (eq_true hrfNe')]; exact hval'⟩
      · refine sbn_finish_slot_call hFin (facts := facts) (acc := acc) (tmp0 := tmp0)
          cfg (mF := mF) (oOff := cfg.nFacts * cfg.fstr + 1 + (1 + s.toNat) * cfg.ss)
          (R := array64 cert cs ⋆ array64 mPtr msJ ⋆ array64 tmp1 t1F ⋆ array64 dSlot dXs ⋆ R)
          hasJLen ht0FLen hfoBnd hsLt hoAddr (hAccWfJ s.toNat hsLt) (by fperm hmF) ?_
        intro ret oSl' t0' m' hret ho'L ht0' hm' hok
        refine hJok (ret, ()) m' ⟨oSl', t0', t1F, hret, ho'L, ht0', ht1FLen, by fperm hm',
          fun h1 => ?_⟩
        obtain ⟨hwf', hval'⟩ := hok h1
        have hrfEq' : rflag = 0#64 := hrfEq
        exact ⟨hwf', by
          dsimp only [valFn]; rw [ite_eq_right_of_eq_false _ _ (eq_false (not_not_intro hrfEq'))]
          exact hval'⟩
  · intro ms' fsF t0F t1F m' hms' hfsF ht0F ht1F hm' hmsEq hFPres hFWf hFk hFdiv hFvals
    have hValMatch : ∀ u, u < cfg.nVars + 1 →
        decodeSbnAt fsF (cfg.nFacts * cfg.fstr + 1 + (1 + u) * cfg.ss) =
          if decide (rflag ≠ 0#64) = true then
            (accBnVal asJ (u * cfg.astr) cfg.cap).emod (decodeSbnAt dXs 0)
          else accBnVal asJ (u * cfg.astr) cfg.cap := fun u hu => by
      rw [hFvals u hu]; dsimp only [valFn]
      by_cases hrf : rflag = 0#64
      · fsimp [rflagFalseSimp, hrf]
      · fsimp [rflagTrueSimp, hrf]
    refine hOk ms' fsF t0F t1F m' hms' hfsF ht0F ht1F (by rw [sep_assoc]; exact hm')
      hmsEq hFPres hFWf
      fun ctx hAll =>
        (GrindScalarCoeff.bigNum cfg.nVars cfg.maxFacts 0 cfg.maxLimbs cfg.ss cfg.fstr
          cfg.cap cfg.astr).dvdcomb_rule_holds ctx asJ fsF cfg.nFacts (decodeSbnAt dXs 0)
          (decide (rflag ≠ 0#64)) hdPos
          (by unfold GrindScalarCoeff.bigNum decodeBnFact; dsimp only; rw [hFk]; rfl)
          (by unfold GrindScalarCoeff.bigNum decodeBnFact; dsimp only; rw [hFdiv, hfs4Div])
          (by
            unfold GrindScalarCoeff.bigNum decodeBnFact; dsimp only
            rw [← Nat.one_mul cfg.ss]; exact hValMatch 0 (Nat.zero_lt_succ _))
          (fun v hv => by
            have hv' : v < cfg.nVars := hv
            unfold GrindScalarCoeff.bigNum decodeBnFact; dsimp only
            fsimp [coeffRangeSimp, hv']
            rw [← (Nat.add_comm 1 (v + 1)).trans (Nat.add_comm v 2)]
            exact hValMatch (v + 1) (Nat.succ_lt_succ hv'))
          (hInv ctx hAll)

private theorem lia_dvdcomb_bn_j_step {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCmp : Γ.Has "bn_cmp" bnCmpSpec) (hMul : Γ.Has "bn_mul" bnMulSpec)
    (hRead : Γ.Has "sbn_read" sbnReadSpec) (hMulAcc : Γ.Has "sbn_mul_acc" sbnMulAccSpec)
    {cert cwords mPtr facts acc tmp0 tmp1 dSlot wSlot qSlot : BitVec 64}
    {cs ms ms2 fs asJ t0J t1J dXs wXs' qJ : List (BitVec 64)} {R : Mem 64 → Prop} {m2 : Mem 64}
    (cfg : BnStepCfg) {off0 : Nat} {Jj : Cont [i64]} {j fid dnBv : BitVec 64}
    (hcw : cwords.toNat = cs.length) (hcsLt : cs.length < 2 ^ 58)
    (hidLt : fid.toNat < cfg.nFacts) (hms2L : ms2.length = 16)
    (hfsLen : fs.length = cfg.maxFacts * cfg.fstr) (hasJL : asJ.length = (cfg.nVars + 1) * cfg.astr)
    (ht0JL : t0J.length = cfg.cap + 2) (ht1JL : t1J.length = cfg.cap + 2)
    (hw'L : wXs'.length = cfg.cap + 2) (hqJL : qJ.length = cfg.cap + 2)
    (hms2P : ∀ idx, idx < 16 → idx ≠ 10 → ms2.getD idx 0#64 = ms.getD idx 0#64)
    (hoff2G : off0 ≤ (ms2.getD 10 0#64).toNat) (hoff2L : (ms2.getD 10 0#64).toNat ≤ cs.length)
    (hdWf : sbnSlotWf dXs 0 cfg.maxLimbs) (hd0 : dXs.getD 0 0#64 = 0#64)
    (hdnEq : dnBv = dXs.getD 1 0#64) (hwWf' : sbnSlotWf wXs' 0 cfg.maxLimbs)
    (hfWfAll : ∀ i, i < cfg.nFacts → bnFactSlotsWf fs cfg.nVars cfg.maxLimbs cfg.ss cfg.fstr i)
    (hAccWfJ : ∀ u, u < cfg.nVars + 1 → accBnWf asJ (u * cfg.astr) cfg.cap)
    (hInvJ : ∀ ctx,
      (∀ idx, idx < cfg.nFacts → (decodeBnFact fs cfg.nVars cfg.ss cfg.fstr idx).holds ctx) →
      decodeSbnAt dXs 0 ∣ accBnEval ctx asJ cfg.nVars cfg.cap cfg.astr)
    (hm2 : (array64 cert cs ⋆ array64 mPtr ms2 ⋆ array64 facts fs ⋆ array64 acc asJ ⋆
      array64 tmp0 t0J ⋆ array64 tmp1 t1J ⋆ array64 dSlot dXs ⋆ array64 wSlot wXs' ⋆
      array64 qSlot qJ ⋆ R) m2)
    (hFail : ∀ (ms' as' t0' t1' q' : List (BitVec 64)) (m' : Mem 64),
      ms'.length = 16 → as'.length = asJ.length → t0'.length = cfg.cap + 2 →
      t1'.length = cfg.cap + 2 → q'.length = cfg.cap + 2 →
      (array64 cert cs ⋆ array64 mPtr ms' ⋆ array64 facts fs ⋆ array64 acc as' ⋆
        array64 tmp0 t0' ⋆ array64 tmp1 t1' ⋆ array64 dSlot dXs ⋆ array64 wSlot wXs' ⋆
        array64 qSlot q' ⋆ R) m' → Q (0#64, ()) m')
    (hRec : ∀ (msN asN t0N t1N qN : List (BitVec 64)) (mN : Mem 64),
      msN.length = 16 → asN.length = asJ.length → t0N.length = cfg.cap + 2 →
      t1N.length = cfg.cap + 2 → qN.length = cfg.cap + 2 →
      (array64 cert cs ⋆ array64 mPtr msN ⋆ array64 facts fs ⋆ array64 acc asN ⋆
        array64 tmp0 t0N ⋆ array64 tmp1 t1N ⋆ array64 dSlot dXs ⋆ array64 wSlot wXs' ⋆
        array64 qSlot qN ⋆ R) mN →
      (∀ idx, idx < 16 → idx ≠ 10 → msN.getD idx 0#64 = ms.getD idx 0#64) →
      off0 ≤ (msN.getD 10 0#64).toNat → (msN.getD 10 0#64).toNat ≤ cs.length →
      (∀ u, u < cfg.nVars + 1 → accBnWf asN (u * cfg.astr) cfg.cap) →
      (∀ ctx,
        (∀ idx, idx < cfg.nFacts → (decodeBnFact fs cfg.nVars cfg.ss cfg.fstr idx).holds ctx) →
        decodeSbnAt dXs 0 ∣ accBnEval ctx asN cfg.nVars cfg.cap cfg.astr) →
      Jj (j + 1#64, ()) mN) :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "sbn_read"
        (Arg.var cert, Arg.var cwords, Arg.var mPtr, Arg.var qSlot, Arg.var cfg.mlBv, ()) fun rQ =>
      eCmp .eq (Arg.var rQ.fst) (Arg.imm 0) fun q0 =>
      Expr.jnz (Arg.var q0) eRet0
        (eOp (.mul i64) (Arg.var fid) (Arg.var cfg.fstrBv) fun fbase =>
        eLoad facts (Arg.var fbase) fun fkind =>
        Expr.group (sig := [[]])
          (fun _ => Blocks.cons (fun _ =>
            sbnMulAccLoopE facts acc wSlot tmp0 tmp1 fbase cfg
              (eOp (.add i64) (Arg.var j) (Arg.imm 1) fun j1 =>
                Expr.jump Jj (Arg.var j1, ()))) Blocks.nil)
          fun Jchk =>
            eCmp .eq (Arg.var fkind) (Arg.imm 2) fun c2 =>
            Expr.jnz (Arg.var c2)
              (dvdCheckE facts tmp0 tmp1 dSlot wSlot qSlot fbase dnBv Jchk.fst)
              (eCmp .ne (Arg.var fkind) (Arg.imm 1) fun c1 =>
                Expr.jnz (Arg.var c1) eRet0 (Expr.jump Jchk.fst ())))) m2 := by
  refine call_step hRead ?_
  dsimp only [vals, Tup.map, arg_val_var, sbnReadSpec]
  refine ⟨cs, ms2, qJ, array64 facts fs ⋆ array64 acc asJ ⋆ array64 tmp0 t0J ⋆
      array64 tmp1 t1J ⋆ array64 dSlot dXs ⋆ array64 wSlot wXs' ⋆ R,
    hcw, hcsLt, hms2L, hoff2L, cfg.mlBvEq.symm ▸ cfg.mlPos, cfg.mlBvEq.symm ▸ cfg.mlLe,
    cfg.mlBvEq.symm ▸ hqJL.symm ▸ cfg_ml2_le_cap2 cfg, hqJL.symm ▸ cfg_cap2_lt58 cfg,
    by fperm hm2, ?_⟩
  intro retQ ms3 qXs' m3 hretQ hms3Len hq'Len hm3 hReadQOk
  have hq'L : qXs'.length = cfg.cap + 2 := hq'Len.trans hqJL
  have hm3Re : (array64 cert cs ⋆ array64 mPtr ms3 ⋆ array64 facts fs ⋆ array64 acc asJ ⋆
      array64 tmp0 t0J ⋆ array64 tmp1 t1J ⋆ array64 dSlot dXs ⋆ array64 wSlot wXs' ⋆
      array64 qSlot qXs' ⋆ R) m3 := by clear hm2; fperm hm3
  refine wp_eq0_jnz hretQ
    (fun _ => hFail ms3 asJ t0J t1J qXs' m3 hms3Len rfl ht0JL ht1JL hq'L hm3Re)
    fun hretQ1 => ?_
  obtain ⟨hms3Pres, hoff3Gt, hoff3Le, hqWf'⟩ := hReadQOk hretQ1
  rw [cfg.mlBvEq] at hqWf'
  have hms3Pres0 : ∀ idx, idx < 16 → idx ≠ 10 → ms3.getD idx 0#64 = ms.getD idx 0#64 :=
    fun idx hi h10 => (hms3Pres idx hi h10).trans (hms2P idx hi h10)
  have hoff3Ge : off0 ≤ (ms3.getD 10 0#64).toNat :=
    Nat.le_of_lt (Nat.lt_of_le_of_lt hoff2G hoff3Gt)
  obtain ⟨hfbaseBnd, hfbaseLt, hfbaseEq, _, _, _⟩ := bn_fbase_facts cfg fs fid hfsLen hidLt
  have hfkindLt : fid.toNat * cfg.fstr < fs.length :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right
      (cfg.fstrEq ▸ Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right 1 _))) hfbaseBnd
  clear hm3 hm2
  refine wp_step_mul_i64 <| wp_eLoad_var_getD hfbaseEq hfkindLt (by fperm hm3Re) ?_
  refine gc_wp_join_tup _ _ (fun _ mChk =>
    ∃ t0C t1C : List (BitVec 64), t0C.length = cfg.cap + 2 ∧ t1C.length = cfg.cap + 2 ∧
      (array64 cert cs ⋆ array64 mPtr ms3 ⋆ array64 facts fs ⋆ array64 acc asJ ⋆
        array64 tmp0 t0C ⋆ array64 tmp1 t1C ⋆ array64 dSlot dXs ⋆ array64 wSlot wXs' ⋆
        array64 qSlot qXs' ⋆ R) mChk ∧
      (((decodeBnFact fs cfg.nVars cfg.ss cfg.fstr fid.toNat).kind = 2 ∧
          decodeSbnAt dXs 0 ∣ decodeSbnAt wXs' 0 *
            (decodeBnFact fs cfg.nVars cfg.ss cfg.fstr fid.toNat).div) ∨
       (decodeBnFact fs cfg.nVars cfg.ss cfg.fstr fid.toNat).kind = 1)) ?_ ?_
  · rintro _ mChk ⟨t0C, t1C, ht0C, ht1C, hmChk, hOkKind⟩
    refine sbn_mul_acc_loop hMulAcc cfg (fbaseBv := fid * cfg.fstrBv) (m := mChk)
      (R := array64 cert cs ⋆ array64 mPtr ms3 ⋆ array64 dSlot dXs ⋆ array64 qSlot qXs' ⋆ R)
      hasJL hfbaseEq hfbaseBnd hfbaseLt hw'L ht0C ht1C hwWf' (hfWfAll fid.toNat hidLt)
      hAccWfJ (by fperm hmChk)
      (fun as' t0' t1' m' hal' ht0' ht1' hm' =>
        hFail ms3 as' t0' t1' qXs' m' hms3Len hal' ht0' ht1' hq'L (sep_j_from_mulacc hm')) ?_
    intro asS t0S t1S mS hasSL ht0SL ht1SL hmS hAccWfS hSdone
    refine wp_step_add_i64 ?_
    refine hRec ms3 asS t0S t1S qXs' mS hms3Len hasSL ht0SL ht1SL hq'L
      (sep_j_from_mulacc hmS) hms3Pres0 hoff3Ge hoff3Le hAccWfS fun ctx hAll => ?_
    rw [accBnEval_add_mul_fact ctx asJ asS fs (decodeSbnAt wXs' 0) cfg.nVars cfg.ss cfg.fstr
      cfg.cap cfg.astr fid.toNat hSdone]
    exact dvdcomb_bn_step_holds ctx _ (decodeSbnAt wXs' 0) (decodeSbnAt dXs 0)
      (accBnEval ctx asJ cfg.nVars cfg.cap cfg.astr) (hAll fid.toNat hidLt) hOkKind
      (hInvJ ctx hAll)
  · intro Jchk hJchk
    refine wp_jnz_eq (fun hfk2 => ?_) fun _ =>
      wp_jnz_ne (fun _ => hFail ms3 asJ t0J t1J qXs' m3 hms3Len rfl ht0JL ht1JL hq'L hm3Re)
        fun hfk1 => hJchk () m3 ⟨t0J, t1J, ht0JL, ht1JL, hm3Re, Or.inr (congrArg BitVec.toNat hfk1)⟩
    refine lia_dvdcomb_bn_check_dvd hCmp hMul
      (facts := facts) (tmp0 := tmp0) (tmp1 := tmp1)
      (dSlot := dSlot) (wSlot := wSlot) (qSlot := qSlot)
      (fs := fs) (t0 := t0J) (t1 := t1J) (dXs := dXs) (wXs := wXs') (qXs := qXs')
      cfg (m := m3) (fbaseBv := fid * cfg.fstrBv) (dnBv := dnBv)
      (R := array64 cert cs ⋆ array64 mPtr ms3 ⋆ array64 acc asJ ⋆ R)
      hfbaseEq hfbaseBnd ht0JL ht1JL hdWf hd0 hdnEq hwWf' hqWf' (hfWfAll fid.toNat hidLt)
      (by fperm hm3Re)
      (fun t0' t1' m' ht0' ht1' hm' =>
        hFail ms3 asJ t0' t1' qXs' m' hms3Len rfl ht0' ht1' hq'L (sep_j_from_chk hm')) ?_
    intro t0' t1' m' ht0' ht1' hm' hdvd
    exact hJchk () m' ⟨t0', t1', ht0', ht1', sep_j_from_chk hm',
      Or.inl ⟨congrArg BitVec.toNat hfk2, hdvd⟩⟩

/-! ## 4. Main WP Soundness Theorem -/

/-- WP soundness of `lia_dvdcomb_bn(cert, cwords, meta, facts, acc, tmp)`. -/
public theorem lia_dvdcomb_bn_wp (Γ : Env)
    (hCopy : Γ.Has "bn_copy" bnCopySpec) (hCmp : Γ.Has "bn_cmp" bnCmpSpec)
    (hMul : Γ.Has "bn_mul" bnMulSpec) (hRead : Γ.Has "sbn_read" sbnReadSpec)
    (hMulAcc : Γ.Has "sbn_mul_acc" sbnMulAccSpec) (hFin : Γ.Has "sbn_finish" sbnFinishSpec)
    (hFinMod : Γ.Has "sbn_finish_mod" sbnFinishModSpec) :
    ∀ xs m Q X, liaStepBnAccSpec xs m Q X → Func.wp Γ lia_dvdcomb_bn_body xs m Q X := by
  rintro ⟨cert, cwords, mPtr, facts, acc, tmp, ⟨⟩⟩ m Q X
    ⟨cs, ms, fs, as, ts, R, hcw, hcsLt, hcfg, hnfLe, hoffLe, hfsLen, hasLen, htsLen,
      hfWfAll, hm, hQ⟩
  have hmsLen : ms.length = 16 := hcfg.1
  let off0 := (ms.getD 10 0#64).toNat
  have hFail0 : ∀ (ms' fs' as' ts' : List (BitVec 64)) (m' : Mem 64),
      ms'.length = 16 → fs'.length = fs.length → as'.length = as.length → ts'.length = ts.length →
      (array64 cert cs ⋆ array64 mPtr ms' ⋆ array64 facts fs' ⋆
        array64 acc as' ⋆ array64 tmp ts' ⋆ R) m' → Q (0#64, ()) m' :=
    fun ms' fs' as' ts' m' hml hfl hal htl hm' =>
      hQ 0#64 ms' fs' as' ts' m' (Or.inl rfl) hml hfl hal htl hm' (fun h => absurd h (by decide))
  dsimp only [Func.wp, lia_dvdcomb_bn_body]
  refine wp_load_meta8_guard hcfg (sep5_2 hm) (hFail0 ms fs as ts m hmsLen rfl rfl rfl hm) ?_
  intro cfg hnvC hnfC hmfC hmlC hssC hfstrC hcapC hastrC hnfG hnslotsG hnfLt
  rw [← hmfC, ← hfstrC] at hfsLen; rw [← hnvC, ← hastrC] at hasLen
  rw [← hcapC] at htsLen; rw [← hnvC, ← hnfC, ← hmlC, ← hssC, ← hfstrC] at hfWfAll
  obtain ⟨t0, t1, d0, w0, q0, t5, ht0L, ht1L, hd0L, hw0L, hq0L, ht5L, hmSplit⟩ :=
    bn_tmp_split6_ex (tmp := tmp) cfg (ts := ts)
      (R := array64 cert cs ⋆ array64 mPtr ms ⋆ array64 facts fs ⋆ array64 acc as ⋆ R)
      (m := m) htsLen (sep5_5 hm)
  let tstr := cfg.cap + 2
  let T5 : Mem 64 → Prop := array64 (tmp + BitVec.ofNat 64 (8 * (5 * tstr))) t5 ⋆ R
  let pT1 := tmp + (cfg.capBv + 2#64) * 8#64
  let pD := tmp + (2#64 * (cfg.capBv + 2#64)) * 8#64
  let pW := tmp + (3#64 * (cfg.capBv + 2#64)) * 8#64
  let pQ := tmp + (4#64 * (cfg.capBv + 2#64)) * 8#64
  have hJoin : ∀ (ms' fs' as' t0' t1' d' w' q' : List (BitVec 64)) (m' : Mem 64),
      t0'.length = tstr → t1'.length = tstr → d'.length = tstr →
      w'.length = tstr → q'.length = tstr →
      (array64 cert cs ⋆ array64 mPtr ms' ⋆ array64 facts fs' ⋆ array64 acc as' ⋆
        array64 tmp t0' ⋆ array64 pT1 t1' ⋆ array64 pD d' ⋆ array64 pW w' ⋆
        array64 pQ q' ⋆ T5) m' →
      ∃ ts' : List (BitVec 64), ts'.length = ts.length ∧
        (array64 cert cs ⋆ array64 mPtr ms' ⋆ array64 facts fs' ⋆
          array64 acc as' ⋆ array64 tmp ts' ⋆ R) m' :=
    fun ms' fs' as' t0' t1' d' w' q' m' ht0' ht1' hd' hw' hq' hm' => by
      obtain ⟨ts', hts', hm''⟩ := bn_tmp_rejoin_of_split6 (tmp := tmp) (m := m') cfg
        ht0' ht1' hd' hw' hq' ht5L
        (R := array64 cert cs ⋆ array64 mPtr ms' ⋆ array64 facts fs' ⋆ array64 acc as' ⋆ R)
        (by dsimp only [T5, pT1, pD, pW, pQ] at hm'; fperm hm')
      exact ⟨ts', hts'.trans htsLen.symm, by clear hm'; fperm hm''⟩
  have hFailT : ∀ (ms' fs' as' t0' t1' d' w' q' : List (BitVec 64)) (m' : Mem 64),
      ms'.length = 16 → fs'.length = fs.length → as'.length = as.length →
      t0'.length = tstr → t1'.length = tstr → d'.length = tstr →
      w'.length = tstr → q'.length = tstr →
      (array64 cert cs ⋆ array64 mPtr ms' ⋆ array64 facts fs' ⋆ array64 acc as' ⋆
        array64 tmp t0' ⋆ array64 pT1 t1' ⋆ array64 pD d' ⋆ array64 pW w' ⋆
        array64 pQ q' ⋆ T5) m' → Q (0#64, ()) m' :=
    fun ms' fs' as' t0' t1' d' w' q' m' hml' hfl' hal' ht0' ht1' hd' hw' hq' hm' =>
      Exists.elim (hJoin ms' fs' as' t0' t1' d' w' q' m' ht0' ht1' hd' hw' hq' hm')
        fun ts' h => hFail0 ms' fs' as' ts' m' hml' hfl' hal' h.1 h.2
  clear hm
  refine call_step hRead ?_
  dsimp only [vals, Tup.map, arg_val_var, sbnReadSpec]
  refine ⟨cs, ms, d0, array64 facts fs ⋆ array64 acc as ⋆ array64 tmp t0 ⋆
      array64 pT1 t1 ⋆ array64 pW w0 ⋆ array64 pQ q0 ⋆ T5,
    hcw, hcsLt, hmsLen, hoffLe, cfg.mlBvEq.symm ▸ cfg.mlPos, cfg.mlBvEq.symm ▸ cfg.mlLe,
    cfg.mlBvEq.symm ▸ hd0L.symm ▸ cfg_ml2_le_cap2 cfg, hd0L.symm ▸ cfg_cap2_lt58 cfg,
    by dsimp only [T5, tstr, pT1, pW, pQ]; fperm hmSplit, ?_⟩
  intro ret ms1 dXs m1 hret hms1Len hdLen hm1 hReadOk
  have hdLen' : dXs.length = tstr := hdLen.trans hd0L
  have hFailH : ∀ (ms' : List (BitVec 64)) (m' : Mem 64), ms'.length = 16 →
      (array64 cert cs ⋆ array64 mPtr ms' ⋆ array64 pD dXs ⋆
        (array64 facts fs ⋆ array64 acc as ⋆ array64 tmp t0 ⋆ array64 pT1 t1 ⋆
          array64 pW w0 ⋆ array64 pQ q0 ⋆ T5)) m' → Q (0#64, ()) m' :=
    fun ms' m' hml' hm' =>
      hFailT ms' fs as t0 t1 dXs w0 q0 m' hml' rfl rfl ht0L ht1L hdLen' hw0L hq0L (by fperm hm')
  refine wp_eq0_jnz hret (fun _ => hFailH ms1 m1 hms1Len hm1) fun hret1 => ?_
  obtain ⟨hms1Pres, hoff1Gt, hoff1Le, hdWf⟩ := hReadOk hret1
  rw [cfg.mlBvEq] at hdWf
  refine wp_read_dvd_hdr hcw hcsLt hms1Len hms1Pres hoff1Gt hoff1Le hdWf hnslotsG hm1 hFailH ?_
  intro ms2 rflag kBv m2 hms2Len hms2Pres hoff2Ge hoff2Le hd0 hd1Ne hm2
  refine accBn_zero_loop (acc := acc) (m := m2) cfg
    (R := array64 cert cs ⋆ array64 mPtr ms2 ⋆ array64 facts fs ⋆ array64 tmp t0 ⋆
      array64 pT1 t1 ⋆ array64 pD dXs ⋆ array64 pW w0 ⋆ array64 pQ q0 ⋆ T5)
    hasLen (by fperm hm2) ?_
  intro asZ mZ hasZLen hmZ hZAll
  have hEval0 : ∀ ctx, accBnEval ctx asZ cfg.nVars cfg.cap cfg.astr = 0 :=
    fun ctx => accBnEval_zero ctx asZ cfg.nVars cfg.cap cfg.astr (fun u hu => (hZAll u hu).2)
  refine bn_outer_j_loop hRead (cert := cert) (mPtr := mPtr) (facts := facts) (acc := acc)
    (tmp0 := tmp) (tmp1 := pT1) (wSlot := pW) (qSlot := pQ)
    (cs := cs) (ms := ms) (ms0 := ms2) (fs := fs) (as := asZ)
    (t0 := t0) (t1 := t1) (w0 := w0) (q0 := q0) (m := mZ) cfg (off0 := off0)
    (fun asX => ∀ ctx, (∀ idx, idx < cfg.nFacts →
      (decodeBnFact fs cfg.nVars cfg.ss cfg.fstr idx).holds ctx) →
      decodeSbnAt dXs 0 ∣ accBnEval ctx asX cfg.nVars cfg.cap cfg.astr)
    (R := array64 pD dXs ⋆ T5) hcw hcsLt (hasZLen.trans hasLen) hms2Len hms2Pres hoff2Ge hoff2Le
    ht0L ht1L hw0L hq0L (fun u hu => (hZAll u hu).1)
    (fun ctx _ => by rw [hEval0 ctx]; exact Int.dvd_zero _) (by fperm hmZ)
    (fun ms' as' t0' t1' w' q' m' hml' hal' ht0' ht1' hw' hq' hm' =>
      hFailT ms' fs as' t0' t1' dXs w' q' m' hml' rfl (hal'.trans hasZLen) ht0' ht1' hdLen'
        hw' hq' (sep_wqd_to_dwq hm')) ?_ ?_
  · intro Jj j fid ms2' asJ t0J t1J wXs' qJ m2' _ hidLt hms2L hasJL ht0JL ht1JL hw'L hqJL
      hm2' hms2P hoff2G hoff2L hwWf' hAccWfJ hInvJ hRec
    refine lia_dvdcomb_bn_j_step hCmp hMul hRead hMulAcc cfg (off0 := off0) (m2 := m2')
      (R := T5) hcw hcsLt hidLt hms2L hfsLen (hasJL.trans (hasZLen.trans hasLen)) ht0JL ht1JL
      hw'L hqJL hms2P hoff2G hoff2L hdWf hd0 rfl hwWf' hfWfAll hAccWfJ hInvJ
      (sep_wqd_to_dwq hm2') ?_ ?_
    · intro ms' as' t0' t1' q' m' hml' hal' ht0' ht1' hq' hm'
      exact hFailT ms' fs as' t0' t1' dXs wXs' q' m' hml' rfl
        (hal'.trans (hasJL.trans hasZLen)) ht0' ht1' hdLen' hw'L hq' hm'
    · intro msN asN t0N t1N qN mN hmlN halN ht0N ht1N hqN hmN hP hGe hLe hWfN hInvN
      exact hRec msN asN t0N t1N wXs' qN mN hmlN (halN.trans hasJL) ht0N ht1N hw'L hqN
        (sep_dwq_to_wqd hmN) hP hGe hLe hWfN hInvN
  · intro msJ asJ t0J t1J wJ qJ mJ hmsJLen hasJLen ht0J ht1J hwJ hqJ hmJ
      hmsJPres hoffJGe hoffJLe hAccWfJ hInvJ
    refine lia_dvdcomb_bn_finish_tail hCopy hFin hFinMod
      (cert := cert) (mPtr := mPtr) (facts := facts) (acc := acc)
      (tmp0 := tmp) (tmp1 := pT1) (dSlot := pD) (cs := cs) cfg (mJ := mJ)
      (R := array64 pW wJ ⋆ array64 pQ qJ ⋆ T5)
      hmsJLen hfsLen (hasJLen.trans (hasZLen.trans hasLen)) ht0J ht1J hdLen' hdWf hd0 hd1Ne rfl
      hfWfAll hAccWfJ hInvJ (sep_wqd_to_d_wqt hmJ)
      (fun fs' t0' t1' m' hfl' ht0' ht1' hm' =>
        hFailT msJ fs' asJ t0' t1' dXs wJ qJ m' hmsJLen hfl' (hasJLen.trans hasZLen) ht0' ht1'
          hdLen' hwJ hqJ (sep_d_wqt_to_dwq hm')) ?_
    intro ms' fs' t0' t1' m' hms'Len hfs'Len ht0' ht1' hm' hms'Eq hFPres hFWf hFholds
    obtain ⟨ts', hts', hm''⟩ :=
      hJoin ms' fs' asJ t0' t1' dXs wJ qJ m' ht0' ht1' hdLen' hwJ hqJ (sep_d_wqt_to_dwq hm')
    have hms'Eq' : ms' = msJ.set 1 (ms.getD 1 0#64 + 1#64) :=
      hms'Eq.trans (congrArg (fun x => msJ.set 1 (x + 1#64)) hnfG.symm)
    have hmfLe : (ms.getD 2 0#64).toNat ≤ 4096 := hmfC ▸ cfg.mfLe
    obtain ⟨_, hsame, hsp, hnf', h10'⟩ :=
      bn_meta_finish_set1 ms msJ hmsLen hmsJLen
        (Nat.lt_of_le_of_lt hnfLt (Nat.lt_of_le_of_lt hmfLe (by decide))) hmsJPres
    rw [← hms'Eq'] at hsame hsp hnf' h10'
    refine hQ 1#64 ms' fs' asJ ts' m' (Or.inr rfl) hms'Len hfs'Len
      (hasJLen.trans hasZLen) hts' hm'' fun _ => ⟨hsame, hsp, hnf', hnfLt,
        h10'.symm ▸ hoffJGe, h10'.symm ▸ hoffJLe,
        by rw [← hnvC, ← hnfC, ← hssC, ← hfstrC]; exact hFPres,
        by rw [← hnvC, ← hnfC, ← hmlC, ← hssC, ← hfstrC]; exact hFWf,
        fun ctx hAll => by
          rw [← hnvC, ← hnfC, ← hssC, ← hfstrC] at hAll ⊢
          exact hFholds ctx hAll⟩

end LeanQbe.T.Examples.GrindCheckers.Cutsat
