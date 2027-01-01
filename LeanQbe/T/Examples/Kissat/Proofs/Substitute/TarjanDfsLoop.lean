/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Substitute.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Substitute.TarjanInv
public import LeanQbe.T.Examples.Kissat.Proofs.Substitute.TarjanSteps
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Src.Substitute
import LeanQbe.T.Examples.Kissat.Proofs.Substitute.Basic
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.FrameCalcExt.SubExprSyntax
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# Inner Tarjan DFS Loop WP Proof (`Proofs.Substitute.TarjanDfsLoop`)

Pure `O(1)` `FC.Head` + `MemLemmas` + `BytesLemmas` + `ControlComb` WP proofs for the inner
`while (dsp > 0 && h->inconsistent == 0)` DFS loop of `kissat_determine_representatives`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Substitute

open Std.Internal.Sat Std.ExtHashMap LeanQbe.T FC.Head
open LeanQbe.T.Examples.Kissat.Src.Substitute LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Substitute LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 1. Pure Arithmetic, Separation & `FC.Head` Micro-Kit -/

/-- Expanded `10`-array heap footprint of `kissat_determine_representatives`. -/
public abbrev TarjanSccOpen (F : SubstExtraFrame) (hp : BitVec 64) (h0 h : FullHdr)
    (vs : ArrVals) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i32) h0.flags vs.flags ⋆
  array (t := i32) h0.watch_vec vs.watch_vec ⋆ array (t := i32) h0.repr vs.repr ⋆
  array (t := i32) h0.watch_stk vs.watch_stk ⋆ array (t := i32) h0.shrink_stk vs.shrink_stk ⋆
  array (t := i32) h0.wsort vs.wsort ⋆ array (t := i32) h0.work_stk1 vs.work_stk1 ⋆
  array (t := i32) h0.work_stk2 vs.work_stk2 ⋆ array (t := i32) h0.tarjan_mark vs.tarjan_mark ⋆
  array (t := i32) h0.tarjan_reach vs.tarjan_reach ⋆ F hp h0 ⋆ R

private def tsHeap (F : SubstExtraFrame) (hp : BitVec 64) (h0 h : FullHdr) (vs : ArrVals)
    (ws' s1' s2' tm' tr' : List (BitVec 32)) (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (Eq (h.At hp) ⋆ array (t := i32) h0.flags vs.flags ⋆
    array (t := i32) h0.watch_vec vs.watch_vec ⋆ array (t := i32) h0.repr vs.repr ⋆
    array (t := i32) h0.watch_stk vs.watch_stk ⋆ array (t := i32) h0.shrink_stk vs.shrink_stk ⋆
    array (t := i32) h0.wsort ws' ⋆ array (t := i32) h0.work_stk1 s1' ⋆
    array (t := i32) h0.work_stk2 s2' ⋆ array (t := i32) h0.tarjan_mark tm' ⋆
    array (t := i32) h0.tarjan_reach tr' ⋆ F hp h0 ⋆ R) m

private theorem tsHeap_open {F : SubstExtraFrame} {hp : BitVec 64} {h0 h : FullHdr} {vs : ArrVals}
    {ws' s1' s2' tm' tr' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : tsHeap F hp h0 h vs ws' s1' s2' tm' tr' R m) :
    TarjanSccOpen F hp h0 h
      { vs with wsort := ws', work_stk1 := s1', work_stk2 := s2',
                tarjan_mark := tm', tarjan_reach := tr' } R m := hm

private theorem ts_sep10_eq {H A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 E R : Mem 64 → Prop} :
    ((H ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ (A9 ⋆ (A10 ⋆ emp))))))))))) ⋆
      E ⋆ R) = (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ E ⋆ R) := by
  rw [sep_emp, ← sep_assoc H A1, ← sep_assoc (H ⋆ A1) A2, ← sep_assoc (H ⋆ A1 ⋆ A2) A3,
    ← sep_assoc (H ⋆ A1 ⋆ A2 ⋆ A3) A4, ← sep_assoc (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4) A5,
    ← sep_assoc (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5) A6, ← sep_assoc (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6) A7,
    ← sep_assoc (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7) A8,
    ← sep_assoc (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8) A9]

private theorem ts_arrs_eq {F : SubstExtraFrame} (hF : TarjanExtraFrameOk F)
    {hp : BitVec 64} {h0 h : FullHdr} (heq : TarjanHdrEq h0 h) {vs : ArrVals} {R : Mem 64 → Prop} :
    (SubstMem hp h tarjanSccArrs vs ⋆ F hp h ⋆ R) = TarjanSccOpen F hp h0 h vs R := by
  have hc := (tarjanHdrEq_denseFrame heq).cfg
  rw [← hF hp h0 h (by rw [heq]; cases h0; rfl)]
  dsimp only [SubstMem, tarjanSccArrs, ArrSet, ArrSet.sepL, List.map, arrAtom]
  rw [show h.flags = h0.flags from congrArg FullHdrCfg.flags hc,
    show h.watch_vec = h0.watch_vec from congrArg FullHdrCfg.watch_vec hc,
    show h.repr = h0.repr from congrArg FullHdrCfg.repr hc,
    show h.watch_stk = h0.watch_stk from congrArg FullHdrCfg.watch_stk hc,
    show h.shrink_stk = h0.shrink_stk from congrArg FullHdrCfg.shrink_stk hc,
    show h.wsort = h0.wsort from congrArg FullHdrCfg.wsort hc,
    show h.work_stk1 = h0.work_stk1 from congrArg FullHdrCfg.work_stk1 hc,
    show h.work_stk2 = h0.work_stk2 from congrArg FullHdrCfg.work_stk2 hc,
    show h.tarjan_mark = h0.tarjan_mark from congrArg FullHdrCfg.tarjan_mark hc,
    show h.tarjan_reach = h0.tarjan_reach from congrArg FullHdrCfg.tarjan_reach hc]
  exact ts_sep10_eq

public theorem tarjanScc_mem_open {F : SubstExtraFrame} (hF : TarjanExtraFrameOk F)
    {hp : BitVec 64} {h0 h : FullHdr} (heq : TarjanHdrEq h0 h) {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (SubstMem hp h tarjanSccArrs vs ⋆ F hp h ⋆ R) m) :
    TarjanSccOpen F hp h0 h vs R m := ts_arrs_eq hF heq ▸ hm

public theorem tarjanScc_mem_close {F : SubstExtraFrame} (hF : TarjanExtraFrameOk F)
    {hp : BitVec 64} {h0 h : FullHdr} (heq : TarjanHdrEq h0 h) {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : TarjanSccOpen F hp h0 h vs R m) :
    (SubstMem hp h tarjanSccArrs vs ⋆ F hp h ⋆ R) m := (ts_arrs_eq hF heq).symm ▸ hm

public theorem tarjan_u64_shl1_toNat (x : BitVec 64) (hx : 2 * x.toNat < 2 ^ 64) :
    (x <<< 1#64).toNat = 2 * x.toNat := Common.bv64_shl1_toNat hx

public theorem tarjan_u64_ushr1_toNat (x : BitVec 64) : (x >>> 1#64).toNat = x.toNat / 2 :=
  bv64_shr1_toNat x

public theorem tarjan_u32_ushr1_toNat (x : BitVec 32) : (x >>> 1#32).toNat = x.toNat / 2 :=
  bv32_lshr1_toNat x

private theorem ts_lt_2mv {cv mv l : Nat} (hcv : cv ≤ mv) (hl : l < 2 * cv) : l < 2 * mv :=
  Nat.lt_of_lt_of_le hl (Nat.mul_le_mul_left 2 hcv)
private theorem ts_2mv_lt_u32 {mv : Nat} (hmx : mv < 2 * dimacsBound) : 2 * mv < 2 ^ 32 :=
  Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hmx (by decide)) (by decide)
private theorem ts_2mv_add1_lt_u32 {mv : Nat} (hmx : mv < 2 * dimacsBound) : 2 * mv + 1 < 2 ^ 32 :=
  Nat.lt_trans (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hmx (by decide)) 1) (by decide)
private theorem ts_4mv_lt_u64 {mv : Nat} (hmx : mv < 2 * dimacsBound) : 4 * mv < 2 ^ 64 :=
  Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hmx (by decide)) (by decide)
private theorem ts_2l_lt_4mv {cv mv l : Nat} (hcv : cv ≤ mv) (hl : l < 2 * cv) :
    2 * l < 4 * mv := by
  have h1 := Nat.mul_lt_mul_of_pos_left (ts_lt_2mv hcv hl) (by decide : 0 < 2)
  rwa [← Nat.mul_assoc] at h1
private theorem ts_2l_add1_lt_4mv {cv mv l : Nat} (hcv : cv ≤ mv) (hl : l < 2 * cv) :
    2 * l + 1 < 4 * mv := by
  have h1 := Nat.mul_le_mul_left 2 (ts_lt_2mv hcv hl)
  rw [Nat.mul_succ, ← Nat.mul_assoc] at h1; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h1
private theorem ts_len_lt (a : ArrayFieldTag) {F_cur ar h0 h vs0 vs rt mr rch dsp l}
    {xs : List (Val a.elemTy)} (hd : TarjanDfsInv F_cur ar h0 h vs0 vs rt mr rch dsp)
    (ha : a ∈ tarjanSccArrs) (hcv : h0.cur_vars.toNat ≤ h0.max_vars.toNat)
    (hl : l < 2 * h0.cur_vars.toNat) (he : expectedArrLen h a = 2 * h.max_vars.toNat)
    (hxs : vs.get a = xs) : l < xs.length :=
  hxs ▸ (he ▸ hd.len_ok a ha).symm ▸ (tarjanHdrEq_max_vars hd.hdr_eq).symm ▸ ts_lt_2mv hcv hl
private theorem ts_tmk_lt {F_cur ar h0 h vs0 vs rt mr rch dsp l}
    (hd : TarjanDfsInv F_cur ar h0 h vs0 vs rt mr rch dsp)
    (hcv : h0.cur_vars.toNat ≤ h0.max_vars.toNat) (hl : l < 2 * h0.cur_vars.toNat) :
    l < vs.tarjan_mark.length := ts_len_lt .tarjan_mark hd (by decide) hcv hl rfl rfl
private theorem ts_trc_lt {F_cur ar h0 h vs0 vs rt mr rch dsp l}
    (hd : TarjanDfsInv F_cur ar h0 h vs0 vs rt mr rch dsp)
    (hcv : h0.cur_vars.toNat ≤ h0.max_vars.toNat) (hl : l < 2 * h0.cur_vars.toNat) :
    l < vs.tarjan_reach.length := ts_len_lt .tarjan_reach hd (by decide) hcv hl rfl rfl
private theorem ts_stk2_lt {F_cur ar h0 h vs0 vs rt mr rch dsp l}
    (hd : TarjanDfsInv F_cur ar h0 h vs0 vs rt mr rch dsp)
    (hcv : h0.cur_vars.toNat ≤ h0.max_vars.toNat) (hl : l < 2 * h0.cur_vars.toNat) :
    l < vs.work_stk2.length := ts_len_lt .work_stk2 hd (by decide) hcv hl rfl rfl
private theorem ts_wsort_lt {F_cur ar h0 h vs0 vs rt mr rch dsp l}
    (hd : TarjanDfsInv F_cur ar h0 h vs0 vs rt mr rch dsp)
    (hcv : h0.cur_vars.toNat ≤ h0.max_vars.toNat) (hl : l < 2 * h0.cur_vars.toNat) :
    l < vs.wsort.length := ts_len_lt .wsort hd (by decide) hcv hl rfl rfl

section SepOps
variable {t : Ty} {a : BitVec 64} {v : Val t} {m0 : Mem 64}

private theorem ts_ld_l {P Q : Mem 64 → Prop} (hm : (P ⋆ Q) m0)
    (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m0 t a = some v :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; loadVal_frame h1 (hl hp1)
private theorem ts_ld_l2 {P A B : Mem 64 → Prop} (hm : (P ⋆ A ⋆ B) m0)
    (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m0 t a = some v :=
  ts_ld_l hm fun x => ts_ld_l x hl
private theorem ts_ld_l4 {P A B C D : Mem 64 → Prop} (hm : (P ⋆ A ⋆ B ⋆ C ⋆ D) m0)
    (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m0 t a = some v :=
  ts_ld_l2 hm fun x => ts_ld_l2 x hl
private theorem ts_st_l {P P' Q : Mem 64 → Prop} (hm : (P ⋆ Q) m0)
    (hs : ∀ {m1}, P m1 → storeOk m1 t a ∧ P' (storeMem m1 t a v)) :
    storeOk m0 t a ∧ (P' ⋆ Q) (storeMem m0 t a v) :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; let ⟨hok, hp'⟩ := hs hp1
  ⟨storeOk_frame h1 hok, sep_eq_subst hp' (storeMem_frame h1 hok v)⟩
private theorem ts_st_l2 {P P' A B : Mem 64 → Prop} (hm : (P ⋆ A ⋆ B) m0)
    (hs : ∀ {m1}, P m1 → storeOk m1 t a ∧ P' (storeMem m1 t a v)) :
    storeOk m0 t a ∧ (P' ⋆ A ⋆ B) (storeMem m0 t a v) := ts_st_l hm fun x => ts_st_l x hs
private theorem ts_st_l4 {P P' A B C D : Mem 64 → Prop} (hm : (P ⋆ A ⋆ B ⋆ C ⋆ D) m0)
    (hs : ∀ {m1}, P m1 → storeOk m1 t a ∧ P' (storeMem m1 t a v)) :
    storeOk m0 t a ∧ (P' ⋆ A ⋆ B ⋆ C ⋆ D) (storeMem m0 t a v) :=
  ts_st_l2 hm fun x => ts_st_l2 x hs
private theorem ts_ld_r {P : Mem 64 → Prop} {xs : List (BitVec 32)} {i : Nat}
    (hi : i < xs.length) (hm : (P ⋆ array (t := i32) a xs) m0) :
    loadVal m0 i32 (a + BitVec.ofNat 64 (i32.bytes * i)) = some (xs[i]'hi) :=
  loadVal_array (by decide) hi (sep_comm P _ ▸ hm)
private theorem ts_st_r {P : Mem 64 → Prop} {xs : List (BitVec 32)} {i : Nat} (v32 : BitVec 32)
    (hi : i < xs.length) (hm : (P ⋆ array (t := i32) a xs) m0) :
    let addr := a + BitVec.ofNat 64 (i32.bytes * i)
    storeOk m0 i32 addr ∧ (P ⋆ array (t := i32) a (xs.set i v32)) (storeMem m0 i32 addr v32) :=
  let ⟨h1, h2⟩ := store_array (t := i32) v32 (by decide) hi (sep_comm P _ ▸ hm)
  ⟨h1, sep_comm _ P ▸ h2⟩
end SepOps

section HeapOps
variable {F : SubstExtraFrame} {hp : BitVec 64} {h0 h : FullHdr} {vs : ArrVals}
  {ws' s1' s2' tm' tr' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}

private theorem ts_hdr_ld {val : BitVec 64} {off : Nat} (hoff : off + 8 ≤ 1152)
    (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt) (hh : h.At hp = m) :
    loadVal m i64 (hp + BitVec.ofNat 64 off) = some val := by
  have hbl := FullHdr.toBytes_length h
  have hsp := FC.bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hs] at hsp; have hm1 : bytes hp h.toBytes m := hh; rw [hsp] at hm1; exact loadVal_cell64 hm1
private theorem ts_hdr_st {h1 : FullHdr} {v0 v : BitVec 64} {off : Nat} (hoff : off + 8 ≤ 1152)
    (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hu : h.toBytes.take off ++ Int.toBytes 8 v.toInt ++ h.toBytes.drop (off + 8) = h1.toBytes)
    (hh : h.At hp = m) : storeOk m i64 (hp + BitVec.ofNat 64 off) ∧
      Eq (h1.At hp) (storeMem m i64 (hp + BitVec.ofNat 64 off) v) := by
  have hbl := FullHdr.toBytes_length h
  have hsp := FC.bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hs] at hsp; have hm1 : bytes hp h.toBytes m := hh; rw [hsp] at hm1
  have hr := store_cell64 v hm1; refine ⟨hr.1, ?_⟩; show bytes hp h1.toBytes _
  rw [← hu, FC.bytes_slice_replace hp h.toBytes (Int.toBytes 8 v.toInt) off 8
    (hbl.symm ▸ hoff) (Int.toBytes_length _ _) (hbl.symm ▸ (by decide))]; exact hr.2
private theorem ts_ld_wvec (hm : tsHeap F hp h0 h vs ws' s1' s2' tm' tr' R m) {i : Nat}
    (hi : i < vs.watch_vec.length) :
    loadVal m i32 (h0.watch_vec + BitVec.ofNat 64 (i32.bytes * i)) = some (vs.watch_vec[i]'hi) :=
  ts_ld_l4 hm fun a => ts_ld_l4 a fun a => ts_ld_l2 a (ts_ld_r hi)
private theorem ts_ld_stk2 (hm : tsHeap F hp h0 h vs ws' s1' s2' tm' tr' R m) {i : Nat}
    (hi : i < s2'.length) :
    loadVal m i32 (h0.work_stk2 + BitVec.ofNat 64 (i32.bytes * i)) = some (s2'[i]'hi) :=
  ts_ld_l4 hm (ts_ld_r hi)
private theorem ts_ld_tmk (hm : tsHeap F hp h0 h vs ws' s1' s2' tm' tr' R m) {i : Nat}
    (hi : i < tm'.length) :
    loadVal m i32 (h0.tarjan_mark + BitVec.ofNat 64 (i32.bytes * i)) = some (tm'[i]'hi) :=
  ts_ld_l2 hm fun a => ts_ld_l a (ts_ld_r hi)
private theorem ts_ld_trc (hm : tsHeap F hp h0 h vs ws' s1' s2' tm' tr' R m) {i : Nat}
    (hi : i < tr'.length) :
    loadVal m i32 (h0.tarjan_reach + BitVec.ofNat 64 (i32.bytes * i)) = some (tr'[i]'hi) :=
  ts_ld_l2 hm (ts_ld_r hi)
private theorem ts_st_wsort (hm : tsHeap F hp h0 h vs ws' s1' s2' tm' tr' R m) {i : Nat}
    (v : BitVec 32) (hi : i < ws'.length) :
    let a := h0.wsort + BitVec.ofNat 64 (i32.bytes * i)
    storeOk m i32 a ∧ tsHeap F hp h0 h vs (ws'.set i v) s1' s2' tm' tr' R (storeMem m i32 a v) :=
  ts_st_l4 hm fun a => ts_st_l2 a (ts_st_r v hi)
private theorem ts_st_stk1 (hm : tsHeap F hp h0 h vs ws' s1' s2' tm' tr' R m) {i : Nat}
    (v : BitVec 32) (hi : i < s1'.length) :
    let a := h0.work_stk1 + BitVec.ofNat 64 (i32.bytes * i)
    storeOk m i32 a ∧ tsHeap F hp h0 h vs ws' (s1'.set i v) s2' tm' tr' R (storeMem m i32 a v) :=
  ts_st_l4 hm fun a => ts_st_l a (ts_st_r v hi)
private theorem ts_st_stk2 (hm : tsHeap F hp h0 h vs ws' s1' s2' tm' tr' R m) {i : Nat}
    (v : BitVec 32) (hi : i < s2'.length) :
    let a := h0.work_stk2 + BitVec.ofNat 64 (i32.bytes * i)
    storeOk m i32 a ∧ tsHeap F hp h0 h vs ws' s1' (s2'.set i v) tm' tr' R (storeMem m i32 a v) :=
  ts_st_l4 hm (ts_st_r v hi)
private theorem ts_st_tmk (hm : tsHeap F hp h0 h vs ws' s1' s2' tm' tr' R m) {i : Nat}
    (v : BitVec 32) (hi : i < tm'.length) :
    let a := h0.tarjan_mark + BitVec.ofNat 64 (i32.bytes * i)
    storeOk m i32 a ∧ tsHeap F hp h0 h vs ws' s1' s2' (tm'.set i v) tr' R (storeMem m i32 a v) :=
  ts_st_l2 hm fun a => ts_st_l a (ts_st_r v hi)
private theorem ts_st_trc (hm : tsHeap F hp h0 h vs ws' s1' s2' tm' tr' R m) {i : Nat}
    (v : BitVec 32) (hi : i < tr'.length) :
    let a := h0.tarjan_reach + BitVec.ofNat 64 (i32.bytes * i)
    storeOk m i32 a ∧ tsHeap F hp h0 h vs ws' s1' s2' tm' (tr'.set i v) R (storeMem m i32 a v) :=
  ts_st_l2 hm (ts_st_r v hi)
end HeapOps

private theorem ts_addr4 (base idx : BitVec 64) {n : Nat} (hn : idx.toNat = n) :
    base + idx * 4#64 = base + BitVec.ofNat 64 (i32.bytes * n) := by
  subst hn; exact congrArg (base + ·) (Common.bv64_mul4_eq idx).symm

section HeadKit
variable {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}

private theorem ts_wp_hdr {F : SubstExtraFrame} {h0 h : FullHdr} {hp val : BitVec 64}
    {vs : ArrVals} {ws' s1' s2' tm' tr' : List (BitVec 32)} {R : Mem 64 → Prop} {off : Nat}
    {k : Val i64 → Expr Val Cont [i64]} (hoff : off + 8 ≤ 1152)
    (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : tsHeap F hp h0 h vs ws' s1' s2' tm' tr' R m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ ⟨.add i64, (.var hp, .imm (BitVec.ofNat 64 off), ())⟩ fun p =>
      .load i64 (.var p.fst) k) m :=
  head_wp_add rfl rfl ⟨val,
    ts_ld_l4 hm fun a => ts_ld_l4 a fun a => ts_ld_l4 a (ts_hdr_ld hoff hs), hk⟩
private theorem ts_wp_st_hdr {F : SubstExtraFrame} {h0 h h1 : FullHdr} {hp v0 : BitVec 64}
    {vs : ArrVals} {ws' s1' s2' tm' tr' : List (BitVec 32)} {R : Mem 64 → Prop} {off : Nat}
    {v : Arg Val i64} {k : Expr Val Cont [i64]} (hoff : off + 8 ≤ 1152)
    (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hu : h.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++ h.toBytes.drop (off + 8) =
      h1.toBytes) (hm : tsHeap F hp h0 h vs ws' s1' s2' tm' tr' R m)
    (hk : ∀ m', tsHeap F hp h0 h1 vs ws' s1' s2' tm' tr' R m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ ⟨.add i64, (.var hp, .imm (BitVec.ofNat 64 off), ())⟩ fun p =>
      .store v (.var p.fst) k) m :=
  head_wp_add rfl rfl <|
    let hr := ts_st_l4 hm fun a => ts_st_l4 a fun a => ts_st_l4 a (ts_hdr_st hoff hs hu)
    ⟨hr.1, hk _ hr.2⟩
private theorem ts_wp_ld32 {base idx : BitVec 64} {n : Nat} {v : BitVec 32}
    {k : Val i32 → Expr Val Cont [i64]} (hn : idx.toNat = n)
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * n)) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ ⟨.mul i64, (.var idx, .imm 4, ())⟩ fun p1 =>
      .let_ ⟨.add i64, (.var base, .var p1.fst, ())⟩ fun p2 => .load i32 (.var p2.fst) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl ⟨v, (ts_addr4 base idx hn).symm ▸ hl, hk⟩
private theorem ts_wp_ld32_z {base : BitVec 64} {idx : BitVec 32} {n : Nat} {v : BitVec 32}
    {k : Val i32 → Expr Val Cont [i64]} (hn : idx.toNat = n)
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * n)) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ ⟨.zext 32 64, (.var idx, ())⟩ fun p0 =>
      .let_ ⟨.mul i64, (.var p0.fst, .imm 4, ())⟩ fun p1 =>
      .let_ ⟨.add i64, (.var base, .var p1.fst, ())⟩ fun p2 => .load i32 (.var p2.fst) k) m :=
  head_wp_zext rfl (by decide) <| ts_wp_ld32 (hn ▸ bv32_setWidth64_toNat idx) hl hk
private theorem ts_wp_st32_raw {base idx : BitVec 64} {n : Nat} {v : Arg Val i32}
    {P : Mem 64 → Prop} {k : Expr Val Cont [i64]} (hn : idx.toNat = n)
    (hs : storeOk m i32 (base + BitVec.ofNat 64 (i32.bytes * n)) ∧
      P (storeMem m i32 (base + BitVec.ofNat 64 (i32.bytes * n)) v.val))
    (hk : ∀ m', P m' → wp Γ Q X k m') : wp Γ Q X (.store v (.var (base + idx * 4#64)) k) m :=
  let ha := ts_addr4 base idx hn; ⟨ha.symm ▸ hs.1, hk _ (ha.symm ▸ hs.2)⟩
private theorem ts_wp_st32 {base idx : BitVec 64} {n : Nat} {v : Arg Val i32}
    {P : Mem 64 → Prop} {k : Expr Val Cont [i64]} (hn : idx.toNat = n)
    (hs : storeOk m i32 (base + BitVec.ofNat 64 (i32.bytes * n)) ∧
      P (storeMem m i32 (base + BitVec.ofNat 64 (i32.bytes * n)) v.val))
    (hk : ∀ m', P m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ ⟨.mul i64, (.var idx, .imm 4, ())⟩ fun p1 =>
      .let_ ⟨.add i64, (.var base, .var p1.fst, ())⟩ fun p2 => .store v (.var p2.fst) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| ts_wp_st32_raw hn hs hk
private theorem ts_wp_st32_z {base : BitVec 64} {idx : BitVec 32} {v : Arg Val i32}
    {P : Mem 64 → Prop} {k : Expr Val Cont [i64]}
    (hs : storeOk m i32 (base + BitVec.ofNat 64 (i32.bytes * idx.toNat)) ∧
      P (storeMem m i32 (base + BitVec.ofNat 64 (i32.bytes * idx.toNat)) v.val))
    (hk : ∀ m', P m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ ⟨.zext 32 64, (.var idx, ())⟩ fun p0 =>
      .let_ ⟨.mul i64, (.var p0.fst, .imm 4, ())⟩ fun p1 =>
      .let_ ⟨.add i64, (.var base, .var p1.fst, ())⟩ fun p2 => .store v (.var p2.fst) k) m :=
  head_wp_zext rfl (by decide) <| ts_wp_st32 (bv32_setWidth64_toNat idx) hs hk
private theorem ts_jnz_ult {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont [i64]}
    (hT : a.val.toNat < b.val.toNat → wp Γ Q X e₁ m)
    (hF : b.val.toNat ≤ a.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ult (.bits n) .bool rfl, (a, b, ())⟩ fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl
    (fun h => hT (of_decide_eq_true h)) (fun h => hF (Nat.le_of_not_lt (of_decide_eq_false h)))
private theorem ts_jnz_ugt {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont [i64]}
    (hT : b.val.toNat < a.val.toNat → wp Γ Q X e₁ m)
    (hF : a.val.toNat ≤ b.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ugt (.bits n) .bool rfl, (a, b, ())⟩ fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl
    (fun h => hT (of_decide_eq_true h)) (fun h => hF (Nat.le_of_not_lt (of_decide_eq_false h)))
private theorem ts_jnz_eq {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont [i64]}
    (hT : a.val = b.val → wp Γ Q X e₁ m) (hF : a.val ≠ b.val → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .eq (.bits n) .bool rfl, (a, b, ())⟩ fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
    (fun h => hT (beq_iff_eq.mp h)) (fun h => hF (beq_eq_false_iff_ne.mp h))
private theorem ts_jnz_ne {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont [i64]}
    (hT : a.val ≠ b.val → wp Γ Q X e₁ m) (hF : a.val = b.val → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ne (.bits n) .bool rfl, (a, b, ())⟩ fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl
    (fun h => hT (bne_iff_ne.mp h)) (fun h => hF (bne_eq_false_iff_eq.mp h))
private theorem ts_wp_ticks_delta {sz : BitVec 32} {J : Cont [i64]} (hJ : ∀ x, J (x, ()) m) :
    wp Γ Q X (.let_ ⟨.cmp .ne i32 .bool rfl, (.var sz, .imm 0, ())⟩ fun p =>
      .jnz (.var p.fst)
        (.let_ ⟨.zext 32 64, (.var sz, ())⟩ fun p =>
          .let_ ⟨.add i64, (.var p.fst, .imm 31, ())⟩ fun p =>
            .let_ ⟨.sext 32 64, (.imm 5, ())⟩ fun p_1 =>
              .let_ ⟨.lshr i64, (.var p.fst, .var p_1.fst, ())⟩ fun p =>
                .jump J (.var p.fst, ()))
        (.jump J (.imm 0, ()))) m :=
  ts_jnz_ne
    (fun _ => head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
      head_wp_sext rfl (by decide) <| head_wp_lshr rfl rfl <| head_wp_jump rfl rfl (hJ _))
    (fun _ => head_wp_jump rfl rfl (hJ _))
end HeadKit

/-! ## 2. Pure Loop/Join Postconditions & Sub-AST Definitions -/

private def tsDfsPost (F : SubstExtraFrame) (F_cur : List (List Nat)) (ar : List (BitVec 32))
    (hp : BitVec 64) (h0 : FullHdr) (vs0 : ArrVals) (R : Mem 64 → Prop)
    (root reached : Nat) (rch : BitVec 32) (dsp : BitVec 64) (n : Nat) (m : Mem 64) : Prop :=
  ∃ h3 vs3, TarjanLoopBase F_cur h0 h3 vs0 vs3 ∧
    (h3.inconsistent = 0#64 →
      n = TarjanDfsInv.measure h0 vs0 vs3 rch.toNat dsp.toNat ∧
      TarjanDfsInv F_cur ar h0 h3 vs0 vs3 root (reached + 1) rch.toNat dsp.toNat ∧
      (dsp.toNat = 0 → h3.tmp_cnt.toNat = 0)) ∧ TarjanSccOpen F hp h0 h3 vs3 R m
private def tsNbPost (F : SubstExtraFrame) (F_cur : List (List Nat)) (ar : List (BitVec 32))
    (hp : BitVec 64) (h0 : FullHdr) (vs0 vs3 : ArrVals) (R : Mem 64 → Prop) (root reached : Nat)
    (rch rch' : BitVec 32) (dsp : Nat) (dsp' : BitVec 64) (m : Mem 64) : Prop :=
  ∃ h4 vs4, 0 < dsp'.toNat ∧
    TarjanDfsInv F_cur ar h0 h4 vs0 vs4 root (reached + 1) rch'.toNat dsp'.toNat ∧
    TarjanDfsInv.measure h0 vs0 vs4 rch'.toNat dsp'.toNat <
      TarjanDfsInv.measure h0 vs0 vs3 rch.toNat dsp ∧ TarjanSccOpen F hp h0 h4 vs4 R m
private def tsPopPost (F : SubstExtraFrame) (F_cur : List (List Nat)) (ar : List (BitVec 32))
    (hp : BitVec 64) (h0 : FullHdr) (vs0 vs3 : ArrVals) (R : Mem 64 → Prop)
    (root reached rch dsp : Nat) (m : Mem 64) : Prop :=
  ∃ h4 vs4, TarjanLoopBase F_cur h0 h4 vs0 vs4 ∧
    (h4.inconsistent = 0#64 →
      TarjanDfsInv F_cur ar h0 h4 vs0 vs4 root (reached + 1) rch (dsp - 1) ∧
      TarjanDfsInv.measure h0 vs0 vs4 rch (dsp - 1) <
        TarjanDfsInv.measure h0 vs0 vs3 rch dsp ∧
      (dsp - 1 = 0 → h4.tmp_cnt.toNat = 0)) ∧ TarjanSccOpen F hp h0 h4 vs4 R m

c0_subexpr! tarjanDfsLoopSub from kissat_determine_representatives_body at
  [to_group, body 0, to_jnz, jnzF, to_group, body 0, entry, to_jnz, jnzT, to_jnz, jnzT,
   entry, to_jnz, jnzT, to_jnz, jnzT, to_group]
c0_subexpr! tarjanDfsNbSub from tarjanDfsLoopSub at
  [body 0, to_jnz, jnzT, to_jnz, jnzT, to_group, body 0, to_jnz, jnzT, to_jnz, jnzF, to_group]
c0_subexpr! tarjanDfsPopSub from tarjanDfsLoopSub at
  [body 0, to_jnz, jnzT, to_jnz, jnzT, to_group, body 0, to_jnz, jnzF, to_group, body 0, to_group]

/-! ## 3. Neighbor Step & Node-Finish / Pop Step -/

/-- AST for the binary-neighbor step inside `kissat_determine_representatives`. -/
public noncomputable abbrev tarjanDfsNbAst (hp : BitVec 64) (h0 : FullHdr)
    (Jloop : Cont [i32, i64, Ty.bool, i64]) (rch : BitVec 32) (s_ticks : BitVec 64)
    (failb : Bool) (dsp : BitVec 64) (lit ot : BitVec 32) : Expr Val Cont [i64] :=
  tarjanDfsNbSub hp (h0.cur_vars <<< 1) h0.tarjan_mark h0.tarjan_reach h0.work_stk1
    h0.work_stk2 h0.wsort h0.flags (Jloop, ()) rch failb dsp lit s_ticks ot

private theorem tarjan_dfs_nb_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : SubstExtraFrame} {F_cur : List (List Nat)} {ar : List (BitVec 32)}
    {hp : BitVec 64} {h0 h3 : FullHdr} {vs0 vs3 : ArrVals} {R : Mem 64 → Prop} {m3a : Mem 64}
    {root dsp s_ticks : BitVec 64} {reached rch lit pos32 w0 : BitVec 32} {failb : Bool}
    {Jloop : Cont [i32, i64, Ty.bool, i64]}
    (hb0 : DenseHdrBounds h0) (hnl_eq : (h0.cur_vars <<< 1#64).toNat = 2 * h0.cur_vars.toNat)
    (hwat : WatchesInv F_cur h0.cur_vars.toNat h0.arena_len.toNat h0.wlen.toNat
      ar vs0.watch_vec vs0.watch_stk)
    (hd3 : TarjanDfsInv F_cur ar h0 h3 vs0 vs3 root.toNat (reached.toNat + 1) rch.toNat dsp.toNat)
    (hdsp_pos : 0 < dsp.toNat) (hlit_get : lit = vs3.work_stk2[dsp.toNat - 1]?.getD 0#32)
    (hpos_get : pos32 = vs3.wsort[dsp.toNat - 1]?.getD 0#32)
    (hpos_lt : pos32.toNat < watchSize vs0.watch_vec (lit.toNat ^^^ 1))
    (hflag1 : (vs0.watch_stk[watchOff vs0.watch_vec (lit.toNat ^^^ 1) +
      pos32.toNat]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32)
    (hp1 : (pos32 + 1#32).toNat = pos32.toNat + 1)
    (hw0_eq : vs0.watch_stk[watchOff vs0.watch_vec (lit.toNat ^^^ 1) + pos32.toNat]? = some w0)
    (hm3a : tsHeap F hp h0 h3 vs3 (vs3.wsort.set (dsp.toNat - 1) (pos32 + 1#32))
      vs3.work_stk1 vs3.work_stk2 vs3.tarjan_mark vs3.tarjan_reach R m3a)
    (hJ3 : ∀ n' ys m', n' < TarjanDfsInv.measure h0 vs0 vs3 rch.toNat dsp.toNat →
      tsDfsPost F F_cur ar hp h0 vs0 R root.toNat reached.toNat ys.1 ys.2.2.2.1 n' m' →
      Jloop ys m') :
    wp Γ Q X (tarjanDfsNbAst hp h0 Jloop rch s_ticks failb dsp lit (w0 &&& 0x7FFFFFFF#32)) m3a := by
  obtain ⟨w0', hw0', hot_lt, hbins_ot, hskip_ok, hslc_b1⟩ :=
    tarjan_bin_slice_prep hb0 hd3 hdsp_pos hlit_get hpos_get hpos_lt hflag1 hp1
  have hw0_eq' : w0' = w0 := Option.some.inj (hw0'.symm.trans hw0_eq); subst hw0_eq'
  let ot := w0' &&& 0x7FFFFFFF#32
  let vs3a : ArrVals := { vs3 with wsort := vs3.wsort.set (dsp.toNat - 1) (pos32 + 1#32) }
  let Pnb := tsNbPost F F_cur ar hp h0 vs0 vs3 R root.toNat reached.toNat rch
  have hcv_le := hb0.cur_vars_le; have hmv3 := tarjanHdrEq_max_vars hd3.hdr_eq
  have hfl_l : vs3.flags.length = h0.max_vars.toNat := hmv3 ▸ hd3.len_ok .flags (by decide)
  have hlit_lt : lit.toNat < 2 * h0.cur_vars.toNat :=
    hlit_get.symm ▸ hd3.dv_lt (i := dsp.toNat - 1) (Nat.sub_lt hdsp_pos (by decide))
  have hfl_ot_lt : ot.toNat / 2 < vs3.flags.length :=
    hfl_l.symm ▸ Nat.div_lt_of_lt_mul (Nat.mul_comm 2 _ ▸ ts_lt_2mv hcv_le hot_lt)
  have htmk_ot_lt := ts_tmk_lt hd3 hcv_le hot_lt; have htrc_ot_lt := ts_trc_lt hd3 hcv_le hot_lt
  have htrc_lit_lt := ts_trc_lt hd3 hcv_le hlit_lt
  unfold tarjanDfsNbAst
  refine wp_join_group (ts := [i32, i64]) (fun p mj => Pnb p.fst dsp.toNat p.snd.fst mj) ?_ ?_
  · rintro _ ⟨rch', dsp', ⟨⟩⟩ mj ⟨h4, vs4, hpos, hdisc, hmeas, hmj⟩; clear hm3a
    exact head_wp_jump rfl rfl <| hJ3 _ (rch', s_ticks, failb, dsp', ()) mj hmeas
      ⟨h4, vs4, hdisc.toBase, fun _ => ⟨rfl, hdisc, fun h => absurd h (Nat.ne_of_gt hpos)⟩, hmj⟩
  intro Js hJs
  refine head_wp_zext rfl (by decide) <| ts_jnz_ult ?_ fun hge =>
    absurd hot_lt (Nat.not_lt.mpr (by
      change (h0.cur_vars <<< 1#64).toNat ≤ (ot.setWidth 64).toNat at hge
      rwa [hnl_eq, bv32_setWidth64_toNat] at hge))
  intro _
  refine head_wp_lshr_imm (c := 1) rfl (by decide) <|
    ts_wp_ld32_z (bv32_shr1_toNat ot)
      (ts_ld_l4 hm3a fun a => ts_ld_l4 a fun a => ts_ld_l2 a fun a =>
        ts_ld_l a (ts_ld_r hfl_ot_lt)) <|
    head_wp_and rfl rfl <| ts_jnz_ne ?_ fun hfl_z => head_wp_jump rfl rfl <|
      have hna : ¬ activeLit h0 vs0 ot.toNat := fun hact => hact.2 (by
        rw [← hd3.flags_eq, List.getElem?_eq_getElem hfl_ot_lt, Option.getD_some]; exact hfl_z)
      let ⟨hd4, hm4⟩ := hskip_ok (Or.inl hna)
      hJs (rch, dsp, ()) m3a ⟨h3, vs3a, hdsp_pos, hd4, hm4, hm3a⟩
  intro hfl_nz
  have hedge : activeEdge h0 vs0 lit.toNat ot.toNat :=
    ⟨hd3.tmk_active lit.toNat hlit_lt ((hd3.scc_iff_trc lit.toNat hlit_lt).mp
      (hlit_get.symm ▸ hd3.dv_on_scc (dsp.toNat - 1) (Nat.sub_lt hdsp_pos (by decide)))).1,
     ⟨hot_lt, by
       rw [← hd3.flags_eq, List.getElem?_eq_getElem hfl_ot_lt, Option.getD_some]; exact hfl_nz⟩,
     hbins_ot⟩
  refine wp_join_group (ts := [i32, i64]) (fun p mj => Pnb p.fst dsp.toNat p.snd.fst mj)
    (fun _ ⟨rch', dsp', ⟨⟩⟩ mj hpost => head_wp_jump rfl rfl (hJs (rch', dsp', ()) mj hpost)) ?_
  intro Js2 hJs2
  refine ts_wp_ld32_z rfl (ts_ld_tmk hm3a htmk_ot_lt) <| ts_jnz_eq ?_ ?_
  · intro hz
    have htmk0 : (vs3.tarjan_mark[ot.toNat]?.getD 0#32).toNat = 0 := by
      have hz' : vs3.tarjan_mark[ot.toNat]'htmk_ot_lt = 0#32 := hz
      rw [List.getElem?_eq_getElem htmk_ot_lt, Option.getD_some, hz']; rfl
    have hr_lt := hd3.reached_lt_of_unvisited hot_lt htmk0
    have htop_lt := Nat.lt_of_le_of_lt hd3.top_le hr_lt
    have hdsp_lt := Nat.lt_of_le_of_lt hd3.dsp_le htop_lt
    have hr_add_lt : rch.toNat + 1 < 2 ^ 32 := Nat.lt_of_le_of_lt
      (Nat.add_le_add_right (Nat.le_trans (Nat.le_of_lt hr_lt) (Nat.mul_le_mul_left 2 hcv_le)) 1)
      (ts_2mv_add1_lt_u32 hb0.max_vars_lt)
    have hr1 := bv32_add1_bv_toNat hr_add_lt
    have hr32 : rch + 1#32 = BitVec.ofNat 32 (rch.toNat + 1) :=
      BitVec.eq_of_toNat_eq (by rw [hr1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr_add_lt])
    have hdsp1 := bv64_add1_toNat (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.add_le_add_right
      (Nat.le_trans (Nat.le_of_lt hdsp_lt) (Nat.mul_le_mul_left 2 hcv_le)) 1)
      (ts_2mv_add1_lt_u32 hb0.max_vars_lt)) (by decide))
    have hdp_dsp_lt : dsp.toNat < (vs3.wsort.set (dsp.toNat - 1) (pos32 + 1#32)).length := by
      rw [List.length_set]; exact ts_wsort_lt hd3 hcv_le hdsp_lt
    refine head_wp_add rfl rfl <|
      ts_wp_st32_z (ts_st_tmk hm3a (rch + 1#32) htmk_ot_lt) fun m1 hm1 =>
      ts_wp_st32_z (ts_st_trc hm1 (rch + 1#32) htrc_ot_lt) fun m2 hm2 =>
      ts_wp_hdr (by decide) h3.slice_tmp_cnt hm2 <|
      ts_wp_st32 rfl (ts_st_stk1 hm2 ot (ts_len_lt .work_stk1 hd3 (by decide) hcv_le htop_lt
        rfl rfl)) fun m3 hm3 =>
      ts_wp_hdr (by decide) h3.slice_tmp_cnt hm3 <| head_wp_add rfl rfl <|
      ts_wp_st_hdr (by decide) h3.slice_tmp_cnt (h3.set_tmp_cnt_toBytes _) hm3 fun m4 hm4 =>
      ts_wp_st32 rfl (ts_st_stk2 hm4 ot (ts_stk2_lt hd3 hcv_le hdsp_lt)) fun m5 hm5 =>
      ts_wp_st32 rfl (ts_st_wsort hm5 0#32 hdp_dsp_lt) fun m6 hm6 =>
      head_wp_add rfl rfl <| head_wp_jump rfl rfl ?_
    obtain ⟨_, hdisc, hmeas⟩ := tarjan_discover_node hb0 hwat hd3 hdsp_pos
      (by rw [← hpos_get]; exact hp1) (by rw [← hlit_get]; exact hedge) htmk0
      (by rw [← hlit_get]; exact hslc_b1)
    dsimp only [Arg.val] at hm6; rw [hr32] at hm6
    exact hJs2 (rch + 1#32, dsp + 1#64, ()) m6 ⟨h3.set_tmp_cnt (h3.tmp_cnt + 1#64), _,
      hdsp1.symm ▸ Nat.succ_pos _, hr1.symm ▸ hdsp1.symm ▸ hdisc,
      hr1.symm ▸ hdsp1.symm ▸ hmeas, tsHeap_open hm6⟩
  · intro hnz
    have htmk_pos : 1 ≤ (vs3.tarjan_mark[ot.toNat]?.getD 0#32).toNat := by
      rw [List.getElem?_eq_getElem htmk_ot_lt, Option.getD_some]
      exact Nat.pos_of_ne_zero fun h0' => hnz (BitVec.eq_of_toNat_eq h0')
    refine wp_join0 (Pnb rch dsp.toNat dsp)
      (fun _ mj hpost => head_wp_jump rfl rfl (hJs2 (rch, dsp, ()) mj hpost)) ?_
    intro Js3 hJs3
    refine ts_wp_ld32_z rfl (ts_ld_trc hm3a htrc_ot_lt) <|
      ts_wp_ld32_z rfl (ts_ld_trc hm3a htrc_lit_lt) <| ts_jnz_ult ?_ fun hge =>
        head_wp_jump rfl rfl <|
          let ⟨hd4, hm4⟩ := hskip_ok (Or.inr ⟨htmk_pos, by
            rw [List.getElem?_eq_getElem htrc_lit_lt, Option.getD_some,
              List.getElem?_eq_getElem htrc_ot_lt, Option.getD_some]; exact hge⟩)
          hJs3 m3a ⟨h3, vs3a, hdsp_pos, hd4, hm4, hm3a⟩
    intro hlt
    refine ts_wp_ld32_z rfl (ts_ld_trc hm3a htrc_ot_lt) <|
      ts_wp_st32_z (ts_st_trc hm3a _ htrc_lit_lt) fun m4 hm4 => head_wp_jump rfl rfl ?_
    obtain ⟨hbe, hmeas⟩ := tarjan_back_edge hb0 hwat hd3 hdsp_pos
      (by rw [← hpos_get]; exact hp1) (by rw [← hlit_get]; exact hedge) htmk_pos rfl
      (by rw [← hlit_get, List.getElem?_eq_getElem htrc_ot_lt, Option.getD_some,
            List.getElem?_eq_getElem htrc_lit_lt, Option.getD_some]; exact hlt)
      (by rw [← hlit_get]; exact hslc_b1)
    dsimp only [Arg.val] at hm4
    rw [← Option.getD_some (a := vs3.tarjan_reach[ot.toNat]'htrc_ot_lt) (b := 0#32),
      ← List.getElem?_eq_getElem htrc_ot_lt] at hm4
    exact hJs3 m4 ⟨h3, _, hdsp_pos, by rw [← hlit_get] at hbe; exact hbe,
      by rw [← hlit_get] at hmeas; exact hmeas, tsHeap_open hm4⟩

/-- AST for the node-finish/SCC-pop step inside `kissat_determine_representatives`. -/
public noncomputable abbrev tarjanDfsPopAst (hp : BitVec 64) (h0 : FullHdr)
    (Jloop : Cont [i32, i64, Ty.bool, i64])
    (root : BitVec 64) (reached rch : BitVec 32) (s_ticks : BitVec 64) (failb : Bool)
    (dsp1 : BitVec 64) (lit rlit : BitVec 32) : Expr Val Cont [i64] :=
  tarjanDfsPopSub hp h0.tarjan_mark h0.tarjan_reach h0.work_stk2 root (reached + 1#32)
    (Jloop, ()) rch failb lit rlit s_ticks dsp1

private theorem tarjan_dfs_pop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : SubstExtraFrame} {P_w : List (List Nat) → List (BitVec 32) → List (BitVec 32) → Prop}
    (hF : TarjanExtraFrameOk F)
    (hPop : Γ.Has "kissat_tarjan_pop_scc" (tarjanPopSccSpecWith F P_w))
    {F_cur : List (List Nat)} {ar : List (BitVec 32)} {hp : BitVec 64}
    {h0 h3 : FullHdr} {vs0 vs3 : ArrVals} {R : Mem 64 → Prop} {m3 : Mem 64}
    {root dsp dsp1 s_ticks : BitVec 64} {reached rch lit rlit : BitVec 32} {failb : Bool}
    {Jloop : Cont [i32, i64, Ty.bool, i64]}
    (hb0 : DenseHdrBounds h0) (hPw : P_w F_cur vs0.watch_vec vs0.watch_stk)
    (hwat : WatchesInv F_cur h0.cur_vars.toNat h0.arena_len.toNat h0.wlen.toNat
      ar vs0.watch_vec vs0.watch_stk)
    (hd3 : TarjanDfsInv F_cur ar h0 h3 vs0 vs3 root.toNat (reached.toNat + 1) rch.toNat dsp.toNat)
    (hdsp_pos : 0 < dsp.toNat) (hdsp1 : dsp1.toNat = dsp.toNat - 1)
    (hrt_lt : root.toNat < 2 * h0.cur_vars.toNat) (hr1 : (reached + 1#32).toNat = reached.toNat + 1)
    (hlit_get : lit = vs3.work_stk2[dsp.toNat - 1]?.getD 0#32)
    (hrlit_eq : rlit = vs3.tarjan_reach[lit.toNat]?.getD 0#32)
    (hpos_ge : watchSize vs0.watch_vec (lit.toNat ^^^ 1) ≤
      (vs3.wsort[dsp.toNat - 1]?.getD 0#32).toNat)
    (hm3 : tsHeap F hp h0 h3 vs3 vs3.wsort vs3.work_stk1 vs3.work_stk2
      vs3.tarjan_mark vs3.tarjan_reach R m3)
    (hJ3 : ∀ n' ys m', n' < TarjanDfsInv.measure h0 vs0 vs3 rch.toNat dsp.toNat →
      tsDfsPost F F_cur ar hp h0 vs0 R root.toNat reached.toNat ys.1 ys.2.2.2.1 n' m' →
      Jloop ys m') :
    wp Γ Q X (tarjanDfsPopAst hp h0 Jloop root reached rch s_ticks failb dsp1 lit rlit) m3 := by
  let Ppop := tsPopPost F F_cur ar hp h0 vs0 vs3 R root.toNat reached.toNat rch.toNat dsp.toNat
  have hcv_le := hb0.cur_vars_le; have hcv3 := (tarjanHdrEq_denseFrame hd3.hdr_eq).cur_vars
  have hmv3 := tarjanHdrEq_max_vars hd3.hdr_eq
  have hlit_lt : lit.toNat < 2 * h0.cur_vars.toNat :=
    hlit_get.symm ▸ hd3.dv_lt (i := dsp.toNat - 1) (Nat.sub_lt hdsp_pos (by decide))
  have htmk_lit_lt := ts_tmk_lt hd3 hcv_le hlit_lt; have htrc_lit_lt := ts_trc_lt hd3 hcv_le hlit_lt
  unfold tarjanDfsPopAst
  refine wp_join_group (ts := [Ty.bool]) (fun _ mj => Ppop mj) ?_ ?_
  · rintro _ ⟨failb', ⟨⟩⟩ mj ⟨h4, vs4, hbase4, hdfs4, hmj⟩; clear hm3
    refine head_wp_jump rfl rfl ?_
    by_cases hinc40 : h4.inconsistent = 0#64
    · obtain ⟨hd4, hm4, htop4⟩ := hdfs4 hinc40
      exact hJ3 _ (rch, s_ticks, failb', dsp1, ()) mj hm4
        ⟨h4, vs4, hbase4, fun _ =>
          ⟨hdsp1.symm ▸ rfl, hdsp1.symm ▸ hd4, fun h => htop4 (hdsp1 ▸ h)⟩, hmj⟩
    · exact hJ3 0 (rch, s_ticks, failb', dsp1, ()) mj (TarjanDfsInv.measure_pos hdsp_pos)
        ⟨h4, vs4, hbase4, fun h => absurd h hinc40, hmj⟩
  intro Js hJs
  refine ts_wp_ld32_z rfl (ts_ld_tmk hm3 htmk_lit_lt) <| ts_jnz_ne ?_ ?_
  · intro hne
    have htrc_self : vs3.tarjan_reach[lit.toNat]'htrc_lit_lt = rlit := by
      have h1 := hrlit_eq; rw [List.getElem?_eq_getElem htrc_lit_lt, Option.getD_some] at h1
      exact h1.symm
    have hne_tmk : rlit.toNat ≠ (vs3.tarjan_mark[lit.toNat]?.getD 0#32).toNat := by
      rw [List.getElem?_eq_getElem htmk_lit_lt, Option.getD_some]
      exact fun heq => hne (BitVec.eq_of_toNat_eq heq)
    obtain ⟨hdsp_gt1, hnr⟩ := tarjan_pop_nonroot (rlit := rlit) hb0 hwat hd3 hdsp_pos
      (hlit_get.symm ▸ hrlit_eq) (hlit_get.symm ▸ hpos_ge) (hlit_get.symm ▸ hne_tmk)
    refine ts_wp_st32_z (ts_st_trc hm3 rlit htrc_lit_lt) fun m3' hm3' => ?_
    rw [← htrc_self, List.set_getElem_self htrc_lit_lt] at hm3'
    refine wp_join0 Ppop (fun _ mj hpost => head_wp_jump rfl rfl (hJs (failb, ()) mj hpost)) ?_
    intro Js2 hJs2
    have hdsp1_pos : 0 < dsp1.toNat := hdsp1.symm ▸ Nat.sub_pos_of_lt hdsp_gt1
    have hdsp2 : (dsp1 - 1#64).toNat = dsp.toNat - 2 := by
      rw [Common.bv64_sub1_toNat hdsp1_pos, hdsp1, Nat.sub_sub]
    have hdsp_sub2_lt := Nat.sub_lt (Nat.lt_trans (by decide : 0 < 1) hdsp_gt1) (by decide : 0 < 2)
    have hdv_sub2_lt := ts_stk2_lt hd3 hcv_le (Nat.lt_of_lt_of_le hdsp_sub2_lt
      (Nat.le_trans hd3.dsp_le (Nat.le_trans hd3.top_le hd3.reached_le)))
    refine ts_jnz_ugt ?_ fun hle0 => absurd hdsp1_pos (Nat.not_lt.mpr hle0)
    intro _
    refine head_wp_sub rfl rfl <| ts_wp_ld32 hdsp2 (ts_ld_stk2 hm3' hdv_sub2_lt) ?_
    let par := vs3.work_stk2[dsp.toNat - 2]'hdv_sub2_lt
    have hpar_eq : par = vs3.work_stk2[dsp.toNat - 2]?.getD 0#32 := by
      rw [List.getElem?_eq_getElem hdv_sub2_lt, Option.getD_some]
    have htrc_par_lt := ts_trc_lt hd3 hcv_le (hpar_eq.symm ▸ hd3.dv_lt (i := dsp.toNat - 2)
      hdsp_sub2_lt)
    refine wp_join0 Ppop (fun _ mj hpost => head_wp_jump rfl rfl (hJs2 mj hpost)) ?_
    intro Js3 hJs3
    refine ts_wp_ld32_z rfl (ts_ld_trc hm3' htrc_par_lt) <| ts_jnz_ult ?_ ?_
    · intro hlt
      refine ts_wp_st32_z (ts_st_trc hm3' rlit htrc_par_lt) fun m4 hm4 => head_wp_jump rfl rfl ?_
      obtain ⟨hd4, hm4_lt⟩ := hnr true (fun _ => hpar_eq.symm ▸ by
        rw [List.getElem?_eq_getElem htrc_par_lt, Option.getD_some]; exact hlt)
        (fun h => by cases h)
      rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), ← hpar_eq] at hd4 hm4_lt
      exact hJs3 m4 ⟨h3, _, hd4.toBase, fun _ =>
        ⟨hd4, hm4_lt, fun h => absurd h (Nat.ne_of_gt (Nat.sub_pos_of_lt hdsp_gt1))⟩, hm4⟩
    · intro hge
      obtain ⟨hd4, hm4_lt⟩ := hnr false (fun h => by cases h) (fun _ => hpar_eq.symm ▸ by
        rw [List.getElem?_eq_getElem htrc_par_lt, Option.getD_some]; exact hge)
      rw [ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true)] at hd4 hm4_lt
      exact head_wp_jump rfl rfl <| hJs3 m3' ⟨h3, vs3, hd4.toBase, fun _ =>
        ⟨hd4, hm4_lt, fun h => absurd h (Nat.ne_of_gt (Nat.sub_pos_of_lt hdsp_gt1))⟩, hm3'⟩
  · intro heq
    have hr_eq_bv : rlit = vs3.tarjan_mark[lit.toNat]?.getD 0#32 := by
      rw [List.getElem?_eq_getElem htmk_lit_lt, Option.getD_some]; exact heq
    obtain ⟨k0, hk0_lt, hk0_bv, hk0_uniq, hk0_zero, hk0_eqv, hmr_reach⟩ :=
      tarjan_root_call_facts hb0 hwat hd3 hdsp_pos hrt_lt hr1 hlit_get hrlit_eq hpos_ge hr_eq_bv
    refine wp_join_group (ts := [i32])
      (fun p mj =>
        (p.fst ≠ 0xFFFFFFFF#32 →
          (∀ j, k0 ≤ j → j < h3.tmp_cnt.toNat → BinReach (cnfOfClauses F_cur)
            (BitVec.setWidth 32 root).toNat (vs3.work_stk1[j]?.getD 0#32).toNat) ∧
          (∀ l < 2 * h0.cur_vars.toNat, p.fst.toNat ≤ (vs3.tarjan_mark[l]?.getD 0#32).toNat →
            BinReach (cnfOfClauses F_cur) (BitVec.setWidth 32 root).toNat l)) ∧
        TarjanSccOpen F hp h0 h3 vs3 R mj) ?_ ?_
    · rintro _ ⟨mr, ⟨⟩⟩ mj ⟨hmr, hmj⟩
      refine wp_join_group (ts := [Ty.bool]) (fun _ mk => Ppop mk)
        (fun _ ⟨b, ⟨⟩⟩ mk hpost => head_wp_jump rfl rfl (hJs (b, ()) mk hpost)) ?_
      intro Js3 hJs3
      have hk0_nat : (vs3.work_stk1[k0]?.getD 0#32).toNat = lit.toNat := by rw [hk0_bv, ← hlit_get]
      have htop_le := Nat.le_trans hd3.top_le hd3.reached_le
      refine head_wp_trunc rfl (by decide) <|
        head_wp_call (vs := (hp, BitVec.setWidth 32 root, lit, mr, ())) rfl <|
        hPop _ _ _ _ ⟨F_cur, h3, vs3, k0, R, tarjanHdrEq_bounds hd3.hdr_eq hb0, hd3.len_ok,
          hd3.wvec_eq.symm ▸ hd3.wstk_eq.symm ▸ hPw, hd3.inc0,
          by rw [hcv3, BitVec.toNat_setWidth, Nat.mod_eq_of_lt
              (Nat.lt_trans (ts_lt_2mv hcv_le hrt_lt) (ts_2mv_lt_u32 hb0.max_vars_lt))]
             exact hrt_lt,
          hcv3.symm ▸ hlit_lt, hcv3.symm ▸ htop_le, hmv3.symm ▸ hd3.rsz_le, hk0_lt,
          hlit_get.symm ▸ hk0_bv, fun j h1 h2 => hlit_get.symm ▸ hk0_uniq j h1 h2,
          fun j hj => hcv3.symm ▸ hd3.scc_lt j hj, fun j h1 h2 => hlit_get.symm ▸ hk0_eqv j h1 h2,
          hcv3.symm ▸ hd3.partial_repr, hcv3.symm ▸ hd3.units_ok, hcv3.symm ▸ hmr,
          tarjanScc_mem_close hF hd3.hdr_eq hmj, ?_⟩
      intro _ inc' rsz' repr' trc' units' m4 _ _ hrp' htr' hun' hrsz' hpr' hus' _ hinc_u hinc_e hm4
      let h4 := ((h3.set_tmp_cnt (BitVec.ofNat 64 k0)).set_res_sz rsz').set_inconsistent inc'
      let vs4 : ArrVals := { vs3 with repr := repr', tarjan_reach := trc', shrink_stk := units' }
      have heq4 := tarjanHdrEq_set_inconsistent (tarjanHdrEq_set_res_sz
        (tarjanHdrEq_set_tmp_cnt hd3.hdr_eq (BitVec.ofNat 64 k0)) rsz') inc'
      have hlen4 : ArrLensOk h4 tarjanSccArrs vs4 := tarjan_arrLensOk_upd hd3.hdr_eq heq4 hd3.len_ok
        (by rw [hrp']; exact (hd3.len_ok .repr (by decide)).symm) rfl
        (by rw [htr']; exact (hd3.len_ok .tarjan_reach (by decide)).symm) rfl rfl rfl
        (by rw [hun']; exact (hd3.len_ok .shrink_stk (by decide)).symm) rfl rfl rfl
      have htop4 : h4.tmp_cnt.toNat = k0 := by
        change (BitVec.ofNat 64 k0).toNat = k0
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (ts_lt_2mv hcv_le
          (Nat.lt_of_lt_of_le hk0_lt htop_le)) (Nat.lt_trans (ts_2mv_lt_u32 hb0.max_vars_lt)
          (by decide : 2 ^ 32 < 2 ^ 64)))]
      have hpost : Ppop m4 :=
        ⟨h4, vs4, ⟨heq4, hlen4, hd3.flags_eq, hd3.wvec_eq, hd3.wstk_eq, hmv3 ▸ hrsz',
          hcv3 ▸ hpr', hcv3 ▸ hus', hinc_u⟩,
         fun h40 => by
           obtain ⟨hset, hkeep⟩ := hinc_e h40
           obtain ⟨hd4, hm4_lt⟩ := tarjan_pop_root_after hd3 hdsp_pos hk0_lt
             (by rw [hk0_nat, ← hlit_get]) heq4 htop4 hlen4 h40 (hmv3 ▸ hrsz')
             (hcv3 ▸ hpr') (hcv3 ▸ hus') rfl rfl rfl rfl rfl rfl rfl
             (fun j h1 h2 => (hset j h1 h2).2) (fun l hl hall => (hkeep l (hcv3.symm ▸ hl) hall).2)
           exact ⟨hd4, hm4_lt, fun hz => htop4 ▸ hk0_zero (by
             have h1 := Nat.sub_add_cancel hdsp_pos; rw [hz] at h1; exact h1.symm)⟩,
         tarjanScc_mem_open hF heq4 hm4⟩
      exact head_wp_jnz rfl (fun _ => head_wp_jump rfl rfl (hJs3 (true, ()) m4 hpost))
        (fun _ => head_wp_jump rfl rfl (hJs3 (failb, ()) m4 hpost))
    · intro _ hMr
      exact head_wp_jnz rfl
        (fun _ => head_wp_jump rfl rfl (hMr (0xFFFFFFFF#32, ()) m3 ⟨fun h => absurd rfl h, hm3⟩))
        (fun _ => head_wp_jump rfl rfl (hMr (reached + 1#32, ()) m3 ⟨hmr_reach, hm3⟩))

/-! ## 4. Main Inner DFS Loop Theorem -/

/-- Full AST of the inner DFS loop in `kissat_determine_representatives`. -/
public noncomputable abbrev tarjanDfsLoopAst (hp : BitVec 64) (h0 : FullHdr)
    (Jskip : Cont [i32, i64]) (root : BitVec 64) (reached : BitVec 32) (s_ticks : BitVec 64) :
    Expr Val Cont [i64] :=
  tarjanDfsLoopSub hp (h0.cur_vars <<< 1) h0.tarjan_mark h0.tarjan_reach h0.work_stk1
    h0.work_stk2 h0.wsort h0.watch_vec h0.watch_stk h0.flags s_ticks root (Jskip, ())
    (reached + 1#32) (reached + 1#32)

/-- Soundness of the inner Tarjan DFS loop (`while (dsp > 0 && h->inconsistent == 0)`). -/
public theorem tarjan_dfs_loop {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : SubstExtraFrame} {P_w : List (List Nat) → List (BitVec 32) → List (BitVec 32) → Prop}
    (hF : TarjanExtraFrameOk F)
    (hPop : Γ.Has "kissat_tarjan_pop_scc" (tarjanPopSccSpecWith F P_w))
    {F_cur : List (List Nat)} {ar : List (BitVec 32)} {hp : BitVec 64}
    {h0 h_init : FullHdr} {vs0 vs_init : ArrVals} {R : Mem 64 → Prop} {m_init : Mem 64}
    {root s_ticks : BitVec 64} {reached : BitVec 32} {Jskip : Cont [i32, i64]}
    (hb0 : DenseHdrBounds h0) (hPw : P_w F_cur vs0.watch_vec vs0.watch_stk)
    (hwat0 : WatchesInv F_cur h0.cur_vars.toNat h0.arena_len.toNat h0.wlen.toNat
      ar vs0.watch_vec vs0.watch_stk)
    (hnl_eq : (h0.cur_vars <<< 1#64).toNat = 2 * h0.cur_vars.toNat)
    (hrt_lt : root.toNat < 2 * h0.cur_vars.toNat)
    (hr1 : (reached + 1#32).toNat = reached.toNat + 1)
    (hd_init : TarjanDfsInv F_cur ar h0 h_init vs0 vs_init root.toNat (reached.toNat + 1)
      (reached.toNat + 1) 1)
    (hm_init : TarjanSccOpen F hp h0 h_init vs_init R m_init)
    (hSkip : ∀ (rch' : BitVec 32) (st' : BitVec 64) mj,
      (∃ h' vs', TarjanLoopBase F_cur h0 h' vs0 vs' ∧
        (h'.inconsistent = 0#64 → h'.tmp_cnt.toNat = 0 ∧
          TarjanDfsInv F_cur ar h0 h' vs0 vs' 0 1 rch'.toNat 0) ∧
        TarjanSccOpen F hp h0 h' vs' R mj) →
      Jskip (rch', st', ()) mj) :
    wp Γ Q X (tarjanDfsLoopAst hp h0 Jskip root reached s_ticks) m_init := by
  have hcv_le := hb0.cur_vars_le; have hwle0 := hb0.wlen_le
  unfold tarjanDfsLoopAst
  refine wp_loop_group (ts := [i32, i64, Ty.bool, i64])
    (fun n p m3 => tsDfsPost F F_cur ar hp h0 vs0 R root.toNat reached.toNat
      p.fst p.snd.snd.snd.fst n m3) ?_ ?_
  · rintro J3 n ⟨rch, st, failb, dsp, ⟨⟩⟩ m3 hJ3 ⟨h3, vs3, hbase3, hdfs3, hm3⟩
    clear hm_init hd_init
    have hm3h : tsHeap F hp h0 h3 vs3 vs3.wsort vs3.work_stk1 vs3.work_stk2
        vs3.tarjan_mark vs3.tarjan_reach R m3 := hm3
    have hmv3 := tarjanHdrEq_max_vars hbase3.1
    have hwcap3 : h3.wcap = h0.wcap :=
      congrArg FullHdrCfg.wcap (tarjanHdrEq_denseFrame hbase3.1).cfg
    have hwv_l : vs3.watch_vec.length = 4 * h0.max_vars.toNat :=
      hmv3 ▸ hbase3.2.1 .watch_vec (by decide)
    have hws_l : vs3.watch_stk.length = h0.wcap.toNat := hwcap3 ▸ hbase3.2.1 .watch_stk (by decide)
    refine ts_jnz_ugt ?_ fun hle => head_wp_jump rfl rfl <|
      have hdsp0 := Nat.eq_zero_of_le_zero hle
      hSkip rch st m3 ⟨h3, vs3, hbase3, fun h30 =>
        let ⟨_, hd3, htop3⟩ := hdfs3 h30; ⟨htop3 hdsp0, hd3.reset_empty (htop3 hdsp0)⟩, hm3⟩
    intro hdsp_pos
    refine ts_wp_hdr (by decide) h3.slice_inconsistent hm3h <| ts_jnz_eq ?_ fun hne =>
      head_wp_jump rfl rfl <| hSkip rch st m3 ⟨h3, vs3, hbase3, fun h0' => absurd h0' hne, hm3⟩
    intro hinc30; obtain ⟨rfl, hd3, _⟩ := hdfs3 hinc30
    have hdsp_sub := Common.bv64_sub1_toNat hdsp_pos
    have hdsp_m1_lt : dsp.toNat - 1 < 2 * h0.cur_vars.toNat :=
      Nat.lt_of_lt_of_le (Nat.sub_lt hdsp_pos (by decide))
        (Nat.le_trans hd3.dsp_le (Nat.le_trans hd3.top_le hd3.reached_le))
    have hlt_stk2 := ts_stk2_lt hd3 hcv_le hdsp_m1_lt
    have hlt_wsort := ts_wsort_lt hd3 hcv_le hdsp_m1_lt
    refine head_wp_sub rfl rfl <| ts_wp_ld32 hdsp_sub (ts_ld_stk2 hm3h hlt_stk2) ?_
    let lit := vs3.work_stk2[dsp.toNat - 1]'hlt_stk2
    let nl := lit.toNat ^^^ 1
    let off := watchOff vs0.watch_vec nl
    have hlit_get : lit = vs3.work_stk2[dsp.toNat - 1]?.getD 0#32 := by
      simp only [lit, List.getElem?_eq_getElem hlt_stk2, Option.getD_some]
    have hlit_lt : lit.toNat < 2 * h0.cur_vars.toNat :=
      hlit_get.symm ▸ hd3.dv_lt (i := dsp.toNat - 1) (Nat.sub_lt hdsp_pos (by decide))
    have hnl_lt := Common.nat_xor1_lt hlit_lt
    have hnl_toNat : ((lit ^^^ 1#32).setWidth 64).toNat = nl := by
      rw [bv32_setWidth64_toNat, bv32_xor1_toNat]
    have hshl : ((lit ^^^ 1#32).setWidth 64 <<< (1 : Nat)).toNat = 2 * nl := by
      rw [Common.bv64_shl1_nat_toNat (hnl_toNat.symm ▸
        Nat.lt_trans (ts_2l_lt_4mv hcv_le hnl_lt) (ts_4mv_lt_u64 hb0.max_vars_lt)), hnl_toNat]
    have hshl1 : ((lit ^^^ 1#32).setWidth 64 <<< (1 : Nat) + 1#64).toNat = 2 * nl + 1 := by
      rw [Common.bv64_shl1_nat_add1_toNat (hnl_toNat.symm ▸
        Nat.lt_trans (ts_2l_add1_lt_4mv hcv_le hnl_lt) (ts_4mv_lt_u64 hb0.max_vars_lt)), hnl_toNat]
    have hlt_wv0 : 2 * nl < vs3.watch_vec.length := hwv_l.symm ▸ ts_2l_lt_4mv hcv_le hnl_lt
    have hlt_wv1 : 2 * nl + 1 < vs3.watch_vec.length := hwv_l.symm ▸ ts_2l_add1_lt_4mv hcv_le hnl_lt
    refine head_wp_xor rfl rfl <| head_wp_sub rfl rfl <|
      ts_wp_ld32 hdsp_sub (ts_ld_l4 hm3h fun a => ts_ld_l2 a (ts_ld_r hlt_wsort)) ?_
    let pos32 := vs3.wsort[dsp.toNat - 1]'hlt_wsort
    have hpos_get : pos32 = vs3.wsort[dsp.toNat - 1]?.getD 0#32 := by
      dsimp only [pos32]; rw [List.getElem?_eq_getElem hlt_wsort, Option.getD_some]
    refine head_wp_zext rfl (by decide) <| head_wp_sext rfl (by decide) <|
      head_wp_shl_imm (c := 1) rfl (by decide) <| ts_wp_ld32 hshl (ts_ld_wvec hm3h hlt_wv0) <|
      head_wp_zext rfl (by decide) <| head_wp_zext rfl (by decide) <|
      head_wp_sext rfl (by decide) <| head_wp_shl_imm (c := 1) rfl (by decide) <|
      head_wp_add rfl rfl <| ts_wp_ld32 hshl1 (ts_ld_wvec hm3h hlt_wv1) ?_
    have hoff_eq : (vs3.watch_vec[2 * nl]'hlt_wv0).toNat = off := by
      unfold off watchOff; rw [← hd3.wvec_eq, List.getElem?_eq_getElem hlt_wv0, Option.getD_some]
    have hsz_eq : (vs3.watch_vec[2 * nl + 1]'hlt_wv1).toNat = watchSize vs0.watch_vec nl := by
      unfold watchSize; rw [← hd3.wvec_eq, List.getElem?_eq_getElem hlt_wv1, Option.getD_some]
    have hsb := hwat0.layout.bounds nl hnl_lt
    refine wp_join_group (ts := [i64]) (fun _ m => m3 = m) ?_ ?_
    · rintro _ ⟨st1, ⟨⟩⟩ m hm_eq; subst hm_eq
      refine ts_jnz_ult ?_ ?_
      · intro hpos_lt_raw
        have hpos_lt : pos32.toNat < watchSize vs0.watch_vec nl := hsz_eq ▸ hpos_lt_raw
        have hidx_lt : off + pos32.toNat < vs3.watch_stk.length :=
          hws_l.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hpos_lt _) (Nat.le_trans hsb hwle0)
        have hidx_sum : ((vs3.watch_vec[2 * nl]'hlt_wv0).setWidth 64 + pos32.setWidth 64).toNat =
            off + pos32.toNat := by
          rw [BitVec.toNat_add, bv32_setWidth64_toNat, bv32_setWidth64_toNat, hoff_eq,
            Nat.mod_eq_of_lt (Nat.lt_trans (hws_l ▸ hidx_lt)
              (Nat.lt_trans hb0.wcap_lt (by decide)))]
        have hpos_add2 : pos32.toNat + 2 < 2 ^ 32 :=
          Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_trans (Nat.le_of_lt hpos_lt)
            (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans hsb hwle0))) 2)
            (Nat.lt_trans (Nat.add_lt_add_right hb0.wcap_lt 2) (by decide))
        refine head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
          ts_wp_ld32 hidx_sum (ts_ld_l4 hm3h fun a => ts_ld_l4 a (ts_ld_r hidx_lt)) <|
          head_wp_and rfl rfl <| ts_jnz_eq ?_ ?_
        · intro hflag0_raw
          have hflag0 : (vs0.watch_stk[off + pos32.toNat]?.getD 0#32 &&& 0x80000000#32) = 0#32 := by
            rw [← hd3.wstk_eq, List.getElem?_eq_getElem hidx_lt, Option.getD_some]; exact hflag0_raw
          refine head_wp_sub rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
            head_wp_add rfl rfl <|
            ts_wp_st32_raw hdsp_sub (ts_st_wsort hm3h (pos32 + 2#32) hlt_wsort) fun m4 hm4 =>
            head_wp_jump rfl rfl ?_
          obtain ⟨hd4, hm4_lt⟩ := tarjan_nb_slice_prep hb0 hd3 hdsp_pos hlit_get
            hpos_get hpos_lt hflag0 (bv32_add2_toNat hpos_add2)
          exact hJ3 _ (rch, st1, failb, dsp, ()) m4 hm4_lt
            ⟨h3, _, hd4.toBase, fun _ => ⟨rfl, hd4, fun h => absurd h (Nat.ne_of_gt hdsp_pos)⟩, hm4⟩
        · intro hflag1_raw
          have hflag1 : (vs0.watch_stk[off + pos32.toNat]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32 := by
            rw [← hd3.wstk_eq, List.getElem?_eq_getElem hidx_lt, Option.getD_some]; exact hflag1_raw
          have hw0_eq : vs0.watch_stk[off + pos32.toNat]? =
              some (vs3.watch_stk[off + pos32.toNat]'hidx_lt) := by
            rw [← hd3.wstk_eq, List.getElem?_eq_getElem hidx_lt]
          refine head_wp_sub rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
            head_wp_add rfl rfl <|
            ts_wp_st32_raw hdsp_sub (ts_st_wsort hm3h (pos32 + 1#32) hlt_wsort) fun m3a hm3a =>
            head_wp_and rfl rfl ?_
          exact tarjan_dfs_nb_wp (Γ := Γ) (Q := Q) (X := X) (s_ticks := st1) (failb := failb)
            hb0 hnl_eq hwat0 hd3 hdsp_pos hlit_get hpos_get hpos_lt hflag1
            (bv32_add1_bv_toNat (Nat.lt_trans (Nat.lt_succ_self _) hpos_add2)) hw0_eq hm3a hJ3
      · intro hpos_ge_raw
        have hpos_ge : watchSize vs0.watch_vec nl ≤ (vs3.wsort[dsp.toNat - 1]?.getD 0#32).toNat :=
          hpos_get.symm ▸ hsz_eq ▸ hpos_ge_raw
        have htrc_lit_lt := ts_trc_lt hd3 hcv_le hlit_lt
        refine ts_wp_ld32_z rfl (ts_ld_trc hm3h htrc_lit_lt) <| head_wp_add rfl rfl ?_
        have hrlit_eq : vs3.tarjan_reach[lit.toNat]'htrc_lit_lt =
            vs3.tarjan_reach[lit.toNat]?.getD 0#32 := by
          rw [List.getElem?_eq_getElem htrc_lit_lt, Option.getD_some]
        refine wp_join_group (ts := [i64]) (fun _ m' => m3 = m') ?_
          fun _ hJsd => ts_wp_ticks_delta fun x => hJsd (x, ()) m3 rfl
        rintro _ ⟨st_d, ⟨⟩⟩ m' hm'_eq; subst hm'_eq
        exact head_wp_add rfl rfl <| head_wp_sub rfl rfl <|
          tarjan_dfs_pop_wp (s_ticks := st1 + 1#64 + st_d) hF hPop hb0 hPw hwat0 hd3
            hdsp_pos hdsp_sub hrt_lt hr1 hlit_get hrlit_eq hpos_ge hm3h hJ3
    · intro _ hJst1
      refine ts_jnz_eq ?_ fun _ => head_wp_jump rfl rfl (hJst1 _ m3 rfl)
      intro _
      refine head_wp_add rfl rfl <| wp_join_group (ts := [i64]) (fun _ m => m3 = m) ?_
        fun _ hJd => ts_wp_ticks_delta fun x => hJd (x, ()) m3 rfl
      rintro _ ⟨_, ⟨⟩⟩ m hm_eq; subst hm_eq
      exact head_wp_add rfl rfl <| head_wp_jump rfl rfl (hJst1 _ m3 rfl)
  · intro _ hJ3
    exact head_wp_jump rfl rfl <| hJ3 _ (reached + 1#32, s_ticks, false, 1#64, ()) m_init
      ⟨h_init, vs_init, hd_init.toBase, fun _ =>
        ⟨rfl, by rw [hr1]; exact hd_init, fun h => by cases h⟩, hm_init⟩

end LeanQbe.T.Examples.Kissat.Proofs.Substitute
