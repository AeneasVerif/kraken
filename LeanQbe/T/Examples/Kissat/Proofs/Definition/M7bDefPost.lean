/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Definition.M7bDefScan
public import LeanQbe.T.Logic.FrameCalc
public import LeanQbe.T.Logic.FrameCalc.Std.C0
public import LeanQbe.T.Logic.MemLemmas

/-!
# Post-Scan Invariant & FrameCalc Lemmas (`Proofs.Definition.M7bDefPost`)

Zero `Src.*`, zero `Proof.*`, zero `FullMem`, zero `public section`,
`set_option framecalc.check true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Spec.Definition

private theorem m7b_frame_step_P {P F1 F2 R : Mem 64 → Prop} (hF : ∀ m1, F1 m1 → F2 m1)
    {m : Mem 64} (hm : (P ⋆ F1 ⋆ R) m) : (P ⋆ F2 ⋆ R) m := by
  rw [sep_iff] at hm ⊢
  rcases hm with ⟨m1, m2, hu1, hd1, hmPF, hR⟩
  rw [sep_iff] at hmPF
  rcases hmPF with ⟨m3, m4, hu2, hd2, hmP, hmF⟩
  refine ⟨m1, m2, hu1, hd1, ?_, hR⟩
  rw [sep_iff]
  exact ⟨m3, m4, hu2, hd2, hmP, hF _ hmF⟩

/-- Exit state invariant once the scan loops and `tarjan_mark` clearing complete. -/
@[expose] public def M7bSlabInv
    (Post : List (List Nat) → (FullHdr × ArrVals) → (FullHdr × ArrVals) → Prop)
    (F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop)
    (F_cur : List (List Nat)) (hp : BitVec 64) (h0 : FullHdr) (vs0 : ArrVals)
    (R : Mem 64 → Prop) (fuel : BitVec 64)
    (tmp exp tmk scrPre slab : List (BitVec 32)) (m : Mem 64) : Prop :=
  let h := h0.set_fuel fuel
  let vs :=
    { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk,
               scratch_buf := scrPre ++ slab }
  fuel.toNat ≤ h0.fuel.toNat ∧
  K6BufOk slab ∧
  scrPre.length = k6Base ∧ (scrPre ++ slab).length = h0.scratch_cap.toNat ∧
  tmp.length = h0.max_vars.toNat ∧ exp.length = 2 * h0.max_vars.toNat ∧
  tmk.length = 2 * h0.max_vars.toNat ∧
  TmkZeroArr tmk h0.cur_vars.toNat ∧
  Post F_cur (h0, vs0) (h, vs) ∧
  ((∀ i, (i < 1024 ∨ i = 1059) → (scrPre ++ slab)[i]? = vs0.scratch_buf[i]?) ∧
    (slab[khOrigNc]?.getD 0#32).toNat ≤ (slab[khNc]?.getD 0#32).toNat ∧
    ∀ cid < (slab[khOrigNc]?.getD 0#32).toNat,
      (slab[2400 + cid]?.getD 0#32 &&& 1023#32).toNat < 512) ∧
  (Eq (h.At hp) ⋆ array (t := i32) h0.scratch_buf scrPre ⋆
    array (t := i32) (h0.scratch_buf + 4384#64) slab ⋆
    ArrSet h (defUnitArrs.filter (· ≠ .scratch_buf)) vs ⋆ F hp h vs ⋆ R) m

public theorem m7b_trivial_mark_exit
    {Post : List (List Nat) → (FullHdr × ArrVals) → (FullHdr × ArrVals) → Prop}
    (hPost : DefUnitPostOps Post)
    {F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop}
    (hF : DefUnitFrameOps F)
    {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr} {vs0 : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    {tmp exp tmk scr : List (BitVec 32)} {widx bit np nn : BitVec 32}
    (hl : DefArrLensOk h defUnitArrs vs0)
    (htmk_len : tmk.length = 2 * h.max_vars.toNat)
    (hexp_len : exp.length = 2 * h.max_vars.toNat)
    (htmp_len : tmp.length = h.max_vars.toNat)
    (hscr_len : scr.length = h.scratch_cap.toNat)
    (hpres : ∀ i, (i < 1024 ∨ i = 1059) → scr[i]? = vs0.scratch_buf[i]?)
    (htmk_z : TmkZeroArr tmk h.cur_vars.toNat)
    (hwidx : 1024 ≤ widx.toNat ∧ widx.toNat < k6Base ∧ widx.toNat ≠ 1059)
    (hnp : np.toNat ≤ m7NegOff) (hnn : nn.toNat ≤ m7NegOff)
    (hm :
      let scr1 := scr.set widx.toNat bit
      let scr2 := (scr1.set 1056 1#32).set 1057 1#32
      let vsOld :=
        { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk, scratch_buf := scr }
      (Eq (h.At hp) ⋆ array (t := i8) h.values vs0.values ⋆
        array (t := i32) h.tmp_lits tmp ⋆ array (t := i32) h.arena vs0.arena ⋆
        array (t := i32) h.wsort exp ⋆ array (t := i32) h.tarjan_mark tmk ⋆
        array (t := i32) h.scratch_buf scr2 ⋆
        ArrSet h (defUnitArrs.filter (· ∉ defExtractArrs)) vsOld ⋆ F hp h vsOld ⋆ R) m) :
    let scr1 := scr.set widx.toNat bit
    let scr2 := (scr1.set 1056 1#32).set 1057 1#32
    let vs2 := { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk, scratch_buf := scr2 }
    Post F_cur (h, vs0) (h, vs2) ∧
    TmkZeroArr vs2.tarjan_mark h.cur_vars.toNat ∧
    (∀ i < np.toNat, vs2.scratch_buf[i]? = vs0.scratch_buf[i]?) ∧
    (∀ j < nn.toNat, vs2.scratch_buf[m7NegOff + j]? = vs0.scratch_buf[m7NegOff + j]?) ∧
    (vs2.scratch_buf[1059]? = vs0.scratch_buf[1059]?) ∧
    (Eq (h.At hp) ⋆ ArrSet h defUnitArrs vs2 ⋆ F hp h vs2 ⋆ R) m := by
  intro scr1 scr2 vs2
  have hm7neg : m7NegOff = 512 := rfl
  have hscr2_len : scr2.length = h.scratch_cap.toNat := by
    simp only [scr2, scr1, List.length_set, hscr_len]
  have hpres2 : ∀ i, (i < 1024 ∨ i = 1059) → scr2[i]? = vs0.scratch_buf[i]? := fun i hi => by
    simp only [scr2, scr1]
    rw [List.getElem?_set_ne (by rcases hi with hi | rfl <;> omega),
      List.getElem?_set_ne (by rcases hi with hi | rfl <;> omega),
      List.getElem?_set_ne (by rcases hi with hi | rfl <;> omega)]
    exact hpres i hi
  have hhdr : h.set_fuel h.fuel = h := by cases h; rfl
  have hpost : Post F_cur (h, vs0) (h, vs2) := by
    have h1 := hPost.of_workScr (F := F_cur) (h := h) (vs := vs0)
      (fuel' := h.fuel) (tmp' := tmp) (wsort' := exp)
      (tmk' := tmk) (gu' := vs0.glue_used) (scr' := scr2)
      (Nat.le_refl _) htmp_len hexp_len htmk_len (hl .glue_used (by decide)) hscr2_len
    rwa [hhdr] at h1
  have hF1 : ∀ m1,
      F hp h { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk, scratch_buf := scr }
        m1 →
      F hp h vs2 m1 := fun m1 hm1 => by
    have h1 := hF.pres_workScr (hp := hp) (h := h)
      (vs := { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk, scratch_buf := scr })
      (fuel' := h.fuel) (tmp' := tmp) (wsort' := exp)
      (tmk' := tmk) (gu' := vs0.glue_used) (scr' := scr2)
      (Nat.le_refl _) htmp_len hexp_len htmk_len (hl .glue_used (by decide)) hscr2_len rfl hm1
    rwa [hhdr] at h1
  refine ⟨hpost, htmk_z, fun i hi => hpres2 i (Or.inl (by omega)),
    fun j hj => hpres2 (m7NegOff + j) (Or.inl (by omega)), hpres2 1059 (Or.inr rfl), ?_⟩
  have hm' := hm
  dsimp only at hm'
  rw [du_arrSet_congr_workScr] at hm'
  have hm'' := du_frame_step_scan hF1 (vs' := vs2) (by
    change (Eq (h.At hp) ⋆ array (t := i8) h.values vs0.values ⋆
      array (t := i32) h.tmp_lits tmp ⋆ array (t := i32) h.arena vs0.arena ⋆
      array (t := i32) h.wsort exp ⋆ array (t := i32) h.tarjan_mark tmk ⋆
      array (t := i32) h.scratch_buf scr2 ⋆
      ArrSet h (defUnitArrs.filter (· ∉ defExtractArrs)) vs2 ⋆
      F hp h { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk, scratch_buf := scr } ⋆
      R) m
    rw [du_arrSet_congr_workScr]; exact hm')
  exact du_mem_uncarve_scan hm''

public theorem m7b_k6BufOk_of_hdr22 {scr slab : List (BitVec 32)}
    {cap nc alen nunits acap : Nat} {nc32 al32 acap32 : BitVec 32}
    (hk6 : K6ScanInv scr cap nc alen nunits acap)
    (hnc32 : nc32 = BitVec.ofNat 32 nc) (hal32 : al32 = BitVec.ofNat 32 alen)
    (hacap32 : acap32 = BitVec.ofNat 32 acap)
    (hlen : slab.length = (scr.drop k6Base).length)
    (h_nc : slab[khNc]? = some nc32)
    (h_al : slab[khAlen]? = some al32)
    (h_ac : slab[khAcap]? = some acap32)
    (h_hi : ∀ j, 22 ≤ j → slab[j]? = (scr.drop k6Base)[j]?) :
    K6BufOk slab := by
  have hd : dimacsBound = 2 ^ 28 := rfl
  have hmin : m7DefMinCap = 8192 := rfl
  have hcap_lt : cap < 2 ^ 28 := hk6.2.2.1
  have hge : 8192 ≤ cap := hk6.2.1
  have hac_eq : acap = cap - 4008 := hk6.2.2.2.1
  have hnc_le : nc ≤ 128 := hk6.2.2.2.2.1
  have hal_le : alen ≤ acap := hk6.2.2.2.2.2.2.1
  have hlen0 : (scr.drop k6Base).length = cap - 1096 := by
    rw [List.length_drop, hk6.1]; rfl
  have hnc_v : (slab[khNc]?.getD 0#32).toNat = nc := by
    rw [h_nc, Option.getD_some, hnc32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hal_v : (slab[khAlen]?.getD 0#32).toNat = alen := by
    rw [h_al, Option.getD_some, hal32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hac_v : (slab[khAcap]?.getD 0#32).toNat = acap := by
    rw [h_ac, Option.getD_some, hacap32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨by rw [hlen, hlen0, hac_v]; omega, by rw [hlen, hlen0]; omega,
    by rw [hnc_v]; omega, by rw [hal_v, hac_v]; exact hal_le, fun cid hcid => ?_⟩
  rw [hnc_v] at hcid
  rw [hac_v]
  have hcl := hk6.2.2.2.2.2.2.2 cid hcid
  have heq_off : slab[1888 + cid]? = scr[k6Base + k6ClOff + cid]? := by
    rw [h_hi _ (by omega), List.getElem?_drop]; congr 1; unfold k6Base k6ClOff; omega
  have heq_meta : slab[2144 + cid]? = scr[k6Base + k6ClMeta + cid]? := by
    rw [h_hi _ (by omega), List.getElem?_drop]; congr 1; unfold k6Base k6ClMeta; omega
  dsimp only
  rw [heq_off, heq_meta]
  exact ⟨hcl.1, fun hne => absurd hcl.2 hne⟩

public theorem m7bSlabInv_init_of_scan
    {Post : List (List Nat) → (FullHdr × ArrVals) → (FullHdr × ArrVals) → Prop}
    (hPost : DefUnitPostOps Post)
    {F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop}
    (hF : DefUnitFrameOps F)
    {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr} {vs0 : ArrVals}
    {R : Mem 64 → Prop} {tmp exp tmk scr : List (BitVec 32)} {slab' : List (BitVec 32)}
    {m : Mem 64}
    (hl : DefArrLensOk h defUnitArrs vs0)
    (htmp_len : tmp.length = h.max_vars.toNat)
    (hexp_len : exp.length = 2 * h.max_vars.toNat)
    (htmk_len : tmk.length = 2 * h.max_vars.toNat)
    (hscr_len : scr.length = h.scratch_cap.toNat)
    (hcap : m7DefMinCap ≤ h.scratch_cap.toNat)
    (htmk_z : TmkZeroArr tmk h.cur_vars.toNat)
    (hpres : (∀ i, (i < 1024 ∨ i = 1059) → scr[i]? = vs0.scratch_buf[i]?) ∧
      ∀ cid < (slab'[khOrigNc]?.getD 0#32).toNat,
        (slab'[2400 + cid]?.getD 0#32 &&& 1023#32).toNat < 512)
    (hnc_le : (slab'[khOrigNc]?.getD 0#32).toNat ≤ (slab'[khNc]?.getD 0#32).toNat)
    (hk6' : K6BufOk slab') (hslab'_len : slab'.length = (scr.drop k6Base).length)
    (hm :
      let vsOld :=
        { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk, scratch_buf := scr }
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf (scr.take k6Base) ⋆
        array (t := i32) (h.scratch_buf + 4384#64) slab' ⋆
        ArrSet h (defUnitArrs.filter (· ≠ .scratch_buf)) vsOld ⋆ F hp h vsOld ⋆ R) m) :
    M7bSlabInv Post F F_cur hp h vs0 R h.fuel tmp exp tmk (scr.take k6Base) slab' m := by
  have hk6_le : k6Base ≤ scr.length := by unfold k6Base; unfold m7DefMinCap at hcap; omega
  have hpre_len : (scr.take k6Base).length = k6Base := List.length_take_of_le hk6_le
  have hfull_len : (scr.take k6Base ++ slab').length = h.scratch_cap.toNat := by
    rw [List.length_append, hpre_len, hslab'_len, List.length_drop, hscr_len]; omega
  have hpres' : (∀ i, (i < 1024 ∨ i = 1059) →
        (scr.take k6Base ++ slab')[i]? = vs0.scratch_buf[i]?) ∧
      (slab'[khOrigNc]?.getD 0#32).toNat ≤ (slab'[khNc]?.getD 0#32).toNat ∧
      ∀ cid < (slab'[khOrigNc]?.getD 0#32).toNat,
        (slab'[2400 + cid]?.getD 0#32 &&& 1023#32).toNat < 512 :=
    ⟨fun i hi => by
      rw [du_take_k6_pres (by rw [hscr_len, ← hfull_len, List.length_append, hpre_len]) i
        (by unfold k6Base; rcases hi with hi | rfl <;> omega)]
      exact hpres.1 i hi,
     hnc_le, hpres.2⟩
  have hhdr : h.set_fuel h.fuel = h := by cases h; rfl
  let vsNew : ArrVals :=
    { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk,
               scratch_buf := scr.take k6Base ++ slab' }
  have hpost : Post F_cur (h, vs0) (h.set_fuel h.fuel, vsNew) :=
    hPost.of_workScr (F := F_cur) (h := h) (vs := vs0)
      (fuel' := h.fuel) (tmp' := tmp) (wsort' := exp)
      (tmk' := tmk) (gu' := vs0.glue_used) (scr' := scr.take k6Base ++ slab')
      (Nat.le_refl _) htmp_len hexp_len htmk_len (hl .glue_used (by decide)) hfull_len
  have hF1 : ∀ m1,
      F hp h { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk, scratch_buf := scr }
        m1 →
      F hp (h.set_fuel h.fuel) vsNew m1 := fun m1 hm1 =>
    hF.pres_workScr (hp := hp) (h := h)
      (vs := { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk, scratch_buf := scr })
      (fuel' := h.fuel) (tmp' := tmp) (wsort' := exp)
      (tmk' := tmk) (gu' := vs0.glue_used) (scr' := scr.take k6Base ++ slab')
      (Nat.le_refl _) htmp_len hexp_len htmk_len (hl .glue_used (by decide)) hfull_len rfl hm1
  have hcongr : ArrSet h (defUnitArrs.filter (· ≠ .scratch_buf))
      { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk, scratch_buf := scr } =
      ArrSet h (defUnitArrs.filter (· ≠ .scratch_buf)) vsNew :=
    ArrSet.congr_vals (fun a ha => by
      have hna : a ≠ .scratch_buf := by
        simp only [List.mem_filter, decide_eq_true_eq] at ha; exact ha.2
      cases a <;> first | exact absurd rfl hna | rfl)
  refine ⟨Nat.le_refl _, hk6', hpre_len, hfull_len, htmp_len, hexp_len, htmk_len, htmk_z,
    hpost, hpres', ?_⟩
  have hm' := hm
  dsimp only at hm'
  rw [hhdr]
  rw [hcongr] at hm'
  have hF1' : ∀ m1,
      F hp h { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk, scratch_buf := scr }
        m1 →
      F hp h vsNew m1 := fun m1 hm1 => by
    have h1 := hF1 m1 hm1; rwa [hhdr] at h1
  exact m7b_frame_step_P hF1' hm'

public theorem m7bSlabInv_update_slab
    {Post : List (List Nat) → (FullHdr × ArrVals) → (FullHdr × ArrVals) → Prop}
    (hPost : DefUnitPostOps Post)
    {F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop}
    (hF : DefUnitFrameOps F)
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 : FullHdr} {vs0 : ArrVals}
    {R : Mem 64 → Prop} {fuel : BitVec 64} {tmp exp tmk scrPre slab slab' : List (BitVec 32)}
    {m' : Mem 64}
    (hl : DefArrLensOk h0 defUnitArrs vs0)
    (hs : ∃ m0, M7bSlabInv Post F F_cur hp h0 vs0 R fuel tmp exp tmk scrPre slab m0)
    (hk6' : K6BufOk slab') (hslab'_len : slab'.length = slab.length)
    (horig : slab'[khOrigNc]? = slab[khOrigNc]?)
    (hnc_mono : (slab'[khOrigNc]?.getD 0#32).toNat ≤ (slab'[khNc]?.getD 0#32).toNat)
    (haux : ∀ cid < (slab[khOrigNc]?.getD 0#32).toNat, slab'[2400 + cid]? = slab[2400 + cid]?)
    (hm' :
      let h := h0.set_fuel fuel
      let vsOld :=
        { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk,
                   scratch_buf := scrPre ++ slab }
      (Eq (h.At hp) ⋆ array (t := i32) h0.scratch_buf scrPre ⋆
        array (t := i32) (h0.scratch_buf + 4384#64) slab' ⋆
        ArrSet h (defUnitArrs.filter (· ≠ .scratch_buf)) vsOld ⋆ F hp h vsOld ⋆ R) m') :
    M7bSlabInv Post F F_cur hp h0 vs0 R fuel tmp exp tmk scrPre slab' m' := by
  rcases hs with ⟨_, hfuel_le, _, hpre_len, hfull_len, htmp_len, hexp_len, htmk_len,
    htmk_z, _, hpres, _⟩
  let h := h0.set_fuel fuel
  have hfull_len' : (scrPre ++ slab').length = h0.scratch_cap.toNat := by
    rw [List.length_append, hslab'_len, ← List.length_append, hfull_len]
  have hpres' : (∀ i, (i < 1024 ∨ i = 1059) → (scrPre ++ slab')[i]? = vs0.scratch_buf[i]?) ∧
      (slab'[khOrigNc]?.getD 0#32).toNat ≤ (slab'[khNc]?.getD 0#32).toNat ∧
      ∀ cid < (slab'[khOrigNc]?.getD 0#32).toNat,
        (slab'[2400 + cid]?.getD 0#32 &&& 1023#32).toNat < 512 :=
    ⟨fun i hi => by
      have hlt1 : i < scrPre.length := by
        rw [hpre_len]; unfold k6Base; rcases hi with hi | rfl <;> omega
      have heq : (scrPre ++ slab')[i]? = (scrPre ++ slab)[i]? := by
        rw [List.getElem?_append_left hlt1, List.getElem?_append_left hlt1]
      rw [heq]; exact hpres.1 i hi,
     hnc_mono,
     fun cid hcid => by
      rw [horig] at hcid
      rw [haux cid hcid]
      exact hpres.2.2 cid hcid⟩
  let vsNew : ArrVals :=
    { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk,
               scratch_buf := scrPre ++ slab' }
  have hhdr : h.set_fuel fuel = h := by cases h0; rfl
  have hfuel_h : h.fuel = fuel := by cases h0; rfl
  have hmv_h : h.max_vars = h0.max_vars := by cases h0; rfl
  have hcap_h : h.scratch_cap = h0.scratch_cap := by cases h0; rfl
  have hpost' : Post F_cur (h0, vs0) (h, vsNew) :=
    hPost.of_workScr (F := F_cur) (h := h0) (vs := vs0)
      (fuel' := fuel) (tmp' := tmp) (wsort' := exp)
      (tmk' := tmk) (gu' := vs0.glue_used) (scr' := scrPre ++ slab')
      hfuel_le htmp_len hexp_len htmk_len (hl .glue_used (by decide)) hfull_len'
  have hF1 : ∀ m1,
      F hp h { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk,
                        scratch_buf := scrPre ++ slab } m1 →
      F hp h vsNew m1 := fun m1 hm1 => by
    have h1 := hF.pres_workScr (hp := hp) (h := h)
      (vs := { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk,
                        scratch_buf := scrPre ++ slab })
      (fuel' := fuel) (tmp' := tmp) (wsort' := exp)
      (tmk' := tmk) (gu' := vs0.glue_used) (scr' := scrPre ++ slab')
      (by rw [hfuel_h]; exact Nat.le_refl _) (by rw [hmv_h]; exact htmp_len)
      (by rw [hmv_h]; exact hexp_len) (by rw [hmv_h]; exact htmk_len)
      (hl .glue_used (by decide)) (by rw [hcap_h]; exact hfull_len') rfl hm1
    rwa [hhdr] at h1
  have hcongr : ArrSet h (defUnitArrs.filter (· ≠ .scratch_buf))
      { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk,
                 scratch_buf := scrPre ++ slab } =
      ArrSet h (defUnitArrs.filter (· ≠ .scratch_buf)) vsNew :=
    ArrSet.congr_vals (fun a ha => by
      have hna : a ≠ .scratch_buf := by
        simp only [List.mem_filter, decide_eq_true_eq] at ha; exact ha.2
      cases a <;> first | exact absurd rfl hna | rfl)
  refine ⟨hfuel_le, hk6', hpre_len, hfull_len', htmp_len, hexp_len, htmk_len, htmk_z,
    hpost', hpres', ?_⟩
  have hm'' := hm'
  dsimp only at hm''
  rw [hcongr] at hm''
  exact m7b_frame_step_P hF1 hm''

public theorem m7bSlabInv_solve
    {Post : List (List Nat) → (FullHdr × ArrVals) → (FullHdr × ArrVals) → Prop}
    (hPost : DefUnitPostOps Post)
    {F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop}
    (hF : DefUnitFrameOps F)
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 : FullHdr} {vs0 : ArrVals}
    {R : Mem 64 → Prop} {fuel fuel' : BitVec 64}
    {tmp exp tmk scrPre slab slab' : List (BitVec 32)} {m' : Mem 64}
    (hl : DefArrLensOk h0 defUnitArrs vs0)
    (hs : ∃ m0, M7bSlabInv Post F F_cur hp h0 vs0 R fuel tmp exp tmk scrPre slab m0)
    (hfuel : fuel'.toNat ≤ fuel.toNat)
    (hk6' : K6BufOk slab') (hslab'_len : slab'.length = slab.length)
    (horig : slab'[khOrigNc]? = slab[khOrigNc]?)
    (hnc_mono : (slab[khNc]?.getD 0#32).toNat ≤ (slab'[khNc]?.getD 0#32).toNat)
    (haux : ∀ cid < (slab[khNc]?.getD 0#32).toNat, slab'[2400 + cid]? = slab[2400 + cid]?)
    (hm' :
      let h := h0.set_fuel fuel
      let h' := h0.set_fuel fuel'
      let vsOld :=
        { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk,
                   scratch_buf := scrPre ++ slab }
      (Eq (h'.At hp) ⋆ array (t := i32) h0.scratch_buf scrPre ⋆
        array (t := i32) (h0.scratch_buf + 4384#64) slab' ⋆
        ArrSet h (defUnitArrs.filter (· ≠ .scratch_buf)) vsOld ⋆ F hp h vsOld ⋆ R) m') :
    M7bSlabInv Post F F_cur hp h0 vs0 R fuel' tmp exp tmk scrPre slab' m' := by
  rcases hs with ⟨_, hfuel_le, _, hpre_len, hfull_len, htmp_len, hexp_len, htmk_len,
    htmk_z, _, hpres, _⟩
  let h := h0.set_fuel fuel
  let h' := h0.set_fuel fuel'
  have hcfg : h.CfgEq h' := by cases h0; rfl
  have hfuel_le' : fuel'.toNat ≤ h0.fuel.toNat := Nat.le_trans hfuel hfuel_le
  have hfull_len' : (scrPre ++ slab').length = h0.scratch_cap.toNat := by
    rw [List.length_append, hslab'_len, ← List.length_append, hfull_len]
  have hpres' : (∀ i, (i < 1024 ∨ i = 1059) → (scrPre ++ slab')[i]? = vs0.scratch_buf[i]?) ∧
      (slab'[khOrigNc]?.getD 0#32).toNat ≤ (slab'[khNc]?.getD 0#32).toNat ∧
      ∀ cid < (slab'[khOrigNc]?.getD 0#32).toNat,
        (slab'[2400 + cid]?.getD 0#32 &&& 1023#32).toNat < 512 :=
    ⟨fun i hi => by
      have hlt1 : i < scrPre.length := by
        rw [hpre_len]; unfold k6Base; rcases hi with hi | rfl <;> omega
      have heq : (scrPre ++ slab')[i]? = (scrPre ++ slab)[i]? := by
        rw [List.getElem?_append_left hlt1, List.getElem?_append_left hlt1]
      rw [heq]; exact hpres.1 i hi,
     by rw [horig]; exact Nat.le_trans hpres.2.1 hnc_mono,
     fun cid hcid => by
      rw [horig] at hcid
      rw [haux cid (Nat.lt_of_lt_of_le hcid hpres.2.1)]
      exact hpres.2.2 cid hcid⟩
  let vsNew : ArrVals :=
    { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk,
               scratch_buf := scrPre ++ slab' }
  have hhdr_eq : h.set_fuel fuel' = h' := by cases h0; rfl
  have hfuel_h : h.fuel = fuel := by cases h0; rfl
  have hmv_h : h.max_vars = h0.max_vars := by cases h0; rfl
  have hcap_h : h.scratch_cap = h0.scratch_cap := by cases h0; rfl
  have hpost' : Post F_cur (h0, vs0) (h', vsNew) :=
    hPost.of_workScr hfuel_le' htmp_len hexp_len htmk_len (hl .glue_used (by decide)) hfull_len'
  have hF1 : ∀ m1,
      F hp h { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk,
                        scratch_buf := scrPre ++ slab } m1 →
      F hp h' vsNew m1 := fun m1 hm1 => by
    have h1 := hF.pres_workScr (hp := hp) (h := h)
      (vs := { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk,
                        scratch_buf := scrPre ++ slab })
      (by rw [hfuel_h]; exact hfuel) (by rw [hmv_h]; exact htmp_len)
      (by rw [hmv_h]; exact hexp_len) (by rw [hmv_h]; exact htmk_len)
      (hl .glue_used (by decide)) (by rw [hcap_h]; exact hfull_len') rfl hm1
    rwa [hhdr_eq] at h1
  have hcongr_v : ArrSet h (defUnitArrs.filter (· ≠ .scratch_buf))
      { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk,
                 scratch_buf := scrPre ++ slab } =
      ArrSet h' (defUnitArrs.filter (· ≠ .scratch_buf)) vsNew := by
    rw [ArrSet.congr_hdr hcfg]
    exact ArrSet.congr_vals (fun a ha => by
      have hna : a ≠ .scratch_buf := by
        simp only [List.mem_filter, decide_eq_true_eq] at ha; exact ha.2
      cases a <;> first | exact absurd rfl hna | rfl)
  refine ⟨hfuel_le', hk6', hpre_len, hfull_len', htmp_len, hexp_len, htmk_len, htmk_z,
    hpost', hpres', ?_⟩
  have hm'' := hm'
  dsimp only at hm''
  rw [hcongr_v] at hm''
  exact m7b_frame_step_P hF1 hm''

public theorem m7bSlabInv_mark_core
    {Post : List (List Nat) → (FullHdr × ArrVals) → (FullHdr × ArrVals) → Prop}
    (hPost : DefUnitPostOps Post)
    {F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop}
    (hF : DefUnitFrameOps F)
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 : FullHdr} {vs0 : ArrVals}
    {R : Mem 64 → Prop} {fuel : BitVec 64} {tmp exp tmk scrPre slab : List (BitVec 32)}
    {widx : Nat} {val : BitVec 32} {m' : Mem 64}
    (hl : DefArrLensOk h0 defUnitArrs vs0)
    (hs : ∃ m0, M7bSlabInv Post F F_cur hp h0 vs0 R fuel tmp exp tmk scrPre slab m0)
    (hwidx : 1024 ≤ widx ∧ widx < k6Base ∧ widx ≠ 1059)
    (hm' :
      let h := h0.set_fuel fuel
      let vsOld :=
        { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk,
                   scratch_buf := scrPre ++ slab }
      (Eq (h.At hp) ⋆ array (t := i32) h0.scratch_buf (scrPre.set widx val) ⋆
        array (t := i32) (h0.scratch_buf + 4384#64) slab ⋆
        ArrSet h (defUnitArrs.filter (· ≠ .scratch_buf)) vsOld ⋆ F hp h vsOld ⋆ R) m') :
    M7bSlabInv Post F F_cur hp h0 vs0 R fuel tmp exp tmk (scrPre.set widx val) slab m' := by
  rcases hs with ⟨_, hfuel_le, hk6, hpre_len, hfull_len, htmp_len, hexp_len, htmk_len,
    htmk_z, _, hpres, _⟩
  let h := h0.set_fuel fuel
  have hpre_len' : (scrPre.set widx val).length = k6Base := by
    rw [List.length_set]; exact hpre_len
  have hfull_len' : (scrPre.set widx val ++ slab).length = h0.scratch_cap.toNat := by
    rw [List.length_append, hpre_len', ← hpre_len, ← List.length_append, hfull_len]
  have hpres' : (∀ i, (i < 1024 ∨ i = 1059) →
        (scrPre.set widx val ++ slab)[i]? = vs0.scratch_buf[i]?) ∧
      (slab[khOrigNc]?.getD 0#32).toNat ≤ (slab[khNc]?.getD 0#32).toNat ∧
      ∀ cid < (slab[khOrigNc]?.getD 0#32).toNat,
        (slab[2400 + cid]?.getD 0#32 &&& 1023#32).toNat < 512 :=
    ⟨fun i hi => by
      have hlt1 : i < (scrPre.set widx val).length := by
        rw [hpre_len']; unfold k6Base; rcases hi with hi | rfl <;> omega
      have hlt0 : i < scrPre.length := by
        rw [hpre_len]; unfold k6Base; rcases hi with hi | rfl <;> omega
      rw [List.getElem?_append_left hlt1,
        List.getElem?_set_ne (by rcases hi with hi | rfl <;> omega),
        ← List.getElem?_append_left hlt0]
      exact hpres.1 i hi,
     hpres.2⟩
  let vsNew : ArrVals :=
    { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk,
               scratch_buf := scrPre.set widx val ++ slab }
  have hhdr : h.set_fuel fuel = h := by cases h0; rfl
  have hfuel_h : h.fuel = fuel := by cases h0; rfl
  have hmv_h : h.max_vars = h0.max_vars := by cases h0; rfl
  have hcap_h : h.scratch_cap = h0.scratch_cap := by cases h0; rfl
  have hpost' : Post F_cur (h0, vs0) (h, vsNew) :=
    hPost.of_workScr (F := F_cur) (h := h0) (vs := vs0)
      (fuel' := fuel) (tmp' := tmp) (wsort' := exp)
      (tmk' := tmk) (gu' := vs0.glue_used) (scr' := scrPre.set widx val ++ slab)
      hfuel_le htmp_len hexp_len htmk_len (hl .glue_used (by decide)) hfull_len'
  have hF1 : ∀ m1,
      F hp h { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk,
                        scratch_buf := scrPre ++ slab } m1 →
      F hp h vsNew m1 := fun m1 hm1 => by
    have h1 := hF.pres_workScr (hp := hp) (h := h)
      (vs := { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk,
                        scratch_buf := scrPre ++ slab })
      (fuel' := fuel) (tmp' := tmp) (wsort' := exp)
      (tmk' := tmk) (gu' := vs0.glue_used) (scr' := scrPre.set widx val ++ slab)
      (by rw [hfuel_h]; exact Nat.le_refl _) (by rw [hmv_h]; exact htmp_len)
      (by rw [hmv_h]; exact hexp_len) (by rw [hmv_h]; exact htmk_len)
      (hl .glue_used (by decide)) (by rw [hcap_h]; exact hfull_len') rfl hm1
    rwa [hhdr] at h1
  have hcongr : ArrSet h (defUnitArrs.filter (· ≠ .scratch_buf))
      { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk,
                 scratch_buf := scrPre ++ slab } =
      ArrSet h (defUnitArrs.filter (· ≠ .scratch_buf)) vsNew :=
    ArrSet.congr_vals (fun a ha => by
      have hna : a ≠ .scratch_buf := by
        simp only [List.mem_filter, decide_eq_true_eq] at ha; exact ha.2
      cases a <;> first | exact absurd rfl hna | rfl)
  refine ⟨hfuel_le, hk6, hpre_len', hfull_len', htmp_len, hexp_len, htmk_len, htmk_z,
    hpost', hpres', ?_⟩
  have hm'' := hm'
  dsimp only at hm''
  rw [hcongr] at hm''
  exact m7b_frame_step_P hF1 hm''

public theorem m7bSlabInv_to_defUnit
    {Post : List (List Nat) → (FullHdr × ArrVals) → (FullHdr × ArrVals) → Prop}
    {F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 : FullHdr} {vs0 : ArrVals}
    {R : Mem 64 → Prop} {fuel : BitVec 64} {tmp exp tmk scrPre slab : List (BitVec 32)}
    {m : Mem 64}
    (hs : M7bSlabInv Post F F_cur hp h0 vs0 R fuel tmp exp tmk scrPre slab m) :
    let h := h0.set_fuel fuel
    let vs := { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk,
                         scratch_buf := scrPre ++ slab }
    (Eq (h.At hp) ⋆ ArrSet h defUnitArrs vs ⋆ F hp h vs ⋆ R) m := by
  rcases hs with ⟨_, _, hpre_len, _, _, _, _, _, _, _, hm⟩
  have hsb : (h0.set_fuel fuel).scratch_buf = h0.scratch_buf := by cases h0; rfl
  dsimp only
  rw [du_def_carve_scr, hsb]
  have hm' := hm
  rw [sep_assoc (Eq ((h0.set_fuel fuel).At hp)),
    array_i32_k6_join h0.scratch_buf scrPre slab hpre_len] at hm'
  framecalc

public theorem m7b_cert_fail_reset
    {Post : List (List Nat) → (FullHdr × ArrVals) → (FullHdr × ArrVals) → Prop}
    (hPost : DefUnitPostOps Post)
    {F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop}
    (hF : DefUnitFrameOps F)
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h1 h2 : FullHdr} {vs0 vs1 vs2 : ArrVals}
    {R : Mem 64 → Prop} {np nn : BitVec 32} {m' : Mem 64}
    (hl2 : DefArrLensOk h2 defUnitArrs vs2)
    (hpost1 : Post F_cur (h0, vs0) (h1, vs1))
    (hpost2 : Post F_cur (h1, vs1) (h2, vs2))
    (hpres1 : ∀ i, (i < 1024 ∨ i = 1059) → vs1.scratch_buf[i]? = vs0.scratch_buf[i]?)
    (hpres2 : ∀ i < fidK6Base, vs2.scratch_buf[i]? = vs1.scratch_buf[i]?)
    (htmk2 : TmkZeroArr vs2.tarjan_mark h0.cur_vars.toNat)
    (hm' :
      let scr' := (vs2.scratch_buf.set 1056 0#32).set 1057 0#32
      (Eq (h2.At hp) ⋆ array (t := i32) h2.scratch_buf scr' ⋆
        ArrSet h2 (defUnitArrs.filter (· ≠ .scratch_buf)) vs2 ⋆ F hp h2 vs2 ⋆ R) m') :
    let scr' := (vs2.scratch_buf.set 1056 0#32).set 1057 0#32
    let vs' := { vs2 with scratch_buf := scr' }
    Post F_cur (h0, vs0) (h2, vs') ∧
    TmkZeroArr vs'.tarjan_mark h0.cur_vars.toNat ∧
    (∀ i < np.toNat, np.toNat ≤ m7NegOff → vs'.scratch_buf[i]? = vs0.scratch_buf[i]?) ∧
    (∀ j < nn.toNat, nn.toNat ≤ m7NegOff →
      vs'.scratch_buf[m7NegOff + j]? = vs0.scratch_buf[m7NegOff + j]?) ∧
    (vs'.scratch_buf[1059]? = vs0.scratch_buf[1059]?) ∧
    (Eq (h2.At hp) ⋆ ArrSet h2 defUnitArrs vs' ⋆ F hp h2 vs' ⋆ R) m' := by
  intro scr' vs'
  have hm7neg : m7NegOff = 512 := rfl
  have hfid : fidK6Base = 4192 := rfl
  have hscr2_len : vs2.scratch_buf.length = h2.scratch_cap.toNat := hl2 .scratch_buf (by decide)
  have hscr'_len : scr'.length = h2.scratch_cap.toNat := by
    simp only [scr', List.length_set, hscr2_len]
  have hhdr2 : h2.set_fuel h2.fuel = h2 := by cases h2; rfl
  have hpost_23 : Post F_cur (h1, vs1) (h2, vs') := by
    have hstep := hPost.of_workScr (F := F_cur) (h := h2) (vs := vs2)
      (fuel' := h2.fuel) (tmp' := vs2.tmp_lits) (wsort' := vs2.wsort)
      (tmk' := vs2.tarjan_mark) (gu' := vs2.glue_used) (scr' := scr')
      (Nat.le_refl _) (hl2 .tmp_lits (by decide)) (hl2 .wsort (by decide))
      (hl2 .tarjan_mark (by decide)) (hl2 .glue_used (by decide)) hscr'_len
    have hvs2_eq :
        ({ vs2 with tmp_lits := vs2.tmp_lits, wsort := vs2.wsort,
                    tarjan_mark := vs2.tarjan_mark, glue_used := vs2.glue_used,
                    scratch_buf := scr' } : ArrVals) = vs' := by cases vs2; rfl
    rw [hhdr2, hvs2_eq] at hstep
    exact hPost.trans hpost2 hstep
  have hpost_03 := hPost.trans hpost1 hpost_23
  have hF1 : ∀ m1, F hp h2 vs2 m1 → F hp h2 vs' m1 := fun m1 hm1 => by
    have h1 := hF.pres_workScr (hp := hp) (h := h2) (vs := vs2)
      (fuel' := h2.fuel) (tmp' := vs2.tmp_lits) (wsort' := vs2.wsort)
      (tmk' := vs2.tarjan_mark) (gu' := vs2.glue_used) (scr' := scr')
      (Nat.le_refl _) (hl2 .tmp_lits (by decide)) (hl2 .wsort (by decide))
      (hl2 .tarjan_mark (by decide)) (hl2 .glue_used (by decide)) hscr'_len rfl hm1
    have hvs2_eq :
        ({ vs2 with tmp_lits := vs2.tmp_lits, wsort := vs2.wsort,
                    tarjan_mark := vs2.tarjan_mark, glue_used := vs2.glue_used,
                    scratch_buf := scr' } : ArrVals) = vs' := by cases vs2; rfl
    rwa [hhdr2, hvs2_eq] at h1
  have hpres_all : ∀ i, (i < 1024 ∨ i = 1059) → scr'[i]? = vs0.scratch_buf[i]? := fun i hi => by
    simp only [scr']
    rw [List.getElem?_set_ne (by rcases hi with hi | rfl <;> omega),
      List.getElem?_set_ne (by rcases hi with hi | rfl <;> omega)]
    exact (hpres2 i (by rcases hi with hi | rfl <;> omega)).trans (hpres1 i hi)
  have hcongr : ArrSet h2 (defUnitArrs.filter (· ≠ .scratch_buf)) vs2 =
      ArrSet h2 (defUnitArrs.filter (· ≠ .scratch_buf)) vs' :=
    ArrSet.congr_vals (fun a ha => by
      have hna : a ≠ .scratch_buf := by
        simp only [List.mem_filter, decide_eq_true_eq] at ha; exact ha.2
      cases a <;> first | exact absurd rfl hna | rfl)
  refine ⟨hpost_03, htmk2, fun i hi hnp => hpres_all i (Or.inl (by omega)),
    fun j hj hnn => hpres_all (m7NegOff + j) (Or.inl (by omega)),
    hpres_all 1059 (Or.inr rfl), ?_⟩
  rw [du_def_carve_scr]
  have hm'' := hm'
  dsimp only at hm''
  rw [hcongr] at hm''
  have hstep : (Eq (h2.At hp) ⋆ array (t := i32) h2.scratch_buf scr' ⋆
      ArrSet h2 (defUnitArrs.filter (· ≠ .scratch_buf)) vs' ⋆ F hp h2 vs' ⋆ R) m' := by
    let P := Eq (h2.At hp) ⋆ array (t := i32) h2.scratch_buf scr' ⋆
      ArrSet h2 (defUnitArrs.filter (· ≠ .scratch_buf)) vs'
    change (P ⋆ F hp h2 vs2 ⋆ R) m' at hm''
    change (P ⋆ F hp h2 vs' ⋆ R) m'
    rw [sep_iff] at hm'' ⊢
    rcases hm'' with ⟨m1, m2, hu1, hd1, hmPF, hR⟩
    rw [sep_iff] at hmPF
    rcases hmPF with ⟨m3, m4, hu2, hd2, hmP, hmF⟩
    refine ⟨m1, m2, hu1, hd1, ?_, hR⟩
    rw [sep_iff]
    exact ⟨m3, m4, hu2, hd2, hmP, hF1 _ hmF⟩
  framecalc

end LeanQbe.T.Examples.Kissat.Proofs.Definition