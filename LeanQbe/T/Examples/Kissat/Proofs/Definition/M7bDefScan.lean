/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Definition.M7bDefHelpers
public import LeanQbe.T.Logic.FrameCalc
public import LeanQbe.T.Logic.FrameCalc.Std.C0
public import LeanQbe.T.Logic.MemLemmas

/-!
# Clause-Extraction Scan Invariant & Step Lemmas (`Proofs.Definition.M7bDefScan`)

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

/-- Shared invariant maintained across the outer, inner, and clause-literal scan loops in
`kissat_find_definition_fallback`. -/
@[expose] public def M7bScanInv
    (Post : List (List Nat) → (FullHdr × ArrVals) → (FullHdr × ArrVals) → Prop)
    (F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop)
    (F_cur : List (List Nat)) (hp : BitVec 64) (h : FullHdr) (vs0 : ArrVals)
    (R : Mem 64 → Prop)
    (nv nc alen nunits : BitVec 32)
    (tmp exp tmk scr : List (BitVec 32)) (m : Mem 64) : Prop :=
  let vs := { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk, scratch_buf := scr }
  TmkScanInv tmk exp h.max_vars.toNat h.cur_vars.toNat nv.toNat ∧
  K6ScanInv scr h.scratch_cap.toNat nc.toNat alen.toNat nunits.toNat
    (h.scratch_cap.toNat - 4008) ∧
  tmp.length = h.max_vars.toNat ∧
  Post F_cur (h, vs0) (h, vs) ∧
  ((∀ i, (i < 1024 ∨ i = 1059) → scr[i]? = vs0.scratch_buf[i]?) ∧
    ∀ cid < nc.toNat, (scr[k6Base + k6ClAux + cid]?.getD 0#32 &&& 1023#32).toNat < 512) ∧
  (Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆
    array (t := i32) h.tmp_lits vs.tmp_lits ⋆ array (t := i32) h.arena vs.arena ⋆
    array (t := i32) h.wsort vs.wsort ⋆ array (t := i32) h.tarjan_mark vs.tarjan_mark ⋆
    array (t := i32) h.scratch_buf vs.scratch_buf ⋆
    ArrSet h (defUnitArrs.filter (· ∉ defExtractArrs)) vs ⋆ F hp h vs ⋆ R) m

public theorem m7bScanInv_init
    {Post : List (List Nat) → (FullHdr × ArrVals) → (FullHdr × ArrVals) → Prop}
    (hPost : DefUnitPostOps Post)
    {F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr} {vs0 : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hb : DefHdrBounds h) (hl : DefArrLensOk h defUnitArrs vs0)
    (htmk : TmkZeroArr vs0.tarjan_mark h.cur_vars.toNat)
    (hcap : m7DefMinCap ≤ h.scratch_cap.toNat)
    (hm : (Eq (h.At hp) ⋆ ArrSet h defUnitArrs vs0 ⋆ F hp h vs0 ⋆ R) m) :
    M7bScanInv Post F F_cur hp h vs0 R 0#32 0#32 0#32 0#32
      vs0.tmp_lits vs0.wsort vs0.tarjan_mark vs0.scratch_buf m := by
  have h1 : ({ vs0 with
      tmp_lits := vs0.tmp_lits, wsort := vs0.wsort,
      tarjan_mark := vs0.tarjan_mark, scratch_buf := vs0.scratch_buf } : ArrVals) = vs0 := by
    cases vs0; rfl
  refine ⟨tmkScanInv_init (hl .tarjan_mark (by decide)) (hl .wsort (by decide)) htmk,
    k6ScanInv_init (hl .scratch_buf (by decide)) hcap hb.scratch_cap_lt,
    hl .tmp_lits (by decide), ?_,
    ⟨fun _ _ => rfl, fun cid hcid => by simp at hcid⟩, ?_⟩
  · rw [h1]; exact hPost.refl _ _
  · rw [h1]; exact du_mem_carve_scan hm

public theorem m7bScanInv_reg_var
    {Post : List (List Nat) → (FullHdr × ArrVals) → (FullHdr × ArrVals) → Prop}
    (hPost : DefUnitPostOps Post)
    {F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop}
    (hF : DefUnitFrameOps F)
    {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr} {vs0 : ArrVals}
    {R : Mem 64 → Prop} {nv nc alen nunits lv : BitVec 32}
    {tmp exp tmk scr : List (BitVec 32)} {m : Mem 64}
    (hb : DefHdrBounds h) (hl : DefArrLensOk h defUnitArrs vs0)
    (hs : M7bScanInv Post F F_cur hp h vs0 R nv nc alen nunits tmp exp tmk scr m)
    (hnv64 : nv.toNat < 64) (hnv2cv : nv.toNat < 2 * h.cur_vars.toNat)
    (hlv : lv.toNat < h.cur_vars.toNat)
    {m' : Mem 64}
    (hm' : (Eq (h.At hp) ⋆ array (t := i8) h.values vs0.values ⋆
      array (t := i32) h.tmp_lits tmp ⋆ array (t := i32) h.arena vs0.arena ⋆
      array (t := i32) h.wsort (exp.set nv.toNat lv) ⋆
      array (t := i32) h.tarjan_mark (tmk.set lv.toNat (nv + 1#32)) ⋆
      array (t := i32) h.scratch_buf scr ⋆
      ArrSet h (defUnitArrs.filter (· ∉ defExtractArrs))
        { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk, scratch_buf := scr } ⋆
      F hp h { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk, scratch_buf := scr } ⋆
      R) m') :
    M7bScanInv Post F F_cur hp h vs0 R (nv + 1#32) nc alen nunits
      tmp (exp.set nv.toNat lv) (tmk.set lv.toNat (nv + 1#32)) scr m' := by
  rcases hs with ⟨htmk, hk6, htmp, _, hpres, _⟩
  have hnv1 : (nv + 1#32).toNat = nv.toNat + 1 := by bv_omega
  have hnv_eq : nv + 1#32 = BitVec.ofNat 32 (nv.toNat + 1) := by bv_omega
  refine ⟨?_, hk6, htmp, ?_, hpres, ?_⟩
  · rw [hnv1, hnv_eq]
    exact tmkScanInv_reg htmk hb.cur_vars_le hnv64 hnv2cv hlv
  · have hhdr : h.set_fuel h.fuel = h := by cases h; rfl
    have h1 := hPost.of_workScr (F := F_cur) (h := h) (vs := vs0)
      (fuel' := h.fuel) (tmp' := tmp) (wsort' := exp.set nv.toNat lv)
      (tmk' := tmk.set lv.toNat (nv + 1#32)) (gu' := vs0.glue_used) (scr' := scr)
      (Nat.le_refl _) htmp (by rw [List.length_set]; exact htmk.2.2.2.1)
      (by rw [List.length_set]; exact htmk.2.2.1) (hl .glue_used (by decide)) hk6.1
    rwa [hhdr] at h1
  · have hF1 : ∀ m1,
        F hp h { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk, scratch_buf := scr }
          m1 →
        F hp h { vs0 with tmp_lits := tmp, wsort := exp.set nv.toNat lv,
                          tarjan_mark := tmk.set lv.toNat (nv + 1#32), scratch_buf := scr } m1 :=
      fun m1 hm1 => by
        have hhdr : h.set_fuel h.fuel = h := by cases h; rfl
        have h1 := hF.pres_workScr (hp := hp) (h := h)
          (vs := { vs0 with tmp_lits := tmp, wsort := exp,
                            tarjan_mark := tmk, scratch_buf := scr })
          (fuel' := h.fuel) (tmp' := tmp) (wsort' := exp.set nv.toNat lv)
          (tmk' := tmk.set lv.toNat (nv + 1#32)) (gu' := vs0.glue_used) (scr' := scr)
          (Nat.le_refl _) htmp (by rw [List.length_set]; exact htmk.2.2.2.1)
          (by rw [List.length_set]; exact htmk.2.2.1) (hl .glue_used (by decide)) hk6.1 rfl hm1
        rwa [hhdr] at h1
    rw [du_arrSet_congr_workScr] at hm' ⊢
    exact du_frame_step_scan hF1 hm'

public theorem m7bScanInv_set_tmp
    {Post : List (List Nat) → (FullHdr × ArrVals) → (FullHdr × ArrVals) → Prop}
    (hPost : DefUnitPostOps Post)
    {F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop}
    (hF : DefUnitFrameOps F)
    {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr} {vs0 : ArrVals}
    {R : Mem 64 → Prop} {nv nc alen nunits : BitVec 32} {idx : Nat} {val : BitVec 32}
    {tmp exp tmk scr : List (BitVec 32)} {m : Mem 64}
    (hl : DefArrLensOk h defUnitArrs vs0)
    (hs : M7bScanInv Post F F_cur hp h vs0 R nv nc alen nunits tmp exp tmk scr m)
    {m' : Mem 64}
    (hm' : (Eq (h.At hp) ⋆ array (t := i8) h.values vs0.values ⋆
      array (t := i32) h.tmp_lits (tmp.set idx val) ⋆ array (t := i32) h.arena vs0.arena ⋆
      array (t := i32) h.wsort exp ⋆ array (t := i32) h.tarjan_mark tmk ⋆
      array (t := i32) h.scratch_buf scr ⋆
      ArrSet h (defUnitArrs.filter (· ∉ defExtractArrs))
        { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk, scratch_buf := scr } ⋆
      F hp h { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk, scratch_buf := scr } ⋆
      R) m') :
    M7bScanInv Post F F_cur hp h vs0 R nv nc alen nunits
      (tmp.set idx val) exp tmk scr m' := by
  rcases hs with ⟨htmk, hk6, htmp, _, hpres, _⟩
  have htmp' : (tmp.set idx val).length = h.max_vars.toNat := by rw [List.length_set]; exact htmp
  refine ⟨htmk, hk6, htmp', ?_, hpres, ?_⟩
  · have hhdr : h.set_fuel h.fuel = h := by cases h; rfl
    have h1 := hPost.of_workScr (F := F_cur) (h := h) (vs := vs0)
      (fuel' := h.fuel) (tmp' := tmp.set idx val) (wsort' := exp)
      (tmk' := tmk) (gu' := vs0.glue_used) (scr' := scr)
      (Nat.le_refl _) htmp' htmk.2.2.2.1 htmk.2.2.1 (hl .glue_used (by decide)) hk6.1
    rwa [hhdr] at h1
  · have hF1 : ∀ m1,
        F hp h { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk, scratch_buf := scr }
          m1 →
        F hp h { vs0 with tmp_lits := tmp.set idx val, wsort := exp,
                          tarjan_mark := tmk, scratch_buf := scr } m1 := fun m1 hm1 => by
      have hhdr : h.set_fuel h.fuel = h := by cases h; rfl
      have h1 := hF.pres_workScr (hp := hp) (h := h)
        (vs := { vs0 with tmp_lits := tmp, wsort := exp,
                          tarjan_mark := tmk, scratch_buf := scr })
        (fuel' := h.fuel) (tmp' := tmp.set idx val) (wsort' := exp)
        (tmk' := tmk) (gu' := vs0.glue_used) (scr' := scr)
        (Nat.le_refl _) htmp' htmk.2.2.2.1 htmk.2.2.1 (hl .glue_used (by decide)) hk6.1 rfl hm1
      rwa [hhdr] at h1
    rw [du_arrSet_congr_workScr] at hm' ⊢
    exact du_frame_step_scan hF1 hm'

public theorem m7bScanInv_set_scr_arena
    {Post : List (List Nat) → (FullHdr × ArrVals) → (FullHdr × ArrVals) → Prop}
    (hPost : DefUnitPostOps Post)
    {F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop}
    (hF : DefUnitFrameOps F)
    {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr} {vs0 : ArrVals}
    {R : Mem 64 → Prop} {nv nc alen nunits : BitVec 32} {idx : Nat} {val : BitVec 32}
    {tmp exp tmk scr : List (BitVec 32)} {m : Mem 64}
    (hl : DefArrLensOk h defUnitArrs vs0)
    (hs : M7bScanInv Post F F_cur hp h vs0 R nv nc alen nunits tmp exp tmk scr m)
    (hidx : 4008 ≤ idx)
    {m' : Mem 64}
    (hm' : (Eq (h.At hp) ⋆ array (t := i8) h.values vs0.values ⋆
      array (t := i32) h.tmp_lits tmp ⋆ array (t := i32) h.arena vs0.arena ⋆
      array (t := i32) h.wsort exp ⋆ array (t := i32) h.tarjan_mark tmk ⋆
      array (t := i32) h.scratch_buf (scr.set idx val) ⋆
      ArrSet h (defUnitArrs.filter (· ∉ defExtractArrs))
        { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk, scratch_buf := scr } ⋆
      F hp h { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk, scratch_buf := scr } ⋆
      R) m') :
    M7bScanInv Post F F_cur hp h vs0 R nv nc alen nunits
      tmp exp tmk (scr.set idx val) m' := by
  rcases hs with ⟨htmk, hk6, htmp, _, hpres, _⟩
  have hk6' := k6ScanInv_set_arena hk6 hidx val
  have hnc_le := hk6.2.2.2.2.1
  refine ⟨htmk, hk6', htmp, ?_, ⟨fun i hi => by
      rw [List.getElem?_set_ne (by rcases hi with hi | rfl <;> omega)]; exact hpres.1 i hi,
    fun cid hcid => by
      have hne : idx ≠ k6Base + k6ClAux + cid := by unfold k6Base k6ClAux; omega
      rw [List.getElem?_set_ne hne]; exact hpres.2 cid hcid⟩, ?_⟩
  · have hhdr : h.set_fuel h.fuel = h := by cases h; rfl
    have h1 := hPost.of_workScr (F := F_cur) (h := h) (vs := vs0)
      (fuel' := h.fuel) (tmp' := tmp) (wsort' := exp)
      (tmk' := tmk) (gu' := vs0.glue_used) (scr' := scr.set idx val)
      (Nat.le_refl _) htmp htmk.2.2.2.1 htmk.2.2.1 (hl .glue_used (by decide)) hk6'.1
    rwa [hhdr] at h1
  · have hF1 : ∀ m1,
        F hp h { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk, scratch_buf := scr }
          m1 →
        F hp h { vs0 with tmp_lits := tmp, wsort := exp,
                          tarjan_mark := tmk, scratch_buf := scr.set idx val } m1 :=
      fun m1 hm1 => by
      have hhdr : h.set_fuel h.fuel = h := by cases h; rfl
      have h1 := hF.pres_workScr (hp := hp) (h := h)
        (vs := { vs0 with tmp_lits := tmp, wsort := exp,
                          tarjan_mark := tmk, scratch_buf := scr })
        (fuel' := h.fuel) (tmp' := tmp) (wsort' := exp)
        (tmk' := tmk) (gu' := vs0.glue_used) (scr' := scr.set idx val)
        (Nat.le_refl _) htmp htmk.2.2.2.1 htmk.2.2.1 (hl .glue_used (by decide)) hk6'.1 rfl hm1
      rwa [hhdr] at h1
    rw [du_arrSet_congr_workScr] at hm' ⊢
    exact du_frame_step_scan hF1 hm'

public theorem m7bScanInv_push_clause
    {Post : List (List Nat) → (FullHdr × ArrVals) → (FullHdr × ArrVals) → Prop}
    (hPost : DefUnitPostOps Post)
    {F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop}
    (hF : DefUnitFrameOps F)
    {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr} {vs0 : ArrVals}
    {R : Mem 64 → Prop} {nv nc alen nunits csz : BitVec 32} {eid : BitVec 32}
    {tmp exp tmk scr : List (BitVec 32)} {m : Mem 64}
    (hl : DefArrLensOk h defUnitArrs vs0)
    (hs : M7bScanInv Post F F_cur hp h vs0 R nv nc alen nunits tmp exp tmk scr m)
    (hnc : nc.toNat < 128) (hcsz_pos : 1 ≤ csz.toNat) (hcsz_le : csz.toNat ≤ 100)
    (halen : alen.toNat + csz.toNat ≤ h.scratch_cap.toNat - 4008)
    (hc1 : csz ≠ 1#32) (heid : (eid &&& 1023#32).toNat < 512)
    {m' : Mem 64}
    (hm' :
      let scr3 := ((scr.set (k6Base + k6ClOff + nc.toNat) alen).set
        (k6Base + k6ClMeta + nc.toNat) csz).set (k6Base + k6ClAux + nc.toNat) eid
      (Eq (h.At hp) ⋆ array (t := i8) h.values vs0.values ⋆
      array (t := i32) h.tmp_lits tmp ⋆ array (t := i32) h.arena vs0.arena ⋆
      array (t := i32) h.wsort exp ⋆ array (t := i32) h.tarjan_mark tmk ⋆
      array (t := i32) h.scratch_buf scr3 ⋆
      ArrSet h (defUnitArrs.filter (· ∉ defExtractArrs))
        { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk, scratch_buf := scr } ⋆
      F hp h { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk, scratch_buf := scr } ⋆
      R) m') :
    let scr3 := ((scr.set (k6Base + k6ClOff + nc.toNat) alen).set
      (k6Base + k6ClMeta + nc.toNat) csz).set (k6Base + k6ClAux + nc.toNat) eid
    M7bScanInv Post F F_cur hp h vs0 R nv (nc + 1#32) (alen + csz) nunits
      tmp exp tmk scr3 m' := by
  intro scr3
  rcases hs with ⟨htmk, hk6, htmp, _, hpres, _⟩
  have hlt_d : dimacsBound = 2 ^ 28 := rfl
  have hcap_lt : h.scratch_cap.toNat < 2 ^ 28 := hk6.2.2.1
  have hal_eq : alen = BitVec.ofNat 32 alen.toNat := by bv_omega
  have hcsz_eq : csz = BitVec.ofNat 32 csz.toNat := by bv_omega
  have hk6_pair := k6ScanInv_push_clause (eid := eid) hk6 hnc hcsz_pos hcsz_le halen
  have hk6' : K6ScanInv scr3 h.scratch_cap.toNat (nc + 1#32).toNat (alen + csz).toNat
      nunits.toNat (h.scratch_cap.toNat - 4008) := by
    have hnc1 : (nc + 1#32).toNat = nc.toNat + 1 := by bv_omega
    have hal1 : (alen + csz).toNat = alen.toNat + csz.toNat := by bv_omega
    rw [hnc1, hal1]
    have h1 := hk6_pair.1
    have hs3 : scr3 = ((scr.set (k6Base + k6ClOff + nc.toNat) (BitVec.ofNat 32 alen.toNat)).set
        (k6Base + k6ClMeta + nc.toNat) (BitVec.ofNat 32 csz.toNat)).set
        (k6Base + k6ClAux + nc.toNat) eid := by
      simp only [scr3, ← hal_eq, ← hcsz_eq]
    rwa [hs3]
  have hpres' : (∀ i, (i < 1024 ∨ i = 1059) → scr3[i]? = vs0.scratch_buf[i]?) ∧
      ∀ cid < (nc + 1#32).toNat,
        (scr3[k6Base + k6ClAux + cid]?.getD 0#32 &&& 1023#32).toNat < 512 := by
    refine ⟨fun i hi => ?_, fun cid hcid => ?_⟩
    · have h1 : k6Base + k6ClOff + nc.toNat ≠ i := by
        unfold k6Base k6ClOff; rcases hi with hi | rfl <;> omega
      have h2 : k6Base + k6ClMeta + nc.toNat ≠ i := by
        unfold k6Base k6ClMeta; rcases hi with hi | rfl <;> omega
      have h3 : k6Base + k6ClAux + nc.toNat ≠ i := by
        unfold k6Base k6ClAux; rcases hi with hi | rfl <;> omega
      simp only [scr3]
      rw [List.getElem?_set_ne h3, List.getElem?_set_ne h2, List.getElem?_set_ne h1]
      exact hpres.1 i hi
    · have hnc1 : (nc + 1#32).toNat = nc.toNat + 1 := by bv_omega
      rw [hnc1] at hcid
      by_cases hcur : cid = nc.toNat
      · subst hcur
        have hscr_len : scr.length = h.scratch_cap.toNat := hk6.1
        have hcap_ge : m7DefMinCap ≤ h.scratch_cap.toNat := hk6.2.1
        have hm7 : m7DefMinCap = 8192 := rfl
        have hlt : k6Base + k6ClAux + nc.toNat < scr.length := by
          unfold k6Base k6ClAux; omega
        simp only [scr3]
        rw [List.getElem?_set_self (by simp [List.length_set, hlt]), Option.getD_some]
        exact heid
      · have hcid_lt : cid < nc.toNat := by omega
        have h1 : k6Base + k6ClOff + nc.toNat ≠ k6Base + k6ClAux + cid := by
          unfold k6Base k6ClOff k6ClAux; omega
        have h2 : k6Base + k6ClMeta + nc.toNat ≠ k6Base + k6ClAux + cid := by
          unfold k6Base k6ClMeta k6ClAux; omega
        have h3 : k6Base + k6ClAux + nc.toNat ≠ k6Base + k6ClAux + cid := by
          unfold k6Base k6ClAux; omega
        simp only [scr3]
        rw [List.getElem?_set_ne h3, List.getElem?_set_ne h2, List.getElem?_set_ne h1]
        exact hpres.2 cid hcid_lt
  refine ⟨htmk, hk6', htmp, ?_, hpres', ?_⟩
  · have hhdr : h.set_fuel h.fuel = h := by cases h; rfl
    have h1 := hPost.of_workScr (F := F_cur) (h := h) (vs := vs0)
      (fuel' := h.fuel) (tmp' := tmp) (wsort' := exp)
      (tmk' := tmk) (gu' := vs0.glue_used) (scr' := scr3)
      (Nat.le_refl _) htmp htmk.2.2.2.1 htmk.2.2.1 (hl .glue_used (by decide)) hk6'.1
    rwa [hhdr] at h1
  · have hF1 : ∀ m1,
        F hp h { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk, scratch_buf := scr }
          m1 →
        F hp h { vs0 with tmp_lits := tmp, wsort := exp,
                          tarjan_mark := tmk, scratch_buf := scr3 } m1 := fun m1 hm1 => by
      have hhdr : h.set_fuel h.fuel = h := by cases h; rfl
      have h1 := hF.pres_workScr (hp := hp) (h := h)
        (vs := { vs0 with tmp_lits := tmp, wsort := exp,
                          tarjan_mark := tmk, scratch_buf := scr })
        (fuel' := h.fuel) (tmp' := tmp) (wsort' := exp)
        (tmk' := tmk) (gu' := vs0.glue_used) (scr' := scr3)
        (Nat.le_refl _) htmp htmk.2.2.2.1 htmk.2.2.1 (hl .glue_used (by decide)) hk6'.1 rfl hm1
      rwa [hhdr] at h1
    rw [du_arrSet_congr_workScr] at hm' ⊢
    exact du_frame_step_scan hF1 hm'

public theorem m7bScanInv_push_unit
    {Post : List (List Nat) → (FullHdr × ArrVals) → (FullHdr × ArrVals) → Prop}
    (hPost : DefUnitPostOps Post)
    {F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop}
    (hF : DefUnitFrameOps F)
    {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr} {vs0 : ArrVals}
    {R : Mem 64 → Prop} {nv nc alen nunits csz : BitVec 32} {eid : BitVec 32}
    {tmp exp tmk scr : List (BitVec 32)} {m : Mem 64}
    (hl : DefArrLensOk h defUnitArrs vs0)
    (hs : M7bScanInv Post F F_cur hp h vs0 R nv nc alen nunits tmp exp tmk scr m)
    (hnc : nc.toNat < 128) (hcsz_pos : 1 ≤ csz.toNat) (hcsz_le : csz.toNat ≤ 100)
    (halen : alen.toNat + csz.toNat ≤ h.scratch_cap.toNat - 4008)
    (heid : (eid &&& 1023#32).toNat < 512)
    {m' : Mem 64}
    (hm' :
      let scr3 := ((scr.set (k6Base + k6ClOff + nc.toNat) alen).set
        (k6Base + k6ClMeta + nc.toNat) csz).set (k6Base + k6ClAux + nc.toNat) eid
      let scr4 := scr3.set (k6Base + 2656 + nunits.toNat) nc
      (Eq (h.At hp) ⋆ array (t := i8) h.values vs0.values ⋆
      array (t := i32) h.tmp_lits tmp ⋆ array (t := i32) h.arena vs0.arena ⋆
      array (t := i32) h.wsort exp ⋆ array (t := i32) h.tarjan_mark tmk ⋆
      array (t := i32) h.scratch_buf scr4 ⋆
      ArrSet h (defUnitArrs.filter (· ∉ defExtractArrs))
        { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk, scratch_buf := scr } ⋆
      F hp h { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk, scratch_buf := scr } ⋆
      R) m') :
    let scr3 := ((scr.set (k6Base + k6ClOff + nc.toNat) alen).set
      (k6Base + k6ClMeta + nc.toNat) csz).set (k6Base + k6ClAux + nc.toNat) eid
    let scr4 := scr3.set (k6Base + 2656 + nunits.toNat) nc
    M7bScanInv Post F F_cur hp h vs0 R nv (nc + 1#32) (alen + csz) (nunits + 1#32)
      tmp exp tmk scr4 m' := by
  intro scr3 scr4
  rcases hs with ⟨htmk, hk6, htmp, _, hpres, _⟩
  have hlt_d : dimacsBound = 2 ^ 28 := rfl
  have hcap_lt : h.scratch_cap.toNat < 2 ^ 28 := hk6.2.2.1
  have hal_eq : alen = BitVec.ofNat 32 alen.toNat := by bv_omega
  have hcsz_eq : csz = BitVec.ofNat 32 csz.toNat := by bv_omega
  have hnc_eq : nc = BitVec.ofNat 32 nc.toNat := by bv_omega
  have hnu_le : nunits.toNat ≤ nc.toNat := hk6.2.2.2.2.2.1
  have hk6_pair := k6ScanInv_push_clause (eid := eid) hk6 hnc hcsz_pos hcsz_le halen
  have hk6' : K6ScanInv scr4 h.scratch_cap.toNat (nc + 1#32).toNat (alen + csz).toNat
      (nunits + 1#32).toNat (h.scratch_cap.toNat - 4008) := by
    have hnc1 : (nc + 1#32).toNat = nc.toNat + 1 := by bv_omega
    have hal1 : (alen + csz).toNat = alen.toNat + csz.toNat := by bv_omega
    have hnu1 : (nunits + 1#32).toNat = nunits.toNat + 1 := by bv_omega
    rw [hnc1, hal1, hnu1]
    have h2 := hk6_pair.2
    have hs4 : scr4 = (((scr.set (k6Base + k6ClOff + nc.toNat) (BitVec.ofNat 32 alen.toNat)).set
        (k6Base + k6ClMeta + nc.toNat) (BitVec.ofNat 32 csz.toNat)).set
        (k6Base + k6ClAux + nc.toNat) eid).set (k6Base + 2656 + nunits.toNat)
        (BitVec.ofNat 32 nc.toNat) := by
      simp only [scr4, scr3, ← hal_eq, ← hcsz_eq, ← hnc_eq]
    rwa [hs4]
  have hpres' : (∀ i, (i < 1024 ∨ i = 1059) → scr4[i]? = vs0.scratch_buf[i]?) ∧
      ∀ cid < (nc + 1#32).toNat,
        (scr4[k6Base + k6ClAux + cid]?.getD 0#32 &&& 1023#32).toNat < 512 := by
    refine ⟨fun i hi => ?_, fun cid hcid => ?_⟩
    · have h1 : k6Base + k6ClOff + nc.toNat ≠ i := by
        unfold k6Base k6ClOff; rcases hi with hi | rfl <;> omega
      have h2 : k6Base + k6ClMeta + nc.toNat ≠ i := by
        unfold k6Base k6ClMeta; rcases hi with hi | rfl <;> omega
      have h3 : k6Base + k6ClAux + nc.toNat ≠ i := by
        unfold k6Base k6ClAux; rcases hi with hi | rfl <;> omega
      have h4 : k6Base + 2656 + nunits.toNat ≠ i := by
        unfold k6Base; rcases hi with hi | rfl <;> omega
      simp only [scr4, scr3]
      rw [List.getElem?_set_ne h4, List.getElem?_set_ne h3, List.getElem?_set_ne h2,
        List.getElem?_set_ne h1]
      exact hpres.1 i hi
    · have hnc1 : (nc + 1#32).toNat = nc.toNat + 1 := by bv_omega
      rw [hnc1] at hcid
      have h4 : k6Base + 2656 + nunits.toNat ≠ k6Base + k6ClAux + cid := by
        unfold k6Base k6ClAux; omega
      by_cases hcur : cid = nc.toNat
      · subst hcur
        have hscr_len : scr.length = h.scratch_cap.toNat := hk6.1
        have hcap_ge : m7DefMinCap ≤ h.scratch_cap.toNat := hk6.2.1
        have hm7 : m7DefMinCap = 8192 := rfl
        have hlt : k6Base + k6ClAux + nc.toNat < scr.length := by
          unfold k6Base k6ClAux; omega
        simp only [scr4, scr3]
        rw [List.getElem?_set_ne h4, List.getElem?_set_self (by simp [List.length_set, hlt]),
          Option.getD_some]
        exact heid
      · have hcid_lt : cid < nc.toNat := by omega
        have h1 : k6Base + k6ClOff + nc.toNat ≠ k6Base + k6ClAux + cid := by
          unfold k6Base k6ClOff k6ClAux; omega
        have h2 : k6Base + k6ClMeta + nc.toNat ≠ k6Base + k6ClAux + cid := by
          unfold k6Base k6ClMeta k6ClAux; omega
        have h3 : k6Base + k6ClAux + nc.toNat ≠ k6Base + k6ClAux + cid := by
          unfold k6Base k6ClAux; omega
        simp only [scr4, scr3]
        rw [List.getElem?_set_ne h4, List.getElem?_set_ne h3,
          List.getElem?_set_ne h2, List.getElem?_set_ne h1]
        exact hpres.2 cid hcid_lt
  refine ⟨htmk, hk6', htmp, ?_, hpres', ?_⟩
  · have hhdr : h.set_fuel h.fuel = h := by cases h; rfl
    have h1 := hPost.of_workScr (F := F_cur) (h := h) (vs := vs0)
      (fuel' := h.fuel) (tmp' := tmp) (wsort' := exp)
      (tmk' := tmk) (gu' := vs0.glue_used) (scr' := scr4)
      (Nat.le_refl _) htmp htmk.2.2.2.1 htmk.2.2.1 (hl .glue_used (by decide)) hk6'.1
    rwa [hhdr] at h1
  · have hF1 : ∀ m1,
        F hp h { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk, scratch_buf := scr }
          m1 →
        F hp h { vs0 with tmp_lits := tmp, wsort := exp,
                          tarjan_mark := tmk, scratch_buf := scr4 } m1 := fun m1 hm1 => by
      have hhdr : h.set_fuel h.fuel = h := by cases h; rfl
      have h1 := hF.pres_workScr (hp := hp) (h := h)
        (vs := { vs0 with tmp_lits := tmp, wsort := exp,
                          tarjan_mark := tmk, scratch_buf := scr })
        (fuel' := h.fuel) (tmp' := tmp) (wsort' := exp)
        (tmk' := tmk) (gu' := vs0.glue_used) (scr' := scr4)
        (Nat.le_refl _) htmp htmk.2.2.2.1 htmk.2.2.1 (hl .glue_used (by decide)) hk6'.1 rfl hm1
      rwa [hhdr] at h1
    rw [du_arrSet_congr_workScr] at hm' ⊢
    exact du_frame_step_scan hF1 hm'

end LeanQbe.T.Examples.Kissat.Proofs.Definition