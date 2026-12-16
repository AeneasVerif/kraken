/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Core
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.BytesWord
import LeanQbe.T.Logic.BvBits
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import Kraken.Separation

/-!
# Shared Slab, Freelist, and Heap Object Lemmas (`Runtime.Proofs.Lib.RtState`)

Region/cell conversions, small/large freelist splitting & append lemmas, `rtC0Inv` initialization
and contiguous collapse, `lcnfHeap` focus/set/erase lemmas, `LcnfObj.header_*` bitpacking lemmas,
and `lcnfObjMem_to_freeObjLayout`.

Zero legacy `LcnfC0*Proof/Spec` imports, zero `public section`, `framecalc.check = true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC
open LeanQbe.T.LeanLCNF.Runtime.Spec

/-! ## 1. Module & Cell / Region Helpers -/

public theorem allFns_of_forall {P : Fn → Prop} :
    ∀ {fs : List Fn}, (∀ f ∈ fs, P f) → AllFns P fs
  | [], _ => trivial
  | f :: _, h => ⟨h f List.mem_cons_self, allFns_of_forall fun g hg => h g (.tail _ hg)⟩

/-- Cons one definitionally-aligned `(fn, row)` implementation witness onto `TableImpl`. -/
public theorem segRow {Γ : Env} {fn : Fn} {S : Spec fn.as fn.rs} {noExit : Bool}
    {fs : List Fn} {es : List SpecEntry}
    (hwp : ∀ xs m Q X, SpecEntry.eff ⟨fn.name, fn.as, fn.rs, S, noExit⟩ xs m Q X →
      Func.wp Γ fn.body xs m Q X)
    (hrest : TableImpl Γ fs es := by exact trivial) :
    TableImpl Γ (fn :: fs) (⟨fn.name, fn.as, fn.rs, S, noExit⟩ :: es) :=
  ⟨⟨⟨rfl, rfl, rfl⟩, hwp⟩, hrest⟩

private theorem tableImpl_extend_right {Γ : Env} :
    ∀ {fns : List Fn} {specs : List SpecEntry} (ext : List SpecEntry),
      TableImpl Γ fns specs → TableImpl Γ fns (specs ++ ext)
  | [], _, _, _ => trivial
  | _ :: _, [], _, h => h.elim
  | _ :: _, _ :: _, ext, ⟨h, t⟩ => ⟨h, tableImpl_extend_right ext t⟩

public theorem segEnv_sat {specs ext : List SpecEntry}
    (hnd : ((specs ++ ext).map SpecEntry.name).Nodup) :
    (Env.ofTable (specs ++ ext)).Sat specs :=
  Env.Sat.ofTable hnd (fun _ h => List.mem_append_left _ h)

public theorem segEnv_sat_extern {specs ext : List SpecEntry}
    (hnd : ((specs ++ ext).map SpecEntry.name).Nodup) :
    (Env.ofTable (specs ++ ext)).Sat ext :=
  Env.Sat.ofTable hnd (fun _ h => List.mem_append_right _ h)

public theorem segMod_tableImpl {fns : List Fn} {specs ext : List SpecEntry}
    (hcert : SegCert ext fns specs)
    (hnd : ((specs ++ ext).map SpecEntry.name).Nodup) :
    TableImpl (Env.ofTable (specs ++ ext)) fns (specs ++ ext) :=
  tableImpl_extend_right ext (hcert _ (segEnv_sat_extern hnd) (segEnv_sat hnd))

public theorem segMod_moduleOk {M : Module} {tbl : List SpecEntry}
    (hchk : M.checkAcyclic = true) (hwf : AllFns Fn.Wf M.fns)
    (htbl : TableImpl (Env.ofTable tbl) M.fns tbl) :
    ModuleOk (Env.ofTable tbl) M :=
  Env.ofTable_moduleOk hchk hwf htbl

public theorem segMod_fn_sound {M : Module} {tbl : List SpecEntry}
    (hchk : M.checkAcyclic = true) (htbl : TableImpl (Env.ofTable tbl) M.fns tbl)
    {fn : Fn} (hfn : fn ∈ M.fns) {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (hspec : Env.ofTable tbl fn.name fn.as fn.rs xs m Q X) :
    Func.wp (Env.ofTable tbl) fn.body xs m Q X :=
  Env.ofTable_sound (Module.fns_namesNodup_of_checkAcyclic hchk) htbl fn hfn xs m Q X hspec

private theorem bv64_toBytes_toInt (v : BitVec 64) :
    Int.toBytes 8 v.toInt = Int.toBytes 8 (v.toNat : Int) :=
  (BytesWord.int_toBytes8_eq_u64ToBytesLE v).trans
    (BytesWord.int_toBytes8_toNat_eq_u64ToBytesLE v).symm

/-- Coalesce one `cell64` into an 8-byte `region`. -/
public theorem cell64_to_region {a v : BitVec 64} {m : Mem 64} (h : cell64 a v m) :
    region a 8 m := by
  rw [cell64] at h
  exact ⟨Int.toBytes 8 v.toInt, Int.toBytes_length 8 v.toInt, h.symm⟩

/-- Split an 8-byte `region` into a `cell64` with an existentially quantified word. -/
public theorem region_to_cell64 {a : BitVec 64} {m : Mem 64} (h : region a 8 m) :
    ∃ v : BitVec 64, cell64 a v m := by
  obtain ⟨xs, hlen, hw⟩ := region_to_word8Array 1 (by decide) h
  rcases xs with _ | ⟨v, _ | _⟩ <;> simp at hlen
  rw [word8Array_eq a [v] (by simp)] at hw
  simp only [bytesN, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hw
  refine ⟨v, ?_⟩
  rw [cell64, bv64_toBytes_toInt]
  exact hw

private def regionSeq : List (BitVec 64 × Nat) → Mem 64 → Prop
  | [] => emp
  | (a, n) :: rs => region a n ⋆ regionSeq rs

private def Contig (a : BitVec 64) : List (BitVec 64 × Nat) → Prop
  | [] => True
  | (b, n) :: rs => b = a ∧ Contig (b + BitVec.ofNat 64 n) rs

private theorem regionSeq_to_region (a : BitVec 64) (rs : List (BitVec 64 × Nat))
    (hcon : Contig a rs) (hfit : (rs.map Prod.snd).sum ≤ 2 ^ 64)
    (m : Mem 64) (h : regionSeq rs m) : region a (rs.map Prod.snd).sum m := by
  induction rs generalizing a m with
  | nil => simp only [regionSeq] at h; exact FC.region_zero_of_emp a 0 rfl m h
  | cons p rs ih =>
    rcases hcon with ⟨rfl, hcon'⟩
    have h12 : (region p.1 p.2 ⋆ region (p.1 + BitVec.ofNat 64 p.2) (rs.map Prod.snd).sum) m :=
      sep_mono_r (fun m2 h2 => ih (p.1 + BitVec.ofNat 64 p.2) hcon'
        (by simp only [List.map_cons, List.sum_cons] at hfit ⊢; omega) m2 h2) h
    rw [region_merge_eq rfl (by simpa only [List.map_cons, List.sum_cons] using hfit)] at h12
    simpa only [List.map_cons, List.sum_cons] using h12

private theorem regionSeq_eq {a : BitVec 64} {n : Nat} (rs : List (BitVec 64 × Nat))
    (hcon : Contig a rs := by
      simp only [Contig, BitVec.add_assoc, ← BitVec.ofNat_add, eq_self, true_and, and_true])
    (hsum : (rs.map Prod.snd).sum = n := by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
    (hfit : n ≤ 2 ^ 64 := by omega) {m : Mem 64} (h : regionSeq rs m) :
    region a n m :=
  hsum ▸ regionSeq_to_region a rs hcon (hsum ▸ hfit) m h

private theorem regionSeq_frame {P : Mem 64 → Prop} {a : BitVec 64} {n : Nat}
    (rs : List (BitVec 64 × Nat))
    (hcon : Contig a rs := by
      simp only [Contig, BitVec.add_assoc, ← BitVec.ofNat_add, eq_self, true_and, and_true])
    (hsum : (rs.map Prod.snd).sum = n := by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
    (hfit : n ≤ 2 ^ 64 := by omega) {m : Mem 64} (h : (P ⋆ regionSeq rs) m) :
    (P ⋆ region a n) m :=
  sep_mono_r (fun _ h2 => regionSeq_eq rs hcon hsum hfit h2) h

public theorem fc_cell64_to_region (a v : BitVec 64) (m : Mem 64) (h : cell64 a v m) :
    region a 8 m :=
  cell64_to_region h

public theorem fc_array64_to_region (a : BitVec 64) (xs : List (BitVec 64))
    (hfit : 8 * xs.length ≤ 2 ^ 64) (m : Mem 64) (h : array64 a xs m) :
    region a (8 * xs.length) m :=
  array64_to_region hfit h

private theorem fc_bytes_to_region (a : BitVec 64) (bs : List UInt8) (m : Mem 64)
    (h : bytes a bs m) : region a bs.length m :=
  bytes_to_region h

/-! ## 2. Small & Large Freelist Lemmas -/

public theorem smallFreeNode_to_region {bytes : Nat} {p nxt : BitVec 64} {m : Mem 64}
    (hlo : 16 ≤ bytes) (hhi : bytes ≤ 2 ^ 64) (h : smallFreeNode bytes p nxt m) :
    region p bytes m := by
  unfold smallFreeNode at h
  have h1 : (region (p + 8#64) 8 ⋆ (region p 8 ⋆ region (p + 16#64) (bytes - 16))) m :=
    sep_mono (fun _ hc => cell64_to_region hc) (fperm!% h)
  refine regionSeq_eq [(p, 8), (p + 8#64, 8), (p + 16#64, bytes - 16)] (h := ?_)
  dsimp only [regionSeq]; fperm! h1

private theorem region_to_smallFreeNode {bytes : Nat} {p : BitVec 64} {m : Mem 64}
    (hlo : 16 ≤ bytes) (hhi : bytes ≤ 2 ^ 64) (h : region p bytes m) :
    ∃ curNxt : BitVec 64, smallFreeNode bytes p curNxt m := by
  have h8 : 8 ≤ bytes := Nat.le_trans (by decide) hlo
  have h16 : 8 + (bytes - 16) = bytes - 8 := by
    rw [show (16 : Nat) = 8 + 8 from rfl, ← Nat.sub_sub,
      Nat.add_sub_of_le (Nat.le_sub_of_add_le hlo)]
  rw [← region_merge_eq (a := p) (n1 := 8) (n2 := bytes - 8) (Nat.add_sub_of_le h8) hhi,
      ← region_merge_eq (a := p + 8#64) (n1 := 8) (n2 := bytes - 16) h16
        (Nat.le_trans (Nat.sub_le _ _) hhi)] at h
  obtain ⟨m1, m2, rfl, hd1, h1, h2⟩ := sep_iff.mp h
  obtain ⟨m2a, m2b, rfl, hd2, h2a, h2b⟩ := sep_iff.mp h2
  obtain ⟨v, hv⟩ := region_to_cell64 h2a
  rw [BitVec.add_assoc] at h2b
  exact ⟨v, by rw [smallFreeNode, sep_assoc]; exact sep_iff.mpr ⟨m1, m2a.union m2b, rfl, hd1, h1,
    sep_iff.mpr ⟨m2a, m2b, rfl, hd2, hv, h2b⟩⟩⟩

private theorem smallPoolsExcl_eq_self (excl : Nat) (freeList : List (BitVec 64))
    (pools : Nat → List (BitVec 64)) : ∀ m, m ≤ excl →
    smallPoolsExcl excl freeList pools m = smallPoolsAt freeList pools m
  | 0, _ => rfl
  | m + 1, hm => by
    have hne : m ≠ excl := Nat.ne_of_lt hm
    simp only [smallPoolsExcl, smallPoolsAt, hne, ↓reduceIte]
    rw [smallPoolsExcl_eq_self excl freeList pools m (Nat.le_of_succ_le hm)]

public theorem smallPoolsAt_split {cls : Nat} : ∀ (n : Nat) (freeList : List (BitVec 64))
    (pools : Nat → List (BitVec 64)),
    cls < n →
    smallPoolsAt freeList pools n =
      (smallPoolSlot cls (freeList.getD cls 0#64) (pools cls) ⋆
       smallPoolsExcl cls freeList pools n)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, freeList, pools, h => by
    by_cases hne : n = cls
    · subst hne
      simp only [smallPoolsAt, smallPoolsExcl, ↓reduceIte, sep_emp]
      rw [← smallPoolsExcl_eq_self n freeList pools n (Nat.le_refl n), sep_comm]
    · have hlt : cls < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) (Ne.symm hne)
      have ih := smallPoolsAt_split n freeList pools hlt
      simp only [smallPoolsAt, smallPoolsExcl, hne, ↓reduceIte]
      rw [ih, sep_assoc]

public theorem smallPoolsExcl_update {cls : Nat} (fl fl' : List (BitVec 64))
    (p p' : Nat → List (BitVec 64))
    (hfl : ∀ i, i ≠ cls → fl'.getD i 0#64 = fl.getD i 0#64)
    (hp : ∀ i, i ≠ cls → p' i = p i) :
    ∀ n, smallPoolsExcl cls fl' p' n = smallPoolsExcl cls fl p n
  | 0 => rfl
  | n + 1 => by
    simp only [smallPoolsExcl]
    rw [smallPoolsExcl_update fl fl' p p' hfl hp n]
    by_cases hne : n = cls
    · simp [hne]
    · simp only [hne, ↓reduceIte]
      have h1 := hfl n hne
      have h2 := hp n hne
      simp only [List.getD_eq_getElem?_getD] at h1 ⊢
      rw [h1, h2]

public theorem largeFreeNode_to_region {bytes : Nat} {p nxt : BitVec 64} {m : Mem 64}
    (hlo : 24 ≤ bytes) (hhi : bytes ≤ 2 ^ 64) (h : largeFreeNode bytes p nxt m) :
    region p bytes m := by
  unfold largeFreeNode at h
  refine regionSeq_eq [(p, 8), (p + 8#64, 8), (p + 16#64, 8), (p + 24#64, bytes - 24)] (h := ?_)
  dsimp only [regionSeq]
  framecalc [→ fc_cell64_to_region, -FC.cell64_eq_bytes, -FC.region_open]

public theorem largeSeg_hd_eq_next {mid endPtr : BitVec 64} {ys : List (BitVec 64 × Nat)}
    {m : Mem 64} (hy : largeSeg mid endPtr ys m) : mid = largeSegNext endPtr ys := by
  cases ys with
  | nil => exact hy.1
  | cons hd rest => exact hy.1

public theorem largeSeg_append {hd mid endPtr : BitVec 64} :
    ∀ (xs ys : List (BitVec 64 × Nat)) {m : Mem 64},
      (largeSeg hd mid xs ⋆ largeSeg mid endPtr ys) m →
      largeSeg hd endPtr (xs ++ ys) m
  | [], ys, m, hm => by
    have hm' : ((fun m => hd = mid ∧ emp m) ⋆ largeSeg mid endPtr ys) m := hm
    obtain ⟨heq, hm2⟩ := sep_pure_l.mp hm'
    rw [emp_sep] at hm2
    rwa [heq]
  | (p, b) :: xs, ys, m, hm => by
    have hmid : mid = largeSegNext endPtr ys :=
      (sep_pure_r.mp (sep_mono_r (fun _ hy => ⟨largeSeg_hd_eq_next hy, hy⟩) hm)).1
    have hnext : largeSegNext mid xs = largeSegNext endPtr (xs ++ ys) := by
      cases xs with
      | nil => exact hmid
      | cons z zs => rfl
    have hcons :
        ((fun m =>
            (hd = p ∧ p ≠ 0#64 ∧ p.toNat % 8 = 0 ∧ 512 ≤ b ∧ b < rtMaxObjBytes ∧ b % 8 = 0) ∧
            (largeFreeNode b p (largeSegNext endPtr (xs ++ ys)) ⋆
              largeSeg (largeSegNext mid xs) mid xs) m) ⋆
          largeSeg mid endPtr ys) m := by
      refine sep_mono (fun _ hx => ?_) hm
      rcases hx with ⟨h1, h2, h3, h4, h5, h6, hrest⟩
      refine ⟨⟨h1, h2, h3, h4, h5, h6⟩, ?_⟩
      simpa only [hnext] using hrest
    obtain ⟨hmeta, hbody⟩ := sep_pure_l.mp hcons
    rw [sep_assoc] at hbody
    have hbody' :
        (largeFreeNode b p (largeSegNext endPtr (xs ++ ys)) ⋆
          (largeSeg (largeSegNext endPtr (xs ++ ys)) mid xs ⋆ largeSeg mid endPtr ys)) m := by
      simpa only [hnext] using hbody
    have hstep := sep_mono_r (fun _ h => largeSeg_append xs ys h) hbody'
    exact ⟨hmeta.1, hmeta.2.1, hmeta.2.2.1, hmeta.2.2.2.1, hmeta.2.2.2.2.1, hmeta.2.2.2.2.2, hstep⟩

public theorem largeSeg_split_snoc {hd endPtr cur : BitVec 64} {b : Nat}
    (hcur : cur ≠ 0#64) (halign : cur.toNat % 8 = 0)
    (hlo : 512 ≤ b) (hhi : b < rtMaxObjBytes) (hmod : b % 8 = 0)
    (xs : List (BitVec 64 × Nat)) {m : Mem 64}
    (hm : (largeSeg hd cur xs ⋆ largeFreeNode b cur endPtr) m) :
    largeSeg hd endPtr (xs ++ [(cur, b)]) m := by
  refine largeSeg_append (mid := cur) xs [(cur, b)] ?_
  refine sep_mono_r (fun m2 h2 => ?_) hm
  refine ⟨rfl, hcur, halign, hlo, hhi, hmod, ?_⟩
  change (largeFreeNode b cur endPtr ⋆ (fun m => endPtr = endPtr ∧ emp m)) m2
  rw [sep_comm]
  exact sep_pure_l.mpr ⟨rfl, by rw [emp_sep]; exact h2⟩

/-! ## 3. Initial Slab & `lcnfHeap` Structural Lemmas -/

public theorem initSmallPools_emp (n : Nat) :
    smallPoolsAt (List.replicate rtNumClasses 0#64) (fun _ => []) n = emp := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have heq : (List.replicate rtNumClasses 0#64).getD n 0#64 = 0#64 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split <;> rfl
    have hslot : smallPoolSlot n 0#64 [] = emp := by
      funext m
      unfold smallPoolSlot
      split <;> simp [smallFreeList]
    simp only [smallPoolsAt, ih, heq, hslot, sep_emp]

public theorem rtC0Inv_init_satisfiable (rt : BitVec 64) (workCap rem : Nat)
    (hrt0 : rt.toNat + 33672 + 8 * workCap + rem < 2 ^ 64)
    (halign : rt.toNat % 8 = 0) {m : Mem 64}
    (hm : (array64 rt (initRtC0State rt workCap rem hrt0 halign).extraArgs ⋆
      array64 (rt + BitVec.ofNat 64 rtGlobalsOff)
        (initRtC0State rt workCap rem hrt0 halign).globals ⋆
      array64 (rt + 33024#64) (initRtC0State rt workCap rem hrt0 halign).freeList ⋆
      LcnfC0Rt.At rt (initRtC0State rt workCap rem hrt0 halign).hdr ⋆
      array64 (initRtC0State rt workCap rem hrt0 halign).hdr.s_work
        (initRtC0State rt workCap rem hrt0 halign).workBuf ⋆
      region (initRtC0State rt workCap rem hrt0 halign).hdr.s_cur rem) m) :
    rtC0Inv rt (initRtC0State rt workCap rem hrt0 halign) m := by
  let st := initRtC0State rt workCap rem hrt0 halign
  have hrem : st.rem = rem := by
    simp only [RtC0State.rem, st, initRtC0State, BitVec.toNat_add, BitVec.toNat_ofNat]
    have hm1 : (33672 + 8 * workCap) % 2 ^ 64 = 33672 + 8 * workCap := Nat.mod_eq_of_lt (by omega)
    have hm2 : (33672 + 8 * workCap + rem) % 2 ^ 64 = 33672 + 8 * workCap + rem :=
      Nat.mod_eq_of_lt (by omega)
    rw [hm1, hm2, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hsm : smallPoolsAt st.freeList st.smallPools rtNumClasses = emp :=
    initSmallPools_emp rtNumClasses
  have hlg : largeFreeList st.hdr.s_large_free st.largeNodes = emp := by
    funext m'
    simp only [largeFreeList, largeSeg, st, initRtC0State, true_and]
  unfold rtC0Inv
  rw [hrem, hsm, hlg, sep_assoc, sep_emp, sep_comm emp, sep_emp]
  exact hm

private theorem lcnfC0Rt_at_to_region (rt : BitVec 64) (x : LcnfC0Rt) (m : Mem 64)
    (hm : LcnfC0Rt.At rt x m) : region (rt + 33536#64) 136 m := by
  have ha : array64 (rt + 33536#64)
      [ x.s_large_free, x.s_ba_empty, x.s_cur, x.s_end, x.s_work, x.s_work_cap, x.s_chunks,
        x.s_nchunks, x.s_chunks_cap, x.s_st_allocs, x.s_st_frees, x.s_st_live, x.s_st_peak_live,
        x.s_st_persistent, x.s_st_reused, x.s_st_cold_decs, x.s_st_bytes ] m := by
    unfold LcnfC0Rt.At at hm
    simp only [array64, cell64_eq_cell, sep_emp, BitVec.add_assoc]
    fperm hm
  exact array64_to_region (by simp) ha

/-- Contiguous collapse via `regionSeq_to_region` showing the entire initialized R0 slab
fits inside one contiguous `region rt (33672 + 8 * workCap + rem)`. -/
private theorem rtC0Slab_to_region (rt : BitVec 64) (workCap rem : Nat)
    (hrt0 : rt.toNat + 33672 + 8 * workCap + rem < 2 ^ 64)
    (halign : rt.toNat % 8 = 0) {m : Mem 64}
    (hm : (array64 rt (initRtC0State rt workCap rem hrt0 halign).extraArgs ⋆
      array64 (rt + BitVec.ofNat 64 rtGlobalsOff)
        (initRtC0State rt workCap rem hrt0 halign).globals ⋆
      array64 (rt + 33024#64) (initRtC0State rt workCap rem hrt0 halign).freeList ⋆
      LcnfC0Rt.At rt (initRtC0State rt workCap rem hrt0 halign).hdr ⋆
      array64 (initRtC0State rt workCap rem hrt0 halign).hdr.s_work
        (initRtC0State rt workCap rem hrt0 halign).workBuf ⋆
      region (initRtC0State rt workCap rem hrt0 halign).hdr.s_cur rem) m) :
    region rt (33672 + 8 * workCap + rem) m := by
  let st := initRtC0State rt workCap rem hrt0 halign
  change (array64 rt st.extraArgs ⋆ array64 (rt + BitVec.ofNat 64 rtGlobalsOff) st.globals ⋆
    array64 (rt + 33024#64) st.freeList ⋆ LcnfC0Rt.At rt st.hdr ⋆
    array64 st.hdr.s_work st.workBuf ⋆ region st.hdr.s_cur rem) m at hm
  let rs : List (BitVec 64 × Nat) :=
    [ (rt, 256), (rt + BitVec.ofNat 64 rtGlobalsOff, 32768), (rt + 33024#64, 512),
      (rt + 33536#64, 136), (st.hdr.s_work, 8 * workCap), (st.hdr.s_cur, rem) ]
  have hsum : (rs.map Prod.snd).sum = 33672 + 8 * workCap + rem := by
    simp only [rs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  have hcon : Contig rt rs := by
    have hswork : st.hdr.s_work = rt + 33672#64 := rfl
    have hscur : st.hdr.s_cur = rt + BitVec.ofNat 64 (33672 + 8 * workCap) := rfl
    dsimp only [rs, Contig]
    refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, trivial⟩
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add]; rfl
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    · rw [hswork, BitVec.add_assoc, ← BitVec.ofNat_add]
    · rw [hscur, hswork, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hl0 : st.extraArgs.length = 32 := st.extraLen
  have hl1 : st.globals.length = 4096 := st.globalsLen
  have hl2 : st.freeList.length = 64 := st.freeListLen
  have hl3 : st.workBuf.length = workCap := List.length_replicate
  have hfit0 : 8 * workCap ≤ 2 ^ 64 := by omega
  refine hsum ▸ regionSeq_to_region rt rs hcon (by omega) m ?_
  dsimp only [rs, regionSeq]
  framecalc [→ fc_array64_to_region, → lcnfC0Rt_at_to_region, -FC.region_open]

public theorem lcnfHeap_append (xs ys : List LcnfObj) :
    lcnfHeap (xs ++ ys) = (lcnfHeap xs ⋆ lcnfHeap ys) := by
  induction xs with
  | nil => simp [lcnfHeap, emp_sep]
  | cons x xs ih => simp [lcnfHeap, ih, sep_assoc]

public theorem lcnfHeap_focus : ∀ (objs : List LcnfObj) {i : Nat} (_hi : i < objs.length),
    lcnfHeap objs =
      (lcnfObjMem objs[i] ⋆ (lcnfHeap (objs.take i) ⋆ lcnfHeap (objs.drop (i + 1))))
  | [], _, hi => by simp at hi
  | x :: _, 0, _ => by simp [lcnfHeap, emp_sep]
  | x :: xs, i + 1, hi => by
    have hi' : i < xs.length := by simp at hi; omega
    have ih := lcnfHeap_focus xs hi'
    simp only [List.getElem_cons_succ, lcnfHeap, List.take_succ_cons, List.drop_succ_cons]
    rw [ih, ← sep_assoc (lcnfObjMem x), sep_comm (lcnfObjMem x) (lcnfObjMem xs[i]),
      sep_assoc (lcnfObjMem xs[i]), ← sep_assoc (lcnfObjMem x)]

public theorem lcnfHeap_set : ∀ (objs : List LcnfObj) {i : Nat} (_hi : i < objs.length)
    (obj' : LcnfObj),
    lcnfHeap (objs.set i obj') =
      (lcnfObjMem obj' ⋆ (lcnfHeap (objs.take i) ⋆ lcnfHeap (objs.drop (i + 1))))
  | [], _, hi, _ => by simp at hi
  | _ :: xs, 0, _, obj' => by simp [lcnfHeap, emp_sep]
  | x :: xs, i + 1, hi, obj' => by
    have ih := lcnfHeap_set xs (by simp at hi; omega) obj'
    simp only [List.set_cons_succ, lcnfHeap, ih, List.take_succ_cons, List.drop_succ_cons]
    rw [← sep_assoc (lcnfObjMem x), sep_comm (lcnfObjMem x) (lcnfObjMem obj'),
      sep_assoc (lcnfObjMem obj'), ← sep_assoc (lcnfObjMem x)]

public theorem lcnfHeap_eraseIdx (objs : List LcnfObj) {i : Nat} :
    lcnfHeap (objs.eraseIdx i) = (lcnfHeap (objs.take i) ⋆ lcnfHeap (objs.drop (i + 1))) := by
  rw [List.eraseIdx_eq_take_drop_succ, lcnfHeap_append]

public theorem lcnfObjMem_mpz_eq {o : LcnfObj} (htag : o.tag = mpzTag) :
    lcnfObjMem o = (cell64 o.addr o.header ⋆ cell64 (o.addr + 8#64) o.mpzMeta ⋆
      array64 (o.addr + 16#64) o.limbs) := by
  simp [lcnfObjMem, htag, mpzTag, closureTag, arrayTag, sarrayTag, stringTag]

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

/-! ## 4. Header Bitpacking Lemmas (in `LeanQbe.T.LeanLCNF` for `o.*` dot notation) -/

namespace LeanQbe.T.LeanLCNF

open LeanQbe.T.BvBits

private theorem header_field_masks (o : LcnfObj) (hcs : o.csSz < 65536) (hoth : o.other < 256)
    (htag : o.tag < 256) :
    (BitVec.ofNat 64 o.rc.toNat &&& 0xffffffff#64) = BitVec.ofNat 64 o.rc.toNat ∧
    ((BitVec.ofNat 64 o.csSz <<< 32) &&& 0x0000ffff00000000#64) =
      (BitVec.ofNat 64 o.csSz <<< 32) ∧
    ((BitVec.ofNat 64 o.other <<< 48) &&& 0x00ff000000000000#64) =
      (BitVec.ofNat 64 o.other <<< 48) ∧
    ((BitVec.ofNat 64 o.tag <<< 56) &&& 0xff00000000000000#64) =
      (BitVec.ofNat 64 o.tag <<< 56) := by
  have hrc : (BitVec.ofNat 64 o.rc.toNat).toNat < 2 ^ 32 := by
    rw [bv_toNat_ofNat_lt (Nat.lt_trans o.rc.isLt (by decide))]; exact o.rc.isLt
  have hcs' : (BitVec.ofNat 64 o.csSz).toNat < 2 ^ 16 := by
    rw [bv_toNat_ofNat_lt (by omega)]; exact hcs
  have hoth' : (BitVec.ofNat 64 o.other).toNat < 2 ^ 8 := by
    rw [bv_toNat_ofNat_lt (by omega)]; exact hoth
  have htag' : (BitVec.ofNat 64 o.tag).toNat < 2 ^ 8 := by
    rw [bv_toNat_ofNat_lt (by omega)]; exact htag
  exact ⟨bv_mask_low_bits_eq_self (k := 32) (by decide) hrc,
    bv_field_val_in_mask (off := 32) (len := 16) (by decide) hcs',
    bv_field_val_in_mask (off := 48) (len := 8) (by decide) hoth',
    bv_field_val_in_mask (off := 56) (len := 8) (by decide) htag'⟩

private theorem submask_and_self {x m1 m2 : BitVec 64} (hx : (x &&& m1) = x)
    (hd : (m1 &&& m2) = m1) : (x &&& m2) = x := by rw [← hx, BitVec.and_assoc, hd]

public theorem LcnfObj.header_tag (o : LcnfObj) (hcs : o.csSz < 65536) (hoth : o.other < 256)
    (htag : o.tag < 256) : (o.header >>> 56) = BitVec.ofNat 64 o.tag := by
  obtain ⟨mr, mc, mo, mt⟩ := header_field_masks o hcs hoth htag
  have htag' : (BitVec.ofNat 64 o.tag).toNat < 2 ^ 8 := by
    rw [bv_toNat_ofNat_lt (by omega)]; exact htag
  have hmask : o.header >>> 56 = (o.header &&& 0xff00000000000000#64) >>> 56 := by
    rw [BitVec.ushiftRight_and_distrib,
      show (0xff00000000000000#64 : BitVec 64) >>> 56 = 0xff#64 from rfl]
    exact (bv_mask_low_bits_eq_self (k := 8) (by decide)
      (by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
          have := o.header.isLt; omega)).symm
  rw [hmask]; unfold LcnfObj.header
  rw [BitVec.and_or_distrib_right, BitVec.and_or_distrib_right, BitVec.and_or_distrib_right,
    bv_and_eq_zero_of_submask mr (by decide), bv_and_eq_zero_of_submask mc (by decide),
    bv_and_eq_zero_of_submask mo (by decide), mt, BitVec.zero_or, BitVec.zero_or, BitVec.zero_or]
  exact bv_packed_extract_self (len := 8) (by decide) htag'

public theorem LcnfObj.header_other (o : LcnfObj) (hcs : o.csSz < 65536) (hoth : o.other < 256)
    (htag : o.tag < 256) : ((o.header >>> 48) &&& 255#64) = BitVec.ofNat 64 o.other := by
  obtain ⟨mr, mc, mo, mt⟩ := header_field_masks o hcs hoth htag
  have hoth' : (BitVec.ofNat 64 o.other).toNat < 2 ^ 8 := by
    rw [bv_toNat_ofNat_lt (by omega)]; exact hoth
  rw [show (255#64 : BitVec 64) = (0x00ff000000000000#64 : BitVec 64) >>> 48 from rfl,
    ← BitVec.ushiftRight_and_distrib]; unfold LcnfObj.header
  rw [BitVec.and_or_distrib_right, BitVec.and_or_distrib_right, BitVec.and_or_distrib_right,
    bv_and_eq_zero_of_submask mr (by decide), bv_and_eq_zero_of_submask mc (by decide),
    mo, bv_and_eq_zero_of_submask mt (by decide), BitVec.zero_or, BitVec.zero_or, BitVec.or_zero]
  exact bv_packed_extract_self (len := 8) (by decide) hoth'

private theorem LcnfObj.header_esz (o : LcnfObj) (hcs : o.csSz < 65536) (hoth : o.other < 256)
    (htag : o.tag < 256) :
    ((o.header >>> 48) &&& 127#64) = BitVec.ofNat 64 (o.other % 128) := by
  have h1 : ((o.header >>> 48) &&& 127#64) = (((o.header >>> 48) &&& 255#64) &&& 127#64) := by
    rw [BitVec.and_assoc]; rfl
  rw [h1, o.header_other hcs hoth htag]
  apply BitVec.eq_of_toNat_eq
  rw [bv_mask_low_bits_toNat (k := 7) _ (by decide),
    bv_toNat_ofNat_lt (by omega), bv_toNat_ofNat_lt (by omega)]

private theorem LcnfObj.header_csSz (o : LcnfObj) (hcs : o.csSz < 65536) (hoth : o.other < 256)
    (htag : o.tag < 256) : ((o.header >>> 32) &&& 0xffff#64) = BitVec.ofNat 64 o.csSz := by
  obtain ⟨mr, mc, mo, mt⟩ := header_field_masks o hcs hoth htag
  have hcs' : (BitVec.ofNat 64 o.csSz).toNat < 2 ^ 16 := by
    rw [bv_toNat_ofNat_lt (by omega)]; exact hcs
  rw [show (0xffff#64 : BitVec 64) = (0x0000ffff00000000#64 : BitVec 64) >>> 32 from rfl,
    ← BitVec.ushiftRight_and_distrib]; unfold LcnfObj.header
  rw [BitVec.and_or_distrib_right, BitVec.and_or_distrib_right, BitVec.and_or_distrib_right,
    bv_and_eq_zero_of_submask mr (by decide), mc, bv_and_eq_zero_of_submask mo (by decide),
    bv_and_eq_zero_of_submask mt (by decide), BitVec.zero_or, BitVec.or_zero, BitVec.or_zero]
  exact bv_packed_extract_self (len := 16) (by decide) hcs'

public theorem LcnfObj.header_rc (o : LcnfObj) (hcs : o.csSz < 65536) (hoth : o.other < 256)
    (htag : o.tag < 256) : (o.header &&& 0xffffffff#64) = BitVec.ofNat 64 o.rc.toNat := by
  obtain ⟨mr, mc, mo, mt⟩ := header_field_masks o hcs hoth htag
  unfold LcnfObj.header
  rw [BitVec.and_or_distrib_right, BitVec.and_or_distrib_right, BitVec.and_or_distrib_right,
    mr, bv_and_eq_zero_of_submask mc (by decide), bv_and_eq_zero_of_submask mo (by decide),
    bv_and_eq_zero_of_submask mt (by decide), BitVec.or_zero, BitVec.or_zero, BitVec.or_zero]

public theorem LcnfObj.header_clear_rc (o : LcnfObj) (hcs : o.csSz < 65536)
    (hoth : o.other < 256) (htag : o.tag < 256) :
    (o.header &&& 0xffffffff00000000#64) = (o.withRc 0#32).header := by
  obtain ⟨mr, mc, mo, mt⟩ := header_field_masks o hcs hoth htag
  dsimp only [LcnfObj.header, LcnfObj.withRc]
  rw [BitVec.and_or_distrib_right, BitVec.and_or_distrib_right, BitVec.and_or_distrib_right,
    bv_and_eq_zero_of_submask mr (by decide), submask_and_self mc (by decide),
    submask_and_self mo (by decide), submask_and_self mt (by decide)]
  rfl

private theorem LcnfObj.mpzMeta_cap (o : LcnfObj) (hcap : o.cap < 2 ^ 32) :
    (o.mpzMeta &&& 0xffffffff#64) = BitVec.ofNat 64 o.cap := by
  have hc : (BitVec.ofNat 64 o.cap &&& 0xffffffff#64) = BitVec.ofNat 64 o.cap :=
    bv_mask_low_bits_eq_self (k := 32) (by decide)
      (by rw [bv_toNat_ofNat_lt (by omega)]; exact hcap)
  have hs : ((BitVec.ofNat 64 o.arrSize <<< 32) &&& 0xffffffff#64) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, bv_getLsbD_lowMask (k := 32) (by decide),
      BitVec.getLsbD_zero]
    by_cases h32 : i < 32 <;> simp [hi, h32]
  unfold LcnfObj.mpzMeta
  rw [BitVec.and_or_distrib_right, hc, hs, BitVec.or_zero]

end LeanQbe.T.LeanLCNF

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC
open LeanQbe.T.LeanLCNF.Runtime.Spec

/-- Any well-formed `LcnfObj` footprint weakens to `freeObjLayout o.addr o.totalBytes o.header`. -/
public theorem lcnfObjMem_to_freeObjLayout {o : LcnfObj} (hwf : o.Wf) {m : Mem 64}
    (hm : lcnfObjMem o m) : freeObjLayout o.addr o.totalBytes o.header m := by
  rcases hwf with ⟨_, _, _, hcs, hoth, htag, hmin, hmax, _, hspec⟩
  have hhtag := o.header_tag hcs hoth htag
  have hhesz := o.header_esz hcs hoth htag
  have hhcs := o.header_csSz hcs hoth htag
  have htagN : (o.header >>> 56).toNat = o.tag := by
    rw [hhtag, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcsN : ((o.header >>> 32) &&& 0xffff#64).toNat = o.csSz := by
    rw [hhcs, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have heszN : (o.header >>> 48).toNat % 128 = o.other % 128 := by
    have h1 := congrArg BitVec.toNat hhesz
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h1
    change ((o.header >>> 48).toNat &&& (2 ^ 7 - 1)) = o.other % 128 % 2 ^ 64 at h1
    rw [Nat.and_two_pow_sub_one_eq_mod] at h1
    have hmodlt : o.other % 128 < 2 ^ 64 := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
    simpa [Nat.mod_eq_of_lt hmodlt] using h1
  have hlt64 : o.totalBytes ≤ 2 ^ 64 := by unfold rtMaxObjBytes at hmax; omega
  clear hhtag hhesz hhcs hcs hoth htag hmin hmax
  by_cases hc : o.tag = closureTag
  · simp only [lcnfObjMem, hc, ↓reduceIte] at hm
    simp only [hc, ↓reduceIte] at hspec
    rcases hspec with ⟨_, _, hle, _⟩
    have htb : o.totalBytes = o.csSz := by
      simp [LcnfObj.totalBytes, hc, closureTag, arrayTag, sarrayTag, stringTag, mpzTag]
    have h8f : 8 * o.fields.length ≤ 2 ^ 64 := by omega
    simp only [freeObjLayout, htagN, hc, closureTag, arrayTag, sarrayTag, stringTag, mpzTag,
      Nat.reduceEqDiff, ↓reduceIte]
    refine ⟨by rw [hcsN, htb], regionSeq_frame
      [ (o.addr + 8#64, 8), (o.addr + 16#64, 8), (o.addr + 24#64, 8 * o.fields.length),
        (o.addr + BitVec.ofNat 64 (24 + 8 * o.fields.length),
          o.csSz - (24 + 8 * o.fields.length)) ]
      (h := by
        dsimp only [regionSeq]
        framecalc [→ fc_cell64_to_region, → fc_array64_to_region,
          -FC.cell64_eq_bytes, -FC.region_open])⟩
  · by_cases ha : o.tag = arrayTag
    · simp only [lcnfObjMem, ha, closureTag, arrayTag, Nat.reduceEqDiff, ↓reduceIte] at hm
      simp only [ha, closureTag, arrayTag, Nat.reduceEqDiff, ↓reduceIte] at hspec
      rcases hspec with ⟨hfle, hcaple⟩
      have htb : o.totalBytes = 24 + 8 * o.cap := by simp [LcnfObj.totalBytes, ha, arrayTag]
      have h8f : 8 * o.fields.length ≤ 2 ^ 64 := by omega
      simp only [freeObjLayout, htagN, ha, ↓reduceIte]
      refine ⟨BitVec.ofNat 64 o.cap,
        by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hcaple,
        by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact htb, regionSeq_frame
        [ (o.addr + 24#64, 8 * o.fields.length),
          (o.addr + BitVec.ofNat 64 (24 + 8 * o.fields.length), 8 * (o.cap - o.fields.length)) ]
        (h := by
          dsimp only [regionSeq]
          framecalc [→ fc_cell64_to_region, → fc_array64_to_region,
            -FC.cell64_eq_bytes, -FC.region_open])⟩
    · by_cases hsa : o.tag = sarrayTag
      · simp only [lcnfObjMem, hsa, closureTag, arrayTag, sarrayTag, Nat.reduceEqDiff,
          ↓reduceIte] at hm
        simp only [hsa, closureTag, arrayTag, sarrayTag, Nat.reduceEqDiff, ↓reduceIte] at hspec
        rcases hspec with ⟨hcaple, _, hdatle⟩
        have htb : o.totalBytes = align8 (24 + (o.other % 128) * o.cap) := by
          simp [LcnfObj.totalBytes, hsa, arrayTag, sarrayTag]
        have h24 : 24 + o.scalarData.length ≤ o.totalBytes := by
          rw [htb]; exact Nat.le_trans (by omega) (align8_ge _)
        simp only [freeObjLayout, htagN, hsa, arrayTag, sarrayTag, Nat.reduceEqDiff, ↓reduceIte]
        refine ⟨BitVec.ofNat 64 o.cap,
          by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hcaple,
          by rw [heszN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show o.cap < 2 ^ 64 by omega)]
             exact htb,
          regionSeq_frame
          [ (o.addr + 24#64, o.scalarData.length),
            (o.addr + BitVec.ofNat 64 (24 + o.scalarData.length),
              o.totalBytes - (24 + o.scalarData.length)) ]
          (h := by
            dsimp only [regionSeq]
            framecalc [→ fc_cell64_to_region, → fc_bytes_to_region,
              -FC.cell64_eq_bytes, -FC.region_open])⟩
      · by_cases hstr : o.tag = stringTag
        · simp only [lcnfObjMem, hstr, closureTag, arrayTag, sarrayTag, stringTag,
            Nat.reduceEqDiff, ↓reduceIte] at hm
          simp only [hstr, closureTag, arrayTag, sarrayTag, stringTag, Nat.reduceEqDiff,
            ↓reduceIte] at hspec
          rcases hspec with ⟨hcaple, _, _, hdatle⟩
          have htb : o.totalBytes = align8 (32 + o.cap) := by
            simp [LcnfObj.totalBytes, hstr, arrayTag, sarrayTag, stringTag]
          have h32 : 32 + o.scalarData.length ≤ o.totalBytes := by
            rw [htb]; exact Nat.le_trans (by omega) (align8_ge _)
          simp only [freeObjLayout, htagN, hstr, arrayTag, sarrayTag, stringTag,
            Nat.reduceEqDiff, ↓reduceIte]
          refine ⟨BitVec.ofNat 64 o.cap,
            by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hcaple,
            by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact htb, regionSeq_frame
            [ (o.addr + 24#64, 8), (o.addr + 32#64, o.scalarData.length),
              (o.addr + BitVec.ofNat 64 (32 + o.scalarData.length),
                o.totalBytes - (32 + o.scalarData.length)) ]
            (h := by
              dsimp only [regionSeq]
              framecalc [→ fc_cell64_to_region, → fc_bytes_to_region,
                -FC.cell64_eq_bytes, -FC.region_open])⟩
        · by_cases hmpz : o.tag = mpzTag
          · simp only [lcnfObjMem, hmpz, closureTag, arrayTag, sarrayTag, stringTag, mpzTag,
              Nat.reduceEqDiff, ↓reduceIte] at hm
            simp only [hmpz, closureTag, arrayTag, sarrayTag, stringTag, mpzTag,
              Nat.reduceEqDiff, ↓reduceIte] at hspec
            rcases hspec with ⟨hlim, hcaple, _⟩
            have htb : o.totalBytes = 16 + 8 * o.cap := by
              simp [LcnfObj.totalBytes, hmpz, arrayTag, sarrayTag, stringTag, mpzTag]
            have hcap32 : o.cap < 2 ^ 32 := by omega
            have h8l : 8 * o.limbs.length ≤ 2 ^ 64 := by omega
            simp only [freeObjLayout, htagN, hmpz, arrayTag, sarrayTag, stringTag, mpzTag,
              Nat.reduceEqDiff, ↓reduceIte]
            refine ⟨o.mpzMeta,
              by rw [o.mpzMeta_cap hcap32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                 exact hcaple,
              by rw [o.mpzMeta_cap hcap32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                 exact htb, ?_⟩
            framecalc [→ fc_array64_to_region, -FC.cell64_eq_bytes, -FC.region_open]
          · simp only [lcnfObjMem, hc, ha, hsa, hstr, hmpz, ↓reduceIte] at hm
            simp only [hc, ha, hsa, hstr, hmpz, ↓reduceIte] at hspec
            rcases hspec with ⟨_, _, hle, _⟩
            have htb : o.totalBytes = o.csSz := by simp [LcnfObj.totalBytes, ha, hsa, hstr, hmpz]
            have h8f : 8 * o.fields.length ≤ 2 ^ 64 := by omega
            simp only [freeObjLayout, htagN, ha, hsa, hstr, hmpz, ↓reduceIte]
            refine ⟨by rw [hcsN, htb], regionSeq_frame
              [ (o.addr + 8#64, 8 * o.fields.length),
                (o.addr + BitVec.ofNat 64 (8 + 8 * o.fields.length), o.scalarData.length),
                (o.addr + BitVec.ofNat 64 (8 + 8 * o.fields.length + o.scalarData.length),
                  o.csSz - (8 + 8 * o.fields.length + o.scalarData.length)) ]
              (h := by
                dsimp only [regionSeq]
                framecalc [→ fc_array64_to_region, → fc_bytes_to_region,
                  -FC.cell64_eq_bytes, -FC.region_open])⟩

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
