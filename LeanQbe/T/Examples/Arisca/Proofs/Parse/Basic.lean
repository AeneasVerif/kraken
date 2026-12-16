/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Parse
public import LeanQbe.T.Examples.Arisca.Spec.Header
import LeanQbe.T.Examples.Arisca.Proofs.Lib.TacticsPrelude
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.SlabChain
import Kraken.Separation

/-!
# Shared Parser, Slab Collapse & Allocator Helpers (`Arisca.Proofs.Parse.Basic`)

Pure parser/list lemmas, `bytes` load helpers, arena slab collapse lemmas
(`aigArraysPre_collapse`, `tables_collapse`, `tables_collapse_avail`), sequential
`ar_aalloc` step lemma (`ar_aalloc_seq_step`), and table-pop helpers (`aig_pop_alloc`,
`art_tables_pop_alloc`) shared across `Proofs.Parse.*` and downstream `Driver` proofs.

Zero `Src.*` imports, zero `Proof.*` imports, zero hub imports, zero `public section`,
`framecalc.check = true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Arisca.Proofs.Parse

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Spec.Parse
open LeanQbe.T.Examples.Arisca.Proofs.Lib

/-! ## 1. Pure Parser & List Helpers -/

public theorem drop_toNatBytes_cons {bs : List UInt8} {i : Nat} (hi : i < bs.length) :
    (toNatBytes bs).drop i = bs[i].toNat :: (toNatBytes bs).drop (i + 1) := by
  simp only [toNatBytes, ← List.map_drop, List.drop_eq_getElem_cons hi, List.map_cons]

public theorem poutsGo_succ {β : Type} (fail : β) (k : List Nat → List Nat → β)
    (rem : Nat) (acc bs : List Nat) :
    poutsGo fail k (rem + 1) acc bs =
      pnum 10 fail bs (fun o bs => poutsGo fail k rem (o :: acc) bs) := rfl

public theorem pandsGo_succ {β : Type} (fail : β) (k : List (Nat × Nat) → β)
    (rem lhs : Nat) (acc : List (Nat × Nat)) (bs : List Nat) :
    pandsGo fail k (rem + 1) lhs acc bs =
      pvar fail bs fun d0 bs => pvar fail bs fun d1 bs =>
        Bool.rec fail
          (Bool.rec fail
            (pandsGo fail k rem (lhs + 2) ((lhs - d0, (lhs - d0) - d1) :: acc) bs)
            (Nat.ble d1 (lhs - d0)))
          (Bool.rec (Nat.ble d0 lhs) false (Nat.beq d0 0)) := rfl

public theorem getD_reverse_append {α : Type} (d : α) (acc : List α) (x : α) (idx : Nat) :
    ((x :: acc).reverse.getD idx d) =
      if idx < acc.length then acc.reverse.getD idx d else if idx = acc.length then x else d := by
  rw [List.reverse_cons]; simp only [List.getD_eq_getElem?_getD]
  by_cases hlt : idx < acc.length
  · have hr : idx < acc.reverse.length := by simpa using hlt
    simp [hlt, List.getElem?_append_left hr]
  · by_cases heq : idx = acc.length
    · subst heq; simp
    · have hge : (acc.reverse ++ [x]).length ≤ idx := by simp; omega
      simp [hlt, heq, List.getElem?_eq_none hge]

public theorem getD_set_nat {α : Type} (d : α) (xs : List α) (j : Nat) (v : α) (hj : j < xs.length)
    (idx : Nat) :
    (xs.set j v).getD idx d = if idx = j then v else xs.getD idx d := by
  simp only [List.getD_eq_getElem?_getD]
  by_cases heq : idx = j
  · subst heq; simp [hj]
  · have hne : j ≠ idx := Ne.symm heq
    simp [heq, List.getElem?_set_ne hne]

/-! ## 2. Slab Collapse, Allocator & Table-Pop Helpers -/

public theorem addr_add_ofNat (w : BitVec 64) (a b : Nat) :
    w + BitVec.ofNat 64 a + BitVec.ofNat 64 b = w + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp

public theorem addr_add_toNat (w top : BitVec 64) : w + BitVec.ofNat 64 top.toNat = w + top :=
  congrArg (w + ·) (BitVec.eq_of_toNat_eq (by simp))

private theorem pred_ofArrayAlign8_eq (ty : Ty) (p : BitVec 64) (xs : List (Val ty))
    (a : Nat) (ha : ty.bytes * xs.length = a) :
    (SlabSeg.ofArrayAlign8 ty xs a ha).pred p = arrayPad ty p xs := by
  subst ha; rfl

/-- Collapse the post-`ar_parse_aig` arrays and trailing arena slack back to `region (w + 776)`. -/
public theorem aigArraysPre_collapse {w top aigPtr olitPtr : BitVec 64}
    {aig : List (BitVec 64)} {olit : List (BitVec 32)} {wlen : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hfit : w.toNat + wlen < 2 ^ 64)
    (htop : top.toNat = 776 + 8 * aig.length + 4 * olit.length)
    (hle : top.toNat ≤ wlen)
    (haig : aigPtr = w + 776#64)
    (hol : olitPtr = w + BitVec.ofNat 64 (776 + 8 * aig.length))
    (hm : (array64 aigPtr aig ⋆
      array (t := i32) olitPtr olit ⋆ region (w + top) (wlen - top.toNat) ⋆ R) m) :
    (region (w + 776#64) (wlen - 776) ⋆ R) m := by
  have hbytes2 : Ty.bytes i32 * olit.length = 4 * olit.length := by simp [Ty.bytes, Ty.size]
  let segs : List SlabSeg :=
    [SlabSeg.ofArray64 aig aig.length rfl,
     SlabSeg.ofArrayExact i32 olit (4 * olit.length) hbytes2,
     SlabSeg.ofRegion (wlen - top.toNat)]
  have htot : SlabChain.totalBytes segs = wlen - 776 := by
    simp only [segs, SlabChain.totalBytes, SlabSeg.ofArray64,
      SlabSeg.ofArrayExact, SlabSeg.ofRegion]; omega
  refine SlabChain.to_region_frame htot (by omega) ?_
  simp only [segs, SlabChain.eval, SlabSeg.ofArray64, SlabSeg.ofArrayExact, SlabSeg.ofRegion,
    sep_emp]
  simp only [addr_add_ofNat, Nat.add_assoc]
  rw [show 776 + (8 * aig.length + 4 * olit.length) = top.toNat by rw [htop]; omega,
    addr_add_toNat, ← haig, ← hol]
  fperm hm

/-- Collapse `aigArraysMem ⋆ netTablesMem ⋆ gateScratchMem` back to `region (s.w + 776)`. -/
private theorem tables_collapse {s : ArCtxState} {aigLen O nNets nIn nOut top0 : Nat}
    {aig : List (BitVec 64)} {olit bindArr ruleOff ruleN partnerArr : List (BitVec 32)}
    {flippedArr : List (BitVec 8)} {inNetArr outRefArr stkN stkP memoN : List (BitVec 32)}
    {memoV dense : List (BitVec 64)} {gsy : List (BitVec 32)} {gcl gch : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hg : TablesGeom s aigLen O nNets nIn nOut top0)
    (hle : top0 ≤ s.wlen.toNat) (hfit : s.w.toNat + s.wlen.toNat < 2 ^ 64)
    (haig : aig.length = aigLen) (hol : olit.length = O)
    (hb : bindArr.length = nNets) (hro : ruleOff.length = nNets) (hrn : ruleN.length = nNets)
    (hp : partnerArr.length = nNets) (hf : flippedArr.length = nNets)
    (hin : inNetArr.length = nIn) (hout : outRefArr.length = nOut)
    (hsn : stkN.length = arTTStk) (hsp : stkP.length = arTTStk)
    (hmn : memoN.length = arTTMaxAnd) (hmv : memoV.length = arTTMaxAnd)
    (hd : dense.length = 128) (hgy : gsy.length = 85)
    (hcl : gcl.length = 16) (hch : gch.length = 16)
    (hm : (aigArraysMem s aig olit ⋆
      netTablesMem s bindArr ruleOff ruleN partnerArr flippedArr inNetArr outRefArr ⋆
      gateScratchMem s stkN stkP memoN memoV dense gsy gcl gch ⋆ R) m) :
    (region (s.w + 776#64) (top0 - 776) ⋆ R) m := by
  have h4O : Ty.bytes i32 * olit.length = 4 * O := by simp [Ty.bytes, Ty.size, hol]
  have h4N0 : Ty.bytes i32 * bindArr.length = 4 * nNets := by simp [Ty.bytes, Ty.size, hb]
  have h4N1 : Ty.bytes i32 * ruleOff.length = 4 * nNets := by simp [Ty.bytes, Ty.size, hro]
  have h4N2 : Ty.bytes i32 * ruleN.length = 4 * nNets := by simp [Ty.bytes, Ty.size, hrn]
  have h4N3 : Ty.bytes i32 * partnerArr.length = 4 * nNets := by simp [Ty.bytes, Ty.size, hp]
  have h1N : Ty.bytes i8 * flippedArr.length = nNets := by simp [Ty.bytes, Ty.size, hf]
  have h4I : Ty.bytes i32 * inNetArr.length = 4 * nIn := by simp [Ty.bytes, Ty.size, hin]
  have h4Ou : Ty.bytes i32 * outRefArr.length = 4 * nOut := by simp [Ty.bytes, Ty.size, hout]
  have hS0 : Ty.bytes i32 * stkN.length = 4 * arTTStk := by simp [Ty.bytes, Ty.size, hsn]
  have hS1 : Ty.bytes i32 * stkP.length = 4 * arTTStk := by simp [Ty.bytes, Ty.size, hsp]
  have hMn : Ty.bytes i32 * memoN.length = 4 * arTTMaxAnd := by simp [Ty.bytes, Ty.size, hmn]
  have hGy : Ty.bytes i32 * gsy.length = 4 * 85 := by simp [Ty.bytes, Ty.size, hgy]
  let segs : List SlabSeg :=
    [SlabSeg.ofArray64 aig aigLen haig,
     SlabSeg.ofArrayAlign8 i32 olit (4 * O) h4O,
     SlabSeg.ofArrayAlign8 i32 bindArr (4 * nNets) h4N0,
     SlabSeg.ofArrayAlign8 i32 ruleOff (4 * nNets) h4N1,
     SlabSeg.ofArrayAlign8 i32 ruleN (4 * nNets) h4N2,
     SlabSeg.ofArrayAlign8 i32 partnerArr (4 * nNets) h4N3,
     SlabSeg.ofArrayAlign8 i8 flippedArr nNets h1N,
     SlabSeg.ofArrayAlign8 i32 inNetArr (4 * nIn) h4I,
     SlabSeg.ofArrayAlign8 i32 outRefArr (4 * nOut) h4Ou,
     SlabSeg.ofArrayAlign8 i32 stkN (4 * arTTStk) hS0,
     SlabSeg.ofArrayAlign8 i32 stkP (4 * arTTStk) hS1,
     SlabSeg.ofArrayAlign8 i32 memoN (4 * arTTMaxAnd) hMn,
     SlabSeg.ofArray64 memoV arTTMaxAnd hmv,
     SlabSeg.ofArray64 dense 128 hd,
     SlabSeg.ofArrayAlign8 i32 gsy (4 * 85) hGy,
     SlabSeg.ofArray64 gcl 16 hcl,
     SlabSeg.ofArray64 gch 16 hch]
  have haS0 : align8 (4 * arTTStk) = 4 * arTTStk := by simp only [arTTStk]; decide
  have haMn : align8 (4 * arTTMaxAnd) = 4 * arTTMaxAnd := by simp only [arTTMaxAnd]; decide
  have htot : SlabChain.totalBytes segs = top0 - 776 := by
    rw [hg.top_eq, tablesEndTop]
    simp only [segs, SlabChain.totalBytes, SlabSeg.ofArrayAlign8, SlabSeg.ofArray,
      SlabSeg.ofArray64, haS0, haMn, Nat.add_zero, Nat.add_assoc]
    exact (Nat.add_sub_cancel_left 776 _).symm
  refine SlabChain.to_region_frame htot (by omega) ?_
  simp only [segs, SlabChain.eval, SlabSeg.ofArray64, pred_ofArrayAlign8_eq]
  simp only [SlabSeg.ofArrayAlign8, SlabSeg.ofArray, haS0, haMn, sep_emp]; rw [← hg.aig_eq]
  have ha1 : s.aig + BitVec.ofNat 64 (8 * aigLen) = s.olit := by
    rw [hg.aig_eq, hg.olit_eq, addr_add_ofNat]
  have ha3 : s.olit + BitVec.ofNat 64 (align8 (4 * O)) = s.bind := by
    rw [hg.olit_eq, hg.bind_eq, addr_add_ofNat]
  rw [ha1, ha3, ← hg.rule_off_eq, ← hg.rule_n_eq, ← hg.partner_eq, ← hg.flipped_eq,
    ← hg.in_net_eq, ← hg.out_ref_eq, ← hg.stk_n_eq, ← hg.stk_p_eq, ← hg.memo_n_eq,
    ← hg.memo_v_eq, ← hg.dense_eq, ← hg.gsy_eq, ← hg.gcl_eq, ← hg.gch_eq]
  dsimp only [aigArraysMem, netTablesMem, gateScratchMem] at hm; fperm hm

public theorem region_merge_offset (w : BitVec 64) {a b c : Nat}
    (hab : a ≤ b) (hbc : b ≤ c) (hfit : w.toNat + c < 2 ^ 64) :
    (region (w + BitVec.ofNat 64 a) (b - a) ⋆ region (w + BitVec.ofNat 64 b) (c - b)) =
      region (w + BitVec.ofNat 64 a) (c - a) := by
  have heq : w + BitVec.ofNat 64 a + BitVec.ofNat 64 (b - a) = w + BitVec.ofNat 64 b := by
    rw [addr_add_ofNat]; congr 2; omega
  rw [← heq]; exact region_merge_eq (by omega) (by omega)

private theorem arrayPad_i32_eq (a : BitVec 64) (xs : List (BitVec 32)) :
    arrayPad i32 a xs = (array (t := i32) a xs ⋆
      region (a + BitVec.ofNat 64 (4 * xs.length)) (align8 (4 * xs.length) - 4 * xs.length)) := by
  simp [arrayPad, Ty.bytes, Ty.size]

private theorem tablesEndTop_bounds {aigLen O nNets nIn nOut top0 : Nat}
    (ht : top0 = tablesEndTop aigLen O nNets nIn nOut) (hfit : top0 ≤ 2 ^ 64) :
    align8 (4 * nNets) ≤ 2 ^ 64 ∧ align8 nNets ≤ 2 ^ 64 ∧
    align8 (4 * nIn) ≤ 2 ^ 64 ∧ align8 (4 * nOut) ≤ 2 ^ 64 := by
  unfold tablesEndTop at ht; dsimp only at ht; omega

private theorem regPad32_ex {a : BitVec 64} {n : Nat} (hf : align8 (4 * n) ≤ 2 ^ 64) (f : Mem 64)
    (hr : region a (align8 (4 * n)) f) :
    ∃ xs : List (BitVec 32), xs.length = n ∧ arrayPad i32 a xs f :=
  SlabChain.regPad32_elim (SlabChain.regPad32_of_region hf hr)

private theorem regPad8_ex {a : BitVec 64} {n : Nat} (hf : align8 n ≤ 2 ^ 64) (f : Mem 64)
    (hr : region a (align8 n) f) :
    ∃ xs : List (BitVec 8), xs.length = n ∧ arrayPad i8 a xs f :=
  SlabChain.regPad8_elim (SlabChain.regPad8_of_region hf hr)

private theorem reg64_ex {a : BitVec 64} {n : Nat} (hf : 8 * n ≤ 2 ^ 64) (f : Mem 64)
    (hr : region a (8 * n) f) :
    ∃ xs : List (BitVec 64), xs.length = n ∧ array64 a xs f :=
  SlabChain.reg64_elim (SlabChain.reg64_of_region hf hr)

private theorem ex_snoc {α β : Type} {A : α → Prop} {P : α → Mem 64 → Prop}
    {Q1 Q2 : Mem 64 → Prop} {P2 : List β → Mem 64 → Prop} {n : Nat}
    (h1 : ∀ f, Q1 f → ∃ x : α, A x ∧ P x f)
    (h2 : ∀ f, Q2 f → ∃ ys : List β, ys.length = n ∧ P2 ys f)
    (m : Mem 64) (hm : (Q1 ⋆ Q2) m) :
    ∃ p : α × List β, (A p.1 ∧ p.2.length = n) ∧ (P p.1 ⋆ P2 p.2) m := by
  obtain ⟨a, b, hu, hd, ha, hb⟩ := sep_iff.mp hm
  obtain ⟨x, hx, px⟩ := h1 a ha; obtain ⟨y, hy, py⟩ := h2 b hb
  exact ⟨(x, y), ⟨hx, hy⟩, sep_iff.mpr ⟨a, b, hu, hd, px, py⟩⟩

private theorem pop_netTables {s : ArCtxState} {nNets nIn nOut : Nat} {m : Mem 64}
    (h4 : align8 (4 * nNets) ≤ 2 ^ 64) (h1 : align8 nNets ≤ 2 ^ 64)
    (hi : align8 (4 * nIn) ≤ 2 ^ 64) (ho : align8 (4 * nOut) ≤ 2 ^ 64)
    (hm : (region s.bind (align8 (4 * nNets)) ⋆ region s.rule_off (align8 (4 * nNets)) ⋆
      region s.rule_n (align8 (4 * nNets)) ⋆ region s.partner (align8 (4 * nNets)) ⋆
      region s.flipped (align8 nNets) ⋆ region s.in_net (align8 (4 * nIn)) ⋆
      region s.out_ref (align8 (4 * nOut))) m) :
    ∃ (b ro rn pa : List (BitVec 32)) (fl : List (BitVec 8)) (i o : List (BitVec 32)),
      b.length = nNets ∧ ro.length = nNets ∧ rn.length = nNets ∧ pa.length = nNets ∧
      fl.length = nNets ∧ i.length = nIn ∧ o.length = nOut ∧
      netTablesMem s b ro rn pa fl i o m := by
  have st := ex_snoc (ex_snoc (ex_snoc (ex_snoc (ex_snoc (ex_snoc
    (regPad32_ex h4) (regPad32_ex h4)) (regPad32_ex h4)) (regPad32_ex h4))
    (regPad8_ex h1)) (regPad32_ex hi)) (regPad32_ex ho) m hm
  rcases st with ⟨⟨⟨⟨⟨⟨⟨b, ro⟩, rn⟩, pa⟩, fl⟩, i⟩, o⟩, ⟨⟨⟨⟨⟨⟨l1, l2⟩, l3⟩, l4⟩, l5⟩, l6⟩, l7⟩, ht⟩
  exact ⟨b, ro, rn, pa, fl, i, o, l1, l2, l3, l4, l5, l6, l7, ht⟩

private theorem pop_gateScratch {s : ArCtxState} {m : Mem 64}
    (hm : (region s.stk_n (align8 (4 * arTTStk)) ⋆ region s.stk_p (align8 (4 * arTTStk)) ⋆
      region s.memo_n (align8 (4 * arTTMaxAnd)) ⋆ region s.memo_v (8 * arTTMaxAnd) ⋆
      region s.dense (8 * 128) ⋆ region s.gsy (align8 (4 * 85)) ⋆
      region s.gcl (8 * 16) ⋆ region s.gch (8 * 16)) m) :
    ∃ (sn sp mn : List (BitVec 32)) (mv dn : List (BitVec 64))
      (gy : List (BitVec 32)) (cl ch : List (BitVec 64)),
      sn.length = arTTStk ∧ sp.length = arTTStk ∧ mn.length = arTTMaxAnd ∧
      mv.length = arTTMaxAnd ∧ dn.length = 128 ∧ gy.length = 85 ∧
      cl.length = 16 ∧ ch.length = 16 ∧
      gateScratchMem s sn sp mn mv dn gy cl ch m := by
  have hS : align8 (4 * arTTStk) ≤ 2 ^ 64 := by decide
  have hM4 : align8 (4 * arTTMaxAnd) ≤ 2 ^ 64 := by decide
  have hM8 : 8 * arTTMaxAnd ≤ 2 ^ 64 := by decide
  have st := ex_snoc (ex_snoc (ex_snoc (ex_snoc (ex_snoc (ex_snoc (ex_snoc
    (regPad32_ex hS) (regPad32_ex hS)) (regPad32_ex hM4)) (reg64_ex hM8))
    (reg64_ex (by decide))) (regPad32_ex (by decide))) (reg64_ex (by decide)))
    (reg64_ex (by decide)) m hm
  rcases st with ⟨⟨⟨⟨⟨⟨⟨⟨sn, sp⟩, mn⟩, mv⟩, dn⟩, gy⟩, cl⟩, ch⟩,
    ⟨⟨⟨⟨⟨⟨⟨l1, l2⟩, l3⟩, l4⟩, l5⟩, l6⟩, l7⟩, l8⟩, ht⟩
  exact ⟨sn, sp, mn, mv, dn, gy, cl, ch, l1, l2, l3, l4, l5, l6, l7, l8, ht⟩

/-- Collapse `aigArraysMem ⋆ netTablesMem ⋆ gateScratchMem ⋆ region (w + top0)` to
`region (s.w + 776)`. -/
public theorem tables_collapse_avail {s : ArCtxState} {aigLen O nNets nIn nOut top0 : Nat}
    {aig : List (BitVec 64)} {olit bindArr ruleOff ruleN partnerArr : List (BitVec 32)}
    {flippedArr : List (BitVec 8)} {inNetArr outRefArr stkN stkP memoN : List (BitVec 32)}
    {memoV dense : List (BitVec 64)} {gsy : List (BitVec 32)} {gcl gch : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hg : TablesGeom s aigLen O nNets nIn nOut top0)
    (h776 : 776 ≤ top0) (hle : top0 ≤ s.wlen.toNat) (hfit : s.w.toNat + s.wlen.toNat < 2 ^ 64)
    (haig : aig.length = aigLen) (hol : olit.length = O)
    (hb : bindArr.length = nNets) (hro : ruleOff.length = nNets) (hrn : ruleN.length = nNets)
    (hp : partnerArr.length = nNets) (hf : flippedArr.length = nNets)
    (hin : inNetArr.length = nIn) (hout : outRefArr.length = nOut)
    (hsn : stkN.length = arTTStk) (hsp : stkP.length = arTTStk)
    (hmn : memoN.length = arTTMaxAnd) (hmv : memoV.length = arTTMaxAnd)
    (hd : dense.length = 128) (hgy : gsy.length = 85)
    (hcl : gcl.length = 16) (hch : gch.length = 16)
    (hm : (aigArraysMem s aig olit ⋆
      netTablesMem s bindArr ruleOff ruleN partnerArr flippedArr inNetArr outRefArr ⋆
      gateScratchMem s stkN stkP memoN memoV dense gsy gcl gch ⋆
      region (s.w + BitVec.ofNat 64 top0) (s.wlen.toNat - top0) ⋆ R) m) :
    (region (s.w + 776#64) (s.wlen.toNat - 776) ⋆ R) m := by
  have hm0 : (aigArraysMem s aig olit ⋆
      netTablesMem s bindArr ruleOff ruleN partnerArr flippedArr inNetArr outRefArr ⋆
      gateScratchMem s stkN stkP memoN memoV dense gsy gcl gch ⋆
      (region (s.w + BitVec.ofNat 64 top0) (s.wlen.toNat - top0) ⋆ R)) m :=
    by fperm hm
  have hm1 := tables_collapse hg hle hfit haig hol hb hro hrn hp hf hin hout hsn hsp hmn hmv
    hd hgy hcl hch hm0
  have hmg := region_merge_eq (a := s.w + 776#64) (n1 := top0 - 776) (n2 := s.wlen.toNat - top0)
    (n := s.wlen.toNat - 776) ((Nat.add_comm _ _).trans (Nat.sub_add_sub_cancel hle h776))
    (Nat.le_trans (Nat.sub_le _ _) (Nat.le_of_lt s.wlen.isLt))
  rw [show (776#64 : BitVec 64) = BitVec.ofNat 64 776 from rfl, BitVec.add_assoc,
    ← BitVec.ofNat_add, Nat.add_sub_cancel' h776] at hmg
  rw [← hmg]; fperm hm1

public theorem ar_aalloc_seq_step (Γ : LeanQbe.T.Env)
    (hAlloc : Γ.Has "ar_aalloc" arAallocSpec)
    {cx nbytes : BitVec 64} {s : ArCtxState} {baseTop : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hwpos : 0 < s.w.toNat) (hfit : s.w.toNat + s.wlen.toNat < 2 ^ 64)
    (hbase : baseTop ≤ s.top.toNat) (htop : s.top.toNat ≤ s.wlen.toNat)
    (hm : (arCtxMem cx s ⋆ (region (s.w + BitVec.ofNat 64 baseTop) (s.top.toNat - baseTop) ⋆
      (region (s.w + s.top) (s.wlen.toNat - s.top.toNat) ⋆ R))) m)
    (hk : ∀ (ret newTop : BitVec 64) (m' : Mem 64),
      baseTop ≤ newTop.toNat → newTop.toNat ≤ s.wlen.toNat →
      ((ret = 0#64 ∧ newTop = s.top) ∨
       (ret ≠ 0#64 ∧ ret = s.w + BitVec.ofNat 64 (align8 s.top.toNat) ∧
        newTop.toNat = align8 s.top.toNat + nbytes.toNat)) →
      (arCtxMem cx { s with top := newTop } ⋆
        (region (s.w + BitVec.ofNat 64 baseTop) (newTop.toNat - baseTop) ⋆
         (region (s.w + newTop) (s.wlen.toNat - newTop.toNat) ⋆ R))) m' →
      Q (ret, ⟨⟩) m') :
    Γ "ar_aalloc" [i64, i64] [i64] (cx, nbytes, ⟨⟩) m Q X := by
  refine hAlloc (cx, nbytes, ⟨⟩) m Q X ⟨s,
    region (s.w + BitVec.ofNat 64 baseTop) (s.top.toNat - baseTop) ⋆ R,
    hwpos, htop, hfit, by fperm hm, ?_⟩
  intro ret s' m'; dsimp only
  rintro (⟨rfl, rfl, hm'⟩ | ⟨hne, hle, rfl, rfl, hm'⟩)
  · have hctx : { s' with top := s'.top } = s' := by cases s'; rfl
    exact hk 0#64 s'.top m' hbase htop (Or.inl ⟨rfl, rfl⟩)
      (by rw [hctx]; fperm hm')
  · have hpad : s.top.toNat + (8 - s.top.toNat % 8) % 8 = align8 s.top.toNat := by
      unfold align8; omega
    let newTop := BitVec.ofNat 64 (align8 s.top.toNat + nbytes.toNat)
    have hnew : newTop.toNat = align8 s.top.toNat + nbytes.toNat := by
      dsimp only [newTop]; rw [BitVec.toNat_ofNat, ← hpad, Nat.mod_eq_of_lt (by omega)]
    have htopEq : { s with top := BitVec.ofNat 64 (s.top.toNat + (8 - s.top.toNat % 8) % 8 +
        nbytes.toNat) } = { s with top := newTop } := by rw [hpad]
    have hbase_a : baseTop ≤ align8 s.top.toNat := Nat.le_trans hbase (align8_ge _)
    have hmg1 := region_merge_eq (a := s.w + BitVec.ofNat 64 baseTop)
      (n1 := s.top.toNat - baseTop) (n2 := (8 - s.top.toNat % 8) % 8)
      (n := align8 s.top.toNat - baseTop) (by rw [← Nat.sub_add_comm hbase, hpad])
      (Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans (hnew ▸ Nat.le_add_right _ _)
        (Nat.le_of_lt newTop.isLt)))
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' hbase,
      BitVec.ofNat_toNat] at hmg1
    have hmg2 := region_merge_eq (a := s.w + BitVec.ofNat 64 baseTop)
      (n1 := align8 s.top.toNat - baseTop) (n2 := nbytes.toNat)
      (n := newTop.toNat - baseTop) (by rw [hnew, ← Nat.sub_add_comm hbase_a])
      (Nat.le_trans (Nat.sub_le _ _) (Nat.le_of_lt newTop.isLt))
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' hbase_a, ← hmg1,
      ← hpad] at hmg2
    exact hk _ newTop m' (by dsimp only [newTop]; rw [hnew, ← hpad]; omega)
      (by dsimp only [newTop]; rw [hnew, ← hpad]; omega)
      (Or.inr ⟨hne, by rw [hpad], hnew⟩)
      (by
        rw [← htopEq, ← hmg2, hnew, ← hpad]; dsimp only [newTop]; rw [← hpad]; fperm hm')

public theorem aig_pop_alloc {w top : BitVec 64} {aigLen O wlen : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (htop : top.toNat = 776 + 8 * aigLen + 4 * O)
    (hm : (region (w + 776#64) (top.toNat - 776) ⋆ region (w + top) (wlen - top.toNat) ⋆ R) m) :
    ∃ (aig : List (BitVec 64)) (olit : List (BitVec 32)),
      aig.length = aigLen ∧ olit.length = O ∧
      (array64 (w + 776#64) aig ⋆
       array (t := i32) (w + BitVec.ofNat 64 (776 + 8 * aigLen)) olit ⋆
       region (w + top) (wlen - top.toNat) ⋆ R) m := by
  have : top.toNat < 2 ^ 64 := top.isLt
  let rs : List (BitVec 64 × Nat) :=
    [(w + 776#64, 8 * aigLen), (w + BitVec.ofNat 64 (776 + 8 * aigLen), 4 * O)]
  have hsum : (rs.map Prod.snd).sum = top.toNat - 776 := by
    simp only [rs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  have hcon : SlabChain.Contig (w + 776#64) rs :=
    ⟨rfl, by rw [show (776#64 : BitVec 64) = BitVec.ofNat 64 776 from rfl, addr_add_ofNat], trivial⟩
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
  obtain ⟨m11, m12, hu1, hd1, h11, h12⟩ := sep_iff.mp h1
  have hseq := SlabChain.region_to_regionSeq (w + 776#64) rs hcon (by rw [hsum]; omega) m11
    (hsum ▸ h11)
  dsimp only [rs, SlabChain.regionSeq] at hseq
  obtain ⟨ma, mr0, hua, hda, ha, hseq⟩ := sep_iff.mp hseq
  obtain ⟨mo, me, huo, hdo, ho, he⟩ := sep_iff.mp hseq
  obtain ⟨aig, haig, ha'⟩ := region_to_array64 aigLen (by omega) ha
  obtain ⟨olit, holit, ho'⟩ := region_to_array_u32 O (by omega) ho
  have h11' : (array64 (w + 776#64) aig ⋆
      array (t := i32) (w + BitVec.ofNat 64 (776 + 8 * aigLen)) olit) m11 := by
    have htmp : (array64 (w + 776#64) aig ⋆
        (array (t := i32) (w + BitVec.ofNat 64 (776 + 8 * aigLen)) olit ⋆ emp)) m11 :=
      sep_iff.mpr ⟨ma, mr0, hua, hda, ha', sep_iff.mpr ⟨mo, me, huo, hdo, ho', he⟩⟩
    fperm htmp
  exact ⟨aig, olit, haig, holit,
    sep_iff.mpr ⟨m1, m2, hu, hd, sep_iff.mpr ⟨m11, m12, hu1, hd1, h11', h12⟩, h2⟩⟩

public theorem art_tables_pop_alloc {s0 s : ArCtxState} {aigLen O nNets nIn nOut top0 : Nat}
    {aig : List (BitVec 64)} {olit : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hg : TablesGeom s aigLen O nNets nIn nOut top0) (htop_fit : top0 ≤ 2 ^ 64)
    (hs0_top : s0.top.toNat = 776 + 8 * aigLen + 4 * O)
    (hs_w : s.w = s0.w) (hs_aig : s.aig = s0.aig)
    (hs_olit : s.olit = s0.olit)
    (hol_ptr : s0.olit = s0.w + BitVec.ofNat 64 (776 + 8 * aigLen))
    (hol_len : olit.length = O)
    (hm : (array64 s0.aig aig ⋆
      (array (t := i32) s0.olit olit ⋆
       (region (s0.w + s0.top) (top0 - s0.top.toNat) ⋆ R))) m) :
    ∃ (bindArr ruleOff ruleN partnerArr : List (BitVec 32))
      (flippedArr : List (BitVec 8))
      (inNetArr outRefArr stkN stkP memoN : List (BitVec 32))
      (memoV dense : List (BitVec 64)) (gsy : List (BitVec 32))
      (gcl gch : List (BitVec 64)),
      bindArr.length = nNets ∧ ruleOff.length = nNets ∧ ruleN.length = nNets ∧
      partnerArr.length = nNets ∧ flippedArr.length = nNets ∧
      inNetArr.length = nIn ∧ outRefArr.length = nOut ∧
      stkN.length = arTTStk ∧ stkP.length = arTTStk ∧
      memoN.length = arTTMaxAnd ∧ memoV.length = arTTMaxAnd ∧
      dense.length = 128 ∧ gsy.length = 85 ∧ gcl.length = 16 ∧ gch.length = 16 ∧
      (aigArraysMem s aig olit ⋆
       netTablesMem s bindArr ruleOff ruleN partnerArr flippedArr inNetArr outRefArr ⋆
       gateScratchMem s stkN stkP memoN memoV dense gsy gcl gch ⋆ R) m := by
  have haO := align8_ge (4 * O)
  have haS : align8 (4 * arTTStk) = 4 * arTTStk := by simp only [arTTStk]; decide
  have haM : align8 (4 * arTTMaxAnd) = 4 * arTTMaxAnd := by simp only [arTTMaxAnd]; decide
  let rs : List (BitVec 64 × Nat) :=
    [ (s0.olit + BitVec.ofNat 64 (4 * O), align8 (4 * O) - 4 * O),
      (s.bind, align8 (4 * nNets)),
      (s.rule_off, align8 (4 * nNets)),
      (s.rule_n, align8 (4 * nNets)),
      (s.partner, align8 (4 * nNets)),
      (s.flipped, align8 nNets),
      (s.in_net, align8 (4 * nIn)),
      (s.out_ref, align8 (4 * nOut)),
      (s.stk_n, align8 (4 * arTTStk)),
      (s.stk_p, align8 (4 * arTTStk)),
      (s.memo_n, align8 (4 * arTTMaxAnd)),
      (s.memo_v, 8 * arTTMaxAnd),
      (s.dense, 8 * 128),
      (s.gsy, align8 (4 * 85)),
      (s.gcl, 8 * 16),
      (s.gch, 8 * 16) ]
  have hsum : (rs.map Prod.snd).sum = top0 - s0.top.toNat := by
    have htop := hg.top_eq; unfold tablesEndTop at htop; dsimp only at htop
    have haO' : align8 (4 * O) = 4 * O + (align8 (4 * O) - 4 * O) := (Nat.add_sub_cancel' haO).symm
    simp only [rs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, haS, haM,
      Nat.add_zero]
    rw [htop, hs0_top, haO']; simp only [Nat.add_assoc, ← Nat.sub_sub, Nat.add_sub_cancel_left]
  have hcon : SlabChain.Contig (s0.w + s0.top) rs := by
    dsimp only [rs, SlabChain.Contig]
    refine ⟨?_, ?_, hg.rule_off_eq, hg.rule_n_eq, hg.partner_eq, hg.flipped_eq, hg.in_net_eq,
      hg.out_ref_eq, hg.stk_n_eq, haS ▸ hg.stk_p_eq, haS ▸ hg.memo_n_eq, haM ▸ hg.memo_v_eq,
      hg.dense_eq, hg.gsy_eq, hg.gcl_eq, hg.gch_eq, trivial⟩
    · rw [hol_ptr, addr_add_ofNat, ← hs0_top, addr_add_toNat]
    · rw [hg.bind_eq, hs_w, hol_ptr, addr_add_ofNat, addr_add_ofNat, Nat.add_sub_cancel' haO]
  obtain ⟨hN4, hN1, hIn4, hOut4⟩ := tablesEndTop_bounds hg.top_eq htop_fit
  have hm_rs : (aigArraysMem s aig olit ⋆
      (region s.bind (align8 (4 * nNets)) ⋆ region s.rule_off (align8 (4 * nNets)) ⋆
        region s.rule_n (align8 (4 * nNets)) ⋆ region s.partner (align8 (4 * nNets)) ⋆
        region s.flipped (align8 nNets) ⋆ region s.in_net (align8 (4 * nIn)) ⋆
        region s.out_ref (align8 (4 * nOut))) ⋆
      (region s.stk_n (align8 (4 * arTTStk)) ⋆ region s.stk_p (align8 (4 * arTTStk)) ⋆
        region s.memo_n (align8 (4 * arTTMaxAnd)) ⋆ region s.memo_v (8 * arTTMaxAnd) ⋆
        region s.dense (8 * 128) ⋆ region s.gsy (align8 (4 * 85)) ⋆
        region s.gcl (8 * 16) ⋆ region s.gch (8 * 16)) ⋆ R) m := by
    have hseq : ∀ m1, region (s0.w + s0.top) (top0 - s0.top.toNat) m1 →
        SlabChain.regionSeq rs m1 := fun m1 h =>
      SlabChain.region_to_regionSeq (s0.w + s0.top) rs hcon
        (hsum.symm ▸ Nat.le_trans (Nat.sub_le _ _) htop_fit) m1 (hsum ▸ h)
    have h1 : (array64 s0.aig aig ⋆
        (array (t := i32) s0.olit olit ⋆ (SlabChain.regionSeq rs ⋆ R))) m := by
      sep_frame hm using [hseq]
    dsimp only [rs, SlabChain.regionSeq] at h1
    unfold aigArraysMem; rw [arrayPad_i32_eq, hol_len, hs_aig, hs_olit]; fperm h1
  obtain ⟨m123, mr, hur, hdr, h123, hr⟩ := sep_iff.mp hm_rs
  obtain ⟨m12, m3, hu3, hd3, h12, h3⟩ := sep_iff.mp h123
  obtain ⟨m1, m2, hu2, hd2, h1, h2⟩ := sep_iff.mp h12
  obtain ⟨bindArr, ruleOff, ruleN, partnerArr, flippedArr, inNetArr, outRefArr,
    hb, hro, hrn, hpa, hfl, hin, hout, hnet⟩ := pop_netTables hN4 hN1 hIn4 hOut4 h2
  obtain ⟨stkN, stkP, memoN, memoV, dense, gsy, gcl, gch,
    hsn, hsp, hmn, hmv, hdn, hgy, hcl, hch, hgate⟩ := pop_gateScratch h3
  exact ⟨bindArr, ruleOff, ruleN, partnerArr, flippedArr, inNetArr, outRefArr,
    stkN, stkP, memoN, memoV, dense, gsy, gcl, gch,
    hb, hro, hrn, hpa, hfl, hin, hout, hsn, hsp, hmn, hmv, hdn, hgy, hcl, hch,
    sep_iff.mpr ⟨m123, mr, hur, hdr, sep_iff.mpr ⟨m12, m3, hu3, hd3,
      sep_iff.mpr ⟨m1, m2, hu2, hd2, h1, hnet⟩, hgate⟩, hr⟩⟩

end LeanQbe.T.Examples.Arisca.Proofs.Parse
