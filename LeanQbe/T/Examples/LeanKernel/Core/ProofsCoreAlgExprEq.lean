/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
public import LeanQbe.T.Examples.LeanKernel.Core.ExprEq
public import LeanQbe.T.Examples.LeanKernel.Core.Spec
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import Kraken.Separation
/-!
# FrameCalc WP Proofs: `Core/ExprEq.lean` Syntax & Metadata Equality (`ProofsCoreAlgExprEq.lean`)

`Γ`-parametric, `XPost := False`, `<= std3`, `0`-`sorry` FrameCalc WP soundness proofs for the
5 structural syntax/metadata equality functions in `Core/ExprEq.lean`:
1. `lk_string_list_eq` (`lkStringListEqSpec`, `lk_string_list_eq_wp`)
2. `lk_preresolved_list_eq` (`lkPreresolvedListEqSpec`, `lk_preresolved_list_eq_wp`)
3. `lk_syntax_eq` (`lkSyntaxEqSpec`, `lk_syntax_eq_wp`)
4. `lk_data_value_eq` (`lkDataValueEqSpec`, `lk_data_value_eq_wp`)
5. `lk_mdata_eq` (`lkMDataEqSpec`, `lk_mdata_eq_wp`)
-/
set_option autoImplicit false
set_option framecalc.check true
namespace LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
open LeanQbe.T.Examples.LeanKernel.Core.Name LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr LeanQbe.T.Examples.LeanKernel.Core.ExprEq
open LeanQbe.T.Examples.LeanKernel.Core.Spec LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
open scoped LeanQbe.T.FC

/-! ## 1. Separation Projection, Determinism, Lifting, & Call-Lift Helpers -/

private theorem c64_eq {p v1 v2 : BitVec 64} {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (cell64 p v1 ⋆ R1) m) (h2 : (cell64 p v2 ⋆ R2) m) : v1 = v2 :=
  Option.some.inj ((loadVal_cell64 h1).symm.trans (loadVal_cell64 h2))
private theorem c64_l2 {p v1 v2 : BitVec 64} {B1 B2 R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (cell64 p v1 ⋆ B1 ⋆ R1) m) (h2 : (cell64 p v2 ⋆ B2 ⋆ R2) m) : v1 = v2 :=
  c64_eq (by fperm h1 : (cell64 p v1 ⋆ (B1 ⋆ R1)) m)
    (by fperm h2 : (cell64 p v2 ⋆ (B2 ⋆ R2)) m)
private theorem c64_l3 {p v1 v2 : BitVec 64} {B1 C1 B2 C2 R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (cell64 p v1 ⋆ B1 ⋆ C1 ⋆ R1) m) (h2 : (cell64 p v2 ⋆ B2 ⋆ C2 ⋆ R2) m) : v1 = v2 :=
  c64_eq (by fperm h1 : (cell64 p v1 ⋆ (B1 ⋆ C1 ⋆ R1)) m)
    (by fperm h2 : (cell64 p v2 ⋆ (B2 ⋆ C2 ⋆ R2)) m)
private theorem c64_r1 {p v1 v2 : BitVec 64} {A1 A2 R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (A1 ⋆ cell64 p v1 ⋆ R1) m) (h2 : (A2 ⋆ cell64 p v2 ⋆ R2) m) : v1 = v2 :=
  c64_eq (by fperm h1 : (cell64 p v1 ⋆ (A1 ⋆ R1)) m)
    (by fperm h2 : (cell64 p v2 ⋆ (A2 ⋆ R2)) m)
private theorem c64_r2 {p v1 v2 : BitVec 64} {A1 B1 A2 B2 R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (A1 ⋆ cell64 p v1 ⋆ B1 ⋆ R1) m) (h2 : (A2 ⋆ cell64 p v2 ⋆ B2 ⋆ R2) m) : v1 = v2 :=
  c64_eq (by fperm h1 : (cell64 p v1 ⋆ (A1 ⋆ B1 ⋆ R1)) m)
    (by fperm h2 : (cell64 p v2 ⋆ (A2 ⋆ B2 ⋆ R2)) m)
private theorem c64_r3 {p v1 v2 : BitVec 64} {A1 B1 C1 A2 B2 C2 R1 R2 : Mem 64 → Prop}
    {m : Mem 64} (h1 : (A1 ⋆ cell64 p v1 ⋆ B1 ⋆ C1 ⋆ R1) m)
    (h2 : (A2 ⋆ cell64 p v2 ⋆ B2 ⋆ C2 ⋆ R2) m) : v1 = v2 :=
  c64_eq (by fperm h1 : (cell64 p v1 ⋆ (A1 ⋆ B1 ⋆ C1 ⋆ R1)) m)
    (by fperm h2 : (cell64 p v2 ⋆ (A2 ⋆ B2 ⋆ C2 ⋆ R2)) m)
private theorem c8_eq {p : BitVec 64} {v1 v2 : BitVec 8} {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (cell (t := i8) p v1 ⋆ R1) m) (h2 : (cell (t := i8) p v2 ⋆ R2) m) : v1 = v2 :=
  Option.some.inj ((loadVal_cell (by decide) h1).symm.trans (loadVal_cell (by decide) h2))
private theorem c8_r1 {p : BitVec 64} {v1 v2 : BitVec 8} {A1 A2 R1 R2 : Mem 64 → Prop}
    {m : Mem 64} (h1 : (A1 ⋆ cell (t := i8) p v1 ⋆ R1) m)
    (h2 : (A2 ⋆ cell (t := i8) p v2 ⋆ R2) m) : v1 = v2 :=
  c8_eq (by fperm h1 : (cell (t := i8) p v1 ⋆ (A1 ⋆ R1)) m)
    (by fperm h2 : (cell (t := i8) p v2 ⋆ (A2 ⋆ R2)) m)

private theorem sep_h2 {A B R : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ B ⋆ R) m) :
    (A ⋆ (B ⋆ R)) m := by fperm h
private theorem sep_h3 {A B C R : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ B ⋆ C ⋆ R) m) :
    (A ⋆ (B ⋆ C ⋆ R)) m := by fperm h
private theorem sep_h4 {A B C D R : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ B ⋆ C ⋆ D ⋆ R) m) :
    (A ⋆ (B ⋆ C ⋆ D ⋆ R)) m := by fperm h
private theorem sep_h5 {A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ R) m) : (A ⋆ (B ⋆ C ⋆ D ⋆ E ⋆ R)) m := by fperm h

private theorem hdr_tag_eq_of_mem {p : BitVec 64} {h1 h2 : LeanObjHdr} {F1 F2 : Mem 64 → Prop}
    {m : Mem 64} (hm1 : (LeanObjHdr.bytesRep.atPtr p h1 ⋆ F1) m)
    (hm2 : (LeanObjHdr.bytesRep.atPtr p h2 ⋆ F2) m) : h1.tag = h2.tag := by
  have hw : h1.toWord = h2.toWord := c64_eq hm1 hm2
  have ht1 := leanObjHdr_toWord_tag h1; have ht2 := leanObjHdr_toWord_tag h2
  rw [hw] at ht1
  have h64 : h1.tag.setWidth 64 = h2.tag.setWidth 64 := ht1.symm.trans ht2
  apply BitVec.eq_of_toNat_eq; have hn := congrArg BitVec.toNat h64
  have h1lt : h1.tag.toNat < 2 ^ 64 := Nat.lt_trans h1.tag.isLt (by decide)
  have h2lt : h2.tag.toNat < 2 ^ 64 := Nat.lt_trans h2.tag.isLt (by decide)
  simpa only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt] using hn

private theorem bv64_ofNat_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) : a = b := by
  have ht := congrArg BitVec.toNat h
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using ht
private theorem bv64_ult_ofNat_eq {n c : Nat} (hn : n < 2 ^ 64) (hc : c < 2 ^ 64) :
    (BitVec.ofNat 64 c).ult (BitVec.ofNat 64 n) = decide (c < n) := by
  unfold BitVec.ult; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hc]
private theorem bv64_ult_t {a b : BitVec 64} (h : a.toNat < b.toNat) : a.ult b = true := by
  unfold BitVec.ult; exact decide_eq_true h
private theorem bv64_ult_f {a b : BitVec 64} (h : ¬ a.toNat < b.toNat) : a.ult b = false := by
  unfold BitVec.ult; exact decide_eq_false h

private theorem lkStringMemAt_det {p : BitVec 64} {sa sb : List UInt8} {m : Mem 64}
    (hsa : lkStringMemAt p sa m) (hsb : lkStringMemAt p sb m) : sa = sb := by
  rcases hsa with ⟨hla, F1, hm1⟩; rcases hsb with ⟨hlb, F2, hm2⟩
  have hlen : sa.length = sb.length := by have := bv64_ofNat_inj hla hlb (c64_l2 hm1 hm2); omega
  exact List.ext_getElem hlen fun _ hk1 hk2 => by
    obtain ⟨_, hc1⟩ := bytes_get_cell hk1 (by omega)
      (F := cell64 (p + 8#64) (BitVec.ofNat 64 (sa.length + 1)) ⋆ F1) (by fperm hm1)
    obtain ⟨_, hc2⟩ := bytes_get_cell hk2 (by omega)
      (F := cell64 (p + 8#64) (BitVec.ofNat 64 (sb.length + 1)) ⋆ F2) (by fperm hm2)
    exact UInt8.eq_of_toBitVec_eq (c8_eq hc1 hc2)
private theorem lkStringMemAt_lift_m {F : Mem 64 → Prop} {mR m' : Mem 64}
    (hF : (F ⋆ Eq mR) m') {p : BitVec 64} {s : List UInt8} (hs : lkStringMemAt p s mR) :
    lkStringMemAt p s m' :=
  let ⟨hlen, R, hm⟩ := hs; ⟨hlen, R ⋆ F, sep_eq_lift hm hF⟩
private theorem lkSubstringRawAt_det {p : BitVec 64} {ra rb : LkSubstringRaw} {m : Mem 64}
    (hra : lkSubstringRawAt p ra m) (hrb : lkSubstringRawAt p rb m) : ra = rb := by
  rcases hra with ⟨_, _, _, _, hma, hSa, _, hba, _, hea⟩
  rcases hrb with ⟨_, _, _, _, hmb, hSb, _, hbb, _, heb⟩
  have hsp := c64_l3 hma hmb; have hbp := c64_r2 hma hmb; have hep := c64_r1 hma hmb
  subst hsp hbp hep; cases ra; cases rb; dsimp only at hSa hSb hba hbb hea heb
  rw [lkStringMemAt_det hSa hSb, ← hba, hbb, ← hea, heb]
private theorem lkSubstringRawAt_lift_m {F : Mem 64 → Prop} {mR m' : Mem 64}
    (hF : (F ⋆ Eq mR) m') {p : BitVec 64} {ss : LkSubstringRaw}
    (hs : lkSubstringRawAt p ss mR) : lkSubstringRawAt p ss m' :=
  let ⟨sp, bp, ep, R, hm, hS, hsb, hb, hse, he⟩ := hs
  ⟨sp, bp, ep, R ⋆ F, sep_eq_lift hm hF, lkStringMemAt_lift_m hF hS, hsb, hb, hse, he⟩
private theorem lkListMemAt_det {α : Type} {Elem : BitVec 64 → α → Prop} {m : Mem 64} :
    ∀ {p : BitVec 64} {l1 l2 : List α},
      lkListMemAt Elem m l1 p → lkListMemAt Elem m l2 p →
      (∀ q x1 x2, Elem q x1 → Elem q x2 → x1 = x2) → l1 = l2
  | _, [], [], _, _, _ => rfl
  | _, [], _ :: _, h1, h2, _ => by subst h1; exact absurd h2.1 (by decide)
  | _, _ :: _, [], h1, h2, _ => by subst h2; exact absurd h1.1 (by decide)
  | _, _ :: _, _ :: _, h1, h2, hDet => by
    rcases h1 with ⟨_, _, hp1, _, _, _, hm1, hx, hxs⟩
    rcases h2 with ⟨_, _, _, _, _, _, hm2, hy, hys⟩
    have hhp := c64_r2 hm1 hm2; have htp := c64_r1 hm1 hm2; subst hhp htp
    rw [hDet hp1 _ _ hx hy, lkListMemAt_det hxs hys hDet]
private theorem lkListMemAt_lift_m {α : Type} {Elem1 Elem2 : BitVec 64 → α → Prop}
    {F : Mem 64 → Prop} {mR m' : Mem 64} (hF : (F ⋆ Eq mR) m')
    (hElem : ∀ q x, Elem1 q x → Elem2 q x) :
    ∀ {xs : List α} {p : BitVec 64}, lkListMemAt Elem1 mR xs p → lkListMemAt Elem2 m' xs p
  | [], _, h => h
  | _ :: _, _, h =>
    let ⟨hns, hdr, hp, tp, R, ht, hm, hx, hxs⟩ := h
    ⟨hns, hdr, hp, tp, R ⋆ F, ht, sep_eq_lift hm hF, hElem hp _ hx, lkListMemAt_lift_m hF hElem hxs⟩
private abbrev lkPreresTag : LkSyntaxPreresolved → BitVec 32
  | .namespace _ => 0#32 | .decl _ _ => 1#32
private theorem lkPreresMemAt_hdr {NatAt : BitVec 64 → Nat → Prop} {m : Mem 64}
    {pr : LkSyntaxPreresolved} {p : BitVec 64} (h : lkSyntaxPreresolvedMemAt NatAt m pr p) :
    isTaggedScalar p = false ∧
    ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
      hdr.tag.setWidth 32 = lkPreresTag pr ∧ (LeanObjHdr.bytesRep.atPtr p hdr ⋆ R) m := by
  cases pr with
  | «namespace» _ => rcases h with ⟨hns, hdr, _, _, ht, hm, _⟩
                     exact ⟨hns, hdr, _, by rw [ht]; rfl, sep_h2 hm⟩
  | decl _ _ => rcases h with ⟨hns, hdr, _, _, _, ht, hm, _, _⟩
                exact ⟨hns, hdr, _, by rw [ht]; rfl, sep_h3 hm⟩
private theorem lkSyntaxPreresolvedMemAt_det {NatAt : BitVec 64 → Nat → Prop} {m : Mem 64}
    (hNatDet : ∀ p k1 k2, NatAt p k1 → NatAt p k2 → k1 = k2) {p : BitVec 64}
    {a b : LkSyntaxPreresolved} (ha : lkSyntaxPreresolvedMemAt NatAt m a p)
    (hb : lkSyntaxPreresolvedMemAt NatAt m b p) : a = b := by
  have hNmDet := lkNameMemDet_of_nat_det (m := m) hNatDet
  obtain ⟨_, _, _, htA, hmA0⟩ := lkPreresMemAt_hdr ha
  obtain ⟨_, _, _, htB, hmB0⟩ := lkPreresMemAt_hdr hb
  have htag : lkPreresTag a = lkPreresTag b := by rw [← htA, ← htB, hdr_tag_eq_of_mem hmA0 hmB0]
  cases a <;> cases b <;> try (simp [lkPreresTag] at htag)
  · rcases ha with ⟨_, _, npa, _, _, hmA, hna⟩; rcases hb with ⟨_, _, _, _, _, hmB, hnb⟩
    have hnp := c64_r1 hmA hmB; subst hnp; rw [hNmDet _ _ npa hna hnb]
  · rcases ha with ⟨_, _, npa, _, _, _, hmA, hna, hfa⟩
    rcases hb with ⟨_, _, _, _, _, _, hmB, hnb, hfb⟩
    have hnp := c64_r2 hmA hmB; have hfp := c64_r1 hmA hmB; subst hnp hfp
    rw [hNmDet _ _ npa hna hnb, lkListMemAt_det hfa hfb (fun _ _ _ => lkStringMemAt_det)]
private theorem lkSyntaxPreresolvedMemAt_lift_m {NatAt : BitVec 64 → Nat → Prop}
    {F : Mem 64 → Prop} {mR m' : Mem 64} (hF : (F ⋆ Eq mR) m') {pr : LkSyntaxPreresolved}
    {p : BitVec 64} (hpr : lkSyntaxPreresolvedMemAt NatAt mR pr p) :
    lkSyntaxPreresolvedMemAt NatAt m' pr p := by
  cases pr with
  | «namespace» _ => rcases hpr with ⟨hns, hdr, np, R, ht, hm, hnm⟩
                     exact ⟨hns, hdr, np, R ⋆ F, ht, sep_eq_lift hm hF, lkNameMemAt_lift_m hF hnm⟩
  | decl _ _ => rcases hpr with ⟨hns, hdr, np, fp, R, ht, hm, hnm, hflds⟩
                exact ⟨hns, hdr, np, fp, R ⋆ F, ht, sep_eq_lift hm hF, lkNameMemAt_lift_m hF hnm,
                  lkListMemAt_lift_m hF (fun _ _ => lkStringMemAt_lift_m hF) hflds⟩
private theorem array64_eq_of_mem {base : BitVec 64} {xs ys : List (BitVec 64)}
    {F1 F2 : Mem 64 → Prop} {m : Mem 64} (hlen : xs.length = ys.length)
    (h1 : (array64 base xs ⋆ F1) m) (h2 : (array64 base ys ⋆ F2) m) : xs = ys :=
  List.ext_getElem hlen fun _ hk1 hk2 =>
    Option.some.inj ((loadVal_array64 hk1 h1).symm.trans (loadVal_array64 hk2 h2))
private theorem lkSyntaxListMemAt_len {NatAt : BitVec 64 → Nat → Prop} {m : Mem 64} :
    ∀ {args : List LkSyntax} {elems : List (BitVec 64)},
      lkSyntaxListMemAt NatAt m args elems → args.length = elems.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, h⟩ => congrArg Nat.succ (lkSyntaxListMemAt_len h)
  | [], _ :: _, h | _ :: _, [], h => False.elim h
private theorem lkSyntaxListMemAt_getElem {NatAt : BitVec 64 → Nat → Prop} {m : Mem 64} :
    ∀ {args : List LkSyntax} {elems : List (BitVec 64)},
      lkSyntaxListMemAt NatAt m args elems →
      ∀ (k : Nat) (hk1 : k < args.length) (hk2 : k < elems.length),
        lkSyntaxMemAt NatAt m args[k] elems[k]
  | [], _, _, _, hk1, _ => absurd hk1 (Nat.not_lt_zero _)
  | _ :: _, [], h, _, _, _ => False.elim h
  | _ :: _, _ :: _, ⟨hx, _⟩, 0, _, _ => hx
  | _ :: _, _ :: _, ⟨_, hxs⟩, k + 1, hk1, hk2 =>
      lkSyntaxListMemAt_getElem hxs k (Nat.lt_of_succ_lt_succ hk1) (Nat.lt_of_succ_lt_succ hk2)
private abbrev lkSyntaxTag : LkSyntax → BitVec 32
  | .missing => 0#32 | .node _ _ _ => 1#32 | .atom _ _ => 2#32 | .ident _ _ _ _ => 3#32
private theorem lkSyntaxMemAt_hdr {NatAt : BitVec 64 → Nat → Prop} {m : Mem 64}
    {s : LkSyntax} {p : BitVec 64} (hs : lkSyntaxMemAt NatAt m s p) :
    (s = .missing ∧ p = 1#64) ∨
    (isTaggedScalar p = false ∧
      ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
        hdr.tag.setWidth 32 = lkSyntaxTag s ∧ (LeanObjHdr.bytesRep.atPtr p hdr ⋆ R) m) := by
  cases s with
  | missing => exact Or.inl ⟨rfl, hs⟩
  | node _ _ _ => rcases hs with ⟨hns, hdr, _, _, _, _, _, _, ht, hm, _, _, _, _⟩
                  exact Or.inr ⟨hns, hdr, _, by rw [ht]; rfl, sep_h4 hm⟩
  | atom _ _ => rcases hs with ⟨hns, hdr, _, _, _, ht, hm, _⟩
                exact Or.inr ⟨hns, hdr, _, by rw [ht]; rfl, sep_h3 hm⟩
  | ident _ _ _ _ => rcases hs with ⟨hns, hdr, _, _, _, _, _, ht, hm, _, _, _⟩
                     exact Or.inr ⟨hns, hdr, _, by rw [ht]; rfl, sep_h5 hm⟩
private theorem lkSyntaxMemAt_tag_eq {NatAt : BitVec 64 → Nat → Prop} {m : Mem 64}
    {sa sb : LkSyntax} {p : BitVec 64}
    (ha : lkSyntaxMemAt NatAt m sa p) (hb : lkSyntaxMemAt NatAt m sb p) :
    lkSyntaxTag sa = lkSyntaxTag sb := by
  rcases lkSyntaxMemAt_hdr ha with ⟨rfl, rfl⟩ | ⟨hnsA, _, _, htA, hmA⟩
  · rcases lkSyntaxMemAt_hdr hb with ⟨rfl, _⟩ | ⟨hnsB, _⟩
    · rfl
    · exact absurd hnsB (by decide)
  · rcases lkSyntaxMemAt_hdr hb with ⟨_, rfl⟩ | ⟨_, _, _, htB, hmB⟩
    · exact absurd hnsA (by decide)
    · rw [← htA, ← htB, hdr_tag_eq_of_mem hmA hmB]

mutual
private theorem lkSyntaxMemAt_beq_det {NatAt : BitVec 64 → Nat → Prop} {m : Mem 64}
    (hNatDet : ∀ p k1 k2, NatAt p k1 → NatAt p k2 → k1 = k2) :
    ∀ (sa sb : LkSyntax) (p : BitVec 64),
      lkSyntaxMemAt NatAt m sa p → lkSyntaxMemAt NatAt m sb p → sa.beq sb = true
  | sa, sb, p, ha, hb => by
    have htag := lkSyntaxMemAt_tag_eq ha hb
    have hNmDet := lkNameMemDet_of_nat_det (m := m) hNatDet
    cases sa <;> cases sb <;> try (simp [lkSyntaxTag] at htag)
    · rfl
    · rename_i _ ka argsA _ kb argsB
      rcases ha with ⟨_, _, _, kpA, apA, elemsA, _, RaA, _, hmA, hkA, hlenA, harrA, hlistA⟩
      rcases hb with ⟨_, _, _, _, _, elemsB, _, RaB, _, hmB, hkB, hlenB, harrB, hlistB⟩
      have hkp := c64_r2 hmA hmB; have hap := c64_r1 hmA hmB; subst hkp hap
      have hlenEq := bv64_ofNat_inj hlenA hlenB (c64_l2 harrA harrB)
      have helemsEq : elemsA = elemsB := array64_eq_of_mem hlenEq
        (by fperm harrA : (array64 (apA + 24#64) elemsA ⋆
          (cell64 (apA + 8#64) (BitVec.ofNat 64 elemsA.length) ⋆ RaA)) m)
        (by fperm harrB : (array64 (apA + 24#64) elemsB ⋆
          (cell64 (apA + 8#64) (BitVec.ofNat 64 elemsB.length) ⋆ RaB)) m)
      subst helemsEq; rw [hNmDet ka kb kpA hkA hkB]
      simp only [LkSyntax.beq, beq_self_eq_true, Bool.true_and]
      exact lkSyntaxListMemAt_beq_det hNatDet argsA argsB elemsA hlistA hlistB
    · rcases ha with ⟨_, _, _, _, _, _, hmA, hsA⟩; rcases hb with ⟨_, _, _, _, _, _, hmB, hsB⟩
      have hvp := c64_r1 hmA hmB; subst hvp; simp [LkSyntax.beq, lkStringMemAt_det hsA hsB]
    · rename_i _ _ va _ _ _ vb _
      rcases ha with ⟨_, _, _, _, vpA, _, _, _, hmA, hrA, hvA, hpA⟩
      rcases hb with ⟨_, _, _, _, _, _, _, _, hmB, hrB, hvB, hpB⟩
      have hrp := c64_r3 hmA hmB; have hvp := c64_r2 hmA hmB; have hpp := c64_r1 hmA hmB
      subst hrp hvp hpp
      rw [lkSubstringRawAt_det hrA hrB, hNmDet va vb vpA hvA hvB,
        lkListMemAt_det hpA hpB (fun _ _ _ => lkSyntaxPreresolvedMemAt_det hNatDet)]
      simp [LkSyntax.beq, LkSubstringRaw.beq]

private theorem lkSyntaxListMemAt_beq_det {NatAt : BitVec 64 → Nat → Prop} {m : Mem 64}
    (hNatDet : ∀ p k1 k2, NatAt p k1 → NatAt p k2 → k1 = k2) :
    ∀ (as1 as2 : List LkSyntax) (elems : List (BitVec 64)),
      lkSyntaxListMemAt NatAt m as1 elems → lkSyntaxListMemAt NatAt m as2 elems →
      LkSyntax.beqList as1 as2 = true
  | [], [], [], _, _ => rfl
  | x :: xs, y :: ys, e :: es, h1, h2 => by
    simp only [LkSyntax.beqList, lkSyntaxMemAt_beq_det hNatDet x y e h1.1 h2.1,
      lkSyntaxListMemAt_beq_det hNatDet xs ys es h1.2 h2.2, Bool.and_true]
  | [], _ :: _, [], _, h2 | [], _, _ :: _, h1, _ | _ :: _, _, [], h1, _
  | _ :: _, [], _ :: _, _, h2 => False.elim (by first | exact h1 | exact h2)
end

public section

mutual
theorem lkSyntaxMemAt_lift_m {NatAt : BitVec 64 → Nat → Prop} {F : Mem 64 → Prop}
    {mR m' : Mem 64} (hF : (F ⋆ Eq mR) m') :
    ∀ {s : LkSyntax} {p : BitVec 64}, lkSyntaxMemAt NatAt mR s p → lkSyntaxMemAt NatAt m' s p
  | .missing, _, h => h
  | .node _ _ _, _, h =>
    let ⟨hns, hdr, ip, kp, ap, elems, R, Ra, ht, hm, hk, hlen, harr, hlist⟩ := h
    ⟨hns, hdr, ip, kp, ap, elems, R ⋆ F, Ra ⋆ F, ht, sep_eq_lift hm hF, lkNameMemAt_lift_m hF hk,
      hlen, sep_eq_lift harr hF, lkSyntaxListMemAt_lift_m hF hlist⟩
  | .atom _ _, _, h =>
    let ⟨hns, hdr, ip, vp, R, ht, hm, hs⟩ := h
    ⟨hns, hdr, ip, vp, R ⋆ F, ht, sep_eq_lift hm hF, lkStringMemAt_lift_m hF hs⟩
  | .ident _ _ _ _, _, h =>
    let ⟨hns, hdr, ip, rp, vp, pp, R, ht, hm, hr, hv, hp⟩ := h
    ⟨hns, hdr, ip, rp, vp, pp, R ⋆ F, ht, sep_eq_lift hm hF, lkSubstringRawAt_lift_m hF hr,
      lkNameMemAt_lift_m hF hv,
      lkListMemAt_lift_m hF (fun _ _ => lkSyntaxPreresolvedMemAt_lift_m hF) hp⟩

theorem lkSyntaxListMemAt_lift_m {NatAt : BitVec 64 → Nat → Prop} {F : Mem 64 → Prop}
    {mR m' : Mem 64} (hF : (F ⋆ Eq mR) m') :
    ∀ {args : List LkSyntax} {elems : List (BitVec 64)},
      lkSyntaxListMemAt NatAt mR args elems → lkSyntaxListMemAt NatAt m' args elems
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨hx, hxs⟩ => ⟨lkSyntaxMemAt_lift_m hF hx, lkSyntaxListMemAt_lift_m hF hxs⟩
  | [], _ :: _, h | _ :: _, [], h => False.elim h
end
end

private abbrev lkDataValueTag32 : LkDataValue → BitVec 32
  | .ofString _ => 0#32 | .ofBool _ => 1#32 | .ofName _ => 2#32
  | .ofNat _ => 3#32 | .ofInt _ => 4#32 | .ofSyntax _ => 5#32
private theorem lkDataValueMemAt_hdr {NatAt : BitVec 64 → Nat → Prop}
    {IntAt : BitVec 64 → Int → Prop} {m : Mem 64} {dv : LkDataValue} {p : BitVec 64}
    (h : lkDataValueMemAt NatAt IntAt m dv p) :
    isTaggedScalar p = false ∧
    ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
      hdr.tag.setWidth 32 = lkDataValueTag32 dv ∧ (LeanObjHdr.bytesRep.atPtr p hdr ⋆ R) m := by
  cases dv with
  | ofBool _ => rcases h with ⟨hns, hdr, _, ht, hm⟩
                exact ⟨hns, hdr, _, by rw [ht]; rfl, sep_h2 hm⟩
  | ofString _ | ofName _ | ofNat _ | ofInt _ | ofSyntax _ =>
    rcases h with ⟨hns, hdr, _, _, ht, hm, _⟩; exact ⟨hns, hdr, _, by rw [ht]; rfl, sep_h2 hm⟩
private theorem lkDataValueMemAt_beq_det {NatAt : BitVec 64 → Nat → Prop}
    {IntAt : BitVec 64 → Int → Prop} {m : Mem 64}
    (hNatDet : ∀ p k1 k2, NatAt p k1 → NatAt p k2 → k1 = k2)
    (hIntC : LkIntPairCompat IntAt m) {p : BitVec 64} {dva dvb : LkDataValue}
    (ha : lkDataValueMemAt NatAt IntAt m dva p) (hb : lkDataValueMemAt NatAt IntAt m dvb p) :
    dva.beq dvb = true := by
  obtain ⟨_, _, _, htA, hmA⟩ := lkDataValueMemAt_hdr ha
  obtain ⟨_, _, _, htB, hmB⟩ := lkDataValueMemAt_hdr hb
  have htag : lkDataValueTag32 dva = lkDataValueTag32 dvb := by
    rw [← htA, ← htB, hdr_tag_eq_of_mem hmA hmB]
  cases dva <;> cases dvb <;> try (simp [lkDataValueTag32] at htag)
  · rcases ha with ⟨_, _, _, _, _, hm1, hs1⟩; rcases hb with ⟨_, _, _, _, _, hm2, hs2⟩
    have hsp := c64_r1 hm1 hm2; subst hsp; simp [LkDataValue.beq, lkStringMemAt_det hs1 hs2]
  · rename_i ba bb; rcases ha with ⟨_, _, _, _, hm1⟩; rcases hb with ⟨_, _, _, _, hm2⟩
    have hb8 := c8_r1 hm1 hm2; cases ba <;> cases bb <;> simp at hb8 ⊢ <;> rfl
  · rcases ha with ⟨_, _, np1, _, _, hm1, hn1⟩; rcases hb with ⟨_, _, _, _, _, hm2, hn2⟩
    have hnp := c64_r1 hm1 hm2; subst hnp
    simp [LkDataValue.beq, lkNameMemDet_of_nat_det (m := m) hNatDet _ _ np1 hn1 hn2]
  · rcases ha with ⟨_, _, np1, _, _, hm1, hn1⟩; rcases hb with ⟨_, _, _, _, _, hm2, hn2⟩
    have hnp := c64_r1 hm1 hm2; subst hnp; simp [LkDataValue.beq, hNatDet np1 _ _ hn1 hn2]
  · rcases ha with ⟨_, _, ip1, _, _, hm1, hi1⟩; rcases hb with ⟨_, _, _, _, _, hm2, hi2⟩
    have hip := c64_r1 hm1 hm2; subst hip
    have hz := hIntC ip1 ip1 _ _ hi1 hi2; rw [ite_eq_left rfl] at hz; simp [LkDataValue.beq, hz]
  · rcases ha with ⟨_, _, sp1, _, _, hm1, hs1⟩; rcases hb with ⟨_, _, _, _, _, hm2, hs2⟩
    have hsp := c64_r1 hm1 hm2; subst hsp; exact lkSyntaxMemAt_beq_det hNatDet _ _ sp1 hs1 hs2
private theorem lkMDataEntryMemAt_beq_det {NatAt : BitVec 64 → Nat → Prop}
    {IntAt : BitVec 64 → Int → Prop} {m : Mem 64}
    (hNatDet : ∀ p k1 k2, NatAt p k1 → NatAt p k2 → k1 = k2)
    (hIntC : LkIntPairCompat IntAt m) {p : BitVec 64} {ka kb : LkName} {va vb : LkDataValue}
    (ha : lkMDataEntryMemAt NatAt IntAt m (ka, va) p)
    (hb : lkMDataEntryMemAt NatAt IntAt m (kb, vb) p) : ka = kb ∧ va.beq vb = true := by
  rcases ha with ⟨_, _, kpa, _, _, hmA, hkA, hvA⟩
  rcases hb with ⟨_, _, _, _, _, hmB, hkB, hvB⟩
  have hkp := c64_r2 hmA hmB; have hvp := c64_r1 hmA hmB; subst hkp hvp
  exact ⟨lkNameMemDet_of_nat_det (m := m) hNatDet ka kb kpa hkA hkB,
    lkDataValueMemAt_beq_det hNatDet hIntC hvA hvB⟩
private theorem lkMDataMemAt_beq_det {NatAt : BitVec 64 → Nat → Prop}
    {IntAt : BitVec 64 → Int → Prop} {m : Mem 64}
    (hNatDet : ∀ p k1 k2, NatAt p k1 → NatAt p k2 → k1 = k2)
    (hIntC : LkIntPairCompat IntAt m) :
    ∀ {p : BitVec 64} {mda mdb : LkMData},
      lkMDataMemAt NatAt IntAt m mda p → lkMDataMemAt NatAt IntAt m mdb p →
      lkMDataBeq mda mdb = true
  | _, [], [], _, _ => rfl
  | _, [], _ :: _, h1, h2 => by subst h1; exact absurd h2.1 (by decide)
  | _, _ :: _, [], h1, h2 => by subst h2; exact absurd h1.1 (by decide)
  | _, (_, _) :: _, (_, _) :: _, h1, h2 => by
    rcases h1 with ⟨_, _, _, _, _, _, hm1, hx, hxs⟩
    rcases h2 with ⟨_, _, _, _, _, _, hm2, hy, hys⟩
    have hhp := c64_r2 hm1 hm2; have htp := c64_r1 hm1 hm2; subst hhp htp
    obtain ⟨hk, hv⟩ := lkMDataEntryMemAt_beq_det hNatDet hIntC hx hy; subst hk
    simp only [lkMDataBeq, beq_self_eq_true, Bool.true_and, hv,
      lkMDataMemAt_beq_det hNatDet hIntC hxs hys]

public section

theorem lkDataValueMemAt_lift_m {NatAt : BitVec 64 → Nat → Prop}
    {IntAt : BitVec 64 → Int → Prop} {F : Mem 64 → Prop} {mR m' : Mem 64}
    (hF : (F ⋆ Eq mR) m') {dv : LkDataValue} {p : BitVec 64}
    (h : lkDataValueMemAt NatAt IntAt mR dv p) : lkDataValueMemAt NatAt IntAt m' dv p := by
  cases dv with
  | ofString _ => rcases h with ⟨hns, hdr, sp, R, ht, hm, hs⟩
                  exact ⟨hns, hdr, sp, R ⋆ F, ht, sep_eq_lift hm hF, lkStringMemAt_lift_m hF hs⟩
  | ofBool _ => rcases h with ⟨hns, hdr, R, ht, hm⟩
                exact ⟨hns, hdr, R ⋆ F, ht, sep_eq_lift hm hF⟩
  | ofName _ => rcases h with ⟨hns, hdr, np, R, ht, hm, hn⟩
                exact ⟨hns, hdr, np, R ⋆ F, ht, sep_eq_lift hm hF, lkNameMemAt_lift_m hF hn⟩
  | ofNat _ | ofInt _ => rcases h with ⟨hns, hdr, q, R, ht, hm, hq⟩
                         exact ⟨hns, hdr, q, R ⋆ F, ht, sep_eq_lift hm hF, hq⟩
  | ofSyntax _ => rcases h with ⟨hns, hdr, sp, R, ht, hm, hs⟩
                  exact ⟨hns, hdr, sp, R ⋆ F, ht, sep_eq_lift hm hF, lkSyntaxMemAt_lift_m hF hs⟩
theorem lkMDataMemAt_lift_m {NatAt : BitVec 64 → Nat → Prop}
    {IntAt : BitVec 64 → Int → Prop} {F : Mem 64 → Prop} {mR m' : Mem 64}
    (hF : (F ⋆ Eq mR) m') {md : LkMData} {p : BitVec 64}
    (h : lkMDataMemAt NatAt IntAt mR md p) : lkMDataMemAt NatAt IntAt m' md p :=
  lkListMemAt_lift_m hF (fun _ kv hkv => by
    rcases kv with ⟨_, _⟩; rcases hkv with ⟨hns, hdr, kp, vp, R, hm, hk, hv⟩
    exact ⟨hns, hdr, kp, vp, R ⋆ F, sep_eq_lift hm hF, lkNameMemAt_lift_m hF hk,
      lkDataValueMemAt_lift_m hF hv⟩) h
end

private abbrev op2 (c : OpCode [i64, i64] [i64]) (a b : Arg Val i64)
    (k : Tup Val [i64] → Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  Expr.let_ ⟨c, (a, b, PUnit.unit)⟩ k
private abbrev cmp64 (o : CmpOp) (a b : Arg Val i64)
    (k : Tup Val [Ty.bool] → Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  Expr.let_ ⟨OpCode.cmp o i64 Ty.bool rfl, (a, b, PUnit.unit)⟩ k
private abbrev cmp32 (o : CmpOp) (a b : Arg Val i32)
    (k : Tup Val [Ty.bool] → Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  Expr.let_ ⟨OpCode.cmp o i32 Ty.bool rfl, (a, b, PUnit.unit)⟩ k
private abbrev cFree (rt stk : BitVec 64) (r : BitVec 32) : Expr Val Cont [i32] :=
  .call (as := [i64, i64]) (bs := []) "c0_mheap_free"
    (Arg.var rt, Arg.var stk, PUnit.unit) fun _ => .ret (Arg.imm r, PUnit.unit)
private abbrev cGet (p : BitVec 64) (i : BitVec 32)
    (k : Tup Val [i64] → Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  .call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get" (Arg.var p, Arg.imm i, PUnit.unit) k
private abbrev cCall2 (fn : String) (a b : BitVec 64)
    (k : Tup Val [i32] → Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  .call (as := [i64, i64]) (bs := [i32]) fn (Arg.var a, Arg.var b, PUnit.unit) k
private abbrev cCall3 (fn : String) (a b c : BitVec 64)
    (k : Tup Val [i32] → Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  .call (as := [i64, i64, i64]) (bs := [i32]) fn (Arg.var a, Arg.var b, Arg.var c, PUnit.unit) k

private theorem cmp_t {P Q : Prop} {b : Bool} (hb : b = true) (h : P) :
    (b = true → P) ∧ (b = false → Q) :=
  ⟨fun _ => h, fun hf => absurd (hb.symm.trans hf) (by decide)⟩
private theorem cmp_f {P Q : Prop} {b : Bool} (hb : b = false) (h : Q) :
    (b = true → P) ∧ (b = false → Q) :=
  ⟨fun ht => absurd (ht.symm.trans hb) (by decide), fun _ => h⟩

private theorem wpGet1 {Γ : Env} {Q : Post [i32]} {X : XPost} {p v off : BitVec 64}
    {i : BitVec 32} {A R F : Mem 64 → Prop} {mR m' : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont [i32]} (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hoff : p + 8#64 + (i.setWidth 64 <<< 3) = p + off)
    (hc : (A ⋆ cell64 (p + off) v ⋆ R) mR) (hF : (F ⋆ Eq mR) m')
    (hk : wp Γ Q X (k (v, ())) m') : wp Γ Q X (cGet p i k) m' := by
  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
  refine ⟨v, (A ⋆ R) ⋆ F, ?_, hk⟩
  rw [hoff]; exact sep_eq_lift (by fperm hc : (cell64 (p + off) v ⋆ (A ⋆ R)) mR) hF
private theorem wpGet2 {Γ : Env} {Q : Post [i32]} {X : XPost} {p v off : BitVec 64}
    {i : BitVec 32} {A B R F : Mem 64 → Prop} {mR m' : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont [i32]} (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hoff : p + 8#64 + (i.setWidth 64 <<< 3) = p + off)
    (hc : (A ⋆ cell64 (p + off) v ⋆ B ⋆ R) mR) (hF : (F ⋆ Eq mR) m')
    (hk : wp Γ Q X (k (v, ())) m') : wp Γ Q X (cGet p i k) m' := by
  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
  refine ⟨v, (A ⋆ B ⋆ R) ⋆ F, ?_, hk⟩
  rw [hoff]; exact sep_eq_lift (by fperm hc : (cell64 (p + off) v ⋆ (A ⋆ B ⋆ R)) mR) hF
private theorem wpGet3 {Γ : Env} {Q : Post [i32]} {X : XPost} {p v off : BitVec 64}
    {i : BitVec 32} {A B C R F : Mem 64 → Prop} {mR m' : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont [i32]} (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hoff : p + 8#64 + (i.setWidth 64 <<< 3) = p + off)
    (hc : (A ⋆ cell64 (p + off) v ⋆ B ⋆ C ⋆ R) mR) (hF : (F ⋆ Eq mR) m')
    (hk : wp Γ Q X (k (v, ())) m') : wp Γ Q X (cGet p i k) m' := by
  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
  refine ⟨v, (A ⋆ B ⋆ C ⋆ R) ⋆ F, ?_, hk⟩
  rw [hoff]
  exact sep_eq_lift (by fperm hc : (cell64 (p + off) v ⋆ (A ⋆ B ⋆ C ⋆ R)) mR) hF
private theorem wpStrEq {Γ : Env} {Q : Post [i32]} {X : XPost} {F : Mem 64 → Prop}
    {mR m' : Mem 64} {pa pb : BitVec 64} {sa sb : List UInt8}
    {k : Tup Val [i32] → Expr Val Cont [i32]} (hStrEq : Γ.Has "lk_string_eq" lkStringEqSpec)
    (hF : (F ⋆ Eq mR) m') (ha : lkStringMemAt pa sa mR) (hb : lkStringMemAt pb sb mR)
    (hk : wp Γ Q X (k (if sa == sb then 1#32 else 0#32, ())) m') :
    wp Γ Q X (cCall2 "lk_string_eq" pa pb k) m' := by
  apply wp_call_of_spec; apply hStrEq; dsimp only [vals, Arg.val, lkStringEqSpec]
  by_cases hp : pa = pb
  · subst hp; rw [ite_eq_left rfl]; rw [lkStringMemAt_det ha hb] at hk; simpa using hk
  · rw [ite_eq_right hp]
    exact ⟨sa, sb, lkStringMemAt_lift_m hF ha, lkStringMemAt_lift_m hF hb, hk⟩
private theorem wpSubEq {Γ : Env} {Q : Post [i32]} {X : XPost} {F : Mem 64 → Prop}
    {mR m' : Mem 64} {pa pb : BitVec 64} {sa sb : LkSubstringRaw}
    {k : Tup Val [i32] → Expr Val Cont [i32]}
    (hSubEq : Γ.Has "lk_substring_raw_eq" lkSubstringRawEqSpec) (hF : (F ⋆ Eq mR) m')
    (ha : lkSubstringRawAt pa sa mR) (hb : lkSubstringRawAt pb sb mR)
    (hk : wp Γ Q X (k (if sa.beq sb then 1#32 else 0#32, ())) m') :
    wp Γ Q X (cCall2 "lk_substring_raw_eq" pa pb k) m' := by
  apply wp_call_of_spec; apply hSubEq; dsimp only [vals, Arg.val, lkSubstringRawEqSpec]
  by_cases hp : pa = pb
  · subst hp; rw [ite_eq_left rfl]; rw [lkSubstringRawAt_det ha hb] at hk
    simpa [LkSubstringRaw.beq] using hk
  · rw [ite_eq_right hp]
    exact ⟨sa, sb, lkSubstringRawAt_lift_m hF ha, lkSubstringRawAt_lift_m hF hb, hk⟩
private theorem wpNEq {Γ : Env} {Q : Post [i32]} {X : XPost} {NatAt : BitVec 64 → Nat → Prop}
    {F : Mem 64 → Prop} {mR m' : Mem 64} {pool pa pb : BitVec 64} {na nb : LkName}
    {k : Tup Val [i32] → Expr Val Cont [i32]} (hNEq : Γ.Has "lk_name_eq" lkNameEqSpec)
    (hF : (F ⋆ Eq mR) m') (hC : LkNatPairCompat NatAt mR) (ha : lkNameMemAt NatAt mR na pa)
    (hb : lkNameMemAt NatAt mR nb pb)
    (hk : wp Γ Q X (k (if na == nb then 1#32 else 0#32, ())) m') :
    wp Γ Q X (cCall3 "lk_name_eq" pool pa pb k) m' := by
  apply wp_call_of_spec; apply hNEq
  exact ⟨NatAt, na, nb, lkNatPairCompat_lift_m hF hC, lkNameMemDet_of_nat_det (m := m') hC.2,
    lkNameMemAt_lift_m hF ha, lkNameMemAt_lift_m hF hb, hk⟩
private theorem wpNatBeq {Γ : Env} {Q : Post [i32]} {X : XPost} {NatAt : BitVec 64 → Nat → Prop}
    {F : Mem 64 → Prop} {mR m' : Mem 64} {pool pa pb : BitVec 64} {na nb : Nat}
    {k : Tup Val [i64] → Expr Val Cont [i32]} (hNatBeq : Γ.Has "lk_nat_beq" lkNatBeqSpec)
    (hF : (F ⋆ Eq mR) m') (hC : LkNatPairCompat NatAt mR) (ha : NatAt pa na) (hb : NatAt pb nb)
    (hk : wp Γ Q X (k (if na = nb then 1#64 else 0#64, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64]) (bs := [i64]) "lk_nat_beq"
      (Arg.var pool, Arg.var pa, Arg.var pb, PUnit.unit) k) m' := by
  apply wp_call_of_spec; apply hNatBeq
  let ⟨R, hm⟩ := hC.1 pa pb na nb ha hb; exact ⟨na, nb, R ⋆ F, sep_eq_lift hm hF, hk⟩
private theorem wpIntEq {Γ : Env} {Q : Post [i32]} {X : XPost} {IntAt : BitVec 64 → Int → Prop}
    {F : Mem 64 → Prop} {mR m' : Mem 64} {pa pb : BitVec 64} {za zb : Int}
    {k : Tup Val [i32] → Expr Val Cont [i32]} (hIntEq : Γ.Has "lk_int_eq" lkIntEqSpec)
    (hF : (F ⋆ Eq mR) m') (hIntC : LkIntPairCompat IntAt mR) (ha : IntAt pa za) (hb : IntAt pb zb)
    (hk : wp Γ Q X (k (if za == zb then 1#32 else 0#32, ())) m') :
    wp Γ Q X (cCall2 "lk_int_eq" pa pb k) m' := by
  apply wp_call_of_spec; apply hIntEq; dsimp only [vals, Arg.val, lkIntEqSpec]
  have hc := lkIntPairCompat_lift_m hF hIntC pa pb za zb ha hb
  by_cases hp : pa = pb
  · rw [ite_eq_left hp] at hc ⊢; subst hc; simpa using hk
  · rw [ite_eq_right hp] at hc ⊢
    by_cases hsc : isTaggedScalar pa = true ∨ isTaggedScalar pb = true
    · rw [ite_eq_left hsc] at hc ⊢; rw [beq_false_of_ne hc] at hk; exact hk
    · rw [ite_eq_right hsc] at hc ⊢
      rcases hc with ⟨sa, sb, la, lb, hma, hmb, heq⟩
      exact ⟨sa, sb, la, lb, hma, hmb, by rw [heq]; exact hk⟩
private theorem wpTagSyn {Γ : Env} {Q : Post [i32]} {X : XPost} {NatAt : BitVec 64 → Nat → Prop}
    {F : Mem 64 → Prop} {mR m' : Mem 64} {s : LkSyntax} {p : BitVec 64}
    {k : Tup Val [i32] → Expr Val Cont [i32]} (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hF : (F ⋆ Eq mR) m') (hs : lkSyntaxMemAt NatAt mR s p)
    (hk : wp Γ Q X (k (lkSyntaxTag s, ())) m') :
    wp Γ Q X (.call (as := [i64]) (bs := [i32]) "lk_obj_tag" (Arg.var p, PUnit.unit) k) m' := by
  apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
  rcases lkSyntaxMemAt_hdr hs with ⟨rfl, rfl⟩ | ⟨hns, hdr, R, ht, hm⟩
  · rw [ite_eq_left (by decide)]; exact hk
  · rw [ite_eq_right (by simp [hns])]; refine ⟨hdr, R ⋆ F, sep_eq_lift hm hF, ?_⟩; rw [ht]; exact hk
private theorem wpTagDv {Γ : Env} {Q : Post [i32]} {X : XPost} {NatAt : BitVec 64 → Nat → Prop}
    {IntAt : BitVec 64 → Int → Prop} {F : Mem 64 → Prop} {mR m' : Mem 64} {dv : LkDataValue}
    {p : BitVec 64} {k : Tup Val [i32] → Expr Val Cont [i32]}
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hF : (F ⋆ Eq mR) m')
    (hdv : lkDataValueMemAt NatAt IntAt mR dv p)
    (hk : wp Γ Q X (k (lkDataValueTag32 dv, ())) m') :
    wp Γ Q X (.call (as := [i64]) (bs := [i32]) "lk_obj_tag" (Arg.var p, PUnit.unit) k) m' := by
  obtain ⟨hns, hdr, R, ht, hm⟩ := lkDataValueMemAt_hdr hdv
  apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
  rw [ite_eq_right (by simp [hns])]; refine ⟨hdr, R ⋆ F, sep_eq_lift hm hF, ?_⟩; rw [ht]; exact hk

private theorem list_cons_beq_tail {α : Type} [BEq α] [LawfulBEq α] (x : α) (xs ys : List α) :
    (x :: xs == x :: ys) = (xs == ys) := by
  by_cases h : xs = ys
  · subst h; simp
  · rw [beq_false_of_ne h, beq_false_of_ne fun he => h (by injection he)]
private theorem list_cons_beq_ne_hd {α : Type} [BEq α] [LawfulBEq α] {x y : α} (h : x ≠ y)
    (xs ys : List α) : (x :: xs == y :: ys) = false :=
  beq_false_of_ne fun he => h (by injection he)
private theorem eq_emp_self (m : Mem 64) : (emp ⋆ Eq m) m := by rw [emp_sep]

private theorem lkListEqPrefix_wp {α : Type} {Γ : Env} {Q : Post [i32]} {X : XPost}
    {Elem : BitVec 64 → α → Prop} {mR m1 : Mem 64} {a b : BitVec 64} {la lb : List α}
    {kCons : Expr Val Cont [i32]} (hne : a ≠ b)
    (ha : lkListMemAt Elem mR la a) (hb : lkListMemAt Elem mR lb b)
    (hNilCons : ∀ y ys, la = [] → lb = y :: ys → Q (0#32, ()) m1)
    (hConsNil : ∀ x xs, la = x :: xs → lb = [] → Q (0#32, ()) m1)
    (hCons : ∀ x xs y ys, la = x :: xs → lb = y :: ys → wp Γ Q X kCons m1) :
    wp Γ Q X
      (Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun psa =>
        Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun psb =>
          Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
            cmp32 .ne (Arg.var psa.fst) (Arg.var psb.fst) fun c3 =>
            Expr.jnz (Arg.var c3.fst) (Expr.ret (Arg.imm 0, PUnit.unit)) kCons) Blocks.nil)
          fun J3 => cmp32 .ne (Arg.var psa.fst) (Arg.imm 0) fun c1 =>
            Expr.jnz (Arg.var c1.fst) (cmp32 .ne (Arg.var psb.fst) (Arg.imm 0) fun c2 =>
              Expr.jnz (Arg.var c2.fst) (Expr.ret (Arg.imm 1, PUnit.unit))
                (Expr.jump J3.fst PUnit.unit)) (Expr.jump J3.fst PUnit.unit)) Blocks.nil)
        fun J2 => op2 (.and i64) (Arg.var b) (Arg.imm 1) fun pb =>
          cmp64 .ne (Arg.var pb.fst) (Arg.imm 0) fun cb => Expr.jnz (Arg.var cb.fst)
            (Expr.jump J2.fst (Arg.imm 1, PUnit.unit)) (Expr.jump J2.fst (Arg.imm 0, PUnit.unit)))
        Blocks.nil)
      fun J1 => op2 (.and i64) (Arg.var a) (Arg.imm 1) fun pa =>
        cmp64 .ne (Arg.var pa.fst) (Arg.imm 0) fun ca => Expr.jnz (Arg.var ca.fst)
          (Expr.jump J1.fst (Arg.imm 1, PUnit.unit)) (Expr.jump J1.fst (Arg.imm 0, PUnit.unit)))
      m1 := by
  refine wp_join_state1 (α := BitVec 32) (t := i32) (fun v => v)
    (fun v m' => m1 = m' ∧ v = if la.isEmpty then 1#32 else 0#32) ?_ ?_
  · rintro _J1 sa _ ⟨rfl, rfl⟩
    refine wp_join_state1 (α := BitVec 32) (t := i32) (fun v => v)
      (fun v m' => m1 = m' ∧ v = if lb.isEmpty then 1#32 else 0#32) ?_ ?_
    · rintro _J2 sb _ ⟨rfl, rfl⟩
      cases la with
      | nil => cases lb with
        | nil => exact absurd (ha.trans hb.symm) hne
        | cons y ys => have hQ := hNilCons y ys rfl rfl; simp only [List.isEmpty_nil,
            List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]; sym => fsteps; tactic => exact hQ
      | cons x xs => cases lb with
        | nil => have hQ := hConsNil x xs rfl rfl; simp only [List.isEmpty_nil, List.isEmpty_cons,
            Bool.false_eq_true, ↓reduceIte]; sym => fsteps; tactic => exact hQ
        | cons y ys => have hC := hCons x xs y ys rfl rfl; simp only [List.isEmpty_cons,
            Bool.false_eq_true, ↓reduceIte]; sym => fsteps; tactic => exact hC
    · intro J2 hJ2; cases lb with
      | nil => subst hb; have h1 : (1#64 &&& 1#64 : BitVec 64) ≠ 0#64 := by decide
               have hJ := hJ2 1#32 m1 ⟨rfl, rfl⟩; sym => fsteps; tactic => exact hJ
      | cons _ _ => have hand := (isTaggedScalar_false_iff_and1_eq b).mp hb.1
                    have hJ := hJ2 0#32 m1 ⟨rfl, rfl⟩; sym => fsteps; tactic => exact hJ
  · intro J1 hJ1; cases la with
    | nil => subst ha; have h1 : (1#64 &&& 1#64 : BitVec 64) ≠ 0#64 := by decide
             have hJ := hJ1 1#32 m1 ⟨rfl, rfl⟩; sym => fsteps; tactic => exact hJ
    | cons _ _ => have hand := (isTaggedScalar_false_iff_and1_eq a).mp ha.1
                  have hJ := hJ1 0#32 m1 ⟨rfl, rfl⟩; sym => fsteps; tactic => exact hJ

/-! ## 2. `lk_string_list_eq` & `lk_preresolved_list_eq` -/

public section

@[expose] def lkStringListEqSpec : Spec [i64, i64] [i32] :=
  fun (a, b, ()) m Q _ =>
    ∃ (sa sb : List (List UInt8)),
      lkListMemAt (fun q bs => lkStringMemAt q bs m) m sa a ∧
      lkListMemAt (fun q bs => lkStringMemAt q bs m) m sb b ∧
      Q (if sa == sb then 1#32 else 0#32, ()) m

theorem lk_string_list_eq_wp (Γ : Env)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hStrEq : Γ.Has "lk_string_eq" lkStringEqSpec) :
    ∀ xs m Q X, lkStringListEqSpec xs m Q X → Func.wp Γ lk_string_list_eq.body xs m Q X := by
  dsimp [lk_string_list_eq]; rintro ⟨a0, b0, ⟨⟩⟩ m Q X ⟨sa0, sb0, ha0, hb0, hQ0⟩
  unfold Func.wp lk_string_list_eq_body; have hmSelf := eq_emp_self m
  refine wp_while_record (ts := [i64, i64])
    (α := BitVec 64 × BitVec 64 × List (List UInt8) × List (List UInt8))
    (fun s => (s.1, s.2.1, ())) (fun s => s.2.2.1.length)
    (fun s => lkListMemAt (fun q bs => lkStringMemAt q bs m) m s.2.2.1 s.1 ∧
      lkListMemAt (fun q bs => lkStringMemAt q bs m) m s.2.2.2 s.2.1 ∧
      (s.2.2.1 == s.2.2.2) = (sa0 == sb0)) (fun _ => Eq m) emp
    (fun _L hL => hL (a0, b0, sa0, sb0) m ⟨ha0, hb0, rfl⟩ (by rw [sep_emp]))
    fun _L ⟨a, b, la, lb⟩ m1 ⟨ha, hb, hinv⟩ hm1 ih => ?_
  rw [sep_emp] at hm1; subst hm1; dsimp only [Blocks.get] at ha hb hinv ⊢
  simp only [Blocks.get_here, wp_let_cmp_eq, wp_jnz, wp_ret, liftCmp, cast_eq,
    evalBits_eq_beq, beq_iff_eq, beq_eq_false_iff_ne, vals, Arg.val]
  refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
  by_cases hptr : a = b
  · subst hptr; have heq := lkListMemAt_det ha hb (fun _ _ _ => lkStringMemAt_det)
    subst heq; simp only [beq_self_eq_true] at hinv; rw [← hinv] at hQ0; clear ih
    exact ⟨fun _ => hQ0, fun h => absurd rfl h⟩
  · refine ⟨fun h => absurd h hptr, fun _ => lkListEqPrefix_wp hptr ha hb ?_ ?_ ?_⟩
    · intro y ys h1 h2; subst h1 h2; rw [beq_false_of_ne (by intro h; cases h)] at hinv
      rw [← hinv] at hQ0; exact hQ0
    · intro x xs h1 h2; subst h1 h2; rw [beq_false_of_ne (by intro h; cases h)] at hinv
      rw [← hinv] at hQ0; exact hQ0
    · intro x xs y ys h1 h2; subst h1 h2
      rcases ha with ⟨_, _, _, tpa, _, _, hmA, hx, hxs⟩
      rcases hb with ⟨_, _, _, tpb, _, _, hmB, hy, hys⟩
      refine wpGet2 hGet (bv64_add_off0_l a) hmA hmSelf (wpGet2 hGet (bv64_add_off0_l b) hmB hmSelf
        (wpStrEq hStrEq hmSelf hx hy ?_))
      by_cases hxy : x = y
      · subst hxy; simp only [beq_self_eq_true, ↓reduceIte]
        have hinv' : (xs == ys) = (sa0 == sb0) := by rwa [← list_cons_beq_tail x xs ys]
        refine FC.Head.head_wp_cmp_eq rfl rfl (cmp_f rfl
          (wpGet1 hGet (bv64_add_off1_l a) hmA hmSelf (wpGet1 hGet (bv64_add_off1_l b) hmB hmSelf
            (ih (tpa, tpb, xs, ys) m (by simp) ⟨hxs, hys, hinv'⟩ (by rw [sep_emp])))))
      · rw [beq_false_of_ne hxy, ite_eq_right (by decide)]
        rw [list_cons_beq_ne_hd hxy xs ys] at hinv; rw [← hinv] at hQ0; clear ih
        exact FC.Head.head_wp_cmp_eq rfl rfl (cmp_t rfl hQ0)

@[expose] def lkPreresolvedListEqSpec : Spec [i64, i64, i64] [i32] :=
  fun (_pool, a, b, ()) m Q _ =>
    ∃ (NatAt : BitVec 64 → Nat → Prop) (la lb : List LkSyntaxPreresolved),
      LkNatPairCompat NatAt m ∧
      lkListMemAt (fun q pr => lkSyntaxPreresolvedMemAt NatAt m pr q) m la a ∧
      lkListMemAt (fun q pr => lkSyntaxPreresolvedMemAt NatAt m pr q) m lb b ∧
      Q (if la == lb then 1#32 else 0#32, ()) m

theorem lk_preresolved_list_eq_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hNEq : Γ.Has "lk_name_eq" lkNameEqSpec)
    (hSLEq : Γ.Has "lk_string_list_eq" lkStringListEqSpec) :
    ∀ xs m Q X, lkPreresolvedListEqSpec xs m Q X →
      Func.wp Γ lk_preresolved_list_eq.body xs m Q X := by
  dsimp [lk_preresolved_list_eq]
  rintro ⟨pool, a0, b0, ⟨⟩⟩ m Q X ⟨NatAt, la0, lb0, hC, ha0, hb0, hQ0⟩
  unfold Func.wp lk_preresolved_list_eq_body; have hmSelf := eq_emp_self m
  refine wp_while_record (ts := [i64, i64])
    (α := BitVec 64 × BitVec 64 × List LkSyntaxPreresolved × List LkSyntaxPreresolved)
    (fun s => (s.1, s.2.1, ())) (fun s => s.2.2.1.length)
    (fun s => lkListMemAt (fun q pr => lkSyntaxPreresolvedMemAt NatAt m pr q) m s.2.2.1 s.1 ∧
      lkListMemAt (fun q pr => lkSyntaxPreresolvedMemAt NatAt m pr q) m s.2.2.2 s.2.1 ∧
      (s.2.2.1 == s.2.2.2) = (la0 == lb0)) (fun _ => Eq m) emp
    (fun _L hL => hL (a0, b0, la0, lb0) m ⟨ha0, hb0, rfl⟩ (by rw [sep_emp]))
    fun _L ⟨a, b, la, lb⟩ m1 ⟨ha, hb, hinv⟩ hm1 ih => ?_
  rw [sep_emp] at hm1; subst hm1; dsimp only [Blocks.get] at ha hb hinv ⊢
  simp only [Blocks.get_here, wp_let_cmp_eq, wp_jnz, wp_ret, liftCmp, cast_eq,
    evalBits_eq_beq, beq_iff_eq, beq_eq_false_iff_ne, vals, Arg.val]
  refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
  by_cases hptr : a = b
  · subst hptr
    have heq := lkListMemAt_det ha hb (fun _ _ _ => lkSyntaxPreresolvedMemAt_det hC.2)
    subst heq; simp only [beq_self_eq_true] at hinv; rw [← hinv] at hQ0; clear ih
    exact ⟨fun _ => hQ0, fun h => absurd rfl h⟩
  · refine ⟨fun h => absurd h hptr, fun _ => lkListEqPrefix_wp hptr ha hb ?_ ?_ ?_⟩
    · intro y ys h1 h2; subst h1 h2; rw [beq_false_of_ne (by intro h; cases h)] at hinv
      rw [← hinv] at hQ0; exact hQ0
    · intro x xs h1 h2; subst h1 h2; rw [beq_false_of_ne (by intro h; cases h)] at hinv
      rw [← hinv] at hQ0; exact hQ0
    · intro x xs y ys h1 h2; subst h1 h2
      rcases ha with ⟨_, _, hpa, tpa, _, _, hmA, hx, hxs⟩
      rcases hb with ⟨_, _, hpb, tpb, _, _, hmB, hy, hys⟩
      refine wpGet2 hGet (bv64_add_off0_l a) hmA hmSelf (wpGet2 hGet (bv64_add_off0_l b) hmB hmSelf
        (wp_join_state0 (α := Unit) (fun _ m' => m = m' ∧ x = y) ?_ ?_))
      · rintro _Jm _ _ ⟨rfl, rfl⟩
        have hinv' : (xs == ys) = (la0 == lb0) := by rwa [← list_cons_beq_tail x xs ys]
        exact wpGet1 hGet (bv64_add_off1_l a) hmA hmSelf (wpGet1 hGet (bv64_add_off1_l b) hmB hmSelf
          (ih (tpa, tpb, xs, ys) m (by simp) ⟨hxs, hys, hinv'⟩ (by rw [sep_emp])))
      · intro Jm hJm; clear ih
        by_cases hhptr : hpa = hpb
        · subst hhptr; have hJm' := hJm () m ⟨rfl, lkSyntaxPreresolvedMemAt_det hC.2 hx hy⟩
          sym => fsteps; tactic => exact hJm'
        · sym => fsteps_nogrp; ftactic =>
            obtain ⟨hnsX, hdrX, Rx0, htX, hmX0⟩ := lkPreresMemAt_hdr hx
            obtain ⟨hnsY, hdrY, Ry0, htY, hmY0⟩ := lkPreresMemAt_hdr hy
            apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
            rw [ite_eq_right (by simp [hnsX])]; refine ⟨hdrX, Rx0, hmX0, ?_⟩; rw [htX]
            apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
            rw [ite_eq_right (by simp [hnsY])]; refine ⟨hdrY, Ry0, hmY0, ?_⟩; rw [htY]
            cases x with
            | «namespace» nsa => cases y with
              | decl _ _ =>
                rw [list_cons_beq_ne_hd (by intro h; cases h) xs ys] at hinv
                rw [← hinv] at hQ0; sym => fsteps
              | «namespace» nsb =>
                rcases hx with ⟨_, _, _, _, _, hmX, hna⟩; rcases hy with ⟨_, _, _, _, _, hmY, hnb⟩
                refine FC.Head.head_wp_cmp_ne rfl rfl (cmp_f (by simp)
                  (wpGet1 hGet (bv64_add_off0_l hpa) hmX hmSelf
                    (wpGet1 hGet (bv64_add_off0_l hpb) hmY hmSelf
                      (wpNEq hNEq hmSelf hC hna hnb ?_))))
                by_cases hneq : nsa = nsb
                · subst hneq; simp only [beq_self_eq_true, ↓reduceIte]
                  have hJm' := hJm () m ⟨rfl, rfl⟩; sym => fsteps; tactic => exact hJm'
                · rw [beq_false_of_ne hneq, ite_eq_right (by decide)]
                  rw [list_cons_beq_ne_hd (fun h => hneq (by injection h)) xs ys] at hinv
                  rw [← hinv] at hQ0; exact FC.Head.head_wp_cmp_eq rfl rfl (cmp_t rfl hQ0)
            | decl nma fa => cases y with
              | «namespace» _ =>
                rw [list_cons_beq_ne_hd (by intro h; cases h) xs ys] at hinv
                rw [← hinv] at hQ0; sym => fsteps
              | decl nmb fb =>
                rcases hx with ⟨_, _, _, _, _, _, hmX, hna, hfa⟩
                rcases hy with ⟨_, _, _, _, _, _, hmY, hnb, hfb⟩
                refine FC.Head.head_wp_cmp_ne rfl rfl (cmp_f (by simp)
                  (wpGet2 hGet (bv64_add_off0_l hpa) hmX hmSelf
                    (wpGet2 hGet (bv64_add_off0_l hpb) hmY hmSelf
                      (wpNEq hNEq hmSelf hC hna hnb ?_))))
                by_cases hneq : nma = nmb
                · subst hneq; simp only [beq_self_eq_true, ↓reduceIte]
                  refine FC.Head.head_wp_cmp_eq rfl rfl (cmp_f rfl ?_)
                  refine wp_join_state0 (α := Unit) (fun _ m' => m = m' ∧ fa = fb)
                    (fun _ _ _ ⟨rfl, rfl⟩ => hJm () m ⟨rfl, rfl⟩) (fun _ hJ => ?_)
                  refine FC.Head.head_wp_cmp_eq rfl rfl (cmp_t (by simp)
                    (wpGet1 hGet (bv64_add_off1_l hpa) hmX hmSelf
                      (wpGet1 hGet (bv64_add_off1_l hpb) hmY hmSelf ?_)))
                  apply wp_call_of_spec; apply hSLEq; dsimp only [vals, Arg.val, lkStringListEqSpec]
                  refine ⟨fa, fb, hfa, hfb, ?_⟩
                  by_cases hfeq : fa = fb
                  · subst hfeq; simp only [beq_self_eq_true, ↓reduceIte]
                    exact FC.Head.head_wp_cmp_eq rfl rfl (cmp_f rfl (hJ () m ⟨rfl, rfl⟩))
                  · rw [beq_false_of_ne hfeq, ite_eq_right (by decide)]
                    rw [list_cons_beq_ne_hd (fun h => hfeq (by injection h)) xs ys] at hinv
                    rw [← hinv] at hQ0; exact FC.Head.head_wp_cmp_eq rfl rfl (cmp_t rfl hQ0)
                · rw [beq_false_of_ne hneq, ite_eq_right (by decide)]
                  rw [list_cons_beq_ne_hd (fun h => hneq (by injection h)) xs ys] at hinv
                  rw [← hinv] at hQ0; exact FC.Head.head_wp_cmp_eq rfl rfl (cmp_t rfl hQ0)

end

private theorem wpPrEq {Γ : Env} {Q : Post [i32]} {X : XPost} {NatAt : BitVec 64 → Nat → Prop}
    {F : Mem 64 → Prop} {mR m' : Mem 64} {pool pa pb : BitVec 64}
    {la lb : List LkSyntaxPreresolved} {k : Tup Val [i32] → Expr Val Cont [i32]}
    (hPrEq : Γ.Has "lk_preresolved_list_eq" lkPreresolvedListEqSpec) (hF : (F ⋆ Eq mR) m')
    (hC : LkNatPairCompat NatAt mR)
    (ha : lkListMemAt (fun q pr => lkSyntaxPreresolvedMemAt NatAt mR pr q) mR la pa)
    (hb : lkListMemAt (fun q pr => lkSyntaxPreresolvedMemAt NatAt mR pr q) mR lb pb)
    (hk : wp Γ Q X (k (if la == lb then 1#32 else 0#32, ())) m') :
    wp Γ Q X (cCall3 "lk_preresolved_list_eq" pool pa pb k) m' := by
  apply wp_call_of_spec; apply hPrEq
  exact ⟨NatAt, la, lb, lkNatPairCompat_lift_m hF hC,
    lkListMemAt_lift_m hF (fun _ _ => lkSyntaxPreresolvedMemAt_lift_m hF) ha,
    lkListMemAt_lift_m hF (fun _ _ => lkSyntaxPreresolvedMemAt_lift_m hF) hb, hk⟩

/-! ## 3. `lk_syntax_eq` -/

public section

@[expose] def lkSyntaxEqSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, _pool, a, b, ()) m Q _ =>
    ∃ (NatAt : BitVec 64 → Nat → Prop) (sa sb : LkSyntax)
      (regs : List RegionEntry) (live : AllocMap) (mR : Mem 64),
      (MultiHeapInv rt regs live ⋆ Eq mR) m ∧ LkNatPairCompat NatAt mR ∧
      lkSyntaxMemAt NatAt mR sa a ∧ lkSyntaxMemAt NatAt mR sb b ∧
      ∀ (res : BitVec 32) (regs' : List RegionEntry) (m' : Mem 64),
        SameRegionsGeom regs regs' → (MultiHeapInv rt regs' live ⋆ Eq mR) m' →
        (res = (if sa.beq sb then 1#32 else 0#32) ∨ res = 2#32) → Q (res, ()) m'
end

private noncomputable def lkSyntaxSize (s : LkSyntax) : Nat :=
  LkSyntax.rec (motive_1 := fun _ => Nat) (motive_2 := fun _ => Nat)
    1 (fun _ _ _ args_sz => args_sz + 1) (fun _ _ => 1) (fun _ _ _ _ => 1)
    0 (fun _ _ s_sz ss_sz => s_sz + ss_sz) s
private noncomputable def lkSyntaxListSize (xs : List LkSyntax) : Nat :=
  LkSyntax.rec_1 (motive_1 := fun _ => Nat) (motive_2 := fun _ => Nat)
    1 (fun _ _ _ args_sz => args_sz + 1) (fun _ _ => 1) (fun _ _ _ _ => 1)
    0 (fun _ _ s_sz ss_sz => s_sz + ss_sz) xs

@[simp] private theorem lkSyntaxSize_node (info : LkSourceInfo) (k : LkName)
    (args : List LkSyntax) :
    lkSyntaxSize (.node info k args) = lkSyntaxListSize args + 1 := rfl
@[simp] private theorem lkSyntaxListSize_nil : lkSyntaxListSize [] = 0 := rfl
@[simp] private theorem lkSyntaxListSize_cons (s : LkSyntax) (ss : List LkSyntax) :
    lkSyntaxListSize (s :: ss) = lkSyntaxSize s + lkSyntaxListSize ss := rfl

private theorem lkSyntaxSize_pos (s : LkSyntax) : 0 < lkSyntaxSize s := by
  cases s <;> simp [lkSyntaxSize]
private theorem lkSyntaxListSize_append (xs ys : List LkSyntax) :
    lkSyntaxListSize (xs ++ ys) = lkSyntaxListSize xs + lkSyntaxListSize ys := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp [ih, Nat.add_assoc]
private theorem lkSyntaxBeqList_append :
    ∀ {xs ys : List LkSyntax}, xs.length = ys.length → ∀ (x y : LkSyntax),
      LkSyntax.beqList (xs ++ [x]) (ys ++ [y]) = (LkSyntax.beqList xs ys && x.beq y)
  | [], [], _, _, _ => by simp [LkSyntax.beqList]
  | _ :: xs, _ :: ys, hlen, x, y => by
    simp only [List.cons_append, LkSyntax.beqList,
      lkSyntaxBeqList_append (Nat.succ.inj hlen) x y, Bool.and_assoc]
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => by simp at h
private theorem lkSyntaxBeqList_false_of_len_ne :
    ∀ {xs ys : List LkSyntax}, xs.length ≠ ys.length → LkSyntax.beqList xs ys = false
  | [], [], h => absurd rfl h
  | [], _ :: _, _ | _ :: _, [], _ => rfl
  | _ :: xs, _ :: ys, h => by
    simp [LkSyntax.beqList, lkSyntaxBeqList_false_of_len_ne (fun he => h (congrArg Nat.succ he))]
private theorem lkSyntaxBeq_false_of_tag_ne {sa sb : LkSyntax}
    (h : lkSyntaxTag sa ≠ lkSyntaxTag sb) : sa.beq sb = false := by
  cases sa <;> cases sb <;> try rfl
  all_goals exact absurd rfl h

private abbrev SynPair := BitVec 64 × BitVec 64 × LkSyntax × LkSyntax
private abbrev SynStMem (NatAt : BitVec 64 → Nat → Prop) (mR : Mem 64) (st : List SynPair) : Prop :=
  ∀ e ∈ st, lkSyntaxMemAt NatAt mR e.2.2.1 e.1 ∧ lkSyntaxMemAt NatAt mR e.2.2.2 e.2.1
private abbrev LkSynMem (rt stk : BitVec 64) (regs : List RegionEntry) (live0 : AllocMap)
    (rawCap : Nat) (st : List SynPair) (tail : List UInt8) (mR : Mem 64) : Mem 64 → Prop :=
  MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆
    bytes stk (bytes64 (lkPairWords st) ++ tail) ⋆ Eq mR
private def LkSynPost (rt : BitVec 64) (regs0 : List RegionEntry) (live0 : AllocMap)
    (mR : Mem 64) (b0 : Bool) (Q : Post [i32]) : Prop :=
  ∀ (r : BitVec 32) (regs' : List RegionEntry) (m' : Mem 64),
    SameRegionsGeom regs0 regs' → (MultiHeapInv rt regs' live0 ⋆ Eq mR) m' →
    (r = (if b0 then 1#32 else 0#32) ∨ r = 2#32) → Q (r, ()) m'
private def LkSynStkProps (cap stk top : BitVec 64) (regs0 regs : List RegionEntry)
    (live0 : AllocMap) (rawCap : Nat) (st : List SynPair) (tail : List UInt8) : Prop :=
  SameRegionsGeom regs0 regs ∧ stk ≠ 0#64 ∧ live0 stk = none ∧ st.length = top.toNat ∧
  top.toNat ≤ cap.toNat ∧ 0 < cap.toNat ∧ cap.toNat ≤ 0x01000000 ∧ 16 * cap.toNat ≤ rawCap ∧
  16 * st.length + tail.length = rawCap ∧ stk.toNat + rawCap < 2 ^ 64
private abbrev LkSynStk (rt cap stk top : BitVec 64) (regs0 regs : List RegionEntry)
    (live0 : AllocMap) (rawCap : Nat) (st : List SynPair) (tail : List UInt8)
    (mR m : Mem 64) : Prop :=
  LkSynStkProps cap stk top regs0 regs live0 rawCap st tail ∧
  LkSynMem rt stk regs live0 rawCap st tail mR m
private theorem lkSynMem_len {st : List SynPair} {tail : List UInt8} {rawCap : Nat}
    (h : 16 * st.length + tail.length = rawCap) :
    (bytes64 (lkPairWords st) ++ tail).length = rawCap := by
  rw [List.length_append, bytes64_length, lkPairWords_length]; omega
private theorem lkSynMem_R {rt stk : BitVec 64} {regs : List RegionEntry} {live0 : AllocMap}
    {rawCap : Nat} {st : List SynPair} {tail : List UInt8} {mR m : Mem 64}
    (hm : LkSynMem rt stk regs live0 rawCap st tail mR m) :
    ((MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆
      bytes stk (bytes64 (lkPairWords st) ++ tail)) ⋆ Eq mR) m := by
  unfold LkSynMem at hm; fperm hm
private noncomputable def lkSyntaxPairSizeSum : List SynPair → Nat
  | [] => 0
  | (_, _, a, b) :: rest => lkSyntaxSize a + lkSyntaxSize b + lkSyntaxPairSizeSum rest
private theorem lkSyntaxPairSizeSum_append (s1 s2 : List SynPair) :
    lkSyntaxPairSizeSum (s1 ++ s2) = lkSyntaxPairSizeSum s1 + lkSyntaxPairSizeSum s2 := by
  induction s1 with
  | nil => simp [lkSyntaxPairSizeSum]
  | cons x _ ih => rcases x with ⟨_, _, _, _⟩; simp [lkSyntaxPairSizeSum, ih]; omega
private def lkAllSyntaxPairsEq : List SynPair → Bool
  | [] => true
  | (_, _, a, b) :: rest => a.beq b && lkAllSyntaxPairsEq rest
private theorem lkAllSyntaxPairsEq_append (s1 s2 : List SynPair) :
    lkAllSyntaxPairsEq (s1 ++ s2) = (lkAllSyntaxPairsEq s1 && lkAllSyntaxPairsEq s2) := by
  induction s1 with
  | nil => simp [lkAllSyntaxPairsEq]
  | cons x _ ih => rcases x with ⟨_, _, _, _⟩; simp [lkAllSyntaxPairsEq, ih, Bool.and_assoc]

private theorem lkSyntaxPushStep_meta {argsA argsB : List LkSyntax} {k : Nat}
    {ea eb : BitVec 64} {st : List SynPair} {targetB : Bool} {targetS : Nat}
    (hkGt : 1 < k) (hkLe : k ≤ argsA.length) (hlen : argsA.length = argsB.length)
    (hB : (LkSyntax.beqList (argsA.take k) (argsB.take k) && lkAllSyntaxPairsEq st) = targetB)
    (hS : lkSyntaxListSize (argsA.take k) + lkSyntaxListSize (argsB.take k) +
      lkSyntaxPairSizeSum st = targetS) :
    let st' := st ++ [(ea, eb, argsA[k - 1]'(by omega), argsB[k - 1]'(by omega))]
    (LkSyntax.beqList (argsA.take (k - 1)) (argsB.take (k - 1)) &&
      lkAllSyntaxPairsEq st') = targetB ∧
    lkSyntaxListSize (argsA.take (k - 1)) + lkSyntaxListSize (argsB.take (k - 1)) +
      lkSyntaxPairSizeSum st' = targetS := by
  have hkEq : k - 1 + 1 = k := by omega
  have htkA : argsA.take k = argsA.take (k - 1) ++ [argsA[k - 1]'(by omega)] := by
    conv => lhs; rw [← hkEq]; rw [List.take_succ_eq_append_getElem (by omega)]
  have htkB : argsB.take k = argsB.take (k - 1) ++ [argsB[k - 1]'(by omega)] := by
    conv => lhs; rw [← hkEq]; rw [List.take_succ_eq_append_getElem (by omega)]
  have hlenTk : (argsA.take (k - 1)).length = (argsB.take (k - 1)).length := by
    rw [List.length_take_of_le (by omega), List.length_take_of_le (by omega)]
  refine ⟨?_, ?_⟩
  · rw [htkA, htkB, lkSyntaxBeqList_append hlenTk] at hB
    rw [lkAllSyntaxPairsEq_append]; simp only [lkAllSyntaxPairsEq, Bool.and_true, ← hB]
    cases LkSyntax.beqList (argsA.take (k - 1)) (argsB.take (k - 1)) <;>
      cases (argsA[k - 1]'(by omega)).beq (argsB[k - 1]'(by omega)) <;>
      cases lkAllSyntaxPairsEq st <;> rfl
  · rw [htkA, htkB, lkSyntaxListSize_append, lkSyntaxListSize_append] at hS
    rw [lkSyntaxPairSizeSum_append]
    simp only [lkSyntaxListSize_cons, lkSyntaxListSize_nil, lkSyntaxPairSizeSum] at hS ⊢
    omega
private theorem lkSyntaxPushExit_meta {argsA argsB : List LkSyntax}
    {st : List SynPair} {targetB : Bool} {targetS : Nat}
    (hposA : 0 < argsA.length) (hposB : 0 < argsB.length)
    (hB : (LkSyntax.beqList (argsA.take 1) (argsB.take 1) && lkAllSyntaxPairsEq st) = targetB)
    (hS : lkSyntaxListSize (argsA.take 1) + lkSyntaxListSize (argsB.take 1) +
      lkSyntaxPairSizeSum st = targetS) :
    ((argsA[0]'hposA).beq (argsB[0]'hposB) && lkAllSyntaxPairsEq st) = targetB ∧
    lkSyntaxSize (argsA[0]'hposA) + lkSyntaxSize (argsB[0]'hposB) +
      lkSyntaxPairSizeSum st = targetS := by
  have htkA : argsA.take 1 = [argsA[0]'hposA] := by rw [List.take_succ_eq_append_getElem hposA]; rfl
  have htkB : argsB.take 1 = [argsB[0]'hposB] := by rw [List.take_succ_eq_append_getElem hposB]; rfl
  rw [htkA, htkB] at hB hS
  simp only [LkSyntax.beqList, Bool.and_true, lkSyntaxListSize_cons, lkSyntaxListSize_nil,
    Nat.add_zero] at hB hS
  exact ⟨hB, hS⟩
private theorem lkSyntaxPop_meta {sa sb sa' sb' : LkSyntax} {b0 : Bool} {pa pb : BitVec 64}
    {stInit : List SynPair} (hcurEq : sa.beq sb = true)
    (hinv : (sa.beq sb && lkAllSyntaxPairsEq (stInit ++ [(pa, pb, sa', sb')])) = b0) :
    (sa'.beq sb' && lkAllSyntaxPairsEq stInit) = b0 ∧
    lkSyntaxSize sa' + lkSyntaxSize sb' + lkSyntaxPairSizeSum stInit <
      lkSyntaxSize sa + lkSyntaxSize sb + lkSyntaxPairSizeSum (stInit ++ [(pa, pb, sa', sb')]) := by
  refine ⟨?_, ?_⟩
  · rw [hcurEq, Bool.true_and, lkAllSyntaxPairsEq_append] at hinv
    simp only [lkAllSyntaxPairsEq, Bool.and_true] at hinv; rw [Bool.and_comm]; exact hinv
  · rw [lkSyntaxPairSizeSum_append]; simp only [lkSyntaxPairSizeSum]
    have := lkSyntaxSize_pos sa; have := lkSyntaxSize_pos sb; omega

private theorem lkArray_load_size {ap : BitVec 64} {elems : List (BitVec 64)}
    {Ra F : Mem 64 → Prop} {mR m' : Mem 64}
    (harr : (cell64 (ap + 8#64) (BitVec.ofNat 64 elems.length) ⋆
      array64 (ap + 24#64) elems ⋆ Ra) mR) (hF : (F ⋆ Eq mR) m') :
    loadVal m' i64 (ap + 8#64) = some (BitVec.ofNat 64 elems.length) :=
  loadVal_cell64 (sep_eq_lift (sep_h2 harr) hF)
private theorem lkArray_load_elem {ap k : BitVec 64} {elems : List (BitVec 64)}
    {Ra F : Mem 64 → Prop} {mR m' : Mem 64} (hk : k.toNat < elems.length)
    (hfit : elems.length < 2 ^ 61)
    (harr : (cell64 (ap + 8#64) (BitVec.ofNat 64 elems.length) ⋆
      array64 (ap + 24#64) elems ⋆ Ra) mR) (hF : (F ⋆ Eq mR) m') :
    loadVal m' i64 (ap + 24#64 + k * (8 : BitVec 64)) = some (elems[k.toNat]'hk) := by
  rw [bv64_mul8_eq k (by omega)]
  exact loadVal_array64 hk (sep_eq_lift (by fperm harr :
    (array64 (ap + 24#64) elems ⋆
      (cell64 (ap + 8#64) (BitVec.ofNat 64 elems.length) ⋆ Ra)) mR) hF)
private theorem lkPairStackReallocFinishGen {α : Type} {rt stk np ncap : BitVec 64}
    {regs' : List RegionEntry} {live0 : AllocMap} {rawCap newCap : Nat}
    {st : List (BitVec 64 × BitVec 64 × α)} {tail bs' : List UInt8} {mR m3 : Mem 64}
    (hlive : live0 stk = none) (hxle : 16 * st.length ≤ rawCap)
    (hnewSz : (ncap * (16 : BitVec 64)).toNat = 16 * ncap.toNat) (hxle2 : st.length ≤ ncap.toNat)
    (hnewLe : (ncap * (OfNat.ofNat 16 : BitVec 64)).toNat ≤ newCap) (hbsLen' : bs'.length = newCap)
    (hlive' : (AllocMap.insert live0 stk rawCap).erase stk np = none)
    (hpre' : bs'.take (min rawCap (ncap * (OfNat.ofNat 16 : BitVec 64)).toNat) =
      (bytes64 (lkPairWords st) ++ tail).take
        (min rawCap (ncap * (OfNat.ofNat 16 : BitVec 64)).toNat))
    (hm3 : (MultiHeapInv rt regs'
      (((AllocMap.insert live0 stk rawCap).erase stk).insert np newCap) ⋆
      bytes np bs' ⋆ Eq mR) m3) :
    live0 np = none ∧ 16 * ncap.toNat ≤ newCap ∧
    16 * st.length + (bs'.drop (16 * st.length)).length = newCap ∧
    (MultiHeapInv rt regs' (AllocMap.insert live0 np newCap) ⋆
      bytes np (bytes64 (lkPairWords st) ++ bs'.drop (16 * st.length)) ⋆ Eq mR) m3 := by
  have heraseStk : (AllocMap.insert live0 stk rawCap).erase stk = live0 := by
    funext p; unfold AllocMap.erase AllocMap.insert
    by_cases hp : p = stk
    · subst hp; simp [hlive]
    · simp [hp]
  rw [heraseStk] at hlive' hm3
  have hnewLe' : 16 * ncap.toNat ≤ newCap := by
    change (ncap * (16 : BitVec 64)).toNat ≤ newCap at hnewLe; rwa [hnewSz] at hnewLe
  have hpwLen : 8 * (lkPairWords st).length = 16 * st.length := by rw [lkPairWords_length]; omega
  have hbsEq : bs' = bytes64 (lkPairWords st) ++ bs'.drop (16 * st.length) := by
    rw [← hpwLen]
    exact bytes_u64_realloc_eq hpre' (by omega)
      (by change _ ≤ (ncap * (16 : BitVec 64)).toNat; rw [hnewSz]; omega)
  exact ⟨hlive', hnewLe', by rw [List.length_drop, hbsLen']; omega, by rw [← hbsEq]; exact hm3⟩
private theorem lkPairReassoc1 {A B C D E F : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ C ⋆ D ⋆ (E ⋆ F))) m) :
    (B ⋆ (A ⋆ C ⋆ D ⋆ (E ⋆ F))) m ∧ ((A ⋆ B ⋆ C ⋆ D ⋆ E) ⋆ F) m :=
  ⟨by fperm h, by fperm h⟩
private theorem lkPairPopReassoc2 {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C) m) : (A ⋆ (B ⋆ C)) m ∧ (B ⋆ (A ⋆ C)) m :=
  ⟨by fperm h, by fperm h⟩
private theorem lkFwdJoin5 {Γ : Env} {Q : Post [i32]} {X : XPost} {P : Prop} {m3 : Mem 64}
    {v1 v2 v3 v4 v5 : BitVec 64}
    {body : Tup Cont [[i64, i64, i64, i64, i64]] → Tup Val [i64, i64, i64, i64, i64] →
      Expr Val Cont [i32]}
    {k : Tup Cont [[i64, i64, i64, i64, i64]] → Expr Val Cont [i32]}
    (hb : ∀ Js, P → wp Γ Q X (body Js (v1, v2, v3, v4, v5, ())) m3)
    (hk : ∀ J, (P → J (v1, v2, v3, v4, v5, ()) m3) → wp Γ Q X (k (J, ())) m3) :
    wp Γ Q X (Expr.group (sig := [[i64, i64, i64, i64, i64]])
      (fun Js => Blocks.cons (body Js) Blocks.nil) k) m3 :=
  wp_join_state (ts := [i64, i64, i64, i64, i64]) (α := Unit)
    (fun _ => (v1, v2, v3, v4, v5, ())) (fun _ m' => m3 = m' ∧ P)
    (fun J _ _ ⟨h1, h2⟩ => h1 ▸ hb (J, ()) h2) (fun J hJ => hk J fun hP => hJ () m3 ⟨rfl, hP⟩)

private abbrev ldArr (ap k : Arg Val i64) (cont : Val i64 → Expr Val Cont [i32]) :
    Expr Val Cont [i32] :=
  op2 (.add i64) ap (Arg.imm 24) fun pb => op2 (.mul i64) k (Arg.imm 8) fun po =>
  op2 (.add i64) (Arg.var pb.fst) (Arg.var po.fst) fun pe => Expr.load i64 (Arg.var pe.fst) cont
private abbrev lkPushLoopExpr (stk apA apB : BitVec 64) (top0Arg szArg : Arg Val i64)
    (kCont : Tup Val [i64, i64] → Val i64 → Val i64 → Expr Val Cont [i32]) :
    Expr Val Cont [i32] :=
  Expr.group (sig := [[i64, i64]]) (fun Js => Blocks.cons (fun p =>
    cmp64 .ugt (Arg.var p.snd.fst) (Arg.imm 1) fun p1 => Expr.jnz (Arg.var p1.fst)
      (op2 (.sub i64) (Arg.var p.snd.fst) (Arg.imm 1) fun pk =>
      op2 (.shl i64) (Arg.var p.fst) (Arg.imm 1) fun psh =>
      op2 (.mul i64) (Arg.var psh.fst) (Arg.imm 8) fun pm =>
      op2 (.add i64) (Arg.var stk) (Arg.var pm.fst) fun pa0 =>
      ldArr (Arg.var apA) (Arg.var pk.fst) fun ldA => Expr.store (Arg.var ldA) (Arg.var pa0.fst)
      (op2 (.shl i64) (Arg.var p.fst) (Arg.imm 1) fun psh1 =>
      op2 (.add i64) (Arg.var psh1.fst) (Arg.imm 1) fun psh2 =>
      op2 (.mul i64) (Arg.var psh2.fst) (Arg.imm 8) fun pm1 =>
      op2 (.add i64) (Arg.var stk) (Arg.var pm1.fst) fun pa1 =>
      ldArr (Arg.var apB) (Arg.var pk.fst) fun ldB => Expr.store (Arg.var ldB) (Arg.var pa1.fst)
      (op2 (.add i64) (Arg.var p.fst) (Arg.imm 1) fun pt1 =>
      Expr.jump Js.fst (Arg.var pt1.fst, Arg.var pk.fst, PUnit.unit))))
      (ldArr (Arg.var apA) (Arg.imm 0) fun ldA0 =>
      ldArr (Arg.var apB) (Arg.imm 0) fun ldB0 => kCont p ldA0 ldB0)) Blocks.nil)
  (fun Js => Expr.jump Js.fst (top0Arg, szArg, PUnit.unit))
private abbrev lkOomGrowExpr (rt cap stk top need : BitVec 64)
    (kAfter : Tup Val [i64, i64] → Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => cFree rt stk 2) Blocks.nil) fun Jo =>
  cmp64 .ugt (Arg.var need) (Arg.imm 16777216) fun c1 => Expr.jnz (Arg.var c1.fst)
    (Expr.jump Jo.fst PUnit.unit) (op2 (.sub i64) (Arg.imm 16777216) (Arg.var need) fun r1 =>
  cmp64 .ugt (Arg.var top) (Arg.var r1.fst) fun c2 => Expr.jnz (Arg.var c2.fst)
    (Expr.jump Jo.fst PUnit.unit) (Expr.group (sig := [[i64, i64]])
    (fun _ => Blocks.cons kAfter Blocks.nil) fun Js =>
    op2 (.add i64) (Arg.var top) (Arg.var need) fun psum =>
    cmp64 .ugt (Arg.var psum.fst) (Arg.var cap) fun pcmp => Expr.jnz (Arg.var pcmp.fst)
      (Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun pn =>
        op2 (.mul i64) (Arg.var pn.fst) (Arg.imm 16) fun psz =>
        .call (as := [i64, i64, i64]) (bs := [i64]) "c0_mheap_realloc"
          (Arg.var rt, Arg.var stk, Arg.var psz.fst, PUnit.unit) fun pnp =>
        cmp64 .eq (Arg.var pnp.fst) (Arg.imm 0) fun pz => Expr.jnz (Arg.var pz.fst)
          (cFree rt stk 2) (Expr.jump Js.fst (Arg.var pn.fst, Arg.var pnp.fst, PUnit.unit)))
        Blocks.nil) fun Js1 =>
        Expr.group (sig := [[i64]]) (fun Js2 => Blocks.cons (fun pn =>
          op2 (.add i64) (Arg.var top) (Arg.var need) fun pt =>
          cmp64 .ult (Arg.var pn.fst) (Arg.var pt.fst) fun pl => Expr.jnz (Arg.var pl.fst)
            (op2 (.shl i64) (Arg.var pn.fst) (Arg.imm 1) fun pnxt =>
            Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
              op2 (.add i64) (Arg.var top) (Arg.var need) fun pt2 =>
              Expr.jump Js1.fst (Arg.var pt2.fst, PUnit.unit)) Blocks.nil) fun Js3 =>
            cmp64 .ule (Arg.var pnxt.fst) (Arg.var pn.fst) fun p0 => Expr.jnz (Arg.var p0.fst)
              (Expr.jump Js3.fst PUnit.unit) (cmp64 .ugt (Arg.var pnxt.fst) (Arg.imm 16777216)
              fun p1 => Expr.jnz (Arg.var p1.fst) (Expr.jump Js3.fst PUnit.unit)
                (Expr.jump Js2.fst (Arg.var pnxt.fst, PUnit.unit))))
            (Expr.jump Js1.fst (Arg.var pn.fst, PUnit.unit))) Blocks.nil)
        fun Js2 => Expr.jump Js2.fst (Arg.var cap, PUnit.unit))
      (Expr.jump Js.fst (Arg.var cap, Arg.var stk, PUnit.unit))))

private theorem lkSyntax_free_ret_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {rt stk : BitVec 64} {res : BitVec 32} {regs0 regs : List RegionEntry}
    {live0 : AllocMap} {rawCap : Nat} {st : List SynPair} {tail : List UInt8}
    {mR m2 : Mem 64} {b0 : Bool}
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) (hgeom : SameRegionsGeom regs0 regs)
    (hstk0 : stk ≠ 0#64) (hlive : live0 stk = none) (htot : 16 * st.length + tail.length = rawCap)
    (hm2 : LkSynMem rt stk regs live0 rawCap st tail mR m2)
    (hres : res = (if b0 then 1#32 else 0#32) ∨ res = 2#32)
    (hQ0 : LkSynPost rt regs0 live0 mR b0 Q) : wp Γ Q X (cFree rt stk res) m2 := by
  apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
  exact lkStackFreeSpec hstk0 hlive (lkSynMem_len htot) hm2 fun regs' m3 hgeom' hm3 =>
    hQ0 res regs' m3 (SameRegionsGeom.trans hgeom hgeom') hm3 hres

private theorem lkSyntax_pushLoop_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {NatAt : BitVec 64 → Nat → Prop} {rt stk apA apB : BitVec 64} {top0Arg : Arg Val i64}
    {regs : List RegionEntry} {live0 : AllocMap} {rawCap : Nat}
    {argsA argsB : List LkSyntax} {elemsA elemsB : List (BitVec 64)}
    {RaA RaB : Mem 64 → Prop} {mR m0 : Mem 64} {st0 : List SynPair} {tail0 : List UInt8}
    {targetB : Bool} {targetS : Nat}
    {kCont : Tup Val [i64, i64] → Val i64 → Val i64 → Expr Val Cont [i32]}
    (hszPos : 0 < elemsA.length) (hszLe : elemsA.length ≤ 0x01000001)
    (hlenEq : elemsA.length = elemsB.length)
    (hlenA : argsA.length = elemsA.length) (hlenB : argsB.length = elemsB.length)
    (harrA : (cell64 (apA + 8#64) (BitVec.ofNat 64 elemsA.length) ⋆
      array64 (apA + 24#64) elemsA ⋆ RaA) mR)
    (harrB : (cell64 (apB + 8#64) (BitVec.ofNat 64 elemsB.length) ⋆
      array64 (apB + 24#64) elemsB ⋆ RaB) mR)
    (hlistA : lkSyntaxListMemAt NatAt mR argsA elemsA)
    (hlistB : lkSyntaxListMemAt NatAt mR argsB elemsB)
    (hstLen0 : st0.length = top0Arg.val.toNat)
    (htopBound : top0Arg.val.toNat + (elemsA.length - 1) ≤ 0x01000000)
    (hrawBound : 16 * (top0Arg.val.toNat + (elemsA.length - 1)) ≤ rawCap)
    (htotLen0 : 16 * st0.length + tail0.length = rawCap) (hfit : stk.toNat + rawCap < 2 ^ 64)
    (hstMem0 : SynStMem NatAt mR st0)
    (hB0 : (LkSyntax.beqList argsA argsB && lkAllSyntaxPairsEq st0) = targetB)
    (hS0 : lkSyntaxListSize argsA + lkSyntaxListSize argsB + lkSyntaxPairSizeSum st0 = targetS)
    (hm0 : LkSynMem rt stk regs live0 rawCap st0 tail0 mR m0)
    (hCont : ∀ (topF : BitVec 64) (stF : List SynPair) (tailF : List UInt8) (mF : Mem 64),
      stF.length = topF.toNat → topF.toNat = top0Arg.val.toNat + (elemsA.length - 1) →
      16 * stF.length + tailF.length = rawCap → SynStMem NatAt mR stF →
      ((argsA[0]'(by omega)).beq (argsB[0]'(by omega)) && lkAllSyntaxPairsEq stF) = targetB →
      lkSyntaxSize (argsA[0]'(by omega)) + lkSyntaxSize (argsB[0]'(by omega)) +
        lkSyntaxPairSizeSum stF = targetS →
      LkSynMem rt stk regs live0 rawCap stF tailF mR mF →
      wp Γ Q X (kCont (topF, 1#64, PUnit.unit) (elemsA[0]'hszPos) (elemsB[0]'(by omega))) mF) :
    wp Γ Q X (lkPushLoopExpr stk apA apB top0Arg (Arg.var (BitVec.ofNat 64 elemsA.length)) kCont)
      m0 := by
  have hszTn : (BitVec.ofNat 64 elemsA.length).toNat = elemsA.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have htkA0 : argsA.take (BitVec.ofNat 64 elemsA.length).toNat = argsA := by
    rw [hszTn, ← hlenA, List.take_length]
  have htkB0 : argsB.take (BitVec.ofNat 64 elemsA.length).toNat = argsB := by
    rw [hszTn, hlenEq, ← hlenB, List.take_length]
  refine wp_while_record (ts := [i64, i64])
    (α := BitVec 64 × BitVec 64 × List SynPair × List UInt8)
    (fun s => (s.1, s.2.1, ())) (fun s => s.2.1.toNat)
    (fun s => let (top, k, st, tail) := s
      1 ≤ k.toNat ∧ k.toNat ≤ elemsA.length ∧ st.length = top.toNat ∧
      top.toNat + (k.toNat - 1) = top0Arg.val.toNat + (elemsA.length - 1) ∧
      16 * st.length + tail.length = rawCap ∧ SynStMem NatAt mR st ∧
      (LkSyntax.beqList (argsA.take k.toNat) (argsB.take k.toNat) && lkAllSyntaxPairsEq st) =
        targetB ∧
      lkSyntaxListSize (argsA.take k.toNat) + lkSyntaxListSize (argsB.take k.toNat) +
        lkSyntaxPairSizeSum st = targetS)
    (fun s => LkSynMem rt stk regs live0 rawCap s.2.2.1 s.2.2.2 mR) emp
    (fun _L hL => hL (top0Arg.val, BitVec.ofNat 64 elemsA.length, st0, tail0) m0
      ⟨by omega, by omega, hstLen0, by omega, htotLen0, hstMem0,
        by rw [htkA0, htkB0]; exact hB0, by rw [htkA0, htkB0]; exact hS0⟩
      (by rw [sep_emp]; exact hm0))
    fun _L ⟨top, k, st, tail⟩ m1 ⟨hkGe, hkLe, hstLen, hsum, htotLen, hstMem, hB, hS⟩ hm1 ih => ?_
  rw [sep_emp] at hm1
  dsimp only [Blocks.get] at hkGe hkLe hstLen hsum htotLen hstMem hB hS hm1 ⊢
  have hm1_R := lkSynMem_R hm1
  by_cases hkGt : 1 < k.toNat
  · have hugt : (1#64 : BitVec 64).ult k = true := by unfold BitVec.ult; simp [hkGt]
    have hk1 : (k - 1#64).toNat = k.toNat - 1 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
        show (1#64 : BitVec 64).toNat = 1 from rfl]
    have htail16 : 16 ≤ tail.length := by omega
    obtain ⟨v0, v1, haddr0, haddr1, hm1_sp⟩ :=
      lkPairStackPushPrep hstLen (by omega) htail16 htotLen hfit hm1
    have hm1_sp0 : (cell64 (stk + BitVec.ofNat 64 (16 * st.length)) v0 ⋆
        (cell64 (stk + BitVec.ofNat 64 (16 * st.length + 8)) v1 ⋆
         bytes stk (bytes64 (lkPairWords st)) ⋆
         bytes (stk + BitVec.ofNat 64 (16 * (st.length + 1))) (tail.drop 16) ⋆
         (MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆ Eq mR))) m1 := by
      fperm hm1_sp
    have hldA := lkArray_load_elem (k := k - 1#64) (by rw [hk1]; omega) (by omega) harrA hm1_R
    refine FC.Head.head_wp_cmp_ugt rfl rfl (cmp_t hugt (FC.Head.head_wp_sub rfl rfl
      (FC.Head.head_wp_shl rfl rfl (FC.Head.head_wp_mul rfl rfl (FC.Head.head_wp_add rfl rfl
      (FC.Head.head_wp_add rfl rfl (FC.Head.head_wp_mul rfl rfl
      (FC.Head.head_wp_add rfl rfl ⟨_, hldA, ?_⟩))))))))
    let eaK := elemsA[(k - 1#64).toNat]'(by rw [hk1]; omega)
    let ebK := elemsB[(k - 1#64).toNat]'(by rw [hk1]; omega)
    refine store_cell64_step _ eaK hm1_sp0 haddr0 fun m2 hm2 => ?_
    obtain ⟨hm2_1, hm2_R⟩ := lkPairReassoc1 hm2
    have hldB := lkArray_load_elem (k := k - 1#64) (by rw [hk1]; omega) (by omega) harrB hm2_R
    refine FC.Head.head_wp_shl rfl rfl (FC.Head.head_wp_add rfl rfl (FC.Head.head_wp_mul rfl rfl
      (FC.Head.head_wp_add rfl rfl (FC.Head.head_wp_add rfl rfl (FC.Head.head_wp_mul rfl rfl
      (FC.Head.head_wp_add rfl rfl ⟨_, hldB, ?_⟩))))))
    refine store_cell64_step _ ebK hm2_1 haddr1 fun m3 hm3 => ?_
    have htop1 : (top + 1#64).toNat = top.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    let saK := argsA[k.toNat - 1]'(by omega); let sbK := argsB[k.toNat - 1]'(by omega)
    have hm3' : LkSynMem rt stk regs live0 rawCap (st ++ [(eaK, ebK, saK, sbK)]) (tail.drop 16) mR
        m3 := lkPairStackPushFinish (x := (saK, sbK)) htail16 htotLen hfit (by fperm hm3)
    obtain ⟨hB', hS'⟩ := lkSyntaxPushStep_meta (ea := eaK) (eb := ebK) hkGt (by omega) (by omega)
      hB hS
    have hstMem' : SynStMem NatAt mR (st ++ [(eaK, ebK, saK, sbK)]) := by
      intro e he; rcases List.mem_append.mp he with h1 | h2
      · exact hstMem e h1
      · simp at h2; subst h2
        exact ⟨by simpa [saK, eaK, hk1] using
            lkSyntaxListMemAt_getElem hlistA (k.toNat - 1) (by omega) (by omega),
          by simpa [sbK, ebK, hk1] using
            lkSyntaxListMemAt_getElem hlistB (k.toNat - 1) (by omega) (by omega)⟩
    exact FC.Head.head_wp_add rfl rfl (ih (top + 1#64, k - 1#64, st ++ [(eaK, ebK, saK, sbK)],
      tail.drop 16) m3 (by dsimp only; rw [hk1]; omega)
      ⟨by rw [hk1]; omega, by rw [hk1]; omega, by simp [htop1, hstLen], by rw [htop1, hk1]; omega,
        by simp [List.length_drop]; omega, hstMem', by rw [hk1]; exact hB', by rw [hk1]; exact hS'⟩
      (by rw [sep_emp]; exact hm3'))
  · have hugt : (1#64 : BitVec 64).ult k = false := by unfold BitVec.ult; simp [hkGt]
    have hkEq1 : k.toNat = 1 := by omega
    have hkBv1 : k = 1#64 := BitVec.eq_of_toNat_eq (by rw [hkEq1]; rfl)
    have hldA0 := lkArray_load_elem (k := 0#64) (by change 0 < _; omega) (by omega) harrA hm1_R
    have hldB0 := lkArray_load_elem (k := 0#64) (by change 0 < _; omega) (by omega) harrB hm1_R
    rw [hkEq1] at hB hS; obtain ⟨hBF, hSF⟩ := lkSyntaxPushExit_meta (by omega) (by omega) hB hS
    exact FC.Head.head_wp_cmp_ugt rfl rfl (cmp_f hugt (FC.Head.head_wp_add rfl rfl
      (FC.Head.head_wp_mul rfl rfl (FC.Head.head_wp_add rfl rfl ⟨_, hldA0,
      FC.Head.head_wp_add rfl rfl (FC.Head.head_wp_mul rfl rfl (FC.Head.head_wp_add rfl rfl
      ⟨_, hldB0, by
        rw [hkBv1]; exact hCont top st tail m1 hstLen (by omega) htotLen hstMem hBF hSF hm1⟩))⟩))))

private theorem lkSyntax_oomGrow_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {rt cap stk top need : BitVec 64} {regs0 regs : List RegionEntry} {live0 : AllocMap}
    {rawCap : Nat} {st : List SynPair} {tail : List UInt8} {mR m3 : Mem 64} {b0 : Bool}
    {kAfter : Tup Val [i64, i64] → Expr Val Cont [i32]}
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hStk : LkSynStk rt cap stk top regs0 regs live0 rawCap st tail mR m3)
    (hQ0 : LkSynPost rt regs0 live0 mR b0 Q)
    (hAfter : ∀ (cap' stk' : BitVec 64) (regs' : List RegionEntry) (rawCap' : Nat)
      (tail' : List UInt8) (m4 : Mem 64),
      LkSynStk rt cap' stk' top regs0 regs' live0 rawCap' st tail' mR m4 →
      top.toNat + need.toNat ≤ 0x01000000 → top.toNat + need.toNat ≤ cap'.toNat →
      wp Γ Q X (kAfter (cap', stk', PUnit.unit)) m4) :
    wp Γ Q X (lkOomGrowExpr rt cap stk top need kAfter) m3 := by
  rcases hStk with ⟨⟨hgeom, hstk0, hlive, hstLen, htopLe, hcapPos, hcapLe, hrawCap,
    htotLen, hfit⟩, hm3⟩
  refine wp_join_state0 (α := Unit) (fun _ m' => m3 = m')
    (fun _ _ m' hm' => by
      subst hm'; exact lkSyntax_free_ret_wp hFree hgeom hstk0 hlive htotLen hm3 (Or.inr rfl) hQ0)
    (fun Jo hJo => ?_)
  by_cases hneedBig : 0x01000000 < need.toNat
  · exact FC.Head.head_wp_cmp_ugt rfl rfl (cmp_t (bv64_ult_t hneedBig) (hJo () m3 rfl))
  · have hremTn : ((16777216 : BitVec 64) - need).toNat = 0x01000000 - need.toNat := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change _ ≤ 0x01000000; omega)]; rfl
    refine FC.Head.head_wp_cmp_ugt rfl rfl
      (cmp_f (bv64_ult_f hneedBig) (FC.Head.head_wp_sub rfl rfl ?_))
    by_cases htopBig : 0x01000000 - need.toNat < top.toNat
    · exact FC.Head.head_wp_cmp_ugt rfl rfl
        (cmp_t (bv64_ult_t (by dsimp only [Arg.val]; rw [hremTn]; exact htopBig)) (hJo () m3 rfl))
    · have hsumLe : top.toNat + need.toNat ≤ 0x01000000 := by omega
      have htnTn : (top + need).toNat = top.toNat + need.toNat := by
        rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
      refine FC.Head.head_wp_cmp_ugt rfl rfl
        (cmp_f (bv64_ult_f (by dsimp only [Arg.val]; rw [hremTn]; exact htopBig)) ?_)
      refine wp_join_state (ts := [i64, i64])
        (α := BitVec 64 × BitVec 64 × List RegionEntry × Nat × List UInt8)
        (fun s => (s.1, s.2.1, ()))
        (fun s m4 => let (cap', stk', regs', rawCap', tail') := s
          LkSynStk rt cap' stk' top regs0 regs' live0 rawCap' st tail' mR m4 ∧
          top.toNat + need.toNat ≤ cap'.toNat)
        (fun _ ⟨cap', stk', regs', rawCap', tail'⟩ m4 ⟨hS', hge'⟩ =>
          hAfter cap' stk' regs' rawCap' tail' m4 hS' hsumLe hge')
        (fun Jg hJg => ?_)
      refine FC.Head.head_wp_add rfl rfl ?_
      by_cases hgrow : cap.toNat < top.toNat + need.toNat
      · refine FC.Head.head_wp_cmp_ugt rfl rfl
          (cmp_t (bv64_ult_t (by dsimp only [Arg.val]; rw [htnTn]; exact hgrow)) ?_)
        refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
          (fun ncap m' => m3 = m' ∧ top.toNat + need.toNat ≤ ncap.toNat ∧
            ncap.toNat ≤ 0x01000000) ?_ ?_
        · rintro _Jnc ncap _ ⟨rfl, hncGe, hncLe⟩
          have hncPos : 0 < ncap.toNat := by omega
          have hnsz : (ncap * (16 : BitVec 64)).toNat = 16 * ncap.toNat := by
            rw [BitVec.toNat_mul, show (16 : BitVec 64).toNat = 16 from rfl,
              Nat.mul_comm _ 16, Nat.mod_eq_of_lt (by omega)]
          have hnszNe : ncap * (16 : BitVec 64) ≠ 0#64 := fun h => by
            have ht := congrArg BitVec.toNat h; rw [hnsz] at ht
            change 16 * ncap.toNat = 0 at ht; omega
          refine FC.Head.head_wp_mul rfl rfl ?_
          apply wp_call_of_spec; apply hRealloc; dsimp only [vals, Arg.val, c0MheapReallocSpec]
          rw [ite_eq_right hstk0]
          refine ⟨regs, AllocMap.insert live0 stk rawCap, Eq mR, rawCap,
            bytes64 (lkPairWords st) ++ tail, by simp [AllocMap.insert], lkSynMem_len htotLen, hm3,
            ?_⟩
          split
          · rename_i hz; exact absurd hz hnszNe
          rintro np m4 (⟨rfl, _, hm4⟩ |
            ⟨regs', newCap, bs', hgeom', hnp0, _, hnewLe, _, _, _, hfit', hlive',
              hbsLen', hpre', hm4⟩)
          · exact FC.Head.head_wp_cmp_eq rfl rfl (cmp_t rfl
              (lkSyntax_free_ret_wp hFree hgeom hstk0 hlive htotLen hm4 (Or.inr rfl) hQ0))
          · obtain ⟨hlive0', hnewLe', htotLen', hm4'⟩ :=
              lkPairStackReallocFinishGen hlive (by omega) hnsz (by omega) hnewLe hbsLen' hlive'
                hpre' hm4
            exact FC.Head.head_wp_cmp_eq rfl rfl (cmp_f (beq_false_of_ne hnp0)
              (hJg (ncap, np, regs', newCap, bs'.drop (16 * st.length)) m4
                ⟨⟨⟨SameRegionsGeom.trans hgeom hgeom', hnp0, hlive0', hstLen, by omega, hncPos,
                  hncLe, hnewLe', htotLen', hfit'⟩, hm4'⟩, hncGe⟩))
        · intro Jnc hJnc
          refine wp_while_record (ts := [i64]) (α := BitVec 64) (fun v => (v, ()))
            (fun v => 0x01000000 - v.toNat) (fun v => 0 < v.toNat ∧ v.toNat ≤ 0x01000000)
            (fun _ => Eq m3) emp (fun _Lnc hLnc => hLnc cap m3 ⟨hcapPos, hcapLe⟩ (by rw [sep_emp]))
            fun _Lnc ncap m4 ⟨hncPos, hncLe⟩ hm4 ihN => ?_
          rw [sep_emp] at hm4; subst hm4; dsimp only [Blocks.get] at hncPos hncLe ⊢
          refine FC.Head.head_wp_add rfl rfl ?_
          by_cases hltN : ncap.toNat < top.toNat + need.toNat
          · have hnxtTn : (ncap <<< (1 : BitVec 64)).toNat = 2 * ncap.toNat := by
              rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft,
                show (1 : BitVec 64).toNat = 1 from rfl,
                Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
            have huleF : (ncap <<< (1 : BitVec 64)).ule ncap = false := by
              apply Bool.eq_false_iff.mpr; unfold BitVec.ule; rw [hnxtTn]; simp; omega
            refine FC.Head.head_wp_cmp_ult rfl rfl
              (cmp_t (bv64_ult_t (by dsimp only [Arg.val]; rw [htnTn]; exact hltN))
                (FC.Head.head_wp_shl rfl rfl ?_))
            refine wp_join_state0 (α := Unit) (fun _ m' => m3 = m')
              (fun _ _ m' hm' => by
                subst hm'; exact FC.Head.head_wp_add rfl rfl (hJnc (top + need) m3
                  ⟨rfl, by rw [htnTn]; exact Nat.le_refl _, by rw [htnTn]; omega⟩))
              (fun Jb hJb => ?_)
            refine FC.Head.head_wp_cmp_ule rfl rfl (cmp_f huleF ?_)
            by_cases hnxtBig : 0x01000000 < 2 * ncap.toNat
            · exact FC.Head.head_wp_cmp_ugt rfl rfl (cmp_t (bv64_ult_t (by
                change 0x01000000 < (ncap <<< (1 : BitVec 64)).toNat; rw [hnxtTn]; exact hnxtBig))
                (hJb () m3 rfl))
            · exact FC.Head.head_wp_cmp_ugt rfl rfl (cmp_f (bv64_ult_f (by
                change ¬ 0x01000000 < (ncap <<< (1 : BitVec 64)).toNat
                rw [hnxtTn]; exact hnxtBig))
                (ihN (ncap <<< (1 : BitVec 64)) m3 (by rw [hnxtTn]; omega)
                  ⟨by rw [hnxtTn]; omega, by rw [hnxtTn]; omega⟩ (by rw [sep_emp])))
          · exact FC.Head.head_wp_cmp_ult rfl rfl
              (cmp_f (bv64_ult_f (by dsimp only [Arg.val]; rw [htnTn]; exact hltN))
                (hJnc ncap m3 ⟨rfl, by omega, hncLe⟩))
      · exact FC.Head.head_wp_cmp_ugt rfl rfl
          (cmp_f (bv64_ult_f (by dsimp only [Arg.val]; rw [htnTn]; exact hgrow))
            (hJg (cap, stk, regs, rawCap, tail) m3
              ⟨⟨⟨hgeom, hstk0, hlive, hstLen, htopLe, hcapPos, hcapLe, hrawCap,
                htotLen, hfit⟩, hm3⟩, by omega⟩))

private theorem lkSyntax_dfsIdent_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {NatAt : BitVec 64 → Nat → Prop} {rt pool cap stk top ca cb : BitVec 64}
    {regs0 regs : List RegionEntry} {live0 : AllocMap} {rawCap : Nat} {st : List SynPair}
    {tail : List UInt8} {mR m3 : Mem 64} {infoA infoB : LkSourceInfo}
    {ra rb : LkSubstringRaw} {va vb : LkName} {pa pb : List LkSyntaxPreresolved}
    {b0 bRest : Bool} {kOk : Expr Val Cont [i32]}
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hSubEq : Γ.Has "lk_substring_raw_eq" lkSubstringRawEqSpec)
    (hNEq : Γ.Has "lk_name_eq" lkNameEqSpec)
    (hPrEq : Γ.Has "lk_preresolved_list_eq" lkPreresolvedListEqSpec)
    (hStk : LkSynStk rt cap stk top regs0 regs live0 rawCap st tail mR m3)
    (hC : LkNatPairCompat NatAt mR)
    (hsa : lkSyntaxMemAt NatAt mR (.ident infoA ra va pa) ca)
    (hsb : lkSyntaxMemAt NatAt mR (.ident infoB rb vb pb) cb)
    (hinv : ((LkSyntax.ident infoA ra va pa).beq (LkSyntax.ident infoB rb vb pb) && bRest) = b0)
    (hQ0 : LkSynPost rt regs0 live0 mR b0 Q)
    (hOk : (LkSyntax.ident infoA ra va pa).beq (LkSyntax.ident infoB rb vb pb) = true →
      wp Γ Q X kOk m3) :
    wp Γ Q X
      (Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => cFree rt stk 0) Blocks.nil)
      fun Js =>
        cGet ca 1 fun p1 => cGet cb 1 fun p2 => cCall2 "lk_substring_raw_eq" p1.fst p2.fst fun r1 =>
        cmp32 .eq (Arg.var r1.fst) (Arg.imm 0) fun c1 =>
        Expr.jnz (Arg.var c1.fst) (Expr.jump Js.fst PUnit.unit)
          (cGet ca 2 fun p3 => cGet cb 2 fun p4 =>
          cCall3 "lk_name_eq" pool p3.fst p4.fst fun r2 =>
          cmp32 .eq (Arg.var r2.fst) (Arg.imm 0) fun c2 =>
          Expr.jnz (Arg.var c2.fst) (Expr.jump Js.fst PUnit.unit)
            (cGet ca 3 fun p5 => cGet cb 3 fun p6 =>
            cCall3 "lk_preresolved_list_eq" pool p5.fst p6.fst fun r3 =>
            cmp32 .eq (Arg.var r3.fst) (Arg.imm 0) fun c3 =>
            Expr.jnz (Arg.var c3.fst) (Expr.jump Js.fst PUnit.unit) kOk))) m3 := by
  rcases hStk with ⟨⟨hgeom, hstk0, hlive, _, _, _, _, _, htotLen, _⟩, hm3⟩
  rcases hsa with ⟨_, _, _, _, _, _, _, _, hmA, hrA, hvA, hpA⟩
  rcases hsb with ⟨_, _, _, _, _, _, _, _, hmB, hrB, hvB, hpB⟩
  have hm3_R := lkSynMem_R hm3
  refine wp_join_state0 (α := Unit) (fun _ m' => m3 = m' ∧ b0 = false)
    (fun _ _ m' ⟨hm', h0F⟩ => by
      subst hm'; exact lkSyntax_free_ret_wp hFree hgeom hstk0 hlive htotLen hm3
        (Or.inl (by rw [h0F]; rfl)) hQ0)
    (fun Jf hJf => ?_)
  refine wpGet3 hGet (bv64_add_off1_l ca) hmA hm3_R (wpGet3 hGet (bv64_add_off1_l cb) hmB hm3_R
    (wpSubEq hSubEq hm3_R hrA hrB ?_))
  cases hreq : ra.beq rb with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact FC.Head.head_wp_cmp_eq rfl rfl
      (cmp_t rfl (hJf () m3 ⟨rfl, by rw [← hinv]; simp [LkSyntax.beq, hreq]⟩))
  | true =>
    simp only [↓reduceIte]
    refine FC.Head.head_wp_cmp_eq rfl rfl (cmp_f rfl
      (wpGet2 hGet (bv64_add_off2_c ca) hmA hm3_R (wpGet2 hGet (bv64_add_off2_c cb) hmB hm3_R
        (wpNEq hNEq hm3_R hC hvA hvB ?_))))
    by_cases hveq : va = vb
    · subst hveq; simp only [beq_self_eq_true, ↓reduceIte]
      refine FC.Head.head_wp_cmp_eq rfl rfl (cmp_f rfl
        (wpGet1 hGet (bv64_add_off3_c ca) hmA hm3_R (wpGet1 hGet (bv64_add_off3_c cb) hmB hm3_R
          (wpPrEq hPrEq hm3_R hC hpA hpB ?_))))
      by_cases hpeq : pa = pb
      · subst hpeq; simp only [beq_self_eq_true, ↓reduceIte]
        exact FC.Head.head_wp_cmp_eq rfl rfl (cmp_f rfl (hOk (by simp [LkSyntax.beq, hreq])))
      · have hne := beq_false_of_ne hpeq; rw [hne, ite_eq_right (by decide)]
        exact FC.Head.head_wp_cmp_eq rfl rfl
          (cmp_t rfl (hJf () m3 ⟨rfl, by rw [← hinv]; simp [LkSyntax.beq, hreq, hne]⟩))
    · have hne := beq_false_of_ne hveq; rw [hne, ite_eq_right (by decide)]
      exact FC.Head.head_wp_cmp_eq rfl rfl
        (cmp_t rfl (hJf () m3 ⟨rfl, by rw [← hinv]; simp [LkSyntax.beq, hreq, hne]⟩))

private theorem lkSyntax_dfsNode_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {NatAt : BitVec 64 → Nat → Prop} {rt pool cap stk top ca cb : BitVec 64}
    {regs0 regs : List RegionEntry} {live0 : AllocMap} {rawCap : Nat}
    {st : List SynPair} {tail : List UInt8} {mR m3 : Mem 64} {infoA infoB : LkSourceInfo}
    {ka kb : LkName} {argsA argsB : List LkSyntax} {b0 : Bool}
    {L : Cont [i64, i64, i64, i64, i64]} {kEmpty : Expr Val Cont [i32]}
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) (hNEq : Γ.Has "lk_name_eq" lkNameEqSpec)
    (hStk : LkSynStk rt cap stk top regs0 regs live0 rawCap st tail mR m3)
    (hC : LkNatPairCompat NatAt mR)
    (hsa : lkSyntaxMemAt NatAt mR (.node infoA ka argsA) ca)
    (hsb : lkSyntaxMemAt NatAt mR (.node infoB kb argsB) cb)
    (hstMem : SynStMem NatAt mR st)
    (hinv : ((LkSyntax.node infoA ka argsA).beq (LkSyntax.node infoB kb argsB) &&
      lkAllSyntaxPairsEq st) = b0)
    (hQ0 : LkSynPost rt regs0 live0 mR b0 Q)
    (hEmpty : (LkSyntax.node infoA ka argsA).beq (LkSyntax.node infoB kb argsB) = true →
      wp Γ Q X kEmpty m3)
    (hStep : ∀ (cap' stk' topF ca' cb' : BitVec 64) (sa' sb' : LkSyntax) (stF : List SynPair)
      (regs' : List RegionEntry) (rawCap' : Nat) (tailF : List UInt8) (m5 : Mem 64),
      lkSyntaxSize sa' + lkSyntaxSize sb' + lkSyntaxPairSizeSum stF <
        lkSyntaxSize (.node infoA ka argsA) + lkSyntaxSize (.node infoB kb argsB) +
          lkSyntaxPairSizeSum st →
      LkSynStk rt cap' stk' topF regs0 regs' live0 rawCap' stF tailF mR m5 →
      lkSyntaxMemAt NatAt mR sa' ca' → lkSyntaxMemAt NatAt mR sb' cb' → SynStMem NatAt mR stF →
      (sa'.beq sb' && lkAllSyntaxPairsEq stF) = b0 →
      L (cap', stk', topF, ca', cb', PUnit.unit) m5) :
    wp Γ Q X
      (cGet ca 1 fun p1 => cGet cb 1 fun p2 => cCall3 "lk_name_eq" pool p1.fst p2.fst fun rn =>
      cmp32 .eq (Arg.var rn.fst) (Arg.imm 0) fun cn => Expr.jnz (Arg.var cn.fst) (cFree rt stk 0)
        (cGet ca 2 fun pa => cGet cb 2 fun pb =>
        op2 (.add i64) (Arg.var pa.fst) (Arg.imm 8) fun sza => Expr.load i64 (Arg.var sza.fst)
        fun sz => op2 (.add i64) (Arg.var pb.fst) (Arg.imm 8) fun szb =>
        Expr.load i64 (Arg.var szb.fst) fun sz2 =>
        cmp64 .ne (Arg.var sz) (Arg.var sz2) fun csz => Expr.jnz (Arg.var csz.fst) (cFree rt stk 0)
          (cmp64 .ugt (Arg.var sz) (Arg.imm 0) fun cpos => Expr.jnz (Arg.var cpos.fst)
            (op2 (.sub i64) (Arg.var sz) (Arg.imm 1) fun pneed =>
            lkOomGrowExpr rt cap stk top pneed.fst fun pg =>
              lkPushLoopExpr pg.snd.fst pa.fst pb.fst (Arg.var top) (Arg.var sz) fun pl ldA ldB =>
                Expr.jump L (Arg.var pg.fst, Arg.var pg.snd.fst, Arg.var pl.fst,
                  Arg.var ldA, Arg.var ldB, PUnit.unit)) kEmpty))) m3 := by
  have hStk0 := hStk
  rcases hStk with ⟨⟨hgeom, hstk0, hlive, hstLen, _, _, _, _, htotLen, _⟩, hm3⟩
  rcases hsa with ⟨_, _, _, _, _, elemsA, _, _, _, hmA, hkA, hlenA, harrA, hlistA⟩
  rcases hsb with ⟨_, _, _, _, _, elemsB, _, _, _, hmB, hkB, hlenB, harrB, hlistB⟩
  have hlenAE := lkSyntaxListMemAt_len hlistA; have hlenBE := lkSyntaxListMemAt_len hlistB
  have hm3_R := lkSynMem_R hm3
  refine wpGet2 hGet (bv64_add_off1_l ca) hmA hm3_R (wpGet2 hGet (bv64_add_off1_l cb) hmB hm3_R
    (wpNEq hNEq hm3_R hC hkA hkB ?_))
  by_cases hkeq : ka = kb
  · subst hkeq; simp only [beq_self_eq_true, ↓reduceIte]
    refine FC.Head.head_wp_cmp_eq rfl rfl (cmp_f rfl
      (wpGet1 hGet (bv64_add_off2_c ca) hmA hm3_R (wpGet1 hGet (bv64_add_off2_c cb) hmB hm3_R
        (FC.Head.head_wp_add rfl rfl ⟨_, lkArray_load_size harrA hm3_R,
          FC.Head.head_wp_add rfl rfl ⟨_, lkArray_load_size harrB hm3_R, ?_⟩⟩))))
    by_cases hlenEq : elemsA.length = elemsB.length
    · have hszEq : BitVec.ofNat 64 elemsA.length = BitVec.ofNat 64 elemsB.length := by rw [hlenEq]
      rw [hszEq]
      refine FC.Head.head_wp_cmp_ne rfl rfl (cmp_f (by simp) ?_)
      by_cases hszZ : elemsB.length = 0
      · have hnilA := List.eq_nil_of_length_eq_zero (by omega : argsA.length = 0)
        have hnilB := List.eq_nil_of_length_eq_zero (by omega : argsB.length = 0)
        subst hnilA hnilB; rw [hszZ]
        exact FC.Head.head_wp_cmp_ugt rfl rfl
          (cmp_f rfl (hEmpty (by simp [LkSyntax.beq, LkSyntax.beqList])))
      · have hugtZ : (0#64 : BitVec 64).ult (BitVec.ofNat 64 elemsB.length) = true := by
          rw [bv64_ult_ofNat_eq hlenB (by decide)]; exact decide_eq_true (by omega)
        have hneedTn : (BitVec.ofNat 64 elemsB.length - (1 : BitVec 64)).toNat =
            elemsB.length - 1 := by
          rw [BitVec.toNat_sub_of_le (by
                rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlenB]
                change 1 ≤ elemsB.length; omega),
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlenB]; rfl
        refine FC.Head.head_wp_cmp_ugt rfl rfl (cmp_t hugtZ (FC.Head.head_wp_sub rfl rfl ?_))
        refine lkSyntax_oomGrow_wp hFree hRealloc hStk0 hQ0 ?_
        rintro cap' stk' regs' rawCap' tail' m4 ⟨⟨hgeom', hstk0', hlive', _, _, hcapPos', hcapLe',
          hrawCap', htotLen', hfit'⟩, hm4⟩ hsumLe' hcapGe'
        dsimp only [Arg.val] at hsumLe' hcapGe' ⊢
        rw [hneedTn] at hsumLe' hcapGe'; rw [← hszEq]
        refine lkSyntax_pushLoop_wp (NatAt := NatAt) (top0Arg := Arg.var top) (st0 := st)
          (tail0 := tail') (targetB := b0)
          (targetS := lkSyntaxListSize argsA + lkSyntaxListSize argsB + lkSyntaxPairSizeSum st)
          (by omega) (by omega) hlenEq hlenAE hlenBE harrA harrB hlistA hlistB hstLen
          (by dsimp only [Arg.val]; omega) (by dsimp only [Arg.val]; omega) htotLen' hfit' hstMem
          (by simpa [LkSyntax.beq] using hinv) rfl hm4 ?_
        intro topF stF tailF m5 hstLenF htopEqF htotLenF hstMemF hBF hSF hm5
        exact hStep cap' stk' topF (elemsA[0]'(by omega)) (elemsB[0]'(by omega))
          (argsA[0]'(by omega)) (argsB[0]'(by omega)) stF regs' rawCap' tailF m5
          (by rw [hSF]; simp only [lkSyntaxSize_node]; omega)
          ⟨⟨hgeom', hstk0', hlive', hstLenF, by dsimp only [Arg.val] at htopEqF; omega,
            hcapPos', hcapLe', hrawCap', htotLenF, hfit'⟩, hm5⟩
          (lkSyntaxListMemAt_getElem hlistA 0 (by omega) (by omega))
          (lkSyntaxListMemAt_getElem hlistB 0 (by omega) (by omega)) hstMemF hBF
    · have hszNe : BitVec.ofNat 64 elemsA.length ≠ BitVec.ofNat 64 elemsB.length :=
        fun h => hlenEq (bv64_ofNat_inj hlenA hlenB h)
      have hbf := lkSyntaxBeqList_false_of_len_ne (xs := argsA) (ys := argsB) (by omega)
      have h0F : b0 = false := by rw [← hinv]; simp [LkSyntax.beq, hbf]
      exact FC.Head.head_wp_cmp_ne rfl rfl (cmp_t (bne_iff_ne.mpr hszNe)
        (lkSyntax_free_ret_wp hFree hgeom hstk0 hlive htotLen hm3 (Or.inl (by rw [h0F]; rfl)) hQ0))
  · rw [beq_false_of_ne hkeq, ite_eq_right (by decide)]
    have h0F : b0 = false := by rw [← hinv]; simp [LkSyntax.beq, beq_false_of_ne hkeq]
    exact FC.Head.head_wp_cmp_eq rfl rfl (cmp_t rfl
      (lkSyntax_free_ret_wp hFree hgeom hstk0 hlive htotLen hm3 (Or.inl (by rw [h0F]; rfl)) hQ0))

public section

theorem lk_syntax_eq_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hStrEq : Γ.Has "lk_string_eq" lkStringEqSpec)
    (hSubEq : Γ.Has "lk_substring_raw_eq" lkSubstringRawEqSpec)
    (hNEq : Γ.Has "lk_name_eq" lkNameEqSpec)
    (hPrEq : Γ.Has "lk_preresolved_list_eq" lkPreresolvedListEqSpec) :
    ∀ xs m Q X, lkSyntaxEqSpec xs m Q X → Func.wp Γ lk_syntax_eq.body xs m Q X := by
  dsimp [lk_syntax_eq]
  rintro ⟨rt, pool, a0, b0, ⟨⟩⟩ m0 Q X ⟨NatAt, sa0, sb0, regs0, live0, mR, hm0, hC, ha0, hb0, hQ0⟩
  unfold Func.wp lk_syntax_eq_body
  have hQ0_same : ∀ res, (res = (if sa0.beq sb0 then 1#32 else 0#32) ∨ res = 2#32) →
      Q (res, ()) m0 := fun res h => hQ0 res regs0 m0 (SameRegionsGeom.refl regs0) hm0 h
  by_cases hab0 : a0 = b0
  · subst hab0
    have hQ := hQ0_same 1#32 (Or.inl (by rw [lkSyntaxMemAt_beq_det hC.2 sa0 sb0 a0 ha0 hb0]; rfl))
    sym => fsteps; tactic => exact hQ
  · sym => fsteps_nogrp; ftactic =>
      refine wpTagSyn hTag hm0 ha0 (wpTagSyn hTag hm0 hb0 ?_)
      by_cases ht0 : lkSyntaxTag sa0 = lkSyntaxTag sb0
      · cases sa0 <;> cases sb0 <;> try (simp [lkSyntaxTag] at ht0)
        · exact absurd (ha0.trans hb0.symm) hab0
        · rename_i infoA0 ka0 argsA0 infoB0 kb0 argsB0
          rcases ha0 with ⟨_, _, _, _, _, elemsA0, _, _, _, hmA0, hkA0, hlenA0, harrA0, hlistA0⟩
          rcases hb0 with ⟨_, _, _, _, _, elemsB0, _, _, _, hmB0, hkB0, hlenB0, harrB0, hlistB0⟩
          have hlenA0E := lkSyntaxListMemAt_len hlistA0
          have hlenB0E := lkSyntaxListMemAt_len hlistB0
          sym => fsteps_nogrp; ftactic =>
            refine wpGet2 hGet (bv64_add_off1_l a0) hmA0 hm0
              (wpGet2 hGet (bv64_add_off1_l b0) hmB0 hm0 (wpNEq hNEq hm0 hC hkA0 hkB0 ?_))
            by_cases hkeq0 : ka0 = kb0
            · subst hkeq0; simp only [beq_self_eq_true, ↓reduceIte]
              sym => fsteps_nogrp; ftactic =>
                refine wpGet1 hGet (bv64_add_off2_c a0) hmA0 hm0
                  (wpGet1 hGet (bv64_add_off2_c b0) hmB0 hm0
                    (FC.Head.head_wp_add rfl rfl ⟨_, lkArray_load_size harrA0 hm0,
                      FC.Head.head_wp_add rfl rfl ⟨_, lkArray_load_size harrB0 hm0, ?_⟩⟩))
                by_cases hlenEq0 : elemsA0.length = elemsB0.length
                · have hszEq0 : BitVec.ofNat 64 elemsA0.length =
                      BitVec.ofNat 64 elemsB0.length := by rw [hlenEq0]
                  rw [hszEq0]
                  by_cases hszZ0 : elemsB0.length = 0
                  · have hnilA := List.eq_nil_of_length_eq_zero (by omega : argsA0.length = 0)
                    have hnilB := List.eq_nil_of_length_eq_zero (by omega : argsB0.length = 0)
                    subst hnilA hnilB; rw [hszZ0]
                    have hQ := hQ0_same 1#32 (Or.inl (by simp [LkSyntax.beq, LkSyntax.beqList]))
                    sym => fsteps; tactic => exact hQ
                  · have hszNeZ0 : BitVec.ofNat 64 elemsB0.length ≠ 0#64 :=
                      fun h => hszZ0 (bv64_ofNat_inj hlenB0 (by decide) h)
                    by_cases hbig0 : 0x01000000 < elemsB0.length
                    · have hugt0 : (0x01000000#64 : BitVec 64).ult
                          (BitVec.ofNat 64 elemsB0.length) = true := by
                        rw [bv64_ult_ofNat_eq hlenB0 (by decide)]; exact decide_eq_true hbig0
                      have hQ := hQ0_same 2#32 (Or.inr rfl); sym => fsteps; tactic => exact hQ
                    · have hugt0 : (0x01000000#64 : BitVec 64).ult
                          (BitVec.ofNat 64 elemsB0.length) = false := by
                        rw [bv64_ult_ofNat_eq hlenB0 (by decide)]; exact decide_eq_false hbig0
                      sym => fsteps_nogrp; ftactic =>
                        refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
                          (fun v m' => m0 = m' ∧ elemsA0.length ≤ v.toNat ∧ 32 ≤ v.toNat ∧
                            v.toNat ≤ 0x01000000) ?_ ?_
                        · rintro _Jc cap0 _ ⟨rfl, hcapGeSz, hcapGe32, hcapLe0⟩
                          have hsz16 : (cap0 * (16 : BitVec 64)).toNat = 16 * cap0.toNat := by
                            rw [BitVec.toNat_mul, show (16 : BitVec 64).toNat = 16 from rfl,
                              Nat.mul_comm _ 16, Nat.mod_eq_of_lt (by omega)]
                          sym => fsteps_nogrp; ftactic =>
                            apply wp_call_of_spec; apply hMalloc
                            dsimp only [vals, Arg.val, c0MheapMallocSpec]
                            refine ⟨regs0, live0, Eq mR, hm0, ?_⟩
                            rintro raw m1 (⟨rfl, _, hm1⟩ | ⟨regs1, ac1, hgeom1, hraw0, _, hac1,
                              _, _, _, hfit1, hlive1, hm1⟩)
                            · have hQ := hQ0 2#32 regs0 m1 (SameRegionsGeom.refl regs0) hm1
                                (Or.inr rfl)
                              sym => fsteps; tactic => exact hQ
                            · obtain ⟨bs1, hbs1Len, hm1r⟩ := region_sep_unpack
                                (by fperm hm1 : (region raw ac1 ⋆
                                  (MultiHeapInv rt regs1
                                    (AllocMap.insert live0 raw ac1) ⋆ Eq mR)) m1)
                              have hac1' : 16 * cap0.toNat ≤ ac1 := by
                                change (cap0 * (16 : BitVec 64)).toNat ≤ ac1 at hac1
                                rwa [hsz16] at hac1
                              have hm1' : LkSynMem rt raw regs1 live0 ac1 [] bs1 mR m1 := by
                                unfold LkSynMem; fperm hm1r
                              have hQ0' : LkSynPost rt regs0 live0 mR
                                  (LkSyntax.beqList argsA0 argsB0) Q := fun r regs' m' hg hm hr =>
                                hQ0 r regs' m' hg hm (by simpa [LkSyntax.beq] using hr)
                              sym => fsteps_nogrp; ftactic =>
                                rw [← hszEq0]
                                refine lkSyntax_pushLoop_wp (NatAt := NatAt) (top0Arg := Arg.imm 0)
                                  (st0 := []) (tail0 := bs1)
                                  (targetB := LkSyntax.beqList argsA0 argsB0)
                                  (targetS := lkSyntaxListSize argsA0 + lkSyntaxListSize argsB0)
                                  (by omega) (by omega) hlenEq0 hlenA0E hlenB0E harrA0 harrB0
                                  hlistA0 hlistB0 rfl (by simp; omega) (by simp; omega)
                                  (by simp [hbs1Len]) hfit1 (fun _ h => by simp at h)
                                  (by simp [lkAllSyntaxPairsEq]) (by simp [lkSyntaxPairSizeSum])
                                  hm1' ?_
                                intro top1 st1 tail1 m2 hstLen1 htopEq1 htotLen1 hstMem1 hB1 _ hm2
                                refine wp_while_record (ts := [i64, i64, i64, i64, i64])
                                  (α := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 ×
                                    LkSyntax × LkSyntax × List SynPair ×
                                    List RegionEntry × Nat × List UInt8)
                                  (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, ()))
                                  (fun s => lkSyntaxSize s.2.2.2.2.2.1 +
                                    lkSyntaxSize s.2.2.2.2.2.2.1 +
                                    lkSyntaxPairSizeSum s.2.2.2.2.2.2.2.1)
                                  (fun s =>
                                    let (cap, stk, top, ca, cb, sa, sb, st, regs, rawCap, tail) := s
                                    LkSynStkProps cap stk top regs0 regs live0 rawCap st tail ∧
                                    lkSyntaxMemAt NatAt mR sa ca ∧ lkSyntaxMemAt NatAt mR sb cb ∧
                                    SynStMem NatAt mR st ∧
                                    (sa.beq sb && lkAllSyntaxPairsEq st) =
                                      LkSyntax.beqList argsA0 argsB0)
                                  (fun s => let (_, stk, _, _, _, _, _, st, regs, rawCap, tail) := s
                                    LkSynMem rt stk regs live0 rawCap st tail mR) emp
                                  (fun _L hL => hL (cap0, raw, top1, elemsA0[0]'(by omega),
                                      elemsB0[0]'(by omega), argsA0[0]'(by omega),
                                      argsB0[0]'(by omega), st1, regs1, ac1, tail1) m2
                                    ⟨⟨hgeom1, hraw0, hlive1, hstLen1, by simp at htopEq1; omega,
                                      by omega, hcapLe0, hac1', htotLen1, hfit1⟩,
                                      lkSyntaxListMemAt_getElem hlistA0 0 (by omega) (by omega),
                                      lkSyntaxListMemAt_getElem hlistB0 0 (by omega) (by omega),
                                      hstMem1, hB1⟩ (by rw [sep_emp]; exact hm2))
                                  fun _L ⟨cap, stk, top, ca, cb, sa, sb, st, regs, rawCap, tail⟩ m3
                                    ⟨hsp, hsa, hsb, hstMem, hinv⟩ hm3 ih => ?_
                                rw [sep_emp] at hm3; simp only [Blocks.get]
                                have hStk : LkSynStk rt cap stk top regs0 regs live0 rawCap st tail
                                    mR m3 := ⟨hsp, hm3⟩
                                rcases hsp with ⟨hgeom, hstk0, hlive, hstLen, htopLe, hcapPos,
                                  hcapLe, hrawCap, htotLen, hfit⟩
                                have hm3_R := lkSynMem_R hm3
                                simp only [wp_let_cmp_eq, wp_jnz, Arg.val]
                                refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
                                refine lkFwdJoin5 (P := sa.beq sb = true)
                                  (v1 := cap) (v2 := stk) (v3 := top) (v4 := ca) (v5 := cb)
                                  (fun _ hcurEq => ?_) (fun Jp hJp => ?_)
                                · by_cases htopZ : top = 0#64
                                  · subst htopZ; have hstNil := List.eq_nil_of_length_eq_zero hstLen
                                    subst hstNil
                                    have h0T : LkSyntax.beqList argsA0 argsB0 = true := by
                                      simpa [hcurEq, lkAllSyntaxPairsEq] using hinv.symm
                                    clear ih; sym => fsteps_nogrp; ftactic =>
                                      exact lkSyntax_free_ret_wp hFree hgeom hstk0 hlive htotLen hm3
                                        (Or.inl (by rw [h0T]; rfl)) hQ0'
                                  · obtain ⟨stInit, pa, pb, ⟨sa', sb'⟩, hstEq, htopSub, haddr0,
                                        haddr1, htailLen', hm3_pop, hpopMem'⟩ :=
                                      lkPairStackPopPrep htopZ hstLen (by omega) htotLen hfit hm3
                                    subst hstEq
                                    obtain ⟨hinv', hmeas⟩ := lkSyntaxPop_meta hcurEq hinv
                                    obtain ⟨hm3_pop0, hm3_pop1⟩ := lkPairPopReassoc2 hm3_pop
                                    have hih := ih (cap, stk, top - 1#64, pa, pb, sa', sb', stInit,
                                        regs, rawCap,
                                        Int.toBytes 8 pa.toInt ++ Int.toBytes 8 pb.toInt ++ tail)
                                      m3 hmeas
                                      ⟨⟨hgeom, hstk0, hlive, htopSub.symm,
                                        by rw [htopSub]; simp only [List.length_append,
                                             List.length_singleton] at hstLen; omega,
                                        hcapPos, hcapLe, hrawCap, htailLen', hfit⟩,
                                        (hstMem (pa, pb, sa', sb') (by simp)).1,
                                        (hstMem (pa, pb, sa', sb') (by simp)).2,
                                        fun e he => hstMem e (List.mem_append_left _ he),
                                        hinv'⟩ (by rw [sep_emp]; exact hpopMem')
                                    clear ih hm3 hm3_R hpopMem' hm3_pop
                                    simp only [wp_let_cmp_eq, wp_jnz, wp_let_sub_eq, lift2,
                                      liftCmp, cast_eq, evalBits_eq_beq, beq_iff_eq,
                                      beq_eq_false_iff_ne, Arg.val]
                                    refine ⟨fun h => absurd h htopZ, fun _ => ?_⟩
                                    exact load_cell64_step _ hm3_pop0 haddr0
                                      (load_cell64_step _ hm3_pop1 haddr1 hih)
                                · by_cases hptr : ca = cb
                                  · subst hptr
                                    have hJp' := hJp (lkSyntaxMemAt_beq_det hC.2 sa sb ca hsa hsb)
                                    clear ih; sym => fsteps; tactic => exact hJp'
                                  · sym => fsteps_nogrp; ftactic =>
                                      refine wpTagSyn hTag hm3_R hsa (wpTagSyn hTag hm3_R hsb ?_)
                                      by_cases hteq : lkSyntaxTag sa = lkSyntaxTag sb
                                      · sym => fsteps_nogrp; ftactic =>
                                          refine lkFwdJoin5 (fun _ => hJp) fun Jp2 hJp2 => ?_
                                          cases sa with
                                          | missing =>
                                            cases sb <;> try (simp at hteq)
                                            exact absurd (hsa.trans hsb.symm) hptr
                                          | atom _ va =>
                                            clear ih; cases sb with
                                            | missing | node _ _ _ | ident _ _ _ _ => simp at hteq
                                            | atom _ vb =>
                                              rcases hsa with ⟨_, _, _, _, _, _, hmA, hsA⟩
                                              rcases hsb with ⟨_, _, _, _, _, _, hmB, hsB⟩
                                              sym => fsteps_nogrp; ftactic =>
                                                refine wpGet1 hGet (bv64_add_off1_l ca) hmA hm3_R
                                                  (wpGet1 hGet (bv64_add_off1_l cb) hmB hm3_R
                                                    (wpStrEq hStrEq hm3_R hsA hsB ?_))
                                                by_cases hveq : va = vb
                                                · subst hveq
                                                  simp only [beq_self_eq_true, ↓reduceIte]
                                                  exact FC.Head.head_wp_cmp_eq rfl rfl
                                                    (cmp_f rfl (hJp2 (by simp [LkSyntax.beq])))
                                                · have hneF := beq_false_of_ne hveq
                                                  rw [hneF, ite_eq_right (by decide)]
                                                  have h0F : LkSyntax.beqList argsA0 argsB0 =
                                                      false := by
                                                    rw [← hinv]; simp [LkSyntax.beq, hneF]
                                                  exact FC.Head.head_wp_cmp_eq rfl rfl
                                                    (cmp_t rfl (lkSyntax_free_ret_wp hFree hgeom
                                                      hstk0 hlive htotLen hm3
                                                      (Or.inl (by rw [h0F]; rfl)) hQ0'))
                                          | ident infoA ra va pa =>
                                            clear ih; cases sb with
                                            | missing | node _ _ _ | atom _ _ => simp at hteq
                                            | ident infoB rb vb pb =>
                                              refine FC.Head.head_wp_cmp_eq rfl rfl
                                                (cmp_f (by simp) ?_)
                                              refine lkFwdJoin5 (fun _ => hJp2) fun Jp3 hJp3 => ?_
                                              refine FC.Head.head_wp_cmp_eq rfl rfl
                                                (cmp_t (by simp) ?_)
                                              exact lkSyntax_dfsIdent_wp hFree hGet hSubEq hNEq
                                                hPrEq hStk hC hsa hsb hinv hQ0' hJp3
                                          | node infoA ka argsA =>
                                            cases sb with
                                            | missing | atom _ _ | ident _ _ _ _ => simp at hteq
                                            | node infoB kb argsB =>
                                              refine FC.Head.head_wp_cmp_eq rfl rfl
                                                (cmp_f (by simp) ?_)
                                              refine lkFwdJoin5 (fun _ => hJp2) fun Jp3 hJp3 => ?_
                                              refine FC.Head.head_wp_cmp_eq rfl rfl
                                                (cmp_f (by simp) ?_)
                                              refine lkFwdJoin5 (fun _ => hJp3) fun Jp4 hJp4 => ?_
                                              refine FC.Head.head_wp_cmp_eq rfl rfl
                                                (cmp_t (by simp) ?_)
                                              exact lkSyntax_dfsNode_wp hFree hRealloc hGet hNEq
                                                hStk hC hsa hsb hstMem hinv hQ0' hJp4
                                                (fun cap' stk' topF ca' cb' sa' sb' stF regs'
                                                  rawCap' tailF m5 hmeas ⟨hsp', hm5⟩ hsa' hsb'
                                                  hsm' hinv' =>
                                                  ih (cap', stk', topF, ca', cb', sa', sb', stF,
                                                    regs', rawCap', tailF) m5 hmeas
                                                    ⟨hsp', hsa', hsb', hsm', hinv'⟩
                                                    (by rw [sep_emp]; exact hm5))
                                      · have h0F : LkSyntax.beqList argsA0 argsB0 = false := by
                                          rw [← hinv, lkSyntaxBeq_false_of_tag_ne hteq,
                                            Bool.false_and]
                                        clear ih; sym => fsteps_nogrp; ftactic =>
                                          exact lkSyntax_free_ret_wp hFree hgeom hstk0 hlive
                                            htotLen hm3 (Or.inl (by rw [h0F]; rfl)) hQ0'
                        · intro Jc hJc
                          have htn : (BitVec.ofNat 64 elemsB0.length).toNat = elemsB0.length := by
                            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlenB0]
                          by_cases hgt32 : 32 < elemsB0.length
                          · have hugt32 : (32#64 : BitVec 64).ult
                                (BitVec.ofNat 64 elemsB0.length) = true := by
                              rw [bv64_ult_ofNat_eq hlenB0 (by decide)]; exact decide_eq_true hgt32
                            have hJc' := hJc (BitVec.ofNat 64 elemsB0.length) m0
                              ⟨rfl, by omega, by omega, by omega⟩
                            sym => fsteps; tactic => exact hJc'
                          · have hugt32 : (32#64 : BitVec 64).ult
                                (BitVec.ofNat 64 elemsB0.length) = false := by
                              rw [bv64_ult_ofNat_eq hlenB0 (by decide)]; exact decide_eq_false hgt32
                            have hJc' := hJc 32#64 m0
                              ⟨rfl, by change elemsA0.length ≤ 32; omega, by decide, by decide⟩
                            sym => fsteps; tactic => exact hJc'
                · have hszNe0 : BitVec.ofNat 64 elemsA0.length ≠ BitVec.ofNat 64 elemsB0.length :=
                    fun h => hlenEq0 (bv64_ofNat_inj hlenA0 hlenB0 h)
                  have hbf := lkSyntaxBeqList_false_of_len_ne (xs := argsA0) (ys := argsB0)
                    (by omega)
                  have hQ := hQ0_same 0#32 (Or.inl (by simp [LkSyntax.beq, hbf]))
                  sym => fsteps; tactic => exact hQ
            · rw [beq_false_of_ne hkeq0, ite_eq_right (by decide)]
              have hQ := hQ0_same 0#32 (Or.inl (by simp [LkSyntax.beq, beq_false_of_ne hkeq0]))
              sym => fsteps; tactic => exact hQ
        · rcases ha0 with ⟨_, _, _, _, _, _, hmA0, hsA0⟩
          rcases hb0 with ⟨_, _, _, _, _, _, hmB0, hsB0⟩
          sym => fsteps_nogrp; ftactic =>
            exact wpGet1 hGet (bv64_add_off1_l a0) hmA0 hm0
              (wpGet1 hGet (bv64_add_off1_l b0) hmB0 hm0
                (wpStrEq hStrEq hm0 hsA0 hsB0 (hQ0_same _ (Or.inl rfl))))
        · rename_i _ ra0 va0 pa0 _ rb0 vb0 pb0
          rcases ha0 with ⟨_, _, _, _, _, _, _, _, hmA0, hrA0, hvA0, hpA0⟩
          rcases hb0 with ⟨_, _, _, _, _, _, _, _, hmB0, hrB0, hvB0, hpB0⟩
          sym => fsteps_nogrp; ftactic =>
            refine wpGet3 hGet (bv64_add_off1_l a0) hmA0 hm0
              (wpGet3 hGet (bv64_add_off1_l b0) hmB0 hm0 (wpSubEq hSubEq hm0 hrA0 hrB0 ?_))
            cases hreq0 : ra0.beq rb0 with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hQ := hQ0_same 0#32 (Or.inl (by simp [LkSyntax.beq, hreq0]))
              sym => fsteps; tactic => exact hQ
            | true =>
              simp only [↓reduceIte]
              sym => fsteps_nogrp; ftactic =>
                refine wpGet2 hGet (bv64_add_off2_c a0) hmA0 hm0
                  (wpGet2 hGet (bv64_add_off2_c b0) hmB0 hm0 (wpNEq hNEq hm0 hC hvA0 hvB0 ?_))
                by_cases hveq0 : va0 = vb0
                · subst hveq0; simp only [beq_self_eq_true, ↓reduceIte]
                  sym => fsteps_nogrp; ftactic =>
                    exact wpGet1 hGet (bv64_add_off3_c a0) hmA0 hm0
                      (wpGet1 hGet (bv64_add_off3_c b0) hmB0 hm0
                        (wpPrEq hPrEq hm0 hC hpA0 hpB0
                          (hQ0_same _ (Or.inl (by simp [LkSyntax.beq, hreq0])))))
                · rw [beq_false_of_ne hveq0, ite_eq_right (by decide)]
                  have hQ := hQ0_same 0#32
                    (Or.inl (by simp [LkSyntax.beq, hreq0, beq_false_of_ne hveq0]))
                  sym => fsteps; tactic => exact hQ
      · have hQ := hQ0_same 0#32 (Or.inl (by rw [lkSyntaxBeq_false_of_tag_ne ht0]; rfl))
        sym => fsteps; tactic => exact hQ

/-! ## 4. `lk_data_value_eq` -/

@[expose] def lkDataValueEqSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, _pool, a, b, ()) m Q _ =>
    ∃ (NatAt : BitVec 64 → Nat → Prop) (IntAt : BitVec 64 → Int → Prop)
      (dva dvb : LkDataValue) (regs : List RegionEntry) (live : AllocMap) (mR : Mem 64),
      (MultiHeapInv rt regs live ⋆ Eq mR) m ∧
      LkNatPairCompat NatAt mR ∧ LkIntPairCompat IntAt mR ∧
      lkDataValueMemAt NatAt IntAt mR dva a ∧ lkDataValueMemAt NatAt IntAt mR dvb b ∧
      ∀ (res : BitVec 32) (regs' : List RegionEntry) (m' : Mem 64),
        SameRegionsGeom regs regs' →
        (MultiHeapInv rt regs' live ⋆ Eq mR) m' →
        (res = (if dva.beq dvb then 1#32 else 0#32) ∨ res = 2#32) →
        Q (res, ()) m'

theorem lk_data_value_eq_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hGetU8 : Γ.Has "lk_ctor_get_uint8" lkCtorGetU8Spec)
    (hStrEq : Γ.Has "lk_string_eq" lkStringEqSpec) (hNEq : Γ.Has "lk_name_eq" lkNameEqSpec)
    (hNatBeq : Γ.Has "lk_nat_beq" lkNatBeqSpec) (hIntEq : Γ.Has "lk_int_eq" lkIntEqSpec)
    (hSynEq : Γ.Has "lk_syntax_eq" lkSyntaxEqSpec) :
    ∀ xs m Q X, lkDataValueEqSpec xs m Q X → Func.wp Γ lk_data_value_eq.body xs m Q X := by
  dsimp [lk_data_value_eq]
  rintro ⟨rt, pool, a, b, ⟨⟩⟩ m0 Q X ⟨NatAt, IntAt, dva, dvb, regs0, live0, mR, hm0, hNatC,
    hIntC, ha, hb, hQ0⟩
  unfold Func.wp lk_data_value_eq_body
  have hQ0_same : ∀ res, (res = (if dva.beq dvb then 1#32 else 0#32) ∨ res = 2#32) →
      Q (res, ()) m0 := fun res h => hQ0 res regs0 m0 (SameRegionsGeom.refl regs0) hm0 h
  by_cases hab : a = b
  · subst hab
    have hQ := hQ0_same 1#32 (Or.inl (by rw [lkDataValueMemAt_beq_det hNatC.2 hIntC ha hb]; rfl))
    sym => fsteps; tactic => exact hQ
  · sym => fsteps_nogrp; ftactic =>
      refine wpTagDv hTag hm0 ha (wpTagDv hTag hm0 hb ?_)
      by_cases hteq : lkDataValueTag32 dva = lkDataValueTag32 dvb
      · cases dva <;> cases dvb <;> try (simp [lkDataValueTag32] at hteq)
        · rcases ha with ⟨_, _, _, _, _, hmA, hsa⟩; rcases hb with ⟨_, _, _, _, _, hmB, hsb⟩
          sym => fsteps_nogrp; ftactic =>
            exact wpGet1 hGet (bv64_add_off0_l a) hmA hm0 (wpGet1 hGet (bv64_add_off0_l b) hmB hm0
              (wpStrEq hStrEq hm0 hsa hsb (hQ0_same _ (Or.inl rfl))))
        · rename_i ba bb
          rcases ha with ⟨_, hdrA, Ra, _, hmA⟩; rcases hb with ⟨_, hdrB, Rb, _, hmB⟩
          have hz0 (p : BitVec 64) : p + 8#64 + (0 : BitVec 32).setWidth 64 = p + 8#64 := by
            change p + 8#64 + 0#64 = p + 8#64; rw [BitVec.add_zero]
          have hmA' : (cell (t := i8) (a + 8#64) (if ba then 1#8 else 0#8) ⋆
              (LeanObjHdr.bytesRep.atPtr a hdrA ⋆ Ra)) mR := by fperm hmA
          have hmB' : (cell (t := i8) (b + 8#64) (if bb then 1#8 else 0#8) ⋆
              (LeanObjHdr.bytesRep.atPtr b hdrB ⋆ Rb)) mR := by fperm hmB
          sym => fsteps; ftactic =>
            apply wp_call_of_spec; apply hGetU8; dsimp only [vals, Arg.val, lkCtorGetU8Spec]
            refine ⟨if ba then 1#8 else 0#8, _, by rw [hz0 a]; exact sep_eq_lift hmA' hm0, ?_⟩
            apply wp_call_of_spec; apply hGetU8; dsimp only [vals, Arg.val, lkCtorGetU8Spec]
            refine ⟨if bb then 1#8 else 0#8, _, by rw [hz0 b]; exact sep_eq_lift hmB' hm0, ?_⟩
            cases ba <;> cases bb <;>
              (have hQ := hQ0_same _ (Or.inl rfl); sym => fsteps; tactic => exact hQ)
        · rcases ha with ⟨_, _, _, _, _, hmA, hna⟩; rcases hb with ⟨_, _, _, _, _, hmB, hnb⟩
          sym => fsteps_nogrp; ftactic =>
            exact wpGet1 hGet (bv64_add_off0_l a) hmA hm0 (wpGet1 hGet (bv64_add_off0_l b) hmB hm0
              (wpNEq hNEq hm0 hNatC hna hnb (hQ0_same _ (Or.inl rfl))))
        · rename_i na nb
          rcases ha with ⟨_, _, _, _, _, hmA, hna⟩; rcases hb with ⟨_, _, _, _, _, hmB, hnb⟩
          sym => fsteps; ftactic =>
            refine wpGet1 hGet (bv64_add_off0_l a) hmA hm0 (wpGet1 hGet (bv64_add_off0_l b) hmB hm0
              (wpNatBeq hNatBeq hm0 hNatC hna hnb ?_))
            by_cases heq : na = nb
            · subst heq; rw [ite_eq_left rfl]
              have hQ := hQ0_same 1#32 (Or.inl (by simp [LkDataValue.beq]))
              sym => fsteps; tactic => exact hQ
            · rw [ite_eq_right heq]; have hQ := hQ0_same 0#32
                (Or.inl (by simp [LkDataValue.beq, beq_false_of_ne heq]))
              sym => fsteps; tactic => exact hQ
        · rcases ha with ⟨_, _, _, _, _, hmA, hia⟩; rcases hb with ⟨_, _, _, _, _, hmB, hib⟩
          sym => fsteps_nogrp; ftactic =>
            exact wpGet1 hGet (bv64_add_off0_l a) hmA hm0 (wpGet1 hGet (bv64_add_off0_l b) hmB hm0
              (wpIntEq hIntEq hm0 hIntC hia hib (hQ0_same _ (Or.inl rfl))))
        · rcases ha with ⟨_, _, _, _, _, hmA, hsa⟩; rcases hb with ⟨_, _, _, _, _, hmB, hsb⟩
          sym => fsteps_nogrp; ftactic =>
            refine wpGet1 hGet (bv64_add_off0_l a) hmA hm0
              (wpGet1 hGet (bv64_add_off0_l b) hmB hm0 ?_)
            apply wp_call_of_spec; apply hSynEq; dsimp only [vals, Arg.val, lkSyntaxEqSpec]
            exact ⟨NatAt, _, _, regs0, live0, mR, hm0, hNatC, hsa, hsb, hQ0⟩
      · have hbf : dva.beq dvb = false := by
          cases dva <;> cases dvb <;> try rfl
          all_goals exact absurd rfl hteq
        have hQ := hQ0_same 0#32 (Or.inl (by rw [hbf]; rfl))
        sym => fsteps; tactic => exact hQ

/-! ## 5. `lk_mdata_eq` -/

@[expose] def lkMDataEqSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, _pool, a, b, ()) m Q _ =>
    ∃ (NatAt : BitVec 64 → Nat → Prop) (IntAt : BitVec 64 → Int → Prop)
      (mda mdb : LkMData) (regs : List RegionEntry) (live : AllocMap) (mR : Mem 64),
      (MultiHeapInv rt regs live ⋆ Eq mR) m ∧
      LkNatPairCompat NatAt mR ∧ LkIntPairCompat IntAt mR ∧
      lkMDataMemAt NatAt IntAt mR mda a ∧ lkMDataMemAt NatAt IntAt mR mdb b ∧
      ∀ (res : BitVec 32) (regs' : List RegionEntry) (m' : Mem 64),
        SameRegionsGeom regs regs' →
        (MultiHeapInv rt regs' live ⋆ Eq mR) m' →
        (res = (if lkMDataBeq mda mdb then 1#32 else 0#32) ∨ res = 2#32) →
        Q (res, ()) m'

theorem lk_mdata_eq_wp (Γ : Env)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) (hNEq : Γ.Has "lk_name_eq" lkNameEqSpec)
    (hDvEq : Γ.Has "lk_data_value_eq" lkDataValueEqSpec) :
    ∀ xs m Q X, lkMDataEqSpec xs m Q X → Func.wp Γ lk_mdata_eq.body xs m Q X := by
  dsimp [lk_mdata_eq]
  rintro ⟨rt, pool, a0, b0, ⟨⟩⟩ m0 Q X ⟨NatAt, IntAt, mda0, mdb0, regs0, live0, mR, hm0,
    hNatC, hIntC, ha0, hb0, hQ0⟩
  unfold Func.wp lk_mdata_eq_body
  refine wp_while_record (ts := [i64, i64])
    (α := BitVec 64 × BitVec 64 × LkMData × LkMData × List RegionEntry)
    (fun s => (s.1, s.2.1, ())) (fun s => s.2.2.1.length)
    (fun s => let (a, b, mda, mdb, regs) := s
      SameRegionsGeom regs0 regs ∧ lkMDataMemAt NatAt IntAt mR mda a ∧
      lkMDataMemAt NatAt IntAt mR mdb b ∧ lkMDataBeq mda mdb = lkMDataBeq mda0 mdb0)
    (fun s => MultiHeapInv rt s.2.2.2.2 live0 ⋆ Eq mR) emp
    (fun _L hL => hL (a0, b0, mda0, mdb0, regs0) m0
      ⟨SameRegionsGeom.refl regs0, ha0, hb0, rfl⟩ (by rw [sep_emp]; exact hm0))
    fun _L ⟨a, b, mda, mdb, regs⟩ m1 ⟨hgeom, ha, hb, hinv⟩ hm1 ih => ?_
  rw [sep_emp] at hm1; dsimp only [Blocks.get] at hgeom ha hb hinv ⊢
  simp only [Blocks.get_here, wp_let_cmp_eq, wp_jnz, wp_ret, liftCmp, cast_eq,
    evalBits_eq_beq, beq_iff_eq, beq_eq_false_iff_ne, vals, Arg.val]
  refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
  by_cases hptr : a = b
  · subst hptr; rw [lkMDataMemAt_beq_det hNatC.2 hIntC ha hb] at hinv
    have hQ := hQ0 1#32 regs m1 hgeom hm1 (Or.inl (by rw [← hinv]; rfl))
    clear ih; exact ⟨fun _ => hQ, fun h => absurd rfl h⟩
  · refine ⟨fun h => absurd h hptr, fun _ => lkListEqPrefix_wp hptr ha hb ?_ ?_ ?_⟩
    · intro y ys h1 h2; subst h1 h2; simp only [lkMDataBeq] at hinv
      exact hQ0 0#32 regs m1 hgeom hm1 (Or.inl (by rw [← hinv]; rfl))
    · intro x xs h1 h2; subst h1 h2; simp only [lkMDataBeq] at hinv
      exact hQ0 0#32 regs m1 hgeom hm1 (Or.inl (by rw [← hinv]; rfl))
    · intro x xs y ys h1 h2; subst h1 h2
      rcases x with ⟨ka, va⟩; rcases y with ⟨kb, vb⟩
      rcases ha with ⟨_, _, hpa, tpa, _, _, hmA, hx, hxs⟩
      rcases hb with ⟨_, _, hpb, tpb, _, _, hmB, hy, hys⟩
      refine wpGet2 hGet (bv64_add_off0_l a) hmA hm1 (wpGet2 hGet (bv64_add_off0_l b) hmB hm1
        (wp_join_state0 (α := List RegionEntry) (fun regs' m' => SameRegionsGeom regs0 regs' ∧
          (MultiHeapInv rt regs' live0 ⋆ Eq mR) m' ∧ ka = kb ∧ va.beq vb = true) ?_ ?_))
      · rintro _Jm regs' m2 ⟨hgeom', hm2, hkeq, hveq⟩; subst hkeq
        have hinv' : lkMDataBeq xs ys = lkMDataBeq mda0 mdb0 := by
          simpa [lkMDataBeq, hveq] using hinv
        exact wpGet1 hGet (bv64_add_off1_l a) hmA hm2 (wpGet1 hGet (bv64_add_off1_l b) hmB hm2
          (ih (tpa, tpb, xs, ys, regs') m2 (by simp) ⟨hgeom', hxs, hys, hinv'⟩
            (by rw [sep_emp]; exact hm2)))
      · intro Jm hJm; clear ih
        by_cases hhptr : hpa = hpb
        · subst hhptr; obtain ⟨hkeq, hveq⟩ := lkMDataEntryMemAt_beq_det hNatC.2 hIntC hx hy
          have hJm' := hJm regs m1 ⟨hgeom, hm1, hkeq, hveq⟩; sym => fsteps; tactic => exact hJm'
        · rcases hx with ⟨_, _, _, _, _, hmX, hka, hva⟩
          rcases hy with ⟨_, _, _, _, _, hmY, hkb, hvb⟩
          sym => fsteps_nogrp; ftactic =>
            refine wpGet2 hGet (bv64_add_off0_l hpa) hmX hm1
              (wpGet2 hGet (bv64_add_off0_l hpb) hmY hm1 (wpNEq hNEq hm1 hNatC hka hkb ?_))
            by_cases hkeq : ka = kb
            · subst hkeq; simp only [beq_self_eq_true, ↓reduceIte]
              refine FC.Head.head_wp_cmp_eq rfl rfl (cmp_f rfl
                (wpGet1 hGet (bv64_add_off1_l hpa) hmX hm1
                  (wpGet1 hGet (bv64_add_off1_l hpb) hmY hm1 ?_)))
              apply wp_call_of_spec; apply hDvEq; dsimp only [vals, Arg.val, lkDataValueEqSpec]
              refine ⟨NatAt, IntAt, va, vb, regs, live0, mR, hm1, hNatC, hIntC, hva, hvb, ?_⟩
              rintro res regs' m2 hgeom' hm2 (rfl | rfl)
              · cases hveq : va.beq vb with
                | true =>
                  simp only [↓reduceIte]
                  exact FC.Head.head_wp_cmp_ne rfl rfl
                    (cmp_f rfl (hJm regs' m2 ⟨SameRegionsGeom.trans hgeom hgeom', hm2, rfl, hveq⟩))
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  simp only [lkMDataBeq, beq_self_eq_true, hveq, Bool.and_false,
                    Bool.false_and] at hinv
                  exact FC.Head.head_wp_cmp_ne rfl rfl (cmp_t rfl
                    (hQ0 0#32 regs' m2 (SameRegionsGeom.trans hgeom hgeom') hm2
                      (Or.inl (by rw [← hinv]; rfl))))
              · exact FC.Head.head_wp_cmp_ne rfl rfl (cmp_t rfl
                  (hQ0 2#32 regs' m2 (SameRegionsGeom.trans hgeom hgeom') hm2 (Or.inr rfl)))
            · rw [beq_false_of_ne hkeq, ite_eq_right (by decide)]
              simp only [lkMDataBeq, beq_false_of_ne hkeq, Bool.false_and] at hinv
              exact FC.Head.head_wp_cmp_eq rfl rfl
                (cmp_t rfl (hQ0 0#32 regs m1 hgeom hm1 (Or.inl (by rw [← hinv]; rfl))))

end

end LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq
