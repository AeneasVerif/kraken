/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
public import LeanQbe.T.Examples.LeanKernel.Core.Spec
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
public import LeanQbe.T.Examples.LeanKernel.Env.Decl
public import LeanQbe.T.Examples.LeanKernel.Env.Environment
public import LeanQbe.T.Examples.LeanKernel.Env.Spec
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import Kraken.Separation

/-!
# Two-Zone Determinism & FrameCalc WP Proofs for `Decl` & `Environment` (`Env/ProofsDecl.lean`)

Zero-`sorry`, `Γ`-parametric, `XPost := False`, `<= std3` proofs for `LK-2c`:
1. **Two-Zone (`H_heap ∪ H_persist`) Determinism & Monotonicity**:
   - `lkReducibilityHints_realizes_det`, `lkConstantVal_realizes_det`,
     `lkConstInfo_realizes_det`, `lkConstInfo_realizes_mono`, `lkDecl_realizes_det`.
2. **Core `LeanObj` Primitives** (`lk_box`, `lk_unbox`, `lk_is_scalar`, `lk_obj_tag`,
   `lk_alloc_ctor`, `lk_ctor_{get,set}`, `lk_ctor_{get,set}_uint{8,32,64}`, `lk_expr_data`).
3. **`ReducibilityHints`, `ConstantVal`, `*Val`, `ConstantInfo`, & `Declaration` WP Proofs**.
4. **`Environment` & List-Length WP Proofs** (`lk_list_length`, `lk_cinfo_num_lparams`,
   `lk_env_init`, `lk_env_len`, `lk_env_mark_quot_init`, `lk_env_is_quot_init`,
   `lk_env_trust_level`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Decl
open LeanQbe.T.Examples.LeanKernel.Env.Environment
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open scoped LeanQbe.T.FC

public section

/-! ## 1. Two-Zone (`H_heap ∪ H_persist`) Determinism & Monotonicity -/

private theorem scalarToBytes_i32_inj' {a b : BitVec 32}
    (h : scalarToBytes i32 a = scalarToBytes i32 b) : a = b := by
  have h1 := congrArg (scalarFromBytes i32) h
  rwa [scalarFromBytes_toBytes i32 rfl, scalarFromBytes_toBytes i32 rfl] at h1

private theorem lkTwoZoneCtor_mono {H H' : LkHeapMap} {P : LkPersistMap}
    (hm : LkHeapMono H H') {p : BitVec 64} {tag : Nat} {objs : List (BitVec 64)}
    {sc : List UInt8} (h : LkTwoZoneCtor H P p tag objs sc) :
    LkTwoZoneCtor H' P p tag objs sc := by
  rcases h with ⟨hp0, hns, ⟨e, he, ht, ho, hpay⟩ | hpo⟩
  · obtain ⟨e', he', ht', ho', hpay'⟩ := hm p e he
    exact ⟨hp0, hns, Or.inl ⟨e', he', (congrArg BitVec.toNat ht').trans ht,
      (congrArg BitVec.toNat ho').trans ho, hpay'.trans hpay⟩⟩
  · exact ⟨hp0, hns, Or.inr hpo⟩

private theorem lkListRealizes_det {α : Type} {H : LkHeapMap} {P : LkPersistMap}
    (hdisj : TwoZoneDisjoint H P) {R : α → BitVec 64 → Prop} :
    ∀ {xs ys : List α} {p : BitVec 64},
      LkListRealizes H P R xs p → LkListRealizes H P R ys p →
      (∀ a b q, R a q → R b q → a = b) → xs = ys
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, h1, ⟨_, _, hc, _, _⟩, _ => by
    subst h1; exact absurd hc.2.1 (by decide)
  | _ :: _, [], _, ⟨_, _, hc, _, _⟩, h2, _ => by
    subst h2; exact absurd hc.2.1 (by decide)
  | x :: xs, y :: ys, _, ⟨hx, tx, hc1, hrx, htx⟩, ⟨hy, ty, hc2, hry, hty⟩, hdet => by
    have ⟨_, hobjs, _⟩ := lkTwoZoneCtor_det hdisj hc1 hc2
    injection hobjs with hxy htl
    injection htl with htt
    subst hxy; subst htt
    rw [hdet x y hx hrx hry, lkListRealizes_det hdisj htx hty hdet]

private theorem lkListRealizes_mono {α : Type} {H H' : LkHeapMap} {P : LkPersistMap}
    (hm : LkHeapMono H H') {R R' : α → BitVec 64 → Prop}
    (hR : ∀ a p, R a p → R' a p) :
    ∀ {xs : List α} {p : BitVec 64},
      LkListRealizes H P R xs p → LkListRealizes H' P R' xs p
  | [], _, h => h
  | _ :: _, _, ⟨hp, tp, hc, ha, ht⟩ =>
    ⟨hp, tp, lkTwoZoneCtor_mono hm hc, hR _ _ ha, lkListRealizes_mono hm hR ht⟩

private theorem lkNatTwoZone_mono {H H' : LkHeapMap} {P : LkPersistMap}
    (hm : LkHeapMono H H') {p : BitVec 64} {n : Nat}
    (h : LkNatTwoZone H P p n) : LkNatTwoZone H' P p n := by
  rcases h with (⟨hle, rfl⟩ | ⟨hgt, e, ma, ms, md, ls, lc, he, ht, hp, hmd, hms, hl, hlast, hv⟩)
    | hpo
  · exact Or.inl (Or.inl ⟨hle, rfl⟩)
  · obtain ⟨e', he', ht', _, hp'⟩ := hm p e he
    exact Or.inl (Or.inr ⟨hgt, e', ma, ms, md, ls, lc, he', (congrArg BitVec.toNat ht').trans ht,
      hp'.trans hp, hmd, hms, hl, hlast, hv⟩)
  · exact Or.inr hpo

private theorem lkStringRealizes_mono {H H' : LkHeapMap} {P : LkPersistMap}
    (hm : LkHeapMono H H') {p : BitVec 64} {bs : List UInt8}
    (h : LkStringRealizes H P p bs) : LkStringRealizes H' P p bs := by
  rcases h with ⟨hp0, hns, hlen, ⟨e, sz, ac, ul, he, ht, hp, hsz⟩ | hpo⟩
  · obtain ⟨e', he', ht', _, hp'⟩ := hm p e he
    exact ⟨hp0, hns, hlen, Or.inl ⟨e', sz, ac, ul, he', (congrArg BitVec.toNat ht').trans ht,
      hp'.trans hp, hsz⟩⟩
  · exact ⟨hp0, hns, hlen, Or.inr hpo⟩

theorem lkName_realizes_mono {H H' : LkHeapMap} {P : LkPersistMap} (hm : LkHeapMono H H') :
    ∀ {n : LkName} {p : BitVec 64}, n.Realizes H P p → n.Realizes H' P p
  | .anonymous, _, h => h
  | .str _ _, _, ⟨pp, sp, hc, hp, hs⟩ =>
    ⟨pp, sp, lkTwoZoneCtor_mono hm hc, lkName_realizes_mono hm hp, lkStringRealizes_mono hm hs⟩
  | .num _ _, _, ⟨pp, np, hc, hp, hn⟩ =>
    ⟨pp, np, lkTwoZoneCtor_mono hm hc, lkName_realizes_mono hm hp, lkNatTwoZone_mono hm hn⟩

theorem lkReducibilityHints_realizes_det {H : LkHeapMap} {P : LkPersistMap}
    (hwf : TwoZoneWf H P) {h1 h2 : LkReducibilityHints} {p : BitVec 64}
    (r1 : h1.Realizes H P p) (r2 : h2.Realizes H P p) : h1 = h2 := by
  cases h1 <;> cases h2 <;> simp only [LkReducibilityHints.Realizes] at r1 r2
  · rfl
  · rw [r1] at r2; exact absurd r2 (by decide)
  · subst r1; exact absurd r2.2.1 (by decide)
  · rw [r1] at r2; exact absurd r2 (by decide)
  · rfl
  · subst r1; exact absurd r2.2.1 (by decide)
  · subst r2; exact absurd r1.2.1 (by decide)
  · subst r2; exact absurd r1.2.1 (by decide)
  · have ⟨_, _, hsc⟩ := lkTwoZoneCtor_det hwf.1 r1 r2
    have hsb := hsc (by simp [scalarToBytes_length])
    exact congrArg LkReducibilityHints.regularHint (scalarToBytes_i32_inj' hsb)

theorem lkReducibilityHints_realizes_mono {H H' : LkHeapMap} {P : LkPersistMap}
    (hm : LkHeapMono H H') {h : LkReducibilityHints} {p : BitVec 64}
    (r : h.Realizes H P p) : h.Realizes H' P p := by
  cases h with
  | opaqueHint | abbrevHint => exact r
  | regularHint _ => exact lkTwoZoneCtor_mono hm r

theorem lkConstantVal_realizes_det {H : LkHeapMap} {P : LkPersistMap} (hwf : TwoZoneWf H P)
    {c1 c2 : LkConstantVal} {p : BitVec 64}
    (r1 : c1.Realizes H P p) (r2 : c2.Realizes H P p) : c1 = c2 := by
  rcases c1 with ⟨n1, l1, t1⟩; rcases c2 with ⟨n2, l2, t2⟩
  rcases r1 with ⟨np1, lp1, tp1, hc1, hn1, hl1, ht1⟩
  rcases r2 with ⟨np2, lp2, tp2, hc2, hn2, hl2, ht2⟩
  have ⟨_, ho, _⟩ := lkTwoZoneCtor_det hwf.1 hc1 hc2
  injection ho with e1 o1; injection o1 with e2 o2; injection o2 with e3
  subst e1; subst e2; subst e3
  have h1 := lkName_realizes_det hwf hn1 hn2
  have h2 := lkListRealizes_det hwf.1 hl1 hl2 (fun _ _ _ a b => lkName_realizes_det hwf a b)
  have h3 := lkExpr_realizes_det hwf ht1 ht2
  rw [h1, h2, h3]

theorem lkConstantVal_realizes_mono {H H' : LkHeapMap} {P : LkPersistMap} (hm : LkHeapMono H H')
    {c : LkConstantVal} {p : BitVec 64} (r : c.Realizes H P p) : c.Realizes H' P p := by
  rcases c with ⟨nm, lps, ty⟩
  rcases r with ⟨np, lp, tp, hc, hn, hl, ht⟩
  exact ⟨np, lp, tp, lkTwoZoneCtor_mono hm hc, lkName_realizes_mono hm hn,
    lkListRealizes_mono hm (fun _ _ => lkName_realizes_mono hm) hl, lkExpr_realizes_mono hm ht⟩

private theorem bool_of_u8_eq {a b : Bool}
    (h : ([if a then (1 : UInt8) else 0] : List UInt8) = [if b then 1 else 0]) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

private theorem safety_of_u8_eq {a b : LkDefSafety}
    (h : ([a.toU8.toNat.toUInt8] : List UInt8) = [b.toU8.toNat.toUInt8]) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

private theorem quotKind_of_u8_eq {a b : LkQuotKind}
    (h : ([a.toU8.toNat.toUInt8] : List UInt8) = [b.toU8.toNat.toUInt8]) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

private theorem lkAxiomVal_realizes_det {H : LkHeapMap} {P : LkPersistMap} (hwf : TwoZoneWf H P)
    {a b : LkAxiomVal} {p : BitVec 64} (r1 : a.Realizes H P p) (r2 : b.Realizes H P p) :
    a = b := by
  rcases a with ⟨c1, u1⟩; rcases b with ⟨c2, u2⟩
  rcases r1 with ⟨p1, hc1, hr1⟩; rcases r2 with ⟨p2, hc2, hr2⟩
  have ⟨_, ho, hsc⟩ := lkTwoZoneCtor_det hwf.1 hc1 hc2
  injection ho with ep; subst ep
  rw [lkConstantVal_realizes_det hwf hr1 hr2, bool_of_u8_eq (hsc rfl)]

private theorem lkDefinitionVal_realizes_det {H : LkHeapMap} {P : LkPersistMap}
    (hwf : TwoZoneWf H P) {a b : LkDefinitionVal} {p : BitVec 64}
    (r1 : a.Realizes H P p) (r2 : b.Realizes H P p) : a = b := by
  rcases a with ⟨c1, v1, h1, s1, al1⟩; rcases b with ⟨c2, v2, h2, s2, al2⟩
  rcases r1 with ⟨cp1, vp1, hp1, ap1, hc1, hrc1, hrv1, hrh1, hra1⟩
  rcases r2 with ⟨cp2, vp2, hp2, ap2, hc2, hrc2, hrv2, hrh2, hra2⟩
  have ⟨_, ho, hsc⟩ := lkTwoZoneCtor_det hwf.1 hc1 hc2
  injection ho with e1 o1; injection o1 with e2 o2; injection o2 with e3 o3; injection o3 with e4
  subst e1; subst e2; subst e3; subst e4
  have hcv := lkConstantVal_realizes_det hwf hrc1 hrc2
  have hv := lkExpr_realizes_det hwf hrv1 hrv2
  have hh := lkReducibilityHints_realizes_det hwf hrh1 hrh2
  have hs := safety_of_u8_eq (hsc rfl)
  have hal := lkListRealizes_det hwf.1 hra1 hra2 (fun _ _ _ a b => lkName_realizes_det hwf a b)
  rw [hcv, hv, hh, hs, hal]

private theorem lkTheoremVal_realizes_det {H : LkHeapMap} {P : LkPersistMap} (hwf : TwoZoneWf H P)
    {a b : LkTheoremVal} {p : BitVec 64} (r1 : a.Realizes H P p) (r2 : b.Realizes H P p) :
    a = b := by
  rcases a with ⟨c1, v1, al1⟩; rcases b with ⟨c2, v2, al2⟩
  rcases r1 with ⟨cp1, vp1, ap1, hc1, hrc1, hrv1, hra1⟩
  rcases r2 with ⟨cp2, vp2, ap2, hc2, hrc2, hrv2, hra2⟩
  have ⟨_, ho, _⟩ := lkTwoZoneCtor_det hwf.1 hc1 hc2
  injection ho with e1 o1; injection o1 with e2 o2; injection o2 with e3
  subst e1; subst e2; subst e3
  have hcv := lkConstantVal_realizes_det hwf hrc1 hrc2
  have hv := lkExpr_realizes_det hwf hrv1 hrv2
  have hal := lkListRealizes_det hwf.1 hra1 hra2 (fun _ _ _ a b => lkName_realizes_det hwf a b)
  rw [hcv, hv, hal]

private theorem lkOpaqueVal_realizes_det {H : LkHeapMap} {P : LkPersistMap} (hwf : TwoZoneWf H P)
    {a b : LkOpaqueVal} {p : BitVec 64} (r1 : a.Realizes H P p) (r2 : b.Realizes H P p) :
    a = b := by
  rcases a with ⟨c1, v1, u1, al1⟩; rcases b with ⟨c2, v2, u2, al2⟩
  rcases r1 with ⟨cp1, vp1, ap1, hc1, hrc1, hrv1, hra1⟩
  rcases r2 with ⟨cp2, vp2, ap2, hc2, hrc2, hrv2, hra2⟩
  have ⟨_, ho, hsc⟩ := lkTwoZoneCtor_det hwf.1 hc1 hc2
  injection ho with e1 o1; injection o1 with e2 o2; injection o2 with e3
  subst e1; subst e2; subst e3
  have hcv := lkConstantVal_realizes_det hwf hrc1 hrc2
  have hv := lkExpr_realizes_det hwf hrv1 hrv2
  have hu := bool_of_u8_eq (hsc rfl)
  have hal := lkListRealizes_det hwf.1 hra1 hra2 (fun _ _ _ a b => lkName_realizes_det hwf a b)
  rw [hcv, hv, hu, hal]

private theorem lkQuotVal_realizes_det {H : LkHeapMap} {P : LkPersistMap} (hwf : TwoZoneWf H P)
    {a b : LkQuotVal} {p : BitVec 64} (r1 : a.Realizes H P p) (r2 : b.Realizes H P p) :
    a = b := by
  rcases a with ⟨c1, k1⟩; rcases b with ⟨c2, k2⟩
  rcases r1 with ⟨p1, hc1, hr1⟩; rcases r2 with ⟨p2, hc2, hr2⟩
  have ⟨_, ho, hsc⟩ := lkTwoZoneCtor_det hwf.1 hc1 hc2
  injection ho with ep; subst ep
  rw [lkConstantVal_realizes_det hwf hr1 hr2, quotKind_of_u8_eq (hsc rfl)]

private theorem lkInductiveVal_realizes_det {H : LkHeapMap} {P : LkPersistMap}
    (hwf : TwoZoneWf H P) {a b : LkInductiveVal} {p : BitVec 64}
    (r1 : a.Realizes H P p) (r2 : b.Realizes H P p) : a = b := by
  rcases a with ⟨c1, np1, ni1, al1, ct1, nn1, ir1, iu1, imp1, ik1, hp1, he1, hle1, if1⟩
  rcases b with ⟨c2, np2, ni2, al2, ct2, nn2, ir2, iu2, imp2, ik2, hp2, he2, hle2, if2⟩
  rcases r1 with ⟨hif1, cp1, npp1, nip1, ap1, ctp1, nnp1, hc1, h1, h2, h3, h4, h5, h6⟩
  rcases r2 with ⟨hif2, cp2, npp2, nip2, ap2, ctp2, nnp2, hc2, g1, g2, g3, g4, g5, g6⟩
  subst hif1; subst hif2
  have ⟨_, ho, hsc⟩ := lkTwoZoneCtor_det hwf.1 hc1 hc2
  injection ho with e1 o1; injection o1 with e2 o2; injection o2 with e3 o3
  injection o3 with e4 o4; injection o4 with e5 o5; injection o5 with e6
  subst e1; subst e2; subst e3; subst e4; subst e5; subst e6
  have hs := hsc rfl
  injection hs with sb1 sr1; injection sr1 with sb2 sr2; injection sr2 with sb3 sr3
  injection sr3 with sb4 sr4; injection sr4 with sb5 sr5; injection sr5 with sb6 sr6
  injection sr6 with sb7
  have hb1 : ir1 = ir2 := bool_of_u8_eq (congrArg (fun x => [x]) sb1)
  have hb2 : iu1 = iu2 := bool_of_u8_eq (congrArg (fun x => [x]) sb2)
  have hb3 : imp1 = imp2 := bool_of_u8_eq (congrArg (fun x => [x]) sb3)
  have hb4 : ik1 = ik2 := bool_of_u8_eq (congrArg (fun x => [x]) sb4)
  have hb5 : hp1 = hp2 := bool_of_u8_eq (congrArg (fun x => [x]) sb5)
  have hb6 : he1 = he2 := bool_of_u8_eq (congrArg (fun x => [x]) sb6)
  have hb7 : hle1 = hle2 := bool_of_u8_eq (congrArg (fun x => [x]) sb7)
  have hq1 := lkConstantVal_realizes_det hwf h1 g1
  have hq2 := lkNatTwoZone_det hwf h2 g2
  have hq3 := lkNatTwoZone_det hwf h3 g3
  have hq4 := lkListRealizes_det hwf.1 h4 g4 (fun _ _ _ a b => lkName_realizes_det hwf a b)
  have hq5 := lkListRealizes_det hwf.1 h5 g5 (fun _ _ _ a b => lkName_realizes_det hwf a b)
  have hq6 := lkNatTwoZone_det hwf h6 g6
  rw [hq1, hq2, hq3, hq4, hq5, hq6, hb1, hb2, hb3, hb4, hb5, hb6, hb7]

private theorem lkConstructorVal_realizes_det {H : LkHeapMap} {P : LkPersistMap}
    (hwf : TwoZoneWf H P) {a b : LkConstructorVal} {p : BitVec 64}
    (r1 : a.Realizes H P p) (r2 : b.Realizes H P p) : a = b := by
  rcases a with ⟨c1, i1, ci1, np1, nf1, iu1⟩; rcases b with ⟨c2, i2, ci2, np2, nf2, iu2⟩
  rcases r1 with ⟨cp1, ip1, cip1, npp1, nfp1, hc1, h1, h2, h3, h4, h5⟩
  rcases r2 with ⟨cp2, ip2, cip2, npp2, nfp2, hc2, g1, g2, g3, g4, g5⟩
  have ⟨_, ho, hsc⟩ := lkTwoZoneCtor_det hwf.1 hc1 hc2
  injection ho with e1 o1; injection o1 with e2 o2; injection o2 with e3 o3
  injection o3 with e4 o4; injection o4 with e5
  subst e1; subst e2; subst e3; subst e4; subst e5
  rw [lkConstantVal_realizes_det hwf h1 g1, lkName_realizes_det hwf h2 g2,
    lkNatTwoZone_det hwf h3 g3, lkNatTwoZone_det hwf h4 g4, lkNatTwoZone_det hwf h5 g5,
    bool_of_u8_eq (hsc rfl)]

private theorem lkRecursorRule_realizes_det {H : LkHeapMap} {P : LkPersistMap}
    (hwf : TwoZoneWf H P) {a b : LkRecursorRule} {p : BitVec 64}
    (r1 : a.Realizes H P p) (r2 : b.Realizes H P p) : a = b := by
  rcases a with ⟨c1, nf1, rh1⟩; rcases b with ⟨c2, nf2, rh2⟩
  rcases r1 with ⟨cp1, nfp1, rhp1, hc1, h1, h2, h3⟩
  rcases r2 with ⟨cp2, nfp2, rhp2, hc2, g1, g2, g3⟩
  have ⟨_, ho, _⟩ := lkTwoZoneCtor_det hwf.1 hc1 hc2
  injection ho with e1 o1; injection o1 with e2 o2; injection o2 with e3
  subst e1; subst e2; subst e3
  rw [lkName_realizes_det hwf h1 g1, lkNatTwoZone_det hwf h2 g2, lkExpr_realizes_det hwf h3 g3]

private theorem lkRecursorVal_realizes_det {H : LkHeapMap} {P : LkPersistMap}
    (hwf : TwoZoneWf H P) {a b : LkRecursorVal} {p : BitVec 64}
    (r1 : a.Realizes H P p) (r2 : b.Realizes H P p) : a = b := by
  rcases a with ⟨c1, al1, np1, ni1, nm1, nmin1, ru1, k1, iu1⟩
  rcases b with ⟨c2, al2, np2, ni2, nm2, nmin2, ru2, k2, iu2⟩
  rcases r1 with ⟨cp1, ap1, npp1, nip1, nmp1, nminp1, rp1, hc1, h1, h2, h3, h4, h5, h6, h7⟩
  rcases r2 with ⟨cp2, ap2, npp2, nip2, nmp2, nminp2, rp2, hc2, g1, g2, g3, g4, g5, g6, g7⟩
  have ⟨_, ho, hsc⟩ := lkTwoZoneCtor_det hwf.1 hc1 hc2
  injection ho with e1 o1; injection o1 with e2 o2; injection o2 with e3 o3
  injection o3 with e4 o4; injection o4 with e5 o5; injection o5 with e6 o6; injection o6 with e7
  subst e1; subst e2; subst e3; subst e4; subst e5; subst e6; subst e7
  have hs := hsc rfl
  injection hs with sb1 sr1; injection sr1 with sb2
  have hk : k1 = k2 := bool_of_u8_eq (congrArg (fun x => [x]) sb1)
  have hu : iu1 = iu2 := bool_of_u8_eq (congrArg (fun x => [x]) sb2)
  have hq1 := lkConstantVal_realizes_det hwf h1 g1
  have hq2 := lkListRealizes_det hwf.1 h2 g2 (fun _ _ _ a b => lkName_realizes_det hwf a b)
  have hq3 := lkNatTwoZone_det hwf h3 g3
  have hq4 := lkNatTwoZone_det hwf h4 g4
  have hq5 := lkNatTwoZone_det hwf h5 g5
  have hq6 := lkNatTwoZone_det hwf h6 g6
  have hq7 := lkListRealizes_det hwf.1 h7 g7
    (fun _ _ _ a b => lkRecursorRule_realizes_det hwf a b)
  rw [hq1, hq2, hq3, hq4, hq5, hq6, hq7, hk, hu]

theorem lkConstInfo_realizes_det {H : LkHeapMap} {P : LkPersistMap} (hwf : TwoZoneWf H P)
    {c1 c2 : LkConstInfo} {p : BitVec 64}
    (r1 : c1.Realizes H P p) (r2 : c2.Realizes H P p) : c1 = c2 := by
  cases c1 <;> cases c2 <;>
    rcases r1 with ⟨v1, hc1, hr1⟩ <;> rcases r2 with ⟨v2, hc2, hr2⟩ <;>
    have ⟨ht, ho, _⟩ := lkTwoZoneCtor_det hwf.1 hc1 hc2 <;>
    first
    | (exfalso; omega)
    | (injection ho with ev; subst ev; congr 1;
       first
       | exact lkAxiomVal_realizes_det hwf hr1 hr2
       | exact lkDefinitionVal_realizes_det hwf hr1 hr2
       | exact lkTheoremVal_realizes_det hwf hr1 hr2
       | exact lkOpaqueVal_realizes_det hwf hr1 hr2
       | exact lkQuotVal_realizes_det hwf hr1 hr2
       | exact lkInductiveVal_realizes_det hwf hr1 hr2
       | exact lkConstructorVal_realizes_det hwf hr1 hr2
       | exact lkRecursorVal_realizes_det hwf hr1 hr2)

theorem lkConstInfo_realizes_mono {H H' : LkHeapMap} {P : LkPersistMap} (hm : LkHeapMono H H')
    {ci : LkConstInfo} {p : BitVec 64} (r : ci.Realizes H P p) : ci.Realizes H' P p := by
  cases ci with
  | axInfo v =>
    rcases v with ⟨cv, iu⟩; rcases r with ⟨vp, hc, cp, hvc, hcv⟩
    exact ⟨vp, lkTwoZoneCtor_mono hm hc, cp, lkTwoZoneCtor_mono hm hvc,
      lkConstantVal_realizes_mono hm hcv⟩
  | defnInfo v =>
    rcases v with ⟨cv, val, hs, sf, al⟩
    rcases r with ⟨vp, hc, cp, valp, hp, ap, hvc, hcv, hval, hhs, hal⟩
    exact ⟨vp, lkTwoZoneCtor_mono hm hc, cp, valp, hp, ap, lkTwoZoneCtor_mono hm hvc,
      lkConstantVal_realizes_mono hm hcv, lkExpr_realizes_mono hm hval,
      lkReducibilityHints_realizes_mono hm hhs,
      lkListRealizes_mono hm (fun _ _ => lkName_realizes_mono hm) hal⟩
  | thmInfo v =>
    rcases v with ⟨cv, val, al⟩
    rcases r with ⟨vp, hc, cp, valp, ap, hvc, hcv, hval, hal⟩
    exact ⟨vp, lkTwoZoneCtor_mono hm hc, cp, valp, ap, lkTwoZoneCtor_mono hm hvc,
      lkConstantVal_realizes_mono hm hcv, lkExpr_realizes_mono hm hval,
      lkListRealizes_mono hm (fun _ _ => lkName_realizes_mono hm) hal⟩
  | opaqueInfo v =>
    rcases v with ⟨cv, val, iu, al⟩
    rcases r with ⟨vp, hc, cp, valp, ap, hvc, hcv, hval, hal⟩
    exact ⟨vp, lkTwoZoneCtor_mono hm hc, cp, valp, ap, lkTwoZoneCtor_mono hm hvc,
      lkConstantVal_realizes_mono hm hcv, lkExpr_realizes_mono hm hval,
      lkListRealizes_mono hm (fun _ _ => lkName_realizes_mono hm) hal⟩
  | quotInfo v =>
    rcases v with ⟨cv, k⟩; rcases r with ⟨vp, hc, cp, hvc, hcv⟩
    exact ⟨vp, lkTwoZoneCtor_mono hm hc, cp, lkTwoZoneCtor_mono hm hvc,
      lkConstantVal_realizes_mono hm hcv⟩
  | inductInfo v =>
    rcases v with ⟨cv, np, ni, al, ct, nn, ir, iu, imp, ik, hp, he, hle, ifl⟩
    rcases r with ⟨vp, hc, hifl, cp, npp, nip, ap, ctp, nnp, hvc, h1, h2, h3, h4, h5, h6⟩
    exact ⟨vp, lkTwoZoneCtor_mono hm hc, hifl, cp, npp, nip, ap, ctp, nnp,
      lkTwoZoneCtor_mono hm hvc, lkConstantVal_realizes_mono hm h1, lkNatTwoZone_mono hm h2,
      lkNatTwoZone_mono hm h3, lkListRealizes_mono hm (fun _ _ => lkName_realizes_mono hm) h4,
      lkListRealizes_mono hm (fun _ _ => lkName_realizes_mono hm) h5, lkNatTwoZone_mono hm h6⟩
  | ctorInfo v =>
    rcases v with ⟨cv, ind, ci, np, nf, iu⟩
    rcases r with ⟨vp, hc, cp, ip, cip, npp, nfp, hvc, h1, h2, h3, h4, h5⟩
    exact ⟨vp, lkTwoZoneCtor_mono hm hc, cp, ip, cip, npp, nfp, lkTwoZoneCtor_mono hm hvc,
      lkConstantVal_realizes_mono hm h1, lkName_realizes_mono hm h2,
      lkNatTwoZone_mono hm h3, lkNatTwoZone_mono hm h4, lkNatTwoZone_mono hm h5⟩
  | recInfo v =>
    rcases v with ⟨cv, al, np, ni, nm, nmin, ru, k, iu⟩
    rcases r with ⟨vp, hc, cp, ap, npp, nip, nmp, nminp, rp, hvc, h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨vp, lkTwoZoneCtor_mono hm hc, cp, ap, npp, nip, nmp, nminp, rp,
      lkTwoZoneCtor_mono hm hvc, lkConstantVal_realizes_mono hm h1,
      lkListRealizes_mono hm (fun _ _ => lkName_realizes_mono hm) h2,
      lkNatTwoZone_mono hm h3, lkNatTwoZone_mono hm h4,
      lkNatTwoZone_mono hm h5, lkNatTwoZone_mono hm h6,
      lkListRealizes_mono hm (fun r p hr => ?_) h7⟩
    rcases r with ⟨rc, rnf, rrhs⟩; rcases hr with ⟨rcp, rnfp, rrhsp, hrc, hr1, hr2, hr3⟩
    exact ⟨rcp, rnfp, rrhsp, lkTwoZoneCtor_mono hm hrc, lkName_realizes_mono hm hr1,
      lkNatTwoZone_mono hm hr2, lkExpr_realizes_mono hm hr3⟩

private theorem lkConstructor_realizes_det {H : LkHeapMap} {P : LkPersistMap}
    (hwf : TwoZoneWf H P) {a b : LkConstructor} {p : BitVec 64}
    (r1 : a.Realizes H P p) (r2 : b.Realizes H P p) : a = b := by
  rcases a with ⟨n1, t1⟩; rcases b with ⟨n2, t2⟩
  rcases r1 with ⟨np1, tp1, hc1, h1, h2⟩; rcases r2 with ⟨np2, tp2, hc2, g1, g2⟩
  have ⟨_, ho, _⟩ := lkTwoZoneCtor_det hwf.1 hc1 hc2
  injection ho with e1 o1; injection o1 with e2; subst e1; subst e2
  rw [lkName_realizes_det hwf h1 g1, lkExpr_realizes_det hwf h2 g2]

private theorem lkInductiveType_realizes_det {H : LkHeapMap} {P : LkPersistMap}
    (hwf : TwoZoneWf H P) {a b : LkInductiveType} {p : BitVec 64}
    (r1 : a.Realizes H P p) (r2 : b.Realizes H P p) : a = b := by
  rcases a with ⟨n1, t1, c1, imp1, ik1, hp1, he1, hle1⟩
  rcases b with ⟨n2, t2, c2, imp2, ik2, hp2, he2, hle2⟩
  rcases r1 with ⟨np1, tp1, cp1, hc1, h1, h2, h3⟩
  rcases r2 with ⟨np2, tp2, cp2, hc2, g1, g2, g3⟩
  have ⟨_, ho, hsc⟩ := lkTwoZoneCtor_det hwf.1 hc1 hc2
  injection ho with e1 o1; injection o1 with e2 o2; injection o2 with e3
  subst e1; subst e2; subst e3
  have hs := hsc rfl
  injection hs with sb1 sr1; injection sr1 with sb2 sr2; injection sr2 with sb3 sr3
  injection sr3 with sb4 sr4; injection sr4 with sb5
  have hb1 : imp1 = imp2 := bool_of_u8_eq (congrArg (fun x => [x]) sb1)
  have hb2 : ik1 = ik2 := bool_of_u8_eq (congrArg (fun x => [x]) sb2)
  have hb3 : hp1 = hp2 := bool_of_u8_eq (congrArg (fun x => [x]) sb3)
  have hb4 : he1 = he2 := bool_of_u8_eq (congrArg (fun x => [x]) sb4)
  have hb5 : hle1 = hle2 := bool_of_u8_eq (congrArg (fun x => [x]) sb5)
  have hq1 := lkName_realizes_det hwf h1 g1
  have hq2 := lkExpr_realizes_det hwf h2 g2
  have hq3 := lkListRealizes_det hwf.1 h3 g3 (fun _ _ _ a b => lkConstructor_realizes_det hwf a b)
  rw [hq1, hq2, hq3, hb1, hb2, hb3, hb4, hb5]

private theorem lkDecl_non_quot_not_scalar {H : LkHeapMap} {P : LkPersistMap} {d : LkDecl}
    {p : BitVec 64} (hd : d ≠ .quotDecl) (r : d.Realizes H P p) : isTaggedScalar p = false := by
  cases d with
  | axDecl _ | defnDecl _ | thmDecl _ | opaqueDecl _ | mutualDefnDecl _ =>
    rcases r with ⟨_, hc, _⟩; exact hc.2.1
  | quotDecl => exact absurd rfl hd
  | inductDecl _ _ _ _ =>
    rcases r with ⟨_, _, _, hc, _, _, _⟩; exact hc.2.1

theorem lkDecl_realizes_det {H : LkHeapMap} {P : LkPersistMap} (hwf : TwoZoneWf H P)
    {d1 d2 : LkDecl} {p : BitVec 64}
    (r1 : d1.Realizes H P p) (r2 : d2.Realizes H P p) : d1 = d2 := by
  by_cases hq1 : d1 = .quotDecl
  · subst hq1; dsimp only [LkDecl.Realizes] at r1; subst r1
    by_cases hq2 : d2 = .quotDecl
    · exact hq2.symm
    · exact absurd (lkDecl_non_quot_not_scalar hq2 r2) (by decide)
  · by_cases hq2 : d2 = .quotDecl
    · subst hq2; dsimp only [LkDecl.Realizes] at r2; subst r2
      exact absurd (lkDecl_non_quot_not_scalar hq1 r1) (by decide)
    · cases d1 with
      | quotDecl => exact absurd rfl hq1
      | inductDecl l1 n1 t1 u1 =>
        rcases r1 with ⟨lp1, np1, tp1, hc1, h1, h2, h3⟩
        cases d2 with
        | quotDecl => exact absurd rfl hq2
        | inductDecl l2 n2 t2 u2 =>
          rcases r2 with ⟨lp2, np2, tp2, hc2, g1, g2, g3⟩
          have ⟨_, ho, hsc⟩ := lkTwoZoneCtor_det hwf.1 hc1 hc2
          injection ho with e1 o1; injection o1 with e2 o2; injection o2 with e3
          subst e1; subst e2; subst e3
          have hl := lkListRealizes_det hwf.1 h1 g1 (fun _ _ _ a b => lkName_realizes_det hwf a b)
          have hn := lkNatTwoZone_det hwf h2 g2
          have ht := lkListRealizes_det hwf.1 h3 g3
            (fun _ _ _ a b => lkInductiveType_realizes_det hwf a b)
          have hu := bool_of_u8_eq (hsc rfl)
          rw [hl, hn, ht, hu]
        | axDecl _ | defnDecl _ | thmDecl _ | opaqueDecl _ | mutualDefnDecl _ =>
          rcases r2 with ⟨_, hc2, _⟩
          have ⟨ht, _, _⟩ := lkTwoZoneCtor_det hwf.1 hc1 hc2; exfalso; omega
      | axDecl v1 | defnDecl v1 | thmDecl v1 | opaqueDecl v1 | mutualDefnDecl v1 =>
        rcases r1 with ⟨p1, hc1, hr1⟩
        cases d2 with
        | quotDecl => exact absurd rfl hq2
        | inductDecl _ _ _ _ =>
          rcases r2 with ⟨_, _, _, hc2, _, _, _⟩
          have ⟨ht, _, _⟩ := lkTwoZoneCtor_det hwf.1 hc1 hc2; exfalso; omega
        | axDecl v2 | defnDecl v2 | thmDecl v2 | opaqueDecl v2 | mutualDefnDecl v2 =>
          rcases r2 with ⟨p2, hc2, hr2⟩
          have ⟨ht, ho, _⟩ := lkTwoZoneCtor_det hwf.1 hc1 hc2
          first
          | (exfalso; omega)
          | (injection ho with ep; subst ep; congr 1;
             first
             | exact lkAxiomVal_realizes_det hwf hr1 hr2
             | exact lkDefinitionVal_realizes_det hwf hr1 hr2
             | exact lkTheoremVal_realizes_det hwf hr1 hr2
             | exact lkOpaqueVal_realizes_det hwf hr1 hr2
             | exact lkListRealizes_det hwf.1 hr1 hr2
                 (fun _ _ _ a b => lkDefinitionVal_realizes_det hwf a b))

/-! ## 2. Self-Contained `LeanObj` Primitives WP Proofs (`14` functions) -/

private theorem bv64_and_mask8' (w : BitVec 64) :
    w &&& 255#64 = (w.setWidth 8).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (by omega : w.toNat % 2 ^ 8 < 2 ^ 64)]

private theorem leanObjHdr_other_eq (h : LeanObjHdr) :
    (h.toWord >>> (48 : Nat)) &&& 255#64 = h.other.setWidth 64 := by
  rw [bv64_and_mask8']
  exact congrArg (BitVec.setWidth 64) (congrArg LeanObjHdr.other (LeanObjHdr.fromWord_toWord h))

private theorem leanObjHdr_tag_eq (h : LeanObjHdr) :
    (h.toWord >>> (56 : Nat)) &&& 255#64 = h.tag.setWidth 64 := by
  rw [bv64_and_mask8']
  exact congrArg (BitVec.setWidth 64) (congrArg LeanObjHdr.tag (LeanObjHdr.fromWord_toWord h))

private theorem bv8_sw64_sw32 (x : BitVec 8) : (x.setWidth 64).setWidth 32 = x.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq; have := x.isLt; simp [BitVec.toNat_setWidth]

theorem bv8_sw32_eq_iff (a b : BitVec 8) : a.setWidth 32 = b.setWidth 32 ↔ a = b :=
  ⟨fun h => BitVec.eq_of_toNat_eq (by
    have ht := congrArg BitVec.toNat h; have ha := a.isLt; have hb := b.isLt
    simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 32)] at ht; exact ht),
   fun h => by subst h; rfl⟩

private theorem bv32_sw64_toNat (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  have := x.isLt; rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]

theorem isTaggedScalar_iff_and1_ne' (p : BitVec 64) :
    isTaggedScalar p = true ↔ (p &&& 1#64) ≠ 0#64 := by unfold isTaggedScalar; simp [bne_iff_ne]

theorem isTaggedScalar_false_iff_and1_eq' (p : BitVec 64) :
    isTaggedScalar p = false ↔ (p &&& 1#64) = 0#64 := by
  unfold isTaggedScalar; simp [bne_eq_false_iff_eq]

private theorem bv64_and1_eq_one_iff' (p : BitVec 64) :
    (p &&& 1#64) = 1#64 ↔ isTaggedScalar p = true := by
  have hmod : (p &&& 1#64).toNat = p.toNat % 2 := by
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]
  rw [isTaggedScalar_iff_and1_ne']
  refine ⟨fun h1 h0 => by rw [h1] at h0; exact absurd h0 (by decide), fun hne => ?_⟩
  apply BitVec.eq_of_toNat_eq
  have : (p &&& 1#64).toNat ≠ 0 := fun hz => hne (BitVec.eq_of_toNat_eq hz)
  change (p &&& 1#64).toNat = 1; omega

private theorem bv64_align8_eq' (x : BitVec 64) (hno : x.toNat + 7 < 2 ^ 64) :
    (x + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64 = BitVec.ofNat 64 (lkAlign8 x.toNat) := by
  have hadd : (x + 7#64).toNat = x.toNat + 7 := by
    rw [BitVec.toNat_add, show (7#64 : BitVec 64).toNat = 7 from rfl, Nat.mod_eq_of_lt hno]
  rw [show (0xFFFFFFFFFFFFFFF8#64 : BitVec 64) = ~~~7#64 from BitVec.eq_of_toNat_eq rfl]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
  simp only [hi, decide_true, Bool.true_and]
  by_cases h3 : i < 3
  · have h7 : Nat.testBit 7 i = true := by match i, h3 with | 0, _ | 1, _ | 2, _ => rfl
    have hdiv : (lkAlign8 x.toNat) / 2 ^ i % 2 = 0 := by
      unfold lkAlign8; match i, h3 with | 0, _ | 1, _ | 2, _ => omega
    rw [h7, Bool.not_true, Bool.and_false, Nat.testBit_eq_decide_div_mod_eq]; simp [hdiv]
  · have h7 : Nat.testBit 7 i = false := Nat.testBit_lt_two_pow <|
      Nat.lt_of_lt_of_le (by decide : 7 < 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [h7, Bool.not_false, Bool.and_true]
    change Nat.testBit (x + 7#64).toNat i = Nat.testBit (lkAlign8 x.toNat) i
    rw [hadd]; simp only [Nat.testBit_eq_decide_div_mod_eq, lkAlign8]; congr 1
    have hpow : 2 ^ i = 8 * 2 ^ (i - 3) := by
      conv => lhs; rw [show i = 3 + (i - 3) by omega]
      rw [Nat.pow_add]
    rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
      Nat.mul_div_cancel _ (by decide : 0 < 8)]

private theorem lkMkCtorHdr_toWord_eq' (tag numObjs scalarSz : BitVec 32)
    (htag : tag.toNat ≤ lkMaxCtorTag) (hno : numObjs.toNat ≤ lkMaxCtorNumObjs)
    (hsc : scalarSz.toNat ≤ lkMaxCtorScalarsSize) :
    let aligned := lkCtorAlignedSize numObjs.toNat scalarSz.toNat
    (1#64 ||| (BitVec.ofNat 64 aligned <<< (32 : Nat)) |||
      (numObjs.setWidth 64 <<< (48 : Nat)) ||| (tag.setWidth 64 <<< (56 : Nat))) =
      (lkMkCtorHdr tag.toNat numObjs.toNat scalarSz.toNat).toWord := by
  dsimp only; unfold lkMaxCtorTag at htag; unfold lkMaxCtorNumObjs at hno
  unfold lkMaxCtorScalarsSize at hsc
  have hal_lt : lkCtorAlignedSize numObjs.toNat scalarSz.toNat < 65536 := by
    unfold lkCtorAlignedSize lkCtorRawSize lkAlign8; omega
  have hcs : BitVec.ofNat 64 (lkCtorAlignedSize numObjs.toNat scalarSz.toNat) =
      (BitVec.ofNat 16 (lkCtorAlignedSize numObjs.toNat scalarSz.toNat)).setWidth 64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : lkCtorAlignedSize numObjs.toNat scalarSz.toNat < 2 ^ 16),
      Nat.mod_eq_of_lt (by omega : lkCtorAlignedSize numObjs.toNat scalarSz.toNat < 2 ^ 64)]
  have hw8 : ∀ x : BitVec 32, x.toNat < 256 →
      x.setWidth 64 = (BitVec.ofNat 8 x.toNat).setWidth 64 := fun x hx => by
    apply BitVec.eq_of_toNat_eq
    rw [bv32_sw64_toNat, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 8),
      Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 64)]
  unfold LeanObjHdr.toWord lkMkCtorHdr; dsimp only
  rw [ite_eq_left hal_lt, hcs, hw8 numObjs (by omega), hw8 tag (by omega),
    show (1#32 : BitVec 32).setWidth 64 = 1#64 from rfl]

private theorem region_split_at' {p : BitVec 64} {a b : Nat} (hle : a ≤ b) (hfit : b ≤ 2 ^ 64) :
    region p b = (region p a ⋆ region (p + BitVec.ofNat 64 a) (b - a)) :=
  (region_merge_eq (by omega : a + (b - a) = b) hfit).symm

private theorem addr_off_add' (p : BitVec 64) (a b : Nat) :
    p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem cell64_to_region8' {a v : BitVec 64} {m : Mem 64} (h : cell64 a v m) :
    region a 8 m := by simpa [Int.toBytes_length] using bytes_to_region h

private theorem list_take_set_rep {n i : Nat} {xs : List (BitVec 64)} {v : BitVec 64}
    (hlen : xs.length = n) (hilt : i < n) (htake : xs.take i = List.replicate i v) :
    (xs.set i v).take (i + 1) = List.replicate (i + 1) v := by
  apply List.ext_getElem
  · simp [List.length_take, hlen]; omega
  · intro k hk1 hk2; simp only [List.length_replicate] at hk2
    rw [List.getElem_take, List.getElem_replicate]
    by_cases hki : k = i
    · subst hki; rw [List.getElem_set_self]
    · rw [List.getElem_set_ne (Ne.symm hki)]
      have htk := congrArg (fun l => l[k]?) htake
      rw [List.getElem?_eq_getElem (by simp [List.length_take, hlen]; omega), List.getElem_take,
        List.getElem?_eq_getElem (by simp; omega), List.getElem_replicate, Option.some.injEq] at htk
      exact htk

private theorem region_to_hdr_arr64 {p : BitVec 64} {n cap : Nat} {F : Mem 64 → Prop}
    {m : Mem 64} (hle : 8 + n * 8 ≤ cap) (hfit : cap ≤ 2 ^ 64) (hm : (region p cap ⋆ F) m) :
    ∃ (w0 : BitVec 64) (xs0 : List (BitVec 64)), xs0.length = n ∧
      (cell64 p w0 ⋆ array64 (p + 8#64) xs0 ⋆
       region (p + BitVec.ofNat 64 (8 + n * 8)) (cap - (8 + n * 8)) ⋆ F) m := by
  have hsp : region p cap = (region p 8 ⋆ region (p + 8#64) (8 * n) ⋆
      region (p + BitVec.ofNat 64 (8 + n * 8)) (cap - (8 + n * 8))) := by
    rw [region_split_at' (a := 8) (by omega) hfit,
      region_split_at' (p := p + 8#64) (a := 8 * n) (by omega) (by omega),
      show p + 8#64 + BitVec.ofNat 64 (8 * n) = p + BitVec.ofNat 64 (8 + n * 8) by
        rw [addr_off_add']; congr 2; omega,
      show cap - 8 - 8 * n = cap - (8 + n * 8) by omega]; ac_rfl
  rw [hsp] at hm
  obtain ⟨w0, hm1⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx)
    (sep_cast hm (by ac_rfl) : (region p 8 ⋆ (region (p + 8#64) (8 * n) ⋆
      region (p + BitVec.ofNat 64 (8 + n * 8)) (cap - (8 + n * 8)) ⋆ F)) m))
  change (cell64 p w0 ⋆ (region (p + 8#64) (8 * n) ⋆
    region (p + BitVec.ofNat 64 (8 + n * 8)) (cap - (8 + n * 8)) ⋆ F)) m at hm1
  have hm2 := sep_mono (P' := fun m' => ∃ xs, xs.length = n ∧ array64 (p + 8#64) xs m')
    (fun _ hx => region_to_array64 n (by omega) hx)
    (sep_cast hm1 (by ac_rfl) : (region (p + 8#64) (8 * n) ⋆ (cell64 p w0 ⋆
      region (p + BitVec.ofNat 64 (8 + n * 8)) (cap - (8 + n * 8)) ⋆ F)) m)
  obtain ⟨xs0, hm3⟩ := sep_ex_l.mp hm2; obtain ⟨hxl, hm4⟩ := sep_pure_l.mp hm3
  exact ⟨w0, xs0, hxl, sep_cast hm4 (by ac_rfl)⟩

theorem env_lk_box_wp (Γ : Env) :
    ∀ xs m Q X, lkBoxSpec xs m Q X → Func.wp Γ lk_box.body xs m Q X := by
  dsimp [lk_box]; rintro ⟨n, ⟨⟩⟩ m Q X hQ; unfold Func.wp lk_box_body
  dsimp only [lkBoxSpec, lkBox] at hQ; sym => fsteps

theorem env_lk_unbox_wp (Γ : Env) :
    ∀ xs m Q X, lkUnboxSpec xs m Q X → Func.wp Γ lk_unbox.body xs m Q X := by
  dsimp [lk_unbox]; rintro ⟨o, ⟨⟩⟩ m Q X hQ; unfold Func.wp lk_unbox_body
  dsimp only [lkUnboxSpec, lkUnbox] at hQ; sym => fsteps

theorem env_lk_is_scalar_wp (Γ : Env) :
    ∀ xs m Q X, lkIsScalarSpec xs m Q X → Func.wp Γ lk_is_scalar.body xs m Q X := by
  dsimp [lk_is_scalar]; rintro ⟨o, ⟨⟩⟩ m Q X hQ; unfold Func.wp lk_is_scalar_body
  dsimp only [lkIsScalarSpec] at hQ
  by_cases hsc : isTaggedScalar o = true
  · have h1 := (bv64_and1_eq_one_iff' o).mpr hsc; rw [ite_eq_left hsc] at hQ; sym => fsteps
  · have hne1 : (o &&& 1#64) ≠ 1#64 := fun h1 => hsc ((bv64_and1_eq_one_iff' o).mp h1)
    rw [ite_eq_right hsc] at hQ; sym => fsteps

theorem env_lk_obj_tag_wp (Γ : Env) :
    ∀ xs m Q X, lkObjTagSpec xs m Q X → Func.wp Γ lk_obj_tag.body xs m Q X := by
  dsimp [lk_obj_tag]; rintro ⟨o, ⟨⟩⟩ m Q X hspec; unfold Func.wp lk_obj_tag_body
  dsimp only [lkObjTagSpec] at hspec
  by_cases hsc : isTaggedScalar o = true
  · have h1 := (bv64_and1_eq_one_iff' o).mpr hsc; rw [ite_eq_left hsc] at hspec
    unfold lkUnbox at hspec; sym => fsteps
  · have hne1 : (o &&& 1#64) ≠ 1#64 := fun h1 => hsc ((bv64_and1_eq_one_iff' o).mp h1)
    rw [ite_eq_right hsc] at hspec; rcases hspec with ⟨hdr, R, hm, hQ⟩
    change (cell64 o hdr.toWord ⋆ R) m at hm
    have htag : ((hdr.toWord >>> (56 : BitVec 64)) &&& (255 : BitVec 64)).setWidth 32 =
        hdr.tag.setWidth 32 := by
      change ((hdr.toWord >>> (56 : Nat)) &&& 255#64).setWidth 32 = _
      rw [leanObjHdr_tag_eq hdr, bv8_sw64_sw32]
    sym => fsteps; tactic => exact htag ▸ hQ

theorem env_lk_alloc_ctor_wp (Γ : Env) (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec) :
    ∀ xs m Q X, lkAllocCtorRegionSpec xs m Q X → Func.wp Γ lk_alloc_ctor.body xs m Q X :=
  LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj.lk_alloc_ctor_region_wp Γ hMalloc

theorem env_lk_ctor_get_wp (Γ : Env) :
    ∀ xs m Q X, lkCtorGetSpec xs m Q X → Func.wp Γ lk_ctor_get.body xs m Q X := by
  dsimp [lk_ctor_get]; rintro ⟨o, i, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_ctor_get_body; sym => fsteps

theorem env_lk_ctor_set_wp (Γ : Env) :
    ∀ xs m Q X, lkCtorSetSpec xs m Q X → Func.wp Γ lk_ctor_set.body xs m Q X := by
  dsimp [lk_ctor_set]; rintro ⟨o, i, v, ⟨⟩⟩ m Q X ⟨old, R, hm, hQ⟩
  unfold Func.wp lk_ctor_set_body; sym => fsteps; tactic => rename_i hm1; framecalc using hm1

theorem env_lk_ctor_get_uint8_wp (Γ : Env) :
    ∀ xs m Q X, lkCtorGetU8Spec xs m Q X → Func.wp Γ lk_ctor_get_uint8.body xs m Q X := by
  dsimp [lk_ctor_get_uint8]; rintro ⟨o, off, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_ctor_get_uint8_body; sym => fsteps

theorem env_lk_ctor_set_uint8_wp (Γ : Env) :
    ∀ xs m Q X, lkCtorSetU8Spec xs m Q X → Func.wp Γ lk_ctor_set_uint8.body xs m Q X := by
  dsimp [lk_ctor_set_uint8]; rintro ⟨o, off, v, ⟨⟩⟩ m Q X ⟨old, R, hm, hQ⟩
  unfold Func.wp lk_ctor_set_uint8_body
  have hmask : (v &&& 255#32).setWidth 8 = v.setWidth 8 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_and,
      show (255#32 : BitVec 32).toNat = 2 ^ 8 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
  sym => fsteps; tactic => rename_i hm1; rw [hmask] at hm1; framecalc using hm1

theorem env_lk_ctor_get_uint32_wp (Γ : Env) :
    ∀ xs m Q X, lkCtorGetU32Spec xs m Q X → Func.wp Γ lk_ctor_get_uint32.body xs m Q X := by
  dsimp [lk_ctor_get_uint32]; rintro ⟨o, off, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_ctor_get_uint32_body; sym => fsteps

theorem env_lk_ctor_set_uint32_wp (Γ : Env) :
    ∀ xs m Q X, lkCtorSetU32Spec xs m Q X → Func.wp Γ lk_ctor_set_uint32.body xs m Q X := by
  dsimp [lk_ctor_set_uint32]; rintro ⟨o, off, v, ⟨⟩⟩ m Q X ⟨old, R, hm, hQ⟩
  unfold Func.wp lk_ctor_set_uint32_body; sym => fsteps; tactic => rename_i hm1; framecalc using hm1

theorem env_lk_ctor_get_uint64_wp (Γ : Env) :
    ∀ xs m Q X, lkCtorGetU64Spec xs m Q X → Func.wp Γ lk_ctor_get_uint64.body xs m Q X := by
  dsimp [lk_ctor_get_uint64]; rintro ⟨o, off, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_ctor_get_uint64_body; sym => fsteps

theorem env_lk_ctor_set_uint64_wp (Γ : Env) :
    ∀ xs m Q X, lkCtorSetU64Spec xs m Q X → Func.wp Γ lk_ctor_set_uint64.body xs m Q X := by
  dsimp [lk_ctor_set_uint64]; rintro ⟨o, off, v, ⟨⟩⟩ m Q X ⟨old, R, hm, hQ⟩
  unfold Func.wp lk_ctor_set_uint64_body; sym => fsteps; tactic => rename_i hm1; framecalc using hm1

theorem env_lk_expr_data_wp (Γ : Env) :
    ∀ xs m Q X, lkExprDataSpec xs m Q X → Func.wp Γ lk_expr_data.body xs m Q X := by
  dsimp [lk_expr_data]; rintro ⟨o, ⟨⟩⟩ m Q X ⟨hdr, d, R, hm, hQ⟩
  unfold Func.wp lk_expr_data_body
  change (cell64 o hdr.toWord ⋆ cell64 (o + 8#64 + (hdr.other.setWidth 64 <<< 3)) d ⋆ R) m at hm
  have hoth := leanObjHdr_other_eq hdr
  sym => fsteps

/-! ## 3. `ReducibilityHints` WP Proofs (`9` functions) -/

theorem lk_rh_opaque_wp (Γ : Env) :
    ∀ xs m Q X, lkRhOpaqueSpec xs m Q X → Func.wp Γ lk_rh_opaque.body xs m Q X := by
  dsimp [lk_rh_opaque]; rintro ⟨⟩ m Q X hQ; dsimp only [lkRhOpaqueSpec] at hQ
  unfold Func.wp lk_rh_opaque_body; sym => fsteps

theorem lk_rh_abbrev_wp (Γ : Env) :
    ∀ xs m Q X, lkRhAbbrevSpec xs m Q X → Func.wp Γ lk_rh_abbrev.body xs m Q X := by
  dsimp [lk_rh_abbrev]; rintro ⟨⟩ m Q X hQ; dsimp only [lkRhAbbrevSpec] at hQ
  unfold Func.wp lk_rh_abbrev_body; sym => fsteps

theorem lk_rh_mk_regular_wp (Γ : Env)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSetU32 : Γ.Has "lk_ctor_set_uint32" lkCtorSetU32Spec) :
    ∀ xs m Q X, lkRhMkRegularSpec xs m Q X → Func.wp Γ lk_rh_mk_regular.body xs m Q X := by
  dsimp [lk_rh_mk_regular]; rintro ⟨rt, ht, ⟨⟩⟩ m Q X ⟨regs, live, rm, R, hm, hQ⟩
  unfold Func.wp lk_rh_mk_regular_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
      rw [ite_eq_right (by decide)]
      refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
      rcases hres with ⟨rfl, hoom, hm1⟩ |
        ⟨regs', cap, hgeom, hp_ne, hp_al, hns, h16, hcap_ac, _, _, hp_fit, hnone, hm1⟩
      · sym => fsteps; tactic => left; exact ⟨rfl, hoom, hm1⟩
      · have hsp : region (p + 8#64) (cap - 8) =
            (region (p + 8#64) 4 ⋆ region (p + 12#64) (cap - 12)) := by
          rw [region_split_at' (a := 4) (by omega) (by omega),
            show p + 8#64 + 4#64 = p + 12#64 by rw [BitVec.add_assoc]; rfl,
            show cap - 8 - 4 = cap - 12 by omega]
        change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ _ ⋆ _ ⋆ emp ⋆
          region (p + 8#64) (cap - 8) ⋆ R) m1 at hm1
        rw [sep_emp] at hm1
        rw [hsp] at hm1
        obtain ⟨old32, hm1c⟩ := sep_ex_l.mp (sep_mono
          (fun _ hx => region_to_cell_bits (b := 4) hx)
          (sep_cast hm1 (by ac_rfl) : (region (p + 8#64) 4 ⋆
            (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
             lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
             LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 2 0 4) ⋆
             region (p + 12#64) (cap - 12) ⋆ R)) m1))
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; apply hSetU32; dsimp only [vals, Arg.val, lkCtorSetU32Spec]
            have ha0 : p + 8#64 + (0 : BitVec 32).setWidth 64 = p + 8#64 := by simp
            refine ⟨old32, MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
              lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
              LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 2 0 4) ⋆
              region (p + 12#64) (cap - 12) ⋆ R,
              by rw [ha0]; exact hm1c, fun m2 hm2 => ?_⟩
            rw [ha0] at hm2
            sym =>
              fsteps
              tactic =>
                right
                exact ⟨regs', cap, hgeom, hp_ne, hp_al, hns, h16, hcap_ac, hnone,
                  sep_cast hm2 (by ac_rfl)⟩

theorem lk_rh_get_height_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGetU32 : Γ.Has "lk_ctor_get_uint32" lkCtorGetU32Spec) :
    ∀ xs m Q X, lkRhGetHeightSpec xs m Q X → Func.wp Γ lk_rh_get_height.body xs m Q X := by
  dsimp [lk_rh_get_height]; rintro ⟨h, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_rh_get_height_body; dsimp only [lkRhGetHeightSpec] at hspec
  by_cases hsc : isTaggedScalar h = true
  · rw [ite_eq_left hsc] at hspec
    have hand := (isTaggedScalar_iff_and1_ne' h).mp hsc
    sym => fsteps
  · rw [ite_eq_right hsc] at hspec
    have hns : isTaggedScalar h = false := Bool.eq_false_iff.mpr hsc
    have hand0 := (isTaggedScalar_false_iff_and1_eq' h).mp hns
    rcases hspec with ⟨hdr, R, hbranch⟩
    by_cases h2 : hdr.tag = 2#8
    · rw [ite_eq_left h2] at hbranch; rcases hbranch with ⟨ht, hm, hQ⟩
      have ht2 : hdr.tag.setWidth 32 = 2#32 := by rw [h2]; rfl
      have ha0 : h + 8#64 + (0 : BitVec 32).setWidth 64 = h + 8#64 := by simp
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
          rw [ite_eq_right hsc]
          refine ⟨hdr, cell (t := i32) (h + 8#64) ht ⋆ R, sep_cast hm (by ac_rfl), ?_⟩
          sym =>
            fsteps_nogrp
            ftactic =>
              apply wp_call_of_spec; apply hGetU32; dsimp only [vals, Arg.val, lkCtorGetU32Spec]
              refine ⟨ht, LeanObjHdr.bytesRep.atPtr h hdr ⋆ R, ?_, hQ⟩
              rw [ha0]; sep_ac hm
    · rw [ite_eq_right h2] at hbranch; rcases hbranch with ⟨hm, hQ⟩
      have htne : hdr.tag.setWidth 32 ≠ 2#32 := fun he => h2 ((bv8_sw32_eq_iff hdr.tag 2#8).mp he)
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
          rw [ite_eq_right hsc]; refine ⟨hdr, R, hm, ?_⟩; sym => fsteps

private theorem lk_obj_tag_spec_mono {o : BitVec 64} {m : Mem 64} {Q1 Q2 : Post [i32]}
    {X1 X2 : XPost} (h : lkObjTagSpec (o, ()) m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkObjTagSpec (o, ()) m Q2 X2 := by
  dsimp only [lkObjTagSpec] at h ⊢
  by_cases hsc : isTaggedScalar o = true
  · rw [ite_eq_left hsc] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right hsc] at h ⊢; rcases h with ⟨hdr, R, hm, hQ⟩; exact ⟨hdr, R, hm, himp _ _ hQ⟩

theorem lk_rh_is_opaque_wp (Γ : Env) (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) :
    ∀ xs m Q X, lkRhIsTagSpec 0#32 xs m Q X → Func.wp Γ lk_rh_is_opaque.body xs m Q X := by
  dsimp [lk_rh_is_opaque]; rintro ⟨h, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_rh_is_opaque_body; dsimp only [lkRhIsTagSpec] at hspec
  sym =>
    fsteps
    ftactic =>
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
      refine lk_obj_tag_spec_mono hspec fun ⟨t, ⟨⟩⟩ m' hQ => ?_
      by_cases ht : t = 0#32
      · subst ht; sym => fsteps
      · have hne : (t == 0#32) = false := beq_false_of_ne ht
        rw [hne] at hQ; sym => fsteps

theorem lk_rh_is_abbrev_wp (Γ : Env) (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) :
    ∀ xs m Q X, lkRhIsTagSpec 1#32 xs m Q X → Func.wp Γ lk_rh_is_abbrev.body xs m Q X := by
  dsimp [lk_rh_is_abbrev]; rintro ⟨h, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_rh_is_abbrev_body; dsimp only [lkRhIsTagSpec] at hspec
  sym =>
    fsteps
    ftactic =>
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
      refine lk_obj_tag_spec_mono hspec fun ⟨t, ⟨⟩⟩ m' hQ => ?_
      by_cases ht : t = 1#32
      · subst ht; sym => fsteps
      · have hne : (t == 1#32) = false := beq_false_of_ne ht
        rw [hne] at hQ; sym => fsteps

theorem lk_rh_is_regular_wp (Γ : Env) (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) :
    ∀ xs m Q X, lkRhIsTagSpec 2#32 xs m Q X → Func.wp Γ lk_rh_is_regular.body xs m Q X := by
  dsimp [lk_rh_is_regular]; rintro ⟨h, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_rh_is_regular_body; dsimp only [lkRhIsTagSpec] at hspec
  sym =>
    fsteps
    ftactic =>
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
      refine lk_obj_tag_spec_mono hspec fun ⟨t, ⟨⟩⟩ m' hQ => ?_
      by_cases ht : t = 2#32
      · subst ht; sym => fsteps
      · have hne : (t == 2#32) = false := beq_false_of_ne ht
        rw [hne] at hQ; sym => fsteps

private theorem lkRhValAt_tag {p : BitVec 64} {rh : LkReducibilityHints} {m : Mem 64}
    (h : lkRhValAt p rh m) {Q : Post [i32]} {X : XPost}
    (hQ : Q (match rh with | .opaqueHint => 0#32 | .abbrevHint => 1#32 | .regularHint _ => 2#32,
        ()) m) : lkObjTagSpec (p, ()) m Q X := by
  cases rh with
  | opaqueHint =>
    subst h; dsimp only [lkObjTagSpec]; rw [ite_eq_left (by decide)]; exact hQ
  | abbrevHint =>
    subst h; dsimp only [lkObjTagSpec]; rw [ite_eq_left (by decide)]; exact hQ
  | regularHint ht =>
    rcases h with ⟨hns, hdr, F, htag, hm⟩
    dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hns]; decide)]
    refine ⟨hdr, cell (t := i32) (p + 8#64) ht ⋆ F, sep_cast hm (by ac_rfl), ?_⟩
    rw [htag]; exact hQ

theorem lk_rh_compare_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGetH : Γ.Has "lk_rh_get_height" lkRhGetHeightSpec) :
    ∀ xs m Q X, lkRhCompareSpec xs m Q X → Func.wp Γ lk_rh_compare.body xs m Q X := by
  dsimp [lk_rh_compare]; rintro ⟨h1, h2, ⟨⟩⟩ m Q X ⟨rh1, rh2, hr1, hr2, hQ⟩
  unfold Func.wp lk_rh_compare_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
      refine lkRhValAt_tag hr1 ?_
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
          refine lkRhValAt_tag hr2 ?_
          cases rh1 with
          | opaqueHint =>
            cases rh2 with
            | opaqueHint | abbrevHint | regularHint _ =>
              dsimp only [LkReducibilityHints.ordCode, LkReducibilityHints.compare] at hQ
              sym => fsteps
          | abbrevHint =>
            cases rh2 with
            | opaqueHint | abbrevHint | regularHint _ =>
              dsimp only [LkReducibilityHints.ordCode, LkReducibilityHints.compare] at hQ
              sym => fsteps
          | regularHint a =>
            cases rh2 with
            | opaqueHint | abbrevHint =>
              dsimp only [LkReducibilityHints.ordCode, LkReducibilityHints.compare] at hQ
              sym => fsteps
            | regularHint b =>
              rcases hr1 with ⟨hns1, hdr1, F1, htag1, hm1⟩
              rcases hr2 with ⟨hns2, hdr2, F2, htag2, hm2⟩
              sym =>
                fsteps_nogrp
                ftactic =>
                  apply wp_call_of_spec; apply hGetH
                  dsimp only [vals, Arg.val, lkRhGetHeightSpec]
                  rw [ite_eq_right (by rw [hns1]; decide)]
                  refine ⟨hdr1, F1, ?_⟩
                  rw [ite_eq_left htag1]; refine ⟨a, hm1, ?_⟩
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      apply wp_call_of_spec; apply hGetH
                      dsimp only [vals, Arg.val, lkRhGetHeightSpec]
                      rw [ite_eq_right (by rw [hns2]; decide)]
                      refine ⟨hdr2, F2, ?_⟩
                      rw [ite_eq_left htag2]; refine ⟨b, hm2, ?_⟩
                      dsimp only [LkReducibilityHints.ordCode, LkReducibilityHints.compare] at hQ
                      by_cases hab : a = b
                      · subst hab; simp only [↓reduceIte] at hQ; sym => fsteps
                      · have hne : a.toNat ≠ b.toNat := fun he => hab (BitVec.eq_of_toNat_eq he)
                        rw [ite_eq_right hne] at hQ
                        by_cases hgt : b.toNat < a.toNat
                        · rw [ite_eq_left hgt] at hQ; sym => fsteps
                        · rw [ite_eq_right hgt] at hQ; sym => fsteps

theorem lk_rh_lt_wp (Γ : Env) (hCmp : Γ.Has "lk_rh_compare" lkRhCompareSpec) :
    ∀ xs m Q X, lkRhLtSpec xs m Q X → Func.wp Γ lk_rh_lt.body xs m Q X := by
  dsimp [lk_rh_lt]; rintro ⟨h1, h2, ⟨⟩⟩ m Q X ⟨rh1, rh2, hr1, hr2, hQ⟩
  unfold Func.wp lk_rh_lt_body
  sym =>
    fsteps
    ftactic =>
      apply wp_call_of_spec; apply hCmp; dsimp only [vals, Arg.val, lkRhCompareSpec]
      refine ⟨rh1, rh2, hr1, hr2, ?_⟩
      unfold LkReducibilityHints.ordCode; unfold LkReducibilityHints.lt at hQ
      cases h : rh1.compare rh2 <;> simp only [h] at hQ ⊢ <;> (sym => fsteps)

/-! ## 4. `ConstantVal`, `*Val`, `ConstantInfo`, & `Declaration` Accessor WP Proofs -/

private theorem bv_add_assoc_eq (o a b c : BitVec 64) (h : a + b = c) :
    o + a + b = o + c := by rw [BitVec.add_assoc, h]

theorem lk_cval_name_wp (Γ : Env) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkFieldGetSpec 0 xs m Q X → Func.wp Γ lk_cval_name.body xs m Q X := by
  dsimp [lk_cval_name]; rintro ⟨o, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_cval_name_body; sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
    exact ⟨v, R, by simpa [bv_add_assoc_eq o 8#64 0#64 8#64 rfl] using hm, hQ⟩

theorem lk_cval_lparams_wp (Γ : Env) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkFieldGetSpec 1 xs m Q X → Func.wp Γ lk_cval_lparams.body xs m Q X := by
  dsimp [lk_cval_lparams]; rintro ⟨o, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_cval_lparams_body; sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
    exact ⟨v, R, by simpa [bv_add_assoc_eq o 8#64 8#64 16#64 rfl] using hm, hQ⟩

theorem lk_cval_type_wp (Γ : Env) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkFieldGetSpec 2 xs m Q X → Func.wp Γ lk_cval_type.body xs m Q X := by
  dsimp [lk_cval_type]; rintro ⟨o, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_cval_type_body; sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
    exact ⟨v, R, by simpa [bv_add_assoc_eq o 8#64 16#64 24#64 rfl] using hm, hQ⟩

theorem lk_defn_val_value_wp (Γ : Env) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkFieldGetSpec 1 xs m Q X → Func.wp Γ lk_defn_val_value.body xs m Q X := by
  dsimp [lk_defn_val_value]; rintro ⟨o, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_defn_val_value_body; sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
    exact ⟨v, R, by simpa [bv_add_assoc_eq o 8#64 8#64 16#64 rfl] using hm, hQ⟩

theorem lk_defn_val_hints_wp (Γ : Env) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkFieldGetSpec 2 xs m Q X → Func.wp Γ lk_defn_val_hints.body xs m Q X := by
  dsimp [lk_defn_val_hints]; rintro ⟨o, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_defn_val_hints_body; sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
    exact ⟨v, R, by simpa [bv_add_assoc_eq o 8#64 16#64 24#64 rfl] using hm, hQ⟩

theorem lk_defn_val_safety_wp (Γ : Env) (hGetU8 : Γ.Has "lk_ctor_get_uint8" lkCtorGetU8Spec) :
    ∀ xs m Q X, lkScalarU8GetSpec 32 xs m Q X → Func.wp Γ lk_defn_val_safety.body xs m Q X := by
  dsimp [lk_defn_val_safety]; rintro ⟨o, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_defn_val_safety_body; sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGetU8; dsimp only [vals, Arg.val, lkCtorGetU8Spec]
    exact ⟨v, R, by simpa [bv_add_assoc_eq o 8#64 32#64 40#64 rfl] using hm, hQ⟩

theorem lk_thm_val_value_wp (Γ : Env) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkFieldGetSpec 1 xs m Q X → Func.wp Γ lk_thm_val_value.body xs m Q X := by
  dsimp [lk_thm_val_value]; rintro ⟨o, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_thm_val_value_body; sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
    exact ⟨v, R, by simpa [bv_add_assoc_eq o 8#64 8#64 16#64 rfl] using hm, hQ⟩

theorem lk_opaque_val_value_wp (Γ : Env) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkFieldGetSpec 1 xs m Q X → Func.wp Γ lk_opaque_val_value.body xs m Q X := by
  dsimp [lk_opaque_val_value]; rintro ⟨o, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_opaque_val_value_body; sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
    exact ⟨v, R, by simpa [bv_add_assoc_eq o 8#64 8#64 16#64 rfl] using hm, hQ⟩

theorem lk_ax_val_is_unsafe_wp (Γ : Env) (hGetU8 : Γ.Has "lk_ctor_get_uint8" lkCtorGetU8Spec) :
    ∀ xs m Q X, lkScalarU8GetSpec 8 xs m Q X → Func.wp Γ lk_ax_val_is_unsafe.body xs m Q X := by
  dsimp [lk_ax_val_is_unsafe]; rintro ⟨o, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_ax_val_is_unsafe_body; sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGetU8; dsimp only [vals, Arg.val, lkCtorGetU8Spec]
    exact ⟨v, R, by simpa [bv_add_assoc_eq o 8#64 8#64 16#64 rfl] using hm, hQ⟩

theorem lk_quot_val_kind_wp (Γ : Env) (hGetU8 : Γ.Has "lk_ctor_get_uint8" lkCtorGetU8Spec) :
    ∀ xs m Q X, lkScalarU8GetSpec 8 xs m Q X → Func.wp Γ lk_quot_val_kind.body xs m Q X := by
  dsimp [lk_quot_val_kind]; rintro ⟨o, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_quot_val_kind_body; sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGetU8; dsimp only [vals, Arg.val, lkCtorGetU8Spec]
    exact ⟨v, R, by simpa [bv_add_assoc_eq o 8#64 8#64 16#64 rfl] using hm, hQ⟩

theorem lk_ctor_val_nparams_wp (Γ : Env) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkFieldGetSpec 3 xs m Q X → Func.wp Γ lk_ctor_val_nparams.body xs m Q X := by
  dsimp [lk_ctor_val_nparams]; rintro ⟨o, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_ctor_val_nparams_body; sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
    exact ⟨v, R, by simpa [bv_add_assoc_eq o 8#64 24#64 32#64 rfl] using hm, hQ⟩

theorem lk_ctor_val_nfields_wp (Γ : Env) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkFieldGetSpec 4 xs m Q X → Func.wp Γ lk_ctor_val_nfields.body xs m Q X := by
  dsimp [lk_ctor_val_nfields]; rintro ⟨o, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_ctor_val_nfields_body; sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
    exact ⟨v, R, by simpa [bv_add_assoc_eq o 8#64 32#64 40#64 rfl] using hm, hQ⟩

theorem lk_cinfo_kind_wp (Γ : Env) (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) :
    ∀ xs m Q X, lkCinfoKindSpec xs m Q X → Func.wp Γ lk_cinfo_kind.body xs m Q X := by
  dsimp [lk_cinfo_kind]; rintro ⟨ci, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_cinfo_kind_body; sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hTag; exact hspec

theorem lk_cinfo_val_wp (Γ : Env) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkCinfoValSpec xs m Q X → Func.wp Γ lk_cinfo_val.body xs m Q X := by
  dsimp [lk_cinfo_val]; rintro ⟨ci, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_cinfo_val_body; sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
    exact ⟨v, R, by simpa [bv_add_assoc_eq ci 8#64 0#64 8#64 rfl] using hm, hQ⟩

theorem lk_cinfo_to_cval_wp (Γ : Env) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkCinfoToCValSpec xs m Q X → Func.wp Γ lk_cinfo_to_cval.body xs m Q X := by
  dsimp [lk_cinfo_to_cval]; rintro ⟨ci, ⟨⟩⟩ m Q X ⟨vp, cv, R1, R2, h1, h2, hQ⟩
  unfold Func.wp lk_cinfo_to_cval_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
      refine ⟨vp, R1, by simpa [bv_add_assoc_eq ci 8#64 0#64 8#64 rfl] using h1, ?_⟩
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
          exact ⟨cv, R2, by simpa [bv_add_assoc_eq vp 8#64 0#64 8#64 rfl] using h2, hQ⟩

theorem lk_cinfo_name_wp (Γ : Env)
    (hToCV : Γ.Has "lk_cinfo_to_cval" lkCinfoToCValSpec)
    (hCVName : Γ.Has "lk_cval_name" (lkFieldGetSpec 0)) :
    ∀ xs m Q X, lkCinfoCValFieldSpec 0 xs m Q X → Func.wp Γ lk_cinfo_name.body xs m Q X := by
  dsimp [lk_cinfo_name]; rintro ⟨ci, ⟨⟩⟩ m Q X ⟨vp, cv, v, R1, R2, R3, h1, h2, h3, hQ⟩
  unfold Func.wp lk_cinfo_name_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hToCV; dsimp only [vals, Arg.val, lkCinfoToCValSpec]
      refine ⟨vp, cv, R1, R2, h1, h2, ?_⟩
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hCVName; dsimp only [vals, Arg.val, lkFieldGetSpec]
          exact ⟨v, R3, h3, hQ⟩

theorem lk_cinfo_lparams_wp (Γ : Env)
    (hToCV : Γ.Has "lk_cinfo_to_cval" lkCinfoToCValSpec)
    (hCVLp : Γ.Has "lk_cval_lparams" (lkFieldGetSpec 1)) :
    ∀ xs m Q X, lkCinfoCValFieldSpec 1 xs m Q X → Func.wp Γ lk_cinfo_lparams.body xs m Q X := by
  dsimp [lk_cinfo_lparams]; rintro ⟨ci, ⟨⟩⟩ m Q X ⟨vp, cv, v, R1, R2, R3, h1, h2, h3, hQ⟩
  unfold Func.wp lk_cinfo_lparams_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hToCV; dsimp only [vals, Arg.val, lkCinfoToCValSpec]
      refine ⟨vp, cv, R1, R2, h1, h2, ?_⟩
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hCVLp; dsimp only [vals, Arg.val, lkFieldGetSpec]
          exact ⟨v, R3, h3, hQ⟩

theorem lk_cinfo_type_wp (Γ : Env)
    (hToCV : Γ.Has "lk_cinfo_to_cval" lkCinfoToCValSpec)
    (hCVTy : Γ.Has "lk_cval_type" (lkFieldGetSpec 2)) :
    ∀ xs m Q X, lkCinfoCValFieldSpec 2 xs m Q X → Func.wp Γ lk_cinfo_type.body xs m Q X := by
  dsimp [lk_cinfo_type]; rintro ⟨ci, ⟨⟩⟩ m Q X ⟨vp, cv, v, R1, R2, R3, h1, h2, h3, hQ⟩
  unfold Func.wp lk_cinfo_type_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hToCV; dsimp only [vals, Arg.val, lkCinfoToCValSpec]
      refine ⟨vp, cv, R1, R2, h1, h2, ?_⟩
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hCVTy; dsimp only [vals, Arg.val, lkFieldGetSpec]
          exact ⟨v, R3, h3, hQ⟩

theorem lk_list_length_wp (Γ : Env) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkListLengthSpec xs m Q X → Func.wp Γ lk_list_length.body xs m Q X := by
  dsimp [lk_list_length]; rintro ⟨xs0, ⟨⟩⟩ m Q X ⟨n0, hch0, hQ⟩
  unfold Func.wp lk_list_length_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × Nat)
        (fun s => (s.1, s.2.1, ())) (fun s => s.2.2)
        (fun s => s.2.1 + BitVec.ofNat 64 s.2.2 = BitVec.ofNat 64 n0 ∧
          lkListChainAt s.2.2 s.1 m)
        (fun _ => Eq m) emp
        (fun _L hL => hL (xs0, 0#64, n0) m ⟨by simp, hch0⟩ (by rw [sep_emp]))
        fun _L ⟨cur, acc, rem⟩ m' ⟨hsum, hch⟩ hm' ih => ?_
      rw [sep_emp] at hm'; subst hm'
      dsimp only [Blocks.get] at hsum hch ⊢
      cases rem with
      | zero =>
        have hand := (isTaggedScalar_iff_and1_ne' cur).mp hch
        have hacc : acc = BitVec.ofNat 64 n0 := by simpa using hsum
        subst hacc; sym => fsteps
      | succ k =>
        rcases hch with ⟨hns, tl, R, hcell, hchtl⟩
        have hand0 := (isTaggedScalar_false_iff_and1_eq' cur).mp hns
        have hsum' : (acc + 1#64) + BitVec.ofNat 64 k = BitVec.ofNat 64 n0 := by
          rw [BitVec.add_assoc, show (1#64 : BitVec 64) + BitVec.ofNat 64 k =
            BitVec.ofNat 64 (k + 1) by
            rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add,
              Nat.add_comm]]
          exact hsum
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
            refine ⟨tl, R, by simpa [bv_add_assoc_eq cur 8#64 8#64 16#64 rfl] using hcell, ?_⟩
            exact ih (tl, acc + 1#64, k) m (by dsimp only; omega)
              ⟨hsum', hchtl⟩ (by rw [sep_emp])

theorem lk_cinfo_num_lparams_wp (Γ : Env)
    (hLps : Γ.Has "lk_cinfo_lparams" (lkCinfoCValFieldSpec 1))
    (hLen : Γ.Has "lk_list_length" lkListLengthSpec) :
    ∀ xs m Q X, lkCinfoNumLParamsSpec xs m Q X → Func.wp Γ lk_cinfo_num_lparams.body xs m Q X := by
  dsimp [lk_cinfo_num_lparams]
  rintro ⟨ci, ⟨⟩⟩ m Q X ⟨vp, cv, lp, n, R1, R2, R3, h1, h2, h3, hch, hQ⟩
  unfold Func.wp lk_cinfo_num_lparams_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hLps; dsimp only [vals, Arg.val, lkCinfoCValFieldSpec]
      refine ⟨vp, cv, lp, R1, R2, R3, h1, h2, h3, ?_⟩
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hLen; dsimp only [vals, Arg.val, lkListLengthSpec]
          exact ⟨n, hch, hQ⟩

theorem lk_cinfo_has_value_wp (Γ : Env) (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) :
    ∀ xs m Q X, lkCinfoHasValueSpec xs m Q X → Func.wp Γ lk_cinfo_has_value.body xs m Q X := by
  dsimp [lk_cinfo_has_value]; rintro ⟨ci, ao, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_cinfo_has_value_body; dsimp only [lkCinfoHasValueSpec] at hspec
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
      refine lk_obj_tag_spec_mono hspec fun ⟨k, ⟨⟩⟩ m' hQ => ?_
      by_cases h1 : k = 1#32
      · subst h1; simp only [↓reduceIte] at hQ; sym => fsteps
      · rw [ite_eq_right h1] at hQ
        by_cases h2 : k = 2#32
        · subst h2; simp only [true_or, ↓reduceIte] at hQ
          by_cases hao : ao = 0#32
          · subst hao; simp only [not_true_eq_false, ↓reduceIte] at hQ; sym => fsteps
          · rw [ite_eq_left hao] at hQ; sym => fsteps
        · by_cases h3 : k = 3#32
          · subst h3; simp only [or_true, ↓reduceIte] at hQ
            by_cases hao : ao = 0#32
            · subst hao; simp only [not_true_eq_false, ↓reduceIte] at hQ; sym => fsteps
            · rw [ite_eq_left hao] at hQ; sym => fsteps
          · have hn23 : ¬ (k = 2#32 ∨ k = 3#32) := fun h => h.elim h2 h3
            rw [ite_eq_right hn23] at hQ; sym => fsteps

theorem lk_cinfo_value_or_null_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hDefV : Γ.Has "lk_defn_val_value" (lkFieldGetSpec 1))
    (hThmV : Γ.Has "lk_thm_val_value" (lkFieldGetSpec 1))
    (hOpqV : Γ.Has "lk_opaque_val_value" (lkFieldGetSpec 1)) :
    ∀ xs m Q X, lkCinfoValueOrNullSpec xs m Q X →
      Func.wp Γ lk_cinfo_value_or_null.body xs m Q X := by
  dsimp [lk_cinfo_value_or_null]; rintro ⟨ci, ao, ⟨⟩⟩ m Q X ⟨hns, hdr, R, hm, hbr⟩
  unfold Func.wp lk_cinfo_value_or_null_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
      rw [ite_eq_right (by rw [hns]; decide)]
      refine ⟨hdr, R, hm, ?_⟩
      by_cases h1 : hdr.tag = 1#8
      · rw [ite_eq_left (Or.inl h1)] at hbr; rcases hbr with ⟨vp, val, R1, R2, hc1, hc2, hQ⟩
        have ht1 : hdr.tag.setWidth 32 = 1#32 := by rw [h1]; rfl
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
            refine ⟨vp, R1, by simpa [bv_add_assoc_eq ci 8#64 0#64 8#64 rfl] using hc1, ?_⟩
            sym =>
              fsteps_nogrp
              ftactic =>
                apply wp_call_of_spec; apply hDefV; dsimp only [vals, Arg.val, lkFieldGetSpec]
                exact ⟨val, R2, hc2, hQ⟩
      · have htne1 : hdr.tag.setWidth 32 ≠ 1#32 := fun he => h1 ((bv8_sw32_eq_iff _ _).mp he)
        by_cases h2 : hdr.tag = 2#8
        · have ht2 : hdr.tag.setWidth 32 = 2#32 := by rw [h2]; rfl
          by_cases hao : ao = 0#32
          · subst hao
            have hcond : ¬ (hdr.tag = 1#8 ∨ (0#32 ≠ 0#32 ∧ (hdr.tag = 2#8 ∨ hdr.tag = 3#8))) := by
              simp [h1]
            rw [ite_eq_right hcond] at hbr; sym => fsteps
          · rw [ite_eq_left (Or.inr ⟨hao, Or.inl h2⟩)] at hbr
            rcases hbr with ⟨vp, val, R1, R2, hc1, hc2, hQ⟩
            sym =>
              fsteps
              ftactic =>
                apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
                refine ⟨vp, R1, by simpa [bv_add_assoc_eq ci 8#64 0#64 8#64 rfl] using hc1, ?_⟩
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    apply wp_call_of_spec; apply hThmV; dsimp only [vals, Arg.val, lkFieldGetSpec]
                    exact ⟨val, R2, hc2, hQ⟩
        · have htne2 : hdr.tag.setWidth 32 ≠ 2#32 := fun he => h2 ((bv8_sw32_eq_iff _ _).mp he)
          by_cases h3 : hdr.tag = 3#8
          · have ht3 : hdr.tag.setWidth 32 = 3#32 := by rw [h3]; rfl
            by_cases hao : ao = 0#32
            · subst hao
              have hcond : ¬ (hdr.tag = 1#8 ∨ (0#32 ≠ 0#32 ∧ (hdr.tag = 2#8 ∨ hdr.tag = 3#8))) := by
                simp [h1]
              rw [ite_eq_right hcond] at hbr; sym => fsteps
            · rw [ite_eq_left (Or.inr ⟨hao, Or.inr h3⟩)] at hbr
              rcases hbr with ⟨vp, val, R1, R2, hc1, hc2, hQ⟩
              sym =>
                fsteps
                ftactic =>
                  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
                  refine ⟨vp, R1, by simpa [bv_add_assoc_eq ci 8#64 0#64 8#64 rfl] using hc1, ?_⟩
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      apply wp_call_of_spec; apply hOpqV; dsimp only [vals, Arg.val, lkFieldGetSpec]
                      exact ⟨val, R2, hc2, hQ⟩
          · have htne3 : hdr.tag.setWidth 32 ≠ 3#32 := fun he => h3 ((bv8_sw32_eq_iff _ _).mp he)
            have hcond : ¬ (hdr.tag = 1#8 ∨ (ao ≠ 0#32 ∧ (hdr.tag = 2#8 ∨ hdr.tag = 3#8))) := by
              simp [h1, h2, h3]
            rw [ite_eq_right hcond] at hbr; sym => fsteps

theorem lk_cinfo_hints_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hDefH : Γ.Has "lk_defn_val_hints" (lkFieldGetSpec 2)) :
    ∀ xs m Q X, lkCinfoHintsSpec xs m Q X → Func.wp Γ lk_cinfo_hints.body xs m Q X := by
  dsimp [lk_cinfo_hints]; rintro ⟨ci, ⟨⟩⟩ m Q X ⟨hns, hdr, R, hm, hbr⟩
  unfold Func.wp lk_cinfo_hints_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
      rw [ite_eq_right (by rw [hns]; decide)]
      refine ⟨hdr, R, hm, ?_⟩
      by_cases h1 : hdr.tag = 1#8
      · rw [ite_eq_left h1] at hbr; rcases hbr with ⟨vp, hp, R1, R2, hc1, hc2, hQ⟩
        have ht1 : hdr.tag.setWidth 32 = 1#32 := by rw [h1]; rfl
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
            refine ⟨vp, R1, by simpa [bv_add_assoc_eq ci 8#64 0#64 8#64 rfl] using hc1, ?_⟩
            sym =>
              fsteps_nogrp
              ftactic =>
                apply wp_call_of_spec; apply hDefH; dsimp only [vals, Arg.val, lkFieldGetSpec]
                exact ⟨hp, R2, hc2, hQ⟩
      · have htne1 : hdr.tag.setWidth 32 ≠ 1#32 := fun he => h1 ((bv8_sw32_eq_iff _ _).mp he)
        rw [ite_eq_right h1] at hbr; sym => fsteps

theorem lk_cinfo_is_partial_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hSaf : Γ.Has "lk_defn_val_safety" (lkScalarU8GetSpec 32)) :
    ∀ xs m Q X, lkCinfoIsPartialSpec xs m Q X → Func.wp Γ lk_cinfo_is_partial.body xs m Q X := by
  dsimp [lk_cinfo_is_partial]; rintro ⟨ci, ⟨⟩⟩ m Q X ⟨hns, hdr, R, hm, hbr⟩
  unfold Func.wp lk_cinfo_is_partial_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
      rw [ite_eq_right (by rw [hns]; decide)]
      refine ⟨hdr, R, hm, ?_⟩
      by_cases h1 : hdr.tag = 1#8
      · rw [ite_eq_left h1] at hbr; rcases hbr with ⟨vp, s, R1, R2, hc1, hc2, hQ⟩
        have ht1 : hdr.tag.setWidth 32 = 1#32 := by rw [h1]; rfl
        sym =>
          fsteps
          ftactic =>
            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
            refine ⟨vp, R1, by simpa [bv_add_assoc_eq ci 8#64 0#64 8#64 rfl] using hc1, ?_⟩
            sym =>
              fsteps
              ftactic =>
                apply wp_call_of_spec; apply hSaf; dsimp only [vals, Arg.val, lkScalarU8GetSpec]
                refine ⟨s, R2, hc2, ?_⟩
                by_cases hs : s = 2#8
                · subst hs; simp only [↓reduceIte] at hQ; sym => fsteps
                · have hsne : s.setWidth 32 ≠ 2#32 := fun he => hs ((bv8_sw32_eq_iff _ _).mp he)
                  rw [ite_eq_right hs] at hQ; sym => fsteps
      · have htne1 : hdr.tag.setWidth 32 ≠ 1#32 := fun he => h1 ((bv8_sw32_eq_iff _ _).mp he)
        rw [ite_eq_right h1] at hbr; sym => fsteps

theorem lk_cinfo_is_defn_wp (Γ : Env) (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) :
    ∀ xs m Q X, lkCinfoIsKindSpec 1#32 xs m Q X → Func.wp Γ lk_cinfo_is_defn.body xs m Q X := by
  dsimp [lk_cinfo_is_defn]; rintro ⟨ci, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_cinfo_is_defn_body; dsimp only [lkCinfoIsKindSpec, lkRhIsTagSpec] at hspec
  sym =>
    fsteps
    ftactic =>
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
      refine lk_obj_tag_spec_mono hspec fun ⟨t, ⟨⟩⟩ m' hQ => ?_
      by_cases ht : t = 1#32
      · subst ht; sym => fsteps
      · have hne : (t == 1#32) = false := beq_false_of_ne ht
        rw [hne] at hQ; sym => fsteps

theorem lk_cinfo_is_ctor_wp (Γ : Env) (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) :
    ∀ xs m Q X, lkCinfoIsKindSpec 6#32 xs m Q X → Func.wp Γ lk_cinfo_is_ctor.body xs m Q X := by
  dsimp [lk_cinfo_is_ctor]; rintro ⟨ci, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_cinfo_is_ctor_body; dsimp only [lkCinfoIsKindSpec, lkRhIsTagSpec] at hspec
  sym =>
    fsteps
    ftactic =>
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
      refine lk_obj_tag_spec_mono hspec fun ⟨t, ⟨⟩⟩ m' hQ => ?_
      by_cases ht : t = 6#32
      · subst ht; sym => fsteps
      · have hne : (t == 6#32) = false := beq_false_of_ne ht
        rw [hne] at hQ; sym => fsteps

theorem lk_cinfo_is_thm_wp (Γ : Env) (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) :
    ∀ xs m Q X, lkCinfoIsKindSpec 2#32 xs m Q X → Func.wp Γ lk_cinfo_is_thm.body xs m Q X := by
  dsimp [lk_cinfo_is_thm]; rintro ⟨ci, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_cinfo_is_thm_body; dsimp only [lkCinfoIsKindSpec, lkRhIsTagSpec] at hspec
  sym =>
    fsteps
    ftactic =>
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
      refine lk_obj_tag_spec_mono hspec fun ⟨t, ⟨⟩⟩ m' hQ => ?_
      by_cases ht : t = 2#32
      · subst ht; sym => fsteps
      · have hne : (t == 2#32) = false := beq_false_of_ne ht
        rw [hne] at hQ; sym => fsteps

theorem lk_decl_quot_wp (Γ : Env) :
    ∀ xs m Q X, lkDeclQuotSpec xs m Q X → Func.wp Γ lk_decl_quot.body xs m Q X := by
  dsimp [lk_decl_quot]; rintro ⟨⟩ m Q X hQ; dsimp only [lkDeclQuotSpec] at hQ
  unfold Func.wp lk_decl_quot_body; sym => fsteps

theorem lk_decl_is_unsafe_induct_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGetU8 : Γ.Has "lk_ctor_get_uint8" lkCtorGetU8Spec) :
    ∀ xs m Q X, lkDeclIsUnsafeInductSpec xs m Q X →
      Func.wp Γ lk_decl_is_unsafe_induct.body xs m Q X := by
  dsimp [lk_decl_is_unsafe_induct]; rintro ⟨d, ⟨⟩⟩ m Q X ⟨hns, hdr, R, hm, hbr⟩
  unfold Func.wp lk_decl_is_unsafe_induct_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
      rw [ite_eq_right (by rw [hns]; decide)]
      refine ⟨hdr, R, hm, ?_⟩
      by_cases h6 : hdr.tag = 6#8
      · rw [ite_eq_left h6] at hbr; rcases hbr with ⟨u, Ru, hcu, hQ⟩
        have ht6 : hdr.tag.setWidth 32 = 6#32 := by rw [h6]; rfl
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; apply hGetU8; dsimp only [vals, Arg.val, lkCtorGetU8Spec]
            exact ⟨u, Ru, by simpa [bv_add_assoc_eq d 8#64 24#64 32#64 rfl] using hcu, hQ⟩
      · have htne6 : hdr.tag.setWidth 32 ≠ 6#32 := fun he => h6 ((bv8_sw32_eq_iff _ _).mp he)
        rw [ite_eq_right h6] at hbr; sym => fsteps

/-! ## 5. `Environment` Core WP Proofs (`5` functions) -/

private theorem region40_to_env_cells {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 40 ⋆ R) m) :
    ∃ (w0 w1 w2 w3 : BitVec 64) (u0 u1 : BitVec 32),
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆ cell64 (p + 24#64) w3 ⋆
       cell (t := i32) (p + 32#64) u0 ⋆ cell (t := i32) (p + 36#64) u1 ⋆ R) m := by
  have h16 : p + 8#64 + 8#64 = p + 16#64 := bv_add_assoc_eq p 8#64 8#64 16#64 rfl
  have h24 : p + 16#64 + 8#64 = p + 24#64 := bv_add_assoc_eq p 16#64 8#64 24#64 rfl
  have h32 : p + 24#64 + 8#64 = p + 32#64 := bv_add_assoc_eq p 24#64 8#64 32#64 rfl
  have h36 : p + 32#64 + 4#64 = p + 36#64 := bv_add_assoc_eq p 32#64 4#64 36#64 rfl
  have hsp : region p 40 = (region p 8 ⋆ region (p + 8#64) 8 ⋆ region (p + 16#64) 8 ⋆
      region (p + 24#64) 8 ⋆ region (p + 32#64) 4 ⋆ region (p + 36#64) 4) := by
    rw [region_split_at' (a := 8) (by decide) (by decide),
      show 40 - 8 = 32 by rfl,
      region_split_at' (p := p + 8#64) (a := 8) (by decide) (by decide),
      show 32 - 8 = 24 by rfl, h16,
      region_split_at' (p := p + 16#64) (a := 8) (by decide) (by decide),
      show 24 - 8 = 16 by rfl, h24,
      region_split_at' (p := p + 24#64) (a := 8) (by decide) (by decide),
      show 16 - 8 = 8 by rfl, h32,
      region_split_at' (p := p + 32#64) (a := 4) (by decide) (by decide),
      show 8 - 4 = 4 by rfl, h36]
    ac_rfl
  rw [hsp] at hm
  obtain ⟨w0, h1⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx)
    (sep_cast hm (by ac_rfl) : (region p 8 ⋆ (region (p + 8#64) 8 ⋆ region (p + 16#64) 8 ⋆
      region (p + 24#64) 8 ⋆ region (p + 32#64) 4 ⋆ region (p + 36#64) 4 ⋆ R)) m))
  change (cell64 p w0 ⋆ _) m at h1
  obtain ⟨w1, h2⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx)
    (sep_cast h1 (by ac_rfl) : (region (p + 8#64) 8 ⋆ (cell64 p w0 ⋆ region (p + 16#64) 8 ⋆
      region (p + 24#64) 8 ⋆ region (p + 32#64) 4 ⋆ region (p + 36#64) 4 ⋆ R)) m))
  change (cell64 (p + 8#64) w1 ⋆ _) m at h2
  obtain ⟨w2, h3⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx)
    (sep_cast h2 (by ac_rfl) : (region (p + 16#64) 8 ⋆ (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆
      region (p + 24#64) 8 ⋆ region (p + 32#64) 4 ⋆ region (p + 36#64) 4 ⋆ R)) m))
  change (cell64 (p + 16#64) w2 ⋆ _) m at h3
  obtain ⟨w3, h4⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx)
    (sep_cast h3 (by ac_rfl) : (region (p + 24#64) 8 ⋆ (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆
      cell64 (p + 16#64) w2 ⋆ region (p + 32#64) 4 ⋆ region (p + 36#64) 4 ⋆ R)) m))
  change (cell64 (p + 24#64) w3 ⋆ _) m at h4
  obtain ⟨u0, h5⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 4) hx)
    (sep_cast h4 (by ac_rfl) : (region (p + 32#64) 4 ⋆ (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆
      cell64 (p + 16#64) w2 ⋆ cell64 (p + 24#64) w3 ⋆ region (p + 36#64) 4 ⋆ R)) m))
  change (cell (t := i32) (p + 32#64) u0 ⋆ _) m at h5
  obtain ⟨u1, h6⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 4) hx)
    (sep_cast h5 (by ac_rfl) : (region (p + 36#64) 4 ⋆ (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆
      cell64 (p + 16#64) w2 ⋆ cell64 (p + 24#64) w3 ⋆ cell (t := i32) (p + 32#64) u0 ⋆ R)) m))
  change (cell (t := i32) (p + 36#64) u1 ⋆ _) m at h6
  exact ⟨w0, w1, w2, w3, u0, u1, sep_cast h6 (by ac_rfl)⟩

theorem lk_env_init_wp (Γ : Env) :
    ∀ xs m Q X, lkEnvInitSpec xs m Q X → Func.wp Γ lk_env_init.body xs m Q X := by
  dsimp [lk_env_init]; rintro ⟨env, trust, ⟨⟩⟩ m Q X ⟨v0, u0, g0, R, hm, hQ⟩
  obtain ⟨w0, w1, w2, w3, u0', u1', hmc⟩ := region40_to_env_cells
    (R := cell64 (env + 40#64) v0 ⋆ cell64 (env + 48#64) u0 ⋆ cell64 (env + 56#64) g0 ⋆ R)
    (sep_cast hm (by ac_rfl))
  unfold Func.wp lk_env_init_body
  sym => fsteps; tactic => rename_i hm1; unfold lkEnvStructMem; framecalc using hm1

private theorem lkEnvEntriesMem_cons (base : BitVec 64) (e : LkEnvEntryVal)
    (es : List LkEnvEntryVal) :
    lkEnvEntriesMem base (e :: es) = (e.atPtr base ⋆ lkEnvEntriesMem (base + 32#64) es) := rfl

private theorem lkEnvEntriesMem_append (base : BitVec 64) (xs ys : List LkEnvEntryVal) :
    lkEnvEntriesMem base (xs ++ ys) =
      (lkEnvEntriesMem base xs ⋆
        lkEnvEntriesMem (base + BitVec.ofNat 64 (xs.length * 32)) ys) := by
  induction xs generalizing base with
  | nil => simp [lkEnvEntriesMem, emp_sep]
  | cons x xs ih =>
    simp only [List.cons_append, lkEnvEntriesMem, List.length_cons]
    rw [ih (base + 32#64), BitVec.add_assoc]
    have h32 : (32#64 : BitVec 64) + BitVec.ofNat 64 (xs.length * 32) =
        BitVec.ofNat 64 ((xs.length + 1) * 32) := by
      rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, ← BitVec.ofNat_add]
      congr 1; omega
    rw [h32]; ac_rfl

private theorem bv64_mul32_decl (i : BitVec 64) (hi : i.toNat * 32 < 2 ^ 64) :
    i * 32#64 = BitVec.ofNat 64 (i.toNat * 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (32#64 : BitVec 64).toNat = 32 from rfl, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hi]

private theorem bv64_add_32_eq (es : BitVec 64) (k : Nat) :
    es + BitVec.ofNat 64 (k * 32) + 32#64 = es + BitVec.ofNat 64 ((k + 1) * 32) := by
  rw [BitVec.add_assoc, show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl,
    ← BitVec.ofNat_add, show k * 32 + 32 = (k + 1) * 32 by omega]

private theorem lkEnvEntriesMem_take_step (es : BitVec 64) (slots : List LkEnvEntryVal)
    (k : Nat) (hk : k < slots.length) :
    lkEnvEntriesMem es ((slots.take (k + 1)).map evictUpstreamEntry) =
      (lkEnvEntriesMem es ((slots.take k).map evictUpstreamEntry) ⋆
        (evictUpstreamEntry (slots[k]'hk)).atPtr (es + BitVec.ofNat 64 (k * 32))) := by
  rw [List.take_succ_eq_append_getElem hk, List.map_append, List.map_cons, List.map_nil,
    lkEnvEntriesMem_append, List.length_map, List.length_take, Nat.min_eq_left (by omega)]
  simp only [lkEnvEntriesMem, sep_emp]

theorem lk_env_attach_upstream_wp (Γ : Env) :
    ∀ xs m Q X, lkEnvAttachUpstreamSpec xs m Q X →
      Func.wp Γ lk_env_attach_upstream.body xs m Q X := by
  dsimp [lk_env_attach_upstream, lkEnvAttachUpstreamSpec, lkEnvSetUpstreamSpec]
  rintro ⟨env, kenv, gen, ⟨⟩⟩ m Q X ⟨es, cap, len, tombs, oldQi, tl, ver, oldUp, oldGen, R, hbr⟩
  unfold Func.wp lk_env_attach_upstream_body
  by_cases hes : es = 0#64
  · rw [ite_eq_left hes] at hbr; rcases hbr with ⟨hm, hQ⟩
    subst hes; unfold lkEnvStructMem at hm hQ
    sym => fsteps; tactic => rename_i hm1; framecalc using hm1
  · rw [ite_eq_right hes] at hbr
    rcases hbr with ⟨slots, hslen, hfit, hm, hQ⟩
    unfold lkEnvStructMem at hm hQ
    sym => fsteps_nogrp; ftactic =>
      rintro ⟨_J, ⟨⟩⟩ ⟨hJ, _⟩; dsimp only [Blocks.get] at hJ
      sym => fsteps_nogrp; ftactic =>
        refine wp_while_record (ts := [i64, i64, i64]) (α := BitVec 64 × BitVec 64 × BitVec 64)
          (fun st => (st.1, st.2.1, st.2.2, ())) (fun st => cap.toNat - st.2.2.toNat)
          (fun st => st.2.2.toNat ≤ cap.toNat ∧
            evictUpstreamCounts st.1 st.2.1 (slots.drop st.2.2.toNat) =
              evictUpstreamCounts len tombs slots)
          (fun st m1 =>
            (lkEnvEntriesMem es ((slots.take st.2.2.toNat).map evictUpstreamEntry) ⋆
              lkEnvEntriesMem (es + BitVec.ofNat 64 (st.2.2.toNat * 32))
                (slots.drop st.2.2.toNat) ⋆
              cell64 env es ⋆ cell64 (env + 8#64) cap ⋆ cell64 (env + 16#64) len ⋆
              cell64 (env + 24#64) tombs ⋆ cell (t := i32) (env + 32#64) oldQi ⋆
              cell (t := i32) (env + 36#64) tl ⋆ cell64 (env + 40#64) ver ⋆
              cell64 (env + 48#64) oldUp ⋆ cell64 (env + 56#64) oldGen ⋆ R) m1)
          emp
          (fun _L hL => hL (len, tombs, 0#64) m ⟨Nat.zero_le _, rfl⟩ (by
            simp only [BitVec.toNat_zero, List.take_zero, List.map_nil, lkEnvEntriesMem,
              Nat.zero_mul, BitVec.add_zero, List.drop_zero, emp_sep, sep_emp]
            framecalc using hm))
          fun _L ⟨curLen, curTombs, i⟩ m1 ⟨hile, hcnt⟩ hInv ih => ?_
        rw [sep_emp] at hInv
        dsimp only [Blocks.get] at hile hcnt hInv ⊢
        by_cases hilt : i.toNat < cap.toNat
        · have hult : i.ult cap = true := by simp [BitVec.ult, hilt]
          have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          have hdrop : slots.drop i.toNat =
              (slots[i.toNat]'(by omega)) :: slots.drop (i.toNat + 1) :=
            List.drop_eq_getElem_cons (by omega)
          have hm32 : i * 32#64 = BitVec.ofNat 64 (i.toNat * 32) := bv64_mul32_decl i (by omega)
          let curS := slots[i.toNat]'(by omega)
          rw [hdrop] at hcnt hInv
          rw [lkEnvEntriesMem_cons, bv64_add_32_eq] at hInv
          have hmSlot : (curS.atPtr (es + i * 32#64) ⋆
              (lkEnvEntriesMem es ((slots.take i.toNat).map evictUpstreamEntry) ⋆
                lkEnvEntriesMem (es + BitVec.ofNat 64 ((i.toNat + 1) * 32))
                  (slots.drop (i.toNat + 1)) ⋆
                cell64 env es ⋆ cell64 (env + 8#64) cap ⋆ cell64 (env + 16#64) len ⋆
                cell64 (env + 24#64) tombs ⋆ cell (t := i32) (env + 32#64) oldQi ⋆
                cell (t := i32) (env + 36#64) tl ⋆ cell64 (env + 40#64) ver ⋆
                cell64 (env + 48#64) oldUp ⋆ cell64 (env + 56#64) oldGen ⋆ R)) m1 := by
            rw [hm32]; framecalc using hInv
          unfold LkEnvEntryVal.atPtr at hmSlot
          by_cases hbit : (curS.state &&& 0x0000000200000000#64) = 0#64
          · sym => fsteps; ftactic =>
              apply ih (curLen, curTombs, i + 1#64) _ (by dsimp only; rw [hi1]; omega)
              · refine ⟨by rw [hi1]; omega, ?_⟩
                rw [hi1]; conv at hcnt => lhs; unfold evictUpstreamCounts
                simpa [curS, hbit] using hcnt
              · rw [sep_emp, hi1, lkEnvEntriesMem_take_step es slots i.toNat (by omega)]
                have hev : evictUpstreamEntry curS = curS := by
                  unfold evictUpstreamEntry; simp [hbit]
                rw [hev, ← hm32]; unfold LkEnvEntryVal.atPtr
                framecalc using hmSlot
          · by_cases hlen0 : curLen = 0#64
            · sym => fsteps; ftactic =>
                rename_i hm2
                apply ih (curLen, curTombs + 1#64, i + 1#64) _ (by dsimp only; rw [hi1]; omega)
                · refine ⟨by rw [hi1]; omega, ?_⟩
                  rw [hi1]; conv at hcnt => lhs; unfold evictUpstreamCounts
                  simpa [curS, hbit, hlen0] using hcnt
                · rw [sep_emp, hi1, lkEnvEntriesMem_take_step es slots i.toNat (by omega)]
                  have hev : evictUpstreamEntry curS = ⟨0#64, 0#64, 0#64, 2#64⟩ := by
                    unfold evictUpstreamEntry; simp [hbit]
                  rw [hev, ← hm32]; unfold LkEnvEntryVal.atPtr
                  framecalc using hm2
            · sym => fsteps; ftactic =>
                rename_i hm2
                apply ih (curLen - 1#64, curTombs + 1#64, i + 1#64) _
                  (by dsimp only; rw [hi1]; omega)
                · refine ⟨by rw [hi1]; omega, ?_⟩
                  rw [hi1]; conv at hcnt => lhs; unfold evictUpstreamCounts
                  simpa [curS, hbit, hlen0] using hcnt
                · rw [sep_emp, hi1, lkEnvEntriesMem_take_step es slots i.toNat (by omega)]
                  have hev : evictUpstreamEntry curS = ⟨0#64, 0#64, 0#64, 2#64⟩ := by
                    unfold evictUpstreamEntry; simp [hbit]
                  rw [hev, ← hm32]; unfold LkEnvEntryVal.atPtr
                  framecalc using hm2
        · have hult : i.ult cap = false := by simp [BitVec.ult, hilt]
          have hieq : i.toNat = cap.toNat := by omega
          rw [hieq, ← hslen, List.take_length, List.drop_length] at hInv
          simp only [lkEnvEntriesMem, sep_emp] at hInv
          rw [hieq, ← hslen, List.drop_length] at hcnt
          dsimp only [evictUpstreamCounts] at hcnt
          sym => fsteps; tactic =>
            rename_i hm3
            rw [← hcnt]
            dsimp only
            framecalc using hm3

theorem lk_env_detach_upstream_wp (Γ : Env) :
    ∀ xs m Q X, lkEnvDetachUpstreamSpec xs m Q X →
      Func.wp Γ lk_env_detach_upstream.body xs m Q X := by
  dsimp [lk_env_detach_upstream, lkEnvDetachUpstreamSpec, lkEnvSetUpstreamSpec]
  rintro ⟨env, ⟨⟩⟩ m Q X ⟨es, cap, len, tombs, oldQi, tl, ver, oldUp, oldGen, R, hbr⟩
  unfold Func.wp lk_env_detach_upstream_body
  by_cases hes : es = 0#64
  · rw [ite_eq_left hes] at hbr; rcases hbr with ⟨hm, hQ⟩
    subst hes; unfold lkEnvStructMem at hm hQ
    sym => fsteps; tactic => rename_i hm1; framecalc using hm1
  · rw [ite_eq_right hes] at hbr
    rcases hbr with ⟨slots, hslen, hfit, hm, hQ⟩
    unfold lkEnvStructMem at hm hQ
    sym => fsteps_nogrp; ftactic =>
      rintro ⟨_J, ⟨⟩⟩ ⟨hJ, _⟩; dsimp only [Blocks.get] at hJ
      sym => fsteps_nogrp; ftactic =>
        refine wp_while_record (ts := [i64, i64, i64]) (α := BitVec 64 × BitVec 64 × BitVec 64)
          (fun st => (st.1, st.2.1, st.2.2, ())) (fun st => cap.toNat - st.2.2.toNat)
          (fun st => st.2.2.toNat ≤ cap.toNat ∧
            evictUpstreamCounts st.1 st.2.1 (slots.drop st.2.2.toNat) =
              evictUpstreamCounts len tombs slots)
          (fun st m1 =>
            (lkEnvEntriesMem es ((slots.take st.2.2.toNat).map evictUpstreamEntry) ⋆
              lkEnvEntriesMem (es + BitVec.ofNat 64 (st.2.2.toNat * 32))
                (slots.drop st.2.2.toNat) ⋆
              cell64 env es ⋆ cell64 (env + 8#64) cap ⋆ cell64 (env + 16#64) len ⋆
              cell64 (env + 24#64) tombs ⋆ cell (t := i32) (env + 32#64) oldQi ⋆
              cell (t := i32) (env + 36#64) tl ⋆ cell64 (env + 40#64) ver ⋆
              cell64 (env + 48#64) oldUp ⋆ cell64 (env + 56#64) oldGen ⋆ R) m1)
          emp
          (fun _L hL => hL (len, tombs, 0#64) m ⟨Nat.zero_le _, rfl⟩ (by
            simp only [BitVec.toNat_zero, List.take_zero, List.map_nil, lkEnvEntriesMem,
              Nat.zero_mul, BitVec.add_zero, List.drop_zero, emp_sep, sep_emp]
            framecalc using hm))
          fun _L ⟨curLen, curTombs, i⟩ m1 ⟨hile, hcnt⟩ hInv ih => ?_
        rw [sep_emp] at hInv
        dsimp only [Blocks.get] at hile hcnt hInv ⊢
        by_cases hilt : i.toNat < cap.toNat
        · have hult : i.ult cap = true := by simp [BitVec.ult, hilt]
          have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          have hdrop : slots.drop i.toNat =
              (slots[i.toNat]'(by omega)) :: slots.drop (i.toNat + 1) :=
            List.drop_eq_getElem_cons (by omega)
          have hm32 : i * 32#64 = BitVec.ofNat 64 (i.toNat * 32) := bv64_mul32_decl i (by omega)
          let curS := slots[i.toNat]'(by omega)
          rw [hdrop] at hcnt hInv
          rw [lkEnvEntriesMem_cons, bv64_add_32_eq] at hInv
          have hmSlot : (curS.atPtr (es + i * 32#64) ⋆
              (lkEnvEntriesMem es ((slots.take i.toNat).map evictUpstreamEntry) ⋆
                lkEnvEntriesMem (es + BitVec.ofNat 64 ((i.toNat + 1) * 32))
                  (slots.drop (i.toNat + 1)) ⋆
                cell64 env es ⋆ cell64 (env + 8#64) cap ⋆ cell64 (env + 16#64) len ⋆
                cell64 (env + 24#64) tombs ⋆ cell (t := i32) (env + 32#64) oldQi ⋆
                cell (t := i32) (env + 36#64) tl ⋆ cell64 (env + 40#64) ver ⋆
                cell64 (env + 48#64) oldUp ⋆ cell64 (env + 56#64) oldGen ⋆ R)) m1 := by
            rw [hm32]; framecalc using hInv
          unfold LkEnvEntryVal.atPtr at hmSlot
          by_cases hbit : (curS.state &&& 0x0000000200000000#64) = 0#64
          · sym => fsteps; ftactic =>
              apply ih (curLen, curTombs, i + 1#64) _ (by dsimp only; rw [hi1]; omega)
              · refine ⟨by rw [hi1]; omega, ?_⟩
                rw [hi1]; conv at hcnt => lhs; unfold evictUpstreamCounts
                simpa [curS, hbit] using hcnt
              · rw [sep_emp, hi1, lkEnvEntriesMem_take_step es slots i.toNat (by omega)]
                have hev : evictUpstreamEntry curS = curS := by
                  unfold evictUpstreamEntry; simp [hbit]
                rw [hev, ← hm32]; unfold LkEnvEntryVal.atPtr
                framecalc using hmSlot
          · by_cases hlen0 : curLen = 0#64
            · sym => fsteps; ftactic =>
                rename_i hm2
                apply ih (curLen, curTombs + 1#64, i + 1#64) _ (by dsimp only; rw [hi1]; omega)
                · refine ⟨by rw [hi1]; omega, ?_⟩
                  rw [hi1]; conv at hcnt => lhs; unfold evictUpstreamCounts
                  simpa [curS, hbit, hlen0] using hcnt
                · rw [sep_emp, hi1, lkEnvEntriesMem_take_step es slots i.toNat (by omega)]
                  have hev : evictUpstreamEntry curS = ⟨0#64, 0#64, 0#64, 2#64⟩ := by
                    unfold evictUpstreamEntry; simp [hbit]
                  rw [hev, ← hm32]; unfold LkEnvEntryVal.atPtr
                  framecalc using hm2
            · sym => fsteps; ftactic =>
                rename_i hm2
                apply ih (curLen - 1#64, curTombs + 1#64, i + 1#64) _
                  (by dsimp only; rw [hi1]; omega)
                · refine ⟨by rw [hi1]; omega, ?_⟩
                  rw [hi1]; conv at hcnt => lhs; unfold evictUpstreamCounts
                  simpa [curS, hbit, hlen0] using hcnt
                · rw [sep_emp, hi1, lkEnvEntriesMem_take_step es slots i.toNat (by omega)]
                  have hev : evictUpstreamEntry curS = ⟨0#64, 0#64, 0#64, 2#64⟩ := by
                    unfold evictUpstreamEntry; simp [hbit]
                  rw [hev, ← hm32]; unfold LkEnvEntryVal.atPtr
                  framecalc using hm2
        · have hult : i.ult cap = false := by simp [BitVec.ult, hilt]
          have hieq : i.toNat = cap.toNat := by omega
          rw [hieq, ← hslen, List.take_length, List.drop_length] at hInv
          simp only [lkEnvEntriesMem, sep_emp] at hInv
          rw [hieq, ← hslen, List.drop_length] at hcnt
          dsimp only [evictUpstreamCounts] at hcnt
          sym => fsteps; tactic =>
            rename_i hm3
            rw [← hcnt]
            dsimp only
            framecalc using hm3

theorem lk_env_len_wp (Γ : Env) :
    ∀ xs m Q X, lkEnvLenSpec xs m Q X → Func.wp Γ lk_env_len.body xs m Q X := by
  dsimp [lk_env_len]; rintro ⟨env, ⟨⟩⟩ m Q X ⟨len, R, hm, hQ⟩
  unfold Func.wp lk_env_len_body; sym => fsteps

theorem lk_env_mark_quot_init_wp (Γ : Env) :
    ∀ xs m Q X, lkEnvMarkQuotInitSpec xs m Q X →
      Func.wp Γ lk_env_mark_quot_init.body xs m Q X := by
  dsimp [lk_env_mark_quot_init]; rintro ⟨env, ⟨⟩⟩ m Q X ⟨old, ver, R, hm, hQ⟩
  unfold Func.wp lk_env_mark_quot_init_body
  sym => fsteps; tactic => rename_i hm1; framecalc using hm1

theorem lk_env_is_quot_init_wp (Γ : Env)
    (hUpQ : Γ.Has "lk_up_env_is_quot_init" lkUpEnvIsQuotInitSpec) :
    ∀ xs m Q X, lkEnvIsQuotInitSpec xs m Q X →
      Func.wp Γ lk_env_is_quot_init.body xs m Q X := by
  dsimp [lk_env_is_quot_init]; rintro ⟨env, ⟨⟩⟩ m Q X ⟨q, upEnv, R, hm, hbr⟩
  unfold Func.wp lk_env_is_quot_init_body
  by_cases hq : (q &&& 1#32) = 0#32
  · simp only [hq, ne_eq, not_true_eq_false, ↓reduceIte] at hbr
    by_cases hu : upEnv = 0#64
    · subst hu; simp only [↓reduceIte] at hbr; sym => fsteps
    · rw [ite_eq_right hu] at hbr
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hUpQ; dsimp only [vals, Arg.val]; exact hbr
  · rw [ite_eq_left hq] at hbr; sym => fsteps

theorem lk_env_trust_level_wp (Γ : Env)
    (hUpTL : Γ.Has "lk_up_env_trust_level" lkUpEnvTrustLevelSpec) :
    ∀ xs m Q X, lkEnvTrustLevelSpec xs m Q X →
      Func.wp Γ lk_env_trust_level.body xs m Q X := by
  dsimp [lk_env_trust_level]; rintro ⟨env, ⟨⟩⟩ m Q X ⟨tl, upEnv, R, hm, hbr⟩
  unfold Func.wp lk_env_trust_level_body
  by_cases hu : upEnv = 0#64
  · subst hu; simp only [↓reduceIte] at hbr; sym => fsteps
  · rw [ite_eq_right hu] at hbr
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hUpTL; dsimp only [vals, Arg.val]; exact hbr

end

end LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
